/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.KahnEpochs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.MathModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core0Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core1Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core3Driver

/-!
# Communication-Projection & Concrete Certified Epoch Builders (`Ed25519_4Bio.KahnProj`)

Pure `commProj` formulas for all 4 cores' sub-traces (`c0`, `c1`, `c2`, `c3`), stream-indexing
helpers, and the 5 concrete `KahnEpoch` constructors (`mkEp1`, `mkEpLoDbl`, `mkEpHi`,
`mkEpLoFinal`, `mkEpPhase45`) backed by the decidable certificates in `KahnEpochs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Length & Pure `commProj` Helpers -/

theorem pfAdd8_len' {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfAdd8 a b).length = 8 := (pfAdd8_mod ha hb).1

theorem pfSub8_len' {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfSub8 a b).length = 8 := (pfSub8_mod ha hb).1

theorem pfDbl8_len' {a : List (BitVec 32)} (ha : a.length = 8) :
    (pfDbl8 a).length = 8 := (pfDbl8_mod ha).1

theorem mul8_len' {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (reduce512_8 (win4Mul16 a b)).length = 8 := (feMul8_mod ha hb).1

theorem sgUpdateDeBv_len' (u v : BitVec 32) {d e : List (BitVec 32)}
    (hd : d.length = 8) (he : e.length = 8) :
    (sgUpdateDeBv u v d e).length = 8 := by
  rcases d with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hd
  rcases e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases he
  rfl

theorem commProj_nil : commProj [] = [] := rfl

theorem commProj_cons_pure (pc : BitVec 32) (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .pure) :: rest) = commProj rest := rfl

theorem commProj_cons_readClk (pc : BitVec 32) (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .readClk) :: rest) = commProj rest := rfl

theorem commProj_cons_push (pc : BitVec 32) (fid : FifoId) (v : BitVec 32)
    (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .fifoPush fid v) :: rest) = .fifoPush fid v :: commProj rest := rfl

theorem commProj_cons_pushAny (pc : BitVec 32) (fid : FifoId)
    (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .fifoPushAny fid) :: rest) = .fifoPushAny fid :: commProj rest := rfl

theorem commProj_cons_pop (pc : BitVec 32) (fid : FifoId) (v : BitVec 32)
    (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .fifoPop fid v) :: rest) = .fifoPop fid v :: commProj rest := rfl

theorem commProj_cons_evSet (pc : BitVec 32) (m : BitVec 24)
    (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .evSet m) :: rest) = .evSet m :: commProj rest := rfl

theorem commProj_cons_evClr (pc : BitVec 32) (m : BitVec 24)
    (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .evClr m) :: rest) = .evClr m :: commProj rest := rfl

theorem commProj_cons_evWait (pc : BitVec 32) (m : BitVec 32)
    (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .evWait m) :: rest) = .evWait m :: commProj rest := rfl

theorem commProj_cons_halt (pc : BitVec 32) (rest : List (BitVec 32 × BioIoOp)) :
    commProj ((pc, .halt) :: rest) = .halt :: commProj rest := rfl

theorem commProj_cons_comm (pc : BitVec 32) (op : BioIoOp)
    (rest : List (BitVec 32 × BioIoOp)) (h : op.isComm = true) :
    commProj ((pc, op) :: rest) = op :: commProj rest := by
  simp only [commProj, List.map_cons, List.filter_cons, h, ↓reduceIte]

theorem commProj_purePcs (pcs : List (BitVec 32)) : commProj (purePcs pcs) = [] := by
  induction pcs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem commProj_map_pure {α : Type} (f : α → BitVec 32) (xs : List α) :
    commProj (xs.map fun x => (f x, BioIoOp.pure)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem commProj_flatten_map {α : Type} (f : α → List (BitVec 32 × BioIoOp)) (xs : List α) :
    commProj ((xs.map f).flatten) = (xs.map fun x => commProj (f x)).flatten := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, commProj_append, ih]

theorem commProj_p1Loop7 (b : Nat) : commProj (p1Loop7Tr b) = [] := by
  dsimp only [p1Loop7Tr, p1Step3Tr, p1Step4Tr]
  simp only [commProj_append, commProj_map_pure, List.append_nil]
  rfl

theorem commProj_p2Loop8 (b : Nat) : commProj (p2Loop8Tr b) = [] := by
  dsimp only [p2Loop8Tr, p2Step3Tr, p2Step4Tr]
  simp only [commProj_append, commProj_map_pure, List.append_nil]
  rfl

theorem commProj_red512 (cid : CoreId) : commProj (red512Tr cid) = [] := by
  unfold red512Tr
  exact commProj_purePcs _

theorem commProj_feMul (cid : CoreId) : commProj (feMulTr cid) = [] := by
  unfold feMulTr
  split <;>
    simp only [commProj_append, commProj_purePcs, commProj_p1Loop7, commProj_p2Loop8,
      commProj_red512, List.append_nil]

theorem commProj_feSqr (cid : CoreId) : commProj (feSqrTr cid) = [] := by
  unfold feSqrTr
  simp only [commProj_append, commProj_cons_pure, commProj_nil, commProj_feMul, List.append_nil]

theorem commProj_sgDe (b : Nat) : commProj (sgDeTr b) = [] := commProj_purePcs _
theorem commProj_sgLimb0 : commProj sgLimb0Tr = [] := commProj_purePcs _
theorem commProj_sgUpdateFg (n : Nat) : commProj (sgUpdateFgTr n) = [] := commProj_purePcs _
theorem commProj_c2FeAdd : commProj c2FeAddTr = [] := commProj_purePcs _
theorem commProj_c2FeSub : commProj c2FeSubTr = [] := commProj_purePcs _
theorem commProj_c2FeDbl : commProj c2FeDblTr = [] := commProj_purePcs _
theorem commProj_c2FeFreeze : commProj c2FeFreezeTr = [] := commProj_purePcs _
theorem commProj_c2Cswap32 : commProj c2Cswap32Tr = [] := commProj_purePcs _
theorem commProj_c2GetCmd (isHi : Bool) : commProj (c2GetCmdTr isHi) = [] := by
  cases isHi <;> exact commProj_purePcs _
theorem commProj_c2DivstepsHalf (is10 : Bool) : commProj (c2DivstepsHalfTr is10) = [] :=
  commProj_purePcs _
theorem commProj_c0Zero8 : commProj c0Zero8Tr = [] := commProj_purePcs _
theorem commProj_c0TblA2 : commProj c0TblA2Tr = [] := commProj_purePcs _
theorem commProj_c0Mul032 : commProj c0Mul032Tr = [] := by
  unfold c0Mul032Tr
  simp only [commProj_append, commProj_purePcs, commProj_feMul, List.append_nil]
theorem commProj_c1Zero8 : commProj c1Zero8Tr = [] := commProj_purePcs _

def pushOps (fid : FifoId) (ws : List (BitVec 32)) : List BioIoOp :=
  ws.map (.fifoPush fid)

def popOps (fid : FifoId) (ws : List (BitVec 32)) : List BioIoOp :=
  ws.map (.fifoPop fid)

def swapOps (pf rf : FifoId) (ps rs : List (BitVec 32)) : List BioIoOp :=
  ((ps.zip rs).map fun (p, r) => [.fifoPush pf p, .fifoPop rf r]).flatten

theorem list_eq8 {xs : List (BitVec 32)} (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ |
    ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

theorem commProj_c0PopX16 (ws : List (BitVec 32)) :
    commProj (c0PopX16Tr ws) = popOps 0 ws := by
  unfold c0PopX16Tr popOps
  simp only [commProj_append, commProj_flatten_map]
  have h1 : commProj [(0x610#32, BioIoOp.pure), (0x612#32, .pure)] = [] := rfl
  have h2 : commProj [(0x61e#32, BioIoOp.pure)] = [] := rfl
  rw [h1, h2, List.nil_append, List.append_nil]
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem commProj_c0PushX18N (ws : List (BitVec 32)) :
    commProj (c0PushX18NTr ws) = pushOps 2 ws := by
  unfold c0PushX18NTr pushOps
  simp only [commProj_append, commProj_flatten_map]
  have h2 : commProj [(0x62c#32, BioIoOp.pure)] = [] := rfl
  rw [h2, List.append_nil]
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem commProj_c0PushX18 (ws : List (BitVec 32)) :
    commProj (c0PushX18Tr ws) = pushOps 2 ws :=
  commProj_c0PushX18N ws

theorem commProj_c1PopX17 (ws : List (BitVec 32)) :
    commProj (c1PopX17Tr ws) = popOps 1 ws := by
  unfold c1PopX17Tr popOps
  simp only [commProj_append, commProj_flatten_map]
  have h1 : commProj [(0x0006#32, BioIoOp.pure)] = [] := rfl
  have h2 : commProj [(0x0012#32, BioIoOp.pure)] = [] := rfl
  rw [h1, h2, List.nil_append, List.append_nil]
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem commProj_c1PushX19S1 (w0 w1 w2 w3 w4 w5 w6 : BitVec 32) :
    commProj (c1PushX19S1Tr w0 w1 w2 w3 w4 w5 w6) = pushOps 3 [w0, w1, w2, w3, w4, w5, w6] := rfl

theorem commProj_c1PushX19 {ws : List (BitVec 32)} (h : ws.length = 8) :
    commProj (c1PushX19Tr ws) = pushOps 3 ws := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_eq8 h
  rfl

theorem commProj_c2PopX18 {ws : List (BitVec 32)} (h : ws.length = 8) :
    commProj (c2PopX18Tr ws) = popOps 2 ws := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_eq8 h
  rfl

theorem commProj_c2PopX19 (ws : List (BitVec 32)) :
    commProj (c2PopX19Tr ws) = popOps 3 ws := by
  unfold c2PopX19Tr popOps
  simp only [commProj_append, commProj_flatten_map]
  have h1 : commProj [(0xadc#32, BioIoOp.pure), (0xade#32, .pure)] = [] := rfl
  have h2 : commProj [(0xaea#32, BioIoOp.pure)] = [] := rfl
  rw [h1, h2, List.nil_append, List.append_nil]
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem commProj_c2PushFifo (fid : FifoId) (ws : List (BitVec 32)) :
    commProj (c2PushFifoTr fid ws) = pushOps fid ws := by
  unfold c2PushFifoTr pushOps
  simp only [commProj_append, commProj_flatten_map]
  have h1 : commProj [(BitVec.ofNat 32 (c2PushBase fid), BioIoOp.pure),
      (BitVec.ofNat 32 (c2PushBase fid + 2), .pure)] = [] := rfl
  have h2 : commProj [(BitVec.ofNat 32 (c2PushBase fid + 14), BioIoOp.pure)] = [] := rfl
  rw [h1, h2, List.nil_append, List.append_nil]
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem commProj_c3PopX19 (ws : List (BitVec 32)) :
    commProj (c3PopX19Tr ws) = popOps 3 ws := by
  unfold c3PopX19Tr popOps
  simp only [commProj_append, commProj_flatten_map]
  have h1 : commProj [(0x54c#32, BioIoOp.pure)] = [] := rfl
  have h2 : commProj [(0x558#32, BioIoOp.pure)] = [] := rfl
  rw [h1, h2, List.nil_append, List.append_nil]
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem commProj_c3PopX16 {ws : List (BitVec 32)} (h : ws.length = 8) :
    commProj (c3PopX16Tr ws) = popOps 0 ws := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_eq8 h
  rfl

theorem commProj_c3PushX18 {ws : List (BitVec 32)} (h : ws.length = 8) :
    commProj (c3PushX18Tr ws) = pushOps 2 ws := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_eq8 h
  rfl

theorem commProj_feSubBaFifo (pf rf : FifoId) {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) :
    commProj (feSubBaFifoTr pf rf a b) = swapOps pf rf (rot7 a) (rot7 b) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list_eq8 ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list_eq8 hb
  rfl

theorem commProj_feAddFifo (pf rf : FifoId) {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) :
    commProj (feAddFifoTr pf rf a b) = swapOps pf rf (rot7 a) (rot7 b) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list_eq8 ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list_eq8 hb
  rfl

theorem commProj_c0AddSubCt (neg : Bool) {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) :
    commProj (c0AddSubCtTr neg a b) = swapOps 1 0 (rot7 a) (rot7 b) := by
  cases neg
  · unfold c0AddSubCtTr
    simp only [Bool.false_eq_true, ↓reduceIte, commProj_append, commProj_feSubBaFifo 1 0 ha hb]
    rfl
  · unfold c0AddSubCtTr
    simp only [↓reduceIte, commProj_append, commProj_feAddFifo 1 0 ha hb]
    rfl

theorem commProj_c1AddSubCt (neg : Bool) {a b : List (BitVec 32)}
    (ha : a.length = 8) (hb : b.length = 8) :
    commProj (c1AddSubCtTr neg a b) = swapOps 0 1 (rot7 a) (rot7 b) := by
  cases neg
  · unfold c1AddSubCtTr
    simp only [Bool.false_eq_true, ↓reduceIte, commProj_append, commProj_feAddFifo 0 1 ha hb]
    rfl
  · unfold c1AddSubCtTr
    simp only [↓reduceIte, commProj_append, commProj_feSubBaFifo 0 1 ha hb]
    rfl

theorem commProj_feMulAFifo (cid : CoreId) {a : List (BitVec 32)} (ha : a.length = 8) :
    commProj (feMulAFifoTr cid a) = popOps (mulAFifoId cid) a ++ [.evSet (mulAFifoEv cid)] := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list_eq8 ha
  unfold feMulAFifoTr
  simp only [commProj_append, commProj_purePcs, commProj_p1Loop7, commProj_p2Loop8,
    commProj_red512, List.append_nil, List.nil_append]
  rfl

theorem cmd_c0_eq_mk (h : Fin 2) (idx : Fin 32) (neg : Bool) :
    c0CmdWord h idx neg = mkCombCmd h idx neg := by
  revert h idx neg
  decide +kernel

theorem cmd_c1_eq_mk (h : Fin 2) (idx : Fin 32) (neg : Bool) :
    combCmdWord h idx neg = mkCombCmd h idx neg := by
  revert h idx neg
  decide +kernel

theorem cmd_c2_eq_mk (bs : List (BitVec 32)) (h : Fin 2) (j : Nat) :
    c2CmdOfWords bs h j = mkCombCmd h (ed4CombIdx bs h j) (c2CmdNeg bs h j) := rfl

/-! ## 2. Stream Indexing & Symbolic-to-Concrete Conversion -/

theorem getD_append_left {xs ys : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i 0#32 = xs.getD i 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_right {xs ys : List (BitVec 32)} {i : Nat} (hi : xs.length ≤ i) :
    (xs ++ ys).getD i 0#32 = ys.getD (i - xs.length) 0#32 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem getD_slice_mid (a b c : List (BitVec 32)) (i : Nat) (hi : i < b.length) :
    (a ++ b ++ c).getD (a.length + i) 0#32 = b.getD i 0#32 := by
  rw [List.append_assoc, getD_append_right (by omega), Nat.add_sub_cancel_left,
    getD_append_left hi]

theorem symRangePush_toOps (streams : FifoId → List (BitVec 32))
    (fid : FifoId) (s : Nat) (xs : List (BitVec 32))
    (h : ∀ i, i < xs.length → (streams fid).getD (s + i) 0#32 = xs.getD i 0#32) :
    (symRangePush fid s xs.length).map (SymOp.toBioIoOp streams) = pushOps fid xs := by
  unfold symRangePush pushOps
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map] at hi2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, SymOp.toBioIoOp]
    rw [h i hi2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

theorem symRangePop_toOps (streams : FifoId → List (BitVec 32))
    (fid : FifoId) (s : Nat) (xs : List (BitVec 32))
    (h : ∀ i, i < xs.length → (streams fid).getD (s + i) 0#32 = xs.getD i 0#32) :
    (symRangePop fid s xs.length).map (SymOp.toBioIoOp streams) = popOps fid xs := by
  unfold symRangePop popOps
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map] at hi2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, SymOp.toBioIoOp]
    rw [h i hi2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

theorem symSwap_toOps (streams : FifoId → List (BitVec 32))
    (pf rf : FifoId) (sp sr : Nat) (ps rs : List (BitVec 32))
    (hLen : ps.length = rs.length)
    (hp : ∀ i, i < ps.length → (streams pf).getD (sp + i) 0#32 = ps.getD i 0#32)
    (hr : ∀ i, i < rs.length → (streams rf).getD (sr + i) 0#32 = rs.getD i 0#32) :
    (symSwap pf rf sp sr ps.length).map (SymOp.toBioIoOp streams) = swapOps pf rf ps rs := by
  unfold symSwap swapOps
  have hEq :
      (((List.range ps.length).map fun i =>
          [SymOp.push pf (sp + i), SymOp.pop rf (sr + i)]).flatten).map
          (SymOp.toBioIoOp streams) =
      ((List.range ps.length).map fun i =>
        [BioIoOp.fifoPush pf ((streams pf).getD (sp + i) 0#32),
         BioIoOp.fifoPop rf ((streams rf).getD (sr + i) 0#32)]).flatten := by
    rw [List.map_flatten, List.map_map]
    rfl
  rw [hEq]
  congr 1
  apply List.ext_getElem
  · simp [hLen]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    have hir : i < rs.length := by omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
    rw [hp i hi1, hr i hir]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hir, Option.getD_some]

/-! ## 3. The 5 Concrete Certified Epochs & `ops` Matching Lemmas -/

theorem shQuiet_of_hbPost_eq (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (hEq : ∀ fid, spec.totalRd fid = spec.totalWr fid) (hNoAny : spec.pushAny3 = none)
    (sh : BioSharedState) (h : HBPost spec streams sh) : ShQuiet sh := by
  rcases h with ⟨h02, h3, hev⟩
  refine ⟨fun fid => ?_, hev⟩
  have hdrop : ∀ f, ((streams f).take (spec.totalWr f)).drop (spec.totalRd f) = [] := fun f =>
    List.drop_eq_nil_of_le (by rw [List.length_take, hEq f]; exact Nat.min_le_left _ _)
  by_cases h3f : fid = 3
  · subst h3f
    rw [hNoAny] at h3
    exact h3.trans (hdrop 3)
  · exact (h02 fid h3f).trans (hdrop fid)

theorem hbPre_of_shQuiet (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (hInit0 : ∀ fid, spec.initWr fid = 0) (sh : BioSharedState) (h : ShQuiet sh) :
    HBPre spec streams sh :=
  ⟨fun fid => by rw [h.1 fid, hInit0 fid]; rfl, h.2⟩

theorem noHalt_of_symOps (spec : HBSpec) (streams : FifoId → List (BitVec 32))
    (hNo : ∀ c : CoreId, (spec.ops c).all (fun op => op != .halt) = true) :
    ∀ cid op, op ∈ (spec.ops cid).map (SymOp.toBioIoOp streams) → op ≠ .halt := by
  intro cid op hmem
  rcases List.mem_map.mp hmem with ⟨sop, hsop, rfl⟩
  have hne : (sop != .halt) = true := List.all_eq_true.mp (hNo cid) sop hsop
  cases sop <;> simp [SymOp.toBioIoOp] at hne ⊢

noncomputable def ep1Streams (rWords : List (BitVec 32)) (cmdHi21 : BitVec 32)
    (ymx21 ypx21 e21 h21 : List (BitVec 32)) : FifoId → List (BitVec 32)
  | ⟨0, _⟩ => rWords ++ [cmdHi21] ++ rot7 ypx21
  | ⟨1, _⟩ => [cmdHi21] ++ rot7 ymx21
  | ⟨2, _⟩ => rWords ++ e21
  | ⟨3, _⟩ => h21

noncomputable def mkEp1 (rWords : List (BitVec 32)) (cmdHi21 : BitVec 32)
    (ymx21 ypx21 e21 h21 : List (BitVec 32))
    (hr : rWords.length = 8) (hymx : ymx21.length = 8) (hypx : ypx21.length = 8)
    (he21 : e21.length = 8) (hh21 : h21.length = 8) : KahnEpoch :=
  hbEpoch_of_check ep1Spec (ep1Streams rWords cmdHi21 ymx21 ypx21 e21 h21) ep1Spec_hb_ok fun fid =>
    by
    have hm := ep1Spec_meta
    have hrx := rot7_length hymx
    have hry := rot7_length hypx
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => change ep1Spec.totalWr 0 ≤ _; rw [hm.1]; simp [ep1Streams, hr, hry]
    | 1, _ => change ep1Spec.totalWr 1 ≤ _; rw [hm.2.1]; simp [ep1Streams, hrx]
    | 2, _ => change ep1Spec.totalWr 2 ≤ _; rw [hm.2.2.1]; simp [ep1Streams, hr, he21]
    | 3, _ => change ep1Spec.totalWr 3 ≤ _; rw [hm.2.2.2.1]; simp [ep1Streams, hh21]

noncomputable def epLoDblStreams (cmdLo : BitVec 32)
    (X Y M0 M1 C F G Xd Yd A B Gneg F' H' Eneg : List (BitVec 32)) : FifoId → List (BitVec 32)
  | ⟨0, _⟩ => [cmdLo] ++ rot7 Y ++ rot7 M1 ++ rot7 B ++ F'
  | ⟨1, _⟩ => [cmdLo] ++ rot7 X ++ rot7 M0 ++ rot7 A ++ Gneg ++ Eneg
  | ⟨2, _⟩ => C ++ F ++ rot7 Xd ++ rot7 Gneg
  | ⟨3, _⟩ => [cmdLo] ++ G ++ rot7 Yd ++ rot7 H'

noncomputable def mkEpLoDbl (cmdLo : BitVec 32)
    (X Y M0 M1 C F G Xd Yd A B Gneg F' H' Eneg : List (BitVec 32))
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8) (hM1 : M1.length = 8)
    (hC : C.length = 8) (hF : F.length = 8) (hG : G.length = 8)
    (hXd : Xd.length = 8) (hYd : Yd.length = 8) (hA : A.length = 8) (hB : B.length = 8)
    (hGn : Gneg.length = 8) (hF' : F'.length = 8) (hH' : H'.length = 8)
    (hEn : Eneg.length = 8) : KahnEpoch :=
  hbEpoch_of_check epLoDblSpec
    (epLoDblStreams cmdLo X Y M0 M1 C F G Xd Yd A B Gneg F' H' Eneg) epLoDblSpec_hb_ok fun fid => by
    have hm := epLoDblSpec_meta
    have := rot7_length hX
    have := rot7_length hY
    have := rot7_length hM0
    have := rot7_length hM1
    have := rot7_length hXd
    have := rot7_length hYd
    have := rot7_length hA
    have := rot7_length hB
    have := rot7_length hGn
    have := rot7_length hH'
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => change epLoDblSpec.totalWr 0 ≤ _; rw [hm.1]; simp [epLoDblStreams, *]
    | 1, _ => change epLoDblSpec.totalWr 1 ≤ _; rw [hm.2.1]; simp [epLoDblStreams, *]
    | 2, _ => change epLoDblSpec.totalWr 2 ≤ _; rw [hm.2.2.1]; simp [epLoDblStreams, *]
    | 3, _ => change epLoDblSpec.totalWr 3 ≤ _; rw [hm.2.2.2.1]; simp [epLoDblStreams, *]

noncomputable def epHiStreams (cmdHi : BitVec 32)
    (X Y M0 M1 E H C F G : List (BitVec 32)) : FifoId → List (BitVec 32)
  | ⟨0, _⟩ => [cmdHi] ++ rot7 Y ++ rot7 M1 ++ E
  | ⟨1, _⟩ => [cmdHi] ++ rot7 X ++ rot7 M0 ++ H
  | ⟨2, _⟩ => C ++ F
  | ⟨3, _⟩ => [cmdHi] ++ G

noncomputable def mkEpHi (cmdHi : BitVec 32)
    (X Y M0 M1 E H C F G : List (BitVec 32))
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8) (hM1 : M1.length = 8)
    (hE : E.length = 8) (hH : H.length = 8) (hC : C.length = 8) (hF : F.length = 8)
    (hG : G.length = 8) : KahnEpoch :=
  hbEpoch_of_check epHiSpec (epHiStreams cmdHi X Y M0 M1 E H C F G) epHiSpec_hb_ok fun fid => by
    have hm := epHiSpec_meta
    have := rot7_length hX
    have := rot7_length hY
    have := rot7_length hM0
    have := rot7_length hM1
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => change epHiSpec.totalWr 0 ≤ _; rw [hm.1]; simp [epHiStreams, *]
    | 1, _ => change epHiSpec.totalWr 1 ≤ _; rw [hm.2.1]; simp [epHiStreams, *]
    | 2, _ => change epHiSpec.totalWr 2 ≤ _; rw [hm.2.2.1]; simp [epHiStreams, *]
    | 3, _ => change epHiSpec.totalWr 3 ≤ _; rw [hm.2.2.2.1]; simp [epHiStreams, *]

noncomputable def epLoFinalStreams (cmdLo : BitVec 32)
    (X Y M0 M1 C F G : List (BitVec 32)) : FifoId → List (BitVec 32)
  | ⟨0, _⟩ => [cmdLo] ++ rot7 Y ++ rot7 M1
  | ⟨1, _⟩ => [cmdLo] ++ rot7 X ++ rot7 M0
  | ⟨2, _⟩ => C ++ F
  | ⟨3, _⟩ => [cmdLo] ++ G

noncomputable def mkEpLoFinal (cmdLo : BitVec 32)
    (X Y M0 M1 C F G : List (BitVec 32))
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8) (hM1 : M1.length = 8)
    (hC : C.length = 8) (hF : F.length = 8) (hG : G.length = 8) : KahnEpoch :=
  hbEpoch_of_check epLoFinalSpec (epLoFinalStreams cmdLo X Y M0 M1 C F G) epLoFinalSpec_hb_ok
    fun fid => by
      have hm := epLoFinalSpec_meta
      have := rot7_length hX
      have := rot7_length hY
      have := rot7_length hM0
      have := rot7_length hM1
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => change epLoFinalSpec.totalWr 0 ≤ _; rw [hm.1]; simp [epLoFinalStreams, *]
      | 1, _ => change epLoFinalSpec.totalWr 1 ≤ _; rw [hm.2.1]; simp [epLoFinalStreams, *]
      | 2, _ => change epLoFinalSpec.totalWr 2 ≤ _; rw [hm.2.2.1]; simp [epLoFinalStreams, *]
      | 3, _ => change epLoFinalSpec.totalWr 3 ≤ _; rw [hm.2.2.2.1]; simp [epLoFinalStreams, *]

noncomputable def sgStreamsAux :
    Nat → BitVec 32 → BitVec 32 → BitVec 32 →
    List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
    List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  | 0, _, _, _, _, _, _, _ => ([], [], [], [])
  | k + 1, m, f0, g0, f, g, d, e =>
    let (m', _, _, u, v, q, r) := c2SwarRoundMat false m f0 g0
    let n := ed4SgN (k + 1)
    let f0' := sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
    let g0' := sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
    let f' := sgUpdateFg u v (f.take (n + 1)) (g.take (n + 1)) ++ f.drop (n + 1)
    let g' := sgUpdateFg q r (f.take (n + 1)) (g.take (n + 1)) ++ g.drop (n + 1)
    let d' := sgUpdateDeBv u v d e
    let e' := sgUpdateDeBv q r d e
    let (s0, s1, s2, s3) := sgStreamsAux k m' f0' g0' f' g' d' e'
    ([u, v] ++ e' ++ s0, [q, r] ++ d' ++ s1, [f0', g0'] ++ s2, [u, v, q, r] ++ s3)

theorem sgStreamsAux_lens :
    ∀ (k : Nat) (m f0 g0 : BitVec 32) (f g d e : List (BitVec 32)),
      d.length = 8 → e.length = 8 →
      let (s0, s1, s2, s3) := sgStreamsAux k m f0 g0 f g d e
      s0.length = 10 * k ∧ s1.length = 10 * k ∧ s2.length = 2 * k ∧ s3.length = 4 * k
  | 0, _, _, _, _, _, _, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | k + 1, m, f0, g0, f, g, d, e, hd, he => by
    unfold sgStreamsAux
    rcases hm : c2SwarRoundMat false m f0 g0 with ⟨m', _, _, u, v, q, r⟩
    dsimp only
    let n := ed4SgN (k + 1)
    let f0' := sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
    let g0' := sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
    let f' := sgUpdateFg u v (f.take (n + 1)) (g.take (n + 1)) ++ f.drop (n + 1)
    let g' := sgUpdateFg q r (f.take (n + 1)) (g.take (n + 1)) ++ g.drop (n + 1)
    let d' := sgUpdateDeBv u v d e
    let e' := sgUpdateDeBv q r d e
    have hd' : d'.length = 8 := sgUpdateDeBv_len' u v hd he
    have he' : e'.length = 8 := sgUpdateDeBv_len' q r hd he
    have ih := sgStreamsAux_lens k m' f0' g0' f' g' d' e' hd' he'
    change let (s0, s1, s2, s3) := sgStreamsAux k m' f0' g0' f' g' d' e';
      ([u, v] ++ e' ++ s0).length = 10 * (k + 1) ∧ ([q, r] ++ d' ++ s1).length = 10 * (k + 1) ∧
      ([f0', g0'] ++ s2).length = 2 * (k + 1) ∧ ([u, v, q, r] ++ s3).length = 4 * (k + 1)
    rcases hs : sgStreamsAux k m' f0' g0' f' g' d' e' with ⟨s0, s1, s2, s3⟩
    rw [hs] at ih
    simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

noncomputable def epPhase45Streams (zf s0 s1 s2 s3 : List (BitVec 32))
    (u20 v20 fSign : BitVec 32) (d20 zInv xRaw yRaw encR : List (BitVec 32)) :
    FifoId → List (BitVec 32)
  | ⟨0, _⟩ => c2ConstInv2Words ++ s0 ++ [u20, v20] ++ zInv
  | ⟨1, _⟩ => c2ConstInv2Words ++ s1 ++ zInv
  | ⟨2, _⟩ => s2 ++ d20 ++ xRaw ++ encR
  | ⟨3, _⟩ => zf ++ s3 ++ [u20, v20, fSign] ++ yRaw

noncomputable def mkEpPhase45 (zf s0 s1 s2 s3 : List (BitVec 32))
    (u20 v20 fSign : BitVec 32) (d20 zInv xRaw yRaw encR : List (BitVec 32))
    (hzf : zf.length = 8) (hs0 : s0.length = 190) (hs1 : s1.length = 190)
    (hs2 : s2.length = 38) (hs3 : s3.length = 76) (hd20 : d20.length = 8)
    (hzInv : zInv.length = 8) (hxRaw : xRaw.length = 8) (hyRaw : yRaw.length = 8)
    (hencR : encR.length = 8) : KahnEpoch :=
  hbEpoch_of_check epPhase45Spec
    (epPhase45Streams zf s0 s1 s2 s3 u20 v20 fSign d20 zInv xRaw yRaw encR)
    epPhase45Spec_hb_ok fun fid => by
      have hm := epPhase45Spec_meta
      have he0 : c2ConstInv2Words.length = 8 := rfl
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ =>
        have h0 : (⟨0, by omega⟩ : FifoId) = 0 := rfl
        rw [h0, hm.1]
        simp [epPhase45Streams, *]
      | 1, _ =>
        have h1 : (⟨1, by omega⟩ : FifoId) = 1 := rfl
        rw [h1, hm.2.1]
        simp [epPhase45Streams, *]
      | 2, _ =>
        have h2 : (⟨2, by omega⟩ : FifoId) = 2 := rfl
        rw [h2, hm.2.2.1]
        simp [epPhase45Streams, *]
      | 3, _ =>
        have h3 : (⟨3, by omega⟩ : FifoId) = 3 := rfl
        rw [h3, hm.2.2.2.1]
        simp [epPhase45Streams, *]

/-! ## 4. Per-Epoch `commProj` Matching Lemmas -/

theorem ep1_ops_match (rWords : List (BitVec 32)) (idx21 : Fin 32)
    (ymx21 ypx21 e21 h21 : List (BitVec 32))
    (hr : rWords.length = 8) (hymx : ymx21.length = 8) (hypx : ypx21.length = 8)
    (he21 : e21.length = 8) (hh21 : h21.length = 8) :
    let cmd := mkCombCmd 1 idx21 false
    let ep := mkEp1 rWords cmd ymx21 ypx21 e21 h21 hr hymx hypx he21 hh21
    ep.ops 0 = popOps 0 rWords ++ pushOps 2 rWords ++ [.evWait 64#32, .evClr 64#24,
      .fifoPop 0 cmd] ++
      swapOps 1 0 (rot7 ymx21) (rot7 ypx21) ++ pushOps 2 e21 ++ [.evSet 1#24] ∧
    ep.ops 1 = [.evWait 128#32, .evClr 128#24, .fifoPop 1 cmd] ++
      swapOps 0 1 (rot7 ypx21) (rot7 ymx21) ++ pushOps 3 h21 ∧
    ep.ops 2 = popOps 2 rWords ++ [.fifoPush 0 cmd, .fifoPush 1 cmd, .evSet 192#24,
      .evWait 4#32, .evClr 4#24] ∧
    ep.ops 3 = [.evWait 1#32, .evClr 1#24] ++ popOps 2 e21 ++ popOps 3 h21 ++ [.evSet 4#24] := by
  intro cmd ep
  let st := ep1Streams rWords cmd ymx21 ypx21 e21 h21
  have hrx := rot7_length hymx
  have hry := rot7_length hypx
  have h0_r : ∀ i, i < rWords.length → (st 0).getD (0 + i) 0#32 = rWords.getD i 0#32 := fun i hi =>
    by
    simp only [Nat.zero_add, st, ep1Streams]
    rw [List.append_assoc, getD_append_left hi]
  have h0_c : (st 0).getD 8 0#32 = cmd := by
    simp [st, ep1Streams, hr]
  have h0_y : ∀ i, i < (rot7 ypx21).length → (st 0).getD (9 + i) 0#32 = (rot7 ypx21).getD i 0#32 :=
    fun i _ => by
      simp only [st, ep1Streams]
      rw [getD_append_right (by simp [hr])]
      simp [hr]
  have h1_c : (st 1).getD 0 0#32 = cmd := rfl
  have h1_x : ∀ i, i < (rot7 ymx21).length → (st 1).getD (1 + i) 0#32 = (rot7 ymx21).getD i 0#32 :=
    fun i _ => by
      simp only [st, ep1Streams]
      rw [getD_append_right (by simp)]
      simp
  have h2_r : ∀ i, i < rWords.length → (st 2).getD (0 + i) 0#32 = rWords.getD i 0#32 := fun i hi =>
    by
    simp only [Nat.zero_add, st, ep1Streams, getD_append_left hi]
  have h2_e : ∀ i, i < e21.length → (st 2).getD (8 + i) 0#32 = e21.getD i 0#32 := fun i _ => by
    simp only [st, ep1Streams]
    rw [getD_append_right (by omega), hr, Nat.add_sub_cancel_left]
  have h3_h : ∀ i, i < h21.length → (st 3).getD (0 + i) 0#32 = h21.getD i 0#32 := fun i _ => by
    simp only [Nat.zero_add]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ep.ops 0 = (ep1Spec.ops 0).map (SymOp.toBioIoOp st) from hbEpoch_ops .., ep1Spec_ops]
    unfold ep1Ops symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h0_c,
      show (1#32 <<< (6 : Fin 10).val : BitVec 32) = 64#32 from rfl,
      show (1#24 <<< (6 : Fin 10).val : BitVec 24) = 64#24 from rfl,
      show bitsMask24 [0] = 1#24 from rfl]
    rw [show (symRangePop 0 0 8).map (SymOp.toBioIoOp st) = popOps 0 rWords from
        hr ▸ symRangePop_toOps st 0 0 rWords h0_r,
      show (symRangePush 2 0 8).map (SymOp.toBioIoOp st) = pushOps 2 rWords from
        hr ▸ symRangePush_toOps st 2 0 rWords h2_r,
      show (symSwap 1 0 1 9 8).map (SymOp.toBioIoOp st) = swapOps 1 0 (rot7 ymx21) (rot7 ypx21) from
        hrx ▸ symSwap_toOps st 1 0 1 9 (rot7 ymx21) (rot7 ypx21) (by omega) h1_x h0_y,
      show (symRangePush 2 8 8).map (SymOp.toBioIoOp st) = pushOps 2 e21 from
        he21 ▸ symRangePush_toOps st 2 8 e21 h2_e]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 1 = (ep1Spec.ops 1).map (SymOp.toBioIoOp st) from hbEpoch_ops .., ep1Spec_ops]
    unfold ep1Ops symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h1_c,
      show (1#32 <<< (7 : Fin 10).val : BitVec 32) = 128#32 from rfl,
      show (1#24 <<< (7 : Fin 10).val : BitVec 24) = 128#24 from rfl]
    rw [show (symSwap 0 1 9 1 8).map (SymOp.toBioIoOp st) =
      swapOps 0 1 (rot7 ypx21) (rot7 ymx21) from
        hry ▸ symSwap_toOps st 0 1 9 1 (rot7 ypx21) (rot7 ymx21) (by omega) h0_y h1_x,
      show (symRangePush 3 0 8).map (SymOp.toBioIoOp st) = pushOps 3 h21 from
        hh21 ▸ symRangePush_toOps st 3 0 h21 h3_h]
    simp only [List.cons_append, List.nil_append]
  · rw [show ep.ops 2 = (ep1Spec.ops 2).map (SymOp.toBioIoOp st) from hbEpoch_ops .., ep1Spec_ops]
    unfold ep1Ops symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h0_c, h1_c,
      show bitsMask24 [6, 7] = 192#24 from rfl,
      show (1#32 <<< (2 : Fin 10).val : BitVec 32) = 4#32 from rfl,
      show (1#24 <<< (2 : Fin 10).val : BitVec 24) = 4#24 from rfl]
    rw [show (symRangePop 2 0 8).map (SymOp.toBioIoOp st) = popOps 2 rWords from
        hr ▸ symRangePop_toOps st 2 0 rWords h2_r]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 3 = (ep1Spec.ops 3).map (SymOp.toBioIoOp st) from hbEpoch_ops .., ep1Spec_ops]
    unfold ep1Ops symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp,
      show (1#32 <<< (0 : Fin 10).val : BitVec 32) = 1#32 from rfl,
      show (1#24 <<< (0 : Fin 10).val : BitVec 24) = 1#24 from rfl,
      show bitsMask24 [2] = 4#24 from rfl]
    rw [show (symRangePop 2 8 8).map (SymOp.toBioIoOp st) = popOps 2 e21 from
        he21 ▸ symRangePop_toOps st 2 8 e21 h2_e,
      show (symRangePop 3 0 8).map (SymOp.toBioIoOp st) = popOps 3 h21 from
        hh21 ▸ symRangePop_toOps st 3 0 h21 h3_h]

theorem commProj_c0PtDbl {X A B Gneg F' Eneg : List (BitVec 32)}
    (hX : X.length = 8) (hA : A.length = 8) (hB : B.length = 8)
    (hG : Gneg.length = 8) (_hF : F'.length = 8) (_hE : Eneg.length = 8) :
    commProj (c0PtDblTr X A B Gneg F' Eneg) =
      pushOps 2 (rot7 X) ++ [.evSet 1#24] ++ swapOps 1 0 (rot7 A) (rot7 B) ++
      [.fifoPush 2 (Gneg.getD 7 0#32)] ++
      ((List.range 7).map fun i =>
        [BioIoOp.fifoPush 1 (Gneg.getD i 0#32), .fifoPush 2 (Gneg.getD i 0#32)]).flatten ++
      [.fifoPush 1 (Gneg.getD 7 0#32)] ++ popOps 0 F' ++
      [.evWait 4#32, .evClr 4#24] ++ popOps 1 Eneg ++ [.evSet 16#24] := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := list_eq8 hX
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ := list_eq8 hG
  unfold c0PtDblTr
  simp only [commProj_append, commProj_c0PushX18N, commProj_feSqr, commProj_feSubBaFifo 1 0 hA hB,
    commProj_c0PopX16, commProj_c0Mul032, commProj_flatten_map, List.append_nil,
    show commProj c0WaitEv2Tr = [.evWait 4#32, .evClr 4#24] from rfl]
  have hEn : (Eneg.map fun w => commProj [(0x700#32, .fifoPop 1 w), (0x702#32, .pure),
      (0x704#32, .pure), (0x706#32, .pure), (0x708#32, .pure)]).flatten = popOps 1 Eneg := by
    clear hA hB _hF _hE
    induction Eneg with
    | nil => rfl
    | cons w r ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl
  rw [hEn]
  have hG7 :
      (([g0, g1, g2, g3, g4, g5, g6].map fun w =>
          commProj [(0x6e6#32, .pure), (0x6e8#32, .fifoPush 1 w), (0x6ea#32, .fifoPush 2 w),
            (0x6ec#32, .pure), (0x6ee#32, .pure), (0x6f0#32, .pure)]).flatten) =
      ((List.range 7).map fun i =>
        [BioIoOp.fifoPush 1 ([g0, g1, g2, g3, g4, g5, g6, g7].getD i 0#32),
         .fifoPush 2 ([g0, g1, g2, g3, g4, g5, g6, g7].getD i 0#32)]).flatten := rfl
  rw [hG7]
  simp only [rot7, pushOps, commProj_cons_pure, commProj_cons_push, commProj_cons_evSet,
    commProj_nil, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem commProj_c1PtDbl {Y A Gneg : List (BitVec 32)}
    (hY : Y.length = 8) (hA : A.length = 8) (_hG : Gneg.length = 8) :
    let B := reduce512_8 (win4Mul16 Y Y)
    let H' := pfAdd8 B A
    commProj (c1PtDblTr Y A Gneg) =
      pushOps 3 (rot7 Y) ++ [.evSet 2#24] ++ swapOps 0 1 (rot7 B) (rot7 A) ++
      popOps 1 Gneg ++ [.evSet 4#24] ++ pushOps 3 (rot7 H') := by
  intro B H'
  have hB : B.length = 8 := mul8_len' hY hY
  have hH' : H'.length = 8 := pfAdd8_len' hB hA
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := list_eq8 hY
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hHeq⟩ := list_eq8 hH'
  have hB' : (reduce512_8 (win4Mul16 [y0, y1, y2, y3, y4, y5, y6, y7]
      [y0, y1, y2, y3, y4, y5, y6, y7])).length = 8 := hB
  unfold c1PtDblTr c1PtDblEval
  dsimp only
  have hHeq' : pfAdd8 (reduce512_8 (win4Mul16 [y0, y1, y2, y3, y4, y5, y6, y7]
      [y0, y1, y2, y3, y4, y5, y6, y7])) A = [h0, h1, h2, h3, h4, h5, h6, h7] := hHeq
  rw [hHeq', show H' = [h0, h1, h2, h3, h4, h5, h6, h7] from hHeq]
  simp only [commProj_append, commProj_c1PushX19S1, commProj_feSqr, commProj_purePcs,
    commProj_feAddFifo 0 1 hB' hA, commProj_c1PopX17, commProj_feMul,
    List.append_nil]
  simp only [rot7, pushOps, commProj_cons_pure, commProj_cons_push, commProj_cons_evSet,
    commProj_nil, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem commProj_c2SubPopX18PushX16 {cDbl Gneg : List (BitVec 32)}
    (hC : cDbl.length = 8) (hG : Gneg.length = 8) :
    let F' := pfSub8 cDbl Gneg
    commProj (c2SubPopX18PushX16Tr cDbl Gneg) =
      [.fifoPop 2 (Gneg.getD 7 0#32)] ++
      ((List.range 7).map fun i =>
        [BioIoOp.fifoPop 2 (Gneg.getD i 0#32), .fifoPush 0 (F'.getD i 0#32)]).flatten ++
      [.fifoPush 0 (F'.getD 7 0#32)] := by
  intro F'
  have hF' : F'.length = 8 := pfSub8_len' hC hG
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, hFeq⟩ := list_eq8 hF'
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ := list_eq8 hG
  unfold c2SubPopX18PushX16Tr
  have hFeq' : pfSub8 cDbl [g0, g1, g2, g3, g4, g5, g6, g7] = [f0, f1, f2, f3, f4, f5, f6, f7] :=
    hFeq
  rw [hFeq', show F' = [f0, f1, f2, f3, f4, f5, f6, f7] from hFeq]
  simp only [commProj_append, commProj_purePcs, commProj_cons_pure, commProj_cons_pop,
    commProj_cons_push, commProj_nil, List.nil_append, List.append_assoc,
    List.cons_append]
  rfl

theorem commProj_c3AddX18X19 {X Y : List (BitVec 32)}
    (hX : X.length = 8) (hY : Y.length = 8) :
    commProj (c3AddX18X19Tr X Y) =
      ((List.range 8).map fun i =>
        [BioIoOp.fifoPop 2 ((rot7 X).getD i 0#32),
         BioIoOp.fifoPop 3 ((rot7 Y).getD i 0#32)]).flatten := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := list_eq8 hX
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := list_eq8 hY
  unfold c3AddX18X19Tr
  simp only [commProj_append, commProj_purePcs, commProj_cons_pop,
    List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
  rfl

theorem commProj_c3SubPopX19PushX17 {S H' : List (BitVec 32)}
    (hS : S.length = 8) (hH : H'.length = 8) :
    let Eneg := pfSub8 S H'
    commProj (c3SubPopX19PushX17Tr S H') =
      [.fifoPop 3 (H'.getD 7 0#32)] ++
      ((List.range 7).map fun i =>
        [BioIoOp.fifoPop 3 (H'.getD i 0#32), .fifoPush 1 (Eneg.getD i 0#32)]).flatten ++
      [.fifoPush 1 (Eneg.getD 7 0#32)] := by
  intro Eneg
  have hE : Eneg.length = 8 := pfSub8_len' hS hH
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, hEeq⟩ := list_eq8 hE
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := list_eq8 hH
  unfold c3SubPopX19PushX17Tr
  have hEeq' : pfSub8 S [h0, h1, h2, h3, h4, h5, h6, h7] = [e0, e1, e2, e3, e4, e5, e6, e7] := hEeq
  rw [hEeq', show Eneg = [e0, e1, e2, e3, e4, e5, e6, e7] from hEeq]
  simp only [commProj_append, commProj_purePcs, commProj_cons_pure, commProj_cons_pop,
    commProj_cons_push, commProj_nil, List.nil_append, List.append_assoc,
    List.cons_append]
  rfl

theorem commProj_c0Madd (h : Fin 2) (m : C0MaddIn) (X : List (BitVec 32))
    (hX : X.length = 8) (hm : m.Valid) :
    let U0 := if m.neg then pfAdd8 X m.Y else pfSub8 m.Y X
    let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 h m.idx))
    let E := if m.neg then pfAdd8 M0 m.M1 else pfSub8 m.M1 M0
    commProj (c0MaddInTr h m X) =
      [.evWait 64#32, .evClr 64#24, .fifoPop 0 (mkCombCmd h m.idx m.neg)] ++
      swapOps 1 0 (rot7 X) (rot7 m.Y) ++ swapOps 1 0 (rot7 M0) (rot7 m.M1) ++
      (if h.val = 1 then pushOps 0 E ++ [.evSet 1#24] else []) ++
      [.evWait 4#32, .evClr 4#24] ++ popOps 2 m.F ++ [.evSet 16#24] := by
  intro U0 M0 E
  have hU0 : U0.length = 8 := by
    dsimp only [U0]
    cases m.neg
    · exact pfSub8_len' hm.1 hX
    · exact pfAdd8_len' hX hm.1
  have hM0 : M0.length = 8 := mul8_len' hU0 (coreTblWords_len 0 h m.idx rfl)
  unfold c0MaddInTr c0MaddTr
  dsimp only
  rw [cmd_c0_eq_mk]
  have hOpt :
      commProj (if h.val = 1 then
        (0x67e#32, BioIoOp.pure) ::
        (E.map fun w => [(0x680#32, .pure), (0x682#32, .fifoPush 0 w), (0x684#32, .pure),
          (0x686#32, .pure), (0x688#32, .pure)]).flatten ++
        [(0x68a#32, .pure), (0x68c#32, .evSet 1#24)]
      else []) = (if h.val = 1 then pushOps 0 E ++ [.evSet 1#24] else []) := by
    split
    · rw [List.cons_append, commProj_cons_pure, commProj_append, commProj_flatten_map]
      have hPush : (E.map fun w => commProj [(0x680#32, BioIoOp.pure), (0x682#32, .fifoPush 0 w),
          (0x684#32, .pure), (0x686#32, .pure), (0x688#32, .pure)]).flatten = pushOps 0 E := by
        clear hU0 hM0 hm hX
        induction E with
        | nil => rfl
        | cons w r ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl
      rw [hPush]
      rfl
    · rfl
  dsimp only [U0, M0, E] at hM0 hOpt ⊢
  simp only [commProj_append, commProj_c0AddSubCt m.neg hX hm.1, commProj_c0TblA2,
    commProj_feMul, commProj_c0AddSubCt m.neg hM0 hm.2.1, commProj_feMulAFifo 0 hm.2.2,
    hOpt,
    show commProj (c0WaitEvTr 64#32) = [.evWait 64#32, .evClr 64#24] from rfl,
    show commProj c0WaitEv2Tr = [.evWait 4#32, .evClr 4#24] from rfl,
    show mulAFifoId 0 = 2 from rfl, show mulAFifoEv 0 = 16#24 from rfl,
    List.append_nil]
  simp only [commProj_cons_pure, commProj_cons_pop, commProj_nil,
    List.append_assoc, List.cons_append, List.nil_append]

theorem commProj_c1Madd (h : Fin 2) (m : C1MaddIn) (Y : List (BitVec 32))
    (hY : Y.length = 8) (hm : m.Valid) :
    let U1 := if m.neg then pfSub8 m.X Y else pfAdd8 Y m.X
    let M1 := reduce512_8 (win4Mul16 U1 (coreTblWords 1 h m.idx))
    let H := if m.neg then pfSub8 m.M0 M1 else pfAdd8 M1 m.M0
    commProj (c1MaddInTr h m Y) =
      [.evWait 128#32, .evClr 128#24, .fifoPop 1 (mkCombCmd h m.idx m.neg)] ++
      swapOps 0 1 (rot7 Y) (rot7 m.X) ++ swapOps 0 1 (rot7 M1) (rot7 m.M0) ++
      (if h.val = 1 then pushOps 1 H ++ [.evSet 2#24] else []) ++
      [.evWait 256#32, .evClr 256#24] ++ popOps 3 m.gEff ++ [.evSet 32#24] := by
  intro U1 M1 H
  have hU1 : U1.length = 8 := by
    dsimp only [U1]
    cases m.neg
    · exact pfAdd8_len' hY hm.1
    · exact pfSub8_len' hm.1 hY
  have hM1 : M1.length = 8 := mul8_len' hU1 (coreTblWords_len 1 h m.idx rfl)
  have hH : H.length = 8 := by
    dsimp only [H]
    cases m.neg
    · exact pfAdd8_len' hM1 hm.2.1
    · exact pfSub8_len' hm.2.1 hM1
  unfold c1MaddInTr c1MaddTr c1MaddEval
  dsimp only
  rw [cmd_c1_eq_mk]
  have hPushOpt :
      commProj (if h.val = 1 then c1MaddPushHTr H else []) =
        (if h.val = 1 then pushOps 1 H ++ [.evSet 2#24] else []) := by
    split
    · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hHeq⟩ := list_eq8 hH
      rw [hHeq]
      rfl
    · rfl
  dsimp only [U1, M1, H] at hM1 hPushOpt ⊢
  simp only [commProj_append, commProj_purePcs, commProj_c1AddSubCt m.neg hY hm.1,
    commProj_feMul, commProj_c1AddSubCt m.neg hM1 hm.2.1, commProj_feMulAFifo 1 hm.2.2,
    hPushOpt,
    show commProj (c1WaitEvTr 128#32) = [.evWait 128#32, .evClr 128#24] from rfl,
    show commProj (c1WaitEvTr 256#32) = [.evWait 256#32, .evClr 256#24] from rfl,
    show mulAFifoId 1 = 3 from rfl, show mulAFifoEv 1 = 32#24 from rfl,
    List.append_nil, List.nil_append]
  simp only [commProj_cons_pure, commProj_cons_pop, commProj_nil,
    List.append_assoc, List.cons_append, List.nil_append]

theorem commProj_c2Madd (neg isHi hasNext nextIsHi : Bool)
    {zVals cVals : List (BitVec 32)} (hc : cVals.length = 8) :
    let dVals := pfDbl8 zVals
    let fEff := if neg then pfAdd8 dVals cVals else pfSub8 dVals cVals
    let gEff := if neg then pfSub8 dVals cVals else pfAdd8 dVals cVals
    commProj (c2MaddTr neg isHi hasNext nextIsHi zVals cVals) =
      popOps 2 cVals ++ pushOps 2 fEff ++ [.evSet 4#24] ++ pushOps 3 gEff ++ [.evSet 256#24,
        .evWait 16#32, .evClr 16#24, .evWait 32#32, .evClr 32#24] ++
      (if isHi then [.evWait 8#32, .evClr 8#24] else []) := by
  intro dVals fEff gEff
  unfold c2MaddTr
  dsimp only
  have hNext : commProj (if hasNext then
      [(0xc0c#32, BioIoOp.pure), (0xc10#32, .pure)] ++ c2GetCmdTr nextIsHi ++ [(0xc12#32, .pure)]
    else []) = [] := by
    cases hasNext
    · rfl
    · simp only [↓reduceIte, commProj_append, commProj_c2GetCmd, List.append_nil]; rfl
  have hFArm : commProj (if neg then
      [(0xc2c#32, BioIoOp.pure)] ++ c2FeAddTr ++ [(0xc30#32, .pure)]
    else [(0xc24#32, .pure)] ++ c2FeSubTr ++ [(0xc28#32, .pure), (0xc2a#32, .pure)]) = [] := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, commProj_append, commProj_c2FeSub,
        List.append_nil]; rfl
    · simp only [↓reduceIte, commProj_append, commProj_c2FeAdd, List.append_nil]; rfl
  have hGArm : commProj (if neg then
      [(0xc4c#32, BioIoOp.pure)] ++ c2FeSubTr ++ [(0xc50#32, .pure)]
    else [(0xc44#32, .pure)] ++ c2FeAddTr ++ [(0xc48#32, .pure), (0xc4a#32, .pure)]) = [] := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, commProj_append, commProj_c2FeAdd,
        List.append_nil]; rfl
    · simp only [↓reduceIte, commProj_append, commProj_c2FeSub, List.append_nil]; rfl
  have hHiW : commProj (if isHi then
      [(0xc7c#32, BioIoOp.pure), (0xc7e#32, .pure)] ++ c2WaitEvTr 8#32
    else []) = (if isHi then [.evWait 8#32, .evClr 8#24] else []) := by
    cases isHi <;> rfl
  simp only [commProj_append, commProj_purePcs, commProj_c2FeDbl, hNext, commProj_c2PopX18 hc,
    hFArm, commProj_c2PushFifo, hGArm, commProj_feMul, hHiW,
    show commProj (c2WaitEvTr 16#32) = [.evWait 16#32, .evClr 16#24] from rfl,
    show commProj (c2WaitEvTr 32#32) = [.evWait 32#32, .evClr 32#24] from rfl,
    List.append_nil, List.nil_append]
  simp only [commProj_cons_pure, commProj_cons_evSet, commProj_nil,
    List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem commProj_c3MaddS1 (cmd : BitVec 32) {cOut : List (BitVec 32)} (hc : cOut.length = 8) :
    commProj (c3MaddS1Tr cmd cOut) =
      [.evWait 512#32, .evClr 512#24, .fifoPop 3 cmd] ++ pushOps 2 cOut := by
  unfold c3MaddS1Tr
  simp only [commProj_append, commProj_feMul, commProj_c3PushX18 hc,
    show commProj (c3WaitEvTr 512#32) = [.evWait 512#32, .evClr 512#24] from rfl,
    List.append_nil]
  rfl

theorem epLoDbl_ops_match (cmdLo : BitVec 32)
    (X Y M0 M1 C F G Xd Yd A B Gneg F' H' Eneg : List (BitVec 32))
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8) (hM1 : M1.length = 8)
    (hC : C.length = 8) (hF : F.length = 8) (hG : G.length = 8)
    (hXd : Xd.length = 8) (hYd : Yd.length = 8) (hA : A.length = 8) (hB : B.length = 8)
    (hGn : Gneg.length = 8) (hF' : F'.length = 8) (hH' : H'.length = 8)
    (hEn : Eneg.length = 8) :
    let ep := mkEpLoDbl cmdLo X Y M0 M1 C F G Xd Yd A B Gneg F' H' Eneg
      hX hY hM0 hM1 hC hF hG hXd hYd hA hB hGn hF' hH' hEn
    ep.ops 0 =
      [.evWait 64#32, .evClr 64#24, .fifoPop 0 cmdLo] ++ swapOps 1 0 (rot7 X) (rot7 Y) ++
      swapOps 1 0 (rot7 M0) (rot7 M1) ++ [.evWait 4#32, .evClr 4#24] ++ popOps 2 F ++
      [.evSet 16#24] ++ pushOps 2 (rot7 Xd) ++ [.evSet 1#24] ++ swapOps 1 0 (rot7 A) (rot7 B) ++
      [.fifoPush 2 (Gneg.getD 7 0#32)] ++
      ((List.range 7).map fun i =>
        [BioIoOp.fifoPush 1 (Gneg.getD i 0#32), .fifoPush 2 (Gneg.getD i 0#32)]).flatten ++
      [.fifoPush 1 (Gneg.getD 7 0#32)] ++ popOps 0 F' ++
      [.evWait 4#32, .evClr 4#24] ++ popOps 1 Eneg ++ [.evSet 16#24] ∧
    ep.ops 1 =
      [.evWait 128#32, .evClr 128#24, .fifoPop 1 cmdLo] ++ swapOps 0 1 (rot7 Y) (rot7 X) ++
      swapOps 0 1 (rot7 M1) (rot7 M0) ++ [.evWait 256#32, .evClr 256#24] ++ popOps 3 G ++
      [.evSet 32#24] ++ pushOps 3 (rot7 Yd) ++ [.evSet 2#24] ++ swapOps 0 1 (rot7 B) (rot7 A) ++
      popOps 1 Gneg ++ [.evSet 4#24] ++ pushOps 3 (rot7 H') ∧
    ep.ops 2 =
      [.fifoPush 0 cmdLo, .fifoPush 1 cmdLo, .fifoPush 3 cmdLo, .evSet 704#24] ++
      popOps 2 C ++ pushOps 2 F ++ [.evSet 4#24] ++ pushOps 3 G ++
      [.evSet 256#24, .evWait 16#32, .evClr 16#24, .evWait 32#32, .evClr 32#24,
       .evWait 8#32, .evClr 8#24, .fifoPop 2 (Gneg.getD 7 0#32)] ++
      ((List.range 7).map fun i =>
        [BioIoOp.fifoPop 2 (Gneg.getD i 0#32), .fifoPush 0 (F'.getD i 0#32)]).flatten ++
      [.fifoPush 0 (F'.getD 7 0#32), .evWait 16#32, .evClr 16#24] ∧
    ep.ops 3 =
      [.evWait 512#32, .evClr 512#24, .fifoPop 3 cmdLo] ++ pushOps 2 C ++
      [.evWait 1#32, .evClr 1#24, .evWait 2#32, .evClr 2#24] ++
      ((List.range 8).map fun i =>
        [BioIoOp.fifoPop 2 ((rot7 Xd).getD i 0#32),
         BioIoOp.fifoPop 3 ((rot7 Yd).getD i 0#32)]).flatten ++
      [.evSet 8#24, .fifoPop 3 (H'.getD 7 0#32)] ++
      ((List.range 7).map fun i =>
        [BioIoOp.fifoPop 3 (H'.getD i 0#32), .fifoPush 1 (Eneg.getD i 0#32)]).flatten ++
      [.fifoPush 1 (Eneg.getD 7 0#32)] := by
  intro ep
  let st := epLoDblStreams cmdLo X Y M0 M1 C F G Xd Yd A B Gneg F' H' Eneg
  have h00 : (st 0).getD 0 0#32 = cmdLo := rfl
  have h10 : (st 1).getD 0 0#32 = cmdLo := rfl
  have h30 : (st 3).getD 0 0#32 = cmdLo := rfl
  have hrX := rot7_length hX; have hrY := rot7_length hY
  have hrM0 := rot7_length hM0; have hrM1 := rot7_length hM1
  have hrXd := rot7_length hXd; have hrYd := rot7_length hYd
  have hrA := rot7_length hA; have hrB := rot7_length hB
  have hrGn := rot7_length hGn; have hrH' := rot7_length hH'
  have h0_Y : ∀ i, i < (rot7 Y).length → (st 0).getD (1 + i) 0#32 = (rot7 Y).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid [cmdLo] (rot7 Y) (rot7 M1 ++ rot7 B ++ F') i hi
      simpa [st, epLoDblStreams, List.append_assoc] using h
  have h0_M1 : ∀ i, i < (rot7 M1).length → (st 0).getD (9 + i) 0#32 = (rot7 M1).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid ([cmdLo] ++ rot7 Y) (rot7 M1) (rot7 B ++ F') i hi
      simpa [st, epLoDblStreams, hrY, List.append_assoc] using h
  have h0_B : ∀ i, i < (rot7 B).length → (st 0).getD (17 + i) 0#32 = (rot7 B).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid ([cmdLo] ++ rot7 Y ++ rot7 M1) (rot7 B) F' i hi
      simpa [st, epLoDblStreams, hrY, hrM1, List.append_assoc] using h
  have h0_F' : ∀ i, i < F'.length → (st 0).getD (25 + i) 0#32 = F'.getD i 0#32 := fun i _ => by
    simp only [st, epLoDblStreams]
    rw [getD_append_right (by simp [hrY, hrM1, hrB])]
    simp [hrY, hrM1, hrB]
  have h1_X : ∀ i, i < (rot7 X).length → (st 1).getD (1 + i) 0#32 = (rot7 X).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid [cmdLo] (rot7 X) (rot7 M0 ++ rot7 A ++ Gneg ++ Eneg) i hi
      simpa [st, epLoDblStreams, List.append_assoc] using h
  have h1_M0 : ∀ i, i < (rot7 M0).length → (st 1).getD (9 + i) 0#32 = (rot7 M0).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid ([cmdLo] ++ rot7 X) (rot7 M0) (rot7 A ++ Gneg ++ Eneg) i hi
      simpa [st, epLoDblStreams, hrX, List.append_assoc] using h
  have h1_A : ∀ i, i < (rot7 A).length → (st 1).getD (17 + i) 0#32 = (rot7 A).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid ([cmdLo] ++ rot7 X ++ rot7 M0) (rot7 A) (Gneg ++ Eneg) i hi
      simpa [st, epLoDblStreams, hrX, hrM0, List.append_assoc] using h
  have h1_Gn : ∀ i, i < Gneg.length → (st 1).getD (25 + i) 0#32 = Gneg.getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid ([cmdLo] ++ rot7 X ++ rot7 M0 ++ rot7 A) Gneg Eneg i hi
      simpa [st, epLoDblStreams, hrX, hrM0, hrA, List.append_assoc] using h
  have h1_En : ∀ i, i < Eneg.length → (st 1).getD (33 + i) 0#32 = Eneg.getD i 0#32 := fun i _ => by
    simp only [st, epLoDblStreams]
    rw [getD_append_right (by simp [hrX, hrM0, hrA, hGn])]
    simp [hrX, hrM0, hrA, hGn]
  have h2_C : ∀ i, i < C.length → (st 2).getD (0 + i) 0#32 = C.getD i 0#32 := fun i hi => by
    simp only [Nat.zero_add, st, epLoDblStreams, List.append_assoc, getD_append_left hi]
  have h2_F : ∀ i, i < F.length → (st 2).getD (8 + i) 0#32 = F.getD i 0#32 := fun i hi => by
    have h := getD_slice_mid C F (rot7 Xd ++ rot7 Gneg) i hi
    simpa [st, epLoDblStreams, hC, List.append_assoc] using h
  have h2_Xd : ∀ i, i < (rot7 Xd).length → (st 2).getD (16 + i) 0#32 = (rot7 Xd).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid (C ++ F) (rot7 Xd) (rot7 Gneg) i hi
      simpa [st, epLoDblStreams, hC, hF, List.append_assoc] using h
  have h2_Gn : ∀ i, i < (rot7 Gneg).length → (st 2).getD (24 + i) 0#32 = (rot7 Gneg).getD i 0#32 :=
    fun i _ => by
      simp only [st, epLoDblStreams]
      rw [getD_append_right (by simp [hC, hF, hrXd])]
      simp [hC, hF, hrXd]
  have h3_G : ∀ i, i < G.length → (st 3).getD (1 + i) 0#32 = G.getD i 0#32 := fun i hi => by
    have h := getD_slice_mid [cmdLo] G (rot7 Yd ++ rot7 H') i hi
    simpa [st, epLoDblStreams, List.append_assoc] using h
  have h3_Yd : ∀ i, i < (rot7 Yd).length → (st 3).getD (9 + i) 0#32 = (rot7 Yd).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid ([cmdLo] ++ G) (rot7 Yd) (rot7 H') i hi
      simpa [st, epLoDblStreams, hG, List.append_assoc] using h
  have h3_H' : ∀ i, i < (rot7 H').length → (st 3).getD (17 + i) 0#32 = (rot7 H').getD i 0#32 :=
    fun i _ => by
      simp only [st, epLoDblStreams]
      rw [getD_append_right (by simp [hG, hrYd])]
      simp [hG, hrYd]
  have hRot0 : ∀ {xs : List (BitVec 32)}, xs.length = 8 → (rot7 xs).getD 0 0#32 = xs.getD 7 0#32 :=
    by
    intro xs hx
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq8 hx
    rfl
  have hRotS : ∀ {xs : List (BitVec 32)}, xs.length = 8 → ∀ i, i < 7 →
      (rot7 xs).getD (i + 1) 0#32 = xs.getD i 0#32 := by
    intro xs hx i hi
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := list_eq8 hx
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ep.ops 0 = (epLoDblSpec.ops 0).map (SymOp.toBioIoOp st) from hbEpoch_ops ..,
      epLoDblSpec_ops]
    unfold epLoDblOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h00,
      show (1#32 <<< (6 : Fin 10).val : BitVec 32) = 64#32 from rfl,
      show (1#24 <<< (6 : Fin 10).val : BitVec 24) = 64#24 from rfl,
      show (1#32 <<< (2 : Fin 10).val : BitVec 32) = 4#32 from rfl,
      show (1#24 <<< (2 : Fin 10).val : BitVec 24) = 4#24 from rfl,
      show bitsMask24 [4] = 16#24 from rfl, show bitsMask24 [0] = 1#24 from rfl]
    rw [show (symSwap 1 0 1 1 8).map (SymOp.toBioIoOp st) = swapOps 1 0 (rot7 X) (rot7 Y) from
        hrX ▸ symSwap_toOps st 1 0 1 1 (rot7 X) (rot7 Y) (by omega) h1_X h0_Y,
      show (symSwap 1 0 9 9 8).map (SymOp.toBioIoOp st) = swapOps 1 0 (rot7 M0) (rot7 M1) from
        hrM0 ▸ symSwap_toOps st 1 0 9 9 (rot7 M0) (rot7 M1) (by omega) h1_M0 h0_M1,
      show (symRangePop 2 8 8).map (SymOp.toBioIoOp st) = popOps 2 F from
        hF ▸ symRangePop_toOps st 2 8 F h2_F,
      show (symRangePush 2 16 8).map (SymOp.toBioIoOp st) = pushOps 2 (rot7 Xd) from
        hrXd ▸ symRangePush_toOps st 2 16 (rot7 Xd) h2_Xd,
      show (symSwap 1 0 17 17 8).map (SymOp.toBioIoOp st) = swapOps 1 0 (rot7 A) (rot7 B) from
        hrA ▸ symSwap_toOps st 1 0 17 17 (rot7 A) (rot7 B) (by omega) h1_A h0_B,
      show (symRangePop 0 25 8).map (SymOp.toBioIoOp st) = popOps 0 F' from
        hF' ▸ symRangePop_toOps st 0 25 F' h0_F',
      show (symRangePop 1 33 8).map (SymOp.toBioIoOp st) = popOps 1 Eneg from
        hEn ▸ symRangePop_toOps st 1 33 Eneg h1_En,
      show (st 2).getD 24 0#32 = Gneg.getD 7 0#32 from (h2_Gn 0 (by omega)).trans (hRot0 hGn),
      show (st 1).getD 32 0#32 = Gneg.getD 7 0#32 from h1_Gn 7 (by omega)]
    have hLoop :
        (((List.range 7).map fun i => [SymOp.push 1 (25 + i), .push 2 (25 + i)]).flatten).map
          (SymOp.toBioIoOp st) =
        ((List.range 7).map fun i =>
          [BioIoOp.fifoPush 1 (Gneg.getD i 0#32), .fifoPush 2 (Gneg.getD i 0#32)]).flatten := by
      rw [List.map_flatten, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp only [Function.comp_apply, List.map_cons, List.map_nil, SymOp.toBioIoOp,
        h1_Gn i (by omega),
        show (st 2).getD (25 + i) 0#32 = Gneg.getD i 0#32 from by
          rw [show 25 + i = 24 + (i + 1) by omega, h2_Gn (i + 1) (by omega), hRotS hGn i hi]]
    rw [hLoop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 1 = (epLoDblSpec.ops 1).map (SymOp.toBioIoOp st) from hbEpoch_ops ..,
      epLoDblSpec_ops]
    unfold epLoDblOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h10,
      show (1#32 <<< (7 : Fin 10).val : BitVec 32) = 128#32 from rfl,
      show (1#24 <<< (7 : Fin 10).val : BitVec 24) = 128#24 from rfl,
      show (1#32 <<< (8 : Fin 10).val : BitVec 32) = 256#32 from rfl,
      show (1#24 <<< (8 : Fin 10).val : BitVec 24) = 256#24 from rfl,
      show bitsMask24 [5] = 32#24 from rfl, show bitsMask24 [1] = 2#24 from rfl,
      show bitsMask24 [2] = 4#24 from rfl]
    rw [show (symSwap 0 1 1 1 8).map (SymOp.toBioIoOp st) = swapOps 0 1 (rot7 Y) (rot7 X) from
        hrY ▸ symSwap_toOps st 0 1 1 1 (rot7 Y) (rot7 X) (by omega) h0_Y h1_X,
      show (symSwap 0 1 9 9 8).map (SymOp.toBioIoOp st) = swapOps 0 1 (rot7 M1) (rot7 M0) from
        hrM1 ▸ symSwap_toOps st 0 1 9 9 (rot7 M1) (rot7 M0) (by omega) h0_M1 h1_M0,
      show (symRangePop 3 1 8).map (SymOp.toBioIoOp st) = popOps 3 G from
        hG ▸ symRangePop_toOps st 3 1 G h3_G,
      show (symRangePush 3 9 8).map (SymOp.toBioIoOp st) = pushOps 3 (rot7 Yd) from
        hrYd ▸ symRangePush_toOps st 3 9 (rot7 Yd) h3_Yd,
      show (symSwap 0 1 17 17 8).map (SymOp.toBioIoOp st) = swapOps 0 1 (rot7 B) (rot7 A) from
        hrB ▸ symSwap_toOps st 0 1 17 17 (rot7 B) (rot7 A) (by omega) h0_B h1_A,
      show (symRangePop 1 25 8).map (SymOp.toBioIoOp st) = popOps 1 Gneg from
        hGn ▸ symRangePop_toOps st 1 25 Gneg h1_Gn,
      show (symRangePush 3 17 8).map (SymOp.toBioIoOp st) = pushOps 3 (rot7 H') from
        hrH' ▸ symRangePush_toOps st 3 17 (rot7 H') h3_H']
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 2 = (epLoDblSpec.ops 2).map (SymOp.toBioIoOp st) from hbEpoch_ops ..,
      epLoDblSpec_ops]
    unfold epLoDblOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h00, h10, h30,
      show bitsMask24 [6, 7, 9] = 704#24 from rfl, show bitsMask24 [2] = 4#24 from rfl,
      show bitsMask24 [8] = 256#24 from rfl,
      show (1#32 <<< (4 : Fin 10).val : BitVec 32) = 16#32 from rfl,
      show (1#24 <<< (4 : Fin 10).val : BitVec 24) = 16#24 from rfl,
      show (1#32 <<< (5 : Fin 10).val : BitVec 32) = 32#32 from rfl,
      show (1#24 <<< (5 : Fin 10).val : BitVec 24) = 32#24 from rfl,
      show (1#32 <<< (3 : Fin 10).val : BitVec 32) = 8#32 from rfl,
      show (1#24 <<< (3 : Fin 10).val : BitVec 24) = 8#24 from rfl]
    rw [show (symRangePop 2 0 8).map (SymOp.toBioIoOp st) = popOps 2 C from
        hC ▸ symRangePop_toOps st 2 0 C h2_C,
      show (symRangePush 2 8 8).map (SymOp.toBioIoOp st) = pushOps 2 F from
        hF ▸ symRangePush_toOps st 2 8 F h2_F,
      show (symRangePush 3 1 8).map (SymOp.toBioIoOp st) = pushOps 3 G from
        hG ▸ symRangePush_toOps st 3 1 G h3_G,
      show (st 2).getD 24 0#32 = Gneg.getD 7 0#32 from (h2_Gn 0 (by omega)).trans (hRot0 hGn),
      show (st 0).getD 32 0#32 = F'.getD 7 0#32 from h0_F' 7 (by omega)]
    have hLoop :
        (((List.range 7).map fun i => [SymOp.pop 2 (25 + i), .push 0 (25 + i)]).flatten).map
          (SymOp.toBioIoOp st) =
        ((List.range 7).map fun i =>
          [BioIoOp.fifoPop 2 (Gneg.getD i 0#32), .fifoPush 0 (F'.getD i 0#32)]).flatten := by
      rw [List.map_flatten, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp only [Function.comp_apply, List.map_cons, List.map_nil, SymOp.toBioIoOp,
        h0_F' i (by omega),
        show (st 2).getD (25 + i) 0#32 = Gneg.getD i 0#32 from by
          rw [show 25 + i = 24 + (i + 1) by omega, h2_Gn (i + 1) (by omega), hRotS hGn i hi]]
    rw [hLoop]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 3 = (epLoDblSpec.ops 3).map (SymOp.toBioIoOp st) from hbEpoch_ops ..,
      epLoDblSpec_ops]
    unfold epLoDblOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h30,
      show (1#32 <<< (9 : Fin 10).val : BitVec 32) = 512#32 from rfl,
      show (1#24 <<< (9 : Fin 10).val : BitVec 24) = 512#24 from rfl,
      show (1#32 <<< (0 : Fin 10).val : BitVec 32) = 1#32 from rfl,
      show (1#24 <<< (0 : Fin 10).val : BitVec 24) = 1#24 from rfl,
      show (1#32 <<< (1 : Fin 10).val : BitVec 32) = 2#32 from rfl,
      show (1#24 <<< (1 : Fin 10).val : BitVec 24) = 2#24 from rfl,
      show bitsMask24 [3] = 8#24 from rfl]
    rw [show (symRangePush 2 0 8).map (SymOp.toBioIoOp st) = pushOps 2 C from
        hC ▸ symRangePush_toOps st 2 0 C h2_C,
      show (st 3).getD 17 0#32 = H'.getD 7 0#32 from (h3_H' 0 (by omega)).trans (hRot0 hH'),
      show (st 1).getD 40 0#32 = Eneg.getD 7 0#32 from h1_En 7 (by omega)]
    have hL1 :
        (((List.range 8).map fun i => [SymOp.pop 2 (16 + i), .pop 3 (9 + i)]).flatten).map
          (SymOp.toBioIoOp st) =
        ((List.range 8).map fun i =>
          [BioIoOp.fifoPop 2 ((rot7 Xd).getD i 0#32),
           BioIoOp.fifoPop 3 ((rot7 Yd).getD i 0#32)]).flatten := by
      rw [List.map_flatten, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp only [Function.comp_apply, List.map_cons, List.map_nil, SymOp.toBioIoOp,
        h2_Xd i (by omega), h3_Yd i (by omega)]
    have hL2 :
        (((List.range 7).map fun i => [SymOp.pop 3 (18 + i), .push 1 (33 + i)]).flatten).map
          (SymOp.toBioIoOp st) =
        ((List.range 7).map fun i =>
          [BioIoOp.fifoPop 3 (H'.getD i 0#32), .fifoPush 1 (Eneg.getD i 0#32)]).flatten := by
      rw [List.map_flatten, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      simp only [Function.comp_apply, List.map_cons, List.map_nil, SymOp.toBioIoOp,
        h1_En i (by omega),
        show (st 3).getD (18 + i) 0#32 = H'.getD i 0#32 from by
          rw [show 18 + i = 17 + (i + 1) by omega, h3_H' (i + 1) (by omega), hRotS hH' i hi]]
    rw [hL1, hL2]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem epHi_ops_match (cmdHi : BitVec 32)
    (X Y M0 M1 E H C F G : List (BitVec 32))
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8) (hM1 : M1.length = 8)
    (hE : E.length = 8) (hH : H.length = 8) (hC : C.length = 8) (hF : F.length = 8)
    (hG : G.length = 8) :
    let ep := mkEpHi cmdHi X Y M0 M1 E H C F G hX hY hM0 hM1 hE hH hC hF hG
    ep.ops 0 =
      [.evWait 64#32, .evClr 64#24, .fifoPop 0 cmdHi] ++ swapOps 1 0 (rot7 X) (rot7 Y) ++
      swapOps 1 0 (rot7 M0) (rot7 M1) ++ pushOps 0 E ++ [.evSet 1#24, .evWait 4#32, .evClr 4#24] ++
      popOps 2 F ++ [.evSet 16#24] ∧
    ep.ops 1 =
      [.evWait 128#32, .evClr 128#24, .fifoPop 1 cmdHi] ++ swapOps 0 1 (rot7 Y) (rot7 X) ++
      swapOps 0 1 (rot7 M1) (rot7 M0) ++ pushOps 1 H ++
      [.evSet 2#24, .evWait 256#32, .evClr 256#24] ++ popOps 3 G ++ [.evSet 32#24] ∧
    ep.ops 2 =
      [.fifoPush 0 cmdHi, .fifoPush 1 cmdHi, .fifoPush 3 cmdHi, .evSet 704#24] ++
      popOps 2 C ++ pushOps 2 F ++ [.evSet 4#24] ++ pushOps 3 G ++
      [.evSet 256#24, .evWait 16#32, .evClr 16#24, .evWait 32#32, .evClr 32#24,
       .evWait 8#32, .evClr 8#24] ∧
    ep.ops 3 =
      [.evWait 512#32, .evClr 512#24, .fifoPop 3 cmdHi] ++ pushOps 2 C ++
      [.evWait 1#32, .evClr 1#24] ++ popOps 0 E ++
      [.evWait 2#32, .evClr 2#24] ++ popOps 1 H ++ [.evSet 8#24] := by
  intro ep
  let st := epHiStreams cmdHi X Y M0 M1 E H C F G
  have h00 : (st 0).getD 0 0#32 = cmdHi := rfl
  have h10 : (st 1).getD 0 0#32 = cmdHi := rfl
  have h30 : (st 3).getD 0 0#32 = cmdHi := rfl
  have hrX := rot7_length hX; have hrY := rot7_length hY
  have hrM0 := rot7_length hM0; have hrM1 := rot7_length hM1
  have h0_Y : ∀ i, i < (rot7 Y).length → (st 0).getD (1 + i) 0#32 = (rot7 Y).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid [cmdHi] (rot7 Y) (rot7 M1 ++ E) i hi
      simpa [st, epHiStreams, List.append_assoc] using h
  have h0_M1 : ∀ i, i < (rot7 M1).length → (st 0).getD (9 + i) 0#32 = (rot7 M1).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid ([cmdHi] ++ rot7 Y) (rot7 M1) E i hi
      simpa [st, epHiStreams, hrY, List.append_assoc] using h
  have h0_E : ∀ i, i < E.length → (st 0).getD (17 + i) 0#32 = E.getD i 0#32 := fun i _ => by
    simp only [st, epHiStreams]
    rw [getD_append_right (by simp [hrY, hrM1])]
    simp [hrY, hrM1]
  have h1_X : ∀ i, i < (rot7 X).length → (st 1).getD (1 + i) 0#32 = (rot7 X).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid [cmdHi] (rot7 X) (rot7 M0 ++ H) i hi
      simpa [st, epHiStreams, List.append_assoc] using h
  have h1_M0 : ∀ i, i < (rot7 M0).length → (st 1).getD (9 + i) 0#32 = (rot7 M0).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid ([cmdHi] ++ rot7 X) (rot7 M0) H i hi
      simpa [st, epHiStreams, hrX, List.append_assoc] using h
  have h1_H : ∀ i, i < H.length → (st 1).getD (17 + i) 0#32 = H.getD i 0#32 := fun i _ => by
    simp only [st, epHiStreams]
    rw [getD_append_right (by simp [hrX, hrM0])]
    simp [hrX, hrM0]
  have h2_C : ∀ i, i < C.length → (st 2).getD (0 + i) 0#32 = C.getD i 0#32 := fun i hi => by
    simp only [Nat.zero_add, st, epHiStreams, getD_append_left hi]
  have h2_F : ∀ i, i < F.length → (st 2).getD (8 + i) 0#32 = F.getD i 0#32 := fun i _ => by
    simp only [st, epHiStreams]
    rw [getD_append_right (by omega), hC, Nat.add_sub_cancel_left]
  have h3_G : ∀ i, i < G.length → (st 3).getD (1 + i) 0#32 = G.getD i 0#32 := fun i _ => by
    simp only [st, epHiStreams]
    rw [getD_append_right (by simp)]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ep.ops 0 = (epHiSpec.ops 0).map (SymOp.toBioIoOp st) from hbEpoch_ops .., epHiSpec_ops]
    unfold epHiOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h00,
      show (1#32 <<< (6 : Fin 10).val : BitVec 32) = 64#32 from rfl,
      show (1#24 <<< (6 : Fin 10).val : BitVec 24) = 64#24 from rfl,
      show (1#32 <<< (2 : Fin 10).val : BitVec 32) = 4#32 from rfl,
      show (1#24 <<< (2 : Fin 10).val : BitVec 24) = 4#24 from rfl,
      show bitsMask24 [0] = 1#24 from rfl, show bitsMask24 [4] = 16#24 from rfl]
    rw [show (symSwap 1 0 1 1 8).map (SymOp.toBioIoOp st) = swapOps 1 0 (rot7 X) (rot7 Y) from
        hrX ▸ symSwap_toOps st 1 0 1 1 (rot7 X) (rot7 Y) (by omega) h1_X h0_Y,
      show (symSwap 1 0 9 9 8).map (SymOp.toBioIoOp st) = swapOps 1 0 (rot7 M0) (rot7 M1) from
        hrM0 ▸ symSwap_toOps st 1 0 9 9 (rot7 M0) (rot7 M1) (by omega) h1_M0 h0_M1,
      show (symRangePush 0 17 8).map (SymOp.toBioIoOp st) = pushOps 0 E from
        hE ▸ symRangePush_toOps st 0 17 E h0_E,
      show (symRangePop 2 8 8).map (SymOp.toBioIoOp st) = popOps 2 F from
        hF ▸ symRangePop_toOps st 2 8 F h2_F]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 1 = (epHiSpec.ops 1).map (SymOp.toBioIoOp st) from hbEpoch_ops .., epHiSpec_ops]
    unfold epHiOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h10,
      show (1#32 <<< (7 : Fin 10).val : BitVec 32) = 128#32 from rfl,
      show (1#24 <<< (7 : Fin 10).val : BitVec 24) = 128#24 from rfl,
      show (1#32 <<< (8 : Fin 10).val : BitVec 32) = 256#32 from rfl,
      show (1#24 <<< (8 : Fin 10).val : BitVec 24) = 256#24 from rfl,
      show bitsMask24 [1] = 2#24 from rfl, show bitsMask24 [5] = 32#24 from rfl]
    rw [show (symSwap 0 1 1 1 8).map (SymOp.toBioIoOp st) = swapOps 0 1 (rot7 Y) (rot7 X) from
        hrY ▸ symSwap_toOps st 0 1 1 1 (rot7 Y) (rot7 X) (by omega) h0_Y h1_X,
      show (symSwap 0 1 9 9 8).map (SymOp.toBioIoOp st) = swapOps 0 1 (rot7 M1) (rot7 M0) from
        hrM1 ▸ symSwap_toOps st 0 1 9 9 (rot7 M1) (rot7 M0) (by omega) h0_M1 h1_M0,
      show (symRangePush 1 17 8).map (SymOp.toBioIoOp st) = pushOps 1 H from
        hH ▸ symRangePush_toOps st 1 17 H h1_H,
      show (symRangePop 3 1 8).map (SymOp.toBioIoOp st) = popOps 3 G from
        hG ▸ symRangePop_toOps st 3 1 G h3_G]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 2 = (epHiSpec.ops 2).map (SymOp.toBioIoOp st) from hbEpoch_ops .., epHiSpec_ops]
    unfold epHiOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h00, h10, h30,
      show bitsMask24 [6, 7, 9] = 704#24 from rfl, show bitsMask24 [2] = 4#24 from rfl,
      show bitsMask24 [8] = 256#24 from rfl,
      show (1#32 <<< (4 : Fin 10).val : BitVec 32) = 16#32 from rfl,
      show (1#24 <<< (4 : Fin 10).val : BitVec 24) = 16#24 from rfl,
      show (1#32 <<< (5 : Fin 10).val : BitVec 32) = 32#32 from rfl,
      show (1#24 <<< (5 : Fin 10).val : BitVec 24) = 32#24 from rfl,
      show (1#32 <<< (3 : Fin 10).val : BitVec 32) = 8#32 from rfl,
      show (1#24 <<< (3 : Fin 10).val : BitVec 24) = 8#24 from rfl]
    rw [show (symRangePop 2 0 8).map (SymOp.toBioIoOp st) = popOps 2 C from
        hC ▸ symRangePop_toOps st 2 0 C h2_C,
      show (symRangePush 2 8 8).map (SymOp.toBioIoOp st) = pushOps 2 F from
        hF ▸ symRangePush_toOps st 2 8 F h2_F,
      show (symRangePush 3 1 8).map (SymOp.toBioIoOp st) = pushOps 3 G from
        hG ▸ symRangePush_toOps st 3 1 G h3_G]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 3 = (epHiSpec.ops 3).map (SymOp.toBioIoOp st) from hbEpoch_ops .., epHiSpec_ops]
    unfold epHiOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h30,
      show (1#32 <<< (9 : Fin 10).val : BitVec 32) = 512#32 from rfl,
      show (1#24 <<< (9 : Fin 10).val : BitVec 24) = 512#24 from rfl,
      show (1#32 <<< (0 : Fin 10).val : BitVec 32) = 1#32 from rfl,
      show (1#24 <<< (0 : Fin 10).val : BitVec 24) = 1#24 from rfl,
      show (1#32 <<< (1 : Fin 10).val : BitVec 32) = 2#32 from rfl,
      show (1#24 <<< (1 : Fin 10).val : BitVec 24) = 2#24 from rfl,
      show bitsMask24 [3] = 8#24 from rfl]
    rw [show (symRangePush 2 0 8).map (SymOp.toBioIoOp st) = pushOps 2 C from
        hC ▸ symRangePush_toOps st 2 0 C h2_C,
      show (symRangePop 0 17 8).map (SymOp.toBioIoOp st) = popOps 0 E from
        hE ▸ symRangePop_toOps st 0 17 E h0_E,
      show (symRangePop 1 17 8).map (SymOp.toBioIoOp st) = popOps 1 H from
        hH ▸ symRangePop_toOps st 1 17 H h1_H]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem epLoFinal_ops_match (cmdLo : BitVec 32)
    (X Y M0 M1 C F G : List (BitVec 32))
    (hX : X.length = 8) (hY : Y.length = 8) (hM0 : M0.length = 8) (hM1 : M1.length = 8)
    (hC : C.length = 8) (hF : F.length = 8) (hG : G.length = 8) :
    let ep := mkEpLoFinal cmdLo X Y M0 M1 C F G hX hY hM0 hM1 hC hF hG
    ep.ops 0 =
      [.evWait 64#32, .evClr 64#24, .fifoPop 0 cmdLo] ++ swapOps 1 0 (rot7 X) (rot7 Y) ++
      swapOps 1 0 (rot7 M0) (rot7 M1) ++ [.evWait 4#32, .evClr 4#24] ++ popOps 2 F ++
      [.evSet 16#24] ∧
    ep.ops 1 =
      [.evWait 128#32, .evClr 128#24, .fifoPop 1 cmdLo] ++ swapOps 0 1 (rot7 Y) (rot7 X) ++
      swapOps 0 1 (rot7 M1) (rot7 M0) ++ [.evWait 256#32, .evClr 256#24] ++ popOps 3 G ++
      [.evSet 32#24] ∧
    ep.ops 2 =
      [.fifoPush 0 cmdLo, .fifoPush 1 cmdLo, .fifoPush 3 cmdLo, .evSet 704#24] ++
      popOps 2 C ++ pushOps 2 F ++ [.evSet 4#24] ++ pushOps 3 G ++
      [.evSet 256#24, .evWait 16#32, .evClr 16#24, .evWait 32#32, .evClr 32#24] ∧
    ep.ops 3 =
      [.evWait 512#32, .evClr 512#24, .fifoPop 3 cmdLo] ++ pushOps 2 C := by
  intro ep
  let st := epLoFinalStreams cmdLo X Y M0 M1 C F G
  have h00 : (st 0).getD 0 0#32 = cmdLo := rfl
  have h10 : (st 1).getD 0 0#32 = cmdLo := rfl
  have h30 : (st 3).getD 0 0#32 = cmdLo := rfl
  have hrX := rot7_length hX; have hrY := rot7_length hY
  have hrM0 := rot7_length hM0; have hrM1 := rot7_length hM1
  have h0_Y : ∀ i, i < (rot7 Y).length → (st 0).getD (1 + i) 0#32 = (rot7 Y).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid [cmdLo] (rot7 Y) (rot7 M1) i hi
      simpa [st, epLoFinalStreams, List.append_assoc] using h
  have h0_M1 : ∀ i, i < (rot7 M1).length → (st 0).getD (9 + i) 0#32 = (rot7 M1).getD i 0#32 :=
    fun i _ => by
      simp only [st, epLoFinalStreams]
      rw [getD_append_right (by simp [hrY])]
      simp [hrY]
  have h1_X : ∀ i, i < (rot7 X).length → (st 1).getD (1 + i) 0#32 = (rot7 X).getD i 0#32 :=
    fun i hi => by
      have h := getD_slice_mid [cmdLo] (rot7 X) (rot7 M0) i hi
      simpa [st, epLoFinalStreams, List.append_assoc] using h
  have h1_M0 : ∀ i, i < (rot7 M0).length → (st 1).getD (9 + i) 0#32 = (rot7 M0).getD i 0#32 :=
    fun i _ => by
      simp only [st, epLoFinalStreams]
      rw [getD_append_right (by simp [hrX])]
      simp [hrX]
  have h2_C : ∀ i, i < C.length → (st 2).getD (0 + i) 0#32 = C.getD i 0#32 := fun i hi => by
    simp only [Nat.zero_add, st, epLoFinalStreams, getD_append_left hi]
  have h2_F : ∀ i, i < F.length → (st 2).getD (8 + i) 0#32 = F.getD i 0#32 := fun i _ => by
    simp only [st, epLoFinalStreams]
    rw [getD_append_right (by omega), hC, Nat.add_sub_cancel_left]
  have h3_G : ∀ i, i < G.length → (st 3).getD (1 + i) 0#32 = G.getD i 0#32 := fun i _ => by
    simp only [st, epLoFinalStreams]
    rw [getD_append_right (by simp)]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ep.ops 0 = (epLoFinalSpec.ops 0).map (SymOp.toBioIoOp st) from hbEpoch_ops ..,
      epLoFinalSpec_ops]
    unfold epLoFinalOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h00,
      show (1#32 <<< (6 : Fin 10).val : BitVec 32) = 64#32 from rfl,
      show (1#24 <<< (6 : Fin 10).val : BitVec 24) = 64#24 from rfl,
      show (1#32 <<< (2 : Fin 10).val : BitVec 32) = 4#32 from rfl,
      show (1#24 <<< (2 : Fin 10).val : BitVec 24) = 4#24 from rfl,
      show bitsMask24 [4] = 16#24 from rfl]
    rw [show (symSwap 1 0 1 1 8).map (SymOp.toBioIoOp st) = swapOps 1 0 (rot7 X) (rot7 Y) from
        hrX ▸ symSwap_toOps st 1 0 1 1 (rot7 X) (rot7 Y) (by omega) h1_X h0_Y,
      show (symSwap 1 0 9 9 8).map (SymOp.toBioIoOp st) = swapOps 1 0 (rot7 M0) (rot7 M1) from
        hrM0 ▸ symSwap_toOps st 1 0 9 9 (rot7 M0) (rot7 M1) (by omega) h1_M0 h0_M1,
      show (symRangePop 2 8 8).map (SymOp.toBioIoOp st) = popOps 2 F from
        hF ▸ symRangePop_toOps st 2 8 F h2_F]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 1 = (epLoFinalSpec.ops 1).map (SymOp.toBioIoOp st) from hbEpoch_ops ..,
      epLoFinalSpec_ops]
    unfold epLoFinalOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h10,
      show (1#32 <<< (7 : Fin 10).val : BitVec 32) = 128#32 from rfl,
      show (1#24 <<< (7 : Fin 10).val : BitVec 24) = 128#24 from rfl,
      show (1#32 <<< (8 : Fin 10).val : BitVec 32) = 256#32 from rfl,
      show (1#24 <<< (8 : Fin 10).val : BitVec 24) = 256#24 from rfl,
      show bitsMask24 [5] = 32#24 from rfl]
    rw [show (symSwap 0 1 1 1 8).map (SymOp.toBioIoOp st) = swapOps 0 1 (rot7 Y) (rot7 X) from
        hrY ▸ symSwap_toOps st 0 1 1 1 (rot7 Y) (rot7 X) (by omega) h0_Y h1_X,
      show (symSwap 0 1 9 9 8).map (SymOp.toBioIoOp st) = swapOps 0 1 (rot7 M1) (rot7 M0) from
        hrM1 ▸ symSwap_toOps st 0 1 9 9 (rot7 M1) (rot7 M0) (by omega) h0_M1 h1_M0,
      show (symRangePop 3 1 8).map (SymOp.toBioIoOp st) = popOps 3 G from
        hG ▸ symRangePop_toOps st 3 1 G h3_G]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 2 = (epLoFinalSpec.ops 2).map (SymOp.toBioIoOp st) from hbEpoch_ops ..,
      epLoFinalSpec_ops]
    unfold epLoFinalOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h00, h10, h30,
      show bitsMask24 [6, 7, 9] = 704#24 from rfl, show bitsMask24 [2] = 4#24 from rfl,
      show bitsMask24 [8] = 256#24 from rfl,
      show (1#32 <<< (4 : Fin 10).val : BitVec 32) = 16#32 from rfl,
      show (1#24 <<< (4 : Fin 10).val : BitVec 24) = 16#24 from rfl,
      show (1#32 <<< (5 : Fin 10).val : BitVec 32) = 32#32 from rfl,
      show (1#24 <<< (5 : Fin 10).val : BitVec 24) = 32#24 from rfl]
    rw [show (symRangePop 2 0 8).map (SymOp.toBioIoOp st) = popOps 2 C from
        hC ▸ symRangePop_toOps st 2 0 C h2_C,
      show (symRangePush 2 8 8).map (SymOp.toBioIoOp st) = pushOps 2 F from
        hF ▸ symRangePush_toOps st 2 8 F h2_F,
      show (symRangePush 3 1 8).map (SymOp.toBioIoOp st) = pushOps 3 G from
        hG ▸ symRangePush_toOps st 3 1 G h3_G]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep.ops 3 = (epLoFinalSpec.ops 3).map (SymOp.toBioIoOp st) from hbEpoch_ops ..,
      epLoFinalSpec_ops]
    unfold epLoFinalOps symEvWC
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, h30,
      show (1#32 <<< (9 : Fin 10).val : BitVec 32) = 512#32 from rfl,
      show (1#24 <<< (9 : Fin 10).val : BitVec 24) = 512#24 from rfl]
    rw [show (symRangePush 2 0 8).map (SymOp.toBioIoOp st) = pushOps 2 C from
        hC ▸ symRangePush_toOps st 2 0 C h2_C]
    simp only [List.cons_append, List.nil_append]

theorem commProj_c0SgPushX17 (ws : List (BitVec 32)) :
    commProj (c0SgPushX17Tr ws) = pushOps 1 ws := by
  unfold c0SgPushX17Tr pushOps
  rw [commProj_flatten_map]
  induction ws with
  | nil => rfl
  | cons w r ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

theorem commProj_c1E0Fwd (ws : List (BitVec 32)) :
    commProj (c1E0FwdTr ws) = (ws.map fun w => [BioIoOp.fifoPop 1 w, .fifoPush 0 w]).flatten := by
  unfold c1E0FwdTr
  rw [commProj_flatten_map]
  induction ws with
  | nil => rfl
  | cons w r ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

private theorem ed4SgLoop_sg3_len (k : Nat) (m f0 g0 : BitVec 32)
    (f g d e : List (BitVec 32)) :
    (ed4SgLoop k m f0 g0 f g d e).2.2.2.2.length = k := by
  induction k generalizing m f0 g0 f g d e with
  | zero => rfl
  | succ k ih =>
    unfold ed4SgLoop
    dsimp only
    rw [List.length_cons, ih]

private theorem c0SgLoopTr_cons_of_ne_nil (sg : C0SgRoundIn) {rs : List C0SgRoundIn} (hne : rs ≠ [])
    (d e : List (BitVec 32)) :
    c0SgLoopTr (sg :: rs) d e =
      [(0x72a#32, .pure), (0x72c#32, .evSet 16#24),
       (0x72e#32, .fifoPop 0 sg.u), (0x730#32, .fifoPop 0 sg.v),
       (0x732#32, .pure), (0x734#32, .pure), (0x736#32, .pure), (0x738#32, .pure)] ++
      sgDeTr (sgDeBase 0) ++
      [(0x73a#32, .pure), (0x73c#32, .pure), (0x73e#32, .pure), (0x740#32, .pure)] ++
      [(0x742#32, .pure)] ++
      c0SgPushX17Tr (sgUpdateDeBv sg.u sg.v d e) ++
      [(0x74e#32, .pure), (0x750#32, .pure)] ++
      c0PopX16Tr sg.eNext ++
      [(0x752#32, .pure)] ++
      c0SgLoopTr rs (sgUpdateDeBv sg.u sg.v d e) sg.eNext := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem c0SgLoopEval_cons_of_ne_nil (sg : C0SgRoundIn) {rs : List C0SgRoundIn} (hne : rs ≠
    [])
    (d e : List (BitVec 32)) :
    c0SgLoopEval (sg :: rs) d e = c0SgLoopEval rs (sgUpdateDeBv sg.u sg.v d e) sg.eNext := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem sgLoop_comm_match (st : FifoId → List (BitVec 32)) :
    ∀ (k : Nat) (o0 o1 o2 o3 : Nat) (m f0 g0 : BitVec 32)
      (f g d e : List (BitVec 32)) (u20 v20 : BitVec 32),
      d.length = 8 → e.length = 8 →
      let (s0, s1, s2, s3) := sgStreamsAux k m f0 g0 f g d e
      (∀ i, i < s0.length → (st 0).getD (o0 + i) 0#32 = s0.getD i 0#32) →
      (∀ i, i < s1.length → (st 1).getD (o1 + i) 0#32 = s1.getD i 0#32) →
      (∀ i, i < s2.length → (st 2).getD (o2 + i) 0#32 = s2.getD i 0#32) →
      (∀ i, i < s3.length → (st 3).getD (o3 + i) 0#32 = s3.getD i 0#32) →
      (st 0).getD (o0 + 10 * k) 0#32 = u20 →
      (st 0).getD (o0 + 10 * k + 1) 0#32 = v20 →
      let ((mF, f0F, g0F, fF, gF, dF, eF), sg0, sg1, sg2, sg3) :=
        ed4SgLoop k m f0 g0 f g d e
      (((List.range k).map fun j =>
          [SymOp.evSet [4], .pop 0 (o0 + 10 * j), .pop 0 (o0 + 10 * j + 1)] ++
          symRangePush 1 (o1 + 2 + 10 * j) 8 ++ symRangePop 0 (o0 + 2 + 10 * j) 8).flatten ++
        [SymOp.evSet [4], .pop 0 (o0 + 10 * k), .pop 0 (o0 + 10 * k + 1)]).map
        (SymOp.toBioIoOp st) =
        commProj (c0SgLoopTr (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) d e) ∧
      (((List.range k).map fun j =>
          [SymOp.pop 1 (o1 + 10 * j), .pop 1 (o1 + 10 * j + 1)] ++
          symRangePop 1 (o1 + 2 + 10 * j) 8 ++ symRangePush 0 (o0 + 2 + 10 * j) 8).flatten).map
        (SymOp.toBioIoOp st) =
        commProj (c1SgLoopTr sg1 d e) ∧
      (((List.range k).map fun j =>
          [SymOp.push 3 (o3 + 4 * j), .push 3 (o3 + 4 * j + 1)] ++ symEvWC 4 j ++
          [.push 3 (o3 + 4 * j + 2), .push 3 (o3 + 4 * j + 3),
           .push 1 (o1 + 10 * j), .push 1 (o1 + 10 * j + 1),
           .push 0 (o0 + 10 * j), .push 0 (o0 + 10 * j + 1),
           .pop 2 (o2 + 2 * j), .pop 2 (o2 + 2 * j + 1)]).flatten).map
        (SymOp.toBioIoOp st) =
        commProj (c2SgLoopTrace m f0 g0 sg2).1 ∧
      (((List.range k).map fun j =>
          [SymOp.pop 3 (o3 + 4 * j), .pop 3 (o3 + 4 * j + 1), .push 2 (o2 + 2 * j),
           .pop 3 (o3 + 4 * j + 2), .pop 3 (o3 + 4 * j + 3), .push 2 (o2 + 2 * j + 1)]).flatten).map
        (SymOp.toBioIoOp st) =
        commProj (c3SgLoopTrace f g sg3).1 ∧
      c0SgLoopEval (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) d e = sgUpdateDeBv u20 v20 dF eF ∧
      (c2SgLoopTrace m f0 g0 sg2).2 = (mF, f0F, g0F) ∧
      (c3SgLoopTrace f g sg3).2 = (fF, gF) := by
  intro k
  induction k with
  | zero =>
    intro o0 o1 o2 o3 m f0 g0 f g d e u20 v20 _ _ _ _ _ _ hu20 hv20
    simp only [Nat.mul_zero, Nat.add_zero] at hu20 hv20 ⊢
    simp only [List.range_zero, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
      ed4SgLoop, c0SgLoopTr, c1SgLoopTr, c2SgLoopTrace, c3SgLoopTrace, c0SgLoopEval,
      SymOp.toBioIoOp, hu20, hv20,
      show bitsMask24 [4] = 16#24 from rfl]
    refine ⟨?_, rfl, rfl, rfl, trivial, trivial, trivial⟩
    simp only [commProj_append, commProj_sgDe, List.append_nil]
    rfl
  | succ k ih =>
    intro o0 o1 o2 o3 m f0 g0 f g d e u20 v20 hd he
    unfold sgStreamsAux ed4SgLoop
    rcases hm : c2SwarRoundMat false m f0 g0 with ⟨m', f0r, g0r, u, v, q, r⟩
    dsimp only
    intro hs0 hs1 hs2 hs3 hu20 hv20
    let n := ed4SgN (k + 1)
    let f0' := sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
    let g0' := sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)
    let f' := sgUpdateFg u v (f.take (n + 1)) (g.take (n + 1)) ++ f.drop (n + 1)
    let g' := sgUpdateFg q r (f.take (n + 1)) (g.take (n + 1)) ++ g.drop (n + 1)
    let d' := sgUpdateDeBv u v d e
    let e' := sgUpdateDeBv q r d e
    have hd' : d'.length = 8 := sgUpdateDeBv_len' u v hd he
    have he' : e'.length = 8 := sgUpdateDeBv_len' q r hd he
    have hLens := sgStreamsAux_lens k m' f0' g0' f' g' d' e' hd' he'
    rcases hstR : sgStreamsAux k m' f0' g0' f' g' d' e' with ⟨r0, r1, r2, r3⟩
    rw [hstR] at hs0 hs1 hs2 hs3 hLens
    dsimp only at hs0 hs1 hs2 hs3 hLens
    rcases hsgR : ed4SgLoop k m' f0' g0' f' g' d' e' with ⟨⟨mF, f0F, g0F, fF, gF, dF, eF⟩,
      sg0, sg1, sg2, sg3⟩
    dsimp only
    have hLens3 : sg3.length = k := by
      have h := ed4SgLoop_sg3_len k m' f0' g0' f' g' d' e'
      rw [hsgR] at h
      exact h
    have hRec := ih (o0 + 10) (o1 + 10) (o2 + 2) (o3 + 4)
      m' f0' g0' f' g' d' e' u20 v20 hd' he'
      (by
        rw [hstR]
        dsimp only
        intro i hi
        have h := hs0 (10 + i) (by
          simp only [List.length_append, List.length_cons,
            List.length_nil]; change 10 + i < 2 + e'.length + r0.length; omega)
        rw [show o0 + (10 + i) = o0 + 10 + i by omega] at h
        rw [h, getD_append_right (by
          simp only [List.length_append, List.length_cons,
            List.length_nil]; change 2 + e'.length ≤ 10 + i; omega)]
        congr 1
        simp only [List.length_append, List.length_cons, List.length_nil]
        change 10 + i - (2 + e'.length) = i
        omega)
      (by
        rw [hstR]
        dsimp only
        intro i hi
        have h := hs1 (10 + i) (by
          simp only [List.length_append, List.length_cons,
            List.length_nil]; change 10 + i < 2 + d'.length + r1.length; omega)
        rw [show o1 + (10 + i) = o1 + 10 + i by omega] at h
        rw [h, getD_append_right (by
          simp only [List.length_append, List.length_cons,
            List.length_nil]; change 2 + d'.length ≤ 10 + i; omega)]
        congr 1
        simp only [List.length_append, List.length_cons, List.length_nil]
        change 10 + i - (2 + d'.length) = i
        omega)
      (by
        rw [hstR]
        dsimp only
        intro i hi
        have h := hs2 (2 + i) (by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        rw [show o2 + (2 + i) = o2 + 2 + i by omega] at h
        rw [h, getD_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
        simp only [List.length_cons, List.length_nil, show 2 + i - 2 = i by omega])
      (by
        rw [hstR]
        dsimp only
        intro i hi
        have h := hs3 (4 + i) (by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        rw [show o3 + (4 + i) = o3 + 4 + i by omega] at h
        rw [h, getD_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
        simp only [List.length_cons, List.length_nil, show 4 + i - 4 = i by omega])
      (by rw [show o0 + 10 + 10 * k = o0 + 10 * (k + 1) by omega]; exact hu20)
      (by rw [show o0 + 10 + 10 * k + 1 = o0 + 10 * (k + 1) + 1 by omega]; exact hv20)
    rw [hsgR] at hRec
    dsimp only at hRec
    have hu0 : (st 0).getD o0 0#32 = u := by
      have h := hs0 0 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [Nat.add_zero, List.cons_append, List.getD_cons_zero] using h
    have hv0 : (st 0).getD (o0 + 1) 0#32 = v := by
      have h := hs0 1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] using h
    have he0 : ∀ i, i < e'.length → (st 0).getD (o0 + 2 + i) 0#32 = e'.getD i 0#32 := fun i hi => by
      have h := hs0 (2 + i) (by
        simp only [List.length_append, List.length_cons,
          List.length_nil]; change 2 + i < 2 + e'.length + r0.length; omega)
      rw [show o0 + (2 + i) = o0 + 2 + i by omega] at h
      rw [h]
      exact getD_slice_mid [u, v] e' r0 i hi
    have hq1 : (st 1).getD o1 0#32 = q := by
      have h := hs1 0 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [Nat.add_zero, List.cons_append, List.getD_cons_zero] using h
    have hr1 : (st 1).getD (o1 + 1) 0#32 = r := by
      have h := hs1 1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] using h
    have hd1 : ∀ i, i < d'.length → (st 1).getD (o1 + 2 + i) 0#32 = d'.getD i 0#32 := fun i hi => by
      have h := hs1 (2 + i) (by
        simp only [List.length_append, List.length_cons,
          List.length_nil]; change 2 + i < 2 + d'.length + r1.length; omega)
      rw [show o1 + (2 + i) = o1 + 2 + i by omega] at h
      rw [h]
      exact getD_slice_mid [q, r] d' r1 i hi
    have hf02 : (st 2).getD o2 0#32 = f0' := by
      have h := hs2 0 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [Nat.add_zero, List.cons_append, List.getD_cons_zero] using h
    have hg02 : (st 2).getD (o2 + 1) 0#32 = g0' := by
      have h := hs2 1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] using h
    have hu3 : (st 3).getD o3 0#32 = u := by
      have h := hs3 0 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [Nat.add_zero, List.cons_append, List.getD_cons_zero] using h
    have hv3 : (st 3).getD (o3 + 1) 0#32 = v := by
      have h := hs3 1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] using h
    have hq3 : (st 3).getD (o3 + 2) 0#32 = q := by
      have h := hs3 2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] using h
    have hr3 : (st 3).getD (o3 + 3) 0#32 = r := by
      have h := hs3 3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] using h
    have hRangeSucc : ∀ {α : Type} (fn : Nat → List α),
        ((List.range (k + 1)).map fn).flatten =
        fn 0 ++ ((List.range k).map fun j => fn (j + 1)).flatten := fun fn => by
      rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
      rfl
    have hne : sg0 ++ [⟨u20, v20, c0ZeroWords⟩] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (by simp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hRangeSucc, List.append_assoc, List.map_append]
      have hShift :
          (((List.range k).map fun j =>
              [SymOp.evSet [4], .pop 0 (o0 + 10 * (j + 1)), .pop 0 (o0 + 10 * (j + 1) + 1)] ++
              symRangePush 1 (o1 + 2 + 10 * (j + 1)) 8 ++
              symRangePop 0 (o0 + 2 + 10 * (j + 1)) 8).flatten ++
            [SymOp.evSet [4], .pop 0 (o0 + 10 * (k + 1)), .pop 0 (o0 + 10 * (k + 1) + 1)]).map
            (SymOp.toBioIoOp st) =
          commProj (c0SgLoopTr (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) d' e') := by
        rw [← hRec.1]
        congr 1
        congr 1
        · congr 1
          apply List.map_congr_left
          intro j _
          simp only [show o0 + 10 * (j + 1) = o0 + 10 + 10 * j by omega,
            show o1 + 2 + 10 * (j + 1) = o1 + 10 + 2 + 10 * j by omega,
            show o0 + 2 + 10 * (j + 1) = o0 + 10 + 2 + 10 * j by omega]
        · simp only [show o0 + 10 * (k + 1) = o0 + 10 + 10 * k by omega]
      rw [hShift,
        show ({ u := u, v := v, eNext := e' } : C0SgRoundIn) :: sg0 ++ [⟨u20, v20, c0ZeroWords⟩] =
          ⟨u, v, e'⟩ :: (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) from rfl,
        c0SgLoopTr_cons_of_ne_nil _ hne]
      simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, hu0, hv0,
        Nat.mul_zero, Nat.add_zero, show bitsMask24 [4] = 16#24 from rfl,
        commProj_append, commProj_sgDe, commProj_c0SgPushX17, commProj_c0PopX16]
      rw [show (symRangePush 1 (o1 + 2) 8).map (SymOp.toBioIoOp st) = pushOps 1 d' from
          hd' ▸ symRangePush_toOps st 1 (o1 + 2) d' hd1,
        show (symRangePop 0 (o0 + 2) 8).map (SymOp.toBioIoOp st) = popOps 0 e' from
          he' ▸ symRangePop_toOps st 0 (o0 + 2) e' he0]
      simp only [commProj_cons_pure, commProj_cons_evSet, commProj_cons_pop, commProj_nil,
        List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · rw [hRangeSucc, List.map_append]
      have hShift :
          (((List.range k).map fun j =>
              [SymOp.pop 1 (o1 + 10 * (j + 1)), .pop 1 (o1 + 10 * (j + 1) + 1)] ++
              symRangePop 1 (o1 + 2 + 10 * (j + 1)) 8 ++
              symRangePush 0 (o0 + 2 + 10 * (j + 1)) 8).flatten).map (SymOp.toBioIoOp st) =
          commProj (c1SgLoopTr sg1 d' e') := by
        rw [← hRec.2.1]
        congr 1
        congr 1
        apply List.map_congr_left
        intro j _
        simp only [show o1 + 10 * (j + 1) = o1 + 10 + 10 * j by omega,
          show o1 + 2 + 10 * (j + 1) = o1 + 10 + 2 + 10 * j by omega,
          show o0 + 2 + 10 * (j + 1) = o0 + 10 + 2 + 10 * j by omega]
      rw [hShift]
      simp only [c1SgLoopTr, c1SgIterTr, commProj_append, commProj_sgDe, commProj_purePcs,
        commProj_c1PopX17, commProj_flatten_map, List.map_append, List.map_cons, List.map_nil,
        SymOp.toBioIoOp, hq1, hr1, Nat.mul_zero, Nat.add_zero, List.append_nil]
      rw [show (symRangePop 1 (o1 + 2) 8).map (SymOp.toBioIoOp st) = popOps 1 d' from
          hd' ▸ symRangePop_toOps st 1 (o1 + 2) d' hd1,
        show (symRangePush 0 (o0 + 2) 8).map (SymOp.toBioIoOp st) = pushOps 0 e' from
          he' ▸ symRangePush_toOps st 0 (o0 + 2) e' he0]
      have hP : (e'.map fun w => commProj [(0x073e#32, .pure), (0x0740#32, .fifoPush 0 w),
          (0x0742#32, .pure), (0x0744#32, .pure), (0x0746#32, .pure)]).flatten = pushOps 0 e' := by
        clear hd' he' hRec hShift
        induction e' with
        | nil => rfl
        | cons w r ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl
      rw [hP]
      simp only [commProj_cons_pure, commProj_cons_pop, commProj_nil,
        List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · rw [hRangeSucc, List.map_append]
      have hShift :
          (((List.range k).map fun j =>
              [SymOp.push 3 (o3 + 4 * (j + 1)), .push 3 (o3 + 4 * (j + 1) + 1)] ++
              symEvWC 4 (j + 1) ++
              [.push 3 (o3 + 4 * (j + 1) + 2), .push 3 (o3 + 4 * (j + 1) + 3),
               .push 1 (o1 + 10 * (j + 1)), .push 1 (o1 + 10 * (j + 1) + 1),
               .push 0 (o0 + 10 * (j + 1)), .push 0 (o0 + 10 * (j + 1) + 1),
               .pop 2 (o2 + 2 * (j + 1)), .pop 2 (o2 + 2 * (j + 1) + 1)]).flatten).map
            (SymOp.toBioIoOp st) =
          commProj (c2SgLoopTrace m' f0' g0' sg2).1 := by
        rw [← hRec.2.2.1, List.map_flatten, List.map_flatten, List.map_map, List.map_map]
        congr 1
        apply List.map_congr_left
        intro j _
        unfold symEvWC
        simp only [Function.comp_apply, List.map_append, List.map_cons, List.map_nil,
          SymOp.toBioIoOp,
          show o3 + 4 * (j + 1) = o3 + 4 + 4 * j by omega,
          show o1 + 10 * (j + 1) = o1 + 10 + 10 * j by omega,
          show o0 + 10 * (j + 1) = o0 + 10 + 10 * j by omega,
          show o2 + 2 * (j + 1) = o2 + 2 + 2 * j by omega]
      rw [hShift]
      simp only [c2SgLoopTrace, c2SgRoundTr, hm, commProj_append, commProj_purePcs,
        commProj_c2DivstepsHalf, List.append_nil, List.nil_append, symEvWC, List.map_append,
        List.map_cons, List.map_nil, SymOp.toBioIoOp, Nat.mul_zero, Nat.add_zero,
        hu3, hv3, hq3, hr3, hq1, hr1, hu0, hv0, hf02, hg02,
        show (1#32 <<< (4 : Fin 10).val : BitVec 32) = 16#32 from rfl,
        show (1#24 <<< (4 : Fin 10).val : BitVec 24) = 16#24 from rfl]
      rfl
    · rw [hRangeSucc, List.map_append]
      have hShift :
          (((List.range k).map fun j =>
              [SymOp.pop 3 (o3 + 4 * (j + 1)), .pop 3 (o3 + 4 * (j + 1) + 1),
               .push 2 (o2 + 2 * (j + 1)),
               .pop 3 (o3 + 4 * (j + 1) + 2), .pop 3 (o3 + 4 * (j + 1) + 3),
               .push 2 (o2 + 2 * (j + 1) + 1)]).flatten).map (SymOp.toBioIoOp st) =
          commProj (c3SgLoopTrace f' g' sg3).1 := by
        rw [← hRec.2.2.2.1]
        congr 1
        congr 1
        apply List.map_congr_left
        intro j _
        simp only [show o3 + 4 * (j + 1) = o3 + 4 + 4 * j by omega,
          show o2 + 2 * (j + 1) = o2 + 2 + 2 * j by omega]
      rw [hShift]
      simp only [c3SgLoopTrace, hLens3, c3SgRoundStep, commProj_append, commProj_sgLimb0,
        commProj_purePcs, commProj_sgUpdateFg, List.append_nil,
        List.map_cons, List.map_nil, SymOp.toBioIoOp, Nat.mul_zero, Nat.add_zero,
        hu3, hv3, hq3, hr3, hf02, hg02]
      have hCl : commProj (if (k + 1) / 2 + 2 < 8 then [] else [(0x71e#32, BioIoOp.pure)]) = [] :=
        by
        split <;> rfl
      rw [hCl]
      simp only [commProj_cons_pure, commProj_cons_pop, commProj_cons_push, commProj_nil,
        List.append_nil, List.nil_append, List.cons_append]
      rfl
    · rw [List.cons_append, c0SgLoopEval_cons_of_ne_nil _ hne]
      exact hRec.2.2.2.2.1
    · simp only [c2SgLoopTrace, c2SgRoundTr, hm]
      exact hRec.2.2.2.2.2.1
    · simp only [c3SgLoopTrace, hLens3, c3SgRoundStep]
      exact hRec.2.2.2.2.2.2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
