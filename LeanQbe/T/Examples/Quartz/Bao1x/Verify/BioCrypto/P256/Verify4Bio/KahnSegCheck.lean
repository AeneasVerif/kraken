/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnSeg

/-!
# Linear-Time Vector-Clock Segment Checker (`P256.Verify4Bio.KahnSegCheck`)

`O(N)` single-pass Lamport vector-clock checker `checkSegOk` that verifies `SPlanOk` and
synthesizes a `SegSummary` in one pass, with soundness theorem `segBundle_of_check`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Linear-Time `O(N)` Vector-Clock Scanner -/

structure ScanSt where
  idx : Nat
  nPush : Vec4 Nat
  nPop : Vec4 Nat
  nSet : List Nat
  nClr : List Nat
  seenAny : Vec4 Bool
  coreVC : Vec4 (Vec4 Nat)
  pushVCs : Vec4 (List (Vec4 Nat))
  setVC : List (Vec4 Nat)
  lastWait : List (Option (CoreId × Nat × Nat))
  lastPush : Vec4 (Option (CoreId × Nat))
  firstPush : Vec4 (Option (CoreId × Vec4 Nat))
  lastPop : Vec4 (Option (CoreId × Nat))
  firstPop : Vec4 (Option (CoreId × Vec4 Nat))
  lastClr : List (Option (CoreId × Nat))
  firstSet : List (Option (CoreId × Vec4 Nat))
  firstAny3 : Option (CoreId × Vec4 Nat)

def initScanSt : ScanSt :=
  { idx := 0
    nPush := v4Zero
    nPop := v4Zero
    nSet := List.replicate 10 0
    nClr := List.replicate 10 0
    seenAny := v4False
    coreVC := ⟨v4Zero, v4Zero, v4Zero, v4Zero⟩
    pushVCs := ⟨[], [], [], []⟩
    setVC := List.replicate 10 v4Zero
    lastWait := List.replicate 10 none
    lastPush := ⟨none, none, none, none⟩
    firstPush := ⟨none, none, none, none⟩
    lastPop := ⟨none, none, none, none⟩
    firstPop := ⟨none, none, none, none⟩
    lastClr := List.replicate 10 none
    firstSet := List.replicate 10 none
    firstAny3 := none }

def ordOk (preVC : Vec4 Nat) (last : Option (CoreId × Nat)) : Bool :=
  match last with
  | none => true
  | some (c, i) => decide (i + 1 ≤ preVC.get c)

def scanStep (initN : Vec4 Nat) (initEv : List Nat) (st : ScanSt)
    (entry : CoreId × ShapeOp) : Option ScanSt :=
  if !sEntryWf entry then none else
  let cid := entry.1
  let op := entry.2
  let preVC := st.coreVC.get cid
  let baseVC := preVC.set cid (st.idx + 1)
  match op with
  | .push fid =>
    let rPush := st.nPush.get fid
    let rPop := st.nPop.get fid
    if !(initN.get fid + rPush < rPop + bioFifoDepth && !st.seenAny.get fid &&
         ordOk preVC (st.lastPush.get fid)) then none
    else
      let firstP := match st.firstPush.get fid with
        | some x => some x | none => some (cid, preVC)
      some { st with
        idx := st.idx + 1
        nPush := st.nPush.set fid (rPush + 1)
        coreVC := st.coreVC.set cid baseVC
        pushVCs := st.pushVCs.set fid (st.pushVCs.get fid ++ [baseVC])
        lastPush := st.lastPush.set fid (some (cid, st.idx))
        firstPush := st.firstPush.set fid firstP }
  | .pushAny fid =>
    let rPush := st.nPush.get fid
    let rPop := st.nPop.get fid
    if !(initN.get fid + rPush < rPop + bioFifoDepth && !st.seenAny.get fid &&
         ordOk preVC (st.lastPush.get fid) &&
         (if fid == 3 then ordOk preVC (st.lastPop.get 3) else true)) then none
    else
      let firstP := match st.firstPush.get fid with
        | some x => some x | none => some (cid, preVC)
      let firstA := if fid == 3 then
          match st.firstAny3 with | some x => some x | none => some (cid, preVC)
        else st.firstAny3
      some { st with
        idx := st.idx + 1
        nPush := st.nPush.set fid (rPush + 1)
        seenAny := st.seenAny.set fid true
        coreVC := st.coreVC.set cid baseVC
        pushVCs := st.pushVCs.set fid (st.pushVCs.get fid ++ [baseVC])
        lastPush := st.lastPush.set fid (some (cid, st.idx))
        firstPush := st.firstPush.set fid firstP
        firstAny3 := firstA }
  | .pop fid =>
    let rPush := st.nPush.get fid
    let rPop := st.nPop.get fid
    if !(rPop < initN.get fid + rPush && !st.seenAny.get fid &&
         ordOk preVC (st.lastPop.get fid)) then none
    else
      let newVC :=
        if initN.get fid ≤ rPop then
          vcMax baseVC ((st.pushVCs.get fid).getD (rPop - initN.get fid) v4Zero)
        else baseVC
      let firstPo := match st.firstPop.get fid with
        | some x => some x | none => some (cid, preVC)
      some { st with
        idx := st.idx + 1
        nPop := st.nPop.set fid (rPop + 1)
        coreVC := st.coreVC.set cid newVC
        lastPop := st.lastPop.set fid (some (cid, st.idx))
        firstPop := st.firstPop.set fid firstPo }
  | .evSet b =>
    let rSet := evAt st.nSet b
    let rClr := evAt st.nClr b
    if !(b < 10 && evAt initEv b + rSet == rClr &&
         ordOk preVC (st.lastClr.getD b none)) then none
    else
      let firstS := match st.firstSet.getD b none with
        | some x => some x | none => some (cid, preVC)
      some { st with
        idx := st.idx + 1
        nSet := listSet st.nSet b (rSet + 1)
        coreVC := st.coreVC.set cid baseVC
        setVC := listSet st.setVC b baseVC
        firstSet := listSet st.firstSet b firstS }
  | .evWait b =>
    let rSet := evAt st.nSet b
    let rClr := evAt st.nClr b
    if !(b < 10 && evAt initEv b + rSet == rClr + 1) then none
    else
      let newVC :=
        if evAt initEv b ≤ rClr then vcMax baseVC (st.setVC.getD b v4Zero)
        else baseVC
      some { st with
        idx := st.idx + 1
        coreVC := st.coreVC.set cid newVC
        lastWait := listSet st.lastWait b (some (cid, st.idx, rClr)) }
  | .evClr b =>
    let rSet := evAt st.nSet b
    let rClr := evAt st.nClr b
    let waitOk := match st.lastWait.getD b none with
      | some (wc, _, wcr) => wc == cid && wcr == rClr
      | none => false
    if !(b < 10 && evAt initEv b + rSet == rClr + 1 && waitOk) then none
    else
      some { st with
        idx := st.idx + 1
        nClr := listSet st.nClr b (rClr + 1)
        coreVC := st.coreVC.set cid baseVC
        lastClr := listSet st.lastClr b (some (cid, st.idx)) }
  | .halt =>
    some { st with idx := st.idx + 1, coreVC := st.coreVC.set cid baseVC }

def scanList (initN : Vec4 Nat) (initEv : List Nat) (st : ScanSt) : SPlan → Option ScanSt
  | [] => some st
  | e :: tl =>
    match scanStep initN initEv st e with
    | none => none
    | some st' => scanList initN initEv st' tl

def tailFromVC (coreVC : Vec4 (Vec4 Nat)) (last : Option (CoreId × Nat)) : Option (Vec4 Bool) :=
  last.map fun (c, i) =>
    ⟨decide (i + 1 ≤ coreVC.e0.get c), decide (i + 1 ≤ coreVC.e1.get c),
     decide (i + 1 ≤ coreVC.e2.get c), decide (i + 1 ≤ coreVC.e3.get c)⟩

def headFromVC (first : Option (CoreId × Vec4 Nat)) : Option (Vec4 Bool) :=
  first.map fun (c, preVC) =>
    ⟨c == 0 || decide (0 < preVC.e0), c == 1 || decide (0 < preVC.e1),
     c == 2 || decide (0 < preVC.e2), c == 3 || decide (0 < preVC.e3)⟩

def coreReachFromVC (coreVC : Vec4 (Vec4 Nat)) : Vec4 (Vec4 Bool) :=
  let row (cSrc : CoreId) : Vec4 Bool :=
    ⟨decide (0 < coreVC.e0.get cSrc), decide (0 < coreVC.e1.get cSrc),
     decide (0 < coreVC.e2.get cSrc), decide (0 < coreVC.e3.get cSrc)⟩
  ⟨row 0, row 1, row 2, row 3⟩

def summaryOfScan (initN : Vec4 Nat) (initEv : List Nat) (st : ScanSt) : SegSummary :=
  { initN := initN
    initEv := initEv
    finN := ⟨initN.e0 + st.nPush.e0 - st.nPop.e0, initN.e1 + st.nPush.e1 - st.nPop.e1,
      initN.e2 + st.nPush.e2 - st.nPop.e2, initN.e3 + st.nPush.e3 - st.nPop.e3⟩
    finEv := (List.range 10).map fun b => evAt initEv b + evAt st.nSet b - evAt st.nClr b
    noPushAny := !(st.seenAny.e0 || st.seenAny.e1 || st.seenAny.e2 || st.seenAny.e3)
    coreReach := coreReachFromVC st.coreVC
    pushTail := ⟨tailFromVC st.coreVC st.lastPush.e0, tailFromVC st.coreVC st.lastPush.e1,
      tailFromVC st.coreVC st.lastPush.e2, tailFromVC st.coreVC st.lastPush.e3⟩
    pushHead := ⟨headFromVC st.firstPush.e0, headFromVC st.firstPush.e1,
      headFromVC st.firstPush.e2, headFromVC st.firstPush.e3⟩
    popTail := ⟨tailFromVC st.coreVC st.lastPop.e0, tailFromVC st.coreVC st.lastPop.e1,
      tailFromVC st.coreVC st.lastPop.e2, tailFromVC st.coreVC st.lastPop.e3⟩
    popHead := ⟨headFromVC st.firstPop.e0, headFromVC st.firstPop.e1,
      headFromVC st.firstPop.e2, headFromVC st.firstPop.e3⟩
    clrTail := (List.range 10).map fun b => tailFromVC st.coreVC (st.lastClr.getD b none)
    setHead := (List.range 10).map fun b => headFromVC (st.firstSet.getD b none)
    any3Head := headFromVC st.firstAny3 }

def checkSegOk (initN : Vec4 Nat) (initEv : List Nat) (s : SPlan) : Option SegSummary :=
  if initEv.length != 10 then none
  else
    match scanList initN initEv initScanSt s with
    | none => none
    | some st =>
      if (st.nPop.e0 ≤ initN.e0 + st.nPush.e0) &&
         (st.nPop.e1 ≤ initN.e1 + st.nPush.e1) &&
         (st.nPop.e2 ≤ initN.e2 + st.nPush.e2) &&
         (st.nPop.e3 ≤ initN.e3 + st.nPush.e3) &&
         ((List.range 10).all fun b => decide (evAt st.nClr b ≤ evAt initEv b + evAt st.nSet b))
      then some (summaryOfScan initN initEv st)
      else none

end

/-! ## 2. Vector-Clock Invariant Structure & Step Helpers -/

private def VcSound (initN : Vec4 Nat) (initEv : Nat →
    Nat) (s : SPlan) (vc : Vec4 Nat) (k : Nat) : Prop :=
  ∀ c : CoreId, ∀ m, vc.get c = m + 1 →
    ∃ hm : m < s.length, m ≤ k ∧ (s[m]'hm).1 = c ∧ HwCausalEq initN initEv s m k

private def LastInv (s : SPlan) (n : Nat) (hn : n ≤ s.length)
    (p : CoreId × ShapeOp → Bool) (last : Option (CoreId × Nat)) : Prop :=
  match last with
  | none => ∀ i (hi : i < n), p (s[i]'(Nat.lt_of_lt_of_le hi hn)) = false
  | some (lc, li) => ∃ hli : li < n, (s[li]'(Nat.lt_of_lt_of_le hli hn)).1 = lc ∧
      p (s[li]'(Nat.lt_of_lt_of_le hli hn)) = true ∧
      (∀ i (hi : i < n), p (s[i]'(Nat.lt_of_lt_of_le hi hn)) = true → i ≤ li)

private structure ScanInv (initN : Vec4 Nat) (initEv : List Nat) (s : SPlan) (st : ScanSt) : Prop
    where
  idxLe : st.idx ≤ s.length
  hLS : st.nSet.length = 10
  hLC : st.nClr.length = 10
  hLSV : st.setVC.length = 10
  hLW : st.lastWait.length = 10
  hLCl : st.lastClr.length = 10
  hLFS : st.firstSet.length = 10
  hPlanOk : SPlanOk initN (evAt initEv) (s.take st.idx)
  hFifoCnt : ∀ fid : FifoId, st.nPush.get fid = pushRankBefore s st.idx fid ∧
    st.nPop.get fid = popRankBefore s st.idx fid ∧
    (st.seenAny.get fid = false → ∀ i (hi : i < st.idx),
      (s[i]'(Nat.lt_of_lt_of_le hi idxLe)).2 ≠ .pushAny fid)
  hEvCnt : ∀ b, b < 10 → evAt st.nSet b = setRankBefore s st.idx b ∧
    evAt st.nClr b = clrRankBefore s st.idx b
  hCoreVC : ∀ c : CoreId,
    ((st.coreVC.get c).get c = 0 → ∀ i (hi : i < st.idx),
      (s[i]'(Nat.lt_of_lt_of_le hi idxLe)).1 ≠ c) ∧
    (∀ k, (st.coreVC.get c).get c = k + 1 →
      ∃ hk : k < st.idx, (s[k]'(Nat.lt_of_lt_of_le hk idxLe)).1 = c ∧
        (∀ i (hi : i < st.idx), (s[i]'(Nat.lt_of_lt_of_le hi idxLe)).1 = c → i ≤ k) ∧
        VcSound initN (evAt initEv) (s.take st.idx) (st.coreVC.get c) k) ∧
    (∀ c2 m, (st.coreVC.get c).get c2 = m + 1 → 0 < (st.coreVC.get c).get c)
  hPushVCs : ∀ fid : FifoId, (st.pushVCs.get fid).length = st.nPush.get fid ∧
    ∀ r, r < st.nPush.get fid →
      ∃ p, ∃ hp : p < st.idx, isPushF fid (s[p]'(Nat.lt_of_lt_of_le hp idxLe)).2 = true ∧
        pushRankBefore s p fid = r ∧
        VcSound initN (evAt initEv) (s.take st.idx) ((st.pushVCs.get fid).getD r v4Zero) p
  hSetVC : ∀ b, b < 10 → ∀ r, r < evAt st.nSet b → r + 1 = evAt st.nSet b →
    ∃ p, ∃ hp : p < st.idx, isEvSetB b (s[p]'(Nat.lt_of_lt_of_le hp idxLe)).2 = true ∧
      setRankBefore s p b = r ∧
      VcSound initN (evAt initEv) (s.take st.idx) (st.setVC.getD b v4Zero) p
  hWait : ∀ b, b < 10 → match st.lastWait.getD b none with
    | none => True
    | some (wc, wi, wcr) => ∃ hwi : wi < st.idx, (s[wi]'(Nat.lt_of_lt_of_le hwi idxLe)).1 = wc ∧
        (s[wi]'(Nat.lt_of_lt_of_le hwi idxLe)).2 = .evWait b ∧ clrRankBefore s wi b = wcr
  hLastPu : ∀ fid : FifoId, LastInv s st.idx idxLe (fun x => isPushF fid x.2) (st.lastPush.get fid)
  hLastPo : ∀ fid : FifoId, LastInv s st.idx idxLe (fun x => isPopF fid x.2) (st.lastPop.get fid)
  hLastCl : ∀ b, b < 10 → LastInv s st.idx idxLe (fun x => isEvClrB b x.2) (st.lastClr.getD b none)
  hFirstPu : ∀ fid : FifoId, HeadOk initN (evAt initEv) (s.take st.idx) (fun x => isPushF fid x.2)
    (headFromVC (st.firstPush.get fid))
  hFirstPo : ∀ fid : FifoId, HeadOk initN (evAt initEv) (s.take st.idx) (fun x => isPopF fid x.2)
    (headFromVC (st.firstPop.get fid))
  hFirstSe : ∀ b, b < 10 → HeadOk initN (evAt initEv) (s.take st.idx) (fun x => isEvSetB b x.2)
    (headFromVC (st.firstSet.getD b none))
  hFirstAn : HeadOk initN (evAt initEv) (s.take st.idx) (fun x => x.2 == .pushAny 3)
    (headFromVC st.firstAny3)

private theorem take_succ_eq {α : Type} (l : List α) {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  induction l generalizing k with
  | nil => cases hk
  | cons a tl ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ hk))

private theorem countP_take_succ' {α : Type} (l : List α) (p : α →
    Bool) {i : Nat} (hi : i < l.length) :
    (l.take (i + 1)).countP p = (l.take i).countP p + if p (l[i]'hi) then 1 else 0 := by
  rw [take_succ_eq l hi, List.countP_append, List.countP_singleton]

private theorem vcSound_extend {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {n k : Nat} (hn : n < s.length) {vc : Vec4 Nat}
    (h : VcSound initN initEv (s.take n) vc k) :
    VcSound initN initEv (s.take (n + 1)) vc k := by
  intro c m hm
  obtain ⟨hmL, hmk, hmc, hcaus⟩ := h c m hm
  rw [take_succ_eq s hn]
  refine ⟨by rw [List.length_append]; omega, hmk, ?_, hwCausalEq_append_left hcaus⟩
  rw [List.getElem_append_left hmL]; exact hmc

private theorem vcSound_base {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {n : Nat} (hn : n < s.length) {cid : CoreId} (hcid : (s[n]'hn).1 = cid)
    {preVC : Vec4 Nat}
    (hPre0 : preVC.get cid = 0 → ∀ c2 m, preVC.get c2 = m + 1 → False)
    (hPreK : ∀ k, preVC.get cid = k + 1 →
      ∃ hk : k < n, (s[k]'(by omega)).1 = cid ∧ VcSound initN initEv (s.take n) preVC k) :
    VcSound initN initEv (s.take (n + 1)) (preVC.set cid (n + 1)) n := by
  intro c m hm
  have hlen1 : (s.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
  by_cases hc : c = cid
  · subst hc
    rw [Vec4.get_set_same] at hm
    have hmn : m = n := by omega
    rcases hmn with rfl
    refine ⟨by omega, Nat.le_refl _, ?_, .refl m (by omega)⟩
    rw [List.getElem_take]; exact hcid
  · rw [Vec4.get_set_of_ne _ (Ne.symm hc)] at hm
    cases hp : preVC.get cid with
    | zero => exact False.elim (hPre0 hp c m hm)
    | succ k =>
      obtain ⟨hk, hkc, hvc⟩ := hPreK k hp
      obtain ⟨hmL, hmk, hmc, hcaus⟩ := vcSound_extend hn hvc c m hm
      have hkL : k < (s.take (n + 1)).length := by omega
      have hkn : HwCausalEq initN initEv (s.take (n + 1)) k n :=
        hwCausalEq_prog' hkL (by omega) (by omega)
          (by rw [List.getElem_take, List.getElem_take]; exact hkc.trans hcid.symm)
      exact ⟨hmL, by omega, hmc, hwCausalEq_trans' hcaus hkn⟩

private theorem vcSound_max {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {vc1 vc2 : Vec4 Nat} {k : Nat}
    (h1 : VcSound initN initEv s vc1 k) (h2 : VcSound initN initEv s vc2 k) :
    VcSound initN initEv s (vcMax vc1 vc2) k := by
  intro c m hm
  rw [vcMax_get] at hm
  by_cases hge : vc1.get c ≥ vc2.get c
  · rw [Nat.max_eq_left hge] at hm; exact h1 c m hm
  · rw [Nat.max_eq_right (by omega)] at hm; exact h2 c m hm

private theorem vcSound_step_pred {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {vc : Vec4 Nat} {p k : Nat}
    (hp : VcSound initN initEv s vc p) (hpred : HwPred initN initEv s p k) :
    VcSound initN initEv s vc k := by
  intro c m hm
  obtain ⟨hmL, hmp, hmc, hcaus⟩ := hp c m hm
  exact ⟨hmL, by have := hpred.2.2.1; omega, hmc,
    hwCausalEq_trans' hcaus (.step hpred (.refl k hpred.2.1))⟩

private theorem ordOk_witness {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {n : Nat} (hn : n < s.length) {cid : CoreId}
    {preVC : Vec4 Nat}
    (hPre0 : preVC.get cid = 0 → ∀ c2 m, preVC.get c2 = m + 1 → False)
    (hPreK : ∀ k, preVC.get cid = k + 1 →
      ∃ hk : k < n, (s[k]'(by omega)).1 = cid ∧ VcSound initN initEv (s.take n) preVC k)
    {lc : CoreId} {li : Nat} (hli : li < n) (hlc : (s[li]'(by omega)).1 = lc)
    (hord : ordOk preVC (some (lc, li)) = true) :
    ∃ r, ∃ hr : r < n, ((s.take (n + 1))[r]'(by rw [List.length_take]; omega)).1 = cid ∧
      HwCausalEq initN initEv (s.take (n + 1)) li r := by
  simp only [ordOk, decide_eq_true_eq] at hord
  cases hpc : preVC.get cid with
  | zero =>
    cases hpl : preVC.get lc with
    | zero => omega
    | succ m => exact False.elim (hPre0 hpc lc m hpl)
  | succ k =>
    obtain ⟨hk, hkc, hvc⟩ := hPreK k hpc
    cases hpl : preVC.get lc with
    | zero => omega
    | succ m =>
      obtain ⟨hmL, hmk, hmc, hcaus⟩ := vcSound_extend hn hvc lc m hpl
      have hliL : li < (s.take (n + 1)).length := by rw [List.length_take]; omega
      have hprog : HwCausalEq initN initEv (s.take (n + 1)) li m :=
        hwCausalEq_prog' hliL hmL (by omega) (by rw [List.getElem_take]; exact hlc.trans hmc.symm)
      exact ⟨k, hk, by rw [List.getElem_take]; exact hkc, hwCausalEq_trans' hprog hcaus⟩

private theorem headOk_extend_miss {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {n : Nat} (hn : n < s.length) {p : CoreId × ShapeOp → Bool}
    {oh : Option (Vec4 Bool)} (hH : HeadOk initN initEv (s.take n) p oh)
    (hmiss : p (s[n]'hn) = false) :
    HeadOk initN initEv (s.take (n + 1)) p oh := by
  rw [take_succ_eq s hn]
  cases oh with
  | none =>
    intro i hi
    by_cases hlt : i < (s.take n).length
    · rw [List.getElem_append_left hlt]; exact hH i hlt
    · have heq : i - (s.take n).length = 0 :=
        by rw [List.length_append, List.length_singleton] at hi; omega
      rw [List.getElem_append_right (by omega)]; simpa [heq] using hmiss
  | some v =>
    obtain ⟨⟨j0, hj0, hp0⟩, hBody⟩ := hH
    refine ⟨⟨j0, by rw [List.length_append]; omega,
      by rw [List.getElem_append_left hj0]; exact hp0⟩, ?_⟩
    intro j hj hpj c hvc
    by_cases hlt : j < (s.take n).length
    · rw [List.getElem_append_left hlt] at hpj ⊢
      rcases hBody j hlt hpj c hvc with hc | ⟨a, r, ha, hr, hac, hrc, har⟩
      · exact Or.inl hc
      · right
        exact ⟨a, r, ha, hr, by rw [List.getElem_append_left (Nat.lt_trans ha hlt)]; exact hac,
          by rw [List.getElem_append_left (Nat.lt_trans hr hlt)]; exact hrc,
          hwCausalEq_append_left har⟩
    · have heq : j - (s.take n).length = 0 :=
        by rw [List.length_append, List.length_singleton] at hj; omega
      rw [List.getElem_append_right (by omega)] at hpj
      simp only [heq, List.getElem_singleton, hmiss] at hpj; cases hpj

private theorem headOk_extend_hit {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {n : Nat} (hn : n < s.length) {cid : CoreId} (hcid : (s[n]'hn).1 = cid)
    {p : CoreId × ShapeOp → Bool} (hhit : p (s[n]'hn) = true)
    {first : Option (CoreId × Vec4 Nat)} {preVC : Vec4 Nat}
    (hH : HeadOk initN initEv (s.take n) p (headFromVC first))
    (hPre0 : preVC.get cid = 0 → ∀ c2 m, preVC.get c2 = m + 1 → False)
    (hPreK : ∀ k, preVC.get cid = k + 1 →
      ∃ hk : k < n, (s[k]'(by omega)).1 = cid ∧ VcSound initN initEv (s.take n) preVC k)
    (hCross : ∀ i (hi : i < n), p (s[i]'(by omega)) = true →
      ∃ r, ∃ hr : r < n, ((s.take (n + 1))[r]'(by rw [List.length_take]; omega)).1 = cid ∧
        HwCausalEq initN initEv (s.take (n + 1)) i r) :
    HeadOk initN initEv (s.take (n + 1)) p
      (headFromVC (match first with | some x => some x | none => some (cid, preVC))) := by
  have hlenN : (s.take n).length = n := by rw [List.length_take]; omega
  have hlen1 : (s.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
  cases first with
  | none =>
    simp only [headFromVC, Option.map_some]
    refine ⟨⟨n, by omega, by rw [List.getElem_take]; exact hhit⟩, ?_⟩
    intro j hj hpj c hvc
    by_cases hlt : j < n
    · have hp' : p ((s.take n)[j]'(by omega)) = false := hH j (by omega)
      rw [List.getElem_take] at hp' hpj
      rw [hp'] at hpj; cases hpj
    · have hjn : j = n := by omega
      subst hjn
      rw [List.getElem_take, hcid]
      have hvc' : (cid == c) = true ∨ 0 < preVC.get c := by
        rcases c with ⟨k, hk⟩
        match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp only [Vec4.get, Bool.or_eq_true, decide_eq_true_eq] at hvc; exact hvc
      rcases hvc' with heq | hpos
      · exact Or.inl (beq_iff_eq.mp heq).symm
      · cases hpc : preVC.get cid with
        | zero =>
          cases hpc2 : preVC.get c with
          | zero => omega
          | succ m => exact False.elim (hPre0 hpc c m hpc2)
        | succ k =>
          obtain ⟨hk, hkc, hvcS⟩ := hPreK k hpc
          cases hpc2 : preVC.get c with
          | zero => omega
          | succ m =>
            obtain ⟨hmL, hmk, hmc, hcaus⟩ := vcSound_extend hn hvcS c m hpc2
            right
            refine ⟨m, k, by omega, hk, hmc, by rw [List.getElem_take]; exact hkc, hcaus⟩
  | some x =>
    dsimp only
    obtain ⟨⟨j0, hj0, hp0⟩, hBody⟩ := hH
    have hj0Lt : j0 < n := by omega
    refine ⟨⟨j0, by omega, by rw [List.getElem_take]; simpa [List.getElem_take] using hp0⟩, ?_⟩
    intro j hj hpj c hvc
    by_cases hlt : j < n
    · have hj' : j < (s.take n).length := by omega
      have hpj' : p ((s.take n)[j]'hj') = true := by rw [List.getElem_take] at hpj ⊢; exact hpj
      rcases hBody j hj' hpj' c hvc with hc | ⟨a, r, ha, hr, hac, hrc, har⟩
      · left; rw [List.getElem_take] at hc ⊢; exact hc
      · right
        refine ⟨a, r, ha, hr, ?_, ?_, ?_⟩
        · simp only [List.getElem_take] at hac ⊢; exact hac
        · simp only [List.getElem_take] at hrc ⊢; exact hrc
        · have h1 : HwCausalEq initN initEv (s.take n ++ [s[n]'hn]) a r :=
            hwCausalEq_append_left har
          rwa [← take_succ_eq s hn] at h1
    · have hjn : j = n := by omega
      rcases hjn with rfl
      rw [List.getElem_take, hcid]
      have hp0' : p (s[j0]'(by omega)) = true := by simpa [List.getElem_take] using hp0
      obtain ⟨r, hr, hrc, hjr⟩ := hCross j0 hj0Lt hp0'
      rcases hBody j0 hj0 hp0 c hvc with hcj0 | ⟨a, r0, ha, hr0, hac, hr0c, har⟩
      · right
        refine ⟨j0, r, hj0Lt, hr, ?_, hrc, hjr⟩
        rw [List.getElem_take] at hcj0 ⊢; exact hcj0.symm
      · right
        refine ⟨a, r, by omega, hr, ?_, hrc, ?_⟩
        · rw [List.getElem_take] at hac ⊢; exact hac
        · have h1 : HwCausalEq initN initEv (s.take (j + 1)) a r0 := by
            rw [take_succ_eq s hn]; exact hwCausalEq_append_left har
          have h2 : HwCausalEq initN initEv (s.take (j + 1)) r0 j0 :=
            hwCausalEq_prog' (by omega) (by omega) (by omega)
              (by rw [List.getElem_take, List.getElem_take]; simpa [List.getElem_take] using hr0c)
          exact hwCausalEq_trans' h1 (hwCausalEq_trans' h2 hjr)

private theorem scanInv_init (initN : Vec4 Nat) (initEv : List Nat) (s : SPlan) :
    ScanInv initN initEv s initScanSt where
  idxLe := Nat.zero_le _
  hLS := by simp [initScanSt]
  hLC := by simp [initScanSt]
  hLSV := by simp [initScanSt]
  hLW := by simp [initScanSt]
  hLCl := by simp [initScanSt]
  hLFS := by simp [initScanSt]
  hPlanOk := by
    change SPlanOk initN (evAt initEv) (s.take 0)
    rw [List.take_zero]
    exact ⟨⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
       (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩
  hFifoCnt := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      exact ⟨by simp [initScanSt, pushRankBefore, Vec4.get, v4Zero],
        by simp [initScanSt, popRankBefore, Vec4.get, v4Zero], fun _ _ h => by cases h⟩
  hEvCnt := fun b hb => by
    have hrep : (List.replicate 10 0).getD b 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ↓reduceIte,
        Option.getD_some]
    exact ⟨by dsimp only [initScanSt, evAt, setRankBefore]; rw [hrep]; rfl,
      by dsimp only [initScanSt, evAt, clrRankBefore]; rw [hrep]; rfl⟩
  hCoreVC := fun c => by
    refine ⟨(fun _ _ h => by cases h), fun k hk => ?_, fun c2 m hm => ?_⟩
    · have hz : (initScanSt.coreVC.get c).get c = 0 := by
        rcases c with ⟨j, hj⟩; match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      omega
    · have hz : (initScanSt.coreVC.get c).get c2 = 0 := by
        rcases c with ⟨j1, hj1⟩; rcases c2 with ⟨j2, hj2⟩
        match j1, hj1, j2, hj2 with
        | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
        | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
        | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
        | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
      omega
  hPushVCs := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      exact ⟨by simp [initScanSt, Vec4.get, v4Zero], fun r hr => by simp [initScanSt, Vec4.get,
        v4Zero] at hr⟩
  hSetVC := fun b hb r hr => by
    have hrep : (List.replicate 10 0).getD b 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ↓reduceIte,
        Option.getD_some]
    dsimp only [initScanSt, evAt] at hr; rw [hrep] at hr; omega
  hWait := fun b hb => by
    have hrep : (List.replicate 10 (none : Option (CoreId × Nat × Nat))).getD b none = none := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ↓reduceIte,
        Option.getD_some]
    dsimp only [initScanSt]; rw [hrep]; trivial
  hLastPu := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => intro _ h; simp [initScanSt] at h
  hLastPo := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => intro _ h; simp [initScanSt] at h
  hLastCl := fun b hb => by
    have hrep : (List.replicate 10 (none : Option (CoreId × Nat))).getD b none = none := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ↓reduceIte,
        Option.getD_some]
    dsimp only [initScanSt, LastInv]; rw [hrep]; intro _ h; cases h
  hFirstPu := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [initScanSt, List.take_zero, Vec4.get, headFromVC, Option.map_none,
        HeadOk]; intro _ h; cases h
  hFirstPo := fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [initScanSt, List.take_zero, Vec4.get, headFromVC, Option.map_none,
        HeadOk]; intro _ h; cases h
  hFirstSe := fun b hb => by
    have hrep : (List.replicate 10 (none : Option (CoreId × Vec4 Nat))).getD b none = none := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ↓reduceIte,
        Option.getD_some]
    dsimp only [initScanSt]; rw [hrep]; simp only [List.take_zero, headFromVC, Option.map_none,
      HeadOk]; intro _ h; cases h
  hFirstAn := by
    simp only [initScanSt, List.take_zero, headFromVC, Option.map_none, HeadOk]
    intro _ h; cases h

private theorem sPlanCausalOk_extend {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {n : Nat} (hn : n < s.length)
    (hPrev : SPlanCausalOk initN initEv (s.take n))
    (hNewPush : ∀ i (hi : i < n) fid, isPushF fid (s[i]'(by omega)).2 = true →
      isPushF fid (s[n]'hn).2 = true →
      ∃ r, ∃ hr : r < n, ((s.take (n + 1))[r]'(by rw [List.length_take]; omega)).1 = (s[n]'hn).1 ∧
        HwCausalEq initN initEv (s.take (n + 1)) i r)
    (hNewPop : ∀ i (hi : i < n) fid, isPopF fid (s[i]'(by omega)).2 = true →
      isPopF fid (s[n]'hn).2 = true →
      ∃ r, ∃ hr : r < n, ((s.take (n + 1))[r]'(by rw [List.length_take]; omega)).1 = (s[n]'hn).1 ∧
        HwCausalEq initN initEv (s.take (n + 1)) i r)
    (hNewEv : ∀ i (hi : i < n) b, isEvClrB b (s[i]'(by omega)).2 = true →
      isEvSetB b (s[n]'hn).2 = true →
      ∃ r, ∃ hr : r < n, ((s.take (n + 1))[r]'(by rw [List.length_take]; omega)).1 = (s[n]'hn).1 ∧
        HwCausalEq initN initEv (s.take (n + 1)) i r)
    (hNewAny : ∀ i (hi : i < n), isPopF 3 (s[i]'(by omega)).2 = true →
      (s[n]'hn).2 = .pushAny 3 →
      ∃ r, ∃ hr : r < n, ((s.take (n + 1))[r]'(by rw [List.length_take]; omega)).1 = (s[n]'hn).1 ∧
        HwCausalEq initN initEv (s.take (n + 1)) i r) :
    SPlanCausalOk initN initEv (s.take (n + 1)) := by
  have lift : ∀ {p₁ p₂ : CoreId × ShapeOp → Bool},
      (∀ i j (hi : i < (s.take n).length) (hj : j < (s.take n).length), i < j →
        p₁ ((s.take n)[i]'hi) = true → p₂ ((s.take n)[j]'hj) = true →
        ∃ r, ∃ hr : r < j, ((s.take n)[r]'(Nat.lt_trans hr hj)).1 = ((s.take n)[j]'hj).1 ∧
          HwCausalEq initN initEv (s.take n) i r) →
      (∀ i (hi : i < n), p₁ (s[i]'(by omega)) = true → p₂ (s[n]'hn) = true →
        ∃ r, ∃ hr : r < n, ((s.take (n + 1))[r]'(by rw [List.length_take]; omega)).1 = (s[n]'hn).1 ∧
          HwCausalEq initN initEv (s.take (n + 1)) i r) →
      ∀ i j (hi : i < (s.take (n + 1)).length) (hj : j < (s.take (n + 1)).length), i < j →
        p₁ ((s.take (n + 1))[i]'hi) = true → p₂ ((s.take (n + 1))[j]'hj) = true →
        ∃ r, ∃ hr : r < j, ((s.take (n + 1))[r]'(Nat.lt_trans hr hj)).1 =
          ((s.take (n + 1))[j]'hj).1 ∧
          HwCausalEq initN initEv (s.take (n + 1)) i r := by
    intro p₁ p₂ hP hN i j hi hj hlt hp1 hp2
    have hlen1 : (s.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
    have hlenN : (s.take n).length = n := by rw [List.length_take]; omega
    by_cases hjn : j < n
    · have hi' : i < (s.take n).length := by omega
      have hj' : j < (s.take n).length := by omega
      rw [List.getElem_take] at hp1 hp2 ⊢
      obtain ⟨r, hr, hrc, hir⟩ := hP i j hi' hj' hlt (by simpa [List.getElem_take] using hp1)
        (by simpa [List.getElem_take] using hp2)
      refine ⟨r, hr, ?_, ?_⟩
      · rw [List.getElem_take]; simpa [List.getElem_take] using hrc
      · rw [take_succ_eq s hn]; exact hwCausalEq_append_left hir
    · have hjeq : j = n := by omega
      subst hjeq
      rw [List.getElem_take] at hp1 hp2 ⊢
      exact hN i hlt hp1 hp2
  refine ⟨fun i j hi hj hlt fid =>
      lift (p₁ := fun x => isPushF fid x.2) (p₂ := fun x => isPushF fid x.2)
        (fun a b ha hb h => hPrev.1 a b ha hb h fid)
        (fun a ha => hNewPush a ha fid) i j hi hj hlt,
    fun i j hi hj hlt fid =>
      lift (p₁ := fun x => isPopF fid x.2) (p₂ := fun x => isPopF fid x.2)
        (fun a b ha hb h => hPrev.2.1 a b ha hb h fid)
        (fun a ha => hNewPop a ha fid) i j hi hj hlt,
    fun i j hi hj hlt b =>
      lift (p₁ := fun x => isEvClrB b x.2) (p₂ := fun x => isEvSetB b x.2)
        (fun a c ha hc h => hPrev.2.2.1 a c ha hc h b)
        (fun a ha => hNewEv a ha b) i j hi hj hlt,
    fun i j hi hj hlt h1 h2 =>
      lift (p₁ := fun x => isPopF 3 x.2) (p₂ := fun x => x.2 == .pushAny 3)
        (fun a b ha hb h ha1 hb1 => hPrev.2.2.2 a b ha hb h ha1 (beq_iff_eq.mp hb1))
        (fun a ha ha1 hb1 => hNewAny a ha ha1 (beq_iff_eq.mp hb1))
        i j hi hj hlt h1 (beq_iff_eq.mpr h2)⟩

private theorem sPlanSerialOk_extend {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {n : Nat} (hn : n < s.length)
    (hPrev : SPlanSerialOk initN initEv (s.take n))
    (hWfN : sEntryWf (s[n]'hn) = true)
    (hSerN : match (s[n]'hn).2 with
      | .push fid | .pushAny fid =>
        initN.get fid + pushRankBefore s n fid < popRankBefore s n fid + bioFifoDepth ∧
        (∀ j (hj : j < n), (s[j]'(by omega)).2 ≠ .pushAny fid)
      | .pop fid =>
        popRankBefore s n fid < initN.get fid + pushRankBefore s n fid ∧
        (∀ j (hj : j < n), (s[j]'(by omega)).2 ≠ .pushAny fid)
      | .evSet b => initEv b + setRankBefore s n b = clrRankBefore s n b
      | .evWait b => initEv b + setRankBefore s n b = clrRankBefore s n b + 1
      | .evClr b =>
        initEv b + setRankBefore s n b = clrRankBefore s n b + 1 ∧
        ∃ w, ∃ hw : w < n, (s[w]'(by omega)).1 = (s[n]'hn).1 ∧
          (s[w]'(by omega)).2 = .evWait b ∧ clrRankBefore s w b = clrRankBefore s n b
      | .halt => True) :
    SPlanSerialOk initN initEv (s.take (n + 1)) := by
  have hlen1 : (s.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
  have hlenN : (s.take n).length = n := by rw [List.length_take]; omega
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases hlt : i < n
    · have := hPrev.1 i (by omega); simpa [List.getElem_take] using this
    · have heq : i = n := by omega
      subst heq; rw [List.getElem_take]; exact hWfN
  · by_cases hlt : i < n
    · have h1 := hPrev.2 i (by omega)
      have htEq : ∀ k, k ≤ n → (s.take (n + 1)).take k = (s.take n).take k := fun k hk => by
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), Nat.min_eq_left hk]
      simp only [List.getElem_take] at h1 ⊢
      cases hop : (s[i]'(by omega)).2 with
      | push fid | pushAny fid =>
        rw [hop] at h1; dsimp only at h1
        refine ⟨by simpa only [pushRankBefore, popRankBefore, htEq i (by omega)] using h1.1,
          fun j hj => by simpa [List.getElem_take] using h1.2 j hj⟩
      | pop fid =>
        rw [hop] at h1; dsimp only at h1
        refine ⟨by simpa only [pushRankBefore, popRankBefore, htEq i (by omega)] using h1.1,
          fun j hj => by simpa [List.getElem_take] using h1.2 j hj⟩
      | evSet b | evWait b =>
        rw [hop] at h1; dsimp only at h1
        simpa only [setRankBefore, clrRankBefore, htEq i (by omega)] using h1
      | evClr b =>
        rw [hop] at h1; dsimp only at h1
        rcases h1 with ⟨hbal, w, hw, hwc, hww, hcr⟩
        refine ⟨by simpa only [setRankBefore, clrRankBefore, htEq i (by omega)] using hbal,
          w, hw, by simpa [List.getElem_take] using hwc,
          by simpa [List.getElem_take] using hww,
          by simpa only [clrRankBefore, htEq w (by omega), htEq i (by omega)] using hcr⟩
      | halt => trivial
    · have hin : i = n := by omega
      subst hin
      have htN : (s.take (i + 1)).take i = s.take i := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_succ i)]
      simp only [List.getElem_take]
      cases hop : (s[i]'hn).2 with
      | push fid | pushAny fid =>
        rw [hop] at hSerN; dsimp only at hSerN
        refine ⟨by simpa only [pushRankBefore, popRankBefore, htN] using hSerN.1,
          fun j hj => hSerN.2 j hj⟩
      | pop fid =>
        rw [hop] at hSerN; dsimp only at hSerN
        refine ⟨by simpa only [pushRankBefore, popRankBefore, htN] using hSerN.1,
          fun j hj => hSerN.2 j hj⟩
      | evSet b | evWait b =>
        rw [hop] at hSerN; dsimp only at hSerN
        simpa only [setRankBefore, clrRankBefore, htN] using hSerN
      | evClr b =>
        rw [hop] at hSerN; dsimp only at hSerN
        rcases hSerN with ⟨hbal, w, hw, hwc, hww, hcr⟩
        refine ⟨by simpa only [setRankBefore, clrRankBefore, htN] using hbal,
          w, hw, hwc, hww,
          by simpa only [clrRankBefore, htN, List.take_take,
            Nat.min_eq_left (show w ≤ i + 1 by omega)] using hcr⟩
      | halt => trivial

/-! ## 3. Shared Step-Preservation Helpers -/

private structure StepCtx (initN : Vec4 Nat) (initEv : List Nat) (s : SPlan) (st : ScanSt)
    (hlt : st.idx < s.length) where
  hInv : ScanInv initN initEv s st
  hwf : sEntryWf (s[st.idx]'hlt) = true

private theorem ctx_pre0 {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) (cid : CoreId)
    (h0 : (st.coreVC.get cid).get cid = 0) (c2 : CoreId) (m : Nat)
    (hm : (st.coreVC.get cid).get c2 = m + 1) : False := by
  have := (ctx.hInv.hCoreVC cid).2.2 c2 m hm; omega

private theorem ctx_preK {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) (cid : CoreId) (k : Nat)
    (hk : (st.coreVC.get cid).get cid = k + 1) :
    ∃ hkl : k < st.idx, (s[k]'(by omega)).1 = cid ∧
      VcSound initN (evAt initEv) (s.take st.idx) (st.coreVC.get cid) k := by
  obtain ⟨h1, h2, _, h4⟩ := (ctx.hInv.hCoreVC cid).2.1 k hk
  exact ⟨h1, h2, h4⟩

private theorem ctx_coreVCStep {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt)
    {newVC : Vec4 Nat} (hnewCid : newVC.get (s[st.idx]'hlt).1 = st.idx + 1)
    (hnewS : VcSound initN (evAt initEv) (s.take (st.idx + 1)) newVC st.idx) (c : CoreId) :
    (((st.coreVC.set (s[st.idx]'hlt).1 newVC).get c).get c = 0 →
      ∀ i (hi : i < st.idx + 1), (s[i]'(Nat.lt_of_lt_of_le hi hlt)).1 ≠ c) ∧
    (∀ k, ((st.coreVC.set (s[st.idx]'hlt).1 newVC).get c).get c = k + 1 →
      ∃ hk : k < st.idx + 1, (s[k]'(Nat.lt_of_lt_of_le hk hlt)).1 = c ∧
        (∀ i (hi : i < st.idx + 1), (s[i]'(Nat.lt_of_lt_of_le hi hlt)).1 = c → i ≤ k) ∧
        VcSound initN (evAt initEv) (s.take (st.idx + 1))
          ((st.coreVC.set (s[st.idx]'hlt).1 newVC).get c) k) ∧
    (∀ c2 m, ((st.coreVC.set (s[st.idx]'hlt).1 newVC).get c).get c2 = m + 1 →
      0 < ((st.coreVC.set (s[st.idx]'hlt).1 newVC).get c).get c) := by
  by_cases hc : c = (s[st.idx]'hlt).1
  · subst hc
    rw [Vec4.get_set_same, hnewCid]
    refine ⟨fun h => by omega, fun k hk => ?_, fun _ _ _ => by omega⟩
    have hkeq : k = st.idx := by omega
    subst hkeq
    exact ⟨Nat.lt_succ_self _, rfl, fun i hi _ => by have hi' : i < st.idx + 1 := hi; omega, hnewS⟩
  · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
    refine ⟨fun h0 i hi hci => ?_, fun k hk => ?_, (ctx.hInv.hCoreVC c).2.2⟩
    · by_cases hiLt : i < st.idx
      · exact (ctx.hInv.hCoreVC c).1 h0 i hiLt hci
      · have hieq : i = st.idx := by omega
        rcases hieq with rfl; exact hc hci.symm
    · obtain ⟨hkLt, hkc, hmax, hvc⟩ := (ctx.hInv.hCoreVC c).2.1 k hk
      refine ⟨by omega, hkc, fun i hi hci => ?_, vcSound_extend hlt hvc⟩
      by_cases hiLt : i < st.idx
      · exact hmax i hiLt hci
      · have hieq : i = st.idx := by omega
        rcases hieq with rfl; exact False.elim (hc hci.symm)

private theorem ctx_pushStepAll {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt)
    {i : Nat} (hi : i < st.idx) (fid : FifoId)
    (hpi : isPushF fid (s[i]'(by omega)).2 = true)
    (hord : ordOk (st.coreVC.get (s[st.idx]'hlt).1) (st.lastPush.get fid) = true) :
    ∃ r, ∃ hr : r < st.idx,
      ((s.take (st.idx + 1))[r]'(by rw [List.length_take]; omega)).1 = (s[st.idx]'hlt).1 ∧
      HwCausalEq initN (evAt initEv) (s.take (st.idx + 1)) i r := by
  have hCaus := ctx.hInv.hPlanOk.2
  cases hlp : st.lastPush.get fid with
  | none =>
    have hf := ctx.hInv.hLastPu fid; unfold LastInv at hf; rw [hlp] at hf
    have h0 := hf i hi; dsimp only at h0; rw [h0] at hpi; cases hpi
  | some p =>
    rcases p with ⟨lc, li⟩
    have hf := ctx.hInv.hLastPu fid; unfold LastInv at hf; rw [hlp] at hf
    obtain ⟨hli, hlc, hlpi, hmax⟩ := hf
    rw [hlp] at hord
    obtain ⟨r, hr, hrc, hlr⟩ := ordOk_witness hlt (ctx_pre0 ctx _) (ctx_preK ctx _) hli hlc hord
    have hle := hmax i hi hpi
    by_cases heq : i = li
    · subst heq; exact ⟨r, hr, hrc, hlr⟩
    · have hlenN : (s.take st.idx).length = st.idx := by rw [List.length_take]; omega
      obtain ⟨r1, hr1, hr1c, hir1⟩ := hCaus.1 i li (by omega) (by omega) (by omega) fid
        (by simpa [List.getElem_take] using hpi) (by simpa [List.getElem_take] using hlpi)
      have h1 : HwCausalEq initN (evAt initEv) (s.take (st.idx + 1)) i r1 := by
        rw [take_succ_eq s hlt]; exact hwCausalEq_append_left hir1
      have h2 : HwCausalEq initN (evAt initEv) (s.take (st.idx + 1)) r1 li :=
        hwCausalEq_prog' (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
          (by omega) (by simpa [List.getElem_take] using hr1c)
      exact ⟨r, hr, hrc, hwCausalEq_trans' h1 (hwCausalEq_trans' h2 hlr)⟩

private theorem ctx_popStepAll {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt)
    {i : Nat} (hi : i < st.idx) (fid : FifoId)
    (hpi : isPopF fid (s[i]'(by omega)).2 = true)
    (hord : ordOk (st.coreVC.get (s[st.idx]'hlt).1) (st.lastPop.get fid) = true) :
    ∃ r, ∃ hr : r < st.idx,
      ((s.take (st.idx + 1))[r]'(by rw [List.length_take]; omega)).1 = (s[st.idx]'hlt).1 ∧
      HwCausalEq initN (evAt initEv) (s.take (st.idx + 1)) i r := by
  have hCaus := ctx.hInv.hPlanOk.2
  cases hlp : st.lastPop.get fid with
  | none =>
    have hf := ctx.hInv.hLastPo fid; unfold LastInv at hf; rw [hlp] at hf
    have h0 := hf i hi; dsimp only at h0; rw [h0] at hpi; cases hpi
  | some p =>
    rcases p with ⟨lc, li⟩
    have hf := ctx.hInv.hLastPo fid; unfold LastInv at hf; rw [hlp] at hf
    obtain ⟨hli, hlc, hlpi, hmax⟩ := hf
    rw [hlp] at hord
    obtain ⟨r, hr, hrc, hlr⟩ := ordOk_witness hlt (ctx_pre0 ctx _) (ctx_preK ctx _) hli hlc hord
    have hle := hmax i hi hpi
    by_cases heq : i = li
    · subst heq; exact ⟨r, hr, hrc, hlr⟩
    · have hlenN : (s.take st.idx).length = st.idx := by rw [List.length_take]; omega
      obtain ⟨r1, hr1, hr1c, hir1⟩ := hCaus.2.1 i li (by omega) (by omega) (by omega) fid
        (by simpa [List.getElem_take] using hpi) (by simpa [List.getElem_take] using hlpi)
      have h1 : HwCausalEq initN (evAt initEv) (s.take (st.idx + 1)) i r1 := by
        rw [take_succ_eq s hlt]; exact hwCausalEq_append_left hir1
      have h2 : HwCausalEq initN (evAt initEv) (s.take (st.idx + 1)) r1 li :=
        hwCausalEq_prog' (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
          (by omega) (by simpa [List.getElem_take] using hr1c)
      exact ⟨r, hr, hrc, hwCausalEq_trans' h1 (hwCausalEq_trans' h2 hlr)⟩

private theorem ctx_clrStepAll {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt)
    {i : Nat} (hi : i < st.idx) (b : Nat) (hb : b < 10)
    (hci : isEvClrB b (s[i]'(by omega)).2 = true)
    (hord : ordOk (st.coreVC.get (s[st.idx]'hlt).1) (st.lastClr.getD b none) = true) :
    ∃ r, ∃ hr : r < st.idx,
      ((s.take (st.idx + 1))[r]'(by rw [List.length_take]; omega)).1 = (s[st.idx]'hlt).1 ∧
      HwCausalEq initN (evAt initEv) (s.take (st.idx + 1)) i r := by
  have hSer := ctx.hInv.hPlanOk.1
  cases hlc : st.lastClr.getD b none with
  | none =>
    have hf := ctx.hInv.hLastCl b hb; unfold LastInv at hf; rw [hlc] at hf
    have h0 := hf i hi; dsimp only at h0; rw [h0] at hci; cases hci
  | some p =>
    rcases p with ⟨lc, li⟩
    have hf := ctx.hInv.hLastCl b hb; unfold LastInv at hf; rw [hlc] at hf
    obtain ⟨hli, hlcEq, hlci, hmax⟩ := hf
    rw [hlc] at hord
    obtain ⟨r, hr, hrc, hlr⟩ := ordOk_witness hlt (ctx_pre0 ctx _) (ctx_preK ctx _) hli hlcEq hord
    have hle := hmax i hi hci
    have hw1 := hSer.1 i (by rw [List.length_take]; omega)
    have hw2 := hSer.1 li (by rw [List.length_take]; omega)
    have hb1 : (s[i]'(by omega)).2 = .evClr b :=
      by cases h : (s[i]'(by omega)).2 <;> simp [isEvClrB, h] at hci; subst hci; rfl
    have hb2 : (s[li]'(by omega)).2 = .evClr b :=
      by cases h : (s[li]'(by omega)).2 <;> simp [isEvClrB, h] at hlci; subst hlci; rfl
    simp only [List.getElem_take] at hw1 hw2
    have hp1 : s[i]'(by omega) = ((s[i]'(by omega)).1, .evClr b) := Prod.ext rfl hb1
    have hp2 : s[li]'(by omega) = ((s[li]'(by omega)).1, .evClr b) := Prod.ext rfl hb2
    rw [hp1] at hw1; rw [hp2] at hw2
    simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hw1 hw2
    have hprog : HwCausalEq initN (evAt initEv) (s.take (st.idx + 1)) i li :=
      hwCausalEq_prog' (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) hle
        (by rw [List.getElem_take, List.getElem_take]; exact hw1.2.symm.trans hw2.2)
    exact ⟨r, hr, hrc, hwCausalEq_trans' hprog hlr⟩

private theorem lastMiss_step {s : SPlan} {n : Nat} (hn : n < s.length)
    (p : CoreId × ShapeOp → Bool) {last : Option (CoreId × Nat)}
    (hPrev : LastInv s n (Nat.le_of_lt hn) p last)
    (hmf : p (s[n]'hn) = false) :
    LastInv s (n + 1) (Nat.succ_le_of_lt hn) p last := by
  cases last with
  | none =>
    intro i hi
    by_cases hlt' : i < n
    · exact hPrev i hlt'
    · have heq : i = n := by omega
      rcases heq with rfl; exact hmf
  | some x =>
    rcases x with ⟨lc, li⟩; obtain ⟨hli, h1, h2, h3⟩ := hPrev
    refine ⟨by omega, h1, h2, fun i hi hpi => ?_⟩
    by_cases hlt' : i < n
    · exact h3 i hlt' hpi
    · have heq : i = n := by omega
      rcases heq with rfl; rw [hmf] at hpi; cases hpi

private theorem pushVCs_extend_pres {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) (fid : FifoId) :
    (st.pushVCs.get fid).length = st.nPush.get fid ∧
    ∀ r, r < st.nPush.get fid →
      ∃ p, ∃ hp : p < st.idx + 1, isPushF fid (s[p]'(Nat.lt_of_lt_of_le hp hlt)).2 = true ∧
        pushRankBefore s p fid = r ∧
        VcSound initN (evAt initEv) (s.take (st.idx + 1)) ((st.pushVCs.get fid).getD r v4Zero) p :=
          by
  have hPushVCs := ctx.hInv.hPushVCs fid
  refine ⟨hPushVCs.1, fun r hr => ?_⟩
  obtain ⟨p, hp, hpp, hpr, hvc⟩ := hPushVCs.2 r hr
  exact ⟨p, by omega, hpp, hpr, vcSound_extend hlt hvc⟩

private theorem pushVCs_extend_hit {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) (fid : FifoId)
    (hpi : isPushF fid (s[st.idx]'hlt).2 = true) {baseVC : Vec4 Nat}
    (hBase : VcSound initN (evAt initEv) (s.take (st.idx + 1)) baseVC st.idx) :
    (st.pushVCs.get fid ++ [baseVC]).length = st.nPush.get fid + 1 ∧
    ∀ r, r < st.nPush.get fid + 1 →
      ∃ p, ∃ hp : p < st.idx + 1, isPushF fid (s[p]'(Nat.lt_of_lt_of_le hp hlt)).2 = true ∧
        pushRankBefore s p fid = r ∧
        VcSound initN (evAt initEv) (s.take (st.idx + 1))
          ((st.pushVCs.get fid ++ [baseVC]).getD r v4Zero) p := by
  have hPushVCs := ctx.hInv.hPushVCs fid
  have hFifoCnt := ctx.hInv.hFifoCnt fid
  rw [List.length_append, List.length_singleton]
  refine ⟨by rw [hPushVCs.1], fun r hr => ?_⟩
  by_cases hrLt : r < st.nPush.get fid
  · obtain ⟨p, hp, hpp, hpr, hvc⟩ := hPushVCs.2 r hrLt
    have hg : (st.pushVCs.get fid ++ [baseVC]).getD r v4Zero = (st.pushVCs.get fid).getD r v4Zero :=
      by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hPushVCs.1]; exact hrLt)]
    rw [hg]; exact ⟨p, by omega, hpp, hpr, vcSound_extend hlt hvc⟩
  · have hreq : r = st.nPush.get fid := by omega
    subst hreq
    have hg : (st.pushVCs.get fid ++ [baseVC]).getD (st.nPush.get fid) v4Zero = baseVC := by
      simp [List.getD_eq_getElem?_getD, hPushVCs.1]
    rw [hg]
    exact ⟨st.idx, Nat.lt_succ_self _, hpi, hFifoCnt.1.symm, hBase⟩

private theorem setVC_extend_pres {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) (b : Nat) (hb : b < 10)
    (r : Nat) (hr : r < evAt st.nSet b) (hreq : r + 1 = evAt st.nSet b) :
    ∃ p, ∃ hp : p < st.idx + 1, isEvSetB b (s[p]'(Nat.lt_of_lt_of_le hp hlt)).2 = true ∧
      setRankBefore s p b = r ∧
      VcSound initN (evAt initEv) (s.take (st.idx + 1)) (st.setVC.getD b v4Zero) p := by
  obtain ⟨p, hp, hps, hpr, hvc⟩ := ctx.hInv.hSetVC b hb r hr hreq
  exact ⟨p, by omega, hps, hpr, vcSound_extend hlt hvc⟩

private theorem wait_extend_pres {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) (b : Nat) (hb : b < 10) :
    match st.lastWait.getD b none with
    | none => True
    | some (wc, wi, wcr) => ∃ hwi : wi < st.idx + 1, (s[wi]'(Nat.lt_of_lt_of_le hwi hlt)).1 = wc ∧
        (s[wi]'(Nat.lt_of_lt_of_le hwi hlt)).2 = .evWait b ∧ clrRankBefore s wi b = wcr := by
  have hw := ctx.hInv.hWait b hb
  cases hg : st.lastWait.getD b none with
  | none => trivial
  | some x =>
    rw [hg] at hw; rcases x with ⟨wc, wi, wcr⟩
    obtain ⟨hwi, h1, h2, h3⟩ := hw; exact ⟨by omega, h1, h2, h3⟩

/-! ## 4. Per-Op `scanStep` Preservation Theorems -/

private theorem scanStep_push {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st st' : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) {fid : FifoId}
    (hop : (s[st.idx]'hlt).2 = .push fid)
    (hStep : scanStep initN initEv st (s[st.idx]'hlt) = some st') :
    st'.idx = st.idx + 1 ∧ ScanInv initN initEv s st' := by
  have hInv := ctx.hInv
  let cid := (s[st.idx]'hlt).1
  let preVC := st.coreVC.get cid
  let baseVC := preVC.set cid (st.idx + 1)
  have hBase : VcSound initN (evAt initEv) (s.take (st.idx + 1)) baseVC st.idx :=
    vcSound_base hlt rfl (ctx_pre0 ctx cid) (ctx_preK ctx cid)
  unfold scanStep at hStep
  simp only [ctx.hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hop] at hStep
  by_cases hcond : (decide (initN.get fid + st.nPush.get fid < st.nPop.get fid + bioFifoDepth) &&
      !st.seenAny.get fid && ordOk (st.coreVC.get (s[st.idx]'hlt).1) (st.lastPush.get fid)) = true
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨hdep, hnoA⟩, hord⟩
    have hDep' : initN.get fid + pushRankBefore s st.idx fid <
        popRankBefore s st.idx fid + bioFifoDepth := by have ⟨h1, h2, _⟩ := hInv.hFifoCnt fid; omega
    refine ⟨rfl, ?_⟩
    refine ⟨Nat.succ_le_of_lt hlt, hInv.hLS, hInv.hLC, hInv.hLSV, hInv.hLW, hInv.hLCl, hInv.hLFS,
      ⟨sPlanSerialOk_extend hlt hInv.hPlanOk.1 ctx.hwf (by simp only [hop]; exact ⟨hDep',
        (hInv.hFifoCnt fid).2.2 hnoA⟩),
       sPlanCausalOk_extend hlt hInv.hPlanOk.2
         (fun i hi f hpi hpn => by
           rw [hop] at hpn; have hfEq : f = fid := (beq_iff_eq.mp hpn).symm; subst hfEq
           exact ctx_pushStepAll ctx hi f hpi hord)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ h => by rw [hop] at h; cases h)⟩,
      fun f => ?_,
      fun b hb => ⟨(by rw [setRankBefore, countP_take_succ' s _ hlt, hop]
                       exact (hInv.hEvCnt b hb).1),
        by rw [clrRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hEvCnt b hb).2⟩,
      ctx_coreVCStep ctx (Vec4.get_set_same _ _ _) hBase,
      fun f => ?_, setVC_extend_pres ctx, wait_extend_pres ctx, fun f => ?_,
      fun f => lastMiss_step hlt (fun x => isPopF f x.2) (hInv.hLastPo f) (by rw [hop]; rfl),
      fun b hb => lastMiss_step hlt (fun x =>
        isEvClrB b x.2) (hInv.hLastCl b hb) (by rw [hop]; rfl),
      fun f => ?_,
      fun f => headOk_extend_miss hlt (hInv.hFirstPo f) (by rw [hop]; rfl),
      fun b hb => headOk_extend_miss hlt (hInv.hFirstSe b hb) (by rw [hop]; rfl),
      headOk_extend_miss hlt hInv.hFirstAn (by rw [hop]; rfl)⟩
    · by_cases hff : f = fid
      · subst hff
        refine ⟨(by rw [Vec4.get_set_same, pushRankBefore, countP_take_succ' s _ hlt, hop,
                        (hInv.hFifoCnt f).1]
                    simp [isPushF, pushRankBefore]),
          by rw [popRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).2.1,
          fun hfa i hi => by
            by_cases hiLt : i < st.idx
            · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
            · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx := by omega
              simp only [heq, hop]; intro h; cases h⟩
      · refine ⟨(by rw [Vec4.get_set_of_ne _ (Ne.symm hff), pushRankBefore,
                        countP_take_succ' s _ hlt, hop, (hInv.hFifoCnt f).1]
                    simp [isPushF, beq_false_of_ne (Ne.symm hff), pushRankBefore]),
          by rw [popRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).2.1,
          fun hfa i hi => by
            by_cases hiLt : i < st.idx
            · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
            · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx := by omega
              simp only [heq, hop]; intro h; cases h⟩
    · by_cases hff : f = fid
      · subst hff; rw [Vec4.get_set_same, Vec4.get_set_same]
        exact pushVCs_extend_hit ctx f (by rw [hop]; simp [isPushF]) hBase
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff), Vec4.get_set_of_ne _ (Ne.symm hff)]
        exact pushVCs_extend_pres ctx f
    · by_cases hff : f = fid
      · subst hff; rw [Vec4.get_set_same]
        exact ⟨Nat.lt_succ_self _, rfl, by dsimp only; rw [hop]; simp [isPushF], fun i hi _ =>
          by have hi' : i < st.idx + 1 := hi; omega⟩
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff)]
        exact lastMiss_step hlt (fun x => isPushF f x.2) (hInv.hLastPu f)
          (by rw [hop]; simp [isPushF, beq_false_of_ne (Ne.symm hff)])
    · by_cases hff : f = fid
      · subst hff; rw [Vec4.get_set_same]
        exact headOk_extend_hit hlt rfl (by rw [hop]; simp [isPushF])
          (hInv.hFirstPu f) (ctx_pre0 ctx cid) (ctx_preK ctx cid) (fun i hi hpi =>
            ctx_pushStepAll ctx hi f hpi hord)
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff)]
        exact headOk_extend_miss hlt (hInv.hFirstPu f) (by rw [hop]; simp [isPushF,
          beq_false_of_ne (Ne.symm hff)])
  · simp [hcond] at hStep

private theorem scanStep_pushAny {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan}
    {st st' : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) {fid : FifoId}
    (hop : (s[st.idx]'hlt).2 = .pushAny fid)
    (hStep : scanStep initN initEv st (s[st.idx]'hlt) = some st') :
    st'.idx = st.idx + 1 ∧ ScanInv initN initEv s st' := by
  have hInv := ctx.hInv
  let cid := (s[st.idx]'hlt).1
  let preVC := st.coreVC.get cid
  let baseVC := preVC.set cid (st.idx + 1)
  have hBase : VcSound initN (evAt initEv) (s.take (st.idx + 1)) baseVC st.idx :=
    vcSound_base hlt rfl (ctx_pre0 ctx cid) (ctx_preK ctx cid)
  unfold scanStep at hStep
  simp only [ctx.hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hop] at hStep
  by_cases hcond : (decide (initN.get fid + st.nPush.get fid < st.nPop.get fid + bioFifoDepth) &&
      !st.seenAny.get fid && ordOk (st.coreVC.get (s[st.idx]'hlt).1) (st.lastPush.get fid) &&
      (if fid == 3 then ordOk (st.coreVC.get (s[st.idx]'hlt).1) (st.lastPop.get 3) else true)) =
        true
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨hdep, hnoA⟩, hordPu⟩, hordAn⟩
    have hDep' : initN.get fid + pushRankBefore s st.idx fid <
        popRankBefore s st.idx fid + bioFifoDepth := by have ⟨h1, h2, _⟩ := hInv.hFifoCnt fid; omega
    refine ⟨rfl, ?_⟩
    refine ⟨Nat.succ_le_of_lt hlt, hInv.hLS, hInv.hLC, hInv.hLSV, hInv.hLW, hInv.hLCl, hInv.hLFS,
      ⟨sPlanSerialOk_extend hlt hInv.hPlanOk.1 ctx.hwf (by simp only [hop]; exact ⟨hDep',
        (hInv.hFifoCnt fid).2.2 hnoA⟩),
       sPlanCausalOk_extend hlt hInv.hPlanOk.2
         (fun i hi f hpi hpn => by
           rw [hop] at hpn; have hfEq : f = fid := (beq_iff_eq.mp hpn).symm; subst hfEq
           exact ctx_pushStepAll ctx hi f hpi hordPu)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun i hi hpi hpn => by
           rw [hop] at hpn; cases hpn; simp only [beq_self_eq_true, ↓reduceIte] at hordAn
           exact ctx_popStepAll ctx hi 3 hpi hordAn)⟩,
      fun f => ?_,
      fun b hb => ⟨(by rw [setRankBefore, countP_take_succ' s _ hlt, hop]
                       exact (hInv.hEvCnt b hb).1),
        by rw [clrRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hEvCnt b hb).2⟩,
      ctx_coreVCStep ctx (Vec4.get_set_same _ _ _) hBase,
      fun f => ?_, setVC_extend_pres ctx, wait_extend_pres ctx, fun f => ?_,
      fun f => lastMiss_step hlt (fun x => isPopF f x.2) (hInv.hLastPo f) (by rw [hop]; rfl),
      fun b hb => lastMiss_step hlt (fun x =>
        isEvClrB b x.2) (hInv.hLastCl b hb) (by rw [hop]; rfl),
      fun f => ?_,
      fun f => headOk_extend_miss hlt (hInv.hFirstPo f) (by rw [hop]; rfl),
      fun b hb => headOk_extend_miss hlt (hInv.hFirstSe b hb) (by rw [hop]; rfl),
      ?_⟩
    · by_cases hff : f = fid
      · subst hff
        refine ⟨(by rw [Vec4.get_set_same, pushRankBefore, countP_take_succ' s _ hlt, hop,
                        (hInv.hFifoCnt f).1]
                    simp [isPushF, pushRankBefore]),
          by rw [popRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).2.1,
          fun hfa => by rw [Vec4.get_set_same] at hfa; cases hfa⟩
      · refine ⟨(by rw [Vec4.get_set_of_ne _ (Ne.symm hff), pushRankBefore,
                        countP_take_succ' s _ hlt, hop, (hInv.hFifoCnt f).1]
                    simp [isPushF, beq_false_of_ne (Ne.symm hff), pushRankBefore]),
          by rw [popRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).2.1,
          fun hfa i hi => by
            rw [Vec4.get_set_of_ne _ (Ne.symm hff)] at hfa
            by_cases hiLt : i < st.idx
            · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
            · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx :=
                (by omega); simp only [heq, hop]
              intro h; cases h; exact hff rfl⟩
    · by_cases hff : f = fid
      · subst hff; rw [Vec4.get_set_same, Vec4.get_set_same]
        exact pushVCs_extend_hit ctx f (by rw [hop]; simp [isPushF]) hBase
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff), Vec4.get_set_of_ne _ (Ne.symm hff)]
        exact pushVCs_extend_pres ctx f
    · by_cases hff : f = fid
      · subst hff; rw [Vec4.get_set_same]
        exact ⟨Nat.lt_succ_self _, rfl, by dsimp only; rw [hop]; simp [isPushF], fun i hi _ =>
          by have hi' : i < st.idx + 1 := hi; omega⟩
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff)]
        exact lastMiss_step hlt (fun x => isPushF f x.2) (hInv.hLastPu f)
          (by rw [hop]; simp [isPushF, beq_false_of_ne (Ne.symm hff)])
    · by_cases hff : f = fid
      · subst hff; rw [Vec4.get_set_same]
        exact headOk_extend_hit hlt rfl (by rw [hop]; simp [isPushF])
          (hInv.hFirstPu f) (ctx_pre0 ctx cid) (ctx_preK ctx cid) (fun i hi hpi =>
            ctx_pushStepAll ctx hi f hpi hordPu)
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff)]
        exact headOk_extend_miss hlt (hInv.hFirstPu f) (by rw [hop]; simp [isPushF,
          beq_false_of_ne (Ne.symm hff)])
    · by_cases hf3 : fid = 3
      · subst hf3; simp only [beq_self_eq_true, ↓reduceIte]
        exact headOk_extend_hit hlt rfl (by rw [hop]; decide)
          hInv.hFirstAn (ctx_pre0 ctx cid) (ctx_preK ctx cid)
          (fun i hi hpi => False.elim ((hInv.hFifoCnt 3).2.2 hnoA i hi (beq_iff_eq.mp hpi)))
      · simp only [beq_false_of_ne hf3, Bool.false_eq_true, ↓reduceIte]
        exact headOk_extend_miss hlt hInv.hFirstAn
          (by rw [hop]; exact beq_false_of_ne (fun h => hf3 (ShapeOp.pushAny.inj h)))
  · have hcf := Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.not_false, ↓reduceIte] at hStep; cases hStep

private theorem scanStep_pop {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st st' : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) {fid : FifoId}
    (hop : (s[st.idx]'hlt).2 = .pop fid)
    (hStep : scanStep initN initEv st (s[st.idx]'hlt) = some st') :
    st'.idx = st.idx + 1 ∧ ScanInv initN initEv s st' := by
  have hInv := ctx.hInv
  let cid := (s[st.idx]'hlt).1
  let preVC := st.coreVC.get cid
  let baseVC := preVC.set cid (st.idx + 1)
  have hBase : VcSound initN (evAt initEv) (s.take (st.idx + 1)) baseVC st.idx :=
    vcSound_base hlt rfl (ctx_pre0 ctx cid) (ctx_preK ctx cid)
  unfold scanStep at hStep
  simp only [ctx.hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hop] at hStep
  by_cases hcond : (decide (st.nPop.get fid < initN.get fid + st.nPush.get fid) &&
      !st.seenAny.get fid && ordOk (st.coreVC.get (s[st.idx]'hlt).1) (st.lastPop.get fid)) = true
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨havl, hnoA⟩, hord⟩
    have hAvl' : popRankBefore s st.idx fid < initN.get fid + pushRankBefore s st.idx fid := by
      have ⟨h1, h2, _⟩ := hInv.hFifoCnt fid; omega
    let newVC := if initN.get fid ≤ st.nPop.get fid then
      vcMax baseVC ((st.pushVCs.get fid).getD (st.nPop.get fid - initN.get fid) v4Zero) else baseVC
    have hNewSound : VcSound initN (evAt initEv) (s.take (st.idx + 1)) newVC st.idx := by
      dsimp only [newVC]
      by_cases hge : initN.get fid ≤ st.nPop.get fid
      · rw [ite_eq_left hge]
        obtain ⟨p, hp, hpp, hpr, hvc⟩ := (hInv.hPushVCs fid).2 _
          (show st.nPop.get fid - initN.get fid < st.nPush.get fid by omega)
        have hpred : HwPred initN (evAt initEv) (s.take (st.idx + 1)) p st.idx := by
          refine ⟨by rw [List.length_take]; omega, by rw [List.length_take]; omega, hp,
            Or.inr (Or.inl ⟨fid, by rw [List.getElem_take]; exact hpp,
              by rw [List.getElem_take, hop]; simp [isPopF], ?_⟩)⟩
          simp only [popRankBefore, pushRankBefore, List.take_take,
            Nat.min_eq_left (Nat.le_succ st.idx), Nat.min_eq_left (show p ≤ st.idx + 1 by omega)]
          have ⟨_, hpo, _⟩ := hInv.hFifoCnt fid
          simp only [popRankBefore, pushRankBefore] at hpo hpr; omega
        exact vcSound_max hBase (vcSound_step_pred (vcSound_extend hlt hvc) hpred)
      · rw [ite_eq_right hge]; exact hBase
    have hNewCid : newVC.get cid = st.idx + 1 := by
      dsimp only [newVC]
      by_cases hge : initN.get fid ≤ st.nPop.get fid
      · rw [ite_eq_left hge, vcMax_get, Vec4.get_set_same]
        obtain ⟨p, hp, _, _, hvc⟩ := (hInv.hPushVCs fid).2 _
          (show st.nPop.get fid - initN.get fid < st.nPush.get fid by omega)
        cases hv : ((st.pushVCs.get fid).getD (st.nPop.get fid - initN.get fid) v4Zero).get cid with
        | zero => omega
        | succ m => obtain ⟨_, hmp, _, _⟩ := hvc cid m hv; omega
      · rw [ite_eq_right hge, Vec4.get_set_same]
    refine ⟨rfl, ?_⟩
    refine ⟨Nat.succ_le_of_lt hlt, hInv.hLS, hInv.hLC, hInv.hLSV, hInv.hLW, hInv.hLCl, hInv.hLFS,
      ⟨sPlanSerialOk_extend hlt hInv.hPlanOk.1 ctx.hwf (by simp only [hop]; exact ⟨hAvl',
        (hInv.hFifoCnt fid).2.2 hnoA⟩),
       sPlanCausalOk_extend hlt hInv.hPlanOk.2
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun i hi f hpi hpn => by
           rw [hop] at hpn; have hfEq : f = fid := (beq_iff_eq.mp hpn).symm; subst hfEq
           exact ctx_popStepAll ctx hi f hpi hord)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ h => by rw [hop] at h; cases h)⟩,
      fun f => ?_,
      fun b hb => ⟨(by rw [setRankBefore, countP_take_succ' s _ hlt, hop]
                       exact (hInv.hEvCnt b hb).1),
        by rw [clrRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hEvCnt b hb).2⟩,
      ctx_coreVCStep ctx hNewCid hNewSound,
      pushVCs_extend_pres ctx, setVC_extend_pres ctx, wait_extend_pres ctx,
      fun f => lastMiss_step hlt (fun x => isPushF f x.2) (hInv.hLastPu f) (by rw [hop]; rfl),
      fun f => ?_,
      fun b hb => lastMiss_step hlt (fun x =>
        isEvClrB b x.2) (hInv.hLastCl b hb) (by rw [hop]; rfl),
      fun f => headOk_extend_miss hlt (hInv.hFirstPu f) (by rw [hop]; rfl),
      fun f => ?_,
      fun b hb => headOk_extend_miss hlt (hInv.hFirstSe b hb) (by rw [hop]; rfl),
      headOk_extend_miss hlt hInv.hFirstAn (by rw [hop]; rfl)⟩
    · by_cases hff : f = fid
      · subst hff
        refine ⟨by rw [pushRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).1,
          (by rw [Vec4.get_set_same, popRankBefore, countP_take_succ' s _ hlt, hop,
                  (hInv.hFifoCnt f).2.1]; simp [isPopF, popRankBefore]),
          fun hfa i hi => by
            by_cases hiLt : i < st.idx
            · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
            · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx := by omega
              simp only [heq, hop]; intro h; cases h⟩
      · refine ⟨by rw [pushRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).1,
          (by rw [Vec4.get_set_of_ne _ (Ne.symm hff), popRankBefore, countP_take_succ' s _ hlt,
                  hop, (hInv.hFifoCnt f).2.1]
              simp [isPopF, beq_false_of_ne (Ne.symm hff), popRankBefore]),
          fun hfa i hi => by
            by_cases hiLt : i < st.idx
            · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
            · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx := by omega
              simp only [heq, hop]; intro h; cases h⟩
    · by_cases hff : f = fid
      · subst hff; rw [Vec4.get_set_same]
        exact ⟨Nat.lt_succ_self _, rfl, by dsimp only; rw [hop]; simp [isPopF], fun i hi _ =>
          by have hi' : i < st.idx + 1 := hi; omega⟩
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff)]
        exact lastMiss_step hlt (fun x => isPopF f x.2) (hInv.hLastPo f)
          (by rw [hop]; simp [isPopF, beq_false_of_ne (Ne.symm hff)])
    · by_cases hff : f = fid
      · subst hff; rw [Vec4.get_set_same]
        exact headOk_extend_hit hlt rfl (by rw [hop]; simp [isPopF])
          (hInv.hFirstPo f) (ctx_pre0 ctx cid) (ctx_preK ctx cid) (fun i hi hpi =>
            ctx_popStepAll ctx hi f hpi hord)
      · rw [Vec4.get_set_of_ne _ (Ne.symm hff)]
        exact headOk_extend_miss hlt (hInv.hFirstPo f) (by rw [hop]; simp [isPopF,
          beq_false_of_ne (Ne.symm hff)])
  · simp [hcond] at hStep

private theorem scanStep_evSet {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st st' : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) {b : Nat}
    (hop : (s[st.idx]'hlt).2 = .evSet b)
    (hStep : scanStep initN initEv st (s[st.idx]'hlt) = some st') :
    st'.idx = st.idx + 1 ∧ ScanInv initN initEv s st' := by
  have hInv := ctx.hInv
  let cid := (s[st.idx]'hlt).1
  let preVC := st.coreVC.get cid
  let baseVC := preVC.set cid (st.idx + 1)
  have hBase : VcSound initN (evAt initEv) (s.take (st.idx + 1)) baseVC st.idx :=
    vcSound_base hlt rfl (ctx_pre0 ctx cid) (ctx_preK ctx cid)
  unfold scanStep at hStep
  simp only [ctx.hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hop] at hStep
  by_cases hcond : (decide (b < 10) && (evAt initEv b + evAt st.nSet b == evAt st.nClr b) &&
      ordOk (st.coreVC.get (s[st.idx]'hlt).1) (st.lastClr.getD b none)) = true
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hbLt, hbal⟩, hord⟩
    have hBal' : evAt initEv b + setRankBefore s st.idx b = clrRankBefore s st.idx b := by
      have ⟨h1, h2⟩ := hInv.hEvCnt b hbLt; omega
    refine ⟨rfl, ?_⟩
    refine ⟨Nat.succ_le_of_lt hlt, by rw [listSet_length, hInv.hLS], hInv.hLC,
      by rw [listSet_length, hInv.hLSV], hInv.hLW, hInv.hLCl, by rw [listSet_length, hInv.hLFS],
      ⟨sPlanSerialOk_extend hlt hInv.hPlanOk.1 ctx.hwf (by simp only [hop]; exact hBal'),
       sPlanCausalOk_extend hlt hInv.hPlanOk.2
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun i hi b' hci hsn => by
           rw [hop] at hsn; have hbEq : b' = b := (beq_iff_eq.mp hsn).symm; subst hbEq
           exact ctx_clrStepAll ctx hi b' hbLt hci hord)
         (fun _ _ _ h => by rw [hop] at h; cases h)⟩,
      fun f => ⟨by rw [pushRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).1,
        by rw [popRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).2.1,
        fun hfa i hi => by
          by_cases hiLt : i < st.idx
          · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
          · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx := by omega
            simp only [heq, hop]; intro h; cases h⟩,
      fun k hk => ?_,
      ctx_coreVCStep ctx (Vec4.get_set_same _ _ _) hBase,
      pushVCs_extend_pres ctx, fun k hk r hr hreq => ?_, wait_extend_pres ctx,
      fun f => lastMiss_step hlt (fun x => isPushF f x.2) (hInv.hLastPu f) (by rw [hop]; rfl),
      fun f => lastMiss_step hlt (fun x => isPopF f x.2) (hInv.hLastPo f) (by rw [hop]; rfl),
      fun k hk => lastMiss_step hlt (fun x =>
        isEvClrB k x.2) (hInv.hLastCl k hk) (by rw [hop]; rfl),
      fun f => headOk_extend_miss hlt (hInv.hFirstPu f) (by rw [hop]; rfl),
      fun f => headOk_extend_miss hlt (hInv.hFirstPo f) (by rw [hop]; rfl),
      fun k hk => ?_,
      headOk_extend_miss hlt hInv.hFirstAn (by rw [hop]; rfl)⟩
    · by_cases hkb : k = b
      · subst hkb
        refine ⟨?_, (by rw [clrRankBefore, countP_take_succ' s _ hlt, hop]
                        exact (hInv.hEvCnt k hk).2)⟩
        rw [evAt, listSet_getD _ _ _ _ _ (by rw [hInv.hLS]; exact hk)]; simp only [↓reduceIte]
        rw [setRankBefore, countP_take_succ' s _ hlt, hop, (hInv.hEvCnt k hk).1]
        simp [isEvSetB, setRankBefore]
      · refine ⟨?_, (by rw [clrRankBefore, countP_take_succ' s _ hlt, hop]
                        exact (hInv.hEvCnt k hk).2)⟩
        rw [evAt, listSet_getD _ _ _ _ _ (by rw [hInv.hLS]; exact hbLt), ite_eq_right hkb]
        have h1 := (hInv.hEvCnt k hk).1; unfold evAt at h1
        rw [setRankBefore, countP_take_succ' s _ hlt, hop, h1]
        simp [isEvSetB, beq_false_of_ne (Ne.symm hkb), setRankBefore]
    · by_cases hkb : k = b
      · subst hkb
        rw [listSet_getD _ _ _ _ _ (by rw [hInv.hLSV]; exact hk), ite_eq_left rfl]
        rw [evAt, listSet_getD _ _ _ _ _ (by rw [hInv.hLS]; exact hk), ite_eq_left rfl] at hr hreq
        exact ⟨st.idx, Nat.lt_succ_self _, by rw [hop]; simp [isEvSetB],
          by have := (hInv.hEvCnt k hk).1; omega, hBase⟩
      · rw [listSet_getD _ _ _ _ _ (by rw [hInv.hLSV]; exact hbLt), ite_eq_right hkb]
        rw [evAt, listSet_getD _ _ _ _ _ (by rw [hInv.hLS]; exact hbLt),
          ite_eq_right hkb] at hr hreq
        exact setVC_extend_pres ctx k hk r hr hreq
    · by_cases hkb : k = b
      · subst hkb
        rw [listSet_getD _ _ _ _ _ (by rw [hInv.hLFS]; exact hk), ite_eq_left rfl]
        exact headOk_extend_hit hlt rfl (by rw [hop]; simp [isEvSetB])
          (hInv.hFirstSe k hk) (ctx_pre0 ctx cid) (ctx_preK ctx cid)
          (fun i hi hsi => by
            have hwi := hInv.hPlanOk.1.1 i (by rw [List.length_take]; omega)
            simp only [List.getElem_take] at hwi
            have hbi : (s[i]'(by omega)).2 = .evSet k := by
              cases h : (s[i]'(by omega)).2 <;> simp [isEvSetB, h] at hsi; subst hsi; rfl
            have hpi : s[i]'(by omega) = ((s[i]'(by omega)).1, .evSet k) := Prod.ext rfl hbi
            rw [hpi] at hwi; simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi
            have hwN := ctx.hwf
            have hpN : s[st.idx]'hlt = (cid, .evSet k) := Prod.ext rfl hop
            rw [hpN] at hwN; simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwN
            exact ⟨i, hi, by rw [List.getElem_take]; exact hwi.2.symm.trans hwN.2,
              .refl i (by rw [List.length_take]; omega)⟩)
      · rw [listSet_getD _ _ _ _ _ (by rw [hInv.hLFS]; exact hbLt), ite_eq_right hkb]
        exact headOk_extend_miss hlt (hInv.hFirstSe k hk) (by rw [hop]; simp [isEvSetB,
          beq_false_of_ne (Ne.symm hkb)])
  · have hcf := Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.not_false, ↓reduceIte] at hStep; cases hStep

private theorem scanStep_evWait {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st st' : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) {b : Nat}
    (hop : (s[st.idx]'hlt).2 = .evWait b)
    (hStep : scanStep initN initEv st (s[st.idx]'hlt) = some st') :
    st'.idx = st.idx + 1 ∧ ScanInv initN initEv s st' := by
  have hInv := ctx.hInv
  let cid := (s[st.idx]'hlt).1
  let preVC := st.coreVC.get cid
  let baseVC := preVC.set cid (st.idx + 1)
  have hBase : VcSound initN (evAt initEv) (s.take (st.idx + 1)) baseVC st.idx :=
    vcSound_base hlt rfl (ctx_pre0 ctx cid) (ctx_preK ctx cid)
  unfold scanStep at hStep
  simp only [ctx.hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hop] at hStep
  by_cases hcond : (decide (b < 10) && (evAt initEv b + evAt st.nSet b == evAt st.nClr b + 1)) =
    true
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨hbLt, hbal⟩
    have hBal' : evAt initEv b + setRankBefore s st.idx b = clrRankBefore s st.idx b + 1 := by
      have ⟨h1, h2⟩ := hInv.hEvCnt b hbLt; omega
    let newVC := if evAt initEv b ≤
      evAt st.nClr b then vcMax baseVC (st.setVC.getD b v4Zero) else baseVC
    have hNewSound : VcSound initN (evAt initEv) (s.take (st.idx + 1)) newVC st.idx := by
      dsimp only [newVC]
      by_cases hge : evAt initEv b ≤ evAt st.nClr b
      · rw [ite_eq_left hge]
        obtain ⟨p, hp, hps, hpr, hvc⟩ :=
          hInv.hSetVC b hbLt (evAt st.nClr b - evAt initEv b) (by omega) (by omega)
        have hpred : HwPred initN (evAt initEv) (s.take (st.idx + 1)) p st.idx := by
          refine ⟨by rw [List.length_take]; omega, by rw [List.length_take]; omega, hp,
            Or.inr (Or.inr ⟨b, by rw [List.getElem_take]; exact hps,
              by rw [List.getElem_take, hop]; simp [isEvWaitB], ?_⟩)⟩
          simp only [clrRankBefore, setRankBefore, List.take_take,
            Nat.min_eq_left (Nat.le_succ st.idx), Nat.min_eq_left (show p ≤ st.idx + 1 by omega)]
          have ⟨_, hcl⟩ := hInv.hEvCnt b hbLt
          simp only [clrRankBefore, setRankBefore] at hcl hpr; omega
        exact vcSound_max hBase (vcSound_step_pred (vcSound_extend hlt hvc) hpred)
      · rw [ite_eq_right hge]; exact hBase
    have hNewCid : newVC.get cid = st.idx + 1 := by
      dsimp only [newVC]
      by_cases hge : evAt initEv b ≤ evAt st.nClr b
      · rw [ite_eq_left hge, vcMax_get, Vec4.get_set_same]
        obtain ⟨p, hp, _, _, hvc⟩ :=
          hInv.hSetVC b hbLt (evAt st.nClr b - evAt initEv b) (by omega) (by omega)
        cases hv : (st.setVC.getD b v4Zero).get cid with
        | zero => omega
        | succ m => obtain ⟨_, hmp, _, _⟩ := hvc cid m hv; omega
      · rw [ite_eq_right hge, Vec4.get_set_same]
    refine ⟨rfl, ?_⟩
    refine ⟨Nat.succ_le_of_lt hlt, hInv.hLS, hInv.hLC, hInv.hLSV,
      by rw [listSet_length, hInv.hLW], hInv.hLCl, hInv.hLFS,
      ⟨sPlanSerialOk_extend hlt hInv.hPlanOk.1 ctx.hwf (by simp only [hop]; exact hBal'),
       sPlanCausalOk_extend hlt hInv.hPlanOk.2
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ h => by rw [hop] at h; cases h)⟩,
      fun f => ⟨by rw [pushRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).1,
        by rw [popRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).2.1,
        fun hfa i hi => by
          by_cases hiLt : i < st.idx
          · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
          · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx := by omega
            simp only [heq, hop]; intro h; cases h⟩,
      fun k hk => ⟨(by rw [setRankBefore, countP_take_succ' s _ hlt, hop]
                       exact (hInv.hEvCnt k hk).1),
        by rw [clrRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hEvCnt k hk).2⟩,
      ctx_coreVCStep ctx hNewCid hNewSound,
      pushVCs_extend_pres ctx, setVC_extend_pres ctx, fun k hk => ?_,
      fun f => lastMiss_step hlt (fun x => isPushF f x.2) (hInv.hLastPu f) (by rw [hop]; rfl),
      fun f => lastMiss_step hlt (fun x => isPopF f x.2) (hInv.hLastPo f) (by rw [hop]; rfl),
      fun k hk => lastMiss_step hlt (fun x =>
        isEvClrB k x.2) (hInv.hLastCl k hk) (by rw [hop]; rfl),
      fun f => headOk_extend_miss hlt (hInv.hFirstPu f) (by rw [hop]; rfl),
      fun f => headOk_extend_miss hlt (hInv.hFirstPo f) (by rw [hop]; rfl),
      fun k hk => headOk_extend_miss hlt (hInv.hFirstSe k hk) (by rw [hop]; rfl),
      headOk_extend_miss hlt hInv.hFirstAn (by rw [hop]; rfl)⟩
    · by_cases hkb : k = b
      · subst hkb
        rw [listSet_getD _ _ _ _ _ (by rw [hInv.hLW]; exact hk), ite_eq_left rfl]
        exact ⟨Nat.lt_succ_self _, rfl, hop, (hInv.hEvCnt k hk).2.symm⟩
      · rw [listSet_getD _ _ _ _ _ (by rw [hInv.hLW]; exact hbLt),
          ite_eq_right hkb]; exact wait_extend_pres ctx k hk
  · simp [hcond] at hStep

private theorem scanStep_evClr {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st st' : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt) {b : Nat}
    (hop : (s[st.idx]'hlt).2 = .evClr b)
    (hStep : scanStep initN initEv st (s[st.idx]'hlt) = some st') :
    st'.idx = st.idx + 1 ∧ ScanInv initN initEv s st' := by
  have hInv := ctx.hInv
  let cid := (s[st.idx]'hlt).1
  let preVC := st.coreVC.get cid
  let baseVC := preVC.set cid (st.idx + 1)
  have hBase : VcSound initN (evAt initEv) (s.take (st.idx + 1)) baseVC st.idx :=
    vcSound_base hlt rfl (ctx_pre0 ctx cid) (ctx_preK ctx cid)
  unfold scanStep at hStep
  simp only [ctx.hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hop] at hStep
  let waitOk := match st.lastWait.getD b none with
    | some (wc, _, wcr) => wc == (s[st.idx]'hlt).1 && wcr == evAt st.nClr b
    | none => false
  by_cases hcond : (decide (b < 10) && (evAt initEv b + evAt st.nSet b == evAt st.nClr b + 1) &&
    waitOk) = true
  · dsimp only [waitOk] at hcond
    simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hbLt, hbal⟩, hwaitOk⟩
    have hBal' : evAt initEv b + setRankBefore s st.idx b = clrRankBefore s st.idx b + 1 := by
      have ⟨h1, h2⟩ := hInv.hEvCnt b hbLt; omega
    have hWaitWit : ∃ w, ∃ hw : w < st.idx, (s[w]'(by omega)).1 = cid ∧
        (s[w]'(by omega)).2 = .evWait b ∧ clrRankBefore s w b = clrRankBefore s st.idx b := by
      have hw := hInv.hWait b hbLt
      cases hg : st.lastWait.getD b none with
      | none => rw [hg] at hwaitOk; cases hwaitOk
      | some x =>
        rw [hg] at hw hwaitOk; rcases x with ⟨wc, wi, wcr⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hwaitOk
        obtain ⟨hwi, h1, h2, h3⟩ := hw
        exact ⟨wi, hwi, h1.trans hwaitOk.1, h2, h3.trans (hwaitOk.2.trans (hInv.hEvCnt b hbLt).2)⟩
    refine ⟨rfl, ?_⟩
    refine ⟨Nat.succ_le_of_lt hlt, hInv.hLS, by rw [listSet_length, hInv.hLC], hInv.hLSV,
      hInv.hLW, by rw [listSet_length, hInv.hLCl], hInv.hLFS,
      ⟨sPlanSerialOk_extend hlt hInv.hPlanOk.1 ctx.hwf (by simp only [hop]; exact ⟨hBal',
        hWaitWit⟩),
       sPlanCausalOk_extend hlt hInv.hPlanOk.2
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ _ h => by rw [hop] at h; cases h)
         (fun _ _ _ h => by rw [hop] at h; cases h)⟩,
      fun f => ⟨by rw [pushRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).1,
        by rw [popRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).2.1,
        fun hfa i hi => by
          by_cases hiLt : i < st.idx
          · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
          · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx := by omega
            simp only [heq, hop]; intro h; cases h⟩,
      fun k hk => ?_,
      ctx_coreVCStep ctx (Vec4.get_set_same _ _ _) hBase,
      pushVCs_extend_pres ctx, setVC_extend_pres ctx, wait_extend_pres ctx,
      fun f => lastMiss_step hlt (fun x => isPushF f x.2) (hInv.hLastPu f) (by rw [hop]; rfl),
      fun f => lastMiss_step hlt (fun x => isPopF f x.2) (hInv.hLastPo f) (by rw [hop]; rfl),
      fun k hk => ?_,
      fun f => headOk_extend_miss hlt (hInv.hFirstPu f) (by rw [hop]; rfl),
      fun f => headOk_extend_miss hlt (hInv.hFirstPo f) (by rw [hop]; rfl),
      fun k hk => headOk_extend_miss hlt (hInv.hFirstSe k hk) (by rw [hop]; rfl),
      headOk_extend_miss hlt hInv.hFirstAn (by rw [hop]; rfl)⟩
    · by_cases hkb : k = b
      · subst hkb
        refine ⟨by rw [setRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hEvCnt k hk).1,
          ?_⟩
        rw [evAt, listSet_getD _ _ _ _ _ (by rw [hInv.hLC]; exact hk)]; simp only [↓reduceIte]
        rw [clrRankBefore, countP_take_succ' s _ hlt, hop, (hInv.hEvCnt k hk).2]
        simp [isEvClrB, clrRankBefore]
      · refine ⟨by rw [setRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hEvCnt k hk).1,
          ?_⟩
        rw [evAt, listSet_getD _ _ _ _ _ (by rw [hInv.hLC]; exact hbLt), ite_eq_right hkb]
        have h2 := (hInv.hEvCnt k hk).2; unfold evAt at h2
        rw [clrRankBefore, countP_take_succ' s _ hlt, hop, h2]
        simp [isEvClrB, beq_false_of_ne (Ne.symm hkb), clrRankBefore]
    · by_cases hkb : k = b
      · subst hkb
        rw [listSet_getD _ _ _ _ _ (by rw [hInv.hLCl]; exact hk), ite_eq_left rfl]
        exact ⟨Nat.lt_succ_self _, rfl, by dsimp only; rw [hop]; simp [isEvClrB],
          fun i hi _ => by have hi' : i < st.idx + 1 := hi; omega⟩
      · rw [listSet_getD _ _ _ _ _ (by rw [hInv.hLCl]; exact hbLt), ite_eq_right hkb]
        exact lastMiss_step hlt (fun x => isEvClrB k x.2) (hInv.hLastCl k hk)
          (by rw [hop]; simp [isEvClrB, beq_false_of_ne (Ne.symm hkb)])
  · dsimp only [waitOk] at hcond
    have hcf := Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.not_false, ↓reduceIte] at hStep; cases hStep

private theorem scanStep_halt {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {st st' : ScanSt}
    {hlt : st.idx < s.length} (ctx : StepCtx initN initEv s st hlt)
    (hop : (s[st.idx]'hlt).2 = .halt)
    (hStep : scanStep initN initEv st (s[st.idx]'hlt) = some st') :
    st'.idx = st.idx + 1 ∧ ScanInv initN initEv s st' := by
  have hInv := ctx.hInv
  let cid := (s[st.idx]'hlt).1
  let preVC := st.coreVC.get cid
  let baseVC := preVC.set cid (st.idx + 1)
  have hBase : VcSound initN (evAt initEv) (s.take (st.idx + 1)) baseVC st.idx :=
    vcSound_base hlt rfl (ctx_pre0 ctx cid) (ctx_preK ctx cid)
  unfold scanStep at hStep
  simp only [ctx.hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hop,
    Option.some.injEq] at hStep
  subst hStep
  refine ⟨rfl, ?_⟩
  refine ⟨Nat.succ_le_of_lt hlt, hInv.hLS, hInv.hLC, hInv.hLSV, hInv.hLW, hInv.hLCl, hInv.hLFS,
    ⟨sPlanSerialOk_extend hlt hInv.hPlanOk.1 ctx.hwf (by simp [hop]),
     sPlanCausalOk_extend hlt hInv.hPlanOk.2
       (fun _ _ _ _ h => by rw [hop] at h; cases h)
       (fun _ _ _ _ h => by rw [hop] at h; cases h)
       (fun _ _ _ _ h => by rw [hop] at h; cases h)
       (fun _ _ _ h => by rw [hop] at h; cases h)⟩,
    fun f => ⟨by rw [pushRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).1,
      by rw [popRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hFifoCnt f).2.1,
      fun hfa i hi => by
        by_cases hiLt : i < st.idx
        · exact (hInv.hFifoCnt f).2.2 hfa i hiLt
        · have hi' : i < st.idx + 1 := hi; have heq : i = st.idx := by omega
          simp only [heq, hop]; intro h; cases h⟩,
    fun k hk => ⟨by rw [setRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hEvCnt k hk).1,
      by rw [clrRankBefore, countP_take_succ' s _ hlt, hop]; exact (hInv.hEvCnt k hk).2⟩,
    ctx_coreVCStep ctx (Vec4.get_set_same _ _ _) hBase,
    pushVCs_extend_pres ctx, setVC_extend_pres ctx, wait_extend_pres ctx,
    fun f => lastMiss_step hlt (fun x => isPushF f x.2) (hInv.hLastPu f) (by rw [hop]; rfl),
    fun f => lastMiss_step hlt (fun x => isPopF f x.2) (hInv.hLastPo f) (by rw [hop]; rfl),
    fun k hk => lastMiss_step hlt (fun x => isEvClrB k x.2) (hInv.hLastCl k hk) (by rw [hop]; rfl),
    fun f => headOk_extend_miss hlt (hInv.hFirstPu f) (by rw [hop]; rfl),
    fun f => headOk_extend_miss hlt (hInv.hFirstPo f) (by rw [hop]; rfl),
    fun k hk => headOk_extend_miss hlt (hInv.hFirstSe k hk) (by rw [hop]; rfl),
    headOk_extend_miss hlt hInv.hFirstAn (by rw [hop]; rfl)⟩

private theorem scanStep_preserves (initN : Vec4 Nat) (initEv : List Nat) (s : SPlan)
    {st st' : ScanSt} (hInv : ScanInv initN initEv s st)
    (hlt : st.idx < s.length) (hStep : scanStep initN initEv st (s[st.idx]'hlt) = some st') :
    st'.idx = st.idx + 1 ∧ ScanInv initN initEv s st' := by
  cases hwf : sEntryWf (s[st.idx]'hlt) with
  | false => unfold scanStep at hStep; simp [hwf] at hStep
  | true =>
    let ctx : StepCtx initN initEv s st hlt := ⟨hInv, hwf⟩
    cases hop : (s[st.idx]'hlt).2 with
    | push _ => exact scanStep_push ctx hop hStep
    | pushAny _ => exact scanStep_pushAny ctx hop hStep
    | pop _ => exact scanStep_pop ctx hop hStep
    | evSet _ => exact scanStep_evSet ctx hop hStep
    | evWait _ => exact scanStep_evWait ctx hop hStep
    | evClr _ => exact scanStep_evClr ctx hop hStep
    | halt => exact scanStep_halt ctx hop hStep

/-! ## 5. List Scan Induction & `segBundle_of_check` -/

private theorem drop_eq_cons' {α : Type} (l : List α) {k : Nat} (hk : k < l.length) :
    l.drop k = (l[k]'hk) :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => cases hk
  | cons a t ih => cases k with | zero => rfl | succ j => exact ih (Nat.lt_of_succ_lt_succ hk)

private theorem scanList_preserves (initN : Vec4 Nat) (initEv : List Nat) (s : SPlan) :
    ∀ (rem : SPlan) (st st' : ScanSt),
      s.drop st.idx = rem →
      ScanInv initN initEv s st →
      scanList initN initEv st rem = some st' →
      st'.idx = s.length ∧ ScanInv initN initEv s st' := by
  intro rem
  induction rem with
  | nil =>
    intro st st' hdrop hInv hScan
    simp only [scanList, Option.some.injEq] at hScan
    subst hScan
    have hge : s.length ≤ st.idx := List.drop_eq_nil_iff.mp hdrop
    exact ⟨by have := hInv.idxLe; omega, hInv⟩
  | cons e tl ih =>
    intro st st' hdrop hInv hScan
    have hlt : st.idx < s.length := by
      apply Classical.byContradiction; intro hge
      rw [List.drop_of_length_le (by omega)] at hdrop; cases hdrop
    rw [drop_eq_cons' s hlt] at hdrop
    rcases List.cons.inj hdrop with ⟨heEq, htlEq⟩
    simp only [scanList] at hScan
    cases hst1 : scanStep initN initEv st e with
    | none => rw [hst1] at hScan; cases hScan
    | some st1 =>
      rw [hst1] at hScan; rw [← heEq] at hst1
      obtain ⟨hidx1, hInv1⟩ := scanStep_preserves initN initEv s hInv hlt hst1
      exact ih st1 st' (hidx1 ▸ htlEq) hInv1 hScan

private theorem tailFromVC_sound {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {coreVC : Vec4 (Vec4 Nat)} {p : CoreId × ShapeOp → Bool}
    {last : Option (CoreId × Nat)}
    (hCoreVC : ∀ c : CoreId,
      (∀ k, (coreVC.get c).get c = k + 1 →
        ∃ hk : k < s.length, (s[k]'hk).1 = c ∧ VcSound initN initEv s (coreVC.get c) k) ∧
      (∀ c2 m, (coreVC.get c).get c2 = m + 1 → 0 < (coreVC.get c).get c))
    (hLast : match last with
      | none => ∀ i (hi : i < s.length), p (s[i]'hi) = false
      | some (lc, li) => ∃ hli : li < s.length, (s[li]'hli).1 = lc ∧
          p (s[li]'hli) = true ∧ (∀ i (hi : i < s.length), p (s[i]'hi) = true → i ≤ li))
    (hOrd : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
      p (s[i]'hi) = true → p (s[j]'hj) = true → HwCausalEq initN initEv s i j) :
    TailOk initN initEv s p (tailFromVC coreVC last) := by
  cases last with
  | none =>
    simp only [tailFromVC, Option.map_none, TailOk]
    exact hLast
  | some x =>
    rcases x with ⟨lc, li⟩
    obtain ⟨hli, hlc, hlpi, hmax⟩ := hLast
    simp only [tailFromVC, Option.map_some, TailOk]
    refine ⟨⟨li, hli, hlpi⟩, fun i hi hpi c hvc => ?_⟩
    have hle : li + 1 ≤ (coreVC.get c).get lc := by
      rcases c with ⟨k, hk⟩
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact of_decide_eq_true hvc
    cases hcc : (coreVC.get c).get c with
    | zero =>
      cases hcl : (coreVC.get c).get lc with
      | zero => omega
      | succ m => have := (hCoreVC c).2 lc m hcl; omega
    | succ k =>
      obtain ⟨hk, hkc, hvcS⟩ := (hCoreVC c).1 k hcc
      cases hcl : (coreVC.get c).get lc with
      | zero => omega
      | succ m =>
        obtain ⟨hm, _, hmc, hmk⟩ := hvcS lc m hcl
        have hliM : HwCausalEq initN initEv s li m :=
          hwCausalEq_prog' hli hm (by omega) (hlc.trans hmc.symm)
        have hiLi : HwCausalEq initN initEv s i li := by
          have := hmax i hi hpi
          by_cases heq : i = li
          · subst heq; exact .refl i hi
          · exact hOrd i li hi hli (by omega) hpi hlpi
        exact ⟨k, hk, hkc, hwCausalEq_trans' hiLi (hwCausalEq_trans' hliM hmk)⟩

public section

theorem segBundle_of_check {initN : Vec4 Nat} {initEv : List Nat} {s : SPlan} {sum : SegSummary}
    (h : checkSegOk initN initEv s = some sum) : SegBundle s sum := by
  unfold checkSegOk at h
  cases hlen : (initEv.length != 10) with
  | true => simp [hlen] at h
  | false =>
    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    have hIE : initEv.length = 10 := bne_eq_false_iff_eq.mp hlen
    cases hsc : scanList initN initEv initScanSt s with
    | none => rw [hsc] at h; cases h
    | some st =>
      rw [hsc] at h
      by_cases hfinOk : ((decide (st.nPop.e0 ≤ initN.e0 + st.nPush.e0)) &&
          (decide (st.nPop.e1 ≤ initN.e1 + st.nPush.e1)) &&
          (decide (st.nPop.e2 ≤ initN.e2 + st.nPush.e2)) &&
          (decide (st.nPop.e3 ≤ initN.e3 + st.nPush.e3)) &&
          ((List.range 10).all fun b => decide (evAt st.nClr b ≤ evAt initEv b + evAt st.nSet b))) =
            true
      · simp only [hfinOk, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfinOk
        rcases hfinOk with ⟨⟨⟨⟨hN0, hN1⟩, hN2⟩, hN3⟩, hEfin⟩
        obtain ⟨hidxEq, hInv⟩ := scanList_preserves initN initEv s s initScanSt st
          (by simp [initScanSt]) (scanInv_init initN initEv s) hsc
        have hSer := hInv.hPlanOk.1; have hCaus := hInv.hPlanOk.2
        have hFirstPu := hInv.hFirstPu; have hFirstPo := hInv.hFirstPo
        have hFirstSe := hInv.hFirstSe; have hFirstAn := hInv.hFirstAn
        rw [hidxEq, List.take_length] at hSer hCaus hFirstPu hFirstPo hFirstSe hFirstAn
        have hCoreVC' : ∀ c : CoreId,
            (∀ k, (st.coreVC.get c).get c = k + 1 →
              ∃ hk : k < s.length, (s[k]'hk).1 = c ∧
                VcSound initN (evAt initEv) s (st.coreVC.get c) k) ∧
            (∀ c2 m, (st.coreVC.get c).get c2 = m + 1 → 0 < (st.coreVC.get c).get c) := by
          intro c
          refine ⟨fun k hk => ?_, (hInv.hCoreVC c).2.2⟩
          obtain ⟨h1, h2, _, h4⟩ := (hInv.hCoreVC c).2.1 k hk
          rw [hidxEq, List.take_length] at h4
          exact ⟨hidxEq ▸ h1, h2, h4⟩
        refine ⟨hIE, by simp [summaryOfScan], by simp [summaryOfScan], by simp [summaryOfScan],
          ⟨hSer, hCaus⟩, fun fid => ?_, fun b hb => ?_, fun hna i hi fid => ?_, ?_,
          fun fid => ?_, fun fid => ?_, fun fid => ?_, fun fid => ?_,
          fun b hb => ?_, fun b hb => ?_, hFirstAn⟩
        · have ⟨hp, hpo, _⟩ := hInv.hFifoCnt fid
          simp only [pushRankBefore, popRankBefore, hidxEq, List.take_length] at hp hpo
          rcases fid with ⟨k, hk⟩
          match k, hk with
          | 0, _ | 1, _ | 2, _ | 3, _ => simp only [summaryOfScan, Vec4.get] at hp hpo ⊢; omega
        · have ⟨hs, hc⟩ := hInv.hEvCnt b hb
          simp only [setRankBefore, clrRankBefore, hidxEq, List.take_length] at hs hc
          have hfinB := hEfin b (List.mem_range.mpr hb)
          have hget : evAt (summaryOfScan initN initEv st).finEv b =
              evAt initEv b + evAt st.nSet b - evAt st.nClr b := by
            simp [summaryOfScan, evAt, List.getD_eq_getElem?_getD, hb]
          rw [hget]
          dsimp only [summaryOfScan]
          omega
        · simp only [summaryOfScan, Bool.not_eq_true', Bool.or_eq_false_iff] at hna
          rcases hna with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
          have hf0 : st.seenAny.get fid = false := by
            rcases fid with ⟨k, hk⟩; match k, hk with
            | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
          exact (hInv.hFifoCnt fid).2.2 hf0 i (hidxEq.symm ▸ hi)
        · intro c1 c2 hc
          have hpos : 0 < (st.coreVC.get c2).get c1 := by
            rcases c1 with ⟨k1, hk1⟩; rcases c2 with ⟨k2, hk2⟩
            match k1, hk1, k2, hk2 with
            | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
            | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
            | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
            | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
              exact of_decide_eq_true hc
          cases hcc : (st.coreVC.get c2).get c2 with
          | zero =>
            cases hc1 : (st.coreVC.get c2).get c1 with
            | zero => omega
            | succ m => have := (hCoreVC' c2).2 c1 m hc1; omega
          | succ k =>
            obtain ⟨hk, hkc, hvcS⟩ := (hCoreVC' c2).1 k hcc
            cases hc1 : (st.coreVC.get c2).get c1 with
            | zero => omega
            | succ m =>
              obtain ⟨hm, _, hmc, hmk⟩ := hvcS c1 m hc1
              exact ⟨m, k, hm, hk, hmc, hkc, hmk⟩
        · have hget : (summaryOfScan initN initEv st).pushTail.get fid =
              tailFromVC st.coreVC (st.lastPush.get fid) := by
            rcases fid with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
          rw [hget]
          have hLast' : match st.lastPush.get fid with
              | none => ∀ i (hi : i < s.length), isPushF fid (s[i]'hi).2 = false
              | some (lc, li) => ∃ hli : li < s.length, (s[li]'hli).1 = lc ∧
                  isPushF fid (s[li]'hli).2 = true ∧
                    (∀ i (hi : i < s.length), isPushF fid (s[i]'hi).2 = true → i ≤ li) := by
            have hL := hInv.hLastPu fid
            cases hlp : st.lastPush.get fid with
            | none => rw [hlp] at hL; exact fun i hi => hL i (hidxEq.symm ▸ hi)
            | some x =>
              rw [hlp] at hL; rcases x with ⟨lc, li⟩; obtain ⟨h1, h2, h3, h4⟩ := hL
              exact ⟨hidxEq ▸ h1, h2, h3, fun i hi => h4 i (hidxEq.symm ▸ hi)⟩
          exact tailFromVC_sound hCoreVC' hLast'
            (fun i j hi hj hlt h1 h2 => by
              obtain ⟨r, hr, hrc, hir⟩ := hCaus.1 i j hi hj hlt fid h1 h2
              exact hwCausalEq_trans' hir (hwCausalEq_prog' (Nat.lt_trans hr hj) hj (by omega) hrc))
        · have hget : (summaryOfScan initN initEv st).pushHead.get fid =
              headFromVC (st.firstPush.get fid) := by
            rcases fid with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
          rw [hget]; exact hFirstPu fid
        · have hget : (summaryOfScan initN initEv st).popTail.get fid =
              tailFromVC st.coreVC (st.lastPop.get fid) := by
            rcases fid with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
          rw [hget]
          have hLast' : match st.lastPop.get fid with
              | none => ∀ i (hi : i < s.length), isPopF fid (s[i]'hi).2 = false
              | some (lc, li) => ∃ hli : li < s.length, (s[li]'hli).1 = lc ∧
                  isPopF fid (s[li]'hli).2 = true ∧
                    (∀ i (hi : i < s.length), isPopF fid (s[i]'hi).2 = true → i ≤ li) := by
            have hL := hInv.hLastPo fid
            cases hlp : st.lastPop.get fid with
            | none => rw [hlp] at hL; exact fun i hi => hL i (hidxEq.symm ▸ hi)
            | some x =>
              rw [hlp] at hL; rcases x with ⟨lc, li⟩; obtain ⟨h1, h2, h3, h4⟩ := hL
              exact ⟨hidxEq ▸ h1, h2, h3, fun i hi => h4 i (hidxEq.symm ▸ hi)⟩
          exact tailFromVC_sound hCoreVC' hLast'
            (fun i j hi hj hlt h1 h2 => by
              obtain ⟨r, hr, hrc, hir⟩ := hCaus.2.1 i j hi hj hlt fid h1 h2
              exact hwCausalEq_trans' hir (hwCausalEq_prog' (Nat.lt_trans hr hj) hj (by omega) hrc))
        · have hget : (summaryOfScan initN initEv st).popHead.get fid =
              headFromVC (st.firstPop.get fid) := by
            rcases fid with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
          rw [hget]; exact hFirstPo fid
        · have hget : (summaryOfScan initN initEv st).clrTail.getD b none =
              tailFromVC st.coreVC (st.lastClr.getD b none) := by
            simp [summaryOfScan, List.getD_eq_getElem?_getD, hb]
          rw [hget]
          have hLast' : match st.lastClr.getD b none with
              | none => ∀ i (hi : i < s.length), isEvClrB b (s[i]'hi).2 = false
              | some (lc, li) => ∃ hli : li < s.length, (s[li]'hli).1 = lc ∧
                  isEvClrB b (s[li]'hli).2 = true ∧
                    (∀ i (hi : i < s.length), isEvClrB b (s[i]'hi).2 = true → i ≤ li) := by
            have hL := hInv.hLastCl b hb
            cases hlp : st.lastClr.getD b none with
            | none => rw [hlp] at hL; exact fun i hi => hL i (hidxEq.symm ▸ hi)
            | some x =>
              rw [hlp] at hL; rcases x with ⟨lc, li⟩; obtain ⟨h1, h2, h3, h4⟩ := hL
              exact ⟨hidxEq ▸ h1, h2, h3, fun i hi => h4 i (hidxEq.symm ▸ hi)⟩
          exact tailFromVC_sound hCoreVC' hLast'
            (fun i j hi hj hlt h1 h2 => by
              have hw1 := hSer.1 i hi; have hw2 := hSer.1 j hj
              have hb1 : (s[i]'hi).2 = .evClr b :=
                by cases h : (s[i]'hi).2 <;> simp [isEvClrB, h] at h1; subst h1; rfl
              have hb2 : (s[j]'hj).2 = .evClr b :=
                by cases h : (s[j]'hj).2 <;> simp [isEvClrB, h] at h2; subst h2; rfl
              have hp1 : s[i]'hi = ((s[i]'hi).1, .evClr b) := Prod.ext rfl hb1
              have hp2 : s[j]'hj = ((s[j]'hj).1, .evClr b) := Prod.ext rfl hb2
              rw [hp1] at hw1; rw [hp2] at hw2
              simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hw1 hw2
              exact hwCausalEq_prog' hi hj (by omega) (hw1.2.symm.trans hw2.2))
        · have hget : (summaryOfScan initN initEv st).setHead.getD b none =
              headFromVC (st.firstSet.getD b none) := by
            simp [summaryOfScan, List.getD_eq_getElem?_getD, hb]
          rw [hget]; exact hFirstSe b hb
      · simp [hfinOk] at h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
