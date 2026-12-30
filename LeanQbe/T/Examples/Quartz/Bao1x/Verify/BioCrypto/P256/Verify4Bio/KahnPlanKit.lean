/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnPlanSegs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnRunData

/-!
# 4-Core Kahn Plan Combinators & Phase-0 Plans (`P256.Verify4Bio.KahnPlanKit`)

Constructs the concrete 4-core communication plan `megaPlan inp` and shape `megaSPlan inp` for
every valid 40-word `inp : MegaInput`, proves `PlanOk` and exact per-core projections onto
`c0MainSpec`, `c1MainComm`, `c2MainComm`, and `c3MainComm`, and assembles the complete
`megaKahnSpec : MegaKahn4Spec` driving all end-to-end safety, reachability, deadlock-freedom,
and fair-termination theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length)

@[expose] public section

/-! ## 1. Plan Combinators & Algebraic Shape / FIFO / Projection Laws -/

noncomputable def pSend (src dst : CoreId) (fid : FifoId) (ws : L32) : Plan :=
  ws.flatMap fun w => [(src, .fifoPush fid w), (dst, .fifoPop fid w)]

noncomputable def pPushOnly (src : CoreId) (fid : FifoId) (ws : L32) : Plan :=
  ws.map fun w => (src, .fifoPush fid w)

noncomputable def pPopOnly (dst : CoreId) (fid : FifoId) (ws : L32) : Plan :=
  ws.map fun w => (dst, .fifoPop fid w)

noncomputable def pEvClr (b : Nat) : Plan :=
  [(evSetter b, .evSet (evMask24OfBit b)),
   (evWaiter b, .evWait (evMask32OfBit b)),
   (evWaiter b, .evClr (evMask24OfBit b))]

noncomputable def pEvNoClr (b : Nat) : Plan :=
  [(evSetter b, .evSet (evMask24OfBit b)),
   (evWaiter b, .evWait (evMask32OfBit b))]

noncomputable def pEpi (verdict : W32) : Plan :=
  [(1, .evSet 0x8#24), (0, .evWait 0x8#32),
   (2, .evSet 0x10#24), (0, .evWait 0x10#32),
   (3, .evSet 0x20#24), (0, .evWait 0x20#32),
   (0, .fifoPush 2 verdict), (0, .fifoPushAny 3),
   (0, .halt), (1, .halt), (2, .halt), (3, .halt)]

noncomputable def pMul01 (aHi b : L32) : Plan :=
  pSend 0 1 0 aHi ++ pSend 0 1 0 b ++ pEvClr 7 ++
  pSend 1 0 0 (slaveProdWords aHi b) ++ pEvClr 6

noncomputable def pP0Mul01 (aHi b : L32) : Plan :=
  pSend 0 1 0 [1#32] ++ pMul01 aHi b

noncomputable def pFetch01 (opWord idWord : W32) (ws : L32) : Plan :=
  pSend 0 1 0 [opWord, idWord] ++ pEvClr 7 ++ pSend 1 0 0 ws ++ pEvClr 6

noncomputable def pStXq01 (idx : W32) (ws : L32) : Plan :=
  pSend 0 1 0 [3#32, idx] ++ pSend 0 1 0 ws

noncomputable def pStOvl01 (slot : W32) (ws : L32) : Plan :=
  pSend 0 1 0 [5#32, slot] ++ pSend 0 1 0 ws

noncomputable def pMul23 (aHi b : L32) : Plan :=
  pSend 2 3 1 aHi ++ pSend 2 3 1 b ++ pEvClr 9 ++
  pSend 3 2 1 (slaveProdWords aHi b) ++ pEvClr 8

noncomputable def pMulNodisp23 (aHi b : L32) : Plan :=
  pEvClr 9 ++ pSend 3 2 1 (slaveProdWords aHi b) ++ pEvClr 8

noncomputable def pBc01 : List (BitVec 16) → C0Slots → Plan
  | [], _ => []
  | hw :: rest, s =>
    match c0BcInstrSpec s hw with
    | none => []
    | some (_, s') =>
      let op := (hw.toNat / 4096) % 16
      let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
      let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
      let cur :=
        if op = 0 then pP0Mul01 ((s s1).drop 3) (s s2)
        else if op = 1 then pP0Mul01 ((s s1).drop 3) (s s1)
        else []
      cur ++ pBc01 rest s'

def BalPlan (p : Plan) : Prop :=
  ∀ fid : FifoId, planPushVals p fid = planPopVals p fid

def NoAnyS (s : SPlan) : Prop :=
  ∀ fid : FifoId, s.countP (fun x => x.2 == .pushAny fid) = 0


theorem pms_nil : PlanMatchesShape [] [] :=
  ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem pms_cons {x : CoreId × BioIoOp} {y : CoreId × ShapeOp} {xs : Plan} {ys : SPlan}
    (h1 : x.1 = y.1) (h2 : bioOpShape x.2 = some y.2) (ht : PlanMatchesShape xs ys) :
    PlanMatchesShape (x :: xs) (y :: ys) := by
  rcases ht with ⟨hL, hI⟩
  refine ⟨by simp [hL], fun i hi => ?_⟩
  cases i with
  | zero => exact ⟨h1, h2⟩
  | succ j => exact hI j (Nat.lt_of_succ_lt_succ hi)

theorem pms_append {p₁ p₂ : Plan} {s₁ s₂ : SPlan}
    (h1 : PlanMatchesShape p₁ s₁) (h2 : PlanMatchesShape p₂ s₂) :
    PlanMatchesShape (p₁ ++ p₂) (s₁ ++ s₂) := by
  rcases h1 with ⟨hL1, hI1⟩
  rcases h2 with ⟨hL2, hI2⟩
  refine ⟨by simp [hL1, hL2], fun i hi => ?_⟩
  by_cases hlt : i < p₁.length
  · have hltS : i < s₁.length := hL1 ▸ hlt
    simp only [List.getElem_append_left hlt, List.getElem_append_left hltS]
    exact hI1 i hlt
  · have hge : p₁.length ≤ i := Nat.le_of_not_lt hlt
    have hgeS : s₁.length ≤ i := hL1 ▸ hge
    have hi2 : i - p₁.length < p₂.length := by
      rw [List.length_append] at hi
      omega
    simp only [List.getElem_append_right hge, List.getElem_append_right hgeS]
    have hres := hI2 (i - p₁.length) hi2
    simpa [hL1] using hres

theorem pms_send {src dst : CoreId} {fid : FifoId} {ws : L32} {n : Nat}
    (hl : ws.length = n) :
    PlanMatchesShape (pSend src dst fid ws) (sSend src dst fid n) := by
  induction ws generalizing n with
  | nil =>
    cases hl
    exact pms_nil
  | cons w tl ih =>
    cases n with
    | zero => cases hl
    | succ m =>
      have hm : tl.length = m := Nat.succ.inj hl
      simp only [pSend, sSend, List.flatMap_cons, List.replicate_succ]
      exact pms_cons rfl rfl (pms_cons rfl rfl (ih hm))

theorem pms_pushOnly {src : CoreId} {fid : FifoId} {ws : L32} {n : Nat}
    (hl : ws.length = n) :
    PlanMatchesShape (pPushOnly src fid ws) (sPushOnly src fid n) := by
  induction ws generalizing n with
  | nil =>
    cases hl
    exact pms_nil
  | cons w tl ih =>
    cases n with
    | zero => cases hl
    | succ m =>
      have hm : tl.length = m := Nat.succ.inj hl
      simp only [pPushOnly, sPushOnly, List.map_cons, List.replicate_succ]
      exact pms_cons rfl rfl (ih hm)

theorem pms_popOnly {dst : CoreId} {fid : FifoId} {ws : L32} {n : Nat}
    (hl : ws.length = n) :
    PlanMatchesShape (pPopOnly dst fid ws) (sPopOnly dst fid n) := by
  induction ws generalizing n with
  | nil =>
    cases hl
    exact pms_nil
  | cons w tl ih =>
    cases n with
    | zero => cases hl
    | succ m =>
      have hm : tl.length = m := Nat.succ.inj hl
      simp only [pPopOnly, sPopOnly, List.map_cons, List.replicate_succ]
      exact pms_cons rfl rfl (ih hm)

theorem evBitOfMask24_ofBit {b : Nat} (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    evBitOfMask24 (evMask24OfBit b) = some b := by
  match b, hb1, hb9 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _
  | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => decide

theorem evBitOfMask32_ofBit {b : Nat} (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    evBitOfMask32 (evMask32OfBit b) = some b := by
  match b, hb1, hb9 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _
  | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => decide

theorem pms_evClr {b : Nat} (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    PlanMatchesShape (pEvClr b) (sEvClr b) :=
  pms_cons rfl (by simp [bioOpShape, evBitOfMask24_ofBit hb1 hb9])
    (pms_cons rfl (by simp [bioOpShape, evBitOfMask32_ofBit hb1 hb9])
      (pms_cons rfl (by simp [bioOpShape, evBitOfMask24_ofBit hb1 hb9]) pms_nil))

theorem pms_evNoClr {b : Nat} (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    PlanMatchesShape (pEvNoClr b) (sEvNoClr b) :=
  pms_cons rfl (by simp [bioOpShape, evBitOfMask24_ofBit hb1 hb9])
    (pms_cons rfl (by simp [bioOpShape, evBitOfMask32_ofBit hb1 hb9]) pms_nil)

theorem pms_epi (v : W32) : PlanMatchesShape (pEpi v) sEpi :=
  pms_cons rfl (by decide) (pms_cons rfl (by decide)
    (pms_cons rfl (by decide) (pms_cons rfl (by decide)
      (pms_cons rfl (by decide) (pms_cons rfl (by decide)
        (pms_cons rfl rfl (pms_cons rfl rfl
          (pms_cons rfl rfl (pms_cons rfl rfl
            (pms_cons rfl rfl (pms_cons rfl rfl pms_nil)))))))))))

theorem pms_mul01 {aHi b : L32} (ha : aHi.length = 5) (hb : b.length = 8) :
    PlanMatchesShape (pMul01 aHi b) sMul01 :=
  pms_append (pms_append (pms_append (pms_append (pms_send ha) (pms_send hb))
    (pms_evClr (by decide) (by decide))) (pms_send (slaveProdWords_length aHi b)))
    (pms_evClr (by decide) (by decide))

theorem pms_p0Mul01 {aHi b : L32} (ha : aHi.length = 5) (hb : b.length = 8) :
    PlanMatchesShape (pP0Mul01 aHi b) sP0Mul01 :=
  pms_append (pms_send rfl) (pms_mul01 ha hb)

theorem pms_fetch01 (opW idW : W32) {ws : L32} (hw : ws.length = 8) :
    PlanMatchesShape (pFetch01 opW idW ws) sFetch01 :=
  pms_append (pms_append (pms_append (pms_send rfl) (pms_evClr (by decide) (by decide)))
    (pms_send hw)) (pms_evClr (by decide) (by decide))

theorem pms_stXq01 (idx : W32) {ws : L32} (hw : ws.length = 8) :
    PlanMatchesShape (pStXq01 idx ws) sStXq01 :=
  pms_append (pms_send rfl) (pms_send hw)

theorem pms_stOvl01 (slot : W32) {ws : L32} (hw : ws.length = 8) :
    PlanMatchesShape (pStOvl01 slot ws) sStOvl01 :=
  pms_append (pms_send rfl) (pms_send hw)

theorem pms_mul23 {aHi b : L32} (ha : aHi.length = 5) (hb : b.length = 8) :
    PlanMatchesShape (pMul23 aHi b) sMul23 :=
  pms_append (pms_append (pms_append (pms_append (pms_send ha) (pms_send hb))
    (pms_evClr (by decide) (by decide))) (pms_send (slaveProdWords_length aHi b)))
    (pms_evClr (by decide) (by decide))

theorem pms_mulNodisp23 (aHi b : L32) :
    PlanMatchesShape (pMulNodisp23 aHi b) sMulNodisp23 :=
  pms_append (pms_append (pms_evClr (by decide) (by decide))
    (pms_send (slaveProdWords_length aHi b))) (pms_evClr (by decide) (by decide))

theorem ppush_append (p₁ p₂ : Plan) (fid : FifoId) :
    planPushVals (p₁ ++ p₂) fid = planPushVals p₁ fid ++ planPushVals p₂ fid :=
  List.filterMap_append

theorem ppop_append (p₁ p₂ : Plan) (fid : FifoId) :
    planPopVals (p₁ ++ p₂) fid = planPopVals p₁ fid ++ planPopVals p₂ fid :=
  List.filterMap_append

theorem ppush_send (src dst : CoreId) (f fid : FifoId) (ws : L32) :
    planPushVals (pSend src dst f ws) fid = if f = fid then ws else [] := by
  induction ws with
  | nil =>
    simp [pSend, planPushVals]
  | cons w tl ih =>
    have hstep : pSend src dst f (w :: tl) =
        [(src, .fifoPush f w), (dst, .fifoPop f w)] ++ pSend src dst f tl := rfl
    rw [hstep, ppush_append, ih]
    by_cases hf : f = fid
    · subst hf
      simp [planPushVals]
    · simp [planPushVals, hf]

theorem ppop_send (src dst : CoreId) (f fid : FifoId) (ws : L32) :
    planPopVals (pSend src dst f ws) fid = if f = fid then ws else [] := by
  induction ws with
  | nil =>
    simp [pSend, planPopVals]
  | cons w tl ih =>
    have hstep : pSend src dst f (w :: tl) =
        [(src, .fifoPush f w), (dst, .fifoPop f w)] ++ pSend src dst f tl := rfl
    rw [hstep, ppop_append, ih]
    by_cases hf : f = fid
    · subst hf
      simp [planPopVals]
    · simp [planPopVals, hf]

theorem ppush_pushOnly (src : CoreId) (f fid : FifoId) (ws : L32) :
    planPushVals (pPushOnly src f ws) fid = if f = fid then ws else [] := by
  induction ws with
  | nil => simp [pPushOnly, planPushVals]
  | cons w tl ih =>
    have hstep : pPushOnly src f (w :: tl) = [(src, .fifoPush f w)] ++ pPushOnly src f tl := rfl
    rw [hstep, ppush_append, ih]
    by_cases hf : f = fid
    · subst hf
      simp [planPushVals]
    · simp [planPushVals, hf]

theorem ppop_pushOnly (src : CoreId) (f fid : FifoId) (ws : L32) :
    planPopVals (pPushOnly src f ws) fid = [] := by
  induction ws with
  | nil => rfl
  | cons w tl ih => exact ih

theorem ppush_popOnly (dst : CoreId) (f fid : FifoId) (ws : L32) :
    planPushVals (pPopOnly dst f ws) fid = [] := by
  induction ws with
  | nil => rfl
  | cons w tl ih => exact ih

theorem ppop_popOnly (dst : CoreId) (f fid : FifoId) (ws : L32) :
    planPopVals (pPopOnly dst f ws) fid = if f = fid then ws else [] := by
  induction ws with
  | nil => simp [pPopOnly, planPopVals]
  | cons w tl ih =>
    have hstep : pPopOnly dst f (w :: tl) = [(dst, .fifoPop f w)] ++ pPopOnly dst f tl := rfl
    rw [hstep, ppop_append, ih]
    by_cases hf : f = fid
    · subst hf
      simp [planPopVals]
    · simp [planPopVals, hf]

theorem ppush_evClr (b : Nat) (fid : FifoId) : planPushVals (pEvClr b) fid = [] := rfl
theorem ppop_evClr (b : Nat) (fid : FifoId) : planPopVals (pEvClr b) fid = [] := rfl
theorem ppush_evNoClr (b : Nat) (fid : FifoId) : planPushVals (pEvNoClr b) fid = [] := rfl
theorem ppop_evNoClr (b : Nat) (fid : FifoId) : planPopVals (pEvNoClr b) fid = [] := rfl

theorem ppush_epi (v : W32) (fid : FifoId) :
    planPushVals (pEpi v) fid = if (2 : FifoId) = fid then [v] else [] := by
  rcases fid with ⟨k, hk⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem ppop_epi (v : W32) (fid : FifoId) : planPopVals (pEpi v) fid = [] := rfl

theorem bal_nil : BalPlan [] := fun _ => rfl
theorem bal_append {p₁ p₂ : Plan} (h1 : BalPlan p₁) (h2 : BalPlan p₂) :
    BalPlan (p₁ ++ p₂) := fun fid => by
  rw [ppush_append, ppop_append, h1 fid, h2 fid]

theorem bal_send (src dst : CoreId) (f : FifoId) (ws : L32) :
    BalPlan (pSend src dst f ws) := fun fid => by
  rw [ppush_send, ppop_send]

theorem bal_evClr (b : Nat) : BalPlan (pEvClr b) := fun _ => rfl
theorem bal_evNoClr (b : Nat) : BalPlan (pEvNoClr b) := fun _ => rfl

theorem bal_mul01 (aHi b : L32) : BalPlan (pMul01 aHi b) :=
  bal_append (bal_append (bal_append (bal_append (bal_send _ _ _ _) (bal_send _ _ _ _))
    (bal_evClr 7)) (bal_send _ _ _ _)) (bal_evClr 6)

theorem bal_p0Mul01 (aHi b : L32) : BalPlan (pP0Mul01 aHi b) :=
  bal_append (bal_send _ _ _ _) (bal_mul01 aHi b)

theorem bal_fetch01 (opW idW : W32) (ws : L32) : BalPlan (pFetch01 opW idW ws) :=
  bal_append (bal_append (bal_append (bal_send _ _ _ _) (bal_evClr 7)) (bal_send _ _ _ _))
    (bal_evClr 6)

theorem bal_stXq01 (idx : W32) (ws : L32) : BalPlan (pStXq01 idx ws) :=
  bal_append (bal_send _ _ _ _) (bal_send _ _ _ _)

theorem bal_stOvl01 (slot : W32) (ws : L32) : BalPlan (pStOvl01 slot ws) :=
  bal_append (bal_send _ _ _ _) (bal_send _ _ _ _)

theorem bal_mul23 (aHi b : L32) : BalPlan (pMul23 aHi b) :=
  bal_append (bal_append (bal_append (bal_append (bal_send _ _ _ _) (bal_send _ _ _ _))
    (bal_evClr 9)) (bal_send _ _ _ _)) (bal_evClr 8)

theorem bal_mulNodisp23 (aHi b : L32) : BalPlan (pMulNodisp23 aHi b) :=
  bal_append (bal_append (bal_evClr 9) (bal_send _ _ _ _)) (bal_evClr 8)

theorem bal_push_mid_pop {src dst : CoreId} {f : FifoId} {ws : L32} {mid : Plan}
    (hmid : BalPlan mid) (hnoPush : planPushVals mid f = []) :
    BalPlan (pPushOnly src f ws ++ mid ++ pPopOnly dst f ws) := by
  intro fid
  rw [ppush_append, ppush_append, ppop_append, ppop_append,
    ppush_pushOnly, ppop_pushOnly, ppush_popOnly, ppop_popOnly]
  by_cases hf : f = fid
  · subst hf
    have hnoPop : planPopVals mid f = [] := (hmid f).symm.trans hnoPush
    simp [hnoPush, hnoPop]
  · simp [hf, hmid fid]

theorem cs_append (p₁ p₂ : Plan) (cid : CoreId) :
    csOfPlan (p₁ ++ p₂) cid = csOfPlan p₁ cid ++ csOfPlan p₂ cid := by
  simp [csOfPlan, List.filter_append, List.map_append]

theorem cs_send {src dst : CoreId} (hne : src ≠ dst) (fid : FifoId) (ws : L32)
    (cid : CoreId) :
    csOfPlan (pSend src dst fid ws) cid =
      (if src = cid then ws.map (.fifoPush fid) else []) ++
      (if dst = cid then ws.map (.fifoPop fid) else []) := by
  induction ws with
  | nil => simp [pSend, csOfPlan]
  | cons w tl ih =>
    have hstep : pSend src dst fid (w :: tl) =
        [(src, .fifoPush fid w), (dst, .fifoPop fid w)] ++ pSend src dst fid tl := rfl
    rw [hstep, cs_append, ih]
    by_cases hs : src = cid
    · subst hs
      simp [csOfPlan, hne.symm, beq_false_of_ne hne.symm]
    · by_cases hd : dst = cid
      · subst hd
        simp [csOfPlan, hs, beq_false_of_ne hs]
      · simp [csOfPlan, hs, hd, beq_false_of_ne hs, beq_false_of_ne hd]

theorem cs_pushOnly (src : CoreId) (fid : FifoId) (ws : L32) (cid : CoreId) :
    csOfPlan (pPushOnly src fid ws) cid =
      if src = cid then ws.map (.fifoPush fid) else [] := by
  induction ws with
  | nil => simp [pPushOnly, csOfPlan]
  | cons w tl ih =>
    have hstep : pPushOnly src fid (w :: tl) = [(src, .fifoPush fid w)] ++ pPushOnly src fid tl :=
      rfl
    rw [hstep, cs_append, ih]
    by_cases hs : src = cid
    · subst hs
      simp [csOfPlan]
    · simp [csOfPlan, hs, beq_false_of_ne hs]

theorem cs_popOnly (dst : CoreId) (fid : FifoId) (ws : L32) (cid : CoreId) :
    csOfPlan (pPopOnly dst fid ws) cid =
      if dst = cid then ws.map (.fifoPop fid) else [] := by
  induction ws with
  | nil => simp [pPopOnly, csOfPlan]
  | cons w tl ih =>
    have hstep : pPopOnly dst fid (w :: tl) = [(dst, .fifoPop fid w)] ++ pPopOnly dst fid tl := rfl
    rw [hstep, cs_append, ih]
    by_cases hd : dst = cid
    · subst hd
      simp [csOfPlan]
    · simp [csOfPlan, hd, beq_false_of_ne hd]

theorem cs_epi_0 (v : W32) : csOfPlan (pEpi v) 0 = c0EpiComm v := rfl
theorem cs_epi_1 (v : W32) : csOfPlan (pEpi v) 1 = [.evSet 0x8#24, .halt] := rfl
theorem cs_epi_2 (v : W32) : csOfPlan (pEpi v) 2 = [.evSet 0x10#24, .halt] := rfl
theorem cs_epi_3 (v : W32) : csOfPlan (pEpi v) 3 = [.evSet 0x20#24, .halt] := rfl

theorem cs_mul01_0 (as bs : L32) :
    csOfPlan (pMul01 (as.drop 3) bs) 0 = c0MulMasterComm as bs := by
  unfold pMul01 c0MulMasterComm
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0), List.map_append]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]

theorem cs_mul01_1 (aHi b : L32) :
    csOfPlan (pMul01 aHi b) 1 = c1SlaveMulComm aHi b ++ c1WaitComm := by
  unfold pMul01 c1SlaveMulComm c1WaitComm
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]

theorem cs_mul01_2 (aHi b : L32) : csOfPlan (pMul01 aHi b) 2 = [] := by
  unfold pMul01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_mul01_3 (aHi b : L32) : csOfPlan (pMul01 aHi b) 3 = [] := by
  unfold pMul01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_p0Mul01_0 (as bs : L32) :
    csOfPlan (pP0Mul01 (as.drop 3) bs) 0 = c0P0MulComm as bs := by
  unfold pP0Mul01 c0P0MulComm
  rw [cs_append, cs_mul01_0]
  rfl

theorem cs_p0Mul01_1 (st : C1HelperState) (aHi b : L32) :
    csOfPlan (pP0Mul01 aHi b) 1 = (c1HelperStepSpec st (.mul aHi b)).1 := by
  unfold pP0Mul01 c1HelperStepSpec
  rw [cs_append, cs_mul01_1]
  simp [pSend, c1SlaveMulComm, c1WaitComm, csOfPlan, List.append_assoc]

theorem cs_p0Mul01_2 (aHi b : L32) : csOfPlan (pP0Mul01 aHi b) 2 = [] := by
  unfold pP0Mul01
  rw [cs_append, cs_mul01_2]
  rfl

theorem cs_p0Mul01_3 (aHi b : L32) : csOfPlan (pP0Mul01 aHi b) 3 = [] := by
  unfold pP0Mul01
  rw [cs_append, cs_mul01_3]
  rfl

theorem cs_fetch01_0 (opW idW : W32) (ws : L32) :
    csOfPlan (pFetch01 opW idW ws) 0 = c0FetchComm opW idW ws := by
  unfold pFetch01 c0FetchComm
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_fetch01_1_const (st : C1HelperState) (cid : Fin 5) :
    csOfPlan (pFetch01 4#32 (w32 cid.val) (c1P0ConstWords cid)) 1 =
      (c1HelperStepSpec st (.ldConst cid)).1 := by
  unfold pFetch01 c1HelperStepSpec
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_fetch01_1_ovl (st : C1HelperState) (slot : Fin 8) :
    csOfPlan (pFetch01 6#32 (w32 slot.val) (st.ovl slot)) 1 =
      (c1HelperStepSpec st (.ldOvl slot)).1 := by
  unfold pFetch01 c1HelperStepSpec
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_fetch01_2 (opW idW : W32) (ws : L32) :
    csOfPlan (pFetch01 opW idW ws) 2 = [] := by
  unfold pFetch01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_fetch01_3 (opW idW : W32) (ws : L32) :
    csOfPlan (pFetch01 opW idW ws) 3 = [] := by
  unfold pFetch01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1),
    cs_send (by decide : (1 : CoreId) ≠ 0)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_stXq01_0 (idx : W32) (ws : L32) :
    csOfPlan (pStXq01 idx ws) 0 = [.fifoPush 0 3#32, .fifoPush 0 idx] ++ ws.map (.fifoPush 0) := by
  unfold pStXq01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1)]
  simp

theorem cs_stXq01_1 (st : C1HelperState) (idx : Fin 4) (ws : L32) :
    csOfPlan (pStXq01 (w32 idx.val) ws) 1 = (c1HelperStepSpec st (.stXq idx ws)).1 := by
  unfold pStXq01 c1HelperStepSpec
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1)]
  simp

theorem cs_stXq01_2 (idx : W32) (ws : L32) : csOfPlan (pStXq01 idx ws) 2 = [] := by
  unfold pStXq01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1)]
  simp

theorem cs_stXq01_3 (idx : W32) (ws : L32) : csOfPlan (pStXq01 idx ws) 3 = [] := by
  unfold pStXq01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1)]
  simp

theorem cs_stOvl01_0 (slot : W32) (ws : L32) :
    csOfPlan (pStOvl01 slot ws) 0 = c0StOvlComm slot ws := by
  unfold pStOvl01 c0StOvlComm
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1)]
  simp

theorem cs_stOvl01_1 (st : C1HelperState) (slot : Fin 8) (ws : L32) :
    csOfPlan (pStOvl01 (w32 slot.val) ws) 1 = (c1HelperStepSpec st (.stOvl slot ws)).1 := by
  unfold pStOvl01 c1HelperStepSpec
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1)]
  simp

theorem cs_stOvl01_2 (slot : W32) (ws : L32) : csOfPlan (pStOvl01 slot ws) 2 = [] := by
  unfold pStOvl01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1)]
  simp

theorem cs_stOvl01_3 (slot : W32) (ws : L32) : csOfPlan (pStOvl01 slot ws) 3 = [] := by
  unfold pStOvl01
  simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 1)]
  simp

theorem cs_mul23_0 (aHi b : L32) : csOfPlan (pMul23 aHi b) 0 = [] := by
  unfold pMul23
  simp only [cs_append, cs_send (by decide : (2 : CoreId) ≠ 3),
    cs_send (by decide : (3 : CoreId) ≠ 2)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_mul23_1 (aHi b : L32) : csOfPlan (pMul23 aHi b) 1 = [] := by
  unfold pMul23
  simp only [cs_append, cs_send (by decide : (2 : CoreId) ≠ 3),
    cs_send (by decide : (3 : CoreId) ≠ 2)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_mul23_2 (as bs : L32) :
    csOfPlan (pMul23 (as.drop 3) bs) 2 = c2MulComm as bs := by
  unfold pMul23 c2MulComm
  simp only [cs_append, cs_send (by decide : (2 : CoreId) ≠ 3),
    cs_send (by decide : (3 : CoreId) ≠ 2), List.map_append]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]

theorem cs_mul23_3 (aHi b : L32) :
    csOfPlan (pMul23 aHi b) 3 = c3MulDrainComm aHi b := by
  unfold pMul23 c3MulDrainComm
  simp only [cs_append, cs_send (by decide : (2 : CoreId) ≠ 3),
    cs_send (by decide : (3 : CoreId) ≠ 2)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]

theorem cs_mulNodisp23_0 (aHi b : L32) : csOfPlan (pMulNodisp23 aHi b) 0 = [] := by
  unfold pMulNodisp23
  simp only [cs_append, cs_send (by decide : (3 : CoreId) ≠ 2)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_mulNodisp23_1 (aHi b : L32) : csOfPlan (pMulNodisp23 aHi b) 1 = [] := by
  unfold pMulNodisp23
  simp only [cs_append, cs_send (by decide : (3 : CoreId) ≠ 2)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_mulNodisp23_2 (as bs : L32) :
    csOfPlan (pMulNodisp23 (as.drop 3) bs) 2 = c2MulNodispComm as bs := by
  unfold pMulNodisp23 c2MulNodispComm
  simp only [cs_append, cs_send (by decide : (3 : CoreId) ≠ 2)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem cs_mulNodisp23_3 (aHi b : L32) :
    csOfPlan (pMulNodisp23 aHi b) 3 =
      [.evSet 0x200#24] ++ (slaveProdWords aHi b).map (.fifoPush 1) ++
      [.evWait 0x100#32, .evClr 0x100#24] := by
  unfold pMulNodisp23
  simp only [cs_append, cs_send (by decide : (3 : CoreId) ≠ 2)]
  simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem pBc01_spec (prog : List (BitVec 16)) (s : C0Slots)
    (hsL : ∀ i : Fin 8, (s i).length = 8) (st : C1HelperState) :
    PlanMatchesShape (pBc01 prog s) (sBc01 prog) ∧
    BalPlan (pBc01 prog s) ∧
    csOfPlan (pBc01 prog s) 0 = (c0BcProgSpec prog s).1 ∧
    csOfPlan (pBc01 prog s) 1 = (c1HelperOpsComm st (c1OpsOfBcProg prog s)).1 ∧
    csOfPlan (pBc01 prog s) 2 = [] ∧
    csOfPlan (pBc01 prog s) 3 = [] := by
  induction prog generalizing s with
  | nil =>
    exact ⟨pms_nil, bal_nil, rfl, rfl, rfl, rfl⟩
  | cons hw rest ih =>
    unfold pBc01 sBc01 sBc01Chunks c0BcProgSpec c1OpsOfBcProg
    dsimp only
    by_cases h15 : (hw.toNat / 4096) % 16 = 15
    · have hnone : c0BcInstrSpec s hw = none := by
        unfold c0BcInstrSpec
        simp [h15]
      rw [hnone]
      simp [h15, pms_nil, bal_nil, csOfPlan, c1HelperOpsComm]
    · have hstep : ∃ ops s', c0BcInstrSpec s hw = some (ops, s') ∧
          (∀ i : Fin 8, (s' i).length = 8) ∧
          let op := (hw.toNat / 4096) % 16
          let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
          let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
          ops = (if op = 0 then c0P0MulComm (s s1) (s s2)
                 else if op = 1 then c0P0MulComm (s s1) (s s1) else []) := by
        unfold c0BcInstrSpec
        simp only [h15, ↓reduceIte]
        have hsetL : ∀ (d : Fin 8) (ws : L32), ws.length = 8 →
            ∀ i : Fin 8, (setC0Slot s d ws i).length = 8 := by
          intro d ws hwl i
          unfold setC0Slot
          by_cases hi : i = d
          · simp [hi, hwl]
          · simp [hi, hsL i]
        split
        · exact ⟨_, _, rfl, hsetL _ _ (natToWords32_length ..), by simp_all⟩
        · split
          · exact ⟨_, _, rfl, hsetL _ _ (natToWords32_length ..), by simp_all⟩
          · split
            · exact ⟨_, _, rfl, hsetL _ _ (natToWords32_length ..), by simp_all⟩
            · exact ⟨_, _, rfl, hsetL _ _ (natToWords32_length ..), by simp_all⟩
      rcases hstep with ⟨ops, s', hspec, hs'L, hopsEq⟩
      rw [hspec]
      dsimp only
      obtain ⟨hM, hB, h0, h1, h2, h3⟩ := ih s' hs'L
      have hstEq : ∀ (op : C1HelperOp), (∃ a b, op = .mul a b) →
          (c1HelperStepSpec st op).2 = st := by
        rintro op ⟨a, b, rfl⟩
        rfl
      by_cases h0op : (hw.toNat / 4096) % 16 = 0
      · simp only [h0op, ↓reduceIte] at hopsEq
        simp only [h0op, ↓reduceIte]
        refine ⟨pms_append (pms_p0Mul01 (by simp [hsL]) (hsL _)) hM,
          bal_append (bal_p0Mul01 _ _) hB, ?_, ?_, ?_, ?_⟩
        · rw [cs_append, cs_p0Mul01_0, h0, hopsEq]
        · rw [cs_append, cs_p0Mul01_1 st, c1HelperOpsComm_append]
          simp only [c1HelperOpsComm, hstEq _ ⟨_, _, rfl⟩, List.append_nil, h1]
        · rw [cs_append, cs_p0Mul01_2, h2]
          rfl
        · rw [cs_append, cs_p0Mul01_3, h3]
          rfl
      · by_cases h1op : (hw.toNat / 4096) % 16 = 1
        · have h10 : ¬ ((1 : Nat) = 0) := by decide
          simp only [h1op, h10, ↓reduceIte] at hopsEq
          simp only [h1op, h10, ↓reduceIte]
          refine ⟨pms_append (pms_p0Mul01 (by simp [hsL]) (hsL _)) hM,
            bal_append (bal_p0Mul01 _ _) hB, ?_, ?_, ?_, ?_⟩
          · rw [cs_append, cs_p0Mul01_0, h0, hopsEq]
          · rw [cs_append, cs_p0Mul01_1 st, c1HelperOpsComm_append]
            simp only [c1HelperOpsComm, hstEq _ ⟨_, _, rfl⟩, List.append_nil, h1]
          · rw [cs_append, cs_p0Mul01_2, h2]
            rfl
          · rw [cs_append, cs_p0Mul01_3, h3]
            rfl
        · simp only [h0op, h1op, ↓reduceIte] at hopsEq
          simp only [h15, h0op, h1op, or_self, ↓reduceIte, List.nil_append]
          exact ⟨hM, hB, by rw [hopsEq, List.nil_append, h0], h1, h2, h3⟩

theorem noAny_append {s₁ s₂ : SPlan} (h1 : NoAnyS s₁) (h2 : NoAnyS s₂) :
    NoAnyS (s₁ ++ s₂) := fun fid => by
  rw [List.countP_append, h1 fid, h2 fid]

theorem noAny_flatten {cs : List SPlan} (h : ∀ c ∈ cs, NoAnyS c) :
    NoAnyS cs.flatten := by
  induction cs with
  | nil =>
    intro _
    rfl
  | cons c cs ih =>
    rw [List.flatten_cons]
    exact noAny_append (h c List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem noAny_sSend (src dst : CoreId) (fid : FifoId) (n : Nat) :
    NoAnyS (sSend src dst fid n) := by
  induction n with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro f
    simp only [sSend, List.replicate_succ, List.flatMap_cons] at ih ⊢
    simpa [List.countP_cons] using ih f

theorem noAny_sPushOnly (src : CoreId) (fid : FifoId) (n : Nat) :
    NoAnyS (sPushOnly src fid n) := by
  induction n with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro f
    simp only [sPushOnly, List.replicate_succ, List.countP_cons] at ih ⊢
    exact ih f

theorem noAny_sPopOnly (dst : CoreId) (fid : FifoId) (n : Nat) :
    NoAnyS (sPopOnly dst fid n) := by
  induction n with
  | zero =>
    intro _
    rfl
  | succ m ih =>
    intro f
    simp only [sPopOnly, List.replicate_succ, List.countP_cons] at ih ⊢
    exact ih f

theorem noAny_sEvClr (b : Nat) : NoAnyS (sEvClr b) := fun _ => rfl
theorem noAny_sEvNoClr (b : Nat) : NoAnyS (sEvNoClr b) := fun _ => rfl

theorem noAny_sMul01 : NoAnyS sMul01 :=
  noAny_append (noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _)
    (noAny_sSend _ _ _ _)) (noAny_sEvClr 7)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)

theorem noAny_sP0Mul01 : NoAnyS sP0Mul01 :=
  noAny_append (noAny_sSend _ _ _ _) noAny_sMul01

theorem noAny_sFetch01 : NoAnyS sFetch01 :=
  noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sEvClr 7))
    (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)

theorem noAny_sStXq01 : NoAnyS sStXq01 :=
  noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)

theorem noAny_sStOvl01 : NoAnyS sStOvl01 :=
  noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)

theorem noAny_sMul23 : NoAnyS sMul23 :=
  noAny_append (noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _)
    (noAny_sSend _ _ _ _)) (noAny_sEvClr 9)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 8)

theorem noAny_sMulNodisp23 : NoAnyS sMulNodisp23 :=
  noAny_append (noAny_append (noAny_sEvClr 9) (noAny_sSend _ _ _ _)) (noAny_sEvClr 8)

theorem noAny_sBc01 (prog : List (BitVec 16)) : NoAnyS (sBc01 prog) := by
  induction prog with
  | nil =>
    intro _
    rfl
  | cons hw rest ih =>
    unfold sBc01 sBc01Chunks
    dsimp only
    split
    · intro _
      rfl
    · split
      · rw [List.flatten_cons]
        exact noAny_append noAny_sP0Mul01 ih
      · exact ih

theorem noAny_cHdr : NoAnyS cHdr.flatten := by
  simp only [cHdr, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_append
    (noAny_append (noAny_append (noAny_sPopOnly _ _ _) (noAny_sPopOnly _ _ _))
      (noAny_sEvNoClr 1)) (noAny_sEvNoClr 2)) (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _))
    (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)

private theorem noAny_of_mem_sBc01 (prog : List (BitVec 16)) :
    ∀ c ∈ sBc01Chunks prog, NoAnyS c := by
  induction prog with
  | nil =>
    intro _ h
    cases h
  | cons hw rest ih =>
    unfold sBc01Chunks
    dsimp only
    split
    · intro _ h
      cases h
    · split
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | ht
        · exact noAny_sP0Mul01
        · exact ih c ht
      · exact ih

theorem noAny_cP0AB : NoAnyS cP0AB.flatten := by
  refine noAny_flatten fun c hc => ?_
  unfold cP0AB at hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hbc) | rfl
  · exact noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _))
      (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)
  · exact noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _))
      (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)
  · exact noAny_append (noAny_append (noAny_append (noAny_sEvClr 9) (noAny_sSend _ _ _ _))
      (noAny_sSend _ _ _ _)) (noAny_sEvClr 8)
  · exact noAny_sFetch01
  · exact noAny_sP0Mul01
  · exact noAny_sP0Mul01
  · exact noAny_sFetch01
  · exact noAny_of_mem_sBc01 c0BcOncurve c hbc
  · exact noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)

theorem noAny_cP0C : NoAnyS cP0C.flatten := by
  refine noAny_flatten fun c hc => ?_
  unfold cP0C at hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((((((((((((rfl | h1) | h2) | rfl) | h3) | rfl) | h4) | rfl) |
    (rfl | rfl | rfl | rfl)) | h5) | (rfl | rfl | rfl)) | h6) |
    (rfl | rfl | rfl)) | h7) | (rfl | rfl)
  · exact noAny_append (noAny_append noAny_sStXq01 (noAny_sSend _ _ _ _)) noAny_sFetch01
  · exact noAny_of_mem_sBc01 _ _ h1
  · exact noAny_of_mem_sBc01 _ _ h2
  · exact noAny_append noAny_sStOvl01 noAny_sStOvl01
  · exact noAny_of_mem_sBc01 _ _ h3
  · exact noAny_append (noAny_append noAny_sStOvl01 noAny_sStOvl01) noAny_sStOvl01
  · exact noAny_of_mem_sBc01 _ _ h4
  · exact noAny_append (noAny_append noAny_sStOvl01 noAny_sStOvl01) noAny_sStOvl01
  · exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _)
      (noAny_sSend _ _ _ _)) (noAny_sEvClr 9)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 8)
  · exact noAny_append (noAny_sSend _ _ _ _) noAny_sFetch01
  · exact noAny_sP0Mul01
  · exact noAny_append noAny_sFetch01 noAny_sFetch01
  · exact noAny_of_mem_sBc01 _ _ h5
  · exact noAny_append (noAny_append noAny_sStXq01 (noAny_sSend _ _ _ _)) noAny_sFetch01
  · exact noAny_sP0Mul01
  · exact noAny_append noAny_sFetch01 noAny_sFetch01
  · exact noAny_of_mem_sBc01 _ _ h6
  · exact noAny_append (noAny_append noAny_sStXq01 (noAny_sSend _ _ _ _)) noAny_sFetch01
  · exact noAny_sP0Mul01
  · exact noAny_append noAny_sFetch01 noAny_sFetch01
  · exact noAny_of_mem_sBc01 _ _ h7
  · exact noAny_append noAny_sStXq01 (noAny_sSend _ _ _ _)
  · exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_append
      (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _))
      (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 7)

theorem noAny_sP3Pre : NoAnyS sP3Pre := by
  simp only [sP3Pre, cP3Pre, List.flatten_append]
  exact noAny_append (noAny_append noAny_cHdr noAny_cP0AB) noAny_cP0C

private theorem noAny_cDblBody : NoAnyS cDblBody.flatten := by
  refine noAny_flatten fun c hc => ?_
  unfold cDblBody at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noAny_sMul01
  · exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_append (noAny_append
      (noAny_sSend _ _ _ _) (noAny_sEvClr 7)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 7))
      (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)
  · exact noAny_append (noAny_sSend _ _ _ _) noAny_sMulNodisp23
  · exact noAny_sMul23
  · exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _)
      (noAny_sSend _ _ _ _)) (noAny_sEvClr 7)) (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)
  · exact noAny_append (noAny_sEvClr 6) (noAny_sSend _ _ _ _)
  · exact noAny_sMul23
  · exact noAny_append (noAny_append (noAny_sPushOnly _ _ _) (noAny_sSend _ _ _ _))
      noAny_sMulNodisp23
  · exact noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sEvClr 7))
      (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)
  · exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_append (noAny_append
      (noAny_sPopOnly _ _ _) (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)) (noAny_sSend _ _ _ _))
      (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 7)

private theorem noAny_cMaddPre : NoAnyS cMaddPre.flatten := by
  refine noAny_flatten fun c hc => ?_
  unfold cMaddPre at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _))
      (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)
  · exact noAny_sMul01
  · exact noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)) (noAny_sEvClr 7)
  · exact noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)
  · exact noAny_sMul23
  · exact noAny_sMul01
  · exact noAny_sMul23
  · exact noAny_sSend _ _ _ _

theorem noAny_sAtomKind (k : AtomKind) : NoAnyS (sPlanOfAtomKind k) := by
  cases k with
  | load =>
    simp only [sPlanOfAtomKind, sAtomLoad, cAtomLoad, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_append
      (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _))
      (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)
  | dbl =>
    simp only [sPlanOfAtomKind, sAtomDbl, cAtomDbl, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _)
      (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)) noAny_cDblBody
  | maddCont =>
    simp only [sPlanOfAtomKind, sAtomMaddCont, cAtomMaddCont, List.flatten_append]
    refine noAny_append noAny_cMaddPre (noAny_flatten fun c hc => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _)
        (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)
    · exact noAny_sMul01
    · exact noAny_sMul23
    · exact noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _))
        (noAny_sEvClr 7)) (noAny_sSend _ _ _ _)
    · exact noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)
    · exact noAny_sMul23
    · exact noAny_sPushOnly _ _ _
    · exact noAny_sMul23
    · exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _)
        (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 7)) (noAny_sSend _ _ _ _)
    · exact noAny_append (noAny_append (noAny_append (noAny_append (noAny_append (noAny_append
        (noAny_sPopOnly _ _ _) (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)) (noAny_sSend _ _ _ _))
        (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 7)
  | maddDbl =>
    simp only [sPlanOfAtomKind, sAtomMaddDbl, cAtomMaddDbl, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    exact noAny_append (noAny_append noAny_cMaddPre
      (noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _))
        (noAny_sSend _ _ _ _))) noAny_cDblBody
  | maddInf =>
    simp only [sPlanOfAtomKind, sAtomMaddInf, cAtomMaddInf, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    exact noAny_append noAny_cMaddPre (noAny_append (noAny_append (noAny_append
      (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _)) (noAny_sSend _ _ _ _)) (noAny_sEvClr 7))

theorem noAny_sAtomKinds (ks : List AtomKind) : NoAnyS (sPlanOfAtomKinds ks) := by
  induction ks with
  | nil =>
    intro _
    rfl
  | cons k tl ih => exact noAny_append (noAny_sAtomKind k) ih

theorem epi_any3 :
    sEpi.countP (fun x => x.2 == .pushAny 3) = 1 ∧
    (∀ fid : FifoId, fid ≠ 3 → sEpi.countP (fun x => x.2 == .pushAny fid) = 0) := by
  refine ⟨by decide, fun ⟨k, hk⟩ hne => ?_⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ => rfl
  | 3, _ => exact absurd rfl hne

theorem countAny_of_noAny_epi {s : SPlan} (h : NoAnyS s) :
    (s ++ sEpi).countP (fun x => x.2 == .pushAny 3) = 1 ∧
    (∀ fid : FifoId, fid ≠ 3 → (s ++ sEpi).countP (fun x => x.2 == .pushAny fid) = 0) := by
  refine ⟨by rw [List.countP_append, h 3, epi_any3.1],
    fun fid hne => by rw [List.countP_append, h fid, epi_any3.2 fid hne]⟩

theorem countAny_p3Post (i : Fin 4) :
    let post := match i.val with
      | 0 => sP3Post0 | 1 => sP3Post1 | 2 => sP3Post2 | _ => sP3Post3
    post.countP (fun x => x.2 == .pushAny 3) = 1 ∧
    (∀ fid : FifoId, fid ≠ 3 → post.countP (fun x => x.2 == .pushAny fid) = 0) := by
  have hmid : ∀ mid : List SPlan, (∀ c ∈ mid, NoAnyS c) →
      (cP3PostOf mid).flatten.countP (fun x => x.2 == .pushAny 3) = 1 ∧
      (∀ fid : FifoId, fid ≠ 3 →
        (cP3PostOf mid).flatten.countP (fun x => x.2 == .pushAny fid) = 0) := by
    intro mid hm
    simp only [cP3PostOf, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hpre : NoAnyS ((sSend 1 0 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1 ++ sEvClr 6) ++
        mid.flatten ++ sSend 0 1 0 1) :=
      noAny_append (noAny_append
        (noAny_append (noAny_append (noAny_append (noAny_sSend _ _ _ _) (noAny_sSend _ _ _ _))
          (noAny_sSend _ _ _ _)) (noAny_sEvClr 6)) (noAny_flatten hm)) (noAny_sSend _ _ _ _)
    have hres := countAny_of_noAny_epi hpre
    simpa [List.append_assoc] using hres
  rcases i with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact hmid [] (fun _ h => by cases h)
  | 1, _ =>
    exact hmid _ (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact noAny_sP0Mul01
      · exact noAny_sFetch01
      · exact noAny_sP0Mul01
      · exact noAny_sP0Mul01)
  | 2, _ =>
    exact hmid _ (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact noAny_sP0Mul01
      · exact noAny_sFetch01
      · exact noAny_sP0Mul01
      · exact noAny_sP0Mul01
      · exact noAny_sFetch01)
  | 3, _ =>
    exact hmid _ (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact noAny_sP0Mul01
      · exact noAny_sFetch01
      · exact noAny_sP0Mul01
      · exact noAny_sP0Mul01
      · exact noAny_sFetch01
      · exact noAny_sP0Mul01
      · exact noAny_sP0Mul01)

/-! ## 2. Phase-0 Plan Segments (`pHdr`, `pP0AB`, `pP0C`) -/


noncomputable def pHdr (inp : MegaInput) (okRs okBasic : W32) : Plan :=
  pPopOnly 0 0 (inp.sWs ++ inp.rWs ++ inp.zWs) ++
  pPopOnly 2 1 (inp.qxWs ++ inp.qyWs) ++
  pEvNoClr 1 ++ pEvNoClr 2 ++
  pSend 0 2 2 [okRs] ++ pSend 2 0 3 [okBasic] ++
  pSend 2 3 1 [okBasic] ++ pSend 0 1 0 [okBasic]

noncomputable def pP0AB (inp : MegaInput) (b : MegaRunBundle) : Plan :=
  pSend 0 2 2 inp.sWs ++ pSend 2 3 1 inp.sWs ++
  pSend 0 2 2 inp.rWs ++ pSend 0 2 2 b.zMod ++
  pSend 2 0 3 inp.qxWs ++ pSend 2 0 3 inp.qyWs ++
  pSend 2 3 1 inp.rWs ++ pSend 2 3 1 b.zMod ++
  pEvClr 9 ++ pSend 3 2 1 b.u1 ++ pSend 3 2 1 b.u2 ++ pEvClr 8 ++
  pFetch01 4#32 2#32 constR2PWords ++
  pP0Mul01 (inp.qxWs.drop 3) constR2PWords ++
  pP0Mul01 (inp.qyWs.drop 3) constR2PWords ++
  pFetch01 4#32 3#32 constBMontWords ++
  pBc01 c0BcOncurve (c0OnBSlots b.qxM b.qyM) ++
  pSend 0 2 2 [b.okCurve] ++ pSend 2 3 1 [b.okCurve]

noncomputable def pP0C (b : MegaRunBundle) (p : P0CSlots) : Plan :=
  pStXq01 0#32 b.qxM ++ pSend 0 2 2 b.qyM ++ pFetch01 4#32 1#32 constRPWords ++
  pBc01 c0BcDblu p.s0 ++
  pBc01 c0BcZaddu p.sD ++
  pStOvl01 0#32 (p.sZ0 ⟨2, by decide⟩) ++ pStOvl01 1#32 (p.sZ0 ⟨3, by decide⟩) ++
  pBc01 c0BcZaddu p.sZ0 ++
  pStOvl01 2#32 (p.sZ1 ⟨2, by decide⟩) ++ pStOvl01 3#32 (p.sZ1 ⟨3, by decide⟩) ++
  pStOvl01 6#32 (p.sZ1 ⟨5, by decide⟩) ++
  pBc01 c0BcZaddu p.sZ1 ++
  pStOvl01 4#32 (p.sZ2 ⟨2, by decide⟩) ++ pStOvl01 5#32 (p.sZ2 ⟨3, by decide⟩) ++
  pStOvl01 7#32 (p.sZ2 ⟨5, by decide⟩) ++
  pSend 0 2 2 (p.sZ2 ⟨4, by decide⟩) ++ pSend 2 3 1 (p.sZ2 ⟨4, by decide⟩) ++
  pEvClr 9 ++ pSend 3 2 1 b.dP ++ pEvClr 8 ++
  pSend 2 0 3 b.dP ++ pFetch01 4#32 4#32 constInv2PR3Words ++
  pP0Mul01 (b.dP.drop 3) constInv2PR3Words ++
  pFetch01 6#32 4#32 (p.sZ2 ⟨2, by decide⟩) ++ pFetch01 6#32 5#32 (p.sZ2 ⟨3, by decide⟩) ++
  pBc01 c0BcBwdNorm p.sB3 ++
  pStXq01 3#32 (p.sN3 ⟨2, by decide⟩) ++ pSend 0 2 2 (p.sN3 ⟨3, by decide⟩) ++
  pFetch01 6#32 7#32 (p.sZ2 ⟨5, by decide⟩) ++
  pP0Mul01 ((p.sN3 ⟨4, by decide⟩).drop 3) (p.sZ2 ⟨5, by decide⟩) ++
  pFetch01 6#32 2#32 (p.sZ1 ⟨2, by decide⟩) ++ pFetch01 6#32 3#32 (p.sZ1 ⟨3, by decide⟩) ++
  pBc01 c0BcBwdNorm p.sB2 ++
  pStXq01 2#32 (p.sN2 ⟨2, by decide⟩) ++ pSend 0 2 2 (p.sN2 ⟨3, by decide⟩) ++
  pFetch01 6#32 6#32 (p.sZ1 ⟨5, by decide⟩) ++
  pP0Mul01 ((p.sN2 ⟨4, by decide⟩).drop 3) (p.sZ1 ⟨5, by decide⟩) ++
  pFetch01 6#32 0#32 (p.sZ0 ⟨2, by decide⟩) ++ pFetch01 6#32 1#32 (p.sZ0 ⟨3, by decide⟩) ++
  pBc01 c0BcBwdNorm p.sB1 ++
  pStXq01 1#32 (p.sN1 ⟨2, by decide⟩) ++ pSend 0 2 2 (p.sN1 ⟨3, by decide⟩) ++
  pSend 2 0 3 b.u1 ++ pSend 2 0 3 b.u2 ++
  pSend 0 1 0 [0#32, 1#32] ++ pSend 0 1 0 b.u1 ++ pSend 0 1 0 b.u2 ++ pEvClr 7


theorem pHdr_spec {inp : MegaInput} (hv : inp.valid) (okRs okBasic : W32) :
    PlanMatchesShape (pHdr inp okRs okBasic) cHdr.flatten ∧
    (inp.sWs ++ inp.rWs ++ inp.zWs ++ planPushVals (pHdr inp okRs okBasic) 0 =
     planPopVals (pHdr inp okRs okBasic) 0) ∧
    (inp.qxWs ++ inp.qyWs ++ planPushVals (pHdr inp okRs okBasic) 1 =
     planPopVals (pHdr inp okRs okBasic) 1) ∧
    (planPushVals (pHdr inp okRs okBasic) 2 = planPopVals (pHdr inp okRs okBasic) 2) ∧
    (planPushVals (pHdr inp okRs okBasic) 3 = planPopVals (pHdr inp okRs okBasic) 3) ∧
    csOfPlan (pHdr inp okRs okBasic) 0 =
      inp.sWs.map (.fifoPop 0) ++ inp.rWs.map (.fifoPop 0) ++ inp.zWs.map (.fifoPop 0) ++
      [.evSet 2#24, .fifoPush 2 okRs, .fifoPop 3 okBasic, .fifoPush 0 okBasic] ∧
    csOfPlan (pHdr inp okRs okBasic) 1 = [.evWait 2#32, .fifoPop 0 okBasic] ∧
    csOfPlan (pHdr inp okRs okBasic) 2 =
      inp.qxWs.map (.fifoPop 1) ++ inp.qyWs.map (.fifoPop 1) ++
      [.evSet 4#24, .fifoPop 2 okRs, .fifoPush 3 okBasic, .fifoPush 1 okBasic] ∧
    csOfPlan (pHdr inp okRs okBasic) 3 = [.evWait 4#32, .fifoPop 1 okBasic] := by
  rcases hv with ⟨hsL, hrL, hzL, hqxL, hqyL⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pHdr, cHdr, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact pms_append (pms_append (pms_append (pms_append (pms_append (pms_append (pms_append
      (pms_popOnly (by simp [hsL, hrL, hzL])) (pms_popOnly (by simp [hqxL, hqyL])))
      (pms_evNoClr (by decide) (by decide))) (pms_evNoClr (by decide) (by decide)))
      (pms_send rfl)) (pms_send rfl)) (pms_send rfl)) (pms_send rfl)
  · simp [pHdr, ppush_append, ppop_append, ppush_popOnly, ppop_popOnly,
      ppush_evNoClr, ppop_evNoClr, ppush_send, ppop_send]
  · simp [pHdr, ppush_append, ppop_append, ppush_popOnly, ppop_popOnly,
      ppush_evNoClr, ppop_evNoClr, ppush_send, ppop_send]
  · simp [pHdr, ppush_append, ppop_append, ppush_popOnly, ppop_popOnly,
      ppush_evNoClr, ppop_evNoClr, ppush_send, ppop_send]
  · simp [pHdr, ppush_append, ppop_append, ppush_popOnly, ppop_popOnly,
      ppush_evNoClr, ppop_evNoClr, ppush_send, ppop_send]
  · simp only [pHdr, cs_append, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (0 : CoreId) ≠ 1)]
    simp [pEvNoClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      List.map_append, List.append_assoc]
  · simp only [pHdr, cs_append, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (0 : CoreId) ≠ 1)]
    simp [pEvNoClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]
  · simp only [pHdr, cs_append, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (0 : CoreId) ≠ 1)]
    simp [pEvNoClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      List.map_append, List.append_assoc]
  · simp only [pHdr, cs_append, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (0 : CoreId) ≠ 1)]
    simp [pEvNoClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

theorem c0OnBSlots_len {qxM qyM : L32} (hx : qxM.length = 8) (hy : qyM.length = 8) :
    ∀ i : Fin 8, (c0OnBSlots qxM qyM i).length = 8 := by
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact hx
  | 1, _ => exact hy
  | 2, _ => rfl
  | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem c0BcProgSpec_len (prog : List (BitVec 16)) (s : C0Slots)
    (hs : ∀ i : Fin 8, (s i).length = 8) :
    ∀ i : Fin 8, ((c0BcProgSpec prog s).2 i).length = 8 := by
  induction prog generalizing s with
  | nil => exact hs
  | cons hw rest ih =>
    unfold c0BcProgSpec
    cases hc : c0BcInstrSpec s hw with
    | none => exact hs
    | some r =>
      rcases r with ⟨ops, s'⟩
      have hset : ∀ (d : Fin 8) (ws : L32), ws.length = 8 →
          ∀ i : Fin 8, (setC0Slot s d ws i).length = 8 := fun d ws hwL i => by
        unfold setC0Slot
        by_cases hi : i = d
        · simp [hi, hwL]
        · simp [hi, hs i]
      have hs' : ∀ i : Fin 8, (s' i).length = 8 := by
        unfold c0BcInstrSpec at hc
        dsimp only at hc
        split at hc
        · cases hc
        · split at hc
          · cases hc
            exact hset _ _ (natToWords32_length ..)
          · split at hc
            · cases hc
              exact hset _ _ (natToWords32_length ..)
            · split at hc
              · cases hc
                exact hset _ _ (natToWords32_length ..)
              · cases hc
                exact hset _ _ (natToWords32_length ..)
      simpa [hc] using ih s' hs'

theorem pP0AB_spec {inp : MegaInput} (hv : inp.valid) (_hB0 : mkOkBasic inp ≠ 0#32)
    (st0 : C1HelperState) :
    let b := mkMegaRunBundle inp
    PlanMatchesShape (pP0AB inp b) cP0AB.flatten ∧
    BalPlan (pP0AB inp b) ∧
    csOfPlan (pP0AB inp b) 0 =
      inp.sWs.map (.fifoPush 2) ++ inp.rWs.map (.fifoPush 2) ++ b.zMod.map (.fifoPush 2) ++
      inp.qxWs.map (.fifoPop 3) ++ inp.qyWs.map (.fifoPop 3) ++
      c0FetchComm 4#32 2#32 constR2PWords ++
      c0P0MulComm inp.qxWs constR2PWords ++ c0P0MulComm inp.qyWs constR2PWords ++
      c0FetchComm 4#32 3#32 constBMontWords ++
      (c0BcProgSpec c0BcOncurve (c0OnBSlots b.qxM b.qyM)).1 ++ [.fifoPush 2 b.okCurve] ∧
    csOfPlan (pP0AB inp b) 1 =
      (c1HelperOpsComm st0 (c1P0BOps inp.qxWs inp.qyWs b.qxM b.qyM)).1 ∧
    csOfPlan (pP0AB inp b) 2 =
      inp.sWs.map (.fifoPop 2) ++ inp.sWs.map (.fifoPush 1) ++
      inp.rWs.map (.fifoPop 2) ++ b.zMod.map (.fifoPop 2) ++
      inp.qxWs.map (.fifoPush 3) ++ inp.qyWs.map (.fifoPush 3) ++
      inp.rWs.map (.fifoPush 1) ++ b.zMod.map (.fifoPush 1) ++
      [.evWait 0x200#32, .evClr 0x200#24] ++
      b.u1.map (.fifoPop 1) ++ b.u2.map (.fifoPop 1) ++
      [.evSet 0x100#24, .fifoPop 2 b.okCurve, .fifoPush 1 b.okCurve] ∧
    csOfPlan (pP0AB inp b) 3 =
      inp.sWs.map (.fifoPop 1) ++ inp.rWs.map (.fifoPop 1) ++ b.zMod.map (.fifoPop 1) ++
      [.evSet 0x200#24] ++ b.u1.map (.fifoPush 1) ++ b.u2.map (.fifoPush 1) ++
      [.evWait 0x100#32, .evClr 0x100#24, .fifoPop 1 b.okCurve] := by
  intro b
  rcases hv with ⟨hsL, hrL, hzL, hqxL, hqyL⟩
  have hzModL : b.zMod.length = 8 := by
    change (mkZMod inp).length = 8
    unfold mkZMod
    split
    · exact hzL
    · exact natToWords32_length ..
  have hu1L : b.u1.length = 8 := natToWords32_length ..
  have hu2L : b.u2.length = 8 := natToWords32_length ..
  have hqxML : b.qxM.length = 8 := natToWords32_length ..
  have hqyML : b.qyM.length = 8 := natToWords32_length ..
  have hR2L : constR2PWords.length = 8 := by decide
  have hBL : constBMontWords.length = 8 := by decide
  obtain ⟨hBcM, hBcB, hBc0, hBc1, hBc2, hBc3⟩ :=
    pBc01_spec c0BcOncurve (c0OnBSlots b.qxM b.qyM) (c0OnBSlots_len hqxML hqyML) st0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pP0AB, cP0AB, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
    have hflat : sBc01 c0BcOncurve = (sBc01Chunks c0BcOncurve).flatten := rfl
    rw [← hflat]
    refine pms_append (pms_send hsL) (pms_append (pms_send hsL) (pms_append (pms_send hrL)
      (pms_append (pms_send hzModL) (pms_append (pms_send hqxL) (pms_append (pms_send hqyL)
      (pms_append (pms_send hrL) (pms_append (pms_send hzModL)
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send hu1L) (pms_append (pms_send hu2L)
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_fetch01 4#32 2#32 hR2L)
      (pms_append (pms_p0Mul01 (by simp [hqxL]) hR2L)
      (pms_append (pms_p0Mul01 (by simp [hqyL]) hR2L)
      (pms_append (pms_fetch01 4#32 3#32 hBL)
      (pms_append hBcM (pms_append (pms_send rfl) (pms_send rfl))))))))))))))))))
  · unfold pP0AB
    exact bal_append (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append
      (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append
      (bal_append (bal_append (bal_append (bal_append
        (bal_send _ _ _ _) (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_send _ _ _ _))
        (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_send _ _ _ _))
        (bal_evClr 9)) (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr 8))
        (bal_fetch01 _ _ _)) (bal_p0Mul01 _ _)) (bal_p0Mul01 _ _)) (bal_fetch01 _ _ _))
        hBcB) (bal_send _ _ _ _)) (bal_send _ _ _ _)
  · unfold pP0AB
    simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 0),
      cs_send (by decide : (3 : CoreId) ≠ 2), cs_fetch01_0, cs_p0Mul01_0, hBc0]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]
  · unfold pP0AB c1P0BOps
    have hF2 : csOfPlan (pFetch01 4#32 2#32 constR2PWords) 1 =
        (c1HelperStepSpec st0 (.ldConst ⟨2, by decide⟩)).1 := by
      simpa [c1P0ConstWords] using cs_fetch01_1_const st0 ⟨2, by decide⟩
    have hF3 : csOfPlan (pFetch01 4#32 3#32 constBMontWords) 1 =
        (c1HelperStepSpec st0 (.ldConst ⟨3, by decide⟩)).1 := by
      simpa [c1P0ConstWords] using cs_fetch01_1_const st0 ⟨3, by decide⟩
    simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 0),
      cs_send (by decide : (3 : CoreId) ≠ 2), hF2, hF3, cs_p0Mul01_1 st0, hBc1]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c1HelperOpsComm, c1HelperStepSpec, List.append_assoc]
    rfl
  · unfold pP0AB
    simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 0),
      cs_send (by decide : (3 : CoreId) ≠ 2), cs_fetch01_2, cs_p0Mul01_2, hBc2]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]
  · unfold pP0AB
    simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 0),
      cs_send (by decide : (3 : CoreId) ≠ 2), cs_fetch01_3, cs_p0Mul01_3, hBc3]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]

theorem p0cSlots_all_len {qxM qyM dP : L32} {sInit : C0Slots}
    (hqx : qxM.length = 8) (hqy : qyM.length = 8) (_hdP : dP.length = 8)
    (hsi : ∀ i : Fin 8, (sInit i).length = 8) :
    let p := mkP0CSlots qxM qyM dP sInit
    (∀ i, (p.s0 i).length = 8) ∧ (∀ i, (p.sD i).length = 8) ∧
    (∀ i, (p.sZ0 i).length = 8) ∧ (∀ i, (p.sZ1 i).length = 8) ∧
    (∀ i, (p.sZ2 i).length = 8) ∧ (∀ i, (p.sB3 i).length = 8) ∧
    (∀ i, (p.sN3 i).length = 8) ∧ (∀ i, (p.sB2 i).length = 8) ∧
    (∀ i, (p.sN2 i).length = 8) ∧ (∀ i, (p.sB1 i).length = 8) ∧
    (∀ i, (p.sN1 i).length = 8) := by
  have hset : ∀ (s : C0Slots) (d : Fin 8) (ws : L32),
      (∀ i, (s i).length = 8) → ws.length = 8 → ∀ i, (setC0Slot s d ws i).length = 8 := by
    intro s d ws hs hw i
    unfold setC0Slot
    by_cases hi : i = d
    · simp [hi, hw]
    · simp [hi, hs i]
  have hs0 : ∀ i, (p0cS0 qxM qyM sInit i).length = 8 :=
    hset _ _ _ (hset _ _ _ (hset _ _ _ hsi hqx) hqy) (by decide)
  have hsD : ∀ i, (p0cSD (p0cS0 qxM qyM sInit) i).length = 8 :=
    hset _ _ _ (c0BcProgSpec_len _ _ hs0) (c0BcProgSpec_len _ _ hs0 _)
  have hsZ0 : ∀ i, (p0cSZ (p0cSD (p0cS0 qxM qyM sInit)) i).length = 8 :=
    c0BcProgSpec_len _ _ hsD
  have hsZ1 : ∀ i, (p0cSZ (p0cSZ (p0cSD (p0cS0 qxM qyM sInit))) i).length = 8 :=
    c0BcProgSpec_len _ _ hsZ0
  have hsZ2 : ∀ i, (p0cSZ (p0cSZ (p0cSZ (p0cSD (p0cS0 qxM qyM sInit)))) i).length = 8 :=
    c0BcProgSpec_len _ _ hsZ1
  have hsB3 : ∀ i, (p0cSB3 dP _ i).length = 8 :=
    hset _ _ _ (hset _ _ _ (hset _ _ _ (hset _ _ _ hsZ2 (by decide))
      (natToWords32_length ..)) (hsZ2 _)) (hsZ2 _)
  have hsN3 : ∀ i, (p0cSN _ i).length = 8 := c0BcProgSpec_len _ _ hsB3
  have hsB2 : ∀ i, (p0cSBNext _ _ _ i).length = 8 :=
    hset _ _ _ (hset _ _ _ (hset _ _ _ (hset _ _ _ hsN3 (hsZ2 _))
      (natToWords32_length ..)) (hsZ1 _)) (hsZ1 _)
  have hsN2 : ∀ i, (p0cSN _ i).length = 8 := c0BcProgSpec_len _ _ hsB2
  have hsB1 : ∀ i, (p0cSBNext _ _ _ i).length = 8 :=
    hset _ _ _ (hset _ _ _ (hset _ _ _ (hset _ _ _ hsN2 (hsZ1 _))
      (natToWords32_length ..)) (hsZ0 _)) (hsZ0 _)
  have hsN1 : ∀ i, (p0cSN _ i).length = 8 := c0BcProgSpec_len _ _ hsB1
  exact ⟨hs0, hsD, hsZ0, hsZ1, hsZ2, hsB3, hsN3, hsB2, hsN2, hsB1, hsN1⟩

theorem c1HelperOpsComm_onlyMul_eq (ops : List C1HelperOp)
    (h : ∀ op ∈ ops, ∃ a b, op = .mul a b) (st : C1HelperState) :
    (c1HelperOpsComm st ops).2 = st :=
  c1HelperOpsComm_onlyMul_state ops h st

private theorem cP0C_flatten_eq :
    cP0C.flatten =
      sStXq01 ++ sSend 0 2 2 8 ++ sFetch01 ++ sBc01 c0BcDblu ++ sBc01 c0BcZaddu ++
      sStOvl01 ++ sStOvl01 ++ sBc01 c0BcZaddu ++ sStOvl01 ++ sStOvl01 ++ sStOvl01 ++
      sBc01 c0BcZaddu ++ sStOvl01 ++ sStOvl01 ++ sStOvl01 ++
      sSend 0 2 2 8 ++ sSend 2 3 1 8 ++ sEvClr 9 ++ sSend 3 2 1 8 ++ sEvClr 8 ++
      sSend 2 0 3 8 ++ sFetch01 ++ sP0Mul01 ++ sFetch01 ++ sFetch01 ++ sBc01 c0BcBwdNorm ++
      sStXq01 ++ sSend 0 2 2 8 ++ sFetch01 ++ sP0Mul01 ++ sFetch01 ++ sFetch01 ++
      sBc01 c0BcBwdNorm ++
      sStXq01 ++ sSend 0 2 2 8 ++ sFetch01 ++ sP0Mul01 ++ sFetch01 ++ sFetch01 ++
      sBc01 c0BcBwdNorm ++
      sStXq01 ++ sSend 0 2 2 8 ++ sSend 2 0 3 8 ++ sSend 2 0 3 8 ++
      sSend 0 1 0 2 ++ sSend 0 1 0 8 ++ sSend 0 1 0 8 ++ sEvClr 7 := by
  unfold cP0C
  have h1 : ∀ a : SPlan, ([a] : List SPlan).flatten = a := fun _ => List.append_nil _
  have h2 : ∀ a b : SPlan, ([a, b] : List SPlan).flatten = a ++ b := fun _ _ => by simp
  have h3 : ∀ a b c : SPlan, ([a, b, c] : List SPlan).flatten = a ++ b ++ c := fun _ _ _ => by
    simp [List.append_assoc]
  have h4 : ∀ a b c d : SPlan, ([a, b, c, d] : List SPlan).flatten = a ++ b ++ c ++ d :=
    fun _ _ _ _ => by simp [List.append_assoc]
  have hbc : ∀ prog : List (BitVec 16), (sBc01Chunks prog).flatten = sBc01 prog := fun _ => rfl
  simp only [List.flatten_append, h1, h2, h3, h4, hbc, List.append_assoc]

theorem pP0C_spec {inp : MegaInput} (_hv : inp.valid)
    (_hB0 : mkOkBasic inp ≠ 0#32) (_hC0 : mkOkCurve inp ≠ 0#32) (st0 : C1HelperState) :
    let b := mkMegaRunBundle inp
    let p := mkP0C inp
    PlanMatchesShape (pP0C b p) cP0C.flatten ∧
    BalPlan (pP0C b p) ∧
    csOfPlan (pP0C b p) 0 = c0Phase0COpsOf b.qxM b.qyM b.dP b.u1 b.u2 p ∧
    csOfPlan (pP0C b p) 1 =
      (c1HelperOpsComm st0 (c1P0COpsOfP b.qxM b.dP p)).1 ++
      [.fifoPop 0 0#32, .fifoPop 0 1#32] ++
      b.u1.map (.fifoPop 0) ++ b.u2.map (.fifoPop 0) ++ [.evSet 0x80#24] ∧
    csOfPlan (pP0C b p) 2 =
      b.qyM.map (.fifoPop 2) ++
      (p.sZ2 ⟨4, by decide⟩).map (.fifoPop 2) ++ (p.sZ2 ⟨4, by decide⟩).map (.fifoPush 1) ++
      [.evWait 0x200#32, .evClr 0x200#24] ++
      b.dP.map (.fifoPop 1) ++ [.evSet 0x100#24] ++
      b.dP.map (.fifoPush 3) ++
      (p.sN3 ⟨3, by decide⟩).map (.fifoPop 2) ++
      (p.sN2 ⟨3, by decide⟩).map (.fifoPop 2) ++
      (p.sN1 ⟨3, by decide⟩).map (.fifoPop 2) ++
      b.u1.map (.fifoPush 3) ++ b.u2.map (.fifoPush 3) ∧
    csOfPlan (pP0C b p) 3 =
      (p.sZ2 ⟨4, by decide⟩).map (.fifoPop 1) ++ [.evSet 0x200#24] ++
      b.dP.map (.fifoPush 1) ++ [.evWait 0x100#32, .evClr 0x100#24] := by
  intro b p
  have hqxML : b.qxM.length = 8 := natToWords32_length ..
  have hqyML : b.qyM.length = 8 := natToWords32_length ..
  have hdPL : b.dP.length = 8 := by
    change (mkDP inp).length = 8
    unfold mkDP
    split
    · decide
    · exact natToWords32_length ..
  have hu1L : b.u1.length = 8 := natToWords32_length ..
  have hu2L : b.u2.length = 8 := natToWords32_length ..
  have hOnL : ∀ i : Fin 8,
      ((c0BcProgSpec c0BcOncurve (c0OnBSlots b.qxM b.qyM)).2 i).length = 8 :=
    c0BcProgSpec_len _ _ (c0OnBSlots_len hqxML hqyML)
  obtain ⟨hs0L, hsDL, hsZ0L, hsZ1L, hsZ2L, hsB3L, hsN3L, hsB2L, hsN2L, hsB1L, hsN1L⟩ :=
    p0cSlots_all_len (qxM := b.qxM) (qyM := b.qyM) (dP := b.dP) hqxML hqyML hdPL hOnL
  let hst1 : C1HelperState :=
    { st0 with tblXQ := fun j => if j = ⟨0, by decide⟩ then b.qxM else st0.tblXQ j }
  let hst2 : C1HelperState :=
    { hst1 with
      ovl := fun j => if j = ⟨1, by decide⟩ then p.sZ0 ⟨3, by decide⟩
        else if j = ⟨0, by decide⟩ then p.sZ0 ⟨2, by decide⟩ else hst1.ovl j }
  let hst3 : C1HelperState :=
    { hst2 with
      ovl := fun j => if j = ⟨6, by decide⟩ then p.sZ1 ⟨5, by decide⟩
        else if j = ⟨3, by decide⟩ then p.sZ1 ⟨3, by decide⟩
        else if j = ⟨2, by decide⟩ then p.sZ1 ⟨2, by decide⟩ else hst2.ovl j }
  let hst4 : C1HelperState :=
    { hst3 with
      ovl := fun j => if j = ⟨7, by decide⟩ then p.sZ2 ⟨5, by decide⟩
        else if j = ⟨5, by decide⟩ then p.sZ2 ⟨3, by decide⟩
        else if j = ⟨4, by decide⟩ then p.sZ2 ⟨2, by decide⟩ else hst3.ovl j }
  let hst5 : C1HelperState :=
    { hst4 with tblXQ := fun j => if j = ⟨3, by decide⟩ then p.sN3 ⟨2,
      by decide⟩ else hst4.tblXQ j }
  let hst6 : C1HelperState :=
    { hst5 with tblXQ := fun j => if j = ⟨2, by decide⟩ then p.sN2 ⟨2,
      by decide⟩ else hst5.tblXQ j }
  obtain ⟨hDbluM, hDbluB, hDblu0, hDblu1, hDblu2, hDblu3⟩ :=
    pBc01_spec c0BcDblu p.s0 hs0L hst1
  obtain ⟨hZ0M, hZ0B, hZ00, hZ01, hZ02, hZ03⟩ :=
    pBc01_spec c0BcZaddu p.sD hsDL hst1
  obtain ⟨hZ1M, hZ1B, hZ10, hZ11, hZ12, hZ13⟩ :=
    pBc01_spec c0BcZaddu p.sZ0 hsZ0L hst2
  obtain ⟨hZ2M, hZ2B, hZ20, hZ21, hZ22, hZ23⟩ :=
    pBc01_spec c0BcZaddu p.sZ1 hsZ1L hst3
  obtain ⟨hN3M, hN3B, hN30, hN31, hN32, hN33⟩ :=
    pBc01_spec c0BcBwdNorm p.sB3 hsB3L hst4
  obtain ⟨hN2M, hN2B, hN20, hN21, hN22, hN23⟩ :=
    pBc01_spec c0BcBwdNorm p.sB2 hsB2L hst5
  obtain ⟨hN1M, hN1B, hN10, hN11, hN12, hN13⟩ :=
    pBc01_spec c0BcBwdNorm p.sB1 hsB1L hst6
  have hRPL : constRPWords.length = 8 := by decide
  have hInvL : constInv2PR3Words.length = 8 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cP0C_flatten_eq]
    unfold pP0C
    simp only [List.append_assoc]
    refine pms_append (pms_stXq01 _ hqxML) (pms_append (pms_send hqyML)
      (pms_append (pms_fetch01 _ _ hRPL) (pms_append hDbluM (pms_append hZ0M
      (pms_append (pms_stOvl01 _ (hsZ0L _)) (pms_append (pms_stOvl01 _ (hsZ0L _))
      (pms_append hZ1M (pms_append (pms_stOvl01 _ (hsZ1L _))
      (pms_append (pms_stOvl01 _ (hsZ1L _)) (pms_append (pms_stOvl01 _ (hsZ1L _))
      (pms_append hZ2M (pms_append (pms_stOvl01 _ (hsZ2L _))
      (pms_append (pms_stOvl01 _ (hsZ2L _)) (pms_append (pms_stOvl01 _ (hsZ2L _))
      (pms_append (pms_send (hsZ2L _)) (pms_append (pms_send (hsZ2L _))
      (pms_append (pms_evClr (by decide) (by decide)) (pms_append (pms_send hdPL)
      (pms_append (pms_evClr (by decide) (by decide)) (pms_append (pms_send hdPL)
      (pms_append (pms_fetch01 _ _ hInvL) (pms_append (pms_p0Mul01 (by simp [hdPL]) hInvL)
      (pms_append (pms_fetch01 _ _ (hsZ2L _)) (pms_append (pms_fetch01 _ _ (hsZ2L _))
      (pms_append hN3M (pms_append (pms_stXq01 _ (hsN3L _)) (pms_append (pms_send (hsN3L _))
      (pms_append (pms_fetch01 _ _ (hsZ2L _))
      (pms_append (pms_p0Mul01 (by rw [List.length_drop,
        show (p.sN3 _).length = 8 from hsN3L _]) (hsZ2L _))
      (pms_append (pms_fetch01 _ _ (hsZ1L _)) (pms_append (pms_fetch01 _ _ (hsZ1L _))
      (pms_append hN2M (pms_append (pms_stXq01 _ (hsN2L _)) (pms_append (pms_send (hsN2L _))
      (pms_append (pms_fetch01 _ _ (hsZ1L _))
      (pms_append (pms_p0Mul01 (by rw [List.length_drop,
        show (p.sN2 _).length = 8 from hsN2L _]) (hsZ1L _))
      (pms_append (pms_fetch01 _ _ (hsZ0L _)) (pms_append (pms_fetch01 _ _ (hsZ0L _))
      (pms_append hN1M (pms_append (pms_stXq01 _ (hsN1L _)) (pms_append (pms_send (hsN1L _))
      (pms_append (pms_send hu1L) (pms_append (pms_send hu2L)
      (pms_append (pms_send rfl) (pms_append (pms_send hu1L)
      (pms_append (pms_send hu2L) (pms_evClr (by decide) (by
        decide))))))))))))))))))))))))))))))))))))))))))))))))
  · unfold pP0C
    simp only [List.append_assoc]
    exact bal_append (bal_stXq01 _ _) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_fetch01 _ _ _) (bal_append hDbluB (bal_append hZ0B
      (bal_append (bal_stOvl01 _ _) (bal_append (bal_stOvl01 _ _)
      (bal_append hZ1B (bal_append (bal_stOvl01 _ _)
      (bal_append (bal_stOvl01 _ _) (bal_append (bal_stOvl01 _ _)
      (bal_append hZ2B (bal_append (bal_stOvl01 _ _)
      (bal_append (bal_stOvl01 _ _) (bal_append (bal_stOvl01 _ _)
      (bal_append (bal_send _ _ _ _) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_evClr 9) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_evClr 8) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_fetch01 _ _ _) (bal_append (bal_p0Mul01 _ _)
      (bal_append (bal_fetch01 _ _ _) (bal_append (bal_fetch01 _ _ _)
      (bal_append hN3B (bal_append (bal_stXq01 _ _) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_fetch01 _ _ _) (bal_append (bal_p0Mul01 _ _)
      (bal_append (bal_fetch01 _ _ _) (bal_append (bal_fetch01 _ _ _)
      (bal_append hN2B (bal_append (bal_stXq01 _ _) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_fetch01 _ _ _) (bal_append (bal_p0Mul01 _ _)
      (bal_append (bal_fetch01 _ _ _) (bal_append (bal_fetch01 _ _ _)
      (bal_append hN1B (bal_append (bal_stXq01 _ _) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_send _ _ _ _) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_send _ _ _ _) (bal_append (bal_send _ _ _ _)
      (bal_append (bal_send _ _ _ _) (bal_evClr 7)))))))))))))))))))))))))))))))))))))))))))))))
  · unfold pP0C c0Phase0COpsOf
    simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 0),
      cs_send (by decide : (3 : CoreId) ≠ 2), cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_fetch01_0, cs_p0Mul01_0, cs_stXq01_0, cs_stOvl01_0,
      hDblu0, hZ00, hZ10, hZ20, hN30, hN20, hN10]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c0WaitComm, List.append_assoc]
  · unfold pP0C c1P0COpsOfP c1P0COpsOf
    have hX0 : csOfPlan (pStXq01 0#32 b.qxM) 1 =
        (c1HelperStepSpec st0 (.stXq ⟨0, by decide⟩ b.qxM)).1 := by
      simpa using cs_stXq01_1 st0 ⟨0, by decide⟩ b.qxM
    have hX3 : csOfPlan (pStXq01 3#32 (p.sN3 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst4 (.stXq ⟨3, by decide⟩ (p.sN3 ⟨2, by decide⟩))).1 := by
      simpa using cs_stXq01_1 hst4 ⟨3, by decide⟩ (p.sN3 ⟨2, by decide⟩)
    have hX2 : csOfPlan (pStXq01 2#32 (p.sN2 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst5 (.stXq ⟨2, by decide⟩ (p.sN2 ⟨2, by decide⟩))).1 := by
      simpa using cs_stXq01_1 hst5 ⟨2, by decide⟩ (p.sN2 ⟨2, by decide⟩)
    have hX1 : csOfPlan (pStXq01 1#32 (p.sN1 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst6 (.stXq ⟨1, by decide⟩ (p.sN1 ⟨2, by decide⟩))).1 := by
      simpa using cs_stXq01_1 hst6 ⟨1, by decide⟩ (p.sN1 ⟨2, by decide⟩)
    have hFC1 : csOfPlan (pFetch01 4#32 1#32 constRPWords) 1 =
        (c1HelperStepSpec hst1 (.ldConst ⟨1, by decide⟩)).1 := by
      simpa [c1P0ConstWords] using cs_fetch01_1_const hst1 ⟨1, by decide⟩
    have hFC4 : csOfPlan (pFetch01 4#32 4#32 constInv2PR3Words) 1 =
        (c1HelperStepSpec hst4 (.ldConst ⟨4, by decide⟩)).1 := by
      simpa [c1P0ConstWords] using cs_fetch01_1_const hst4 ⟨4, by decide⟩
    have hO0 : csOfPlan (pStOvl01 0#32 (p.sZ0 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst1 (.stOvl ⟨0, by decide⟩ (p.sZ0 ⟨2, by decide⟩))).1 := by
      simpa using cs_stOvl01_1 hst1 ⟨0, by decide⟩ (p.sZ0 ⟨2, by decide⟩)
    have hO1 : csOfPlan (pStOvl01 1#32 (p.sZ0 ⟨3, by decide⟩)) 1 =
        (c1HelperStepSpec hst1 (.stOvl ⟨1, by decide⟩ (p.sZ0 ⟨3, by decide⟩))).1 := by
      simpa using cs_stOvl01_1 hst1 ⟨1, by decide⟩ (p.sZ0 ⟨3, by decide⟩)
    have hO2 : csOfPlan (pStOvl01 2#32 (p.sZ1 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst2 (.stOvl ⟨2, by decide⟩ (p.sZ1 ⟨2, by decide⟩))).1 := by
      simpa using cs_stOvl01_1 hst2 ⟨2, by decide⟩ (p.sZ1 ⟨2, by decide⟩)
    have hO3 : csOfPlan (pStOvl01 3#32 (p.sZ1 ⟨3, by decide⟩)) 1 =
        (c1HelperStepSpec hst2 (.stOvl ⟨3, by decide⟩ (p.sZ1 ⟨3, by decide⟩))).1 := by
      simpa using cs_stOvl01_1 hst2 ⟨3, by decide⟩ (p.sZ1 ⟨3, by decide⟩)
    have hO6 : csOfPlan (pStOvl01 6#32 (p.sZ1 ⟨5, by decide⟩)) 1 =
        (c1HelperStepSpec hst2 (.stOvl ⟨6, by decide⟩ (p.sZ1 ⟨5, by decide⟩))).1 := by
      simpa using cs_stOvl01_1 hst2 ⟨6, by decide⟩ (p.sZ1 ⟨5, by decide⟩)
    have hO4 : csOfPlan (pStOvl01 4#32 (p.sZ2 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst3 (.stOvl ⟨4, by decide⟩ (p.sZ2 ⟨2, by decide⟩))).1 := by
      simpa using cs_stOvl01_1 hst3 ⟨4, by decide⟩ (p.sZ2 ⟨2, by decide⟩)
    have hO5 : csOfPlan (pStOvl01 5#32 (p.sZ2 ⟨3, by decide⟩)) 1 =
        (c1HelperStepSpec hst3 (.stOvl ⟨5, by decide⟩ (p.sZ2 ⟨3, by decide⟩))).1 := by
      simpa using cs_stOvl01_1 hst3 ⟨5, by decide⟩ (p.sZ2 ⟨3, by decide⟩)
    have hO7 : csOfPlan (pStOvl01 7#32 (p.sZ2 ⟨5, by decide⟩)) 1 =
        (c1HelperStepSpec hst3 (.stOvl ⟨7, by decide⟩ (p.sZ2 ⟨5, by decide⟩))).1 := by
      simpa using cs_stOvl01_1 hst3 ⟨7, by decide⟩ (p.sZ2 ⟨5, by decide⟩)
    have hFO4 : csOfPlan (pFetch01 6#32 4#32 (p.sZ2 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst4 (.ldOvl ⟨4, by decide⟩)).1 := by
      simpa [hst4] using cs_fetch01_1_ovl hst4 ⟨4, by decide⟩
    have hFO5 : csOfPlan (pFetch01 6#32 5#32 (p.sZ2 ⟨3, by decide⟩)) 1 =
        (c1HelperStepSpec hst4 (.ldOvl ⟨5, by decide⟩)).1 := by
      simpa [hst4] using cs_fetch01_1_ovl hst4 ⟨5, by decide⟩
    have hFO7 : csOfPlan (pFetch01 6#32 7#32 (p.sZ2 ⟨5, by decide⟩)) 1 =
        (c1HelperStepSpec hst5 (.ldOvl ⟨7, by decide⟩)).1 := by
      simpa [hst5, hst4] using cs_fetch01_1_ovl hst5 ⟨7, by decide⟩
    have hFO2 : csOfPlan (pFetch01 6#32 2#32 (p.sZ1 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst5 (.ldOvl ⟨2, by decide⟩)).1 := by
      simpa [hst5, hst4, hst3] using cs_fetch01_1_ovl hst5 ⟨2, by decide⟩
    have hFO3 : csOfPlan (pFetch01 6#32 3#32 (p.sZ1 ⟨3, by decide⟩)) 1 =
        (c1HelperStepSpec hst5 (.ldOvl ⟨3, by decide⟩)).1 := by
      simpa [hst5, hst4, hst3] using cs_fetch01_1_ovl hst5 ⟨3, by decide⟩
    have hFO6 : csOfPlan (pFetch01 6#32 6#32 (p.sZ1 ⟨5, by decide⟩)) 1 =
        (c1HelperStepSpec hst6 (.ldOvl ⟨6, by decide⟩)).1 := by
      simpa [hst6, hst5, hst4, hst3] using cs_fetch01_1_ovl hst6 ⟨6, by decide⟩
    have hFO0 : csOfPlan (pFetch01 6#32 0#32 (p.sZ0 ⟨2, by decide⟩)) 1 =
        (c1HelperStepSpec hst6 (.ldOvl ⟨0, by decide⟩)).1 := by
      simpa [hst6, hst5, hst4, hst3, hst2] using cs_fetch01_1_ovl hst6 ⟨0, by decide⟩
    have hFO1 : csOfPlan (pFetch01 6#32 1#32 (p.sZ0 ⟨3, by decide⟩)) 1 =
        (c1HelperStepSpec hst6 (.ldOvl ⟨1, by decide⟩)).1 := by
      simpa [hst6, hst5, hst4, hst3, hst2] using cs_fetch01_1_ovl hst6 ⟨1, by decide⟩
    simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 0),
      cs_send (by decide : (3 : CoreId) ≠ 2), cs_send (by decide : (0 : CoreId) ≠ 1),
      hX0, hX3, hX2, hX1, hFC1, hFC4, hO0, hO1, hO2, hO3, hO6, hO4, hO5, hO7,
      hFO4, hFO5, hFO7, hFO2, hFO3, hFO6, hFO0, hFO1,
      cs_p0Mul01_1 hst4, hDblu1, hZ01, hZ11, hZ21, hN31, hN21, hN11]
    simp only [c1HelperOpsComm_append, c1HelperOpsComm, c1HelperStepSpec,
      c1HelperOpsComm_onlyMul_eq _ (c1OpsOfBcProg_only_mul _ _)]
    simp [hst1, hst2, hst3, hst4, hst5, hst6,
      pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      List.append_assoc]
  · unfold pP0C
    simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 0),
      cs_send (by decide : (3 : CoreId) ≠ 2), cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_fetch01_2, cs_p0Mul01_2, cs_stXq01_2, cs_stOvl01_2,
      hDblu2, hZ02, hZ12, hZ22, hN32, hN22, hN12]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]
  · unfold pP0C
    simp only [cs_append, cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 0),
      cs_send (by decide : (3 : CoreId) ≠ 2), cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_fetch01_3, cs_p0Mul01_3, cs_stXq01_3, cs_stOvl01_3,
      hDblu3, hZ03, hZ13, hZ23, hN33, hN23, hN13]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
