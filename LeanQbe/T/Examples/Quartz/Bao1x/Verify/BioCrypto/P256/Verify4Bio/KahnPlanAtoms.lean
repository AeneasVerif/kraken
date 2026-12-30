/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnPlanKit

/-!
# Phase-1 Atom Plans & Lockstep Shamir Plan Proof (`P256.Verify4Bio.KahnPlanAtoms`)

Constructs Phase-1 atom plans and Phase-2 plans, proves `PlanOk` and exact per-core projections
for every valid 40-word `inp : MegaInput`, and assembles `megaKahnSpec : MegaKahn4Spec`.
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

/-! ## 3. Phase-1 Atom Plans & Lockstep `megaShamirBuild` Induction -/

public section

noncomputable def atomKindOf : MegaStepAtom → AtomKind
  | .load .. => .load
  | .dbl .. => .dbl
  | .madd _ _ _ _ _ _ b =>
    if words32Nat b.s1.h = 0 then
      if words32Nat b.s1.rW = 0 then .maddDbl else .maddInf
    else .maddCont

noncomputable def pAtomLoad (entry : W32) (x2 y2 : L32) : Plan :=
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
  pSend 1 0 0 [cmd] ++ pSend 0 2 2 [cmd] ++ pSend 1 0 0 x2 ++
  pSend 0 2 2 x2 ++ pSend 2 0 3 y2 ++ pSend 2 0 3 constRPWords

noncomputable def pDblBody (x1 z1 : L32) (b : MegaDblBundle) : Plan :=
  pMul01 (z1.drop 3) z1 ++
  pSend 0 1 0 b.zsq ++ pEvClr 7 ++ pSend 0 1 0 b.a1 ++ pEvClr 7 ++
  pSend 1 0 0 (b.dFull.take 3) ++ pSend 1 0 0 (slaveProdWords (b.dFull.drop 3) b.a1) ++ pEvClr 6 ++
  pSend 2 3 1 b.d0 ++ pMulNodisp23 (b.d0.drop 3) b.d0 ++
  pMul23 (b.d1.drop 3) x1 ++
  pSend 2 0 3 b.d2 ++ pSend 0 1 0 b.a ++ pEvClr 7 ++
  pSend 1 0 0 (slaveProdWords (b.a.drop 3) b.a) ++ pSend 2 1 3 b.d3 ++
  pEvClr 6 ++ pSend 0 1 0 b.a2sq ++
  pMul23 (b.d1.drop 3) b.d1 ++
  pPushOnly 2 3 b.y0 ++ pSend 2 3 1 (z1.drop 3) ++ pMulNodisp23 (z1.drop 3) b.d0 ++
  pSend 0 2 2 b.x3 ++ pEvClr 7 ++ pSend 1 0 0 (b.dxFull.take 3) ++
  pSend 1 0 0 (slaveProdWords (b.dxFull.drop 3) b.a) ++
  pPopOnly 1 3 b.y0 ++ pSend 1 0 0 b.y0h ++ pEvClr 6 ++
  pSend 0 1 0 b.x3 ++ pSend 2 0 3 b.z3 ++ pSend 0 2 2 b.y3 ++ pEvClr 7

noncomputable def pAtomDbl (x1 z1 : L32) (b : MegaDblBundle) : Plan :=
  pSend 1 0 0 [1#32] ++ pSend 0 2 2 [1#32] ++ pSend 2 3 1 [1#32] ++ pEvClr 6 ++
  pDblBody x1 z1 b

noncomputable def pMaddPre (b : MegaMaddBundle) : Plan :=
  pSend 1 0 0 [b.cmd] ++ pSend 0 2 2 [b.cmd] ++ pSend 2 3 1 [2#32] ++ pEvClr 6 ++
  pMul01 (b.z1.drop 3) b.z1 ++
  pSend 0 2 2 b.s1.z1z1 ++ pSend 0 1 0 b.s1.z1z1 ++ pEvClr 7 ++
  pSend 1 0 0 (b.x2.take 3) ++ pSend 1 0 0 (slaveProdWords (b.x2.drop 3) b.s1.z1z1) ++ pEvClr 6 ++
  pMul23 (b.z1.drop 3) b.s1.z1z1 ++
  pMul01 (b.s1.h.drop 3) b.s1.h ++
  pMul23 (b.s1.z13.drop 3) b.y2 ++
  pSend 2 0 3 b.s1.rW

noncomputable def pAtomMaddCont (b : MegaMaddBundle) : Plan :=
  pMaddPre b ++
  pSend 0 1 0 [0#32] ++ pSend 0 2 2 [0#32] ++ pSend 2 3 1 [0#32] ++
  pSend 0 2 2 b.s1.h ++ pSend 0 2 2 b.s1.hh ++
  pMul01 (b.x1.drop 3) b.s1.hh ++
  pMul23 (b.s1.h.drop 3) b.s1.hh ++
  pSend 0 1 0 (b.s1.rW.drop 3) ++ pSend 0 1 0 b.s1.rW ++ pEvClr 7 ++
  pSend 1 0 0 (slaveProdWords (b.s1.rW.drop 3) b.s1.rW) ++
  pSend 2 1 3 b.s2.hhh ++ pSend 1 0 0 b.s2.hhh ++ pEvClr 6 ++
  pMul23 (b.y1.drop 3) b.s2.hhh ++
  pPushOnly 2 3 b.s2.t2 ++
  pMul23 (b.s1.h.drop 3) b.z1 ++
  pSend 0 2 2 b.s2.x3 ++ pSend 0 1 0 (b.s1.rW.drop 3) ++ pSend 0 1 0 b.dv ++ pEvClr 7 ++
  pSend 1 0 0 (slaveProdWords (b.s1.rW.drop 3) b.dv) ++
  pPopOnly 1 3 b.s2.t2 ++ pSend 1 0 0 b.s2.t2 ++ pEvClr 6 ++
  pSend 0 1 0 b.s2.x3 ++ pSend 2 0 3 b.z3 ++ pSend 0 2 2 b.y3 ++ pEvClr 7

noncomputable def pAtomMaddDbl (b : MegaMaddBundle) : Plan :=
  pMaddPre b ++
  pSend 0 1 0 [1#32] ++ pSend 0 2 2 [1#32] ++ pSend 2 3 1 [1#32] ++
  pDblBody b.x1 b.z1 b.dblB

noncomputable def pAtomMaddInf (b : MegaMaddBundle) : Plan :=
  pMaddPre b ++
  pSend 0 1 0 [2#32] ++ pSend 0 2 2 [2#32] ++ pSend 2 3 1 [2#32] ++ pEvClr 7

noncomputable def pOfAtom : MegaStepAtom → Plan
  | .load entry x2 y2 => pAtomLoad entry x2 y2
  | .dbl x1 _ z1 b => pAtomDbl x1 z1 b
  | .madd _ _ _ _ _ _ b =>
    if words32Nat b.s1.h = 0 then
      if words32Nat b.s1.rW = 0 then pAtomMaddDbl b else pAtomMaddInf b
    else pAtomMaddCont b

noncomputable def pOfAtoms : List MegaStepAtom → Plan
  | [] => []
  | a :: rest => pOfAtom a ++ pOfAtoms rest

end

private theorem pOfAtoms_append (a b : List MegaStepAtom) :
    pOfAtoms (a ++ b) = pOfAtoms a ++ pOfAtoms b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [pOfAtoms, ih, List.append_assoc]

private theorem sPlanOfAtomKinds_append (a b : List AtomKind) :
    sPlanOfAtomKinds (a ++ b) = sPlanOfAtomKinds a ++ sPlanOfAtomKinds b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [sPlanOfAtomKinds, ih, List.append_assoc]

private theorem cDblBody_flatten_eq :
    cDblBody.flatten =
      sMul01 ++ sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 0 1 0 8 ++ sEvClr 7 ++
      sSend 1 0 0 3 ++ sSend 1 0 0 13 ++ sEvClr 6 ++
      sSend 2 3 1 8 ++ sMulNodisp23 ++ sMul23 ++
      sSend 2 0 3 8 ++ sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 1 0 0 13 ++ sSend 2 1 3 8 ++
      sEvClr 6 ++ sSend 0 1 0 8 ++ sMul23 ++
      sPushOnly 2 3 8 ++ sSend 2 3 1 5 ++ sMulNodisp23 ++
      sSend 0 2 2 8 ++ sEvClr 7 ++ sSend 1 0 0 3 ++ sSend 1 0 0 13 ++
      sPopOnly 1 3 8 ++ sSend 1 0 0 8 ++ sEvClr 6 ++
      sSend 0 1 0 8 ++ sSend 2 0 3 8 ++ sSend 0 2 2 8 ++ sEvClr 7 := by
  unfold cDblBody
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem cMaddPre_flatten_eq :
    cMaddPre.flatten =
      sSend 1 0 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1 ++ sEvClr 6 ++
      sMul01 ++ sSend 0 2 2 8 ++ sSend 0 1 0 8 ++ sEvClr 7 ++
      sSend 1 0 0 3 ++ sSend 1 0 0 13 ++ sEvClr 6 ++
      sMul23 ++ sMul01 ++ sMul23 ++ sSend 2 0 3 8 := by
  unfold cMaddPre
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem cAtomMaddCont_flatten_eq :
    sAtomMaddCont =
      cMaddPre.flatten ++
      sSend 0 1 0 1 ++ sSend 0 2 2 1 ++ sSend 2 3 1 1 ++ sSend 0 2 2 8 ++ sSend 0 2 2 8 ++
      sMul01 ++ sMul23 ++
      sSend 0 1 0 5 ++ sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 1 0 0 13 ++
      sSend 2 1 3 8 ++ sSend 1 0 0 8 ++ sEvClr 6 ++
      sMul23 ++ sPushOnly 2 3 8 ++ sMul23 ++
      sSend 0 2 2 8 ++ sSend 0 1 0 5 ++ sSend 0 1 0 8 ++ sEvClr 7 ++ sSend 1 0 0 13 ++
      sPopOnly 1 3 8 ++ sSend 1 0 0 8 ++ sEvClr 6 ++
      sSend 0 1 0 8 ++ sSend 2 0 3 8 ++ sSend 0 2 2 8 ++ sEvClr 7 := by
  unfold sAtomMaddCont cAtomMaddCont
  rw [List.flatten_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private theorem pDblBody_spec {x1 y1 z1 : L32} (hx : x1.length = 8) (hz : z1.length = 8) :
    let b := mkMegaDbl x1 y1 z1
    PlanMatchesShape (pDblBody x1 z1 b) cDblBody.flatten ∧
    BalPlan (pDblBody x1 z1 b) ∧
    csOfPlan (pDblBody x1 z1 b) 0 = (c0DblBodySpec x1 y1 z1 b.toC0).1 ∧
    csOfPlan (pDblBody x1 z1 b) 1 =
      c1DblBodyComm x1 (z1.drop 3) z1 b.zsq b.a1 b.a b.d3 b.a2sq b.y0 b.x3 ∧
    csOfPlan (pDblBody x1 z1 b) 2 = (c2DblBodySpec x1 y1 z1 b.x3 b.y3).1 ∧
    csOfPlan (pDblBody x1 z1 b) 3 = c3DblBodyComm b.d0 b.d1 x1 (z1.drop 3) := by
  intro b
  have h1 : b.zsq.length = 8 := natToWords32_length ..
  have h2 : b.dFull.length = 8 := natToWords32_length ..
  have h3 : b.a1.length = 8 := natToWords32_length ..
  have h4 : b.a.length = 8 := natToWords32_length ..
  have h5 : b.a2sq.length = 8 := natToWords32_length ..
  have h6 : b.d0.length = 8 := natToWords32_length ..
  have h7 : b.d1.length = 8 := natToWords32_length ..
  have h8 : b.d2.length = 8 := natToWords32_length ..
  have h9 : b.d3.length = 8 := natToWords32_length ..
  have h10 : b.y0.length = 8 := natToWords32_length ..
  have h11 : b.y0h.length = 8 := natToWords32_length ..
  have h12 : b.x3.length = 8 := natToWords32_length ..
  have h13 : b.dxFull.length = 8 := natToWords32_length ..
  have h14 : b.y3.length = 8 := natToWords32_length ..
  have h15 : b.z3.length = 8 := natToWords32_length ..
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cDblBody_flatten_eq]
    unfold pDblBody
    simp only [List.append_assoc]
    exact pms_append (pms_mul01 (by simp [hz]) hz)
      (pms_append (pms_send h1) (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send h3) (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send (by simp [h2]))
      (pms_append (pms_send (slaveProdWords_length ..))
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send h6) (pms_append (pms_mulNodisp23 ..)
      (pms_append (pms_mul23 (by simp [h7]) hx)
      (pms_append (pms_send h8) (pms_append (pms_send h4)
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send (slaveProdWords_length ..)) (pms_append (pms_send h9)
      (pms_append (pms_evClr (by decide) (by decide)) (pms_append (pms_send h5)
      (pms_append (pms_mul23 (by simp [h7]) h7)
      (pms_append (pms_pushOnly h10) (pms_append (pms_send (by simp [hz]))
      (pms_append (pms_mulNodisp23 ..) (pms_append (pms_send h12)
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send (by simp [h13]))
      (pms_append (pms_send (slaveProdWords_length ..))
      (pms_append (pms_popOnly h10) (pms_append (pms_send h11)
      (pms_append (pms_evClr (by decide) (by decide)) (pms_append (pms_send h12)
      (pms_append (pms_send h15) (pms_append (pms_send h14)
      (pms_evClr (by decide) (by decide)))))))))))))))))))))))))))))))))
  · unfold pDblBody
    have hmidB : BalPlan
        (pSend 2 3 1 (z1.drop 3) ++ pMulNodisp23 (z1.drop 3) b.d0 ++
         pSend 0 2 2 b.x3 ++ pEvClr 7 ++ pSend 1 0 0 (b.dxFull.take 3) ++
         pSend 1 0 0 (slaveProdWords (b.dxFull.drop 3) b.a)) :=
      bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_send _ _ _ _) (bal_mulNodisp23 _ _)) (bal_send _ _ _ _)) (bal_evClr _))
        (bal_send _ _ _ _)) (bal_send _ _ _ _)
    have hmidNo3 : planPushVals
        (pSend 2 3 1 (z1.drop 3) ++ pMulNodisp23 (z1.drop 3) b.d0 ++
         pSend 0 2 2 b.x3 ++ pEvClr 7 ++ pSend 1 0 0 (b.dxFull.take 3) ++
         pSend 1 0 0 (slaveProdWords (b.dxFull.drop 3) b.a)) 3 = [] := by
      simp [pMulNodisp23, ppush_append, ppush_send, ppush_evClr]
    have hwrap := bal_push_mid_pop (src := 2) (dst := 1) (f := 3) (ws := b.y0) hmidB hmidNo3
    have hpre : BalPlan
        (pMul01 (z1.drop 3) z1 ++ pSend 0 1 0 b.zsq ++ pEvClr 7 ++ pSend 0 1 0 b.a1 ++ pEvClr 7 ++
         pSend 1 0 0 (b.dFull.take 3) ++ pSend 1 0 0 (slaveProdWords (b.dFull.drop 3) b.a1) ++
         pEvClr 6 ++ pSend 2 3 1 b.d0 ++ pMulNodisp23 (b.d0.drop 3) b.d0 ++
         pMul23 (b.d1.drop 3) x1 ++ pSend 2 0 3 b.d2 ++ pSend 0 1 0 b.a ++ pEvClr 7 ++
         pSend 1 0 0 (slaveProdWords (b.a.drop 3) b.a) ++ pSend 2 1 3 b.d3 ++
         pEvClr 6 ++ pSend 0 1 0 b.a2sq ++ pMul23 (b.d1.drop 3) b.d1) :=
      bal_append (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_append (bal_append (bal_append (bal_append
          (bal_mul01 _ _) (bal_send _ _ _ _)) (bal_evClr _)) (bal_send _ _ _ _)) (bal_evClr _))
          (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr _)) (bal_send _ _ _ _))
          (bal_mulNodisp23 _ _)) (bal_mul23 _ _)) (bal_send _ _ _ _)) (bal_send _ _ _ _))
          (bal_evClr _)) (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr _))
          (bal_send _ _ _ _)) (bal_mul23 _ _)
    have hpost : BalPlan
        (pSend 1 0 0 b.y0h ++ pEvClr 6 ++ pSend 0 1 0 b.x3 ++ pSend 2 0 3 b.z3 ++
         pSend 0 2 2 b.y3 ++ pEvClr 7) :=
      bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_send _ _ _ _) (bal_evClr _)) (bal_send _ _ _ _)) (bal_send _ _ _ _))
        (bal_send _ _ _ _)) (bal_evClr _)
    simpa [List.append_assoc] using bal_append (bal_append hpre hwrap) hpost
  · unfold pDblBody c0DblBodySpec MegaDblBundle.toC0
    simp only [cs_append, cs_mul01_0, cs_mul23_0, cs_mulNodisp23_0,
      cs_pushOnly, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (2 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 1),
      cs_send (by decide : (0 : CoreId) ≠ 2)]
    simp [b, mkMegaDbl, pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c0WaitComm, c0NodispComm, c0NodispSubfifoComm, c0DblTailComm, List.append_assoc]
  · unfold pDblBody c1DblBodyComm c1DblBodyCommCore
    simp only [cs_append, cs_mul01_1, cs_mul23_1, cs_mulNodisp23_1,
      cs_pushOnly, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (2 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 1),
      cs_send (by decide : (0 : CoreId) ≠ 2)]
    simp [b, mkMegaDbl, pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c1WaitComm, c1WaitPopAckComm, List.append_assoc]
  · unfold pDblBody c2DblBodySpec
    simp only [cs_append, cs_mul01_2, cs_mul23_2, cs_mulNodisp23_2,
      cs_pushOnly, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (2 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 1),
      cs_send (by decide : (0 : CoreId) ≠ 2)]
    simp [b, mkMegaDbl, pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      List.append_assoc]
  · unfold pDblBody c3DblBodyComm
    simp only [cs_append, cs_mul01_3, cs_mul23_3, cs_mulNodisp23_3,
      cs_pushOnly, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (2 : CoreId) ≠ 0), cs_send (by decide : (2 : CoreId) ≠ 1),
      cs_send (by decide : (0 : CoreId) ≠ 2)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]

private theorem pAtomDbl_spec {x1 y1 z1 : L32} (hx : x1.length = 8) (hz : z1.length = 8) :
    let b := mkMegaDbl x1 y1 z1
    PlanMatchesShape (pAtomDbl x1 z1 b) sAtomDbl ∧
    BalPlan (pAtomDbl x1 z1 b) ∧
    csOfPlan (pAtomDbl x1 z1 b) 0 =
      [.fifoPop 0 1#32, .fifoPush 2 1#32, .evSet 0x40#24] ++ (c0DblBodySpec x1 y1 z1 b.toC0).1 ∧
    csOfPlan (pAtomDbl x1 z1 b) 1 = c1DblStepComm x1 (b.toC1 z1) ∧
    csOfPlan (pAtomDbl x1 z1 b) 2 =
      [.fifoPop 2 1#32, .fifoPush 1 1#32] ++ (c2DblBodySpec x1 y1 z1 b.x3 b.y3).1 ∧
    csOfPlan (pAtomDbl x1 z1 b) 3 =
      [.fifoPop 1 1#32] ++ c3DblBodyComm b.d0 b.d1 x1 (z1.drop 3) := by
  intro b
  obtain ⟨hM, hB, h0, h1, h2, h3⟩ := pDblBody_spec (y1 := y1) hx hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pAtomDbl sAtomDbl cAtomDbl
    rw [List.flatten_append]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    exact pms_append (pms_send rfl) (pms_append (pms_send rfl)
      (pms_append (pms_send rfl) (pms_append (pms_evClr (by decide) (by decide)) hM)))
  · unfold pAtomDbl
    exact bal_append (bal_append (bal_append (bal_append (bal_send _ _ _ _) (bal_send _ _ _ _))
      (bal_send _ _ _ _)) (bal_evClr 6)) hB
  · dsimp only [b]
    unfold pAtomDbl
    simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3), h0]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]
  · dsimp only [b]
    unfold pAtomDbl c1DblStepComm MegaDblBundle.toC1
    simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3), h1]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, c1WaitComm]
  · dsimp only [b]
    unfold pAtomDbl
    simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3), h2]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]
  · dsimp only [b]
    unfold pAtomDbl
    simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3), h3]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

private theorem pMaddPre_spec {entry : W32} {x2 y2 x1 y1 z1 : L32}
    (hx2 : x2.length = 8) (hy2 : y2.length = 8) (hz1 : z1.length = 8) :
    let b := mkMegaMadd entry x2 y2 x1 y1 z1
    PlanMatchesShape (pMaddPre b) cMaddPre.flatten ∧
    BalPlan (pMaddPre b) ∧
    csOfPlan (pMaddPre b) 0 =
      [.fifoPop 0 b.cmd, .fifoPush 2 b.cmd, .evSet 0x40#24] ++
      c0MulMasterComm z1 z1 ++ b.s1.z1z1.map (.fifoPush 2) ++ b.s1.z1z1.map (.fifoPush 0) ++
      c0WaitComm ++ (x2.take 3).map (.fifoPop 0) ++ c0NodispComm x2 b.s1.z1z1 ++
      c0MulMasterComm b.s1.h b.s1.h ++ b.s1.rW.map (.fifoPop 3) ∧
    csOfPlan (pMaddPre b) 1 =
      [.fifoPush 0 b.cmd] ++ c1WaitComm ++
      c1SlaveMulComm (z1.drop 3) z1 ++ c1WaitPopAckComm b.s1.z1z1 ++
      (x2.take 3).map (.fifoPush 0) ++
      (slaveProdWords (x2.drop 3) b.s1.z1z1).map (.fifoPush 0) ++
      c1WaitComm ++ c1SlaveMulComm (b.s1.h.drop 3) b.s1.h ++ c1WaitComm ∧
    csOfPlan (pMaddPre b) 2 =
      [.fifoPop 2 b.cmd, .fifoPush 1 2#32] ++ b.s1.z1z1.map (.fifoPop 2) ++
      c2MulComm z1 b.s1.z1z1 ++ c2MulComm b.s1.z13 y2 ++ b.s1.rW.map (.fifoPush 3) ∧
    csOfPlan (pMaddPre b) 3 =
      [.fifoPop 1 2#32] ++ c3MulDrainComm (z1.drop 3) b.s1.z1z1 ++
      c3MulDrainComm (b.s1.z13.drop 3) y2 := by
  intro b
  have hz1z1L : b.s1.z1z1.length = 8 := natToWords32_length ..
  have hz13L : b.s1.z13.length = 8 := natToWords32_length ..
  have hhL : b.s1.h.length = 8 := natToWords32_length ..
  have hrL : b.s1.rW.length = 8 := natToWords32_length ..
  have hbZ1 : b.z1 = z1 := rfl
  have hbX2 : b.x2 = x2 := rfl
  have hbY2 : b.y2 = y2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cMaddPre_flatten_eq]
    unfold pMaddPre
    simp only [List.append_assoc, hbZ1, hbX2, hbY2]
    exact pms_append (pms_send rfl) (pms_append (pms_send rfl) (pms_append (pms_send rfl)
      (pms_append (pms_evClr (by decide) (by decide)) (pms_append (pms_mul01 (by simp [hz1]) hz1)
      (pms_append (pms_send hz1z1L) (pms_append (pms_send hz1z1L)
      (pms_append (pms_evClr (by decide) (by decide)) (pms_append (pms_send (by simp [hx2]))
      (pms_append (pms_send (slaveProdWords_length ..))
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_mul23 (by simp [hz1]) hz1z1L)
      (pms_append (pms_mul01 (by simp [hhL]) hhL)
      (pms_append (pms_mul23 (by simp [hz13L]) hy2) (pms_send hrL))))))))))))))
  · unfold pMaddPre
    exact bal_append (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append
      (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_send _ _ _ _) (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr _))
        (bal_mul01 _ _)) (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr _))
        (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr _)) (bal_mul23 _ _))
        (bal_mul01 _ _)) (bal_mul23 _ _)) (bal_send _ _ _ _)
  · unfold pMaddPre
    simp only [hbZ1, hbX2, hbY2, cs_append, cs_mul01_0, cs_mul23_0,
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c0WaitComm, c0NodispComm, List.append_assoc]
  · unfold pMaddPre
    simp only [hbZ1, hbX2, hbY2, cs_append, cs_mul01_1, cs_mul23_1,
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c1WaitComm, c1WaitPopAckComm, List.append_assoc]
  · unfold pMaddPre
    simp only [hbZ1, hbX2, hbY2, cs_append, cs_mul01_2, cs_mul23_2,
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]
  · unfold pMaddPre
    simp only [hbZ1, hbX2, hbY2, cs_append, cs_mul01_3, cs_mul23_3,
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]

private theorem c2LoadYWords_cmdM_eq_cmdL (tblYQ : Fin 4 → L32) (entry : W32)
    (hL : ((((entry &&& 0x3f#32) <<< 2 ||| 3#32).ushiftRight 2) &&& 31#32).toNat < 20)
    (hM : ((((entry &&& 0x3f#32) <<< 2 ||| 2#32).ushiftRight 2) &&& 31#32).toNat < 20) :
    c2LoadYWords tblYQ (((entry &&& 0x3f#32) <<< 2) ||| 2#32) hM =
    c2LoadYWords tblYQ (((entry &&& 0x3f#32) <<< 2) ||| 3#32) hL := by
  have hsh : ∀ k : Nat, 2 ≤ k →
      (((entry &&& 0x3f#32) <<< 2) ||| 2#32).ushiftRight k =
      (((entry &&& 0x3f#32) <<< 2) ||| 3#32).ushiftRight k := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
    have hpow : 4 ≤ 2 ^ (i + k) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have h2 : (2#32 : W32).getLsbD (i + k) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 32)]
      exact Nat.testBit_lt_two_pow (by omega)
    have h3 : (3#32 : W32).getLsbD (i + k) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 32)]
      exact Nat.testBit_lt_two_pow (by omega)
    rw [Nat.add_comm k i, h2, h3]
  unfold c2LoadYWords
  simp only [hsh 2 (by decide), hsh 7 (by decide)]

private theorem c2P1StepSpec_congr (tblYQ : Fin 4 → L32) (x1 y1 z1 : L32)
    {c₁ c₂ : C2P1Cmd} (h : c₁ = c₂) (hv₁ : c₁.valid) (hv₂ : c₂.valid) :
    c2P1StepSpec tblYQ x1 y1 z1 c₁ hv₁ = c2P1StepSpec tblYQ x1 y1 z1 c₂ hv₂ := by
  subst h
  rfl

public theorem c2P1LoopComm_congr (tblYQ : Fin 4 → L32) (x1 y1 z1 : L32)
    {cs₁ cs₂ : List C2P1Cmd} (h : cs₁ = cs₂)
    (hv₁ : ∀ c ∈ cs₁, c.valid) (hv₂ : ∀ c ∈ cs₂, c.valid) :
    c2P1LoopComm tblYQ x1 y1 z1 cs₁ hv₁ = c2P1LoopComm tblYQ x1 y1 z1 cs₂ hv₂ := by
  subst h
  rfl

private theorem c2P1StepSpec_dbl (tblYQ : Fin 4 → L32) (x1 y1 z1 x3 y3 : L32)
    (hv : (C2P1Cmd.dbl x3 y3).valid) :
    c2P1StepSpec tblYQ x1 y1 z1 (.dbl x3 y3) hv =
      ([.fifoPop 2 1#32, .fifoPush 1 1#32] ++ (c2DblBodySpec x1 y1 z1 x3 y3).1,
        x3, y3, (c2DblBodySpec x1 y1 z1 x3 y3).2) := rfl

private theorem c2P1LoopComm_cons (tblYQ : Fin 4 → L32) (x1 y1 z1 : L32)
    (c : C2P1Cmd) (cs : List C2P1Cmd) (hv : ∀ x ∈ c :: cs, x.valid) :
    let s := c2P1StepSpec tblYQ x1 y1 z1 c (hv c List.mem_cons_self)
    c2P1LoopComm tblYQ x1 y1 z1 (c :: cs) hv =
      s.1 ++ c2P1LoopComm tblYQ s.2.1 s.2.2.1 s.2.2.2 cs
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)) := rfl

private theorem c0MaddBodySpec_of_eq (x1 y1 z1 : L32) (isInf : Bool) (m : C0MaddData)
    (z1z1 u2 h hh : L32)
    (hz1z1 : z1z1 = natToWords32 8 (montMul (words32Nat z1) (words32Nat z1)))
    (hu2 : u2 = natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat z1z1)))
    (hhE : h = natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1)))
    (hhhE : hh = natToWords32 8 (montMul (words32Nat h) (words32Nat h))) :
    let preOps :=
      c0MulMasterComm z1 z1 ++ z1z1.map (.fifoPush 2) ++ z1z1.map (.fifoPush 0) ++
      c0WaitComm ++ (m.x2Full.take 3).map (.fifoPop 0) ++ c0NodispComm m.x2Full z1z1 ++
      c0MulMasterComm h h ++ m.rW.map (.fifoPop 3)
    (words32Nat h = 0 → words32Nat m.rW = 0 →
      let dRes := c0DblBodySpec x1 y1 z1 m.dblData
      c0MaddBodySpec x1 y1 z1 isInf m =
        (preOps ++ [.fifoPush 0 1#32, .fifoPush 2 1#32] ++ dRes.1,
         dRes.2.1, dRes.2.2.1, dRes.2.2.2, isInf)) ∧
    (words32Nat h = 0 → words32Nat m.rW ≠ 0 →
      c0MaddBodySpec x1 y1 z1 isInf m =
        (preOps ++ [.fifoPush 0 2#32, .fifoPush 2 2#32] ++ c0WaitComm, x1, y1, z1, true)) ∧
    (words32Nat h ≠ 0 →
      ∀ v x3a x3b x3 dv y3 : L32,
        v = natToWords32 8 (montMul (words32Nat x1) (words32Nat hh)) →
        x3a = natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat m.rW))
          (words32Nat m.hhh)) →
        x3b = natToWords32 8 (fpSub (words32Nat x3a) (words32Nat v)) →
        x3 = natToWords32 8 (fpSub (words32Nat x3b) (words32Nat v)) →
        dv = natToWords32 8 (fpSub (words32Nat v) (words32Nat x3)) →
        y3 = natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat dv))
          (words32Nat m.t2)) →
        c0MaddBodySpec x1 y1 z1 isInf m =
          (preOps ++
            ([.fifoPush 0 0#32, .fifoPush 2 0#32] ++
             h.map (.fifoPush 2) ++ hh.map (.fifoPush 2) ++
             c0MulMasterComm x1 hh ++ c0DispSubfifoComm m.rW m.rW m.hhh ++
             x3.map (.fifoPush 2) ++ c0DispSubfifoComm m.rW dv m.t2 ++
             c0DblTailComm x3 y3 m.z3),
           x3, y3, m.z3, isInf)) := by
  subst hz1z1 hu2 hhE hhhE
  refine ⟨fun hh0 hr0 => ?_, fun hh0 hr0 => ?_,
    fun hh0 v x3a x3b x3 dv y3 hv hx3a hx3b hx3 hdv hy3 => ?_⟩
  · unfold c0MaddBodySpec
    simp only [hh0, hr0, ↓reduceIte]
  · unfold c0MaddBodySpec
    simp only [hh0, hr0, ↓reduceIte]
  · subst hv hx3a hx3b hx3 hdv hy3
    unfold c0MaddBodySpec
    simp only [hh0, ↓reduceIte]

private theorem c0MaddBodySpec_of_bundle {entry : W32} {x2 y2 x1 y1 z1 : L32}
    (b : MegaMaddBundle) (hbEq : b = mkMegaMadd entry x2 y2 x1 y1 z1) (isInf : Bool) :
    let preOps :=
      c0MulMasterComm z1 z1 ++ b.s1.z1z1.map (.fifoPush 2) ++ b.s1.z1z1.map (.fifoPush 0) ++
      c0WaitComm ++ (x2.take 3).map (.fifoPop 0) ++ c0NodispComm x2 b.s1.z1z1 ++
      c0MulMasterComm b.s1.h b.s1.h ++ b.s1.rW.map (.fifoPop 3)
    (words32Nat b.s1.h = 0 → words32Nat b.s1.rW = 0 →
      c0MaddBodySpec x1 y1 z1 isInf b.toC0 =
        (preOps ++ [.fifoPush 0 1#32, .fifoPush 2 1#32] ++
          (c0DblBodySpec x1 y1 z1 b.dblB.toC0).1,
         b.dblB.x3, b.dblB.y3, b.dblB.z3, isInf)) ∧
    (words32Nat b.s1.h = 0 → words32Nat b.s1.rW ≠ 0 →
      c0MaddBodySpec x1 y1 z1 isInf b.toC0 =
        (preOps ++ [.fifoPush 0 2#32, .fifoPush 2 2#32] ++ c0WaitComm, x1, y1, z1, true)) ∧
    (words32Nat b.s1.h ≠ 0 →
      c0MaddBodySpec x1 y1 z1 isInf b.toC0 =
        (preOps ++
          ([.fifoPush 0 0#32, .fifoPush 2 0#32] ++
           b.s1.h.map (.fifoPush 2) ++ b.s1.hh.map (.fifoPush 2) ++
           c0MulMasterComm x1 b.s1.hh ++ c0DispSubfifoComm b.s1.rW b.s1.rW b.s2.hhh ++
           b.s2.x3.map (.fifoPush 2) ++ c0DispSubfifoComm b.s1.rW b.dv b.s2.t2 ++
           c0DblTailComm b.s2.x3 b.y3 b.z3),
         b.s2.x3, b.y3, b.z3, isInf)) := by
  have hbX2 : b.toC0.x2Full = x2 := by
    rw [hbEq]
    rfl
  have hbRW : b.toC0.rW = b.s1.rW := rfl
  have hbHHH : b.toC0.hhh = b.s2.hhh := rfl
  have hbT2 : b.toC0.t2 = b.s2.t2 := rfl
  have hbZ3 : b.toC0.z3 = b.z3 := rfl
  have hbDbl : b.toC0.dblData = b.dblB.toC0 := rfl
  have hS1 : b.s1 = mkMaddS1 x2 y2 x1 y1 z1 := by
    rw [hbEq]
    rfl
  have hS2 : b.s2 = mkMaddS2 x1 y1 b.s1 := by
    rw [hbEq]
    rfl
  have hSpec := c0MaddBodySpec_of_eq x1 y1 z1 isInf b.toC0 b.s1.z1z1 b.s1.u2 b.s1.h b.s1.hh
    (hS1 ▸ rfl)
    (by
      rw [hS1, hbX2]
      rfl)
    (hS1 ▸ rfl) (hS1 ▸ rfl)
  rw [hbX2, hbRW, hbHHH, hbT2, hbZ3] at hSpec
  refine ⟨fun hh0 hr0 => ?_, fun hh0 hr0 => ?_, fun hh0 => ?_⟩
  · have h := hSpec.1 hh0 hr0
    have hd : (c0DblBodySpec x1 y1 z1 b.dblB.toC0).2 = (b.dblB.x3, b.dblB.y3, b.dblB.z3) := by
      rw [hbEq]
      rfl
    simpa [hbDbl, hd] using h
  · exact hSpec.2.1 hh0 hr0
  · exact hSpec.2.2 hh0 b.s2.v b.s2.x3a b.s2.x3b b.s2.x3 b.dv b.y3
      (hS2 ▸ rfl) (hS2 ▸ rfl) (hS2 ▸ rfl)
      (hS2 ▸ rfl) (hbEq ▸ rfl) (hbEq ▸ rfl)

private theorem c0MaddBodySpec_snd_of_bundle {entry : W32} {x2 y2 x1 y1 z1 : L32}
    (b : MegaMaddBundle) (hbEq : b = mkMegaMadd entry x2 y2 x1 y1 z1) :
    (c0MaddBodySpec x1 y1 z1 false b.toC0).2 = (b.outX, b.outY, b.outZ, b.outInf) := by
  have hSpec := c0MaddBodySpec_of_bundle b hbEq false
  have hbX1 : b.x1 = x1 := by
    rw [hbEq]
    rfl
  have hbY1 : b.y1 = y1 := by
    rw [hbEq]
    rfl
  have hbZ1 : b.z1 = z1 := by
    rw [hbEq]
    rfl
  by_cases hh0 : words32Nat b.s1.h = 0
  · by_cases hr0 : words32Nat b.s1.rW = 0
    · rw [hSpec.1 hh0 hr0]
      simp [MegaMaddBundle.outX, MegaMaddBundle.outY, MegaMaddBundle.outZ,
        MegaMaddBundle.outInf, hh0, hr0]
    · rw [hSpec.2.1 hh0 hr0]
      simp [MegaMaddBundle.outX, MegaMaddBundle.outY, MegaMaddBundle.outZ,
        MegaMaddBundle.outInf, hh0, hr0, hbX1, hbY1, hbZ1]
  · rw [hSpec.2.2 hh0]
    simp [MegaMaddBundle.outX, MegaMaddBundle.outY, MegaMaddBundle.outZ,
      MegaMaddBundle.outInf, hh0]

private theorem pAtomMaddDbl_spec {tblYQ : Fin 4 → L32} {entry : W32} {x2 y2 x1 y1 z1 : L32}
    (b : MegaMaddBundle) (hbEq : b = mkMegaMadd entry x2 y2 x1 y1 z1)
    (hx2 : x2.length = 8) (hy2 : y2.length = 8)
    (hx1 : x1.length = 8) (hz1 : z1.length = 8)
    (hh0 : words32Nat b.s1.h = 0) (hr0 : words32Nat b.s1.rW = 0) (hb : b.toC2.valid)
    (hy2Eq : ∀ hidx : (((((entry &&& 0x3f#32) <<< 2) ||| 2#32).ushiftRight 2) &&& 31#32).toNat < 20,
      c2LoadYWords tblYQ (((entry &&& 0x3f#32) <<< 2) ||| 2#32) hidx = y2) :
    PlanMatchesShape (pAtomMaddDbl b) sAtomMaddDbl ∧
    BalPlan (pAtomMaddDbl b) ∧
    csOfPlan (pAtomMaddDbl b) 0 =
      [.fifoPop 0 b.cmd, .fifoPush 2 b.cmd, .evSet 0x40#24] ++
      (c0MaddBodySpec x1 y1 z1 false b.toC0).1 ∧
    csOfPlan (pAtomMaddDbl b) 1 = (c1MaddBodySpec entry x2 x1 (b.toC1 x1 z1)).1 ∧
    csOfPlan (pAtomMaddDbl b) 2 = (c2P1StepSpec tblYQ x1 y1 z1 b.toC2 hb).1 ∧
    csOfPlan (pAtomMaddDbl b) 3 =
      [.fifoPop 1 2#32] ++ c3MulDrainComm (z1.drop 3) b.s1.z1z1 ++
      c3MulDrainComm (b.s1.z13.drop 3) b.y2 ++ [.fifoPop 1 1#32] ++
      c3DblBodyComm b.dblB.d0 b.dblB.d1 x1 (z1.drop 3) := by
  obtain ⟨hPreM, hPreB, hPre0, hPre1, hPre2, hPre3⟩ :=
    pMaddPre_spec (entry := entry) (y1 := y1) hx2 hy2 hz1
  rw [← hbEq] at hPreM hPreB hPre0 hPre1 hPre2 hPre3
  have hbCmd : b.cmd = ((entry &&& 0x3f#32) <<< 2) ||| 2#32 := by
    rw [hbEq]
    rfl
  have hbX1 : b.x1 = x1 := by
    rw [hbEq]
    rfl
  have hbZ1 : b.z1 = z1 := by
    rw [hbEq]
    rfl
  have hbY2 : b.y2 = y2 := by
    rw [hbEq]
    rfl
  have hbDbl : b.dblB = mkMegaDbl x1 y1 z1 := by
    rw [hbEq]
    rfl
  have hbS1 : b.s1 = mkMaddS1 x2 y2 x1 y1 z1 := by
    rw [hbEq]
    rfl
  have hbZ13 : natToWords32 8 (montMul (words32Nat z1) (words32Nat b.s1.z1z1)) = b.s1.z13 := by
    rw [hbS1]
    rfl
  have hbRW : natToWords32 8 (fpSub (words32Nat (natToWords32 8 (montMul (words32Nat b.s1.z13)
      (words32Nat y2)))) (words32Nat y1)) = b.s1.rW := by
        rw [hbS1]
        rfl
  obtain ⟨hDM, hDB, hD0, hD1, hD2, hD3⟩ := pDblBody_spec (y1 := y1) hx1 hz1
  rw [← hbDbl] at hDM hDB hD0 hD1 hD2 hD3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pAtomMaddDbl sAtomMaddDbl cAtomMaddDbl
    rw [List.flatten_append, List.flatten_append]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, hbX1, hbZ1]
    exact pms_append hPreM (pms_append (pms_send rfl) (pms_append (pms_send rfl)
      (pms_append (pms_send rfl) hDM)))
  · unfold pAtomMaddDbl
    rw [hbX1, hbZ1]
    exact bal_append (bal_append (bal_append (bal_append hPreB (bal_send _ _ _ _))
      (bal_send _ _ _ _)) (bal_send _ _ _ _)) hDB
  · rw [(c0MaddBodySpec_of_bundle b hbEq false).1 hh0 hr0]
    unfold pAtomMaddDbl
    simp only [cs_append, hPre0, hbX1, hbZ1, hD0,
      cs_send (by decide : (0 : CoreId) ≠ 1), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3)]
    simp [List.append_assoc]
  · unfold pAtomMaddDbl c1MaddBodySpec c1MaddRespSpec MegaMaddBundle.toC1 MegaDblBundle.toC1
    simp only [hh0, hr0, ↓reduceIte, cs_append, hPre1, hbX1, hbZ1, hD1,
      cs_send (by decide : (0 : CoreId) ≠ 1), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), hbCmd]
    simp [List.append_assoc]
  · have hc2eq : b.toC2 = .maddDbl b.cmd b.s1.z1z1 b.dblB.x3 b.dblB.y3 := by
      unfold MegaMaddBundle.toC2
      simp [hh0, hr0]
    have hb' : (C2P1Cmd.maddDbl b.cmd b.s1.z1z1 b.dblB.x3 b.dblB.y3).valid := hc2eq ▸ hb
    rw [congrArg Prod.fst (c2P1StepSpec_congr tblYQ x1 y1 z1 hc2eq hb hb')]
    unfold pAtomMaddDbl c2P1StepSpec
    dsimp only
    have hy2' : c2LoadYWords tblYQ b.cmd hb'.2.2.1 = y2 := by
      have h1 : ((((entry &&& 0x3f#32) <<< 2) ||| 2#32).ushiftRight 2 &&& 31#32).toNat < 20 := by
        rw [← hbCmd]
        exact hb'.2.2.1
      simpa [hbCmd] using hy2Eq h1
    rw [hy2', hbZ13, hbRW]
    simp only [cs_append, hPre2, hbX1, hbZ1, hD2, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3)]
    simp [List.append_assoc]
  · unfold pAtomMaddDbl
    simp only [cs_append, hPre3, hbX1, hbZ1, hbY2, hD3, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3)]
    simp [List.append_assoc]

private theorem pAtomMaddInf_spec {tblYQ : Fin 4 → L32} {entry : W32} {x2 y2 x1 y1 z1 : L32}
    (b : MegaMaddBundle) (hbEq : b = mkMegaMadd entry x2 y2 x1 y1 z1)
    (hx2 : x2.length = 8) (hy2 : y2.length = 8) (hz1 : z1.length = 8)
    (hh0 : words32Nat b.s1.h = 0) (hr0 : words32Nat b.s1.rW ≠ 0) (hb : b.toC2.valid)
    (hy2Eq : ∀ hidx : (((((entry &&& 0x3f#32) <<< 2) ||| 2#32).ushiftRight 2) &&& 31#32).toNat < 20,
      c2LoadYWords tblYQ (((entry &&& 0x3f#32) <<< 2) ||| 2#32) hidx = y2) :
    PlanMatchesShape (pAtomMaddInf b) sAtomMaddInf ∧
    BalPlan (pAtomMaddInf b) ∧
    csOfPlan (pAtomMaddInf b) 0 =
      [.fifoPop 0 b.cmd, .fifoPush 2 b.cmd, .evSet 0x40#24] ++
      (c0MaddBodySpec x1 y1 z1 false b.toC0).1 ∧
    csOfPlan (pAtomMaddInf b) 1 = (c1MaddBodySpec entry x2 x1 (b.toC1 x1 z1)).1 ∧
    csOfPlan (pAtomMaddInf b) 2 = (c2P1StepSpec tblYQ x1 y1 z1 b.toC2 hb).1 ∧
    csOfPlan (pAtomMaddInf b) 3 =
      [.fifoPop 1 2#32] ++ c3MulDrainComm (z1.drop 3) b.s1.z1z1 ++
      c3MulDrainComm (b.s1.z13.drop 3) b.y2 ++ [.fifoPop 1 2#32] := by
  obtain ⟨hPreM, hPreB, hPre0, hPre1, hPre2, hPre3⟩ :=
    pMaddPre_spec (entry := entry) (y1 := y1) hx2 hy2 hz1
  rw [← hbEq] at hPreM hPreB hPre0 hPre1 hPre2 hPre3
  have hbCmd : b.cmd = ((entry &&& 0x3f#32) <<< 2) ||| 2#32 := by
    rw [hbEq]
    rfl
  have hbY2 : b.y2 = y2 := by
    rw [hbEq]
    rfl
  have hbS1 : b.s1 = mkMaddS1 x2 y2 x1 y1 z1 := by
    rw [hbEq]
    rfl
  have hbZ13 : natToWords32 8 (montMul (words32Nat z1) (words32Nat b.s1.z1z1)) = b.s1.z13 := by
    rw [hbS1]
    rfl
  have hbRW : natToWords32 8 (fpSub (words32Nat (natToWords32 8 (montMul (words32Nat b.s1.z13)
      (words32Nat y2)))) (words32Nat y1)) = b.s1.rW := by
        rw [hbS1]
        rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pAtomMaddInf sAtomMaddInf cAtomMaddInf
    rw [List.flatten_append]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    exact pms_append hPreM (pms_append (pms_send rfl) (pms_append (pms_send rfl)
      (pms_append (pms_send rfl) (pms_evClr (by decide) (by decide)))))
  · unfold pAtomMaddInf
    exact bal_append (bal_append (bal_append (bal_append hPreB (bal_send _ _ _ _))
      (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr 7)
  · rw [(c0MaddBodySpec_of_bundle b hbEq false).2.1 hh0 hr0]
    unfold pAtomMaddInf
    simp only [cs_append, hPre0,
      cs_send (by decide : (0 : CoreId) ≠ 1), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c0WaitComm, List.append_assoc]
  · unfold pAtomMaddInf c1MaddBodySpec c1MaddRespSpec MegaMaddBundle.toC1
    simp only [hh0, hr0, ↓reduceIte, cs_append, hPre1,
      cs_send (by decide : (0 : CoreId) ≠ 1), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), hbCmd]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]
  · have hc2eq : b.toC2 = .maddInf b.cmd b.s1.z1z1 := by
      unfold MegaMaddBundle.toC2
      simp [hh0, hr0]
    have hb' : (C2P1Cmd.maddInf b.cmd b.s1.z1z1).valid := hc2eq ▸ hb
    rw [congrArg Prod.fst (c2P1StepSpec_congr tblYQ x1 y1 z1 hc2eq hb hb')]
    unfold pAtomMaddInf c2P1StepSpec
    dsimp only
    have hy2' : c2LoadYWords tblYQ b.cmd hb'.2.2.1 = y2 := by
      have h1 : ((((entry &&& 0x3f#32) <<< 2) ||| 2#32).ushiftRight 2 &&& 31#32).toNat < 20 := by
        rw [← hbCmd]
        exact hb'.2.2.1
      simpa [hbCmd] using hy2Eq h1
    rw [hy2', hbZ13, hbRW]
    simp only [cs_append, hPre2, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]
  · unfold pAtomMaddInf
    simp only [cs_append, hPre3, hbY2, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]

private theorem pAtomMaddCont_spec {tblYQ : Fin 4 → L32} {entry : W32} {x2 y2 x1 y1 z1 : L32}
    (b : MegaMaddBundle) (hbEq : b = mkMegaMadd entry x2 y2 x1 y1 z1)
    (hx2 : x2.length = 8) (hy2 : y2.length = 8)
    (hx1 : x1.length = 8) (hy1 : y1.length = 8) (hz1 : z1.length = 8)
    (hh0 : words32Nat b.s1.h ≠ 0) (hb : b.toC2.valid)
    (hy2Eq : ∀ hidx : (((((entry &&& 0x3f#32) <<< 2) ||| 2#32).ushiftRight 2) &&& 31#32).toNat < 20,
      c2LoadYWords tblYQ (((entry &&& 0x3f#32) <<< 2) ||| 2#32) hidx = y2) :
    PlanMatchesShape (pAtomMaddCont b) sAtomMaddCont ∧
    BalPlan (pAtomMaddCont b) ∧
    csOfPlan (pAtomMaddCont b) 0 =
      [.fifoPop 0 b.cmd, .fifoPush 2 b.cmd, .evSet 0x40#24] ++
      (c0MaddBodySpec x1 y1 z1 false b.toC0).1 ∧
    csOfPlan (pAtomMaddCont b) 1 = (c1MaddBodySpec entry x2 x1 (b.toC1 x1 z1)).1 ∧
    csOfPlan (pAtomMaddCont b) 2 = (c2P1StepSpec tblYQ x1 y1 z1 b.toC2 hb).1 ∧
    csOfPlan (pAtomMaddCont b) 3 =
      [.fifoPop 1 2#32] ++ c3MulDrainComm (z1.drop 3) b.s1.z1z1 ++
      c3MulDrainComm (b.s1.z13.drop 3) b.y2 ++ [.fifoPop 1 0#32] ++
      c3MulDrainComm (b.s1.h.drop 3) b.s1.hh ++ c3MulDrainComm (y1.drop 3) b.s2.hhh ++
      c3MulDrainComm (b.s1.h.drop 3) z1 := by
  obtain ⟨hPreM, hPreB, hPre0, hPre1, hPre2, hPre3⟩ :=
    pMaddPre_spec (entry := entry) (y1 := y1) hx2 hy2 hz1
  rw [← hbEq] at hPreM hPreB hPre0 hPre1 hPre2 hPre3
  have hbCmd : b.cmd = ((entry &&& 0x3f#32) <<< 2) ||| 2#32 := by
    rw [hbEq]
    rfl
  have hbX1 : b.x1 = x1 := by
    rw [hbEq]
    rfl
  have hbY1 : b.y1 = y1 := by
    rw [hbEq]
    rfl
  have hbZ1 : b.z1 = z1 := by
    rw [hbEq]
    rfl
  have hbY2 : b.y2 = y2 := by
    rw [hbEq]
    rfl
  have hbS1 : b.s1 = mkMaddS1 x2 y2 x1 y1 z1 := by
    rw [hbEq]
    rfl
  have hbS2 : b.s2 = mkMaddS2 x1 y1 b.s1 := by
    rw [hbEq]
    rfl
  have hbDv : b.dv = natToWords32 8 (fpSub (words32Nat b.s2.v) (words32Nat b.s2.x3)) := by
    rw [hbEq]
    rfl
  have hbY3 : b.y3 = natToWords32 8 (fpSub (montMul (words32Nat b.s1.rW) (words32Nat b.dv))
      (words32Nat b.s2.t2)) := by
        rw [hbEq]
        rfl
  have hbZ3 : b.z3 = natToWords32 8 (montMul (words32Nat b.s1.h) (words32Nat z1)) := by
    rw [hbEq]
    rfl
  have hbZ13 : natToWords32 8 (montMul (words32Nat z1) (words32Nat b.s1.z1z1)) = b.s1.z13 := by
    rw [hbS1]
    rfl
  have hbRW : natToWords32 8 (fpSub (words32Nat (natToWords32 8 (montMul (words32Nat b.s1.z13)
      (words32Nat y2)))) (words32Nat y1)) = b.s1.rW := by
        rw [hbS1]
        rfl
  have hbHHH : natToWords32 8 (montMul (words32Nat b.s1.h) (words32Nat b.s1.hh)) = b.s2.hhh := by
    rw [hbS2]
    rfl
  have hbT2 : natToWords32 8 (montMul (words32Nat y1) (words32Nat b.s2.hhh)) = b.s2.t2 := by
    rw [hbS2]
    rfl
  have hhL : b.s1.h.length = 8 := by
    rw [hbS1]
    exact natToWords32_length ..
  have hhhL : b.s1.hh.length = 8 := by
    rw [hbS1]
    exact natToWords32_length ..
  have hrL : b.s1.rW.length = 8 := by
    rw [hbS1]
    exact natToWords32_length ..
  have hhhhL : b.s2.hhh.length = 8 := by
    rw [hbS2]
    exact natToWords32_length ..
  have ht2L : b.s2.t2.length = 8 := by
    rw [hbS2]
    exact natToWords32_length ..
  have hx3L : b.s2.x3.length = 8 := by
    rw [hbS2]
    exact natToWords32_length ..
  have hdvL : b.dv.length = 8 := by
    rw [hbDv]
    exact natToWords32_length ..
  have hy3L : b.y3.length = 8 := by
    rw [hbY3]
    exact natToWords32_length ..
  have hz3L : b.z3.length = 8 := by
    rw [hbZ3]
    exact natToWords32_length ..
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cAtomMaddCont_flatten_eq]
    unfold pAtomMaddCont
    simp only [List.append_assoc, hbX1, hbY1, hbZ1]
    exact pms_append hPreM (pms_append (pms_send rfl) (pms_append (pms_send rfl)
      (pms_append (pms_send rfl) (pms_append (pms_send hhL) (pms_append (pms_send hhhL)
      (pms_append (pms_mul01 (by simp [hx1]) hhhL)
      (pms_append (pms_mul23 (by simp [hhL]) hhhL)
      (pms_append (pms_send (by simp [hrL])) (pms_append (pms_send hrL)
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send (slaveProdWords_length ..))
      (pms_append (pms_send hhhhL) (pms_append (pms_send hhhhL)
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_mul23 (by simp [hy1]) hhhhL) (pms_append (pms_pushOnly ht2L)
      (pms_append (pms_mul23 (by simp [hhL]) hz1) (pms_append (pms_send hx3L)
      (pms_append (pms_send (by simp [hrL])) (pms_append (pms_send hdvL)
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send (slaveProdWords_length ..))
      (pms_append (pms_popOnly ht2L) (pms_append (pms_send ht2L)
      (pms_append (pms_evClr (by decide) (by decide))
      (pms_append (pms_send hx3L) (pms_append (pms_send hz3L)
      (pms_append (pms_send hy3L) (pms_evClr (by decide) (by decide))))))))))))))))))))))))))))))
  · unfold pAtomMaddCont
    have hmidB : BalPlan
        (pMul23 (b.s1.h.drop 3) b.z1 ++ pSend 0 2 2 b.s2.x3 ++
         pSend 0 1 0 (b.s1.rW.drop 3) ++ pSend 0 1 0 b.dv ++ pEvClr 7 ++
         pSend 1 0 0 (slaveProdWords (b.s1.rW.drop 3) b.dv)) :=
      bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_mul23 _ _) (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_send _ _ _ _))
        (bal_evClr _)) (bal_send _ _ _ _)
    have hmidNo3 : planPushVals
        (pMul23 (b.s1.h.drop 3) b.z1 ++ pSend 0 2 2 b.s2.x3 ++
         pSend 0 1 0 (b.s1.rW.drop 3) ++ pSend 0 1 0 b.dv ++ pEvClr 7 ++
         pSend 1 0 0 (slaveProdWords (b.s1.rW.drop 3) b.dv)) 3 = [] := by
      simp [pMul23, ppush_append, ppush_send, ppush_evClr]
    have hwrap := bal_push_mid_pop (src := 2) (dst := 1) (f := 3) (ws := b.s2.t2) hmidB hmidNo3
    have hpre : BalPlan
        (pMaddPre b ++ pSend 0 1 0 [0#32] ++ pSend 0 2 2 [0#32] ++ pSend 2 3 1 [0#32] ++
         pSend 0 2 2 b.s1.h ++ pSend 0 2 2 b.s1.hh ++ pMul01 (b.x1.drop 3) b.s1.hh ++
         pMul23 (b.s1.h.drop 3) b.s1.hh ++ pSend 0 1 0 (b.s1.rW.drop 3) ++
         pSend 0 1 0 b.s1.rW ++ pEvClr 7 ++
         pSend 1 0 0 (slaveProdWords (b.s1.rW.drop 3) b.s1.rW) ++
         pSend 2 1 3 b.s2.hhh ++ pSend 1 0 0 b.s2.hhh ++ pEvClr 6 ++
         pMul23 (b.y1.drop 3) b.s2.hhh) :=
      bal_append (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_append hPreB (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_send _ _ _ _))
        (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_mul01 _ _)) (bal_mul23 _ _))
        (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr _)) (bal_send _ _ _ _))
        (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_evClr _)) (bal_mul23 _ _)
    have hpost : BalPlan
        (pSend 1 0 0 b.s2.t2 ++ pEvClr 6 ++ pSend 0 1 0 b.s2.x3 ++ pSend 2 0 3 b.z3 ++
         pSend 0 2 2 b.y3 ++ pEvClr 7) :=
      bal_append (bal_append (bal_append (bal_append (bal_append
        (bal_send _ _ _ _) (bal_evClr _)) (bal_send _ _ _ _)) (bal_send _ _ _ _))
        (bal_send _ _ _ _)) (bal_evClr _)
    simpa [List.append_assoc] using bal_append (bal_append hpre hwrap) hpost
  · rw [(c0MaddBodySpec_of_bundle b hbEq false).2.2 hh0]
    unfold pAtomMaddCont
    simp only [cs_append, hPre0, hbX1, hbY1, hbZ1, cs_mul01_0, cs_mul23_0, cs_pushOnly,
      cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 1), cs_send (by decide : (1 : CoreId) ≠ 0),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (2 : CoreId) ≠ 1), cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c0WaitComm, c0DispSubfifoComm, c0DblTailComm, List.map_append, List.append_assoc]
  · unfold pAtomMaddCont c1MaddBodySpec c1MaddRespSpec MegaMaddBundle.toC1
    simp only [hh0, ↓reduceIte, cs_append, hPre1, cs_mul01_1, cs_mul23_1,
      cs_pushOnly, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 1),
      cs_send (by decide : (2 : CoreId) ≠ 0), hbCmd, hbX1]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
      c1SlaveMulComm, c1WaitComm, c1WaitPopAckComm, List.append_assoc]
  · have hc2eq : b.toC2 =
        .maddCont b.cmd b.s1.z1z1 b.s1.h b.s1.hh b.s2.x3 b.y3 := by
      unfold MegaMaddBundle.toC2
      simp [hh0]
    have hb' : (C2P1Cmd.maddCont b.cmd b.s1.z1z1 b.s1.h b.s1.hh b.s2.x3 b.y3).valid := hc2eq ▸ hb
    rw [congrArg Prod.fst (c2P1StepSpec_congr tblYQ x1 y1 z1 hc2eq hb hb')]
    unfold pAtomMaddCont c2P1StepSpec
    dsimp only
    have hy2' : c2LoadYWords tblYQ b.cmd hb'.2.2.1 = y2 := by
      have h1 : ((((entry &&& 0x3f#32) <<< 2) ||| 2#32).ushiftRight 2 &&& 31#32).toNat < 20 := by
        rw [← hbCmd]
        exact hb'.2.2.1
      simpa [hbCmd] using hy2Eq h1
    rw [hy2', hbZ13, hbRW, hbHHH, hbT2, ← hbZ3]
    simp only [cs_append, hPre2, hbY1, hbZ1, cs_mul01_2, cs_mul23_2, cs_pushOnly, cs_popOnly,
      cs_send (by decide : (0 : CoreId) ≠ 1), cs_send (by decide : (1 : CoreId) ≠ 0),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3),
      cs_send (by decide : (2 : CoreId) ≠ 1), cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]
  · unfold pAtomMaddCont
    simp only [cs_append, hPre3, hbY1, hbZ1, hbY2, cs_mul01_3, cs_mul23_3,
      cs_pushOnly, cs_popOnly, cs_send (by decide : (0 : CoreId) ≠ 1),
      cs_send (by decide : (1 : CoreId) ≠ 0), cs_send (by decide : (0 : CoreId) ≠ 2),
      cs_send (by decide : (2 : CoreId) ≠ 3), cs_send (by decide : (2 : CoreId) ≠ 1),
      cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]

private theorem pAtomMadd_spec {tblYQ : Fin 4 → L32} {entry : W32} {x2 y2 x1 y1 z1 : L32}
    (b : MegaMaddBundle) (hbEq : b = mkMegaMadd entry x2 y2 x1 y1 z1)
    (hx2 : x2.length = 8) (hy2 : y2.length = 8)
    (hx1 : x1.length = 8) (hy1 : y1.length = 8) (hz1 : z1.length = 8)
    (hb : b.toC2.valid)
    (hy2Eq : ∀ hidx : (((((entry &&& 0x3f#32) <<< 2) ||| 2#32).ushiftRight 2) &&& 31#32).toNat < 20,
      c2LoadYWords tblYQ (((entry &&& 0x3f#32) <<< 2) ||| 2#32) hidx = y2) :
    let a : MegaStepAtom := .madd entry x2 y2 x1 y1 z1 b
    PlanMatchesShape (pOfAtom a) (sPlanOfAtomKind (atomKindOf a)) ∧
    BalPlan (pOfAtom a) ∧
    csOfPlan (pOfAtom a) 0 =
      [.fifoPop 0 b.cmd, .fifoPush 2 b.cmd, .evSet 0x40#24] ++
      (c0MaddBodySpec x1 y1 z1 false b.toC0).1 ∧
    csOfPlan (pOfAtom a) 1 = (c1MaddBodySpec entry x2 x1 (b.toC1 x1 z1)).1 ∧
    csOfPlan (pOfAtom a) 2 = (c2P1StepSpec tblYQ x1 y1 z1 b.toC2 hb).1 ∧
    csOfPlan (pOfAtom a) 3 =
      (match b.toC3 x1 y1 z1 with
       | .maddCont cmd w2a w2b w3a w3b w4a w4b w5a w5b w6a w6b =>
         [.fifoPop 1 cmd] ++ c3MulDrainComm w2a w2b ++ c3MulDrainComm w3a w3b ++
         [.fifoPop 1 0#32] ++ c3MulDrainComm w4a w4b ++ c3MulDrainComm w5a w5b ++
         c3MulDrainComm w6a w6b
       | .maddDbl cmd w2a w2b w3a w3b d0 d1 x1' z1Hi =>
         [.fifoPop 1 cmd] ++ c3MulDrainComm w2a w2b ++ c3MulDrainComm w3a w3b ++
         [.fifoPop 1 1#32] ++ c3DblBodyComm d0 d1 x1' z1Hi
       | .maddInf cmd status w2a w2b w3a w3b =>
         [.fifoPop 1 cmd] ++ c3MulDrainComm w2a w2b ++ c3MulDrainComm w3a w3b ++
         [.fifoPop 1 status]
       | _ => []) := by
  intro a
  by_cases hh0 : words32Nat b.s1.h = 0
  · by_cases hr0 : words32Nat b.s1.rW = 0
    · have h := pAtomMaddDbl_spec b hbEq hx2 hy2 hx1 hz1 hh0 hr0 hb hy2Eq
      have hc3 : b.toC3 x1 y1 z1 = .maddDbl 2#32 (z1.drop 3) b.s1.z1z1
          (b.s1.z13.drop 3) b.y2 b.dblB.d0 b.dblB.d1 x1 (z1.drop 3) := by
        unfold MegaMaddBundle.toC3
        simp [hh0, hr0]
      have hpa : pOfAtom a = pAtomMaddDbl b := by simp [a, pOfAtom, hh0, hr0]
      have hsa : sPlanOfAtomKind (atomKindOf a) = sAtomMaddDbl := by
        simp [a, atomKindOf, sPlanOfAtomKind, hh0, hr0]
      rw [hpa, hsa, hc3]
      exact h
    · have h := pAtomMaddInf_spec b hbEq hx2 hy2 hz1 hh0 hr0 hb hy2Eq
      have hc3 : b.toC3 x1 y1 z1 = .maddInf 2#32 2#32 (z1.drop 3) b.s1.z1z1
          (b.s1.z13.drop 3) b.y2 := by
        unfold MegaMaddBundle.toC3
        simp [hh0, hr0]
      have hpa : pOfAtom a = pAtomMaddInf b := by simp [a, pOfAtom, hh0, hr0]
      have hsa : sPlanOfAtomKind (atomKindOf a) = sAtomMaddInf := by
        simp [a, atomKindOf, sPlanOfAtomKind, hh0, hr0]
      rw [hpa, hsa, hc3]
      exact h
  · have h := pAtomMaddCont_spec b hbEq hx2 hy2 hx1 hy1 hz1 hh0 hb hy2Eq
    have hc3 : b.toC3 x1 y1 z1 = .maddCont 2#32 (z1.drop 3) b.s1.z1z1
        (b.s1.z13.drop 3) b.y2 (b.s1.h.drop 3) b.s1.hh (y1.drop 3) b.s2.hhh
        (b.s1.h.drop 3) z1 := by
      unfold MegaMaddBundle.toC3
      simp [hh0]
    have hpa : pOfAtom a = pAtomMaddCont b := by simp [a, pOfAtom, hh0]
    have hsa : sPlanOfAtomKind (atomKindOf a) = sAtomMaddCont := by
      simp [a, atomKindOf, sPlanOfAtomKind, hh0]
    rw [hpa, hsa, hc3]
    exact h

private theorem pAtomLoad_spec {tblYQ : Fin 4 → L32} {entry : W32} {x2 y2 : L32}
    (hx2 : x2.length = 8) (hy2 : y2.length = 8)
    (hl : let cmd := ((entry &&& 0x3f#32) <<< 2) ||| 3#32; (C2P1Cmd.load cmd x2).valid)
    (hy2Eq : ∀ hidx : (((((entry &&& 0x3f#32) <<< 2) ||| 3#32).ushiftRight 2) &&& 31#32).toNat < 20,
      c2LoadYWords tblYQ (((entry &&& 0x3f#32) <<< 2) ||| 3#32) hidx = y2) :
    let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
    let a : MegaStepAtom := .load entry x2 y2
    PlanMatchesShape (pOfAtom a) (sPlanOfAtomKind (atomKindOf a)) ∧
    BalPlan (pOfAtom a) ∧
    csOfPlan (pOfAtom a) 0 =
      [.fifoPop 0 cmd, .fifoPush 2 cmd] ++
      x2.map (.fifoPop 0) ++ x2.map (.fifoPush 2) ++
      y2.map (.fifoPop 3) ++ constRPWords.map (.fifoPop 3) ∧
    csOfPlan (pOfAtom a) 1 = c1LoadBodyComm entry x2 ∧
    ∀ x1c y1c z1c,
      csOfPlan (pOfAtom a) 2 = (c2P1StepSpec tblYQ x1c y1c z1c (.load cmd x2) hl).1 ∧
    csOfPlan (pOfAtom a) 3 = [] := by
  intro cmd a
  have hRPL : constRPWords.length = 8 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, pOfAtom, atomKindOf, sPlanOfAtomKind, pAtomLoad, sAtomLoad, cAtomLoad,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    exact pms_append (pms_send rfl) (pms_append (pms_send rfl) (pms_append (pms_send hx2)
      (pms_append (pms_send hx2) (pms_append (pms_send hy2) (pms_send hRPL)))))
  · dsimp only [a]
    unfold pOfAtom pAtomLoad
    exact bal_append (bal_append (bal_append (bal_append (bal_append
      (bal_send _ _ _ _) (bal_send _ _ _ _)) (bal_send _ _ _ _)) (bal_send _ _ _ _))
      (bal_send _ _ _ _)) (bal_send _ _ _ _)
  · dsimp only [a]
    unfold pOfAtom pAtomLoad
    simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp [cmd, List.append_assoc]
  · dsimp only [a]
    unfold pOfAtom pAtomLoad c1LoadBodyComm
    simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
      cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 0)]
    simp
  · intro x1c y1c z1c
    constructor
    · dsimp only [a]
      unfold pOfAtom pAtomLoad c2P1StepSpec
      simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
        cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 0)]
      have hy2' := hy2Eq hl.2.2.1
      simp only [List.append_nil, List.nil_append, ↓reduceIte, show (1 : CoreId) ≠ 2 by decide,
        show (0 : CoreId) ≠ 2 by decide, List.map_cons, List.map_nil, List.cons_append,
        List.append_assoc]
      change BioIoOp.fifoPop 2 cmd :: (x2.map (.fifoPop 2) ++
          (y2.map (.fifoPush 3) ++ constRPWords.map (.fifoPush 3))) =
        BioIoOp.fifoPop 2 cmd :: (x2.map (.fifoPop 2) ++
          ((c2LoadYWords tblYQ cmd hl.2.2.1).map (.fifoPush 3) ++
            constRPWords.map (.fifoPush 3)))
      rw [show c2LoadYWords tblYQ cmd hl.2.2.1 = y2 from hy2']
    · dsimp only [a]
      unfold pOfAtom pAtomLoad
      simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
        cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 0)]
      simp

private theorem megaBuildDbls_plan_spec (tblYQ : Fin 4 → L32) (k : Nat)
    (x1 y1 z1 : L32) (hx : x1.length = 8) (hy : y1.length = 8) (hz : z1.length = 8) :
    let res := megaBuildDbls x1 y1 z1 k
    let c0d := res.1
    let c1d := res.2.1
    let c2d := res.2.2.1
    let c3d := res.2.2.2.1
    let ad := res.2.2.2.2.1
    let fx := res.2.2.2.2.2.1
    let fy := res.2.2.2.2.2.2.1
    let fz := res.2.2.2.2.2.2.2
    PlanMatchesShape (pOfAtoms ad) (sPlanOfAtomKinds (ad.map atomKindOf)) ∧
    BalPlan (pOfAtoms ad) ∧
    (∀ rest0, (c0P1LoopSpec x1 y1 z1 false (c0d ++ rest0)).1 =
      csOfPlan (pOfAtoms ad) 0 ++ (c0P1LoopSpec fx fy fz false rest0).1) ∧
    c1DblSeqComm x1 c1d = (csOfPlan (pOfAtoms ad) 1, fx) ∧
    (∀ rest2 (hvAll : ∀ c ∈ c2d ++ rest2, c.valid),
      c2P1LoopComm tblYQ x1 y1 z1 (c2d ++ rest2) hvAll =
        csOfPlan (pOfAtoms ad) 2 ++
        c2P1LoopComm tblYQ fx fy fz rest2 (fun c hc => hvAll c (List.mem_append_right _ hc))) ∧
    (∀ rest3, c3P1LoopComm (c3d ++ rest3) = csOfPlan (pOfAtoms ad) 3 ++ c3P1LoopComm rest3) ∧
    fx.length = 8 ∧ fy.length = 8 ∧ fz.length = 8 := by
  induction k generalizing x1 y1 z1 with
  | zero =>
    refine ⟨pms_nil, bal_nil, fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl, hx, hy, hz⟩
  | succ m ih =>
    dsimp only [megaBuildDbls]
    obtain ⟨b, hbEq⟩ : ∃ b, b = mkMegaDbl x1 y1 z1 := ⟨_, rfl⟩
    have hbx : b.x3.length = 8 := by
      rw [hbEq]
      exact natToWords32_length ..
    have hby : b.y3.length = 8 := by
      rw [hbEq]
      exact natToWords32_length ..
    have hbz : b.z3.length = 8 := by
      rw [hbEq]
      exact natToWords32_length ..
    obtain ⟨hAM, hAB, hA0, hA1, hA2, hA3⟩ := pAtomDbl_spec (y1 := y1) hx hz
    rw [← hbEq] at hAM hAB hA0 hA1 hA2 hA3
    have hih := ih b.x3 b.y3 b.z3 hbx hby hbz
    rcases hm : megaBuildDbls b.x3 b.y3 b.z3 m with ⟨c0r, c1r, c2r, c3r, ar, fx, fy, fz⟩
    rw [hm] at hih
    obtain ⟨hMr, hBr, h0r, h1r, h2r, h3r, hfx, hfy, hfz⟩ := hih
    have hc0Eq : (c0DblBodySpec x1 y1 z1 b.toC0).2 = (b.x3, b.y3, b.z3) := by
      rw [hbEq]
      rfl
    have hc2Eq : (c2DblBodySpec x1 y1 z1 b.x3 b.y3).2 = b.z3 := by
      rw [hbEq]
      rfl
    rw [← hbEq, hm]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hfx, hfy, hfz⟩
    · simp only [pOfAtoms, pOfAtom, List.map_cons, atomKindOf, sPlanOfAtomKinds, sPlanOfAtomKind]
      exact pms_append hAM hMr
    · exact bal_append hAB hBr
    · intro rest0
      simp only [List.cons_append, c0P1LoopSpec, hc0Eq, pOfAtoms, pOfAtom, cs_append, hA0,
        h0r rest0, List.append_assoc]
    · unfold c1DblSeqComm
      dsimp only
      have hx3Eq : (b.toC1 z1).x3New = b.x3 := rfl
      rw [hx3Eq, h1r]
      dsimp only
      simp only [pOfAtoms, pOfAtom, cs_append, hA1]
    · intro rest2 hvAll
      have hvHead : (C2P1Cmd.dbl b.x3 b.y3).valid :=
        hvAll _ (List.mem_append_left _ List.mem_cons_self)
      have hvCons : ∀ x ∈ C2P1Cmd.dbl b.x3 b.y3 :: (c2r ++ rest2), x.valid := fun x hx =>
        hvAll x (by simpa [List.cons_append] using hx)
      have hStep2 : c2P1StepSpec tblYQ x1 y1 z1 (.dbl b.x3 b.y3) hvHead =
          ([.fifoPop 2 1#32, .fifoPush 1 1#32] ++ (c2DblBodySpec x1 y1 z1 b.x3 b.y3).1,
            b.x3, b.y3, b.z3) := by
        rw [c2P1StepSpec_dbl, hc2Eq]
      rw [c2P1LoopComm_congr tblYQ x1 y1 z1 (List.cons_append ..) hvAll hvCons,
        c2P1LoopComm_cons]
      rw [hStep2]
      dsimp only
      rw [h2r rest2 (fun c hc => hvCons c (List.mem_cons_of_mem _ hc))]
      simp only [pOfAtoms, pOfAtom, cs_append, hA2, List.append_assoc]
    · intro rest3
      simp only [List.cons_append, c3P1LoopComm, MegaDblBundle.toC3, pOfAtoms, pOfAtom,
        cs_append, hA3, h3r rest3, List.append_assoc]

private theorem wnafOrdered_absVal_lt {w minB : Nat} {rs : List WnafRec}
    (ho : WnafOrdered w minB rs) : ∀ r ∈ rs, r.absVal < 2 ^ (w - 1) := by
  induction rs generalizing minB with
  | nil =>
    intro _ h
    cases h
  | cons hd tl ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | ht
    · exact ho.2.2.1
    · exact ih ho.2.2.2 r ht

private theorem c1PickEntry_bounds {r1 r2 : List WnafRec} {n1 n2 n1' n2' : Nat} {hw : BitVec 16}
    (hidx1 : ∀ rec ∈ r1, rec.bitPos ≤ 256 ∧ rec.absVal < 32)
    (hidx2 : ∀ rec ∈ r2, rec.bitPos ≤ 256 ∧ rec.absVal < 8)
    (hn1 : n1 ≤ r1.length) (hn2 : n2 ≤ r2.length)
    (hpick : c1PickEntry r1 r2 n1 n2 = some (hw, n1', n2')) :
    c1IdxOfHw hw < 20 ∧ n1' ≤ r1.length ∧ n2' ≤ r2.length := by
  cases n1 with
  | zero =>
    cases n2 with
    | zero => simp [c1PickEntry] at hpick
    | succ m2 =>
      simp only [c1PickEntry, Option.some.injEq, Prod.mk.injEq] at hpick
      rcases hpick with ⟨rfl, rfl, rfl⟩
      have hm2 : m2 < r2.length := by omega
      have hget : r2.getD m2 ⟨0, false, 0⟩ = r2[m2]'hm2 := by
        simp [List.getD, List.getElem?_eq_getElem hm2]
      have hrec := hidx2 _ (List.getElem_mem hm2)
      have hfld := wnafRecHw_fields (base := 16) (rec := r2[m2]'hm2)
        (Or.inr rfl) hrec.1 (by simpa using hrec.2)
      rw [hget]
      exact ⟨hfld.2.1, by omega, by omega⟩
  | succ m1 =>
    cases n2 with
    | zero =>
      simp only [c1PickEntry, Option.some.injEq, Prod.mk.injEq] at hpick
      rcases hpick with ⟨rfl, rfl, rfl⟩
      have hm1 : m1 < r1.length := by omega
      have hget : r1.getD m1 ⟨0, false, 0⟩ = r1[m1]'hm1 := by
        simp [List.getD, List.getElem?_eq_getElem hm1]
      have hrec := hidx1 _ (List.getElem_mem hm1)
      have hfld := wnafRecHw_fields (base := 0) (rec := r1[m1]'hm1)
        (Or.inl rfl) hrec.1 (by simpa using hrec.2)
      rw [hget]
      exact ⟨hfld.2.1, by omega, by omega⟩
    | succ m2 =>
      unfold c1PickEntry at hpick
      dsimp only at hpick
      split at hpick
      · simp only [Option.some.injEq, Prod.mk.injEq] at hpick
        rcases hpick with ⟨rfl, rfl, rfl⟩
        have hm2 : m2 < r2.length := by omega
        have hget : r2.getD m2 ⟨0, false, 0⟩ = r2[m2]'hm2 := by
          simp [List.getD, List.getElem?_eq_getElem hm2]
        have hrec := hidx2 _ (List.getElem_mem hm2)
        have hfld := wnafRecHw_fields (base := 16) (rec := r2[m2]'hm2)
          (Or.inr rfl) hrec.1 (by simpa using hrec.2)
        rw [hget]
        exact ⟨hfld.2.1, by omega, by omega⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hpick
        rcases hpick with ⟨rfl, rfl, rfl⟩
        have hm1 : m1 < r1.length := by omega
        have hget : r1.getD m1 ⟨0, false, 0⟩ = r1[m1]'hm1 := by
          simp [List.getD, List.getElem?_eq_getElem hm1]
        have hrec := hidx1 _ (List.getElem_mem hm1)
        have hfld := wnafRecHw_fields (base := 0) (rec := r1[m1]'hm1)
          (Or.inl rfl) hrec.1 (by simpa using hrec.2)
        rw [hget]
        exact ⟨hfld.2.1, by omega, by omega⟩

public theorem megaShamirBuild_plan_spec (tblXQ tblYQ : Fin 4 → L32) (r1 r2 : List WnafRec)
    (htblX : ∀ j : Fin 4, (tblXQ j).length = 8) (htblY : ∀ j : Fin 4, (tblYQ j).length = 8)
    (hidx1 : ∀ rec ∈ r1, rec.bitPos ≤ 256 ∧ rec.absVal < 32)
    (hidx2 : ∀ rec ∈ r2, rec.bitPos ≤ 256 ∧ rec.absVal < 8)
    (f n1 n2 : Nat) (hn1 : n1 ≤ r1.length) (hn2 : n2 ≤ r2.length)
    (isInf : Bool) (curPos : Nat) (x1 y1 z1 accX1 x2c y2c z2c : L32)
    (hSync : isInf = false →
      accX1 = x1 ∧ x2c = x1 ∧ y2c = y1 ∧ z2c = z1 ∧
      x1.length = 8 ∧ y1.length = 8 ∧ z1.length = 8) :
    let out := megaShamirBuild tblXQ tblYQ r1 r2 f n1 n2 isInf curPos x1 y1 z1
    ∀ (hv2 : ∀ c ∈ out.c2Cmds, c.valid),
    PlanMatchesShape (pOfAtoms out.atoms) (sPlanOfAtomKinds (out.atoms.map atomKindOf)) ∧
    BalPlan (pOfAtoms out.atoms) ∧
    (c0P1LoopSpec x1 y1 z1 isInf out.c0Cmds).1 =
      csOfPlan (pOfAtoms out.atoms) 0 ++ [.fifoPop 0 0#32, .fifoPush 2 0#32, .evSet 0x40#24] ∧
    c1ShamirComm tblXQ r1 r2 f n1 n2 isInf accX1 out.c1Steps out.c1TailDbls =
      csOfPlan (pOfAtoms out.atoms) 1 ∧
    c2P1LoopComm tblYQ x2c y2c z2c out.c2Cmds hv2 =
      csOfPlan (pOfAtoms out.atoms) 2 ++
      [.fifoPop 2 0#32, .fifoPush 1 0#32, .evSet 0x10#24, .halt] ∧
    c3P1LoopComm out.c3Cmds =
      csOfPlan (pOfAtoms out.atoms) 3 ++ [.fifoPop 1 0#32, .evSet 0x20#24, .halt] := by
  induction f generalizing n1 n2 isInf curPos x1 y1 z1 accX1 x2c y2c z2c with
  | zero =>
    intro out hv2
    cases isInf with
    | true =>
      simp only [out, megaShamirBuild, ↓reduceIte, pOfAtoms, List.map_nil, sPlanOfAtomKinds,
        c0P1LoopSpec, c1ShamirComm, c2P1LoopComm, c3P1LoopComm, csOfPlan, List.filter_nil,
        List.map_nil, List.nil_append]
      exact ⟨pms_nil, bal_nil, trivial, trivial, trivial, trivial⟩
    | false =>
      obtain ⟨hax, hx2e, hy2e, hz2e, hx, hy, hz⟩ := hSync rfl
      rw [hax, hx2e, hy2e, hz2e]
      obtain ⟨hM, hB, h0, h1, h2, h3, _, _, _⟩ :=
        megaBuildDbls_plan_spec tblYQ curPos x1 y1 z1 hx hy hz
      dsimp only [out] at hv2 ⊢
      simp only [megaShamirBuild, Bool.false_eq_true, ↓reduceIte] at hv2 ⊢
      refine ⟨hM, hB, ?_, ?_, ?_, ?_⟩
      · simpa [c0P1LoopSpec] using h0 []
      · simp [c1ShamirComm, h1]
      · simpa [c2P1LoopComm] using h2 [] (by simpa using hv2)
      · simpa [c3P1LoopComm] using h3 []
  | succ f' ih =>
    intro out hv2
    dsimp only [out] at hv2 ⊢
    cases hpick : c1PickEntry r1 r2 n1 n2 with
    | none =>
      have houtNone : megaShamirBuild tblXQ tblYQ r1 r2 (f' + 1) n1 n2 isInf curPos x1 y1 z1 =
          ⟨[], [], [], [], [], [], x1, y1, z1, isInf⟩ := by
        unfold megaShamirBuild
        rw [hpick]
      have hhv : ∀ c ∈ (⟨[], [], [], [], [], [], x1, y1, z1, isInf⟩ : ShamirBuildOut).c2Cmds,
          c.valid := houtNone ▸ hv2
      rw [c2P1LoopComm_congr tblYQ x2c y2c z2c (congrArg ShamirBuildOut.c2Cmds houtNone) hv2 hhv]
      simp only [houtNone, pOfAtoms, List.map_nil, sPlanOfAtomKinds, c0P1LoopSpec, c1ShamirComm,
        hpick, c2P1LoopComm, c3P1LoopComm, csOfPlan, List.filter_nil, List.nil_append]
      exact ⟨pms_nil, bal_nil, trivial, trivial, trivial, trivial⟩
    | some picked =>
      rcases picked with ⟨hw, n1', n2'⟩
      obtain ⟨hidx20, hn1', hn2'⟩ := c1PickEntry_bounds hidx1 hidx2 hn1 hn2 hpick
      let entry := hw.zeroExtend 32
      let idx := c1IdxOfHw hw
      let tgtBit := c1BitOfHw hw
      let x2 := if h : idx < 20 then c1XTableWord tblXQ idx h else constRPWords
      let cmdL := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
      let cmdM := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
      let y2 := if h : ((cmdL.ushiftRight 2) &&& 31#32).toNat < 20 then c2LoadYWords tblYQ cmdL h
        else constRPWords
      have hx2Eq : x2 = c1XTableWord tblXQ idx hidx20 := dite_eq_left hidx20
      have hx2L : x2.length = 8 := by
        rw [hx2Eq]
        unfold c1XTableWord
        split
        · unfold tblXGWords rodataSlice
          rw [List.length_map, List.length_range]
        · exact htblX _
      have hy2L : y2.length = 8 := by
        dsimp only [y2]
        split
        · unfold c2LoadYWords
          dsimp only
          split
          · exact natToWords32_length ..
          · split
            · unfold tblYGWords rodataSlice
              rw [List.length_map, List.length_range]
            · exact htblY _
        · decide
      cases isInf with
      | true =>
        simp only [megaShamirBuild, hpick, ↓reduceIte] at hv2 ⊢
        have hlV : (C2P1Cmd.load cmdL x2).valid := hv2 _ List.mem_cons_self
        have hy2EqL : ∀ hidx : ((cmdL.ushiftRight 2) &&& 31#32).toNat < 20,
            c2LoadYWords tblYQ cmdL hidx = y2 := by
          intro hidx
          dsimp only [y2]
          exact (dite_eq_left hidx).symm
        obtain ⟨hLM, hLB, hL0, hL1, hL23⟩ := pAtomLoad_spec hx2L hy2L hlV hy2EqL
        obtain ⟨hRM, hRB, hR0, hR1, hR2, hR3⟩ :=
          ih n1' n2' hn1' hn2' false tgtBit x2 y2 constRPWords x2 x2 y2 constRPWords
            (fun _ => ⟨rfl, rfl, rfl, rfl, hx2L, hy2L, by decide⟩)
            (fun c hc => hv2 c (List.mem_cons_of_mem _ hc))
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [pOfAtoms, List.map_cons, sPlanOfAtomKinds]
          exact pms_append hLM hRM
        · exact bal_append hLB hRB
        · change (c0P1LoopSpec x1 y1 z1 true (.load cmdL x2 y2 constRPWords :: _)).1 =
            csOfPlan (pOfAtom (.load entry x2 y2) ++ _) 0 ++ _
          unfold c0P1LoopSpec
          dsimp only
          rw [hR0, cs_append, hL0]
          simp only [List.append_assoc]
          rfl
        · unfold c1ShamirComm
          rw [hpick]
          dsimp only
          rw [dite_eq_left hidx20, ← hx2Eq]
          change c1LoadBodyComm entry x2 ++ _ = csOfPlan (pOfAtom (.load entry x2 y2) ++ _) 1
          rw [cs_append, hL1, hR1]
        · rw [c2P1LoopComm_cons]
          have hStepState : (c2P1StepSpec tblYQ x2c y2c z2c (.load cmdL x2) hlV).2 =
              (x2, y2, constRPWords) := by
            unfold c2P1StepSpec
            dsimp only
            rw [hy2EqL hlV.2.2.1]
          change (c2P1StepSpec tblYQ x2c y2c z2c (.load cmdL x2) hlV).1 ++
            c2P1LoopComm tblYQ (c2P1StepSpec tblYQ x2c y2c z2c (.load cmdL x2) hlV).2.1
              (c2P1StepSpec tblYQ x2c y2c z2c (.load cmdL x2) hlV).2.2.1
              (c2P1StepSpec tblYQ x2c y2c z2c (.load cmdL x2) hlV).2.2.2 _ _ =
            csOfPlan (pOfAtom (.load entry x2 y2) ++ _) 2 ++ _
          rw [hStepState, hR2, cs_append, (hL23 x2c y2c z2c).1, List.append_assoc]
        · change c3P1LoopComm _ = csOfPlan (pOfAtom (.load entry x2 y2) ++ _) 3 ++ _
          rw [cs_append, (hL23 x2c y2c z2c).2, List.nil_append]
          exact hR3
      | false =>
        obtain ⟨hax, hx2e, hy2e, hz2e, hx1L, hy1L, hz1L⟩ := hSync rfl
        rw [hax, hx2e, hy2e, hz2e]
        simp only [megaShamirBuild, hpick, Bool.false_eq_true, ↓reduceIte] at hv2 ⊢
        obtain ⟨dres, hdresEq⟩ : ∃ x, x = megaBuildDbls x1 y1 z1 (curPos - tgtBit) := ⟨_, rfl⟩
        have hDblAll := megaBuildDbls_plan_spec tblYQ (curPos - tgtBit) x1 y1 z1 hx1L hy1L hz1L
        rw [← hdresEq] at hDblAll
        obtain ⟨hDM, hDB, hD0, hD1, hD2, hD3, hdxL, hdyL, hdzL⟩ := hDblAll
        let dx := dres.2.2.2.2.2.1
        let dy := dres.2.2.2.2.2.2.1
        let dz := dres.2.2.2.2.2.2.2
        have hC2Eq : (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.1 ++
            [(mkMegaMadd entry x2 y2 (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.1
              (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.1
              (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.2).toC2] ++
            (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2'
              (mkMegaMadd entry x2 y2 (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.1
                (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.1
                (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.2).outInf tgtBit
              (mkMegaMadd entry x2 y2 (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.1
                (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.1
                (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.2).outX
              (mkMegaMadd entry x2 y2 (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.1
                (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.1
                (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.2).outY
              (mkMegaMadd entry x2 y2 (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.1
                (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.1
                (megaBuildDbls x1 y1 z1 (curPos - tgtBit)).2.2.2.2.2.2.2).outZ).c2Cmds =
            dres.2.2.1 ++ [(mkMegaMadd entry x2 y2 dx dy dz).toC2] ++
            (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2'
              (mkMegaMadd entry x2 y2 dx dy dz).outInf tgtBit
              (mkMegaMadd entry x2 y2 dx dy dz).outX
              (mkMegaMadd entry x2 y2 dx dy dz).outY
              (mkMegaMadd entry x2 y2 dx dy dz).outZ).c2Cmds := by
          rw [← hdresEq]
        have hv2D : ∀ c ∈ dres.2.2.1 ++ [(mkMegaMadd entry x2 y2 dx dy dz).toC2] ++
            (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2'
              (mkMegaMadd entry x2 y2 dx dy dz).outInf tgtBit
              (mkMegaMadd entry x2 y2 dx dy dz).outX
              (mkMegaMadd entry x2 y2 dx dy dz).outY
              (mkMegaMadd entry x2 y2 dx dy dz).outZ).c2Cmds, c.valid := hC2Eq ▸ hv2
        obtain ⟨b, hbEq⟩ : ∃ b, b = mkMegaMadd entry x2 y2 dx dy dz := ⟨_, rfl⟩
        have hbC2V : b.toC2.valid := by
          have hmem : (mkMegaMadd entry x2 y2 dx dy dz).toC2 ∈
              dres.2.2.1 ++ [(mkMegaMadd entry x2 y2 dx dy dz).toC2] ++
              (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2'
                (mkMegaMadd entry x2 y2 dx dy dz).outInf tgtBit
                (mkMegaMadd entry x2 y2 dx dy dz).outX
                (mkMegaMadd entry x2 y2 dx dy dz).outY
                (mkMegaMadd entry x2 y2 dx dy dz).outZ).c2Cmds := by
            rw [List.append_assoc]
            exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
          have h := hv2D _ hmem
          rwa [← hbEq] at h
        have hy2EqM : ∀ hidx : ((cmdM.ushiftRight 2) &&& 31#32).toNat < 20,
            c2LoadYWords tblYQ cmdM hidx = y2 := by
          intro hidx
          have hidxL : ((cmdL.ushiftRight 2) &&& 31#32).toNat < 20 := by
            have hsh : cmdM.ushiftRight 2 = cmdL.ushiftRight 2 := by
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              simp only [cmdM, cmdL, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
                BitVec.getLsbD_or]
              have hpow : 4 ≤ 2 ^ (i + 2) :=
                Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
                  (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
              have h2 : (2#32 : W32).getLsbD (i + 2) = false := by
                simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 32)]
                exact Nat.testBit_lt_two_pow (by omega)
              have h3 : (3#32 : W32).getLsbD (i + 2) = false := by
                simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by decide : 3 < 2 ^ 32)]
                exact Nat.testBit_lt_two_pow (by omega)
              rw [Nat.add_comm 2 i, h2, h3]
            rwa [← hsh]
          dsimp only [y2]
          rw [dite_eq_left hidxL]
          exact c2LoadYWords_cmdM_eq_cmdL tblYQ entry hidxL hidx
        obtain ⟨hMM, hMB, hM0, hM1, hM2, hM3⟩ :=
          pAtomMadd_spec b hbEq hx2L hy2L hdxL hdyL hdzL hbC2V hy2EqM
        have houtSync : b.outInf = false →
            b.outX = b.outX ∧ b.outX = b.outX ∧ b.outY = b.outY ∧ b.outZ = b.outZ ∧
            b.outX.length = 8 ∧ b.outY.length = 8 ∧ b.outZ.length = 8 := by
          intro _
          refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
          · unfold MegaMaddBundle.outX
            split
            · split
              · rw [hbEq]
                exact natToWords32_length ..
              · rw [hbEq]
                exact hdxL
            · rw [hbEq]
              exact natToWords32_length ..
          · unfold MegaMaddBundle.outY
            split
            · split
              · rw [hbEq]
                exact natToWords32_length ..
              · rw [hbEq]
                exact hdyL
            · rw [hbEq]
              exact natToWords32_length ..
          · unfold MegaMaddBundle.outZ
            split
            · split
              · rw [hbEq]
                exact natToWords32_length ..
              · rw [hbEq]
                exact hdzL
            · rw [hbEq]
              exact natToWords32_length ..
        have hv2Rest : ∀ c ∈ (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
            b.outX b.outY b.outZ).c2Cmds, c.valid := by
          intro c hc
          rw [hbEq] at hc
          exact hv2D c (List.mem_append_right _ hc)
        obtain ⟨hRM, hRB, hR0, hR1, hR2, hR3⟩ :=
          ih n1' n2' hn1' hn2' b.outInf tgtBit b.outX b.outY b.outZ
            b.outX b.outX b.outY b.outZ houtSync hv2Rest
        have hc0MState : (c0MaddBodySpec dx dy dz false b.toC0).2 =
            (b.outX, b.outY, b.outZ, b.outInf) :=
          c0MaddBodySpec_snd_of_bundle b hbEq
        have hc1MState : (c1MaddBodySpec entry x2 dx (b.toC1 dx dz)).2 =
            (b.outX, b.outInf) := by
          unfold c1MaddBodySpec c1MaddRespSpec MegaMaddBundle.toC1 MegaMaddBundle.outX
            MegaMaddBundle.outInf
          by_cases hh0 : words32Nat b.s1.h = 0
          · by_cases hr0 : words32Nat b.s1.rW = 0
            · simp [hh0, hr0, MegaDblBundle.toC1]
            · simp [hh0, hr0, show b.x1 = dx from hbEq ▸ rfl]
          · simp [hh0]
        have hc2MState : (c2P1StepSpec tblYQ dx dy dz b.toC2 hbC2V).2 =
            (b.outX, b.outY, b.outZ) := by
          by_cases hh0 : words32Nat b.s1.h = 0
          · by_cases hr0 : words32Nat b.s1.rW = 0
            · have heq : b.toC2 = .maddDbl b.cmd b.s1.z1z1 b.dblB.x3 b.dblB.y3 := by
                unfold MegaMaddBundle.toC2
                simp [hh0, hr0]
              have hb' : (C2P1Cmd.maddDbl b.cmd b.s1.z1z1 b.dblB.x3 b.dblB.y3).valid := heq ▸ hbC2V
              rw [congrArg Prod.snd (c2P1StepSpec_congr tblYQ dx dy dz heq hbC2V hb')]
              have hdz3 : (c2DblBodySpec dx dy dz b.dblB.x3 b.dblB.y3).2 = b.dblB.z3 := by
                rw [hbEq]
                rfl
              unfold c2P1StepSpec MegaMaddBundle.outX MegaMaddBundle.outY MegaMaddBundle.outZ
              simp [hh0, hr0, hdz3]
            · have heq : b.toC2 = .maddInf b.cmd b.s1.z1z1 := by
                unfold MegaMaddBundle.toC2
                simp [hh0, hr0]
              have hb' : (C2P1Cmd.maddInf b.cmd b.s1.z1z1).valid := heq ▸ hbC2V
              rw [congrArg Prod.snd (c2P1StepSpec_congr tblYQ dx dy dz heq hbC2V hb')]
              unfold c2P1StepSpec MegaMaddBundle.outX MegaMaddBundle.outY MegaMaddBundle.outZ
              simp [hh0, hr0, show b.x1 = dx from hbEq ▸ rfl,
                show b.y1 = dy from hbEq ▸ rfl, show b.z1 = dz from hbEq ▸ rfl]
          · have heq : b.toC2 = .maddCont b.cmd b.s1.z1z1 b.s1.h b.s1.hh b.s2.x3 b.y3 := by
              unfold MegaMaddBundle.toC2
              simp [hh0]
            have hb' : (C2P1Cmd.maddCont b.cmd b.s1.z1z1 b.s1.h b.s1.hh b.s2.x3 b.y3).valid :=
              heq ▸ hbC2V
            rw [congrArg Prod.snd (c2P1StepSpec_congr tblYQ dx dy dz heq hbC2V hb')]
            have hz3Eq : natToWords32 8 (montMul (words32Nat b.s1.h) (words32Nat dz)) = b.z3 := by
              rw [hbEq]
              rfl
            unfold c2P1StepSpec MegaMaddBundle.outX MegaMaddBundle.outY MegaMaddBundle.outZ
            simp [hh0, hz3Eq]
        have hLoopM1 : ∀ (cmd : W32) (m : C0MaddData) (rest : List C0P1Cmd),
            (c0P1LoopSpec dx dy dz false (.madd cmd m :: rest)).1 =
              [.fifoPop 0 cmd, .fifoPush 2 cmd, .evSet 0x40#24] ++
              (c0MaddBodySpec dx dy dz false m).1 ++
              (c0P1LoopSpec (c0MaddBodySpec dx dy dz false m).2.1
                (c0MaddBodySpec dx dy dz false m).2.2.1
                (c0MaddBodySpec dx dy dz false m).2.2.2.1
                (c0MaddBodySpec dx dy dz false m).2.2.2.2 rest).1 := fun _ _ _ => rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hdresEq]
          dsimp only [dx, dy, dz] at hbEq
          rw [← hbEq]
          simp only [pOfAtoms_append, pOfAtoms, List.map_append, List.map_cons, List.map_nil,
            sPlanOfAtomKinds_append, sPlanOfAtomKinds, List.append_nil]
          exact pms_append (pms_append hDM hMM) hRM
        · rw [← hdresEq]
          dsimp only [dx, dy, dz] at hbEq
          rw [← hbEq]
          simp only [pOfAtoms_append, pOfAtoms, List.append_nil]
          exact bal_append (bal_append hDB hMB) hRB
        · rw [← hdresEq]
          dsimp only [dx, dy, dz] at hbEq
          rw [← hbEq, List.append_assoc, hD0, List.singleton_append, hLoopM1, hc0MState, hR0]
          have hbCmdEq : ((hw.zeroExtend 32 &&& 0x3f#32) <<< 2) ||| 2#32 = b.cmd := by
            rw [hbEq]
            rfl
          rw [hbCmdEq]
          change csOfPlan (pOfAtoms dres.2.2.2.2.1) 0 ++
            (([.fifoPop 0 b.cmd, .fifoPush 2 b.cmd, .evSet 0x40#24] ++
              (c0MaddBodySpec dx dy dz false b.toC0).1) ++
              (csOfPlan (pOfAtoms (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                b.outX b.outY b.outZ).atoms) 0 ++
                [.fifoPop 0 0#32, .fifoPush 2 0#32, .evSet 0x40#24])) =
            csOfPlan (pOfAtoms (dres.2.2.2.2.1 ++ [.madd entry x2 y2 dx dy dz b] ++
              (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                b.outX b.outY b.outZ).atoms)) 0 ++
              [.fifoPop 0 0#32, .fifoPush 2 0#32, .evSet 0x40#24]
          simp only [pOfAtoms_append, pOfAtoms, cs_append, hM0, List.append_nil, List.append_assoc]
        · rw [← hdresEq]
          dsimp only [dx, dy, dz] at hbEq
          rw [← hbEq]
          unfold c1ShamirComm
          rw [hpick]
          dsimp only
          rw [dite_eq_left hidx20, ← hx2Eq, hD1]
          dsimp only
          rw [hc1MState, hR1]
          change csOfPlan (pOfAtoms dres.2.2.2.2.1) 1 ++
            (c1MaddBodySpec entry x2 dx (b.toC1 dx dz)).1 ++
            csOfPlan (pOfAtoms (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
              b.outX b.outY b.outZ).atoms) 1 =
            csOfPlan (pOfAtoms (dres.2.2.2.2.1 ++ [.madd entry x2 y2 dx dy dz b] ++
              (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                b.outX b.outY b.outZ).atoms)) 1
          simp only [pOfAtoms_append, pOfAtoms, cs_append, hM1, List.append_nil, List.append_assoc]
        · have hL : dres.2.2.1 ++ [(mkMegaMadd entry x2 y2 dx dy dz).toC2] ++
              (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2'
                (mkMegaMadd entry x2 y2 dx dy dz).outInf tgtBit
                (mkMegaMadd entry x2 y2 dx dy dz).outX
                (mkMegaMadd entry x2 y2 dx dy dz).outY
                (mkMegaMadd entry x2 y2 dx dy dz).outZ).c2Cmds =
              dres.2.2.1 ++ (b.toC2 ::
                (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                  b.outX b.outY b.outZ).c2Cmds) := by
            rw [hbEq, List.append_assoc]
            rfl
          have hv2' : ∀ c ∈ dres.2.2.1 ++ (b.toC2 ::
              (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                b.outX b.outY b.outZ).c2Cmds), c.valid := hL ▸ hv2D
          rw [c2P1LoopComm_congr tblYQ x1 y1 z1 (hC2Eq.trans hL) hv2 hv2', hD2,
            c2P1LoopComm_cons]
          change csOfPlan (pOfAtoms dres.2.2.2.2.1) 2 ++
            ((c2P1StepSpec tblYQ dx dy dz b.toC2 hbC2V).1 ++
              c2P1LoopComm tblYQ (c2P1StepSpec tblYQ dx dy dz b.toC2 hbC2V).2.1
                (c2P1StepSpec tblYQ dx dy dz b.toC2 hbC2V).2.2.1
                (c2P1StepSpec tblYQ dx dy dz b.toC2 hbC2V).2.2.2 _ _) = _
          rw [hc2MState, hR2, ← hdresEq]
          dsimp only [dx, dy, dz] at hbEq
          rw [← hbEq]
          change csOfPlan (pOfAtoms dres.2.2.2.2.1) 2 ++
            ((c2P1StepSpec tblYQ dx dy dz b.toC2 hbC2V).1 ++
              (csOfPlan (pOfAtoms (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                b.outX b.outY b.outZ).atoms) 2 ++
                [.fifoPop 2 0#32, .fifoPush 1 0#32, .evSet 0x10#24, .halt])) =
            csOfPlan (pOfAtoms (dres.2.2.2.2.1 ++ [.madd entry x2 y2 dx dy dz b] ++
              (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                b.outX b.outY b.outZ).atoms)) 2 ++
              [.fifoPop 2 0#32, .fifoPush 1 0#32, .evSet 0x10#24, .halt]
          simp only [pOfAtoms_append, pOfAtoms, cs_append, hM2, List.append_nil, List.append_assoc]
        · rw [← hdresEq]
          dsimp only [dx, dy, dz] at hbEq
          rw [← hbEq, List.append_assoc, hD3]
          change csOfPlan (pOfAtoms dres.2.2.2.2.1) 3 ++
            c3P1LoopComm (b.toC3 dx dy dz ::
              (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                b.outX b.outY b.outZ).c3Cmds) =
            csOfPlan (pOfAtoms (dres.2.2.2.2.1 ++ [.madd entry x2 y2 dx dy dz b] ++
              (megaShamirBuild tblXQ tblYQ r1 r2 f' n1' n2' b.outInf tgtBit
                b.outX b.outY b.outZ).atoms)) 3 ++
              [.fifoPop 1 0#32, .evSet 0x20#24, .halt]
          simp only [pOfAtoms_append, pOfAtoms, cs_append, hM3, List.append_nil]
          cases hc3 : b.toC3 dx dy dz with
          | dbl _ _ _ _ =>
            unfold MegaMaddBundle.toC3 at hc3
            split at hc3
            · split at hc3
              · cases hc3
              · cases hc3
            · cases hc3
          | maddCont _ _ _ _ _ _ _ _ _ _ _ =>
            unfold c3P1LoopComm
            rw [hR3]
            simp only [List.append_assoc]
          | maddDbl _ _ _ _ _ _ _ _ _ =>
            unfold c3P1LoopComm
            rw [hR3]
            simp only [List.append_assoc]
          | maddInf _ _ _ _ _ _ =>
            unfold c3P1LoopComm
            rw [hR3]
            simp only [List.append_assoc]

private theorem megaBuildDbls_c0Out (k : Nat) (x1 y1 z1 : L32) (rest : List C0P1Cmd) :
    let res := megaBuildDbls x1 y1 z1 k
    (c0P1LoopSpec x1 y1 z1 false (res.1 ++ rest)).2 =
      (c0P1LoopSpec res.2.2.2.2.2.1 res.2.2.2.2.2.2.1 res.2.2.2.2.2.2.2 false rest).2 := by
  induction k generalizing x1 y1 z1 with
  | zero => rfl
  | succ m ih =>
    dsimp only [megaBuildDbls]
    obtain ⟨b, hbEq⟩ : ∃ b, b = mkMegaDbl x1 y1 z1 := ⟨_, rfl⟩
    have hstep : (c0DblBodySpec x1 y1 z1 b.toC0).2 = (b.x3, b.y3, b.z3) := by
      rw [hbEq]
      rfl
    have hih := ih b.x3 b.y3 b.z3
    rw [← hbEq]
    simp only [List.cons_append, c0P1LoopSpec, hstep]
    exact hih

public theorem megaShamirBuild_c0Out (tblXQ tblYQ : Fin 4 → L32) (r1 r2 : List WnafRec)
    (f n1 n2 : Nat) (isInf : Bool) (curPos : Nat) (x1 y1 z1 : L32) :
    let out := megaShamirBuild tblXQ tblYQ r1 r2 f n1 n2 isInf curPos x1 y1 z1
    (c0P1LoopSpec x1 y1 z1 isInf out.c0Cmds).2 = (out.outX, out.outY, out.outZ, out.outInf) := by
  induction f generalizing n1 n2 isInf curPos x1 y1 z1 with
  | zero =>
    cases isInf with
    | true => rfl
    | false =>
      dsimp only [megaShamirBuild]
      simpa [c0P1LoopSpec] using megaBuildDbls_c0Out curPos x1 y1 z1 []
  | succ f' ih =>
    dsimp only [megaShamirBuild]
    cases hpick : c1PickEntry r1 r2 n1 n2 with
    | none => rfl
    | some picked =>
      rcases picked with ⟨hw, n1', n2'⟩
      dsimp only
      cases isInf with
      | true =>
        simp only [↓reduceIte, c0P1LoopSpec]
        exact ih n1' n2' false (c1BitOfHw hw) _ _ constRPWords
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨dres, hdresEq⟩ : ∃ x, x = megaBuildDbls x1 y1 z1 (curPos - c1BitOfHw hw) := ⟨_, rfl⟩
        have hOutD := megaBuildDbls_c0Out (curPos - c1BitOfHw hw) x1 y1 z1
        rw [← hdresEq] at hOutD ⊢
        let dx := dres.2.2.2.2.2.1
        let dy := dres.2.2.2.2.2.2.1
        let dz := dres.2.2.2.2.2.2.2
        obtain ⟨b, hbEq⟩ : ∃ b, b = mkMegaMadd (hw.zeroExtend 32)
          (if h : c1IdxOfHw hw < 20 then c1XTableWord tblXQ (c1IdxOfHw hw) h else constRPWords)
          (if h : (((((hw.zeroExtend 32 &&& 0x3f#32) <<< 2) ||| 3#32).ushiftRight 2) &&&
            31#32).toNat < 20
           then c2LoadYWords tblYQ (((hw.zeroExtend 32 &&& 0x3f#32) <<< 2) ||| 3#32) h
           else constRPWords)
          dx dy dz := ⟨_, rfl⟩
        rw [← hbEq, List.append_assoc, hOutD]
        have hLoopM : ∀ (cmd : W32) (m : C0MaddData) (rest : List C0P1Cmd),
            (c0P1LoopSpec dx dy dz false (.madd cmd m :: rest)).2 =
              let r := c0MaddBodySpec dx dy dz false m
              (c0P1LoopSpec r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 rest).2 := by
          intro cmd m rest
          conv =>
            lhs
            unfold c0P1LoopSpec
        have hmState := c0MaddBodySpec_snd_of_bundle b hbEq
        rw [List.singleton_append, hLoopM]
        dsimp only
        rw [hmState]
        exact ih n1' n2' b.outInf (c1BitOfHw hw) b.outX b.outY b.outZ

public theorem wnafEnc_rec_bounds {w u : Nat} {rs : List WnafRec}
    (heq : rs = wnafEnc w u) (hw : 2 ≤ w) (hu : u < 2 ^ 256) :
    ∀ rec ∈ rs, rec.bitPos ≤ 256 ∧ rec.absVal < 2 ^ (w - 1) := by
  subst heq
  have h := wnafEnc_eval_and_bounds hw hu
  exact fun rec hr => ⟨h.2.2.1 rec hr, wnafOrdered_absVal_lt h.2.1 rec hr⟩

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
