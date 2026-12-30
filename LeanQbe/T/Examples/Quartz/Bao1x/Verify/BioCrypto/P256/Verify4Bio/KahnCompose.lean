/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnPlanAtoms

/-!
# 4-Core Lockstep Kahn Plan Composition (`P256.Verify4Bio.KahnCompose`)

Constructs Phase-2 plans, proves `PlanOk` and exact per-core projections for all 3 execution
paths of `p256_verify_mega`, and assembles `megaKahnSpec : MegaKahn4Spec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length)

/-! ## 4. Phase-2 Plan & Complete `megaPlan` / `PlanOk` Theorem -/

public section

noncomputable def pP3PostOf (mid : Plan) (verdict : W32) : Plan :=
  pSend 1 0 0 [0#32] ++ pSend 0 2 2 [0#32] ++ pSend 2 3 1 [0#32] ++ pEvClr 6 ++
  mid ++ pSend 0 1 0 [0#32] ++ pEpi verdict

noncomputable def pP3Post (r x1 z1 : L32) (isInf : Bool) : Plan × Fin 4 :=
  if isInf then
    (pP3PostOf [] 0#32, ⟨0, by decide⟩)
  else if words32Nat z1 = 0 then
    (pP3PostOf [] 0#32, ⟨0, by decide⟩)
  else
    let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
    let rM := natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords))
    let rZ2 := natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq))
    let pre :=
      pP0Mul01 (z1.drop 3) z1 ++ pFetch01 4#32 2#32 constR2PWords ++
      pP0Mul01 (r.drop 3) constR2PWords ++ pP0Mul01 (rM.drop 3) zsq
    if rZ2 = x1 then
      (pP3PostOf pre 1#32, ⟨1, by decide⟩)
    else
      let rPlusN := natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)
      if words32Nat r + n256 ≥ 2 ^ 256 then
        (pP3PostOf pre 0#32, ⟨1, by decide⟩)
      else
        let mid := pre ++ pFetch01 4#32 0#32 constPWords
        if words32Nat rPlusN < p256 then
          let r2M := natToWords32 8 (montMul (words32Nat rPlusN) (words32Nat constR2PWords))
          let r2Z2 := natToWords32 8 (montMul (words32Nat r2M) (words32Nat zsq))
          let post := mid ++ pP0Mul01 (rPlusN.drop 3) constR2PWords ++ pP0Mul01 (r2M.drop 3) zsq
          if r2Z2 = x1 then
            (pP3PostOf post 1#32, ⟨3, by decide⟩)
          else
            (pP3PostOf post 0#32, ⟨3, by decide⟩)
        else
          (pP3PostOf mid 0#32, ⟨2, by decide⟩)

noncomputable def megaInitFifos (inp : MegaInput) : Vec4 L32 :=
  ⟨inp.sWs ++ inp.rWs ++ inp.zWs, inp.qxWs ++ inp.qyWs, [], []⟩

noncomputable def megaPlan (inp : MegaInput) : Plan :=
  let b := mkMegaRunBundle inp
  if b.okBasic = 0#32 then
    pHdr inp b.okRs b.okBasic ++ pEpi 0#32
  else if b.okCurve = 0#32 then
    pHdr inp b.okRs b.okBasic ++ pP0AB inp b ++ pSend 0 1 0 [0#32, 0#32] ++ pEpi 0#32
  else
    pHdr inp b.okRs b.okBasic ++ pP0AB inp b ++ pP0C b (mkP0C inp) ++
    pOfAtoms b.atoms ++ (pP3Post inp.rWs b.outX b.outZ b.outInf).1

noncomputable def megaSPlan (inp : MegaInput) : SPlan :=
  let b := mkMegaRunBundle inp
  if b.okBasic = 0#32 then sPath1
  else if b.okCurve = 0#32 then sPath2
  else
    let idx := (pP3Post inp.rWs b.outX b.outZ b.outInf).2
    let post := match idx.val with
      | 0 => sP3Post0 | 1 => sP3Post1 | 2 => sP3Post2 | _ => sP3Post3
    sP3Pre ++ sPlanOfAtomKinds (b.atoms.map atomKindOf) ++ post

end

private theorem pP3Post_spec {r x1 z1 : L32} {isInf : Bool}
    (hr : r.length = 8) (hz : z1.length = 8) (stP2 : C1HelperState) :
    let res := pP3Post r x1 z1 isInf
    let postS := match res.2.val with
      | 0 => sP3Post0 | 1 => sP3Post1 | 2 => sP3Post2 | _ => sP3Post3
    let v := (c0Phase2Spec r x1 z1 isInf).2
    PlanMatchesShape res.1 postS ∧
    (∀ fid : FifoId,
      planPushVals res.1 fid = planPopVals res.1 fid ++ (if (2 : FifoId) = fid then [v] else [])) ∧
    csOfPlan res.1 0 =
      [.fifoPop 0 0#32, .fifoPush 2 0#32, .evSet 0x40#24] ++ (c0Phase2Spec r x1 z1 isInf).1 ∧
    csOfPlan res.1 1 =
      [.fifoPush 0 0#32] ++ c1WaitComm ++ (c1HelperLoopSpec stP2 (c1P2Ops r x1 z1 isInf)).1 ++
      [.evSet 8#24, .halt] ∧
    csOfPlan res.1 2 = [.fifoPop 2 0#32, .fifoPush 1 0#32, .evSet 0x10#24, .halt] ∧
    csOfPlan res.1 3 = [.fifoPop 1 0#32, .evSet 0x20#24, .halt] := by
  have hwrap : ∀ (mid : Plan) (midS : List SPlan) (ops1 : List C1HelperOp)
      (c0Pre : List BioIoOp) (v : W32),
      PlanMatchesShape mid midS.flatten → BalPlan mid →
      csOfPlan mid 0 = c0Pre →
      csOfPlan mid 1 = (c1HelperOpsComm stP2 ops1).1 →
      csOfPlan mid 2 = [] → csOfPlan mid 3 = [] →
      PlanMatchesShape (pP3PostOf mid v) (cP3PostOf midS).flatten ∧
      (∀ fid : FifoId,
        planPushVals (pP3PostOf mid v) fid =
          planPopVals (pP3PostOf mid v) fid ++ (if (2 : FifoId) = fid then [v] else [])) ∧
      csOfPlan (pP3PostOf mid v) 0 =
        [.fifoPop 0 0#32, .fifoPush 2 0#32, .evSet 0x40#24] ++
        (c0Pre ++ [.fifoPush 0 0#32] ++ c0EpiComm v) ∧
      csOfPlan (pP3PostOf mid v) 1 =
        [.fifoPush 0 0#32] ++ c1WaitComm ++ (c1HelperLoopSpec stP2 ops1).1 ++
        [.evSet 8#24, .halt] ∧
      csOfPlan (pP3PostOf mid v) 2 =
        [.fifoPop 2 0#32, .fifoPush 1 0#32, .evSet 0x10#24, .halt] ∧
      csOfPlan (pP3PostOf mid v) 3 =
        [.fifoPop 1 0#32, .evSet 0x20#24, .halt] := by
    intro mid midS ops1 c0Pre v hM hB h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pP3PostOf, cP3PostOf, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]
      exact pms_append (pms_send rfl) (pms_append (pms_send rfl) (pms_append (pms_send rfl)
        (pms_append (pms_evClr (by decide) (by decide)) (pms_append hM
          (pms_append (pms_send rfl) (pms_epi v))))))
    · intro fid
      have hbalPre : BalPlan
          (pSend 1 0 0 [0#32] ++ pSend 0 2 2 [0#32] ++ pSend 2 3 1 [0#32] ++ pEvClr 6 ++
           mid ++ pSend 0 1 0 [0#32]) :=
        bal_append (bal_append (bal_append (bal_append (bal_append (bal_send _ _ _ _) (bal_send _ _
          _ _))
          (bal_send _ _ _ _)) (bal_evClr 6)) hB) (bal_send _ _ _ _)
      unfold pP3PostOf
      rw [ppush_append, ppop_append, hbalPre fid, ppush_epi, ppop_epi, List.append_nil]
    · unfold pP3PostOf
      simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
        cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3),
        cs_send (by decide : (0 : CoreId) ≠ 1), h0, cs_epi_0]
      simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan, List.append_assoc]
    · unfold pP3PostOf
      rw [c1HelperLoopSpec_eq_opsComm]
      simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
        cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3),
        cs_send (by decide : (0 : CoreId) ≠ 1), h1, cs_epi_1]
      simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan,
        c1WaitComm, List.append_assoc]
    · unfold pP3PostOf
      simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
        cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3),
        cs_send (by decide : (0 : CoreId) ≠ 1), h2, cs_epi_2]
      simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]
    · unfold pP3PostOf
      simp only [cs_append, cs_send (by decide : (1 : CoreId) ≠ 0),
        cs_send (by decide : (0 : CoreId) ≠ 2), cs_send (by decide : (2 : CoreId) ≠ 3),
        cs_send (by decide : (0 : CoreId) ≠ 1), h3, cs_epi_3]
      simp [pEvClr, evSetter, evWaiter, evMask24OfBit, evMask32OfBit, csOfPlan]
  have hR2L : constR2PWords.length = 8 := by decide
  have hPL : constPWords.length = 8 := by decide
  cases isInf with
  | true =>
    simpa [pP3Post, c0Phase2Spec, c1P2Ops, sP3Post0, cP3Post0] using
      hwrap [] [] [] [] 0#32 pms_nil bal_nil rfl rfl rfl rfl
  | false =>
    by_cases hz0 : words32Nat z1 = 0
    · simpa [pP3Post, c0Phase2Spec, c1P2Ops, hz0, sP3Post0, cP3Post0] using
        hwrap [] [] [] [] 0#32 pms_nil bal_nil rfl rfl rfl rfl
    · let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
      let rM := natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords))
      let rZ2 := natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq))
      let pre := pP0Mul01 (z1.drop 3) z1 ++ pFetch01 4#32 2#32 constR2PWords ++
        pP0Mul01 (r.drop 3) constR2PWords ++ pP0Mul01 (rM.drop 3) zsq
      let preS : List SPlan := [sP0Mul01, sFetch01, sP0Mul01, sP0Mul01]
      let pre1 : List C1HelperOp := [.mul (z1.drop 3) z1, .ldConst ⟨2, by decide⟩,
        .mul (r.drop 3) constR2PWords, .mul (rM.drop 3) zsq]
      let pre0 := c0P0MulComm z1 z1 ++ c0FetchComm 4#32 2#32 constR2PWords ++
        c0P0MulComm r constR2PWords ++ c0P0MulComm rM zsq
      have hzsqL : zsq.length = 8 := natToWords32_length ..
      have hrML : rM.length = 8 := natToWords32_length ..
      have hpreM : PlanMatchesShape pre preS.flatten := by
        simp only [pre, preS, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.append_assoc]
        exact pms_append (pms_p0Mul01 (by simp [hz]) hz)
          (pms_append (pms_fetch01 _ _ hR2L)
            (pms_append (pms_p0Mul01 (by simp [hr]) hR2L)
              (pms_p0Mul01 (by simp [hrML]) hzsqL)))
      have hpreB : BalPlan pre :=
        bal_append (bal_append (bal_append (bal_p0Mul01 _ _) (bal_fetch01 _ _ _))
          (bal_p0Mul01 _ _)) (bal_p0Mul01 _ _)
      have hpre0 : csOfPlan pre 0 = pre0 := by
        simp [pre, pre0, cs_append, cs_p0Mul01_0, cs_fetch01_0, List.append_assoc]
      have hpre1 : csOfPlan pre 1 = (c1HelperOpsComm stP2 pre1).1 := by
        have hF2 : csOfPlan (pFetch01 4#32 2#32 constR2PWords) 1 =
            (c1HelperStepSpec stP2 (.ldConst ⟨2, by decide⟩)).1 := by
          simpa [c1P0ConstWords] using cs_fetch01_1_const stP2 ⟨2, by decide⟩
        simp [pre, pre1, cs_append, cs_p0Mul01_1 stP2, hF2,
          c1HelperOpsComm, c1HelperStepSpec, List.append_assoc]
      have hpre2 : csOfPlan pre 2 = [] := by
        simp [pre, cs_append, cs_p0Mul01_2, cs_fetch01_2]
      have hpre3 : csOfPlan pre 3 = [] := by
        simp [pre, cs_append, cs_p0Mul01_3, cs_fetch01_3]
      by_cases h1 : rZ2 = x1
      · simpa [pP3Post, c0Phase2Spec, c1P2Ops, hz0, h1, sP3Post1, cP3Post1, zsq, rM, rZ2,
          pre, preS, pre1, pre0] using
          hwrap pre preS pre1 pre0 1#32 hpreM hpreB hpre0 hpre1 hpre2 hpre3
      · let rPlusN := natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)
        by_cases h2 : words32Nat r + n256 ≥ 2 ^ 256
        · simpa [pP3Post, c0Phase2Spec, c1P2Ops, hz0, h1, h2, sP3Post1, cP3Post1, zsq, rM, rZ2,
            pre, preS, pre1, pre0] using
            hwrap pre preS pre1 pre0 0#32 hpreM hpreB hpre0 hpre1 hpre2 hpre3
        · let mid := pre ++ pFetch01 4#32 0#32 constPWords
          let midS := preS ++ [sFetch01]
          let mid1 := pre1 ++ [.ldConst ⟨0, by decide⟩]
          let mid0 := pre0 ++ c0FetchComm 4#32 0#32 constPWords
          have hmidM : PlanMatchesShape mid midS.flatten := by
            simp only [mid, midS, List.flatten_append, List.flatten_cons, List.flatten_nil,
              List.append_nil]
            exact pms_append hpreM (pms_fetch01 _ _ hPL)
          have hmidB : BalPlan mid := bal_append hpreB (bal_fetch01 _ _ _)
          have hmid0 : csOfPlan mid 0 = mid0 := by
            simp [mid, mid0, cs_append, hpre0, cs_fetch01_0]
          have hmid1 : csOfPlan mid 1 = (c1HelperOpsComm stP2 mid1).1 := by
            have hstPre : (c1HelperOpsComm stP2 pre1).2 = stP2 := rfl
            have hF0 : csOfPlan (pFetch01 4#32 0#32 constPWords) 1 =
                (c1HelperStepSpec stP2 (.ldConst ⟨0, by decide⟩)).1 := by
              simpa [c1P0ConstWords] using cs_fetch01_1_const stP2 ⟨0, by decide⟩
            simp [mid, mid1, cs_append, hpre1, c1HelperOpsComm_append, hstPre,
              hF0, c1HelperOpsComm, c1HelperStepSpec]
          have hmid2 : csOfPlan mid 2 = [] := by simp [mid, cs_append, hpre2, cs_fetch01_2]
          have hmid3 : csOfPlan mid 3 = [] := by simp [mid, cs_append, hpre3, cs_fetch01_3]
          by_cases h3 : words32Nat rPlusN < p256
          · let r2M := natToWords32 8 (montMul (words32Nat rPlusN) (words32Nat constR2PWords))
            let r2Z2 := natToWords32 8 (montMul (words32Nat r2M) (words32Nat zsq))
            let post := mid ++ pP0Mul01 (rPlusN.drop 3) constR2PWords ++ pP0Mul01 (r2M.drop 3) zsq
            let postS := midS ++ [sP0Mul01, sP0Mul01]
            let post1 := mid1 ++ [.mul (rPlusN.drop 3) constR2PWords, .mul (r2M.drop 3) zsq]
            let post0 := mid0 ++ c0P0MulComm rPlusN constR2PWords ++ c0P0MulComm r2M zsq
            have hrPNL : rPlusN.length = 8 := natToWords32_length ..
            have hr2ML : r2M.length = 8 := natToWords32_length ..
            have hpostM : PlanMatchesShape post postS.flatten := by
              simp only [post, postS, List.flatten_append, List.flatten_cons, List.flatten_nil,
                List.append_nil, List.append_assoc]
              exact pms_append hmidM (pms_append (pms_p0Mul01 (by simp [hrPNL]) hR2L)
                (pms_p0Mul01 (by simp [hr2ML]) hzsqL))
            have hpostB : BalPlan post :=
              bal_append (bal_append hmidB (bal_p0Mul01 _ _)) (bal_p0Mul01 _ _)
            have hpost0 : csOfPlan post 0 = post0 := by
              simp [post, post0, cs_append, hmid0, cs_p0Mul01_0, List.append_assoc]
            have hpost1 : csOfPlan post 1 = (c1HelperOpsComm stP2 post1).1 := by
              have hstMid : (c1HelperOpsComm stP2 mid1).2 = stP2 := rfl
              simp [post, post1, cs_append, hmid1, c1HelperOpsComm_append, hstMid,
                cs_p0Mul01_1 stP2, c1HelperOpsComm, c1HelperStepSpec, List.append_assoc]
            have hpost2 : csOfPlan post 2 = [] := by
              simp [post, cs_append, hmid2, cs_p0Mul01_2]
            have hpost3 : csOfPlan post 3 = [] := by
              simp [post, cs_append, hmid3, cs_p0Mul01_3]
            by_cases h4 : r2Z2 = x1
            · simpa [pP3Post, c0Phase2Spec, c1P2Ops, hz0, h1, h2, h3, h4, sP3Post3, cP3Post3,
                zsq, rM, rZ2, rPlusN, r2M, r2Z2, pre, preS, pre1, pre0, mid, midS, mid1, mid0,
                post, postS, post1, post0] using
                hwrap post postS post1 post0 1#32 hpostM hpostB hpost0 hpost1 hpost2 hpost3
            · simpa [pP3Post, c0Phase2Spec, c1P2Ops, hz0, h1, h2, h3, h4, sP3Post3, cP3Post3,
                zsq, rM, rZ2, rPlusN, r2M, r2Z2, pre, preS, pre1, pre0, mid, midS, mid1, mid0,
                post, postS, post1, post0] using
                hwrap post postS post1 post0 0#32 hpostM hpostB hpost0 hpost1 hpost2 hpost3
          · simpa [pP3Post, c0Phase2Spec, c1P2Ops, hz0, h1, h2, h3, sP3Post2, cP3Post2,
              zsq, rM, rZ2, rPlusN, pre, preS, pre1, pre0, mid, midS, mid1, mid0] using
              hwrap mid midS mid1 mid0 0#32 hmidM hmidB hmid0 hmid1 hmid2 hmid3

private theorem c2P1LoopComm_congr_tbl {t₁ t₂ : Fin 4 → L32} (ht : t₁ = t₂)
    {x₁ x₂ y₁ y₂ z₁ z₂ : L32} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    {cs₁ cs₂ : List C2P1Cmd} (hc : cs₁ = cs₂)
    (hv₁ : ∀ c ∈ cs₁, c.valid) (hv₂ : ∀ c ∈ cs₂, c.valid) :
    c2P1LoopComm t₁ x₁ y₁ z₁ cs₁ hv₁ = c2P1LoopComm t₂ x₂ y₂ z₂ cs₂ hv₂ := by
  subst ht hx hy hz hc
  rfl

private theorem megaBuildDbls_fz_len (x1 y1 z1 : L32) (k : Nat) (hz : z1.length = 8) :
    (megaBuildDbls x1 y1 z1 k).2.2.2.2.2.2.2.length = 8 := by
  induction k generalizing x1 y1 z1 with
  | zero => exact hz
  | succ m ih =>
    dsimp only [megaBuildDbls]
    exact ih _ _ _ (natToWords32_length ..)

private theorem megaMadd_outZ_len {entry : W32} {x2 y2 dx dy dz : L32}
    (b : MegaMaddBundle) (hbEq : b = mkMegaMadd entry x2 y2 dx dy dz) (hdz : dz.length = 8) :
    b.outZ.length = 8 := by
  have h1 : b.dblB.z3.length = 8 := by
    rw [hbEq]
    exact natToWords32_length ..
  have h2 : b.z1.length = 8 := by
    rw [hbEq]
    exact hdz
  have h3 : b.z3.length = 8 := by
    rw [hbEq]
    exact natToWords32_length ..
  unfold MegaMaddBundle.outZ
  split
  · split
    · exact h1
    · exact h2
  · exact h3

private theorem megaShamirBuild_outZ_len (tblXQ tblYQ : Fin 4 → L32) (r1 r2 : List WnafRec)
    (f n1 n2 : Nat) (isInf : Bool) (curPos : Nat) (x1 y1 z1 : L32) (hz : z1.length = 8) :
    (megaShamirBuild tblXQ tblYQ r1 r2 f n1 n2 isInf curPos x1 y1 z1).outZ.length = 8 := by
  induction f generalizing n1 n2 isInf curPos x1 y1 z1 with
  | zero =>
    cases isInf with
    | true => exact hz
    | false =>
      dsimp only [megaShamirBuild]
      exact megaBuildDbls_fz_len x1 y1 z1 curPos hz
  | succ f' ih =>
    dsimp only [megaShamirBuild]
    cases hpick : c1PickEntry r1 r2 n1 n2 with
    | none => exact hz
    | some picked =>
      rcases picked with ⟨hw, n1', n2'⟩
      dsimp only
      cases isInf with
      | true => exact ih n1' n2' false _ _ _ constRPWords (by decide)
      | false =>
        obtain ⟨dres, hdresEq⟩ : ∃ x, x = megaBuildDbls x1 y1 z1 (curPos - c1BitOfHw hw) := ⟨_, rfl⟩
        have hdz : dres.2.2.2.2.2.2.2.length = 8 := by
          rw [hdresEq]
          exact megaBuildDbls_fz_len x1 y1 z1 _ hz
        rw [← hdresEq]
        obtain ⟨b, hbEq⟩ : ∃ b, b = mkMegaMadd (hw.zeroExtend 32)
          (if h : c1IdxOfHw hw < 20 then c1XTableWord tblXQ (c1IdxOfHw hw) h else constRPWords)
          (if h : (((((hw.zeroExtend 32 &&& 0x3f#32) <<< 2) ||| 3#32).ushiftRight 2) &&&
            31#32).toNat < 20
           then c2LoadYWords tblYQ (((hw.zeroExtend 32 &&& 0x3f#32) <<< 2) ||| 3#32) h
           else constRPWords)
          dres.2.2.2.2.2.1 dres.2.2.2.2.2.2.1 dres.2.2.2.2.2.2.2 := ⟨_, rfl⟩
        rw [← hbEq]
        exact ih n1' n2' b.outInf _ b.outX b.outY b.outZ (megaMadd_outZ_len b hbEq hdz)

private theorem p0cSlots_all_len_of {qxM qyM dP : L32} {sInit : C0Slots} {p : P0CSlots}
    (hp : p = mkP0CSlots qxM qyM dP sInit)
    (hqx : qxM.length = 8) (hqy : qyM.length = 8) (hdP : dP.length = 8)
    (hs : ∀ i, (sInit i).length = 8) :
    (∀ i, (p.sN1 i).length = 8) ∧ (∀ i, (p.sN2 i).length = 8) ∧
    (∀ i, (p.sN3 i).length = 8) := by
  subst hp
  have h := p0cSlots_all_len hqx hqy hdP hs
  exact ⟨h.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private theorem c1P0COps_eq_ofP {qxM qyM dP : L32} {sInit : C0Slots} {p : P0CSlots}
    (hp : p = mkP0CSlots qxM qyM dP sInit) :
    c1P0COps qxM qyM dP sInit = c1P0COpsOfP qxM dP p := by
  subst hp
  rfl

private theorem c0Phase0CZFinal_eq_p0c (qxM qyM dP : L32) (sInit : C0Slots) (p : P0CSlots)
    (hp : p = mkP0CSlots qxM qyM dP sInit) :
    c0Phase0CZFinal qxM qyM = p.sZ2 ⟨4, by decide⟩ :=
  (c0Phase0C_zFinal_eq qxM qyM dP constRPWords constRPWords sInit).symm.trans
    (congrArg (fun x => x.2.1)
      (c0Phase0CSpec_eq_mkP0CSlots_full qxM qyM dP constRPWords constRPWords sInit p hp))

private theorem megaInitFifos_0 (inp : MegaInput) :
    (megaInitFifos inp).get 0 = inp.sWs ++ inp.rWs ++ inp.zWs := rfl
private theorem megaInitFifos_1 (inp : MegaInput) :
    (megaInitFifos inp).get 1 = inp.qxWs ++ inp.qyWs := rfl
private theorem megaInitFifos_2 (inp : MegaInput) : (megaInitFifos inp).get 2 = [] := rfl
private theorem megaInitFifos_3 (inp : MegaInput) : (megaInitFifos inp).get 3 = [] := rfl

private theorem megaInitN_of_valid {inp : MegaInput} (hv : inp.valid) :
    (⟨((megaInitFifos inp).get 0).length, ((megaInitFifos inp).get 1).length,
      ((megaInitFifos inp).get 2).length, ((megaInitFifos inp).get 3).length⟩ : Vec4 Nat) =
      megaInitN := by
  rcases hv with ⟨hsL, hrL, hzL, hqxL, hqyL⟩
  simp [megaInitFifos, megaInitN, Vec4.get, hsL, hrL, hzL, hqxL, hqyL]

private theorem megaPlan_path1 {inp : MegaInput} (hv : inp.valid)
    (hB0 : (mkMegaRunBundle inp).okBasic = 0#32) :
    let b := mkMegaRunBundle inp
    let bv := mkMegaRunBundle_valid_and_verdict hv
    PlanOk (megaPlan inp) (megaSPlan inp) (megaInitFifos inp)
      (MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs) ∧
    csOfPlan (megaPlan inp) 0 = (c0MainSpec b.d0).1 ∧
    (∀ st0 stP2, csOfPlan (megaPlan inp) 1 = c1MainComm b.d1 st0 stP2) ∧
    csOfPlan (megaPlan inp) 2 = c2MainComm b.d2 bv.2.2.2.2.1 ∧
    csOfPlan (megaPlan inp) 3 = c3MainComm b.d3 := by
  intro b bv
  obtain ⟨hHM, hH0, hH1, hH2, hH3, hHc0, hHc1, hHc2, hHc3⟩ := pHdr_spec hv b.okRs b.okBasic
  have hB0d0 : b.d0.okBasic = 0#32 := hB0
  have hB0d1 : b.d1.okBasic = 0#32 := hB0
  have hB0d3 : b.d3.okBasic = 0#32 := hB0
  have hOkB2 : ((if words32Nat b.d2.qx < p256 then 1#32 else 0#32) &&&
      (if words32Nat b.d2.qy < p256 then 1#32 else 0#32)) &&& b.d2.okRs = b.okBasic := rfl
  have hP : megaPlan inp = pHdr inp b.okRs b.okBasic ++ pEpi 0#32 := by
    unfold megaPlan
    exact ite_eq_left hB0
  have hS : megaSPlan inp = sPath1 := by
    unfold megaSPlan
    exact ite_eq_left hB0
  have hVer0 : MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs = 0#32 := by
    rw [← bv.2.2.2.2.2.2]
    unfold c0MainSpec
    rw [ite_eq_left hB0d0]
  have hAny := countAny_of_noAny_epi noAny_cHdr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, hS, hVer0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sPath1, cPath1, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact pms_append hHM (pms_epi 0#32)
    · rw [megaInitN_of_valid hv]
      exact sPlanOk_path1
    · rw [megaInitFifos_0, ppush_append, ppop_append, ppush_epi, ppop_epi]
      simpa using hH0
    · rw [megaInitFifos_1, ppush_append, ppop_append, ppush_epi, ppop_epi]
      simpa using hH1
    · rw [megaInitFifos_2, ppush_append, ppop_append, ppush_epi, ppop_epi, hH2]
      simp
    · rw [megaInitFifos_3, ppush_append, ppop_append, ppush_epi, ppop_epi, hH3]
      simp
    · simpa [sPath1, cPath1, List.flatten_append] using hAny.1
    · simpa [sPath1, cPath1, List.flatten_append] using hAny.2
  · rw [hP]
    unfold c0MainSpec
    rw [ite_eq_left hB0d0, cs_append, hHc0, cs_epi_0]
    rfl
  · intro st0 stP2
    rw [hP]
    unfold c1MainComm
    rw [ite_eq_left hB0d1, cs_append, hHc1, cs_epi_1]
    rfl
  · rw [hP]
    unfold c2MainComm
    dsimp only
    rw [hOkB2, ite_eq_left hB0, cs_append, hHc2, cs_epi_2]
    simp [b, mkMegaRunBundle, List.append_assoc]
  · rw [hP]
    unfold c3MainComm
    rw [ite_eq_left hB0d3, cs_append, hHc3, cs_epi_3]
    rfl

private theorem megaPlan_path2 {inp : MegaInput} (hv : inp.valid)
    (hB0 : (mkMegaRunBundle inp).okBasic ≠ 0#32) (hC0 : (mkMegaRunBundle inp).okCurve = 0#32) :
    let b := mkMegaRunBundle inp
    let bv := mkMegaRunBundle_valid_and_verdict hv
    PlanOk (megaPlan inp) (megaSPlan inp) (megaInitFifos inp)
      (MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs) ∧
    csOfPlan (megaPlan inp) 0 = (c0MainSpec b.d0).1 ∧
    (∀ st0 stP2, csOfPlan (megaPlan inp) 1 = c1MainComm b.d1 st0 stP2) ∧
    csOfPlan (megaPlan inp) 2 = c2MainComm b.d2 bv.2.2.2.2.1 ∧
    csOfPlan (megaPlan inp) 3 = c3MainComm b.d3 := by
  intro b bv
  obtain ⟨hHM, hH0, hH1, hH2, hH3, hHc0, hHc1, hHc2, hHc3⟩ := pHdr_spec hv b.okRs b.okBasic
  obtain ⟨hABM, hABB, hAB0, hAB1, hAB2, hAB3⟩ := pP0AB_spec hv hB0 c1DummySt
  have hB0d0 : b.d0.okBasic ≠ 0#32 := hB0
  have hB0d1 : b.d1.okBasic ≠ 0#32 := hB0
  have hB0d3 : b.d3.okBasic ≠ 0#32 := hB0
  have hC0d1 : b.d1.okCurve = 0#32 := hC0
  have hC0d2 : b.d2.okCurve = 0#32 := hC0
  have hC0d3 : b.d3.okCurve = 0#32 := hC0
  have hOkB2 : ((if words32Nat b.d2.qx < p256 then 1#32 else 0#32) &&&
      (if words32Nat b.d2.qy < p256 then 1#32 else 0#32)) &&& b.d2.okRs = b.okBasic := rfl
  have hqxSafe : mkQxSafe inp = inp.qxWs := by
    unfold mkQxSafe
    exact ite_eq_right hB0
  have hqySafe : mkQySafe inp = inp.qyWs := by
    unfold mkQySafe
    exact ite_eq_right hB0
  have hqxMEq : b.qxM =
      natToWords32 8 (montMul (words32Nat b.d0.qx) (words32Nat constR2PWords)) := rfl
  have hqyMEq : b.qyM =
      natToWords32 8 (montMul (words32Nat b.d0.qy) (words32Nat constR2PWords)) := rfl
  obtain ⟨rOn, hrOn⟩ : ∃ x, x = c0BcProgSpec c0BcOncurve (c0OnBSlots b.qxM b.qyM) := ⟨_, rfl⟩
  have hokCurveEq : b.okCurve =
      if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then 1#32 else 0#32 := by
    rw [hrOn]
    change mkOkCurve inp = _
    unfold mkOkCurve
    exact ite_eq_right hB0
  have hnoOvlB : ∀ op ∈ c1P0BOps inp.qxWs inp.qyWs b.qxM b.qyM, ∀ sl, op ≠ .ldOvl sl := by
    intro op hop sl
    unfold c1P0BOps at hop
    rcases List.mem_append.mp hop with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl <;> intro hc <;> cases hc
    · obtain ⟨_, _, rfl⟩ := c1OpsOfBcProg_only_mul _ _ op h2
      intro hc
      cases hc
  have hP : megaPlan inp =
      pHdr inp b.okRs b.okBasic ++ pP0AB inp b ++ pSend 0 1 0 [0#32, 0#32] ++ pEpi 0#32 := by
    unfold megaPlan
    rw [ite_eq_right hB0, ite_eq_left hC0]
  have hS : megaSPlan inp = sPath2 := by
    unfold megaSPlan
    rw [ite_eq_right hB0, ite_eq_left hC0]
  have hVer0 : MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs = 0#32 := by
    rw [← bv.2.2.2.2.2.2, c0MainSpec_eq_ok b.d0 hB0d0 b.qxM b.qyM rOn hqxMEq hqyMEq hrOn]
    unfold c0MainSpecOk
    dsimp only
    rw [← hokCurveEq, ite_eq_left hC0]
  have hNoA : NoAnyS ((cHdr ++ cP0AB).flatten ++ sSend 0 1 0 2) := by
    rw [List.flatten_append]
    exact noAny_append (noAny_append noAny_cHdr noAny_cP0AB) (noAny_sSend _ _ _ _)
  have hAny := countAny_of_noAny_epi hNoA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, hS, hVer0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sPath2, cPath2, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc]
      exact pms_append hHM (pms_append hABM (pms_append (pms_send rfl) (pms_epi 0#32)))
    · rw [megaInitN_of_valid hv]
      exact sPlanOk_path2
    · rw [megaInitFifos_0, ppush_append, ppush_append, ppush_append, ppop_append, ppop_append,
        ppop_append, hABB 0, ppush_send, ppop_send, ppush_epi, ppop_epi]
      simp only [show (2 : FifoId) ≠ 0 by decide, ↓reduceIte, List.append_nil,
        ← List.append_assoc, hH0]
      simp only [List.append_assoc]
      rfl
    · rw [megaInitFifos_1, ppush_append, ppush_append, ppush_append, ppop_append, ppop_append,
        ppop_append, hABB 1, ppush_send, ppop_send, ppush_epi, ppop_epi]
      simp only [show (0 : FifoId) ≠ 1 by decide, show (2 : FifoId) ≠ 1 by decide, ↓reduceIte,
        List.append_nil, ← List.append_assoc, hH1]
      rfl
    · rw [megaInitFifos_2, ppush_append, ppush_append, ppush_append, ppop_append, ppop_append,
        ppop_append, hH2, hABB 2, ppush_send, ppop_send, ppush_epi, ppop_epi]
      simp only [show (0 : FifoId) ≠ 2 by decide, ↓reduceIte, List.nil_append, List.append_nil,
        List.append_assoc]
      rfl
    · rw [megaInitFifos_3, ppush_append, ppush_append, ppush_append, ppop_append, ppop_append,
        ppop_append, hH3, hABB 3, ppush_send, ppop_send, ppush_epi, ppop_epi]
      simp only [show (0 : FifoId) ≠ 3 by decide, show (2 : FifoId) ≠ 3 by decide, ↓reduceIte,
        List.nil_append, List.append_nil]
      rfl
    · simpa [sPath2, cPath2, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc] using hAny.1
    · simpa [sPath2, cPath2, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc] using hAny.2
  · rw [hP, c0MainSpec_eq_ok b.d0 hB0d0 b.qxM b.qyM rOn hqxMEq hqyMEq hrOn]
    unfold c0MainSpecOk
    dsimp only
    rw [← hokCurveEq, ite_eq_left hC0]
    simp only [cs_append, hHc0, cs_send (by decide : (0 : CoreId) ≠ 1), cs_epi_0]
    rw [show csOfPlan (pP0AB inp b) 0 = _ from hAB0, ← hrOn]
    have hqxD : b.d0.qx = inp.qxWs := hqxSafe
    have hqyD : b.d0.qy = inp.qyWs := hqySafe
    have hOkRsD : ((if 1 ≤ words32Nat b.d0.s ∧ words32Nat b.d0.s < n256 then 1#32 else 0#32) &&&
        (if 1 ≤ words32Nat b.d0.r ∧ words32Nat b.d0.r < n256 then 1#32 else 0#32)) = b.okRs := rfl
    have hzD : (if words32Nat b.d0.z < n256 then b.d0.z
        else natToWords32 8 (words32Nat b.d0.z - n256)) = b.zMod := rfl
    have hsD : b.d0.s = inp.sWs := rfl
    have hrD : b.d0.r = inp.rWs := rfl
    have hz0D : b.d0.z = inp.zWs := rfl
    have hB0Eq : b.d0.okBasic = b.okBasic := rfl
    rw [hOkRsD, hzD, hqxD, hqyD, hsD, hrD, hz0D, hB0Eq]
    simp only [↓reduceIte, show (1 : CoreId) ≠ 0 by decide, List.append_nil, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append, List.append_assoc]
    rfl
  · intro st0 stP2
    rw [hP]
    unfold c1MainComm
    rw [ite_eq_right hB0d1]
    dsimp only
    rw [ite_eq_left hC0d1]
    have hp0Eq : b.d1.p0Ops = c1P0BOps inp.qxWs inp.qyWs b.qxM b.qyM := by
      change (if b.okBasic = 0#32 then [] else if b.okCurve = 0#32 then _ else _) = _
      rw [ite_eq_right hB0, ite_eq_left hC0, hqxSafe, hqySafe]
      rfl
    have hind := c1HelperOpsComm_noOvl_indep _ hnoOvlB c1DummySt st0
    rw [hp0Eq, c1HelperLoopSpec_eq_opsComm]
    simp only [cs_append, hHc1, cs_send (by decide : (0 : CoreId) ≠ 1), cs_epi_1, hC0d1]
    rw [show csOfPlan (pP0AB inp b) 1 = _ from hAB1, hind]
    simp only [show (0 : CoreId) ≠ 1 by decide, ↓reduceIte, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append, List.append_assoc]
    rfl
  · rw [hP]
    unfold c2MainComm
    dsimp only
    rw [hOkB2, ite_eq_right hB0, dite_eq_left hC0d2]
    simp only [cs_append, hHc2, cs_send (by decide : (0 : CoreId) ≠ 1), cs_epi_2]
    rw [show csOfPlan (pP0AB inp b) 2 = _ from hAB2]
    have hqx2 : b.d2.qx = inp.qxWs := rfl
    have hqy2 : b.d2.qy = inp.qyWs := rfl
    have hs2 : b.d2.s = inp.sWs := rfl
    have hr2 : b.d2.r = inp.rWs := rfl
    have hz2 : b.d2.z = b.zMod := rfl
    have hu12 : b.d2.u1 = b.u1 := rfl
    have hu22 : b.d2.u2 = b.u2 := rfl
    have hok2 : b.d2.okRs = b.okRs := rfl
    have hcur2 : b.d2.okCurve = b.okCurve := rfl
    rw [hqx2, hqy2, hs2, hr2, hz2, hu12, hu22, hok2, hcur2]
    simp only [show (0 : CoreId) ≠ 2 by decide, show (1 : CoreId) ≠ 2 by decide, ↓reduceIte,
      List.append_nil, List.append_assoc]
    rfl
  · rw [hP]
    unfold c3MainComm
    rw [ite_eq_right hB0d3, ite_eq_left hC0d3]
    simp only [cs_append, hHc3, cs_send (by decide : (0 : CoreId) ≠ 1), cs_epi_3]
    rw [show csOfPlan (pP0AB inp b) 3 = _ from hAB3]
    have hs3 : b.d3.s = inp.sWs := rfl
    have hr3 : b.d3.r = inp.rWs := rfl
    have hz3 : b.d3.zMod = b.zMod := rfl
    have hok3 : b.d3.okBasic = b.okBasic := rfl
    have hcur3 : b.d3.okCurve = b.okCurve := rfl
    have hu13 : natToWords32 8 (ordMul (words32Nat b.zMod) (ordInvChain (words32Nat inp.sWs))) =
        b.u1 := rfl
    have hu23 : natToWords32 8 (ordMul (words32Nat inp.rWs) (ordInvChain (words32Nat inp.sWs))) =
        b.u2 := rfl
    rw [hs3, hr3, hz3, hok3, hcur3, hu13, hu23]
    simp only [show (0 : CoreId) ≠ 3 by decide, show (1 : CoreId) ≠ 3 by decide, ↓reduceIte,
      List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
    rfl

private theorem megaPlan_path3 {inp : MegaInput} (hv : inp.valid)
    (hB0 : (mkMegaRunBundle inp).okBasic ≠ 0#32) (hC0 : (mkMegaRunBundle inp).okCurve ≠ 0#32) :
    let b := mkMegaRunBundle inp
    let bv := mkMegaRunBundle_valid_and_verdict hv
    PlanOk (megaPlan inp) (megaSPlan inp) (megaInitFifos inp)
      (MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs) ∧
    csOfPlan (megaPlan inp) 0 = (c0MainSpec b.d0).1 ∧
    (∀ st0 stP2, csOfPlan (megaPlan inp) 1 = c1MainComm b.d1 st0 stP2) ∧
    csOfPlan (megaPlan inp) 2 = c2MainComm b.d2 bv.2.2.2.2.1 ∧
    csOfPlan (megaPlan inp) 3 = c3MainComm b.d3 := by
  intro b bv
  have hrL : inp.rWs.length = 8 := hv.2.1
  obtain ⟨hHM, hH0, hH1, hH2, hH3, hHc0, hHc1, hHc2, hHc3⟩ := pHdr_spec hv b.okRs b.okBasic
  obtain ⟨hABM, hABB, hAB0, hAB1, hAB2, hAB3⟩ := pP0AB_spec hv hB0 c1DummySt
  obtain ⟨h0CM, h0CB, h0C0, h0C1, h0C2, h0C3⟩ := pP0C_spec hv hB0 hC0 c1DummySt
  have hB0d0 : b.d0.okBasic ≠ 0#32 := hB0
  have hB0d1 : b.d1.okBasic ≠ 0#32 := hB0
  have hB0d3 : b.d3.okBasic ≠ 0#32 := hB0
  have hC0d1 : b.d1.okCurve ≠ 0#32 := hC0
  have hC0d2 : b.d2.okCurve ≠ 0#32 := hC0
  have hC0d3 : b.d3.okCurve ≠ 0#32 := hC0
  have hnotBC : ¬ (mkOkBasic inp = 0#32 ∨ mkOkCurve inp = 0#32) := fun h => h.elim hB0 hC0
  have hOkB2 : ((if words32Nat b.d2.qx < p256 then 1#32 else 0#32) &&&
      (if words32Nat b.d2.qy < p256 then 1#32 else 0#32)) &&& b.d2.okRs = b.okBasic := rfl
  have hqxSafe : mkQxSafe inp = inp.qxWs := by
    unfold mkQxSafe
    exact ite_eq_right hB0
  have hqySafe : mkQySafe inp = inp.qyWs := by
    unfold mkQySafe
    exact ite_eq_right hB0
  have hqxMEq : b.qxM =
      natToWords32 8 (montMul (words32Nat b.d0.qx) (words32Nat constR2PWords)) := rfl
  have hqyMEq : b.qyM =
      natToWords32 8 (montMul (words32Nat b.d0.qy) (words32Nat constR2PWords)) := rfl
  obtain ⟨rOn, hrOn⟩ : ∃ x, x = c0BcProgSpec c0BcOncurve (c0OnBSlots b.qxM b.qyM) := ⟨_, rfl⟩
  have hokCurveEq : b.okCurve =
      if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then 1#32 else 0#32 := by
    rw [hrOn]
    change mkOkCurve inp = _
    unfold mkOkCurve
    exact ite_eq_right hB0
  have hnoOvlB : ∀ op ∈ c1P0BOps inp.qxWs inp.qyWs b.qxM b.qyM, ∀ sl, op ≠ .ldOvl sl := by
    intro op hop sl
    unfold c1P0BOps at hop
    rcases List.mem_append.mp hop with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl <;> intro hc <;> cases hc
    · obtain ⟨_, _, rfl⟩ := c1OpsOfBcProg_only_mul _ _ op h2
      intro hc
      cases hc
  have hp0cDef : mkP0C inp = mkP0CSlots b.qxM b.qyM b.dP rOn.2 := by
    rw [hrOn]
    rfl
  have hP0cEq := c0Phase0CSpec_eq_mkP0CSlots_full b.qxM b.qyM b.dP b.u1 b.u2
    rOn.2 (mkP0C inp) hp0cDef
  obtain ⟨r1, hr1Eq⟩ : ∃ x, x = wnafEnc 6 (words32Nat (mkU1 inp)) := ⟨_, rfl⟩
  obtain ⟨r2, hr2Eq⟩ : ∃ x, x = wnafEnc 4 (words32Nat (mkU2 inp)) := ⟨_, rfl⟩
  have hidx1 : ∀ rec ∈ r1, rec.bitPos ≤ 256 ∧ rec.absVal < 32 :=
    wnafEnc_rec_bounds hr1Eq (by decide) (words32Nat_lt_pow256 (natToWords32_length ..))
  have hidx2 : ∀ rec ∈ r2, rec.bitPos ≤ 256 ∧ rec.absVal < 8 :=
    wnafEnc_rec_bounds hr2Eq (by decide) (words32Nat_lt_pow256 (natToWords32_length ..))
  have hP0cLens : (∀ i, ((mkP0C inp).sN1 i).length = 8) ∧
      (∀ i, ((mkP0C inp).sN2 i).length = 8) ∧ (∀ i, ((mkP0C inp).sN3 i).length = 8) := by
    have hOnL : ∀ i : Fin 8, (rOn.2 i).length = 8 := by
      rw [hrOn]
      exact c0BcProgSpec_len _ _ (c0OnBSlots_len (natToWords32_length ..) (natToWords32_length ..))
    have hdPL : b.dP.length = 8 := by
      change (mkDP inp).length = 8
      unfold mkDP
      split
      · decide
      · exact natToWords32_length ..
    exact p0cSlots_all_len_of hp0cDef (natToWords32_length ..) (natToWords32_length ..) hdPL hOnL
  have htblXL : ∀ j : Fin 4, (mkTblXQ inp j).length = 8 := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact natToWords32_length ..
    | 1, _ => exact hP0cLens.1 ⟨2, by decide⟩
    | 2, _ => exact hP0cLens.2.1 ⟨2, by decide⟩
    | 3, _ => exact hP0cLens.2.2 ⟨2, by decide⟩
  have htblYL : ∀ j : Fin 4, (mkTblYQ inp j).length = 8 := by
    intro ⟨k, hk⟩
    have hd2V := bv.2.2.2.2.1
    match k, hk with
    | 0, _ => exact hd2V.2.2.2.2.2.2.2.2.2.1
    | 1, _ => exact hd2V.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 2, _ => exact hd2V.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 3, _ => exact hd2V.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨shB, hshBEq⟩ : ∃ x, x = megaShamirBuild (mkTblXQ inp) (mkTblYQ inp) r1 r2
      (r1.length + r2.length) r1.length r2.length true 0 (mkU1 inp) (mkU2 inp)
      ((mkP0C inp).sN1 ⟨2, by decide⟩) := ⟨_, rfl⟩
  have hShOutEq : mkShOut inp = shB := by
    rw [hshBEq]
    unfold mkShOut
    dsimp only
    rw [← hr1Eq, ← hr2Eq]
    exact ite_eq_right hnotBC
  have hAtomsEq : b.atoms = shB.atoms := congrArg ShamirBuildOut.atoms hShOutEq
  have hC0CmdsEq : b.d0.cmds = shB.c0Cmds := congrArg ShamirBuildOut.c0Cmds hShOutEq
  have hC1StepsEq : b.d1.steps = shB.c1Steps := congrArg ShamirBuildOut.c1Steps hShOutEq
  have hC1TailEq : b.d1.tailDbls = shB.c1TailDbls := congrArg ShamirBuildOut.c1TailDbls hShOutEq
  have hC2CmdsEq : b.d2.cmds = shB.c2Cmds := congrArg ShamirBuildOut.c2Cmds hShOutEq
  have hC3CmdsEq : b.d3.cmds = shB.c3Cmds := congrArg ShamirBuildOut.c3Cmds hShOutEq
  have hOutXEq : b.outX = shB.outX := congrArg ShamirBuildOut.outX hShOutEq
  have hOutYEq : b.outY = shB.outY := congrArg ShamirBuildOut.outY hShOutEq
  have hOutZEq : b.outZ = shB.outZ := congrArg ShamirBuildOut.outZ hShOutEq
  have hOutInfEq : b.outInf = shB.outInf := congrArg ShamirBuildOut.outInf hShOutEq
  have hv2Cmds : ∀ c ∈ shB.c2Cmds, c.valid := by
    rw [← hC2CmdsEq]
    exact (bv.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hC0d2).2.1
  have hShAll := megaShamirBuild_plan_spec (mkTblXQ inp) (mkTblYQ inp) r1 r2 htblXL htblYL
    hidx1 hidx2 (r1.length + r2.length) r1.length r2.length
    (Nat.le_refl _) (Nat.le_refl _) true 0 (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2, by decide⟩)
    [] inp.qxWs inp.qyWs b.zFinal (fun h => by cases h)
  rw [← hshBEq] at hShAll
  obtain ⟨hShM, hShB, hSh0, hSh1, hSh2, hSh3⟩ := hShAll hv2Cmds
  have hOutEq : (c0P1LoopSpec (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2, by decide⟩) true
      b.d0.cmds).2 = (b.outX, b.outY, b.outZ, b.outInf) := by
    have h := megaShamirBuild_c0Out (mkTblXQ inp) (mkTblYQ inp) r1 r2
      (r1.length + r2.length) r1.length r2.length true 0 (mkU1 inp) (mkU2 inp)
      ((mkP0C inp).sN1 ⟨2, by decide⟩)
    rw [← hshBEq] at h
    rw [hC0CmdsEq, hOutXEq, hOutYEq, hOutZEq, hOutInfEq]
    exact h
  have hOutZL : b.outZ.length = 8 := by
    rw [hOutZEq, hshBEq]
    exact megaShamirBuild_outZ_len (mkTblXQ inp) (mkTblYQ inp) r1 r2
      (r1.length + r2.length) r1.length r2.length true 0 (mkU1 inp) (mkU2 inp)
      ((mkP0C inp).sN1 ⟨2, by decide⟩) (hP0cLens.1 ⟨2, by decide⟩)
  obtain ⟨hPM, hPB, hP0, hP1, hP2, hP3⟩ :=
    pP3Post_spec (x1 := b.outX) (isInf := b.outInf) hrL hOutZL c1DummySt
  have hP0cD0 : c0Phase0CSpec b.qxM b.qyM b.d0.dP b.d0.u1 b.d0.u2 rOn.2 =
      (c0Phase0COpsOf b.qxM b.qyM b.dP b.u1 b.u2 (mkP0C inp),
       (mkP0C inp).sZ2 ⟨4, by decide⟩,
       (mkP0C inp).sN3 ⟨2, by decide⟩, (mkP0C inp).sN3 ⟨3, by decide⟩,
       (mkP0C inp).sN2 ⟨2, by decide⟩, (mkP0C inp).sN2 ⟨3, by decide⟩,
       (mkP0C inp).sN1 ⟨2, by decide⟩, (mkP0C inp).sN1 ⟨3, by decide⟩) := by
    rw [show b.d0.dP = b.dP from rfl, show b.d0.u1 = b.u1 from rfl, show b.d0.u2 = b.u2 from rfl]
    exact hP0cEq
  have hP : megaPlan inp =
      pHdr inp b.okRs b.okBasic ++ pP0AB inp b ++ pP0C b (mkP0C inp) ++
      pOfAtoms b.atoms ++ (pP3Post inp.rWs b.outX b.outZ b.outInf).1 := by
    unfold megaPlan
    rw [ite_eq_right hB0, ite_eq_right hC0]
  have hS : megaSPlan inp =
      sP3Pre ++ sPlanOfAtomKinds (b.atoms.map atomKindOf) ++
      (match (pP3Post inp.rWs b.outX b.outZ b.outInf).2.val with
       | 0 => sP3Post0 | 1 => sP3Post1 | 2 => sP3Post2 | _ => sP3Post3) := by
    unfold megaSPlan
    rw [ite_eq_right hB0, ite_eq_right hC0]
  have hVer3 : MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs =
      (c0Phase2Spec inp.rWs b.outX b.outZ b.outInf).2 := by
    rw [← bv.2.2.2.2.2.2, c0MainSpec_eq_ok b.d0 hB0d0 b.qxM b.qyM rOn hqxMEq hqyMEq hrOn]
    unfold c0MainSpecOk
    dsimp only
    rw [← hokCurveEq, ite_eq_right hC0, hP0cD0]
    dsimp only
    change (c0Phase2Spec inp.rWs
      (c0P1LoopSpec (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2, by decide⟩) true b.d0.cmds).2.1
      (c0P1LoopSpec (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2, by decide⟩) true b.d0.cmds).2.2.2.1
      (c0P1LoopSpec (mkU1 inp) (mkU2 inp) ((mkP0C inp).sN1 ⟨2,
        by decide⟩) true b.d0.cmds).2.2.2.2).2 = _
    rw [hOutEq]
  have hPreAny : NoAnyS (sP3Pre ++ sPlanOfAtomKinds (b.atoms.map atomKindOf)) :=
    noAny_append noAny_sP3Pre (noAny_sAtomKinds _)
  have hPostAny := countAny_p3Post (pP3Post inp.rWs b.outX b.outZ b.outInf).2
  have hzFEq : b.zFinal = (mkP0C inp).sZ2 ⟨4, by decide⟩ :=
    c0Phase0CZFinal_eq_p0c b.qxM b.qyM b.dP rOn.2 (mkP0C inp) hp0cDef
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, hS, hVer3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sP3Pre, cP3Pre, List.flatten_append]
      refine pms_append (pms_append (pms_append (pms_append hHM hABM) h0CM) ?_) hPM
      simpa [hAtomsEq] using hShM
    · rw [megaInitN_of_valid hv]
      exact sPlanOk_p3_full (b.atoms.map atomKindOf) (pP3Post inp.rWs b.outX b.outZ b.outInf).2
    · rw [megaInitFifos_0, ppush_append, ppush_append, ppush_append, ppush_append,
        ppop_append, ppop_append, ppop_append, ppop_append, hABB 0, h0CB 0, hAtomsEq,
        hShB 0, hPB 0]
      simp only [show (2 : FifoId) ≠ 0 by decide, ↓reduceIte, List.append_nil,
        ← List.append_assoc, hH0]
      simp only [List.append_assoc]
      rfl
    · rw [megaInitFifos_1, ppush_append, ppush_append, ppush_append, ppush_append,
        ppop_append, ppop_append, ppop_append, ppop_append, hABB 1, h0CB 1, hAtomsEq,
        hShB 1, hPB 1]
      simp only [show (2 : FifoId) ≠ 1 by decide, ↓reduceIte, List.append_nil,
        ← List.append_assoc, hH1]
      simp only [List.append_assoc]
      rfl
    · rw [megaInitFifos_2, ppush_append, ppush_append, ppush_append, ppush_append,
        ppop_append, ppop_append, ppop_append, ppop_append, hH2, hABB 2, h0CB 2, hAtomsEq,
        hShB 2, hPB 2]
      simp only [↓reduceIte, List.nil_append, List.append_assoc]
      rfl
    · rw [megaInitFifos_3, ppush_append, ppush_append, ppush_append, ppush_append,
        ppop_append, ppop_append, ppop_append, ppop_append, hH3, hABB 3, h0CB 3, hAtomsEq,
        hShB 3, hPB 3]
      simp only [show (2 : FifoId) ≠ 3 by decide, ↓reduceIte, List.nil_append, List.append_nil,
        List.append_assoc]
      rfl
    · rw [List.countP_append, hPreAny 3, Nat.zero_add]
      exact hPostAny.1
    · intro fid hne
      rw [List.countP_append, hPreAny fid, Nat.zero_add]
      exact hPostAny.2 fid hne
  · rw [hP, c0MainSpec_eq_ok b.d0 hB0d0 b.qxM b.qyM rOn hqxMEq hqyMEq hrOn]
    unfold c0MainSpecOk
    dsimp only
    rw [← hokCurveEq, ite_eq_right hC0, hP0cD0]
    dsimp only
    have hLoop : (c0P1LoopSpec b.d0.u1 b.d0.u2 ((mkP0C inp).sN1 ⟨2, by decide⟩) true b.d0.cmds) =
        (csOfPlan (pOfAtoms shB.atoms) 0 ++ [.fifoPop 0 0#32, .fifoPush 2 0#32, .evSet 0x40#24],
         b.outX, b.outY, b.outZ, b.outInf) :=
      Prod.ext (hC0CmdsEq.symm ▸ hSh0) hOutEq
    rw [hLoop]
    dsimp only
    simp only [cs_append, hHc0, hP0, hAtomsEq]
    rw [show csOfPlan (pP0AB inp b) 0 = _ from hAB0,
      show csOfPlan (pP0C b (mkP0C inp)) 0 = _ from h0C0,
      ← hrOn]
    have hqxD : b.d0.qx = inp.qxWs := hqxSafe
    have hqyD : b.d0.qy = inp.qyWs := hqySafe
    have hOkRsD : ((if 1 ≤ words32Nat b.d0.s ∧ words32Nat b.d0.s < n256 then 1#32 else 0#32) &&&
        (if 1 ≤ words32Nat b.d0.r ∧ words32Nat b.d0.r < n256 then 1#32 else 0#32)) = b.okRs := rfl
    have hzD : (if words32Nat b.d0.z < n256 then b.d0.z
        else natToWords32 8 (words32Nat b.d0.z - n256)) = b.zMod := rfl
    have hsD : b.d0.s = inp.sWs := rfl
    have hrD : b.d0.r = inp.rWs := rfl
    have hz0D : b.d0.z = inp.zWs := rfl
    have hB0Eq : b.d0.okBasic = b.okBasic := rfl
    rw [hOkRsD, hzD, hqxD, hqyD, hsD, hrD, hz0D, hB0Eq]
    simp only [List.append_assoc]
    rfl
  · intro st0 stP2
    rw [hP]
    unfold c1MainComm
    rw [ite_eq_right hB0d1]
    dsimp only
    rw [ite_eq_right hC0d1]
    have hp0Eq : b.d1.p0Ops = c1P0BOps inp.qxWs inp.qyWs b.qxM b.qyM ++
        c1P0COps b.qxM b.qyM b.dP rOn.2 := by
      rw [hrOn]
      change (if b.okBasic = 0#32 then [] else if b.okCurve = 0#32 then _ else _) = _
      rw [ite_eq_right hB0, ite_eq_right hC0, hqxSafe, hqySafe]
      rfl
    have hp2Eq : b.d1.p2Ops = c1P2Ops inp.rWs b.outX b.outZ b.outInf := by
      change (if mkOkBasic inp = 0#32 ∨ mkOkCurve inp = 0#32 then [] else _) = _
      rw [ite_eq_right hnotBC]
      rfl
    have hst0IndB := c1HelperOpsComm_noOvl_indep _ hnoOvlB c1DummySt st0
    have hst0IndC := c1P0COps_state_indep b.qxM b.qyM b.dP rOn.2 (mkP0C inp) hp0cDef
      c1DummySt (c1HelperOpsComm st0 (c1P0BOps inp.qxWs inp.qyWs b.qxM b.qyM)).2
    have hst0IndC2 := c1P0COps_state_indep b.qxM b.qyM b.dP rOn.2 (mkP0C inp) hp0cDef
      (c1HelperOpsComm st0 (c1P0BOps inp.qxWs inp.qyWs b.qxM b.qyM)).2 c1DummySt
    have hstP2Ind := c1HelperOpsComm_noOvl_indep _
      (c1P2Ops_noOvl inp.rWs b.outX b.outZ b.outInf) c1DummySt stP2
    have htblStP0' : (c1HelperOpsComm
        (c1HelperOpsComm st0 (c1P0BOps inp.qxWs inp.qyWs b.qxM b.qyM)).2
        (c1P0COps b.qxM b.qyM b.dP rOn.2)).2.tblXQ = mkTblXQ inp := by
      rw [hst0IndC2.2]
      funext ⟨k, hk⟩
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hokC1 : b.d1.okCurve = 1#32 := by
      rcases bv.2.2.2.2.1.2.2.2.2.2.2.2.2.1 with h0 | h1
      · exact absurd h0 hC0
      · exact h1
    rw [hp0Eq, hp2Eq, c1HelperLoopSpec_eq_opsComm, c1HelperOpsComm_append,
      c1HelperLoopSpec_eq_opsComm]
    dsimp only
    rw [← hst0IndB, ← hst0IndC.1, ← hstP2Ind, hokC1, htblStP0']
    have hu1d1 : b.d1.u1 = mkU1 inp := rfl
    have hu2d1 : b.d1.u2 = mkU2 inp := rfl
    rw [hu1d1, hu2d1, ← hr1Eq, ← hr2Eq, hC1StepsEq, hC1TailEq, hSh1]
    simp only [cs_append, hHc1, hP1, hAtomsEq, c1HelperLoopSpec_eq_opsComm]
    rw [show csOfPlan (pP0AB inp b) 1 = _ from hAB1,
      show csOfPlan (pP0C b (mkP0C inp)) 1 = _ from h0C1,
      c1P0COps_eq_ofP hp0cDef]
    simp only [List.append_assoc]
    rfl
  · rw [hP]
    unfold c2MainComm
    dsimp only
    rw [hOkB2, ite_eq_right hB0, dite_eq_right hC0d2]
    have htblYEq : b.d2.tblYQ = mkTblYQ inp := by
      funext ⟨k, hk⟩
      match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hSh2' : c2P1LoopComm b.d2.tblYQ b.d2.qx b.d2.qy b.d2.zFinal b.d2.cmds
        (bv.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hC0d2).2.1 =
        csOfPlan (pOfAtoms shB.atoms) 2 ++
        [.fifoPop 2 0#32, .fifoPush 1 0#32, .evSet 0x10#24, .halt] := by
      rw [c2P1LoopComm_congr_tbl htblYEq rfl rfl rfl hC2CmdsEq _ hv2Cmds]
      exact hSh2
    simp only [cs_append, hHc2, hP2, hAtomsEq, hSh2']
    rw [show csOfPlan (pP0AB inp b) 2 = _ from hAB2,
      show csOfPlan (pP0C b (mkP0C inp)) 2 = _ from h0C2]
    have hqx2 : b.d2.qx = inp.qxWs := rfl
    have hqy2 : b.d2.qy = inp.qyWs := rfl
    have hs2 : b.d2.s = inp.sWs := rfl
    have hr2 : b.d2.r = inp.rWs := rfl
    have hz2 : b.d2.z = b.zMod := rfl
    have hu12 : b.d2.u1 = b.u1 := rfl
    have hu22 : b.d2.u2 = b.u2 := rfl
    have hok2 : b.d2.okRs = b.okRs := rfl
    have hcur2 : b.d2.okCurve = b.okCurve := rfl
    have hy12 : b.d2.y1Q = b.qyM := rfl
    have hzF2 : b.d2.zFinal = (mkP0C inp).sZ2 ⟨4, by decide⟩ := hzFEq
    have hdP2 : b.d2.dP = b.dP := rfl
    have hy72 : b.d2.y7Q = (mkP0C inp).sN3 ⟨3, by decide⟩ := rfl
    have hy52 : b.d2.y5Q = (mkP0C inp).sN2 ⟨3, by decide⟩ := rfl
    have hy32 : b.d2.y3Q = (mkP0C inp).sN1 ⟨3, by decide⟩ := rfl
    rw [hqx2, hqy2, hs2, hr2, hz2, hu12, hu22, hok2, hcur2, hy12, hzF2, hdP2, hy72, hy52, hy32]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    rfl
  · rw [hP]
    unfold c3MainComm
    rw [ite_eq_right hB0d3, ite_eq_right hC0d3]
    simp only [cs_append, hHc3, hP3, hAtomsEq, hC3CmdsEq, hSh3]
    rw [show csOfPlan (pP0AB inp b) 3 = _ from hAB3,
      show csOfPlan (pP0C b (mkP0C inp)) 3 = _ from h0C3]
    have hs3 : b.d3.s = inp.sWs := rfl
    have hr3 : b.d3.r = inp.rWs := rfl
    have hz3 : b.d3.zMod = b.zMod := rfl
    have hok3 : b.d3.okBasic = b.okBasic := rfl
    have hcur3 : b.d3.okCurve = b.okCurve := rfl
    have hzF3 : b.d3.zFinal = (mkP0C inp).sZ2 ⟨4, by decide⟩ := hzFEq
    have hdP3 : b.d3.dP = b.dP := rfl
    have hu13 : natToWords32 8 (ordMul (words32Nat b.zMod) (ordInvChain (words32Nat inp.sWs))) =
        b.u1 := rfl
    have hu23 : natToWords32 8 (ordMul (words32Nat inp.rWs) (ordInvChain (words32Nat inp.sWs))) =
        b.u2 := rfl
    rw [hs3, hr3, hz3, hok3, hcur3, hzF3, hdP3, hu13, hu23]
    simp only [List.append_assoc]
    rfl

private theorem megaPlan_ok_and_proj {inp : MegaInput} (hv : inp.valid) :
    let b := mkMegaRunBundle inp
    let bv := mkMegaRunBundle_valid_and_verdict hv
    PlanOk (megaPlan inp) (megaSPlan inp) (megaInitFifos inp)
      (MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs) ∧
    csOfPlan (megaPlan inp) 0 = (c0MainSpec b.d0).1 ∧
    (∀ st0 stP2, csOfPlan (megaPlan inp) 1 = c1MainComm b.d1 st0 stP2) ∧
    csOfPlan (megaPlan inp) 2 = c2MainComm b.d2 bv.2.2.2.2.1 ∧
    csOfPlan (megaPlan inp) 3 = c3MainComm b.d3 := by
  by_cases hB0 : (mkMegaRunBundle inp).okBasic = 0#32
  · exact megaPlan_path1 hv hB0
  · by_cases hC0 : (mkMegaRunBundle inp).okCurve = 0#32
    · exact megaPlan_path2 hv hB0 hC0
    · exact megaPlan_path3 hv hB0 hC0

/-! ## 5. Complete 4-Core `megaKahnSpec : MegaKahn4Spec` -/

private theorem commProj_take_le' (tr : IoTr) (k : Nat) :
    (commProj (tr.take k)).length ≤ (commProj tr).length := by
  have hsplit : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
  conv =>
    rhs
    rw [hsplit]
  rw [commProj_append, List.length_append]
  omega

private theorem list_drop_eq_cons' {α : Type} (l : List α) {k : Nat} (hk : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hk)

private theorem list_take_succ_eq' {α : Type} (l : List α) {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  induction l generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (hd :: ·) (ih (Nat.lt_of_succ_lt_succ hk))

private theorem commProj_take_succ_comm' (tr : IoTr) {k : Nat} (hk : k < tr.length)
    (hc : (tr[k]'hk).2.isComm = true) :
    (commProj (tr.take k)).length < (commProj tr).length ∧
    (commProj tr)[(commProj (tr.take k)).length]'(by
      have hsplit : tr = tr.take k ++ (tr[k]'hk) :: tr.drop (k + 1) := by
        rw [← list_drop_eq_cons' tr hk, List.take_append_drop]
      conv =>
        rhs
        rw [hsplit]
      rw [commProj_append, commProj, hc]
      simp) = (tr[k]'hk).2 ∧
    (commProj (tr.take (k + 1))).length = (commProj (tr.take k)).length + 1 := by
  have hsplit : tr = tr.take k ++ (tr[k]'hk) :: tr.drop (k + 1) := by
    rw [← list_drop_eq_cons' tr hk, List.take_append_drop]
  have hcp : commProj tr = commProj (tr.take k) ++ (tr[k]'hk).2 :: commProj (tr.drop (k + 1)) := by
    conv =>
      lhs
      rw [hsplit]
    rw [commProj_append, commProj, hc]
    rfl
  have hlt : (commProj (tr.take k)).length < (commProj tr).length := by
    rw [hcp, List.length_append, List.length_cons]
    omega
  refine ⟨hlt, ?_, ?_⟩
  · simp [hcp]
  · rw [list_take_succ_eq' tr hk, commProj_append, commProj, hc, commProj]
    simp

private theorem commProj_take_succ_noncomm' (tr : IoTr) {k : Nat} (hk : k < tr.length)
    (hnc : (tr[k]'hk).2.isComm = false) :
    commProj (tr.take (k + 1)) = commProj (tr.take k) := by
  rw [list_take_succ_eq' tr hk, commProj_append, commProj, hnc, commProj]
  simp

private theorem exists_upper_bound_w32 (f : W32 → Nat) : ∃ M : Nat, ∀ x : W32, f x ≤ M := by
  have h : ∀ n : Nat, ∃ M, ∀ k < n, f (BitVec.ofNat 32 k) ≤ M := by
    intro n
    induction n with
    | zero => exact ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨M, hM⟩ := ih
      exact ⟨max M (f (BitVec.ofNat 32 m)), fun k hk => by
        by_cases hkm : k = m
        · subst hkm
          exact Nat.le_max_right ..
        · exact Nat.le_trans (hM k (by omega)) (Nat.le_max_left ..)⟩
  obtain ⟨M, hM⟩ := h (2 ^ 32)
  exact ⟨M, fun x => by simpa using hM x.toNat x.isLt⟩

private noncomputable def coreExecBundle_of_twoStage_w32 {cid : CoreId} {trPre : IoTr}
    {cs : List BioIoOp} {P Q : CSt → Imem → Prop} {M : W32 → CSt → Imem → Prop}
    (hexPre : CoreIoExec cid trPre P (fun c im => ∃ v : W32, M v c im))
    (hPost : ∀ v : W32, ∃ trPost : IoTr,
      commProj trPre ++ commProj trPost = cs ∧ CoreIoExec cid trPost (M v) Q)
    (hQ : ∀ c im, Q c im → c.trapped = true ∧ c.pc = megaHaltPc cid ∧ MegaImemLoaded cid im) :
    CoreExecBundle cid cs P :=
  let hIdxPre := coreIoExec_to_indexed hexPre
  let InvPre := hIdxPre.choose
  let hPre0 := hIdxPre.choose_spec.1
  let hPreEnd := hIdxPre.choose_spec.2.1
  let hPreSt := hIdxPre.choose_spec.2.2
  let trPost : W32 → IoTr := fun v => (hPost v).choose
  let hPostCs : ∀ v, commProj trPre ++ commProj (trPost v) = cs := fun v => (hPost v).choose_spec.1
  let hIdxPost : ∀ v, _ := fun v => coreIoExec_to_indexed (hPost v).choose_spec.2
  let InvPost : W32 → Nat → CSt → Imem → Prop := fun v => (hIdxPost v).choose
  let hPost0 : ∀ v c im, M v c im → InvPost v 0 c im := fun v => (hIdxPost v).choose_spec.1
  let hPostEnd : ∀ v c im, InvPost v (trPost v).length c im → Q c im :=
    fun v => (hIdxPost v).choose_spec.2.1
  let hPostSt : ∀ v (k : Nat) (hk : k < (trPost v).length) c im sh, _ :=
    fun v => (hIdxPost v).choose_spec.2.2
  let hBd := exists_upper_bound_w32 (fun v => (trPost v).length)
  let Mpost := hBd.choose
  let hMpost : ∀ v, (trPost v).length ≤ Mpost := hBd.choose_spec
  { coreAt := fun cp rem c im =>
      (∃ k < trPre.length, rem = (trPre.length - k) + Mpost ∧
        cp = (commProj (trPre.take k)).length ∧ InvPre k c im) ∨
      (∃ v : W32, ∃ j ≤ (trPost v).length, rem = (trPost v).length - j ∧
        cp = (commProj trPre).length + (commProj ((trPost v).take j)).length ∧
        InvPost v j c im)
    init := fun c im hp => by
      by_cases h0 : 0 < trPre.length
      · exact ⟨trPre.length + Mpost, Or.inl ⟨0, h0, by simp, rfl, hPre0 c im hp⟩⟩
      · have hlen0 : trPre.length = 0 := by omega
        have h0' : InvPre trPre.length c im := by
          rw [hlen0]
          exact hPre0 c im hp
        obtain ⟨v, hm⟩ := hPreEnd c im h0'
        have hpreNil : trPre = [] := List.eq_nil_of_length_eq_zero hlen0
        exact ⟨(trPost v).length, Or.inr ⟨v, 0, Nat.zero_le _, by simp,
          by simp [hpreNil, commProj], hPost0 v c im hm⟩⟩
    imem := fun cp rem c im h => by
      rcases h with ⟨k, hlt, _, _, hi⟩ | ⟨v, j, hle, _, _, hi⟩
      · let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
        exact (hPreSt k hlt c im sh0 hi (Vec4.get_set_same ..)).2.2.2.1
      · by_cases hlt : j < (trPost v).length
        · let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
          exact (hPostSt v j hlt c im sh0 hi (Vec4.get_set_same ..)).2.2.2.1
        · have heq : j = (trPost v).length := by omega
          exact (hQ c im (hPostEnd v c im (heq ▸ hi))).2.2
    le := fun _ _ _ _ h => by
      rcases h with ⟨k, _, _, hcp, _⟩ | ⟨v, j, _, _, hcp, _⟩
      · have h1 := commProj_take_le' trPre k
        have h2 := congrArg List.length (hPostCs 0#32)
        rw [List.length_append] at h2
        omega
      · have h1 := commProj_take_le' (trPost v) j
        have h2 := congrArg List.length (hPostCs v)
        rw [List.length_append] at h2
        omega
    done := fun _ c im h => by
      rcases h with ⟨k, hlt, hr0, _, _⟩ | ⟨v, j, hle, hr0, hcp, hi⟩
      · omega
      · have heq : j = (trPost v).length := by omega
        subst heq
        have htk : (trPost v).take (trPost v).length = trPost v := List.take_length
        have hq := hQ c im (hPostEnd v c im hi)
        have h2 := congrArg List.length (hPostCs v)
        rw [List.length_append] at h2
        exact ⟨by rw [hcp, htk, ← h2], hq.1, hq.2.1⟩
    step := fun cp rem c im hpos h => by
      rcases h with ⟨k, hk, hrem, hcp, hi⟩ | ⟨v, j, hle, hrem, hcp, hi⟩
      · let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
        obtain ⟨_, hnt, hnp, _, hlt, _, _, _⟩ := hPreSt k hk c im sh0 hi (Vec4.get_set_same ..)
        refine ⟨hnt, hnp, hlt, fun sh him =>
          let h := hPreSt k hk c im sh hi him
          ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, ?_⟩
        have hnext : ∀ (c' : CSt) (im' : Imem), InvPre (k + 1) c' im' →
            ∃ r' < rem,
              (∃ k' < trPre.length, r' = (trPre.length - k') + Mpost ∧
                (commProj (trPre.take (k + 1))).length = (commProj (trPre.take k')).length ∧
                InvPre k' c' im') ∨
              (∃ v : W32, ∃ j ≤ (trPost v).length, r' = (trPost v).length - j ∧
                (commProj (trPre.take (k + 1))).length =
                  (commProj trPre).length + (commProj ((trPost v).take j)).length ∧
                InvPost v j c' im') := by
          intro c' im' hm
          by_cases hk1 : k + 1 < trPre.length
          · exact ⟨(trPre.length - (k + 1)) + Mpost, by omega,
              Or.inl ⟨k + 1, hk1, rfl, rfl, hm⟩⟩
          · have heq : k + 1 = trPre.length := by omega
            have hm' : InvPre trPre.length c' im' := by
              rw [← heq]
              exact hm
            obtain ⟨v, hmV⟩ := hPreEnd c' im' hm'
            have htk : trPre.take (k + 1) = trPre := by
              rw [heq]
              exact List.take_length
            have hlen := hMpost v
            exact ⟨(trPost v).length, by omega,
              Or.inr ⟨v, 0, Nat.zero_le _, by simp, by simp [htk, commProj], hPost0 v c' im' hmV⟩⟩
        cases hop : (trPre[k]'hk).2 with
        | pure =>
          left
          left
          intro sh him
          have hnc : (trPre[k]'hk).2.isComm = false := by
            rw [hop]
            rfl
          have hio := (hPreSt k hk c im sh hi him).2.2.2.2.2.2.2
          rw [hop] at hio
          exact ioStepMatches_mono (fun c' im' hm => by
            have hlen : (commProj (trPre.take (k + 1))).length = cp := by
              rw [commProj_take_succ_noncomm' trPre hk hnc, hcp]
            simpa [hlen] using hnext c' im' hm) hio
        | readClk =>
          left
          right
          intro sh him
          have hnc : (trPre[k]'hk).2.isComm = false := by
            rw [hop]
            rfl
          have hio := (hPreSt k hk c im sh hi him).2.2.2.2.2.2.2
          rw [hop] at hio
          exact ioStepMatches_mono (fun c' im' hm => by
            have hlen : (commProj (trPre.take (k + 1))).length = cp := by
              rw [commProj_take_succ_noncomm' trPre hk hnc, hcp]
            simpa [hlen] using hnext c' im' hm) hio
        | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evClr _ | evWait _ | halt =>
          right
          have hc : (trPre[k]'hk).2.isComm = true := by
            rw [hop]
            rfl
          obtain ⟨hltC, hgetC, hlenC⟩ := commProj_take_succ_comm' trPre hk hc
          have hcs := hPostCs 0#32
          have hcpLt : cp < cs.length := by
            rw [← hcs, List.length_append, hcp]
            omega
          refine ⟨hcpLt, fun sh him => ?_⟩
          have heqOp : cs[cp]'hcpLt = (trPre[k]'hk).2 := by
            have hlt' : cp < (commProj trPre).length := hcp ▸ hltC
            have hgetCs : cs[cp]'hcpLt =
                (commProj trPre ++ commProj (trPost 0#32))[cp]'(by
                  rw [List.length_append]
                  omega) :=
              List.getElem_of_eq hcs.symm _
            rw [hgetCs, List.getElem_append_left hlt']
            simpa [hcp] using hgetC
          have hio := (hPreSt k hk c im sh hi him).2.2.2.2.2.2.2
          rw [heqOp, hop]
          rw [hop] at hio
          exact ioStepMatches_mono (fun c' im' hm => by
            have hlen : (commProj (trPre.take (k + 1))).length = cp + 1 := by
              rw [hlenC, hcp]
            simpa [hlen] using hnext c' im' hm) hio
      · have hj : j < (trPost v).length := by omega
        let sh0 : SSt := { imems := (⟨{}, {}, {}, {}⟩ : Vec4 Imem).set cid im }
        obtain ⟨_, hnt, hnp, _, hlt, _, _, _⟩ := hPostSt v j hj c im sh0 hi (Vec4.get_set_same ..)
        refine ⟨hnt, hnp, hlt, fun sh him =>
          let h := hPostSt v j hj c im sh hi him
          ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, ?_⟩
        cases hop : ((trPost v)[j]'hj).2 with
        | pure =>
          left
          left
          intro sh him
          have hnc : ((trPost v)[j]'hj).2.isComm = false := by
            rw [hop]
            rfl
          have hio := (hPostSt v j hj c im sh hi him).2.2.2.2.2.2.2
          rw [hop] at hio
          exact ioStepMatches_mono (fun c' im' hm =>
            ⟨(trPost v).length - (j + 1), by omega, Or.inr ⟨v, j + 1, by omega, rfl,
              by rw [hcp, commProj_take_succ_noncomm' (trPost v) hj hnc], hm⟩⟩) hio
        | readClk =>
          left
          right
          intro sh him
          have hnc : ((trPost v)[j]'hj).2.isComm = false := by
            rw [hop]
            rfl
          have hio := (hPostSt v j hj c im sh hi him).2.2.2.2.2.2.2
          rw [hop] at hio
          exact ioStepMatches_mono (fun c' im' hm =>
            ⟨(trPost v).length - (j + 1), by omega, Or.inr ⟨v, j + 1, by omega, rfl,
              by rw [hcp, commProj_take_succ_noncomm' (trPost v) hj hnc], hm⟩⟩) hio
        | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ | evSet _ | evClr _ | evWait _ | halt =>
          right
          have hc : ((trPost v)[j]'hj).2.isComm = true := by
            rw [hop]
            rfl
          obtain ⟨hltC, hgetC, hlenC⟩ := commProj_take_succ_comm' (trPost v) hj hc
          have hcs := hPostCs v
          have hcpLt : cp < cs.length := by
            rw [← hcs, List.length_append, hcp]
            omega
          refine ⟨hcpLt, fun sh him => ?_⟩
          have heqOp : cs[cp]'hcpLt = ((trPost v)[j]'hj).2 := by
            have hge : (commProj trPre).length ≤ cp := by omega
            have hgetCs : cs[cp]'hcpLt =
                (commProj trPre ++ commProj (trPost v))[cp]'(by
                  rw [List.length_append]
                  omega) :=
              List.getElem_of_eq hcs.symm _
            rw [hgetCs, List.getElem_append_right hge]
            have hsub : cp - (commProj trPre).length = (commProj ((trPost v).take j)).length := by
              omega
            simpa [hsub] using hgetC
          have hio := (hPostSt v j hj c im sh hi him).2.2.2.2.2.2.2
          rw [heqOp, hop]
          rw [hop] at hio
          exact ioStepMatches_mono (fun c' im' hm =>
            ⟨(trPost v).length - (j + 1), by omega, Or.inr ⟨v, j + 1, by omega, rfl,
              (by
                rw [hlenC, hcp]
                omega), hm⟩⟩) hio }

private def CoreInitPred (cid : CoreId) (c : CSt) (im : Imem) : Prop :=
  c.pc = 0#32 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded cid im

private noncomputable def c1HelperStateOfImem (im : Imem) : C1HelperState :=
  ⟨fun j => readWords im (c1Slot (5 + j.val)) 8,
   fun j => readWords im (c1Slot (9 + j.val)) 8⟩

private theorem c1HelperMem_ofImem (im : Imem) : C1HelperMem im (c1HelperStateOfImem im) :=
  ⟨fun _ => ⟨rfl, readWords_length ..⟩, fun _ => ⟨rfl, readWords_length ..⟩⟩

private noncomputable def coreBundleOf (inp : MegaInput) (hv : inp.valid) (cid : CoreId)
    (c0 : CSt) (im0 : Imem) (h0 : CoreInitPred cid c0 im0) :
    CoreExecBundle cid (csOfPlan (megaPlan inp) cid) (fun c im => c = c0 ∧ im = im0) :=
  let bv := mkMegaRunBundle_valid_and_verdict hv
  let hP := megaPlan_ok_and_proj hv
  match cid with
  | ⟨0, _⟩ =>
    let hPre := c0_stage0_pre_clk_exec c0 im0 inp.sWs hv.1 h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
    let trPre := hPre.choose
    let c1 := hPre.choose_spec.choose
    let im1 := hPre.choose_spec.choose_spec.choose
    let hPreS := hPre.choose_spec.choose_spec.choose_spec
    coreExecBundle_of_twoStage_w32
      (M := fun tStart c im => c = { setSReg c1 .x5 tStart with pc := 0xb28#32 } ∧ im = im1)
      (hPreS.2.1.conseq (fun _ _ h => h) (fun _ _ ⟨v, hc, him, _⟩ => ⟨v, hc, him⟩))
      (fun tStart => by
        let cMid := { setSReg c1 .x5 tStart with pc := 0xb28#32 }
        have hntM : cMid.trapped = false :=
          (setSReg_trapped c1 .x5 tStart).trans hPreS.2.2.1
        have hnpM : cMid.pendingWb = none :=
          (setSReg_pendingWb c1 .x5 tStart).trans hPreS.2.2.2.1
        have hspM : getSReg cMid .x2 = c0Sp := by
          change getSReg (setSReg c1 .x5 tStart) .x2 = c0Sp
          rw [getSReg_setSReg_ne c1 (by decide : Kraken.RISCV.Reg.x5 ≠ .x2)]
          exact hPreS.2.2.2.2.2.1
        obtain ⟨trPost, hcs, hexPost⟩ := c0_from_b28_exec cMid im1 (mkMegaRunBundle inp).d0 bv.1
          hPreS.2.2.2.2.2.2.1 bv.2.1 rfl hntM hnpM hPreS.2.2.2.2.1 hspM
        exact ⟨trPost, hPreS.1.symm ▸ hcs.trans hP.2.1.symm, hexPost⟩)
      (fun _ _ h => h)
  | ⟨1, _⟩ =>
    let st0 := c1HelperStateOfImem im0
    let h1 := c1_full_exec c0 im0 (mkMegaRunBundle inp).d1 h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
      st0 (c1HelperMem_ofImem im0) (bv.2.2.1 st0) bv.2.2.2.1
    let tr := h1.choose
    let h1S := h1.choose_spec.choose_spec.choose_spec.choose_spec
    coreExecBundle_of_coreIoExec (h1S.2.1.trans (hP.2.2.1 st0 _).symm) h1S.2.2
      (fun _ _ ⟨_, _, hpc, htr, _, hld⟩ => ⟨htr, hpc, hld⟩)
  | ⟨2, _⟩ =>
    let h2 := c2_full_exec c0 im0 (mkMegaRunBundle inp).d2 bv.2.2.2.2.1
      h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
    let tr := h2.choose
    let h2S := h2.choose_spec.choose_spec.choose_spec
    coreExecBundle_of_coreIoExec (h2S.1.trans hP.2.2.2.1.symm) h2S.2.1
      (fun _ _ ⟨_, _, htr, hpc, hld⟩ => ⟨htr, hpc, hld⟩)
  | ⟨3, _⟩ =>
    let h3 := c3_main_exec c0 im0 (mkMegaRunBundle inp).d3 bv.2.2.2.2.2.1
      h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
    let tr := h3.choose
    let h3S := h3.choose_spec
    coreExecBundle_of_coreIoExec (h3S.1.trans hP.2.2.2.2.symm) h3S.2 (fun _ _ h => h)

private theorem coreStepMatches_mono {cid : CoreId} {cs : List BioIoOp} {cp rem : Nat}
    {P Q : Nat → Nat → CSt → Imem → Prop} {c : CSt} {im : Imem}
    (himp : ∀ cp' r' c' im', P cp' r' c' im' → Q cp' r' c' im')
    (h : CoreStepMatches cid cs cp rem P c im) : CoreStepMatches cid cs cp rem Q c im := by
  rcases h with (hp | hc) | ⟨hk, hio⟩
  · exact Or.inl (Or.inl fun sh him =>
      ioStepMatches_mono (fun c' im' ⟨r', hr', hp'⟩ => ⟨r', hr', himp _ _ _ _ hp'⟩) (hp sh him))
  · exact Or.inl (Or.inr fun sh him =>
      ioStepMatches_mono (fun c' im' ⟨r', hr', hp'⟩ => ⟨r', hr', himp _ _ _ _ hp'⟩) (hc sh him))
  · exact Or.inr ⟨hk, fun sh him =>
      ioStepMatches_mono (fun c' im' ⟨r', hr', hp'⟩ => ⟨r', hr', himp _ _ _ _ hp'⟩) (hio sh him)⟩

public section

/-- Complete 4-core Kahn verification specification `megaKahnSpec` for `p256_verify_mega`. -/
noncomputable def megaKahnSpec : MegaKahn4Spec where
  commTr inp cid := csOfPlan (megaPlan inp) cid
  coreAt inp cid cp rem c im :=
    ∃ (hv : inp.valid) (c0 : CSt) (im0 : Imem) (h0 : CoreInitPred cid c0 im0),
      (coreBundleOf inp hv cid c0 im0 h0).coreAt cp rem c im
  coreAt_init inp bio0 cid hv hR := by
    have h15 : ∀ k < 4, (15#4 : BitVec 4).getLsbD k = true := by decide
    have hcR := hR.2.1 cid (h15 cid.val cid.isLt)
    have h0 : CoreInitPred cid ((megaFeedInputs inp bio0).cores.get cid)
        ((megaFeedInputs inp bio0).shared.imems.get cid) :=
      ⟨hcR.1, hcR.2.1, hcR.2.2.1, hR.2.2.2.2.2.2 cid⟩
    obtain ⟨r0, hr0⟩ := (coreBundleOf inp hv cid _ _ h0).init _ _ ⟨rfl, rfl⟩
    exact ⟨r0, hv, _, _, h0, hr0⟩
  coreAt_imem inp cid cp rem c im _ h := by
    rcases h with ⟨hv, c0, im0, h0, hat⟩
    exact (coreBundleOf inp hv cid c0 im0 h0).imem cp rem c im hat
  coreAt_le inp cid cp rem c im _ h := by
    rcases h with ⟨hv, c0, im0, h0, hat⟩
    exact (coreBundleOf inp hv cid c0 im0 h0).le cp rem c im hat
  coreAt_done inp cid cp c im _ h := by
    rcases h with ⟨hv, c0, im0, h0, hat⟩
    exact (coreBundleOf inp hv cid c0 im0 h0).done cp c im hat
  coreAt_step inp cid cp rem c im _ hpos h := by
    rcases h with ⟨hv, c0, im0, h0, hat⟩
    obtain ⟨hnt, hnp, hpc, hnq, hsm⟩ :=
      (coreBundleOf inp hv cid c0 im0 h0).step cp rem c im hpos hat
    exact ⟨hnt, hnp, hpc, hnq, coreStepMatches_mono (fun _ _ _ _ hp => ⟨hv, c0, im0, h0, hp⟩) hsm⟩
  commInv inp cp sh := PlanCommInv (megaPlan inp) (megaSPlan inp) (megaInitFifos inp) cp sh
  comm_eq _ _ _ _ heq h := planComm_eq heq h
  comm_init inp bio0 _ hR := by
    refine planComm_init (fun fid => ?_) rfl hR.2.2.2.2.2.1
    rcases fid with ⟨k, hk⟩
    match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  comm_step inp cp sh cid hk hv hInv :=
    planComm_step hk (megaPlan_ok_and_proj hv).1 hInv
  comm_done_out inp cp sh hv hDone hInv :=
    planComm_done_out (megaPlan_ok_and_proj hv).1 hDone hInv
  progress inp cp sh hv hLe hEx hInv :=
    planComm_progress (megaPlan_ok_and_proj hv).1 hLe hEx hInv

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
