/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesSched

/-!
# Universal (`∀`) Two-Clock `2,842`-FF `qBioChannel` Refinement (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.RefinesPath1`)

Proves `bioChannel_write_clean_apb` and `bioChannel_read_clean_apb` universally (`∀ insPre insPost`)
over ALL legal two-clock schedules (`BioChanCleanWriteSched`, `BioChanCleanReadSched` in
`OssBus.RefinesSched`), plus unpadded and multi-ratio padded constructive inhabitation witnesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Types
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcWr
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.CdcRd
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Axil.Cdc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Ahb2Apb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.Axi2Ahb
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.BioChannel

/-! ## 3. Universal (`∀`) `2,842`-FF `qBioChannel` Write Refinement (`Impl ⊆ Spec`) -/

private theorem runBioChan_chain6 (base : BitVec 24) (st0 : BioChanState)
    (l1 l2 l3 l4 l5 l6 : List BioChanIn) (P : BioChanState × List BioChanOut → Prop)
    (h : ∀ r1, r1 = runBioChan base st0 l1 → ∀ r2, r2 = runBioChan base r1.1 l2 →
         ∀ r3, r3 = runBioChan base r2.1 l3 → ∀ r4, r4 = runBioChan base r3.1 l4 →
         ∀ r5, r5 = runBioChan base r4.1 l5 → ∀ r6, r6 = runBioChan base r5.1 l6 →
         P (r6.1, ((((r1.2 ++ r2.2) ++ r3.2) ++ r4.2) ++ r5.2) ++ r6.2)) :
    P (runBioChan base st0 (((((l1 ++ l2) ++ l3) ++ l4) ++ l5) ++ l6)) := by
  rw [runBioChan_append, runBioChan_append, runBioChan_append, runBioChan_append, runBioChan_append]
  exact h _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

private theorem runBioChan_chain5_post (base : BitVec 24) (st0 : BioChanState)
    (l1 l2 l3 l4 l5 l6 : List BioChanIn)
    (P : BioChanState × List BioChanOut → BioChanState × List BioChanOut → Prop)
    (h : ∀ r1, r1 = runBioChan base st0 l1 → ∀ r2, r2 = runBioChan base r1.1 l2 →
         ∀ r3, r3 = runBioChan base r2.1 l3 → ∀ r4, r4 = runBioChan base r3.1 l4 →
         ∀ r5, r5 = runBioChan base r4.1 l5 → ∀ r6, r6 = runBioChan base r5.1 l6 →
         P (r5.1, (((r1.2 ++ r2.2) ++ r3.2) ++ r4.2) ++ r5.2) r6) :
    let rPre := runBioChan base st0 ((((l1 ++ l2) ++ l3) ++ l4) ++ l5)
    let rPost := runBioChan base rPre.1 l6
    P rPre rPost := by
  dsimp only
  rw [runBioChan_append, runBioChan_append, runBioChan_append, runBioChan_append]
  exact h _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

private theorem bc_wr_launch_pad (base : BitVec 24) (st0 : BioChanState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) (launch : List BioChanIn)
    (hInv : BioChanIdleInv st0)
    (hL : PaddedPrefix IsPTick [IsWrLaunchTick addr wdata wstrb, IsIdleSysTick] launch) :
    let res := runBioChan base st0 launch
    CdcWrInv 0#2 res.1.cdc.wr (.reqProp addr 0#3 wdata wstrb) ∧
    CdcRdInv 0#2 res.1.cdc.rd (.idle none) ∧ Axi2AhbIdleInv res.1.a2a ∧
    res.1.a2a.cmd.read = st0.a2a.cmd.read ∧ ApbIdle res.1.apb ∧
    res.1.cdc.wr.mDom.s_flag_sync_reg_1 = ~~~1#1 ∧ res.1.cdc.wr.mDom.s_flag_sync_reg_2 = ~~~1#1 ∧
    (∀ o ∈ res.2, o.s.b.valid = 0#1) ∧ (∀ io ∈ launch.zip res.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_cons_split hL with ⟨p0, i0, r0, rfl, hp0, hi0, hL1⟩
  rcases paddedPrefix_singleton_split hL1 with ⟨p1, i1, rfl, hp1, hi1⟩
  rw [runBioChan_append]; generalize hP0 : runBioChan base st0 p0 = q0; dsimp only
  have hQ0 := bioChannel_idle_pad_preserved base st0 p0 hInv (fun x hx => Or.inr (hp0 x hx))
  rw [hP0] at hQ0; rcases hQ0 with ⟨⟨⟨w0a, rd0a⟩, a0a, f0a, ps0a, pe0a⟩, ar0a, b0a, ac0a⟩
  have hAp0a : ApbIdle q0.1.apb := ⟨f0a, ps0a, pe0a⟩
  rw [runBioChan_cons_eq]; generalize hI0 : stepBioChannel base q0.1 i0 = s0
  have ⟨w0, rd0, a0, ap0, wm0, _, b0, ac0⟩ := bc_wrS base q0.1 i0 hi0.1
    (.idle none) (.captured addr 0#3 wdata wstrb) hi0.2.2.2.2.2.2.2 w0a rd0a
    (bc_wrOk0 q0.1 i0 hi0.1.1 hi0.1.2.1 (bc_idle_bv_rv0 a0a).1)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi0.1.2.2.2.2.1, hi0.2.1, hi0.2.2.1,
          hi0.2.2.2.2.1, hi0.2.2.2.2.2.1, hi0.2.2.2.2.2.2.1])
  rw [hI0] at w0 rd0 a0 ap0 wm0 b0 ac0
  rw [runBioChan_append]; generalize hP1 : runBioChan base s0.1 p1 = q1; dsimp only
  have hQ1 := bc_wr_pPad_run base s0.1 p1 (.captured addr 0#3 wdata wstrb) w0 rd0
    (a0 ▸ a0a) (ap0 ▸ hAp0a) hp1
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun t i _ hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.2.2.2.2.1])
  rw [hP1] at hQ1; rcases hQ1 with ⟨w1a, rd1a, a1a, ar1a, ap1a, _, b1a, ac1a⟩
  rw [runBioChan_singleton]; generalize hI1 : stepBioChannel base q1.1 i1 = s1
  have ⟨w1, rd1, a1, ap1, wm1, _, b1, ac1⟩ := bc_wrS base q1.1 i1 hi1.1
    (.captured addr 0#3 wdata wstrb) (.reqProp addr 0#3 wdata wstrb) hi1.2.2.2 w1a rd1a
    (bc_wrOk0 q1.1 i1 hi1.1.1 hi1.1.2.1 (bc_idle_bv_rv0 a1a).1)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi1.1.2.2.2.2.1])
  rw [hI1] at w1 rd1 a1 ap1 wm1 b1 ac1
  have hSync1 : s1.1.cdc.wr.mDom.s_flag_sync_reg_1 = ~~~1#1 ∧
      s1.1.cdc.wr.mDom.s_flag_sync_reg_2 = ~~~1#1 := by
    rw [wm1]; exact w1a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 rfl
  have hl0 : p0.length = q0.2.length := (hP0 ▸ runBioChan_len base st0 p0).symm
  have hl1 : p1.length = q1.2.length := (hP1 ▸ runBioChan_len base s0.1 p1).symm
  refine ⟨w1, rd1, a1 ▸ a1a, by rw [a1, ar1a, a0, ar0a], ap1 ▸ ap1a, hSync1.1, hSync1.2,
    fun o ho => ?_, fun io hio => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h1 | rfl | h2 | rfl
    · exact (b0a o h1).1
    · rw [b0]; exact w0a.2.2.2.2.2.1
    · exact (b1a o h2).trans w0.2.2.2.2.2.2.2.2.2.1
    · rw [b1]; exact w1a.2.2.2.2.2.2.2.2.2.1
  · rw [zip_append_of_len hl0] at hio; simp only [List.mem_append, List.zip_cons_cons,
      List.mem_cons] at hio
    rcases hio with h1 | rfl | hRest
    · exact ac0a io h1
    · exact ac0
    · rw [zip_append_of_len hl1] at hRest
      simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hRest
      rcases hRest with h2 | rfl
      · exact ac1a io h2
      · exact ac1

private theorem bc_wr_keep_mActive (base : BitVec 24) (s : BioChanState) (inp : BioChanIn)
    (hP : IsPTick inp) (hW : CdcWrInv 0#2 s.cdc.wr (.mActive none none))
    (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hBv0 : (axi2AhbOutSpec s.a2a).bvalid = 0#1) :
    let r := stepBioChannel base s inp
    CdcWrInv 0#2 r.1.cdc.wr (.mActive none none) ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    (cdcOut r.1.cdc).m = (cdcOut s.cdc).m ∧ r.2.s.b.valid = 0#1 := by
  have hp := bc_pTick base s inp hP
  have hW' := bc_cdcWr_step base s inp (.mActive none none) (.mActive none none) hW
    (bc_wrOk0 s inp hP.1 hP.2.1 hBv0)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hP.2.2.2.2.1, hP.2.2.2.2.2, hBv0])
  have hR' := bc_rdIdle_stay_p base s inp hP hR
  have hMEq : (cdcOut (stepBioChannel base s inp).1.cdc).m = (cdcOut s.cdc).m := by
    dsimp only [cdcOut, cdcOutOf, wrOut, rdOut]; rw [hp.2.1, hp.2.2.2.1]
    rcases hW with ⟨⟨_, _, wcm3, wcm4⟩, _, wsFl, _, _, _, wmSt, wmFl, hmAw, hmW, wmBv, wSH, _⟩
    rcases hR with ⟨⟨_, _, rcm3, rcm4⟩, _, rsFl, _, _, rmSt, rmFl, rmAr, rmR, rSL, _⟩
    have ⟨ws1, ws2⟩ := wSH.1 rfl; have ⟨rs1, rs2⟩ := rSL.1 rfl
    dsimp only [MAwMatches, MWMatches] at hmAw hmW
    simp [wrMNext, rdMNext, Axil.CdcRd.syncTap, cdcWrInOf, cdcRdInOf, bioChanCdcIn, hP.2.1,
      wcm3, wcm4, wsFl, wmSt, wmFl, hmAw, hmW, wmBv, ws1, ws2, hBv0,
      rcm3, rcm4, rsFl, rmSt, rmFl, rmAr, rmR, rs1, rs2]
  exact ⟨hW', hR', hMEq, by rw [hp.2.2.2.2.2.2.1]; exact hW.2.2.2.2.2.1⟩

private theorem bc_wr_body_step_pad (base : BitVec 24) (s : BioChanState) (pad : List BioChanIn)
    (inp : BioChanIn) (stA : Axi2AhbState) (stP : Ahb2ApbState) (mReq : AxilReq)
    (hL : s.a2a = stA ∧ s.apb = stP ∧ (cdcOut s.cdc).m = mReq)
    (hW : CdcWrInv 0#2 s.cdc.wr (.mActive none none)) (hR : CdcRdInv 0#2 s.cdc.rd (.idle none))
    (hPad : ∀ i ∈ pad, IsIdleSysTick i) (hP : IsPTick inp)
    (hBv : (stepPBridge base stA stP mReq inp.prdata).2.2.1.bvalid = 0#1) :
    let r := runBioChan base s (pad ++ [inp])
    let pb := stepPBridge base stA stP mReq inp.prdata
    CdcWrInv 0#2 r.1.cdc.wr (.mActive none none) ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    (r.1.a2a = pb.1 ∧ r.1.apb = pb.2.1 ∧ (cdcOut r.1.cdc).m = mReq) ∧
    (∀ o ∈ r.2, o.s.b.valid = 0#1) ∧
    (∀ io ∈ pad.zip (runBioChan base s pad).2, isApbPClkAccess io = false) ∧
    r.2 = (runBioChan base s pad).2 ++ [(stepBioChannel base (runBioChan base s pad).1 inp).2] ∧
    let o := (stepBioChannel base (runBioChan base s pad).1 inp).2
    o.paddr = pb.2.2.2.paddr ∧ o.psel = pb.2.2.2.psel ∧ o.penable = pb.2.2.2.penable ∧
    o.pwdata = pb.2.2.2.pwdata ∧ o.pwrite = pb.2.2.2.pwrite := by
  have hBvS : (axi2AhbOutSpec stA).bvalid = 0#1 := by
    have hEq : (stepPBridge base stA stP mReq inp.prdata).2.2.1 = axi2AhbOutSpec stA := by
      dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec]; rfl
    exact hEq ▸ hBv
  rw [runBioChan_append]; generalize hQ : runBioChan base s pad = q; dsimp only
  have hSP := bc_wr_sysPad_run base s pad (.mActive none none) hW hR hPad
    (fun t j _ ha hj => bc_wrOk0 t j hj.1.1 hj.1.2.1 (by rw [ha, hL.1]; exact hBvS))
    (fun t j _ hj => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.2.1)
  rw [hQ] at hSP; rcases hSP with ⟨wQ, rdQ, aQ, pQ, _, _, mQ, bQ, acQ⟩
  rw [runBioChan_singleton]; dsimp only
  have hPb : stepPBridge base q.1.a2a q.1.apb (cdcOut q.1.cdc).m inp.prdata =
      stepPBridge base stA stP mReq inp.prdata := by rw [aQ, pQ, mQ, hL.1, hL.2.1, hL.2.2]
  have hp := bc_pTick base q.1 inp hP
  have hk := bc_wr_keep_mActive base q.1 inp hP wQ rdQ (by rw [aQ, hL.1]; exact hBvS)
  refine ⟨hk.1, hk.2.1,
    ⟨hp.2.2.2.2.1.trans (congrArg Prod.fst hPb),
     hp.2.2.2.2.2.1.trans (congrArg (fun x => x.2.1) hPb),
     hk.2.2.1.trans (mQ.trans hL.2.2)⟩,
    fun o ho => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h1 | rfl
      · exact bQ o h1
      · exact hk.2.2.2,
    acQ, rfl,
    hp.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.paddr) hPb),
    hp.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.psel) hPb),
    hp.2.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.penable) hPb),
    hp.2.2.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.pwdata) hPb),
    hp.2.2.2.2.2.2.2.2.2.2.2.trans (congrArg (fun x => x.2.2.2.pwrite) hPb)⟩

private theorem bc_wr_body6_pad (base : BitVec 24) (st1 : BioChanState)
    (addr wdata : BitVec 32) (body : List BioChanIn)
    (hRange : ahb2ApbInRange base addr = true)
    (hWr1 : CdcWrInv 0#2 st1.cdc.wr (.mActive none none))
    (hRd1 : CdcRdInv 0#2 st1.cdc.rd (.idle none))
    (hStart : WrBodyStart st1.a2a st1.apb addr wdata)
    (hBodyTr : PaddedPrefix IsIdleSysTick
      [IsPTick, IsPTick, IsPTick, IsPTick, IsPTick, IsPTick] body) :
    let res := runBioChan base st1 body
    CdcWrInv 0#2 res.1.cdc.wr (.mBGot 0#2) ∧ CdcRdInv 0#2 res.1.cdc.rd (.idle none) ∧
    Axi2AhbIdleInv res.1.a2a ∧ ApbIdle res.1.apb ∧
    apbPClkAccessEvents body res.2 = [(1#1, addr.extractLsb' 0 12, wdata)] ∧
    (∀ o ∈ res.2, o.s.b.valid = 0#1) := by
  rcases paddedPrefix_cons_split hBodyTr with ⟨p1, i1, t1, rfl, hp1, hi1, hT1⟩
  rcases paddedPrefix_cons_split hT1 with ⟨p2, i2, t2, rfl, hp2, hi2, hT2⟩
  rcases paddedPrefix_cons_split hT2 with ⟨p3, i3, t3, rfl, hp3, hi3, hT3⟩
  rcases paddedPrefix_cons_split hT3 with ⟨p4, i4, t4, rfl, hp4, hi4, hT4⟩
  rcases paddedPrefix_cons_split hT4 with ⟨p5, i5, t5, rfl, hp5, hi5, hT5⟩
  rcases paddedPrefix_singleton_split hT5 with ⟨p6, i6, rfl, hp6, hi6⟩
  let mReq := (cdcOut st1.cdc).m
  have hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1 :=
    ⟨hWr1.2.2.2.2.2.2.2.2.1, hWr1.2.2.2.2.2.2.2.2.2.1, hRd1.2.2.2.2.2.2.2.1⟩
  have hBrdy : mReq.bready = 1#1 := by
    dsimp only [mReq, cdcOut, cdcOutOf, wrOut]; rw [hWr1.2.2.2.2.2.2.2.2.2.2.1]; decide
  have hBody := pBridge_write_body_6cyc base st1.a2a st1.apb mReq addr wdata
    i1.prdata i2.prdata i3.prdata i4.prdata i5.prdata i6.prdata hRange hNo hBrdy hStart
  let pb1 := stepPBridge base st1.a2a st1.apb mReq i1.prdata
  let pb2 := stepPBridge base pb1.1 pb1.2.1 mReq i2.prdata
  let pb3 := stepPBridge base pb2.1 pb2.2.1 mReq i3.prdata
  let pb4 := stepPBridge base pb3.1 pb3.2.1 mReq i4.prdata
  let pb5 := stepPBridge base pb4.1 pb4.2.1 mReq i5.prdata
  let pb6 := stepPBridge base pb5.1 pb5.2.1 mReq i6.prdata
  rcases hBody with ⟨b1v, _, b1e, b2v, _, b2e, b3v, _, _, b3e, _, _, b4v, _, b4s, b4e,
    b4w, b4a, b4d, b5v, _, b5e, b6v, b6br, _, _, b6e, hIdle6, hP6⟩
  have hReassoc : ∀ {α : Type} (a : List α) (x : α) (b : List α), a ++ x :: b = (a ++ [x]) ++ b :=
    fun _ _ _ => by simp
  rw [hReassoc p1 i1, hReassoc p2 i2, hReassoc p3 i3, hReassoc p4 i4, hReassoc p5 i5]
  rw [runBioChan_append]; generalize hR1 : runBioChan base st1 (p1 ++ [i1]) = r1; dsimp only
  have hS1 := bc_wr_body_step_pad base st1 p1 i1 st1.a2a st1.apb mReq ⟨rfl, rfl, rfl⟩
    hWr1 hRd1 hp1 hi1 b1v
  rw [hR1] at hS1; rcases hS1 with ⟨w1, rd1, hL1, bv1, acP1, hO1, _, _, e1, _, _⟩
  rw [runBioChan_append]; generalize hR2 : runBioChan base r1.1 (p2 ++ [i2]) = r2; dsimp only
  have hS2 := bc_wr_body_step_pad base r1.1 p2 i2 pb1.1 pb1.2.1 mReq hL1 w1 rd1 hp2 hi2 b2v
  rw [hR2] at hS2; rcases hS2 with ⟨w2, rd2, hL2, bv2, acP2, hO2, _, _, e2, _, _⟩
  rw [runBioChan_append]; generalize hR3 : runBioChan base r2.1 (p3 ++ [i3]) = r3; dsimp only
  have hS3 := bc_wr_body_step_pad base r2.1 p3 i3 pb2.1 pb2.2.1 mReq hL2 w2 rd2 hp3 hi3 b3v
  rw [hR3] at hS3; rcases hS3 with ⟨w3, rd3, hL3, bv3, acP3, hO3, _, _, e3, _, _⟩
  rw [runBioChan_append]; generalize hR4 : runBioChan base r3.1 (p4 ++ [i4]) = r4; dsimp only
  have hS4 := bc_wr_body_step_pad base r3.1 p4 i4 pb3.1 pb3.2.1 mReq hL3 w3 rd3 hp4 hi4 b4v
  rw [hR4] at hS4; rcases hS4 with ⟨w4, rd4, hL4, bv4, acP4, hO4, pa4, ps4, e4, pd4, pw4⟩
  rw [runBioChan_append]; generalize hR5 : runBioChan base r4.1 (p5 ++ [i5]) = r5; dsimp only
  have hS5 := bc_wr_body_step_pad base r4.1 p5 i5 pb4.1 pb4.2.1 mReq hL4 w4 rd4 hp5 hi5 b5v
  rw [hR5] at hS5; rcases hS5 with ⟨w5, rd5, hL5, bv5, acP5, hO5, _, _, e5, _, _⟩
  -- Step 6 (`p6 ++ [i6]`): `bvalid = 1` on `i6`
  rw [runBioChan_append]; generalize hQ6 : runBioChan base r5.1 p6 = q6; dsimp only
  have hSP6 := bc_wr_sysPad_run base r5.1 p6 (.mActive none none) w5 rd5 hp6
    (fun t j ht _ hj => ⟨hj.1.1, hj.1.2.1, rfl, fun _ =>
      ⟨ht.2.2.2.2.2.2.1,
       (fun h => by rw [ht.2.2.2.2.2.2.2.2.1] at h; cases h),
       (fun h => by rw [ht.2.2.2.2.2.2.2.2.2.1] at h; cases h)⟩⟩)
    (fun t j _ hj => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.2.1)
  rw [hQ6] at hSP6; rcases hSP6 with ⟨w6a, rd6a, a6a, p6a, _, _, m6a, b6a, ac6a⟩
  rw [runBioChan_singleton]; generalize hS6 : stepBioChannel base q6.1 i6 = s6
  have hp6p := bc_pTick base q6.1 i6 hi6; rw [hS6] at hp6p
  have hPb6 : stepPBridge base q6.1.a2a q6.1.apb (cdcOut q6.1.cdc).m i6.prdata = pb6 := by
    rw [a6a, p6a, m6a, hL5.1, hL5.2.1, hL5.2.2]
  have hBv6 : (axi2AhbOutSpec q6.1.a2a).bvalid = 1#1 ∧ (axi2AhbOutSpec q6.1.a2a).bresp = 0#2 := by
    rw [a6a, hL5.1]
    have hEq : pb6.2.2.1 = axi2AhbOutSpec pb5.1 := by
      dsimp only [pb6, stepPBridge]; rw [stepAxi2Ahb_eq_spec]; rfl
    exact ⟨hEq ▸ b6v, hEq ▸ b6br⟩
  have hWr6 : CdcWrInv 0#2 s6.1.cdc.wr (.mBGot 0#2) := by
    have hOk6 : WrStepOk 0#2 q6.1.cdc.wr (cdcWrInOf (bioChanCdcIn q6.1 i6)) :=
      ⟨hi6.1, hi6.2.1, rfl, fun _ =>
        ⟨w6a.2.2.2.2.2.2.1,
         (fun h => by rw [w6a.2.2.2.2.2.2.2.2.1] at h; cases h),
         (fun h => by rw [w6a.2.2.2.2.2.2.2.2.2.1] at h; cases h)⟩⟩
    have h := bc_cdcWr_step base q6.1 i6 (.mActive none none) (.mBGot 0#2) w6a hOk6
      (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi6.2.2.2.2.1, hi6.2.2.2.2.2,
        hBv6.1, hBv6.2])
    rwa [hS6] at h
  have hRd6 := bc_rdIdle_stay_p base q6.1 i6 hi6 rd6a; rw [hS6] at hRd6
  -- Assemble `apbPClkAccessEvents` across all 6 segments
  have hEvSeg : ∀ (p : List BioChanIn) (i : BioChanIn) (st : BioChanState)
      (r : BioChanState × List BioChanOut), r = runBioChan base st (p ++ [i]) →
      (∀ io ∈ p.zip (runBioChan base st p).2, isApbPClkAccess io = false) →
      r.2 = (runBioChan base st p).2 ++ [(stepBioChannel base (runBioChan base st p).1 i).2] →
      (stepBioChannel base (runBioChan base st p).1 i).2.penable = 0#1 →
      apbPClkAccessEvents (p ++ [i]) r.2 = [] := by
    intro p i st r _ hP hO hPe
    rw [hO, apbEv_append (runBioChan_len base st p).symm, apbEv_nil hP]
    simp [apbPClkAccessEvents, isApbPClk_of_pe0 hPe]
  have hE1 := hEvSeg p1 i1 st1 r1 hR1.symm acP1 hO1 (e1.trans b1e)
  have hE2 := hEvSeg p2 i2 r1.1 r2 hR2.symm acP2 hO2 (e2.trans b2e)
  have hE3 := hEvSeg p3 i3 r2.1 r3 hR3.symm acP3 hO3 (e3.trans b3e)
  have hE5 := hEvSeg p5 i5 r4.1 r5 hR5.symm acP5 hO5 (e5.trans b5e)
  have hE4 : apbPClkAccessEvents (p4 ++ [i4]) r4.2 = [(1#1, addr.extractLsb' 0 12, wdata)] := by
    rw [hO4, apbEv_append (runBioChan_len base r3.1 p4).symm, apbEv_nil acP4]
    have hAcc := isApbPClk_of_11 hi4.2.2.2.2.2 (ps4.trans b4s) (e4.trans b4e)
    have hTup : ((stepBioChannel base (runBioChan base r3.1 p4).1 i4).2.pwrite,
        (stepBioChannel base (runBioChan base r3.1 p4).1 i4).2.paddr,
        (stepBioChannel base (runBioChan base r3.1 p4).1 i4).2.pwdata) =
        (1#1, addr.extractLsb' 0 12, wdata) :=
      Prod.ext (pw4.trans b4w) (Prod.ext (pa4.trans b4a) (pd4.trans b4d))
    simp [apbPClkAccessEvents, hAcc, hTup]
  have hE6 : apbPClkAccessEvents (p6 ++ [i6]) (q6.2 ++ [s6.2]) = [] := by
    rw [apbEv_append (hQ6 ▸ runBioChan_len base r5.1 p6).symm, apbEv_nil ac6a]
    have hPe6 : s6.2.penable = 0#1 :=
      hp6p.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.2.2.2.penable) hPb6).trans b6e)
    simp [apbPClkAccessEvents, isApbPClk_of_pe0 hPe6]
  have hLen1 : (p1 ++ [i1]).length = r1.2.length := (hR1 ▸ runBioChan_len base st1 _).symm
  have hLen2 : (p2 ++ [i2]).length = r2.2.length := (hR2 ▸ runBioChan_len base r1.1 _).symm
  have hLen3 : (p3 ++ [i3]).length = r3.2.length := (hR3 ▸ runBioChan_len base r2.1 _).symm
  have hLen4 : (p4 ++ [i4]).length = r4.2.length := (hR4 ▸ runBioChan_len base r3.1 _).symm
  have hLen5 : (p5 ++ [i5]).length = r5.2.length := (hR5 ▸ runBioChan_len base r4.1 _).symm
  refine ⟨hWr6, hRd6, (hp6p.2.2.2.2.1.trans (congrArg Prod.fst hPb6)) ▸ hIdle6,
    (hp6p.2.2.2.2.2.1.trans (congrArg (fun x => x.2.1) hPb6)) ▸ hP6, ?_, ?_⟩
  · rw [apbEv_append hLen1, apbEv_append hLen2, apbEv_append hLen3, apbEv_append hLen4,
      apbEv_append hLen5, hE1, hE2, hE3, hE4, hE5, hE6]; rfl
  · intro o ho; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h1 | h2 | h3 | h4 | h5 | h6a | rfl
    · exact bv1 o h1
    · exact bv2 o h2
    · exact bv3 o h3
    · exact bv4 o h4
    · exact bv5 o h5
    · exact b6a o h6a
    · rw [hp6p.2.2.2.2.2.2.1]; exact w6a.2.2.2.2.2.1

private theorem bc_wr_accept_rd0 (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) (hAl : addr.extractLsb' 0 1 = 0#1)
    (hP : IsPTick inp)
    (hWr : CdcWrInv 0#2 st.cdc.wr (.mActive (some (addr, 0#3)) (some (wdata, wstrb))))
    (hRd : CdcRdInv 0#2 st.cdc.rd (.idle none))
    (hA2a : Axi2AhbIdleInv st.a2a) (hRd0 : st.a2a.cmd.read = 0#1) (hAp : ApbIdle st.apb) :
    let r := stepBioChannel base st inp
    CdcWrInv 0#2 r.1.cdc.wr (.mActive none none) ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    WrBodyStart r.1.a2a r.1.apb addr wdata ∧ r.2.s.b.valid = 0#1 ∧
    isApbPClkAccess (inp, r.2) = false := by
  have hp := bc_pTick base st inp hP
  rcases hA2a with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hAp with ⟨hF, hPs, hPe⟩
  have hOut : (axi2AhbOutSpec st.a2a).awready = 1#1 ∧ (axi2AhbOutSpec st.a2a).wready = 1#1 ∧
      (axi2AhbOutSpec st.a2a).bvalid = 0#1 := by simp [axi2AhbOutSpec, h1, hRd0, h8, h6, h9]
  have hWr' := bc_cdcWr_step base st inp
    (.mActive (some (addr, 0#3)) (some (wdata, wstrb))) (.mActive none none)
    hWr (bc_wrOk0 st inp hP.1 hP.2.1 hOut.2.2)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hP.2.2.2.2.1, hP.2.2.2.2.2,
      hOut.1, hOut.2.1, hOut.2.2])
  have hRd' := bc_rdIdle_stay_p base st inp hP hRd
  have ⟨hmAwv, hmAwa, _⟩ := hWr.2.2.2.2.2.2.2.2.1
  have ⟨hmWv, hmWd, _⟩ := hWr.2.2.2.2.2.2.2.2.2.1
  have hStep : WrBodyStart (stepBioChannel base st inp).1.a2a
      (stepBioChannel base st inp).1.apb addr wdata ∧
      (stepBioChannel base st inp).2.penable = 0#1 := by
    rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrBodyStart, WrQuiet,
      ApbIdle, h1, hRd0, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      hF, hPs, hPe, hmAwv, hmAwa, hmWv, hmWd, hRd.2.2.2.2.2.2.2.1, hAl]
  exact ⟨hWr', hRd', hStep.1, by rw [hp.2.2.2.2.2.2.1]; exact hWr.2.2.2.2.2.1,
    isApbPClk_of_pe0 hStep.2⟩

private theorem bc_wr_accept_rd1_pad (base : BitVec 24) (st : BioChanState) (acc : List BioChanIn)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) (hAl : addr.extractLsb' 0 1 = 0#1)
    (hWr : CdcWrInv 0#2 st.cdc.wr (.mActive (some (addr, 0#3)) (some (wdata, wstrb))))
    (hRd : CdcRdInv 0#2 st.cdc.rd (.idle none))
    (hA2a : Axi2AhbIdleInv st.a2a) (hRd1 : st.a2a.cmd.read = 1#1) (hAp : ApbIdle st.apb)
    (hAcc : PaddedPrefix IsIdleSysTick [IsPTick, IsPTick] acc) :
    let r := runBioChan base st acc
    CdcWrInv 0#2 r.1.cdc.wr (.mActive none none) ∧ CdcRdInv 0#2 r.1.cdc.rd (.idle none) ∧
    WrBodyStart r.1.a2a r.1.apb addr wdata ∧
    (∀ o ∈ r.2, o.s.b.valid = 0#1) ∧ (∀ io ∈ acc.zip r.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_cons_split hAcc with ⟨pA, iA, rest, rfl, hpA, hiA, hRest⟩
  rcases paddedPrefix_singleton_split hRest with ⟨pB, iB, rfl, hpB, hiB⟩
  rw [runBioChan_append]; generalize hPA : runBioChan base st pA = qA; dsimp only
  have hQA := bc_wr_sysPad_run base st pA (.mActive (some (addr, 0#3)) (some (wdata, wstrb)))
    hWr hRd hpA
    (fun t j _ ha hj => bc_wrOk0 t j hj.1.1 hj.1.2.1 (ha ▸ (bc_idle_bv_rv0 hA2a).1))
    (fun t j _ hj => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.2.1)
  rw [hPA] at hQA; rcases hQA with ⟨wAa, rdAa, aAa, pAa, _, _, _, bAa, acAa⟩
  rw [runBioChan_cons_eq]; generalize hIA : stepBioChannel base qA.1 iA = rA
  have hpAp := bc_pTick base qA.1 iA hiA
  have hA2a' : Axi2AhbIdleInv qA.1.a2a := aAa ▸ hA2a
  have hRd1' : qA.1.a2a.cmd.read = 1#1 := by rw [aAa]; exact hRd1
  have hAp' : ApbIdle qA.1.apb := pAa ▸ hAp
  rcases hA2a' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hAp' with ⟨hF, hPs, hPe⟩
  have hOutA : (axi2AhbOutSpec qA.1.a2a).awready = 0#1 ∧ (axi2AhbOutSpec qA.1.a2a).wready = 1#1 ∧
      (axi2AhbOutSpec qA.1.a2a).bvalid = 0#1 := by simp [axi2AhbOutSpec, h1, hRd1', h8, h6, h9]
  have hWrA := bc_cdcWr_step base qA.1 iA
    (.mActive (some (addr, 0#3)) (some (wdata, wstrb))) (.mActive (some (addr, 0#3)) none)
    wAa (bc_wrOk0 qA.1 iA hiA.1 hiA.2.1 hOutA.2.2)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hiA.2.2.2.2.1, hiA.2.2.2.2.2,
      hOutA.1, hOutA.2.1, hOutA.2.2])
  have hRdA := bc_rdIdle_stay_p base qA.1 iA hiA rdAa
  rw [hIA] at hWrA hRdA hpAp
  have ⟨hmAwv, _, _⟩ := wAa.2.2.2.2.2.2.2.2.1
  have ⟨hmWv, hmWd, _⟩ := wAa.2.2.2.2.2.2.2.2.2.1
  have hStepA : rA.1.a2a.cmd.read = 0#1 ∧ rA.1.a2a.cmd.cmdEmpty = 1#1 ∧
      rA.1.a2a.ctrl.wdataPhase = 0#1 ∧ rA.1.a2a.ctrl.htrans = 0#2 ∧
      rA.1.a2a.wr.burstCnt = 1#2 ∧ rA.1.a2a.wr.dataFifo.dout = wdata ∧
      rA.1.a2a.wr.dataFifo.doutEmpty = 0#1 ∧ rA.1.a2a.wr.respEmpty = 1#1 ∧
      WrQuiet rA.1.a2a ∧ ApbIdle rA.1.apb ∧ rA.2.penable = 0#1 := by
    rw [hpAp.2.2.2.2.1, hpAp.2.2.2.2.2.1, hpAp.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrQuiet, ApbIdle,
      h1, hRd1', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      hF, hPs, hPe, hmAwv, hmWv, hmWd, rdAa.2.2.2.2.2.2.2.1]
  rcases hStepA with ⟨aRd, aCe, aWp, aHt, aWb, aWd, aWde, aRe,
    ⟨q1, q2, q3, q4, q5, q6, q7⟩, ⟨aF, aPs, aPe⟩, oAPe⟩
  have hOutB0 : (axi2AhbOutSpec rA.1.a2a).awready = 1#1 ∧
      (axi2AhbOutSpec rA.1.a2a).bvalid = 0#1 := by
    simp [axi2AhbOutSpec, aCe, aRd, aRe, q4]
  rw [runBioChan_append]; generalize hPB : runBioChan base rA.1 pB = qB; dsimp only
  have hQB := bc_wr_sysPad_run base rA.1 pB (.mActive (some (addr, 0#3)) none) hWrA hRdA hpB
    (fun t j _ ha hj => bc_wrOk0 t j hj.1.1 hj.1.2.1 (ha ▸ hOutB0.2))
    (fun t j _ hj => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.2.1)
  rw [hPB] at hQB; rcases hQB with ⟨wBa, rdBa, aBa, pBa, _, _, _, bBa, acBa⟩
  rw [runBioChan_singleton]; generalize hIB : stepBioChannel base qB.1 iB = rB
  have hpBp := bc_pTick base qB.1 iB hiB
  have hWrB := bc_cdcWr_step base qB.1 iB (.mActive (some (addr, 0#3)) none) (.mActive none none)
    wBa (bc_wrOk0 qB.1 iB hiB.1 hiB.2.1 (aBa ▸ hOutB0.2))
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hiB.2.2.2.2.1, hiB.2.2.2.2.2,
      aBa, hOutB0.1, hOutB0.2])
  have hRdB := bc_rdIdle_stay_p base qB.1 iB hiB rdBa
  rw [hIB] at hWrB hRdB hpBp
  have hmAwv' : qB.1.cdc.wr.mDom.m_axil_awvalid_reg = 1#1 := wBa.2.2.2.2.2.2.2.2.1.1
  have hmAwa' : qB.1.cdc.wr.mDom.m_axil_awaddr_reg = addr := wBa.2.2.2.2.2.2.2.2.1.2.1
  have hmWv' : qB.1.cdc.wr.mDom.m_axil_wvalid_reg = 0#1 := wBa.2.2.2.2.2.2.2.2.2.1
  have hmArv' : qB.1.cdc.rd.mDom.m_axil_arvalid_reg = 0#1 := rdBa.2.2.2.2.2.2.2.1
  have hStepB : WrBodyStart rB.1.a2a rB.1.apb addr wdata ∧ rB.2.penable = 0#1 := by
    rw [hpBp.2.2.2.2.1, hpBp.2.2.2.2.2.1, hpBp.2.2.2.2.2.2.2.2.2.1, aBa, pBa]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, WrBodyStart, WrQuiet,
      ApbIdle, aRd, aCe, aWp, aHt, aWb, aWd, aWde, aRe, q1, q2, q3, q4, q5, q6, q7,
      aF, aPs, aPe, hmAwv', hmAwa', hmWv', hmArv', hAl]
  have hlA : pA.length = qA.2.length := (hPA ▸ runBioChan_len base st pA).symm
  have hlB : pB.length = qB.2.length := (hPB ▸ runBioChan_len base rA.1 pB).symm
  refine ⟨hWrB, hRdB, hStepB.1, fun o ho => ?_, fun io hio => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h1 | rfl | h2 | rfl
    · exact bAa o h1
    · rw [hpAp.2.2.2.2.2.2.1]; exact wAa.2.2.2.2.2.1
    · exact bBa o h2
    · rw [hpBp.2.2.2.2.2.2.1]; exact wBa.2.2.2.2.2.1
  · rw [zip_append_of_len hlA] at hio; simp only [List.mem_append, List.zip_cons_cons,
      List.mem_cons] at hio
    rcases hio with h1 | rfl | hRest
    · exact acAa io h1
    · exact isApbPClk_of_pe0 oAPe
    · rw [zip_append_of_len hlB] at hRest
      simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hRest
      rcases hRest with h2 | rfl
      · exact acBa io h2
      · exact isApbPClk_of_pe0 hStepB.2

private theorem bc_wr_finish_pad (base : BitVec 24) (st0 : BioChanState)
    (pRsp sSync1 sAck pSync2 sSync3 padPost : List BioChanIn)
    (hW0 : CdcWrInv 0#2 st0.cdc.wr (.mBGot 0#2)) (hR0 : CdcRdInv 0#2 st0.cdc.rd (.idle none))
    (hA0 : Axi2AhbIdleInv st0.a2a) (hP0 : ApbIdle st0.apb)
    (h6 : PaddedPrefix IsIdleSysTick [IsPTick] pRsp)
    (h7 : PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] sSync1)
    (h8 : ∃ i, sAck = [i] ∧ IsIdleSysTick i ∧ i.s.bready = 1#1)
    (h9 : PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick] pSync2)
    (h10 : PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] sSync3)
    (h11 : ∀ i ∈ padPost, IsIdleTick i) :
    let insPost := ((((pRsp ++ sSync1) ++ sAck) ++ pSync2) ++ sSync3) ++ padPost
    let res := runBioChan base st0 insPost
    BioChanIdleInv res.1 ∧ (∃ o ∈ res.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
    (∀ io ∈ insPost.zip res.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_singleton_split h6 with ⟨pR0, iR0, rfl, hpR0, hiR0⟩
  rcases h8 with ⟨iAck, rfl, hiAck, hBrdy⟩
  refine runBioChan_chain6 base st0 (pR0 ++ [iR0]) sSync1 [iAck] pSync2 sSync3 padPost
    (fun res => BioChanIdleInv res.1 ∧ (∃ o ∈ res.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
      (∀ io ∈ (((((pR0 ++ [iR0]) ++ sSync1) ++ [iAck]) ++ pSync2) ++ sSync3 ++ padPost).zip res.2,
        isApbPClkAccess io = false)) ?_
  intro rR hR qS1 hS1 rA hA qP2 hP2 qS3 hS3 qPP hPP
  -- 1. pRsp = pR0 ++ [iR0]
  rw [runBioChan_append] at hR; generalize hPR0 : runBioChan base st0 pR0 = qR0 at hR
  dsimp only at hR; rw [runBioChan_singleton] at hR; dsimp only at hR
  generalize hIR0 : stepBioChannel base qR0.1 iR0 = sR0 at hR
  have hReq1 : rR.1 = sR0.1 ∧ rR.2 = qR0.2 ++ [sR0.2] := by rw [hR]; exact ⟨rfl, rfl⟩
  rw [hReq1.1] at hS1
  have hQR0 := bc_wr_sysPad_run base st0 pR0 (.mBGot 0#2) hW0 hR0 hpR0
    (fun t j _ ha hj => bc_wrOk0 t j hj.1.1 hj.1.2.1 (ha ▸ (bc_idle_bv_rv0 hA0).1))
    (fun t j _ hj => by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.2.1)
  rw [hPR0] at hQR0; rcases hQR0 with ⟨w0a, rd0a, a0a, p0a, _, _, _, _, ac0a⟩
  have ⟨w0, rd0, a0, _, ap0, sD0, _, ac0⟩ := bc_wrP base qR0.1 iR0 hiR0 (.mBGot 0#2) (.rspProp 0#2)
    w0a rd0a (a0a ▸ hA0) (p0a ▸ hP0) w0a.2.2.2.2.2.2.2.2.1 w0a.2.2.2.2.2.2.2.2.2.1
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hiR0.2.2.2.2.1, hiR0.2.2.2.2.2])
  rw [hIR0] at w0 rd0 a0 ap0 sD0 ac0
  have hms0 : sR0.1.cdc.wr.sDom.m_flag_sync_reg_1 = ~~~1#1 ∧
      sR0.1.cdc.wr.sDom.m_flag_sync_reg_2 = ~~~1#1 := by
    rw [sD0]; exact w0a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  -- 2. sSync1
  have hQS1 := bc_wr_3s_sync_pad base sR0.1 sSync1 (.rspProp 0#2) (.reqClr (some 0#2)) 1#1
    w0 rd0 a0 ap0 hms0 h7
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1⟩)
    (fun t i _ hi => by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.2.2.2.2.1])
    (fun t i ht hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.1.2.2.2.2.1, hi.1.2.2.2.2.2,
        Axil.CdcWr.syncTap, ht])
    (fun t i ht hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.1.2.2.2.2.1, hi.1.2.2.2.2.2,
        Axil.CdcWr.syncTap, ht])
  rw [← hS1] at hQS1; rcases hQS1 with ⟨w1, rd1, a1, ap1, ⟨tS1, htS1, hmdS1⟩, ac1⟩
  -- 3. sAck = [iAck]
  rw [runBioChan_singleton] at hA; dsimp only at hA
  generalize hIA : stepBioChannel base qS1.1 iAck = sA at hA
  have hAeq : rA.1 = sA.1 ∧ rA.2 = [sA.2] := by rw [hA]; exact ⟨rfl, rfl⟩
  rw [hAeq.1] at hP2
  have ⟨wA, rdA, aA, apA, wmA, _, bA, acA⟩ := bc_wrS base qS1.1 iAck hiAck.1
    (.reqClr (some 0#2)) (.reqClr none) hiAck.2.2.2 w1 rd1
    (bc_wrOk0 qS1.1 iAck hiAck.1.1 hiAck.1.2.1 (bc_idle_bv_rv0 a1).1)
    (by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hiAck.1.2.2.2.2.1, hiAck.1.2.2.2.2.2, hBrdy])
  rw [hIA] at wA rdA aA apA wmA bA acA
  have hssA : sA.1.cdc.wr.mDom.s_flag_sync_reg_1 = ~~~0#1 ∧
      sA.1.cdc.wr.mDom.s_flag_sync_reg_2 = ~~~0#1 := by
    rw [wmA, hmdS1]; exact htS1.2.2.2.2.2.2.2.2.2.2.2.2.1.1 rfl
  -- 4. pSync2
  have hQP2 := bc_wr_3p_sync_pad base sA.1 pSync2 (.reqClr none) (.rspClr none) 0#1
    wA rdA (aA ▸ a1) (apA ▸ ap1) hssA h9
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.1, ht.2.2.2.2.2.1⟩)
    (fun t i _ hi => by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.1.2.2.2.2.2])
    (fun t i ht hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.2.2.2.2.1, hi.2.2.2.2.2,
        Axil.CdcWr.syncTap, ht])
    (fun t i ht hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.2.2.2.2.1, hi.2.2.2.2.2,
        Axil.CdcWr.syncTap, ht])
  rw [← hP2] at hQP2; rcases hQP2 with ⟨w2, rd2, a2, _, ap2, ⟨tP2, htP2, hsdP2⟩, _, ac2⟩
  have hms2 : qP2.1.cdc.wr.sDom.m_flag_sync_reg_1 = ~~~0#1 ∧
      qP2.1.cdc.wr.sDom.m_flag_sync_reg_2 = ~~~0#1 := by
    rw [hsdP2]; exact htP2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  -- 5. sSync3
  have hQS3 := bc_wr_3s_sync_pad base qP2.1 sSync3 (.rspClr none) (.idle none) 0#1
    w2 rd2 a2 ap2 hms2 h10
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1⟩)
    (fun t i _ hi => by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.2.2.2.2.1])
    (fun t i ht hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.1.2.2.2.2.1, hi.1.2.2.2.2.2,
        Axil.CdcWr.syncTap, ht])
    (fun t i ht hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.1.2.2.2.2.1, hi.1.2.2.2.2.2,
        Axil.CdcWr.syncTap, ht])
  rw [← hS3] at hQS3; rcases hQS3 with ⟨w3, rd3, a3, ap3, _, ac3⟩
  -- 6. padPost
  have hQPP := bioChannel_idle_pad_preserved base qS3.1 padPost
    ⟨⟨w3, rd3⟩, a3, ap3.1, ap3.2.1, ap3.2.2⟩ h11
  rw [← hPP] at hQPP; rcases hQPP with ⟨hIdleEnd, _, _, acPP⟩
  have hl0 : pR0.length = qR0.2.length := (hPR0 ▸ runBioChan_len base st0 pR0).symm
  have hlR : (pR0 ++ [iR0]).length = rR.2.length := by rw [hReq1.2]; simp [hl0]
  have hl1 : sSync1.length = qS1.2.length := (hS1.symm ▸ runBioChan_len base sR0.1 sSync1).symm
  have hlA : [iAck].length = rA.2.length := by rw [hAeq.2]; rfl
  have hl2 : pSync2.length = qP2.2.length := (hP2.symm ▸ runBioChan_len base sA.1 pSync2).symm
  have hl3 : sSync3.length = qS3.2.length := (hS3.symm ▸ runBioChan_len base qP2.1 sSync3).symm
  have hlR' : pR0.length + 1 = rR.2.length := by simpa using hlR
  have hlA' : 1 = rA.2.length := by simpa using hlA
  refine ⟨hIdleEnd,
    ⟨sA.2, by rw [hAeq.2]; simp only [List.mem_append, List.mem_cons, or_true, true_or],
      by rw [bA]; exact w1.2.2.2.2.2.1⟩, fun io hio => ?_⟩
  rw [zip_append_of_len (by simp [hl1, hl2, hl3]; omega),
    zip_append_of_len (by simp [hl1, hl2]; omega),
    zip_append_of_len (by simp [hl1]; omega),
    zip_append_of_len (by simp [hl1]; omega),
    zip_append_of_len hlR, hReq1.2, hAeq.2, zip_append_of_len hl0] at hio
  simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hio
  rcases hio with (((((hA1 | rfl) | hB) | rfl) | hC) | hD) | hE
  · exact ac0a io hA1
  · exact ac0
  · exact ac1 io hB
  · exact acA
  · exact ac2 io hC
  · exact ac3 io hD
  · exact acPP io hE

public section

/-- **Universal (`∀`) Clean-Schedule `qBioChannel` Write Refinement (`2,842` FF, `Impl ⊆ Spec`):**
For EVERY idle state `st0` (`cmd.read ∈ {0, 1}`), EVERY aligned in-range write, and EVERY legal
two-clock schedule `(insPre, insPost)` satisfying `BioChanCleanWriteSched` (arbitrary pre/post idle
padding, arbitrary `f_sys : f_p` clock-ratio interleaving, arbitrary `prdata`):
1. Emits **EXACTLY ONE** `p_clk`-edge APB write ACCESS `(1#1, addr[11:0], wdata)`,
2. **ZERO early `BVALID`** on every cycle of `insPre` (through APB SETUP+ACCESS & bridge finish),
3. Delivers `BVALID = 1, BRESP = 0` inside `insPost` with zero spurious APB ACCESS beats,
4. Returns cleanly to `BioChanIdleInv`. -/
theorem bioChannel_write_clean_apb (base : BitVec 24) (st0 : BioChanState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4)
    (hInv : BioChanIdleInv st0) (hRange : ahb2ApbInRange base addr = true)
    (hAl : addr.extractLsb' 0 1 = 0#1)
    (insPre insPost : List BioChanIn)
    (hSched : BioChanCleanWriteSched st0.a2a.cmd.read addr wdata wstrb insPre insPost) :
    let rPre  := runBioChan base st0 insPre
    let rPost := runBioChan base rPre.1 insPost
    apbPClkAccessEvents (insPre ++ insPost) (rPre.2 ++ rPost.2) =
      [(1#1, addr.extractLsb' 0 12, wdata)] ∧
    (∀ o ∈ rPre.2, o.s.b.valid = 0#1) ∧
    (∃ o ∈ rPost.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
    (∀ io ∈ insPost.zip rPost.2, isApbPClkAccess io = false) ∧
    BioChanIdleInv rPost.1 := by
  rcases hSched with ⟨padPre, launch, syncReq, acc, body, pRsp, sSync1, sAck, pSync2, sSync3,
    padPost, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  let insPost := ((((pRsp ++ sSync1) ++ sAck) ++ pSync2) ++ sSync3) ++ padPost
  refine runBioChan_chain5_post base st0 padPre launch syncReq acc body insPost
    (fun rPre rPost =>
      apbPClkAccessEvents (((((padPre ++ launch) ++ syncReq) ++ acc) ++ body) ++ insPost)
        (rPre.2 ++ rPost.2) = [(1#1, addr.extractLsb' 0 12, wdata)] ∧
      (∀ o ∈ rPre.2, o.s.b.valid = 0#1) ∧
      (∃ o ∈ rPost.2, o.s.b.valid = 1#1 ∧ o.s.b.resp = 0#2) ∧
      (∀ io ∈ insPost.zip rPost.2, isApbPClkAccess io = false) ∧ BioChanIdleInv rPost.1) ?_
  intro rPP hPP rLn hLn rSy hSy rAc hAc rBd hBd rPo hPo
  have hQPP := bioChannel_idle_pad_preserved base st0 padPre hInv h1
  rw [← hPP] at hQPP; rcases hQPP with ⟨hInv1, hRd1, hB1, hAc1⟩
  have hQLn := bc_wr_launch_pad base rPP.1 addr wdata wstrb launch hInv1 h2
  rw [← hLn] at hQLn; rcases hQLn with ⟨wLn, rdLn, aLn, arLn, apLn, hs1, hs2, hB2, hAc2⟩
  have hQSy := bc_wr_3p_sync_pad base rLn.1 syncReq (.reqProp addr 0#3 wdata wstrb)
    (.mActive (some (addr, 0#3)) (some (wdata, wstrb))) 1#1 wLn rdLn aLn apLn ⟨hs1, hs2⟩ h3
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.1, ht.2.2.2.2.2.2.2.2.2.1⟩)
    (fun t i _ hi => by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.1.2.2.2.2.2])
    (fun t i ht hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.2.2.2.2.1, hi.2.2.2.2.2,
        Axil.CdcWr.syncTap, ht])
    (fun t i ht hi => by
      simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hi.2.2.2.2.1, hi.2.2.2.2.2,
        Axil.CdcWr.syncTap, ht])
  rw [← hSy] at hQSy; rcases hQSy with ⟨wSy, rdSy, aSy, arSy, apSy, _, hB3, hAc3⟩
  have hCmdEq : rSy.1.a2a.cmd.read = st0.a2a.cmd.read := by rw [arSy, arLn, hRd1]
  have hQAc : CdcWrInv 0#2 rAc.1.cdc.wr (.mActive none none) ∧
      CdcRdInv 0#2 rAc.1.cdc.rd (.idle none) ∧ WrBodyStart rAc.1.a2a rAc.1.apb addr wdata ∧
      (∀ o ∈ rAc.2, o.s.b.valid = 0#1) ∧ (∀ io ∈ acc.zip rAc.2, isApbPClkAccess io = false) := by
    have hCases : st0.a2a.cmd.read = 0#1 ∨ st0.a2a.cmd.read = 1#1 := by
      generalize st0.a2a.cmd.read = b; revert b; decide
    rcases hCases with h0 | h1c
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at h4
      rcases paddedPrefix_singleton_split h4 with ⟨pA, iA, rfl, hpA, hiA⟩
      rw [runBioChan_append] at hAc
      generalize hPA : runBioChan base rSy.1 pA = qA at hAc; dsimp only at hAc
      have hQA := bc_wr_sysPad_run base rSy.1 pA
        (.mActive (some (addr, 0#3)) (some (wdata, wstrb))) wSy rdSy hpA
        (fun t j _ ha hj => bc_wrOk0 t j hj.1.1 hj.1.2.1 (ha ▸ (bc_idle_bv_rv0 aSy).1))
        (fun t j _ hj => by simp [nextWrPhase, cdcWrInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
        (fun t ht => ht.2.2.2.2.2.1)
      rw [hPA] at hQA; rcases hQA with ⟨wAa, rdAa, aAa, pAa, _, _, _, bAa, acAa⟩
      rw [runBioChan_singleton] at hAc; dsimp only at hAc
      have hStep := bc_wr_accept_rd0 base qA.1 iA addr wdata wstrb hAl hiA wAa rdAa
        (aAa ▸ aSy) (by rw [aAa, hCmdEq]; exact h0) (pAa ▸ apSy)
      rw [hAc]; refine ⟨hStep.1, hStep.2.1, hStep.2.2.1, fun o ho => ?_, fun io hio => ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with hm | rfl
        · exact bAa o hm
        · exact hStep.2.2.2.1
      · rw [zip_append_of_len (hPA ▸ runBioChan_len base rSy.1 pA).symm] at hio
        simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_cons, List.not_mem_nil, or_false] at hio
        rcases hio with hm | rfl
        · exact acAa io hm
        · exact hStep.2.2.2.2
    · simp only [h1c, show (1#1 == 0#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at h4
      have hStep := bc_wr_accept_rd1_pad base rSy.1 acc addr wdata wstrb hAl wSy rdSy aSy
        (hCmdEq.trans h1c) apSy h4
      rwa [← hAc] at hStep
  rcases hQAc with ⟨wAc, rdAc, hStart, hB4, hAc4⟩
  have hQBd := bc_wr_body6_pad base rAc.1 addr wdata body hRange wAc rdAc hStart h5
  rw [← hBd] at hQBd; rcases hQBd with ⟨wBd, rdBd, aBd, apBd, hEvBd, hB5⟩
  have hQPo := bc_wr_finish_pad base rBd.1 pRsp sSync1 sAck pSync2 sSync3 padPost
    wBd rdBd aBd apBd h6 h7 h8 h9 h10 h11
  dsimp only at hQPo ⊢; rw [← hPo] at hQPo; rcases hQPo with ⟨hIdleEnd, hDeliv, hAcPo⟩
  have hL1 : padPre.length = rPP.2.length := (hPP.symm ▸ runBioChan_len base st0 padPre).symm
  have hL2 : launch.length = rLn.2.length := (hLn.symm ▸ runBioChan_len base rPP.1 launch).symm
  have hL3 : syncReq.length = rSy.2.length := (hSy.symm ▸ runBioChan_len base rLn.1 syncReq).symm
  have hL4 : acc.length = rAc.2.length := (hAc.symm ▸ runBioChan_len base rSy.1 acc).symm
  have hL5 : body.length = rBd.2.length := (hBd.symm ▸ runBioChan_len base rAc.1 body).symm
  refine ⟨?_, ?_, hDeliv, hAcPo, hIdleEnd⟩
  · rw [apbEv_append (by simp [hL1, hL2, hL3, hL4, hL5]),
      apbEv_append (by simp [hL1, hL2, hL3, hL4]),
      apbEv_append (by simp [hL1, hL2, hL3]),
      apbEv_append (by simp [hL1, hL2]), apbEv_append hL1,
      apbEv_nil hAc1, apbEv_nil hAc2, apbEv_nil hAc3, apbEv_nil hAc4, hEvBd, apbEv_nil hAcPo]; rfl
  · intro o ho; simp only [List.mem_append] at ho
    rcases ho with (((hA | hB) | hC) | hD) | hE
    · exact (hB1 o hA).1
    · exact hB2 o hB
    · exact hB3 o hC
    · exact hB4 o hD
    · exact hB5 o hE

end

/-! ## 4. Universal (`∀`) `2,842`-FF `qBioChannel` Read Refinement (`Impl ⊆ Spec`) -/

private theorem bc_rd_launch_pad (base : BitVec 24) (st0 : BioChanState)
    (addr : BitVec 32) (launch : List BioChanIn) (hInv : BioChanIdleInv st0)
    (hL : PaddedPrefix IsPTick [IsRdLaunchTick addr, IsIdleSysTick] launch) :
    let res := runBioChan base st0 launch
    CdcWrInv 0#2 res.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 res.1.cdc.rd (.reqProp addr 0#3) ∧
    Axi2AhbIdleInv res.1.a2a ∧ res.1.a2a.cmd.read = st0.a2a.cmd.read ∧ ApbIdle res.1.apb ∧
    res.1.cdc.rd.mDom.s_flag_sync_reg_1 = ~~~1#1 ∧ res.1.cdc.rd.mDom.s_flag_sync_reg_2 = ~~~1#1 ∧
    (∀ o ∈ res.2, o.s.r.valid = 0#1) ∧ (∀ io ∈ launch.zip res.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_cons_split hL with ⟨p0, i0, r0, rfl, hp0, hi0, hL1⟩
  rcases paddedPrefix_singleton_split hL1 with ⟨p1, i1, rfl, hp1, hi1⟩
  rw [runBioChan_append]; generalize hP0 : runBioChan base st0 p0 = q0; dsimp only
  have hQ0 := bioChannel_idle_pad_preserved base st0 p0 hInv (fun x hx => Or.inr (hp0 x hx))
  rw [hP0] at hQ0; rcases hQ0 with ⟨⟨⟨w0a, rd0a⟩, a0a, f0a, ps0a, pe0a⟩, ar0a, b0a, ac0a⟩
  have hAp0a : ApbIdle q0.1.apb := ⟨f0a, ps0a, pe0a⟩
  rw [runBioChan_cons_eq]; generalize hI0 : stepBioChannel base q0.1 i0 = s0
  have ⟨w0, rd0, a0, ap0, _, _, rO0, ac0⟩ := bc_rdS base q0.1 i0 hi0.1
    (.idle none) (.captured addr 0#3) hi0.2.1 hi0.2.2.1 w0a rd0a (bc_idle_bv_rv0 a0a).1
    (bc_rdOk0 q0.1 i0 hi0.1.1 hi0.1.2.1 (bc_idle_bv_rv0 a0a).2)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi0.1.2.2.2.2.1, hi0.2.2.2.1,
          hi0.2.2.2.2.1])
  rw [hI0] at w0 rd0 a0 ap0 rO0 ac0
  rw [runBioChan_append]; generalize hP1 : runBioChan base s0.1 p1 = q1; dsimp only
  have hQ1 := bc_rd_pPad_run base s0.1 p1 (.captured addr 0#3) w0 rd0 (a0 ▸ a0a) (ap0 ▸ hAp0a) hp1
    (fun t ht => ht.2.2.2.2.2.2.2.2.2.1)
    (fun t i _ hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.2.2.2.2.1])
  rw [hP1] at hQ1; rcases hQ1 with ⟨w1a, rd1a, a1a, ar1a, ap1a, _, rO1a, ac1a⟩
  rw [runBioChan_singleton]; generalize hI1 : stepBioChannel base q1.1 i1 = s1
  have ⟨w1, rd1, a1, ap1, _, rm1, rO1, ac1⟩ := bc_rdS base q1.1 i1 hi1.1
    (.captured addr 0#3) (.reqProp addr 0#3) hi1.2.1 hi1.2.2.1 w1a rd1a (bc_idle_bv_rv0 a1a).1
    (bc_rdOk0 q1.1 i1 hi1.1.1 hi1.1.2.1 (bc_idle_bv_rv0 a1a).2)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi1.1.2.2.2.2.1])
  rw [hI1] at w1 rd1 a1 ap1 rm1 rO1 ac1
  have hSync1 : s1.1.cdc.rd.mDom.s_flag_sync_reg_1 = ~~~1#1 ∧
      s1.1.cdc.rd.mDom.s_flag_sync_reg_2 = ~~~1#1 := by
    rw [rm1]; exact rd1a.2.2.2.2.2.2.2.2.2.2.2.1.1 rfl
  have hl0 : p0.length = q0.2.length := (hP0 ▸ runBioChan_len base st0 p0).symm
  have hl1 : p1.length = q1.2.length := (hP1 ▸ runBioChan_len base s0.1 p1).symm
  refine ⟨w1, rd1, a1 ▸ a1a, by rw [a1, ar1a, a0, ar0a], ap1 ▸ ap1a, hSync1.1, hSync1.2,
    fun o ho => ?_, fun io hio => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h1 | rfl | h2 | rfl
    · exact (b0a o h1).2
    · rw [rO0]; exact rd0a.2.2.2.2.1
    · exact (rO1a o h2).trans rd0.2.2.2.2.2.2.1
    · rw [rO1]; exact rd1a.2.2.2.2.2.2.1
  · rw [zip_append_of_len hl0] at hio; simp only [List.mem_append, List.zip_cons_cons,
      List.mem_cons] at hio
    rcases hio with h1 | rfl | hRest
    · exact ac0a io h1
    · exact ac0
    · rw [zip_append_of_len hl1] at hRest
      simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hRest
      rcases hRest with h2 | rfl
      · exact ac1a io h2
      · exact ac1

private theorem bc_rd_keep_mRWait (base : BitVec 24) (s : BioChanState) (inp : BioChanIn)
    (hP : IsPTick inp) (hW : CdcWrInv 0#2 s.cdc.wr (.idle none))
    (hR : CdcRdInv 0#2 s.cdc.rd .mRWait)
    (hBv0 : (axi2AhbOutSpec s.a2a).bvalid = 0#1) (hRv0 : (axi2AhbOutSpec s.a2a).rvalid = 0#1) :
    let r := stepBioChannel base s inp
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd .mRWait ∧
    (cdcOut r.1.cdc).m = (cdcOut s.cdc).m ∧ r.2.s.r.valid = 0#1 := by
  have hp := bc_pTick base s inp hP
  have hW' := bc_wrIdle_stay_p base s inp hP hW hBv0
  have hR' := bc_cdcRd_step base s inp .mRWait .mRWait hR (bc_rdOk0 s inp hP.1 hP.2.1 hRv0)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hP.2.2.2.2.1, hP.2.2.2.2.2, hRv0])
  have hMEq : (cdcOut (stepBioChannel base s inp).1.cdc).m = (cdcOut s.cdc).m := by
    dsimp only [cdcOut, cdcOutOf, wrOut, rdOut]; rw [hp.2.1, hp.2.2.2.1]
    rcases hW with ⟨⟨_, _, wcm3, wcm4⟩, _, wsFl, _, _, _, wmSt, wmFl, wmAw, wmW, wSL, _⟩
    rcases hR with ⟨⟨_, _, rcm3, rcm4⟩, _, rsFl, _, _, rmSt, rmFl, rmAr, rmR, rSH, _⟩
    have ⟨ws1, ws2⟩ := wSL.1 rfl; have ⟨rs1, rs2⟩ := rSH.1 rfl
    simp [wrMNext, rdMNext, Axil.CdcWr.syncTap, cdcWrInOf, cdcRdInOf, bioChanCdcIn, hP.2.1,
      wcm3, wcm4, wsFl, wmSt, wmFl, wmAw, wmW, ws1, ws2, hBv0,
      rcm3, rcm4, rsFl, rmSt, rmFl, rmAr, rmR, rs1, rs2, hRv0]
    generalize s.cdc.wr.mDom.m_axil_bvalid_reg = bv; revert bv; decide
  exact ⟨hW', hR', hMEq, by rw [hp.2.2.2.2.2.2.1]; exact hR.2.2.2.2.1⟩

private theorem bc_rd_body_step_pad (base : BitVec 24) (s : BioChanState) (pad : List BioChanIn)
    (inp : BioChanIn) (stA : Axi2AhbState) (stP : Ahb2ApbState) (mReq : AxilReq)
    (hL : s.a2a = stA ∧ s.apb = stP ∧ (cdcOut s.cdc).m = mReq)
    (hW : CdcWrInv 0#2 s.cdc.wr (.idle none)) (hR : CdcRdInv 0#2 s.cdc.rd .mRWait)
    (hPad : ∀ i ∈ pad, IsIdleSysTick i) (hP : IsPTick inp)
    (hBv : (stepPBridge base stA stP mReq inp.prdata).2.2.1.bvalid = 0#1)
    (hRv : (stepPBridge base stA stP mReq inp.prdata).2.2.1.rvalid = 0#1) :
    let r := runBioChan base s (pad ++ [inp])
    let pb := stepPBridge base stA stP mReq inp.prdata
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd .mRWait ∧
    (r.1.a2a = pb.1 ∧ r.1.apb = pb.2.1 ∧ (cdcOut r.1.cdc).m = mReq) ∧
    (∀ o ∈ r.2, o.s.r.valid = 0#1) ∧
    (∀ io ∈ pad.zip (runBioChan base s pad).2, isApbPClkAccess io = false) ∧
    r.2 = (runBioChan base s pad).2 ++ [(stepBioChannel base (runBioChan base s pad).1 inp).2] ∧
    let o := (stepBioChannel base (runBioChan base s pad).1 inp).2
    o.paddr = pb.2.2.2.paddr ∧ o.psel = pb.2.2.2.psel ∧ o.penable = pb.2.2.2.penable ∧
    o.pwrite = pb.2.2.2.pwrite := by
  have hOutS : (axi2AhbOutSpec stA).bvalid = 0#1 ∧ (axi2AhbOutSpec stA).rvalid = 0#1 := by
    have hEq : (stepPBridge base stA stP mReq inp.prdata).2.2.1 = axi2AhbOutSpec stA := by
      dsimp only [stepPBridge]; rw [stepAxi2Ahb_eq_spec]; rfl
    exact ⟨hEq ▸ hBv, hEq ▸ hRv⟩
  rw [runBioChan_append]; generalize hQ : runBioChan base s pad = q; dsimp only
  have hSP := bc_rd_sysPad_run base s pad .mRWait hW hR (hL.1 ▸ hOutS.1) hPad
    (fun t j _ ha hj => bc_rdOk0 t j hj.1.1 hj.1.2.1 (by rw [ha, hL.1]; exact hOutS.2))
    (fun t j _ hj => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.1)
  rw [hQ] at hSP; rcases hSP with ⟨wQ, rdQ, aQ, pQ, _, _, mQ, rQ, acQ⟩
  rw [runBioChan_singleton]; dsimp only
  have hPb : stepPBridge base q.1.a2a q.1.apb (cdcOut q.1.cdc).m inp.prdata =
      stepPBridge base stA stP mReq inp.prdata := by rw [aQ, pQ, mQ, hL.1, hL.2.1, hL.2.2]
  have hp := bc_pTick base q.1 inp hP
  have hk := bc_rd_keep_mRWait base q.1 inp hP wQ rdQ
    (by rw [aQ, hL.1]; exact hOutS.1) (by rw [aQ, hL.1]; exact hOutS.2)
  refine ⟨hk.1, hk.2.1,
    ⟨hp.2.2.2.2.1.trans (congrArg Prod.fst hPb),
     hp.2.2.2.2.2.1.trans (congrArg (fun x => x.2.1) hPb),
     hk.2.2.1.trans (mQ.trans hL.2.2)⟩,
    fun o ho => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h1 | rfl
      · exact rQ o h1
      · exact hk.2.2.2,
    acQ, rfl,
    hp.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.paddr) hPb),
    hp.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.psel) hPb),
    hp.2.2.2.2.2.2.2.2.2.1.trans (congrArg (fun x => x.2.2.2.penable) hPb),
    hp.2.2.2.2.2.2.2.2.2.2.2.trans (congrArg (fun x => x.2.2.2.pwrite) hPb)⟩

private theorem bc_rd_body7_pad (base : BitVec 24) (st1 : BioChanState)
    (addr prdataVal : BitVec 32) (body : List BioChanIn)
    (hRange : ahb2ApbInRange base addr = true)
    (hWr1 : CdcWrInv 0#2 st1.cdc.wr (.idle none)) (hRd1 : CdcRdInv 0#2 st1.cdc.rd .mRWait)
    (hStart : RdBodyStart st1.a2a st1.apb addr)
    (hBodyTr : PaddedPrefix IsIdleSysTick
      [IsPTick, IsPTick, IsPTick, fun i => IsPTick i ∧ i.prdata = prdataVal,
       IsPTick, IsPTick, IsPTick] body) :
    let res := runBioChan base st1 body
    CdcWrInv 0#2 res.1.cdc.wr (.idle none) ∧
    CdcRdInv 0#2 res.1.cdc.rd (.mRGot prdataVal 0#2) ∧
    Axi2AhbIdleInv res.1.a2a ∧ ApbIdle res.1.apb ∧
    apbPClkAccessAddrEvents body res.2 = [(0#1, addr.extractLsb' 0 12)] ∧
    (∀ o ∈ res.2, o.s.r.valid = 0#1) := by
  rcases paddedPrefix_cons_split hBodyTr with ⟨p1, i1, t1, rfl, hp1, hi1, hT1⟩
  rcases paddedPrefix_cons_split hT1 with ⟨p2, i2, t2, rfl, hp2, hi2, hT2⟩
  rcases paddedPrefix_cons_split hT2 with ⟨p3, i3, t3, rfl, hp3, hi3, hT3⟩
  rcases paddedPrefix_cons_split hT3 with ⟨p4, i4, t4, rfl, hp4, ⟨hi4, hPr4⟩, hT4⟩
  rcases paddedPrefix_cons_split hT4 with ⟨p5, i5, t5, rfl, hp5, hi5, hT5⟩
  rcases paddedPrefix_cons_split hT5 with ⟨p6, i6, t6, rfl, hp6, hi6, hT6⟩
  rcases paddedPrefix_singleton_split hT6 with ⟨p7, i7, rfl, hp7, hi7⟩
  let mReq := (cdcOut st1.cdc).m
  have hNo : mReq.aw.valid = 0#1 ∧ mReq.w.valid = 0#1 ∧ mReq.ar.valid = 0#1 :=
    ⟨hWr1.2.2.2.2.2.2.2.2.1, hWr1.2.2.2.2.2.2.2.2.2.1, hRd1.2.2.2.2.2.2.2.1⟩
  have hRrdy : mReq.rready = 1#1 := by
    dsimp only [mReq, cdcOut, cdcOutOf, rdOut]; rw [hRd1.2.2.2.2.2.2.2.2.1]; decide
  have hBody := pBridge_read_body_7cyc base st1.a2a st1.apb mReq addr prdataVal
    i1.prdata i2.prdata i3.prdata i5.prdata i6.prdata i7.prdata hRange hNo hRrdy hStart
  let pb1 := stepPBridge base st1.a2a st1.apb mReq i1.prdata
  let pb2 := stepPBridge base pb1.1 pb1.2.1 mReq i2.prdata
  let pb3 := stepPBridge base pb2.1 pb2.2.1 mReq i3.prdata
  let pb4 := stepPBridge base pb3.1 pb3.2.1 mReq prdataVal
  let pb5 := stepPBridge base pb4.1 pb4.2.1 mReq i5.prdata
  let pb6 := stepPBridge base pb5.1 pb5.2.1 mReq i6.prdata
  let pb7 := stepPBridge base pb6.1 pb6.2.1 mReq i7.prdata
  rcases hBody with ⟨b1v, b1r, b1e, b2v, b2r, b2e, b3v, b3r, _, b3e, _, _, b4v, b4r, b4s, b4e,
    b4w, b4a, b5v, b5r, b5e, b6v, b6r, b6e, b7v, b7r, b7d, b7rr, _, b7e, hIdle7, hP7⟩
  have hReassoc : ∀ {α : Type} (a : List α) (x : α) (b : List α), a ++ x :: b = (a ++ [x]) ++ b :=
    fun _ _ _ => by simp
  rw [hReassoc p1 i1, hReassoc p2 i2, hReassoc p3 i3, hReassoc p4 i4, hReassoc p5 i5,
    hReassoc p6 i6]
  rw [runBioChan_append]; generalize hR1 : runBioChan base st1 (p1 ++ [i1]) = r1; dsimp only
  have hS1 := bc_rd_body_step_pad base st1 p1 i1 st1.a2a st1.apb mReq ⟨rfl, rfl, rfl⟩
    hWr1 hRd1 hp1 hi1 b1v b1r
  rw [hR1] at hS1; rcases hS1 with ⟨w1, rd1, hL1, rv1, acP1, hO1, _, _, e1, _⟩
  rw [runBioChan_append]; generalize hR2 : runBioChan base r1.1 (p2 ++ [i2]) = r2; dsimp only
  have hS2 := bc_rd_body_step_pad base r1.1 p2 i2 pb1.1 pb1.2.1 mReq hL1 w1 rd1 hp2 hi2 b2v b2r
  rw [hR2] at hS2; rcases hS2 with ⟨w2, rd2, hL2, rv2, acP2, hO2, _, _, e2, _⟩
  rw [runBioChan_append]; generalize hR3 : runBioChan base r2.1 (p3 ++ [i3]) = r3; dsimp only
  have hS3 := bc_rd_body_step_pad base r2.1 p3 i3 pb2.1 pb2.2.1 mReq hL2 w2 rd2 hp3 hi3 b3v b3r
  rw [hR3] at hS3; rcases hS3 with ⟨w3, rd3, hL3, rv3, acP3, hO3, _, _, e3, _⟩
  rw [runBioChan_append]; generalize hR4 : runBioChan base r3.1 (p4 ++ [i4]) = r4; dsimp only
  have hS4 := bc_rd_body_step_pad base r3.1 p4 i4 pb3.1 pb3.2.1 mReq hL3 w3 rd3 hp4 hi4
    (hPr4.symm ▸ b4v) (hPr4.symm ▸ b4r)
  rw [hR4, hPr4] at hS4; rcases hS4 with ⟨w4, rd4, hL4, rv4, acP4, hO4, pa4, ps4, e4, pw4⟩
  rw [runBioChan_append]; generalize hR5 : runBioChan base r4.1 (p5 ++ [i5]) = r5; dsimp only
  have hS5 := bc_rd_body_step_pad base r4.1 p5 i5 pb4.1 pb4.2.1 mReq hL4 w4 rd4 hp5 hi5 b5v b5r
  rw [hR5] at hS5; rcases hS5 with ⟨w5, rd5, hL5, rv5, acP5, hO5, _, _, e5, _⟩
  rw [runBioChan_append]; generalize hR6 : runBioChan base r5.1 (p6 ++ [i6]) = r6; dsimp only
  have hS6 := bc_rd_body_step_pad base r5.1 p6 i6 pb5.1 pb5.2.1 mReq hL5 w5 rd5 hp6 hi6 b6v b6r
  rw [hR6] at hS6; rcases hS6 with ⟨w6, rd6, hL6, rv6, acP6, hO6, _, _, e6, _⟩
  -- Step 7 (`p7 ++ [i7]`): `rvalid = 1, rdata = prdataVal, rresp = 0`
  have hOut7S : (axi2AhbOutSpec pb6.1).bvalid = 0#1 ∧ (axi2AhbOutSpec pb6.1).rvalid = 1#1 ∧
      (axi2AhbOutSpec pb6.1).rdata = prdataVal ∧ (axi2AhbOutSpec pb6.1).rresp = 0#2 := by
    have hEq : pb7.2.2.1 = axi2AhbOutSpec pb6.1 := by
      dsimp only [pb7, stepPBridge]; rw [stepAxi2Ahb_eq_spec]; rfl
    exact ⟨hEq ▸ b7v, hEq ▸ b7r, hEq ▸ b7d, hEq ▸ b7rr⟩
  rw [runBioChan_append]; generalize hQ7 : runBioChan base r6.1 p7 = q7; dsimp only
  have hSP7 := bc_rd_sysPad_run base r6.1 p7 .mRWait w6 rd6 (hL6.1 ▸ hOut7S.1) hp7
    (fun t j ht _ hj =>
      ⟨hj.1.1, hj.1.2.1, rfl, fun h _ => by rw [ht.2.2.2.2.2.2.2.1] at h; cases h⟩)
    (fun t j _ hj => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.1)
  rw [hQ7] at hSP7; rcases hSP7 with ⟨w7a, rd7a, a7a, p7a, _, _, m7a, r7a, ac7a⟩
  rw [runBioChan_singleton]; generalize hS7 : stepBioChannel base q7.1 i7 = s7
  have hp7p := bc_pTick base q7.1 i7 hi7; rw [hS7] at hp7p
  have hPb7 : stepPBridge base q7.1.a2a q7.1.apb (cdcOut q7.1.cdc).m i7.prdata = pb7 := by
    rw [a7a, p7a, m7a, hL6.1, hL6.2.1, hL6.2.2]
  have hWr7 := bc_wrIdle_stay_p base q7.1 i7 hi7 w7a (by rw [a7a, hL6.1]; exact hOut7S.1)
  rw [hS7] at hWr7
  dsimp only [pb6] at hOut7S
  have hRd7 : CdcRdInv 0#2 s7.1.cdc.rd (.mRGot prdataVal 0#2) := by
    have hOk7 : RdStepOk 0#2 q7.1.cdc.rd (cdcRdInOf (bioChanCdcIn q7.1 i7)) :=
      ⟨hi7.1, hi7.2.1, rfl, fun h _ => by rw [rd7a.2.2.2.2.2.2.2.1] at h; cases h⟩
    have h := bc_cdcRd_step base q7.1 i7 .mRWait (.mRGot prdataVal 0#2) rd7a hOk7
      (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi7.2.2.2.2.1, hi7.2.2.2.2.2,
        a7a, hL6.1, hOut7S.2.1, hOut7S.2.2.1, hOut7S.2.2.2])
    rwa [hS7] at h
  have hEvSeg : ∀ (p : List BioChanIn) (i : BioChanIn) (st : BioChanState)
      (r : BioChanState × List BioChanOut), r = runBioChan base st (p ++ [i]) →
      (∀ io ∈ p.zip (runBioChan base st p).2, isApbPClkAccess io = false) →
      r.2 = (runBioChan base st p).2 ++ [(stepBioChannel base (runBioChan base st p).1 i).2] →
      (stepBioChannel base (runBioChan base st p).1 i).2.penable = 0#1 →
      apbPClkAccessAddrEvents (p ++ [i]) r.2 = [] := by
    intro p i st r _ hP hO hPe
    rw [hO, apbAddrEv_append (runBioChan_len base st p).symm, apbAddrEv_nil hP]
    simp [apbPClkAccessAddrEvents, isApbPClk_of_pe0 hPe]
  have hE1 := hEvSeg p1 i1 st1 r1 hR1.symm acP1 hO1 (e1.trans b1e)
  have hE2 := hEvSeg p2 i2 r1.1 r2 hR2.symm acP2 hO2 (e2.trans b2e)
  have hE3 := hEvSeg p3 i3 r2.1 r3 hR3.symm acP3 hO3 (e3.trans b3e)
  have hE5 := hEvSeg p5 i5 r4.1 r5 hR5.symm acP5 hO5 (e5.trans b5e)
  have hE6 := hEvSeg p6 i6 r5.1 r6 hR6.symm acP6 hO6 (e6.trans b6e)
  have hE4 : apbPClkAccessAddrEvents (p4 ++ [i4]) r4.2 = [(0#1, addr.extractLsb' 0 12)] := by
    rw [hO4, apbAddrEv_append (runBioChan_len base r3.1 p4).symm, apbAddrEv_nil acP4]
    have hAcc := isApbPClk_of_11 hi4.2.2.2.2.2 (ps4.trans b4s) (e4.trans b4e)
    have hTup : ((stepBioChannel base (runBioChan base r3.1 p4).1 i4).2.pwrite,
        (stepBioChannel base (runBioChan base r3.1 p4).1 i4).2.paddr) =
        (0#1, addr.extractLsb' 0 12) := Prod.ext (pw4.trans b4w) (pa4.trans b4a)
    simp [apbPClkAccessAddrEvents, hAcc, hTup]
  have hE7 : apbPClkAccessAddrEvents (p7 ++ [i7]) (q7.2 ++ [s7.2]) = [] := by
    rw [apbAddrEv_append (hQ7 ▸ runBioChan_len base r6.1 p7).symm, apbAddrEv_nil ac7a]
    have hPe7 : s7.2.penable = 0#1 :=
      hp7p.2.2.2.2.2.2.2.2.2.1.trans ((congrArg (fun x => x.2.2.2.penable) hPb7).trans b7e)
    simp [apbPClkAccessAddrEvents, isApbPClk_of_pe0 hPe7]
  have hLen1 : (p1 ++ [i1]).length = r1.2.length := (hR1 ▸ runBioChan_len base st1 _).symm
  have hLen2 : (p2 ++ [i2]).length = r2.2.length := (hR2 ▸ runBioChan_len base r1.1 _).symm
  have hLen3 : (p3 ++ [i3]).length = r3.2.length := (hR3 ▸ runBioChan_len base r2.1 _).symm
  have hLen4 : (p4 ++ [i4]).length = r4.2.length := (hR4 ▸ runBioChan_len base r3.1 _).symm
  have hLen5 : (p5 ++ [i5]).length = r5.2.length := (hR5 ▸ runBioChan_len base r4.1 _).symm
  have hLen6 : (p6 ++ [i6]).length = r6.2.length := (hR6 ▸ runBioChan_len base r5.1 _).symm
  refine ⟨hWr7, hRd7, (hp7p.2.2.2.2.1.trans (congrArg Prod.fst hPb7)) ▸ hIdle7,
    (hp7p.2.2.2.2.2.1.trans (congrArg (fun x => x.2.1) hPb7)) ▸ hP7, ?_, ?_⟩
  · rw [apbAddrEv_append hLen1, apbAddrEv_append hLen2, apbAddrEv_append hLen3,
      apbAddrEv_append hLen4, apbAddrEv_append hLen5, apbAddrEv_append hLen6,
      hE1, hE2, hE3, hE4, hE5, hE6, hE7]; rfl
  · intro o ho; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h1 | h2 | h3 | h4 | h5 | h6 | h7a | rfl
    · exact rv1 o h1
    · exact rv2 o h2
    · exact rv3 o h3
    · exact rv4 o h4
    · exact rv5 o h5
    · exact rv6 o h6
    · exact r7a o h7a
    · rw [hp7p.2.2.2.2.2.2.1]; exact rd7a.2.2.2.2.1

private theorem bc_rd_accept_rd1 (base : BitVec 24) (st : BioChanState) (inp : BioChanIn)
    (addr : BitVec 32) (hAl : addr.extractLsb' 0 1 = 0#1) (hP : IsPTick inp)
    (hWr : CdcWrInv 0#2 st.cdc.wr (.idle none))
    (hRd : CdcRdInv 0#2 st.cdc.rd (.mArWait addr 0#3))
    (hA2a : Axi2AhbIdleInv st.a2a) (hRd1 : st.a2a.cmd.read = 1#1) (hAp : ApbIdle st.apb) :
    let r := stepBioChannel base st inp
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd .mRWait ∧
    RdBodyStart r.1.a2a r.1.apb addr ∧ r.2.s.r.valid = 0#1 ∧
    isApbPClkAccess (inp, r.2) = false := by
  have hp := bc_pTick base st inp hP
  rcases hA2a with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hAp with ⟨hF, hPs, hPe⟩
  have hOut : (axi2AhbOutSpec st.a2a).arready = 1#1 ∧ (axi2AhbOutSpec st.a2a).bvalid = 0#1 ∧
      (axi2AhbOutSpec st.a2a).rvalid = 0#1 := by simp [axi2AhbOutSpec, h1, hRd1, h9, h10]
  have hWr' := bc_wrIdle_stay_p base st inp hP hWr hOut.2.1
  have hRd' := bc_cdcRd_step base st inp (.mArWait addr 0#3) .mRWait hRd
    (bc_rdOk0 st inp hP.1 hP.2.1 hOut.2.2)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hP.2.2.2.2.1, hP.2.2.2.2.2, hOut.1, hOut.2.2])
  have hStep : RdBodyStart (stepBioChannel base st inp).1.a2a
      (stepBioChannel base st inp).1.apb addr ∧ (stepBioChannel base st inp).2.penable = 0#1 := by
    rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, RdBodyStart, RdQuiet,
      ApbIdle, h1, hRd1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hF, hPs, hPe,
      hWr.2.2.2.2.2.2.2.2.1, hWr.2.2.2.2.2.2.2.2.2.1, hRd.2.2.2.2.2.2.2.1,
      hRd.2.2.2.2.2.2.2.2.1, hAl]
  exact ⟨hWr', hRd', hStep.1, by rw [hp.2.2.2.2.2.2.1]; exact hRd.2.2.2.2.1,
    isApbPClk_of_pe0 hStep.2⟩

private theorem bc_rd_accept_rd0_pad (base : BitVec 24) (st : BioChanState) (acc : List BioChanIn)
    (addr : BitVec 32) (hAl : addr.extractLsb' 0 1 = 0#1)
    (hWr : CdcWrInv 0#2 st.cdc.wr (.idle none))
    (hRd : CdcRdInv 0#2 st.cdc.rd (.mArWait addr 0#3))
    (hA2a : Axi2AhbIdleInv st.a2a) (hRd0 : st.a2a.cmd.read = 0#1) (hAp : ApbIdle st.apb)
    (hAcc : PaddedPrefix IsIdleSysTick [IsPTick, IsPTick] acc) :
    let r := runBioChan base st acc
    CdcWrInv 0#2 r.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 r.1.cdc.rd .mRWait ∧
    RdBodyStart r.1.a2a r.1.apb addr ∧
    (∀ o ∈ r.2, o.s.r.valid = 0#1) ∧ (∀ io ∈ acc.zip r.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_cons_split hAcc with ⟨pA, iA, rest, rfl, hpA, hiA, hRest⟩
  rcases paddedPrefix_singleton_split hRest with ⟨pB, iB, rfl, hpB, hiB⟩
  rw [runBioChan_append]; generalize hPA : runBioChan base st pA = qA; dsimp only
  have hQA := bc_rd_sysPad_run base st pA (.mArWait addr 0#3) hWr hRd (bc_idle_bv_rv0 hA2a).1 hpA
    (fun t j _ ha hj => bc_rdOk0 t j hj.1.1 hj.1.2.1 (ha ▸ (bc_idle_bv_rv0 hA2a).2))
    (fun t j _ hj => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.1)
  rw [hPA] at hQA; rcases hQA with ⟨wAa, rdAa, aAa, pAa, _, _, _, rAa, acAa⟩
  rw [runBioChan_cons_eq]; generalize hIA : stepBioChannel base qA.1 iA = rA
  have hpAp := bc_pTick base qA.1 iA hiA
  have hA2a' : Axi2AhbIdleInv qA.1.a2a := aAa ▸ hA2a
  have hRd0' : qA.1.a2a.cmd.read = 0#1 := by rw [aAa]; exact hRd0
  have hAp' : ApbIdle qA.1.apb := pAa ▸ hAp
  rcases hA2a' with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hAp' with ⟨hF, hPs, hPe⟩
  have hOutA : (axi2AhbOutSpec qA.1.a2a).arready = 0#1 ∧ (axi2AhbOutSpec qA.1.a2a).bvalid = 0#1 ∧
      (axi2AhbOutSpec qA.1.a2a).rvalid = 0#1 := by simp [axi2AhbOutSpec, h1, hRd0', h9, h10]
  have hWrA := bc_wrIdle_stay_p base qA.1 iA hiA wAa hOutA.2.1
  have hRdA := bc_cdcRd_step base qA.1 iA (.mArWait addr 0#3) (.mArWait addr 0#3) rdAa
    (bc_rdOk0 qA.1 iA hiA.1 hiA.2.1 hOutA.2.2)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hiA.2.2.2.2.1, hiA.2.2.2.2.2, hOutA.1])
  rw [hIA] at hWrA hRdA hpAp
  have hStepA : Axi2AhbIdleInv rA.1.a2a ∧ rA.1.a2a.cmd.read = 1#1 ∧ ApbIdle rA.1.apb ∧
      rA.2.penable = 0#1 := by
    rw [hpAp.2.2.2.2.1, hpAp.2.2.2.2.2.1, hpAp.2.2.2.2.2.2.2.2.2.1]
    dsimp only [stepPBridge, cdcOut, cdcOutOf, wrOut, rdOut]
    rw [stepAxi2Ahb_eq_spec, stepAhb2Apb_eq_spec]
    simp [axi2AhbSpecStep, axi2AhbOutSpec, axi2AhbCmdSpec, axi2AhbCtrlSpec, axi2AhbWrFifoSpec,
      axi2AhbRdFifoSpec, prgenFifo32Spec, prgenFifo38Spec, ahb2ApbSpecStep, Axi2AhbIdleInv,
      ApbIdle, h1, hRd0', h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hF, hPs, hPe,
      wAa.2.2.2.2.2.2.2.2.1, wAa.2.2.2.2.2.2.2.2.2.1, rdAa.2.2.2.2.2.2.2.1]
  rw [runBioChan_append]; generalize hPB : runBioChan base rA.1 pB = qB; dsimp only
  have hQB := bc_rd_sysPad_run base rA.1 pB (.mArWait addr 0#3) hWrA hRdA
    (bc_idle_bv_rv0 hStepA.1).1 hpB
    (fun t j _ ha hj => bc_rdOk0 t j hj.1.1 hj.1.2.1 (ha ▸ (bc_idle_bv_rv0 hStepA.1).2))
    (fun t j _ hj => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.1)
  rw [hPB] at hQB; rcases hQB with ⟨wBa, rdBa, aBa, pBa, _, _, _, rBa, acBa⟩
  rw [runBioChan_singleton]; dsimp only
  have hStepB := bc_rd_accept_rd1 base qB.1 iB addr hAl hiB wBa rdBa
    (aBa ▸ hStepA.1) (by rw [aBa]; exact hStepA.2.1) (pBa ▸ hStepA.2.2.1)
  have hlA : pA.length = qA.2.length := (hPA ▸ runBioChan_len base st pA).symm
  have hlB : pB.length = qB.2.length := (hPB ▸ runBioChan_len base rA.1 pB).symm
  refine ⟨hStepB.1, hStepB.2.1, hStepB.2.2.1, fun o ho => ?_, fun io hio => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with h1 | rfl | h2 | rfl
    · exact rAa o h1
    · rw [hpAp.2.2.2.2.2.2.1]; exact rdAa.2.2.2.2.1
    · exact rBa o h2
    · exact hStepB.2.2.2.1
  · rw [zip_append_of_len hlA] at hio; simp only [List.mem_append, List.zip_cons_cons,
      List.mem_cons] at hio
    rcases hio with h1 | rfl | hRest
    · exact acAa io h1
    · exact isApbPClk_of_pe0 hStepA.2.2.2
    · rw [zip_append_of_len hlB] at hRest
      simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hRest
      rcases hRest with h2 | rfl
      · exact acBa io h2
      · exact hStepB.2.2.2.2

private theorem bc_rd_finish_pad (base : BitVec 24) (st0 : BioChanState) (prdataVal : BitVec 32)
    (pRsp sSync1 sAck pSync2 sSync3 padPost : List BioChanIn)
    (hW0 : CdcWrInv 0#2 st0.cdc.wr (.idle none))
    (hR0 : CdcRdInv 0#2 st0.cdc.rd (.mRGot prdataVal 0#2))
    (hA0 : Axi2AhbIdleInv st0.a2a) (hP0 : ApbIdle st0.apb)
    (h6 : PaddedPrefix IsIdleSysTick [IsPTick] pRsp)
    (h7 : PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] sSync1)
    (h8 : ∃ i, sAck = [i] ∧ IsIdleSysTick i ∧ i.s.rready = 1#1)
    (h9 : PaddedPrefix IsIdleSysTick [IsPTick, IsPTick, IsPTick] pSync2)
    (h10 : PaddedPrefix IsPTick [IsIdleSysTick, IsIdleSysTick, IsIdleSysTick] sSync3)
    (h11 : ∀ i ∈ padPost, IsIdleTick i) :
    let insPost := ((((pRsp ++ sSync1) ++ sAck) ++ pSync2) ++ sSync3) ++ padPost
    let res := runBioChan base st0 insPost
    BioChanIdleInv res.1 ∧
    (∃ o ∈ res.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdataVal ∧ o.s.r.resp = 0#2) ∧
    (∀ io ∈ insPost.zip res.2, isApbPClkAccess io = false) := by
  rcases paddedPrefix_singleton_split h6 with ⟨pR0, iR0, rfl, hpR0, hiR0⟩
  rcases h8 with ⟨iAck, rfl, hiAck, hRrdy⟩
  refine runBioChan_chain6 base st0 (pR0 ++ [iR0]) sSync1 [iAck] pSync2 sSync3 padPost
    (fun res => BioChanIdleInv res.1 ∧
      (∃ o ∈ res.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdataVal ∧ o.s.r.resp = 0#2) ∧
      (∀ io ∈ (((((pR0 ++ [iR0]) ++ sSync1) ++ [iAck]) ++ pSync2) ++ sSync3 ++ padPost).zip res.2,
        isApbPClkAccess io = false)) ?_
  intro rR hR qS1 hS1 rA hA qP2 hP2 qS3 hS3 qPP hPP
  -- 1. pRsp = pR0 ++ [iR0]
  rw [runBioChan_append] at hR; generalize hPR0 : runBioChan base st0 pR0 = qR0 at hR
  dsimp only at hR; rw [runBioChan_singleton] at hR; dsimp only at hR
  generalize hIR0 : stepBioChannel base qR0.1 iR0 = sR0 at hR
  have hReq1 : rR.1 = sR0.1 ∧ rR.2 = qR0.2 ++ [sR0.2] := by rw [hR]; exact ⟨rfl, rfl⟩
  rw [hReq1.1] at hS1
  have hQR0 := bc_rd_sysPad_run base st0 pR0 (.mRGot prdataVal 0#2) hW0 hR0
    (bc_idle_bv_rv0 hA0).1 hpR0
    (fun t j _ ha hj => bc_rdOk0 t j hj.1.1 hj.1.2.1 (ha ▸ (bc_idle_bv_rv0 hA0).2))
    (fun t j _ hj => by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
    (fun t ht => ht.2.2.2.2.1)
  rw [hPR0] at hQR0; rcases hQR0 with ⟨w0a, rd0a, a0a, p0a, _, _, _, _, ac0a⟩
  have ⟨w0, rd0, a0, _, ap0, sD0, _, ac0⟩ := bc_rdP base qR0.1 iR0 hiR0
    (.mRGot prdataVal 0#2) (.rspProp prdataVal 0#2) w0a rd0a (a0a ▸ hA0) (p0a ▸ hP0)
    rd0a.2.2.2.2.2.2.2.1
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hiR0.2.2.2.2.1, hiR0.2.2.2.2.2])
  rw [hIR0] at w0 rd0 a0 ap0 sD0 ac0
  have hms0 : sR0.1.cdc.rd.sDom.m_flag_sync_reg_1 = ~~~1#1 ∧
      sR0.1.cdc.rd.sDom.m_flag_sync_reg_2 = ~~~1#1 := by
    rw [sD0]; exact rd0a.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  -- 2. sSync1
  have hQS1 := bc_rd_3s_sync_pad base sR0.1 sSync1 (.rspProp prdataVal 0#2)
    (.reqClr (some (prdataVal, 0#2))) 1#1 w0 rd0 a0 ap0 hms0 h7
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.1⟩)
    (fun t i _ hi => by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.2.2.2.2.1])
    (fun t i ht hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.1.2.2.2.2.1, hi.1.2.2.2.2.2,
        Axil.CdcRd.syncTap, ht])
    (fun t i ht hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.1.2.2.2.2.1, hi.1.2.2.2.2.2,
        Axil.CdcRd.syncTap, ht])
  rw [← hS1] at hQS1; rcases hQS1 with ⟨w1, rd1, a1, ap1, ⟨tS1, htS1, hmdS1⟩, ac1⟩
  -- 3. sAck = [iAck]
  rw [runBioChan_singleton] at hA; dsimp only at hA
  generalize hIA : stepBioChannel base qS1.1 iAck = sA at hA
  have hAeq : rA.1 = sA.1 ∧ rA.2 = [sA.2] := by rw [hA]; exact ⟨rfl, rfl⟩
  rw [hAeq.1] at hP2
  have ⟨wA, rdA, aA, apA, _, rmA, rOA, acA⟩ := bc_rdS base qS1.1 iAck hiAck.1
    (.reqClr (some (prdataVal, 0#2))) (.reqClr none) hiAck.2.1 hiAck.2.2.1 w1 rd1
    (bc_idle_bv_rv0 a1).1 (bc_rdOk0 qS1.1 iAck hiAck.1.1 hiAck.1.2.1 (bc_idle_bv_rv0 a1).2)
    (by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hiAck.1.2.2.2.2.1, hiAck.1.2.2.2.2.2, hRrdy])
  rw [hIA] at wA rdA aA apA rmA rOA acA
  have hssA : sA.1.cdc.rd.mDom.s_flag_sync_reg_1 = ~~~0#1 ∧
      sA.1.cdc.rd.mDom.s_flag_sync_reg_2 = ~~~0#1 := by
    rw [rmA, hmdS1]; exact htS1.2.2.2.2.2.2.2.2.2.2.2.1.1 rfl
  -- 4. pSync2
  have hQP2 := bc_rd_3p_sync_pad base sA.1 pSync2 (.reqClr none) (.rspClr none) 0#1
    wA rdA (aA ▸ a1) (apA ▸ ap1) hssA h9
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.1, ht.2.2.1, ht.2.2.2.2.1⟩)
    (fun t i _ hi => by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.1.2.2.2.2.2])
    (fun t i ht hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.2.2.2.2.1, hi.2.2.2.2.2,
        Axil.CdcRd.syncTap, ht])
    (fun t i ht hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.2.2.2.2.1, hi.2.2.2.2.2,
        Axil.CdcRd.syncTap, ht])
  rw [← hP2] at hQP2; rcases hQP2 with ⟨w2, rd2, a2, _, ap2, ⟨tP2, htP2, hsdP2⟩, _, ac2⟩
  have hms2 : qP2.1.cdc.rd.sDom.m_flag_sync_reg_1 = ~~~0#1 ∧
      qP2.1.cdc.rd.sDom.m_flag_sync_reg_2 = ~~~0#1 := by
    rw [hsdP2]; exact htP2.2.2.2.2.2.2.2.2.2.2.1 rfl
  -- 5. sSync3
  have hQS3 := bc_rd_3s_sync_pad base qP2.1 sSync3 (.rspClr none) (.idle none) 0#1
    w2 rd2 a2 ap2 hms2 h10
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.1⟩)
    (fun t i _ hi => by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.2.2.2.2.1])
    (fun t i ht hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.1.2.2.2.2.1, hi.1.2.2.2.2.2,
        Axil.CdcRd.syncTap, ht])
    (fun t i ht hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.1.2.2.2.2.1, hi.1.2.2.2.2.2,
        Axil.CdcRd.syncTap, ht])
  rw [← hS3] at hQS3; rcases hQS3 with ⟨w3, rd3, a3, ap3, _, ac3⟩
  -- 6. padPost
  have hQPP := bioChannel_idle_pad_preserved base qS3.1 padPost
    ⟨⟨w3, rd3⟩, a3, ap3.1, ap3.2.1, ap3.2.2⟩ h11
  rw [← hPP] at hQPP; rcases hQPP with ⟨hIdleEnd, _, _, acPP⟩
  have hl0 : pR0.length = qR0.2.length := (hPR0 ▸ runBioChan_len base st0 pR0).symm
  have hlR : (pR0 ++ [iR0]).length = rR.2.length := by rw [hReq1.2]; simp [hl0]
  have hl1 : sSync1.length = qS1.2.length := (hS1.symm ▸ runBioChan_len base sR0.1 sSync1).symm
  have hlA : [iAck].length = rA.2.length := by rw [hAeq.2]; rfl
  have hl2 : pSync2.length = qP2.2.length := (hP2.symm ▸ runBioChan_len base sA.1 pSync2).symm
  have hl3 : sSync3.length = qS3.2.length := (hS3.symm ▸ runBioChan_len base qP2.1 sSync3).symm
  have hlR' : pR0.length + 1 = rR.2.length := by simpa using hlR
  have hlA' : 1 = rA.2.length := by simpa using hlA
  refine ⟨hIdleEnd,
    ⟨sA.2, by rw [hAeq.2]; simp only [List.mem_append, List.mem_cons, or_true, true_or],
      by rw [rOA]; exact rd1.2.2.2.2.1⟩, fun io hio => ?_⟩
  rw [zip_append_of_len (by simp [hl1, hl2, hl3]; omega),
    zip_append_of_len (by simp [hl1, hl2]; omega),
    zip_append_of_len (by simp [hl1]; omega),
    zip_append_of_len (by simp [hl1]; omega),
    zip_append_of_len hlR, hReq1.2, hAeq.2, zip_append_of_len hl0] at hio
  simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hio
  rcases hio with (((((hA1 | rfl) | hB) | rfl) | hC) | hD) | hE
  · exact ac0a io hA1
  · exact ac0
  · exact ac1 io hB
  · exact acA
  · exact ac2 io hC
  · exact ac3 io hD
  · exact acPP io hE

public section

/-- **Universal (`∀`) Clean-Schedule `qBioChannel` Read Refinement (`2,842` FF, `Impl ⊆ Spec`):**
For EVERY idle state `st0` (`cmd.read ∈ {0, 1}`), EVERY aligned in-range read, and EVERY legal
two-clock schedule `(insPre, insPost)` satisfying `BioChanCleanReadSched` (arbitrary pre/post idle
padding, arbitrary `f_sys : f_p` clock-ratio interleaving, arbitrary non-ACCESS `prdata`):
1. Emits **EXACTLY ONE** `p_clk`-edge APB read ACCESS `(0#1, addr[11:0])` (despite M3's phantom
   `PSEL=1, PENABLE=0`),
2. **ZERO early `RVALID`** on every cycle of `insPre`,
3. Delivers `RVALID = 1, RDATA = prdataVal, RRESP = 0` inside `insPost` with zero spurious APB
   ACCESS beats,
4. Returns cleanly to `BioChanIdleInv`. -/
theorem bioChannel_read_clean_apb (base : BitVec 24) (st0 : BioChanState)
    (addr prdataVal : BitVec 32)
    (hInv : BioChanIdleInv st0) (hRange : ahb2ApbInRange base addr = true)
    (hAl : addr.extractLsb' 0 1 = 0#1)
    (insPre insPost : List BioChanIn)
    (hSched : BioChanCleanReadSched st0.a2a.cmd.read addr prdataVal insPre insPost) :
    let rPre  := runBioChan base st0 insPre
    let rPost := runBioChan base rPre.1 insPost
    apbPClkAccessAddrEvents (insPre ++ insPost) (rPre.2 ++ rPost.2) =
      [(0#1, addr.extractLsb' 0 12)] ∧
    (∀ o ∈ rPre.2, o.s.r.valid = 0#1) ∧
    (∃ o ∈ rPost.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdataVal ∧ o.s.r.resp = 0#2) ∧
    (∀ io ∈ insPost.zip rPost.2, isApbPClkAccess io = false) ∧
    BioChanIdleInv rPost.1 := by
  rcases hSched with ⟨padPre, launch, syncReq, acc, body, pRsp, sSync1, sAck, pSync2, sSync3,
    padPost, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  let insPost := ((((pRsp ++ sSync1) ++ sAck) ++ pSync2) ++ sSync3) ++ padPost
  refine runBioChan_chain5_post base st0 padPre launch syncReq acc body insPost
    (fun rPre rPost =>
      apbPClkAccessAddrEvents (((((padPre ++ launch) ++ syncReq) ++ acc) ++ body) ++ insPost)
        (rPre.2 ++ rPost.2) = [(0#1, addr.extractLsb' 0 12)] ∧
      (∀ o ∈ rPre.2, o.s.r.valid = 0#1) ∧
      (∃ o ∈ rPost.2, o.s.r.valid = 1#1 ∧ o.s.r.data = prdataVal ∧ o.s.r.resp = 0#2) ∧
      (∀ io ∈ insPost.zip rPost.2, isApbPClkAccess io = false) ∧ BioChanIdleInv rPost.1) ?_
  intro rPP hPP rLn hLn rSy hSy rAc hAc rBd hBd rPo hPo
  have hQPP := bioChannel_idle_pad_preserved base st0 padPre hInv h1
  rw [← hPP] at hQPP; rcases hQPP with ⟨hInv1, hRd1, hR1, hAc1⟩
  have hQLn := bc_rd_launch_pad base rPP.1 addr launch hInv1 h2
  rw [← hLn] at hQLn; rcases hQLn with ⟨wLn, rdLn, aLn, arLn, apLn, hs1, hs2, hR2, hAc2⟩
  have hQSy := bc_rd_3p_sync_pad base rLn.1 syncReq (.reqProp addr 0#3) (.mArWait addr 0#3) 1#1
    wLn rdLn aLn apLn ⟨hs1, hs2⟩ h3
    (fun t ht => ⟨ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.1, ht.2.2.2.2.2.2.1⟩)
    (fun t i _ hi => by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.1.2.2.2.2.2])
    (fun t i ht hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.2.2.2.2.1, hi.2.2.2.2.2,
        Axil.CdcRd.syncTap, ht])
    (fun t i ht hi => by
      simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hi.2.2.2.2.1, hi.2.2.2.2.2,
        Axil.CdcRd.syncTap, ht])
  rw [← hSy] at hQSy; rcases hQSy with ⟨wSy, rdSy, aSy, arSy, apSy, _, hR3, hAc3⟩
  have hCmdEq : rSy.1.a2a.cmd.read = st0.a2a.cmd.read := by rw [arSy, arLn, hRd1]
  have hQAc : CdcWrInv 0#2 rAc.1.cdc.wr (.idle none) ∧ CdcRdInv 0#2 rAc.1.cdc.rd .mRWait ∧
      RdBodyStart rAc.1.a2a rAc.1.apb addr ∧
      (∀ o ∈ rAc.2, o.s.r.valid = 0#1) ∧ (∀ io ∈ acc.zip rAc.2, isApbPClkAccess io = false) := by
    have hCases : st0.a2a.cmd.read = 0#1 ∨ st0.a2a.cmd.read = 1#1 := by
      generalize st0.a2a.cmd.read = b; revert b; decide
    rcases hCases with h0 | h1c
    · simp only [h0, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte] at h4
      have hStep := bc_rd_accept_rd0_pad base rSy.1 acc addr hAl wSy rdSy aSy
        (hCmdEq.trans h0) apSy h4
      rwa [← hAc] at hStep
    · simp only [h1c, beq_self_eq_true, ↓reduceIte] at h4
      rcases paddedPrefix_singleton_split h4 with ⟨pA, iA, rfl, hpA, hiA⟩
      rw [runBioChan_append] at hAc
      generalize hPA : runBioChan base rSy.1 pA = qA at hAc; dsimp only at hAc
      have hQA := bc_rd_sysPad_run base rSy.1 pA (.mArWait addr 0#3) wSy rdSy
        (bc_idle_bv_rv0 aSy).1 hpA
        (fun t j _ ha hj => bc_rdOk0 t j hj.1.1 hj.1.2.1 (ha ▸ (bc_idle_bv_rv0 aSy).2))
        (fun t j _ hj => by simp [nextRdPhase, cdcRdInOf, bioChanCdcIn, hj.1.2.2.2.2.2])
        (fun t ht => ht.2.2.2.2.1)
      rw [hPA] at hQA; rcases hQA with ⟨wAa, rdAa, aAa, pAa, _, _, _, rAa, acAa⟩
      rw [runBioChan_singleton] at hAc; dsimp only at hAc
      have hStep := bc_rd_accept_rd1 base qA.1 iA addr hAl hiA wAa rdAa
        (aAa ▸ aSy) (by rw [aAa, hCmdEq]; exact h1c) (pAa ▸ apSy)
      rw [hAc]; refine ⟨hStep.1, hStep.2.1, hStep.2.2.1, fun o ho => ?_, fun io hio => ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with hm | rfl
        · exact rAa o hm
        · exact hStep.2.2.2.1
      · rw [zip_append_of_len (hPA ▸ runBioChan_len base rSy.1 pA).symm] at hio
        simp only [List.mem_append, List.zip_cons_cons, List.zip_nil_right,
          List.mem_cons, List.not_mem_nil, or_false] at hio
        rcases hio with hm | rfl
        · exact acAa io hm
        · exact hStep.2.2.2.2
  rcases hQAc with ⟨wAc, rdAc, hStart, hR4, hAc4⟩
  have hQBd := bc_rd_body7_pad base rAc.1 addr prdataVal body hRange wAc rdAc hStart h5
  rw [← hBd] at hQBd; rcases hQBd with ⟨wBd, rdBd, aBd, apBd, hEvBd, hR5⟩
  have hQPo := bc_rd_finish_pad base rBd.1 prdataVal pRsp sSync1 sAck pSync2 sSync3 padPost
    wBd rdBd aBd apBd h6 h7 h8 h9 h10 h11
  dsimp only at hQPo ⊢; rw [← hPo] at hQPo; rcases hQPo with ⟨hIdleEnd, hDeliv, hAcPo⟩
  have hL1 : padPre.length = rPP.2.length := (hPP.symm ▸ runBioChan_len base st0 padPre).symm
  have hL2 : launch.length = rLn.2.length := (hLn.symm ▸ runBioChan_len base rPP.1 launch).symm
  have hL3 : syncReq.length = rSy.2.length := (hSy.symm ▸ runBioChan_len base rLn.1 syncReq).symm
  have hL4 : acc.length = rAc.2.length := (hAc.symm ▸ runBioChan_len base rSy.1 acc).symm
  have hL5 : body.length = rBd.2.length := (hBd.symm ▸ runBioChan_len base rAc.1 body).symm
  refine ⟨?_, ?_, hDeliv, hAcPo, hIdleEnd⟩
  · rw [apbAddrEv_append (by simp [hL1, hL2, hL3, hL4, hL5]),
      apbAddrEv_append (by simp [hL1, hL2, hL3, hL4]),
      apbAddrEv_append (by simp [hL1, hL2, hL3]),
      apbAddrEv_append (by simp [hL1, hL2]), apbAddrEv_append hL1,
      apbAddrEv_nil hAc1, apbAddrEv_nil hAc2, apbAddrEv_nil hAc3, apbAddrEv_nil hAc4,
      hEvBd, apbAddrEv_nil hAcPo]; rfl
  · intro o ho; simp only [List.mem_append] at ho
    rcases ho with (((hA | hB) | hC) | hD) | hE
    · exact (hR1 o hA).2
    · exact hR2 o hB
    · exact hR3 o hC
    · exact hR4 o hD
    · exact hR5 o hE

/-! ## 5. Constructive Inhabitation Witnesses (Unpadded & Multi-Ratio Padded) -/

/-- Canonical unpadded write schedule `(insPre, insPost)` satisfying `BioChanCleanWriteSched`. -/
@[expose] def bioCanonWrPre (cmdRd : BitVec 1) (addr wdata : BitVec 32) (wstrb : BitVec 4) :
    List BioChanIn :=
  ((([] ++ [bioSysTickIn (axilWrReq addr wdata wstrb), bioWrIdleS]) ++
    [bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]) ++
    (if cmdRd == 0#1 then [bioPTickIn 0#32] else [bioPTickIn 0#32, bioPTickIn 0#32])) ++
    bioWrBodyIns

/-- Canonical unpadded write post-schedule matching `BioChanCleanWriteSched`. -/
@[expose] def bioCanonWrPost : List BioChanIn :=
  ((((([bioPTickIn 0#32] ++ [bioWrIdleS, bioWrIdleS, bioWrIdleS]) ++ [bioWrIdleS]) ++
    [bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]) ++
    [bioWrIdleS, bioWrIdleS, bioWrIdleS]) ++ [])

/-- Multi-ratio padded write schedule (`2` pre-idle + cross-domain `sys_clk`/`p_clk` interleaving
+ `2` post-idle ticks) witnessing non-trivial asynchronous clock-ratio inhabitation! -/
@[expose] def bioPaddedWrPre (cmdRd : BitVec 1) (addr wdata : BitVec 32) (wstrb : BitVec 4) :
    List BioChanIn :=
  ((([bioWrIdleS, bioPTickIn 0xDEAD#32] ++
    [bioPTickIn 0x1111#32, bioSysTickIn (axilWrReq addr wdata wstrb), bioPTickIn 0x2222#32,
      bioWrIdleS]) ++
    [bioWrIdleS, bioPTickIn 0#32, bioWrIdleS, bioPTickIn 0#32, bioPTickIn 0#32]) ++
    (if cmdRd == 0#1 then [bioWrIdleS, bioPTickIn 0#32]
     else [bioWrIdleS, bioPTickIn 0#32, bioWrIdleS, bioPTickIn 0#32])) ++
    [bioWrIdleS, bioPTickIn 0#32, bioPTickIn 0#32, bioWrIdleS, bioPTickIn 0#32,
     bioWrIdleS, bioPTickIn 0#32, bioPTickIn 0#32, bioWrIdleS, bioPTickIn 0#32]

/-- Multi-ratio padded write post-schedule with interleaved `p_clk`/`sys_clk` + post-idle ticks. -/
@[expose] def bioPaddedWrPost : List BioChanIn :=
  ((((([bioWrIdleS, bioPTickIn 0#32] ++
    [bioPTickIn 0#32, bioWrIdleS, bioWrIdleS, bioPTickIn 0#32, bioWrIdleS]) ++ [bioWrIdleS]) ++
    [bioWrIdleS, bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]) ++
    [bioWrIdleS, bioPTickIn 0#32, bioWrIdleS, bioWrIdleS]) ++ [bioPTickIn 0#32, bioWrIdleS])

/-- Canonical unpadded read schedule `(insPre, insPost)` satisfying `BioChanCleanReadSched`. -/
@[expose] def bioCanonRdPre (cmdRd : BitVec 1) (addr prdataVal : BitVec 32) : List BioChanIn :=
  ((([] ++ [bioSysTickIn (axilRdReq addr), bioRdIdleS]) ++
    [bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]) ++
    (if cmdRd == 1#1 then [bioPTickIn 0#32] else [bioPTickIn 0#32, bioPTickIn 0#32])) ++
    bioRdBodyIns prdataVal

/-- Canonical unpadded read post-schedule matching `BioChanCleanReadSched`. -/
@[expose] def bioCanonRdPost : List BioChanIn :=
  ((((([bioPTickIn 0#32] ++ [bioRdIdleS, bioRdIdleS, bioRdIdleS]) ++ [bioRdIdleS]) ++
    [bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]) ++
    [bioRdIdleS, bioRdIdleS, bioRdIdleS]) ++ [])

/-- Multi-ratio padded read schedule with pre/post idle + cross-domain interleaving. -/
@[expose] def bioPaddedRdPre (cmdRd : BitVec 1) (addr prdataVal : BitVec 32) : List BioChanIn :=
  ((([bioRdIdleS, bioPTickIn 0xBEEF#32] ++
    [bioPTickIn 0#32, bioSysTickIn (axilRdReq addr), bioPTickIn 0#32, bioRdIdleS]) ++
    [bioRdIdleS, bioPTickIn 0#32, bioPTickIn 0#32, bioRdIdleS, bioPTickIn 0#32]) ++
    (if cmdRd == 1#1 then [bioRdIdleS, bioPTickIn 0#32]
     else [bioRdIdleS, bioPTickIn 0#32, bioRdIdleS, bioPTickIn 0#32])) ++
    [bioRdIdleS, bioPTickIn 0#32, bioPTickIn 0#32, bioRdIdleS, bioPTickIn 0#32,
     bioRdIdleS, bioPTickIn prdataVal, bioPTickIn 0#32, bioPTickIn 0#32, bioRdIdleS,
     bioPTickIn 0#32]

/-- Multi-ratio padded read post-schedule with interleaved `p_clk`/`sys_clk` + post-idle ticks. -/
@[expose] def bioPaddedRdPost : List BioChanIn :=
  ((((([bioRdIdleS, bioPTickIn 0#32] ++
    [bioPTickIn 0#32, bioRdIdleS, bioRdIdleS, bioPTickIn 0#32, bioRdIdleS]) ++ [bioRdIdleS]) ++
    [bioRdIdleS, bioPTickIn 0#32, bioPTickIn 0#32, bioPTickIn 0#32]) ++
    [bioRdIdleS, bioPTickIn 0#32, bioRdIdleS, bioRdIdleS]) ++ [bioPTickIn 0#32, bioRdIdleS])

private theorem isPTick_bioP (pr : BitVec 32) : IsPTick (bioPTickIn pr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem isIdleSys_wr : IsIdleSysTick bioWrIdleS :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
private theorem isIdleSys_rd : IsIdleSysTick bioRdIdleS :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem bioChanCleanWriteSched_canon (cmdRd : BitVec 1) (addr wdata : BitVec 32)
    (wstrb : BitVec 4) :
    BioChanCleanWriteSched cmdRd addr wdata wstrb
      (bioCanonWrPre cmdRd addr wdata wstrb) bioCanonWrPost := by
  refine ⟨[], _, _, _, _, _, _, _, _, _, [], rfl, rfl, (fun _ h => by cases h),
    .step ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (.step isIdleSys_wr .nil),
    .step (isPTick_bioP _) (.step (isPTick_bioP _) (.step (isPTick_bioP _) .nil)),
    by split
       · exact .step (isPTick_bioP _) .nil
       · exact .step (isPTick_bioP _) (.step (isPTick_bioP _) .nil),
    .step (isPTick_bioP _) (.step (isPTick_bioP _) (.step (isPTick_bioP _)
      (.step (isPTick_bioP _) (.step (isPTick_bioP _) (.step (isPTick_bioP _) .nil))))),
    .step (isPTick_bioP _) .nil,
    .step isIdleSys_wr (.step isIdleSys_wr (.step isIdleSys_wr .nil)),
    ⟨bioWrIdleS, rfl, isIdleSys_wr, rfl⟩,
    .step (isPTick_bioP _) (.step (isPTick_bioP _) (.step (isPTick_bioP _) .nil)),
    .step isIdleSys_wr (.step isIdleSys_wr (.step isIdleSys_wr .nil)),
    fun _ h => by cases h⟩

theorem bioChanCleanWriteSched_padded (cmdRd : BitVec 1) (addr wdata : BitVec 32)
    (wstrb : BitVec 4) :
    BioChanCleanWriteSched cmdRd addr wdata wstrb
      (bioPaddedWrPre cmdRd addr wdata wstrb) bioPaddedWrPost := by
  refine ⟨[bioWrIdleS, bioPTickIn 0xDEAD#32], _, _, _, _, _, _, _, _, _,
    [bioPTickIn 0#32, bioWrIdleS], rfl, rfl,
    fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact Or.inl isIdleSys_wr
      · exact Or.inr (isPTick_bioP _),
    .pad (isPTick_bioP _) (.step ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (.pad (isPTick_bioP _) (.step isIdleSys_wr .nil))),
    .pad isIdleSys_wr (.step (isPTick_bioP _) (.pad isIdleSys_wr
      (.step (isPTick_bioP _) (.step (isPTick_bioP _) .nil)))),
    by split
       · exact .pad isIdleSys_wr (.step (isPTick_bioP _) .nil)
       · exact .pad isIdleSys_wr (.step (isPTick_bioP _) (.pad isIdleSys_wr
           (.step (isPTick_bioP _) .nil))),
    .pad isIdleSys_wr (.step (isPTick_bioP _) (.step (isPTick_bioP _)
      (.pad isIdleSys_wr (.step (isPTick_bioP _) (.pad isIdleSys_wr
        (.step (isPTick_bioP _) (.step (isPTick_bioP _)
          (.pad isIdleSys_wr (.step (isPTick_bioP _) .nil))))))))),
    .pad isIdleSys_wr (.step (isPTick_bioP _) .nil),
    .pad (isPTick_bioP _) (.step isIdleSys_wr (.step isIdleSys_wr
      (.pad (isPTick_bioP _) (.step isIdleSys_wr .nil)))),
    ⟨bioWrIdleS, rfl, isIdleSys_wr, rfl⟩,
    .pad isIdleSys_wr (.step (isPTick_bioP _) (.step (isPTick_bioP _)
      (.step (isPTick_bioP _) .nil))),
    .step isIdleSys_wr (.pad (isPTick_bioP _) (.step isIdleSys_wr (.step isIdleSys_wr .nil))),
    fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact Or.inr (isPTick_bioP _)
      · exact Or.inl isIdleSys_wr⟩

theorem bioChanCleanReadSched_canon (cmdRd : BitVec 1) (addr prdataVal : BitVec 32) :
    BioChanCleanReadSched cmdRd addr prdataVal
      (bioCanonRdPre cmdRd addr prdataVal) bioCanonRdPost := by
  refine ⟨[], _, _, _, _, _, _, _, _, _, [], rfl, rfl, (fun _ h => by cases h),
    .step ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ (.step isIdleSys_rd .nil),
    .step (isPTick_bioP _) (.step (isPTick_bioP _) (.step (isPTick_bioP _) .nil)),
    by split
       · exact .step (isPTick_bioP _) .nil
       · exact .step (isPTick_bioP _) (.step (isPTick_bioP _) .nil),
    .step (isPTick_bioP _) (.step (isPTick_bioP _) (.step (isPTick_bioP _)
      (.step ⟨isPTick_bioP _, rfl⟩ (.step (isPTick_bioP _)
        (.step (isPTick_bioP _) (.step (isPTick_bioP _) .nil)))))),
    .step (isPTick_bioP _) .nil,
    .step isIdleSys_rd (.step isIdleSys_rd (.step isIdleSys_rd .nil)),
    ⟨bioRdIdleS, rfl, isIdleSys_rd, rfl⟩,
    .step (isPTick_bioP _) (.step (isPTick_bioP _) (.step (isPTick_bioP _) .nil)),
    .step isIdleSys_rd (.step isIdleSys_rd (.step isIdleSys_rd .nil)),
    fun _ h => by cases h⟩

theorem bioChanCleanReadSched_padded (cmdRd : BitVec 1) (addr prdataVal : BitVec 32) :
    BioChanCleanReadSched cmdRd addr prdataVal
      (bioPaddedRdPre cmdRd addr prdataVal) bioPaddedRdPost := by
  refine ⟨[bioRdIdleS, bioPTickIn 0xBEEF#32], _, _, _, _, _, _, _, _, _,
    [bioPTickIn 0#32, bioRdIdleS], rfl, rfl,
    fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact Or.inl isIdleSys_rd
      · exact Or.inr (isPTick_bioP _),
    .pad (isPTick_bioP _) (.step ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
      (.pad (isPTick_bioP _) (.step isIdleSys_rd .nil))),
    .pad isIdleSys_rd (.step (isPTick_bioP _) (.step (isPTick_bioP _)
      (.pad isIdleSys_rd (.step (isPTick_bioP _) .nil)))),
    by split
       · exact .pad isIdleSys_rd (.step (isPTick_bioP _) .nil)
       · exact .pad isIdleSys_rd (.step (isPTick_bioP _) (.pad isIdleSys_rd
           (.step (isPTick_bioP _) .nil))),
    .pad isIdleSys_rd (.step (isPTick_bioP _) (.step (isPTick_bioP _)
      (.pad isIdleSys_rd (.step (isPTick_bioP _) (.pad isIdleSys_rd
        (.step ⟨isPTick_bioP _, rfl⟩ (.step (isPTick_bioP _) (.step (isPTick_bioP _)
          (.pad isIdleSys_rd (.step (isPTick_bioP _) .nil)))))))))),
    .pad isIdleSys_rd (.step (isPTick_bioP _) .nil),
    .pad (isPTick_bioP _) (.step isIdleSys_rd (.step isIdleSys_rd
      (.pad (isPTick_bioP _) (.step isIdleSys_rd .nil)))),
    ⟨bioRdIdleS, rfl, isIdleSys_rd, rfl⟩,
    .pad isIdleSys_rd (.step (isPTick_bioP _) (.step (isPTick_bioP _)
      (.step (isPTick_bioP _) .nil))),
    .step isIdleSys_rd (.pad (isPTick_bioP _) (.step isIdleSys_rd (.step isIdleSys_rd .nil))),
    fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact Or.inr (isPTick_bioP _)
      · exact Or.inl isIdleSys_rd⟩

end

/-! ## 6. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.pxbarCleanWriteInputs_valid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pxbarCleanWriteInputs_valid

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.pxbarCleanReadInputs_valid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pxbarCleanReadInputs_valid

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.bioChannel_idle_pad_preserved'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioChannel_idle_pad_preserved

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.bioChannel_write_clean_apb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioChannel_write_clean_apb

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus.bioChannel_read_clean_apb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bioChannel_read_clean_apb

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.OssBus
