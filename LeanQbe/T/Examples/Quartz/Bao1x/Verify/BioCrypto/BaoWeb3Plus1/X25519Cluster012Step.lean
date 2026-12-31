/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012Spec

/-!
# Per-Step Kahn Confinement & Constant-Time Helper (`BaoWeb3Plus1.X25519Cluster012Step`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

private noncomputable abbrev xSk := x25519KahnRun3.sk
local notation "xEn" =>
  kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1 x25519KahnRun3.sk.tags2
local notation "xKM" => KahnMatches x25519KahnRun3
private noncomputable abbrev tagOf (c : Fin 3) : List CommTag :=
  match c.val with | 0 => xSk.tags0 | 1 => xSk.tags1 | _ => xSk.tags2
private noncomputable abbrev pcOf (c : Fin 3) : List W32 :=
  match c.val with | 0 => xSk.pcs0 | 1 => xSk.pcs1 | _ => xSk.pcs2
private abbrev progOf (c : Fin 3) (p0 p1 p2 : Nat) : Nat :=
  match c.val with | 0 => p0 | 1 => p1 | _ => p2
@[local simp] private theorem tagOf_0 : tagOf 0 = x25519KahnRun3.sk.tags0 := rfl
@[local simp] private theorem tagOf_1 : tagOf 1 = x25519KahnRun3.sk.tags1 := rfl
@[local simp] private theorem tagOf_2 : tagOf 2 = x25519KahnRun3.sk.tags2 := rfl
@[local simp] private theorem pcOf_0 : pcOf 0 = x25519KahnRun3.sk.pcs0 := rfl
@[local simp] private theorem pcOf_1 : pcOf 1 = x25519KahnRun3.sk.pcs1 := rfl
@[local simp] private theorem pcOf_2 : pcOf 2 = x25519KahnRun3.sk.pcs2 := rfl
@[local simp] private theorem progOf_0 (a b c : Nat) : progOf 0 a b c = a := rfl
@[local simp] private theorem progOf_1 (a b c : Nat) : progOf 1 a b c = b := rfl
@[local simp] private theorem progOf_2 (a b c : Nat) : progOf 2 a b c = c := rfl
private noncomputable abbrev xClk0 (c : Fin 3) (p : Nat) (clk clk0 : BitVec 30) : BitVec 30 :=
  if c = 0 ∧ p = xSk.idxClk0 then clk else clk0
private noncomputable abbrev xClk1 (c : Fin 3) (p : Nat) (clk clk1 : BitVec 30) : BitVec 30 :=
  if c = 0 ∧ p = xSk.idxClk0 then 0#30 else if c = 0 ∧ p = xSk.idxClk1 then clk else clk1

private theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨_ | _ | _ | _, _⟩ <;> first | omega | simp

private theorem pcOf_len (c : Fin 3) : (pcOf c).length = (tagOf c).length := by
  rcases fin3_cases c with rfl | rfl | rfl
  · exact xSk.hLen0
  · exact xSk.hLen1
  · exact xSk.hLen2

private theorem cntStep_of_cid3 (c : Fin 3) {p0 p1 p2 : Nat}
    (hp : progOf c p0 p1 p2 < (tagOf c).length) (x t : CommTag)
      (ht : (tagOf c)[progOf c p0 p1 p2]'hp = t) :
    (xSk.tags0.take (if c = 0 then p0 + 1 else p0)).count x +
    (xSk.tags1.take (if c = 1 then p1 + 1 else p1)).count x +
    (xSk.tags2.take (if c = 2 then p2 + 1 else p2)).count x =
    (xSk.tags0.take p0).count x + (xSk.tags1.take p1).count x + (xSk.tags2.take p2).count x +
      if t == x then 1 else 0 := by
  have hS : ∀ (ts : List CommTag) (k : Nat) (hk : k < ts.length),
      (ts.take (k + 1)).count x = (ts.take k).count x + if ts[k]'hk == x then 1 else 0 :=
        fun _ _ hk => by
    rw [List.take_succ_eq_append_getElem hk, List.count_append, List.count_singleton]
  rcases fin3_cases c with rfl | rfl | rfl <;> (
    simp only [tagOf_0, tagOf_1, tagOf_2, progOf_0, progOf_1, progOf_2] at hp ht
    have hs := hS _ _ hp
    rw [ht] at hs
    simp only [xSk, ↓reduceIte, show ¬((0 : Fin 3) = 1) by decide,
      show ¬((0 : Fin 3) = 2) by decide,
      show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
      show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide, hs]
    omega)

private theorem evBits_same_of_noEv (c : Fin 3) {p0 p1 p2 : Nat}
    (hp : progOf c p0 p1 p2 < (tagOf c).length) (t : CommTag)
      (ht : (tagOf c)[progOf c p0 p1 p2]'hp = t)
    (hno : ∀ b, t ≠ .setEv b ∧ t ≠ .clrEv b) :
    xSk.evBits (if c = 0 then p0 + 1 else p0) (if c = 1 then p1 + 1 else p1) (if c =
      2 then p2 + 1 else p2) =
      xSk.evBits p0 p1 p2 := by
  unfold StaticKahn3.evBits StaticKahn3.evBitOn countSetEv countClrEv
  congr 1 <;> (
    rw [cntStep_of_cid3 c hp (.setEv _) t ht, cntStep_of_cid3 c hp (.clrEv _) t ht]
    simp [beq_false_of_ne (hno _).1, beq_false_of_ne (hno _).2])

private theorem fifos_same_of_noFifo (c : Fin 3) {p0 p1 p2 : Nat}
    (hp : progOf c p0 p1 p2 < (tagOf c).length) (t : CommTag)
      (ht : (tagOf c)[progOf c p0 p1 p2]'hp = t)
    (hno : ∀ f, t ≠ .push f ∧ t ≠ .pop f) {s : BioSystem} {st : FifoId → Nat → W32}
    (hF : ∀ f : FifoId, (s.shared.fifos.get f).entries =
      streamSlice (st f) (xSk.totPop f p0 p1 p2) (xSk.totPush f p0 p1 p2)) :
    ∀ f : FifoId, (s.shared.fifos.get f).entries =
      streamSlice (st f) (xSk.totPop f (if c = 0 then p0 + 1 else p0) (if c =
        1 then p1 + 1 else p1) (if c = 2 then p2 + 1 else p2))
        (xSk.totPush f (if c = 0 then p0 + 1 else p0) (if c = 1 then p1 + 1 else p1) (if c =
          2 then p2 + 1 else p2)) := fun f => by
  rw [hF f]
  have hP := cntStep_of_cid3 c hp (.push f) t ht
  have hR := cntStep_of_cid3 c hp (.pop f) t ht
  simp only [beq_false_of_ne (hno f).1, beq_false_of_ne (hno f).2, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero] at hP hR
  unfold StaticKahn3.totPop StaticKahn3.totPush countPop countPush
  congr 1 <;> omega

private theorem activeStep_goal_of_step {s s' : BioSystem} {cid : CoreId} {clk : BitVec 30}
    {cNew : BioCoreState} {sh1 sh2 : BioSharedState} {st : StepStatus} {obs : BioObsEvent}
    (hc3 : cid ≠ 3) (h012 : DmaStateEq012 s s') (hEn : s.coreEnabled.get cid = true)
    (h1 : stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk } =
      (cNew, sh1, st))
    (h2 : stepCore cid (s.cores.get cid) s'.shared { quantum := false, clkCount := clk } =
      (cNew, sh2, st))
    (hMem1 : (bioStepMemAddr? cid (s.cores.get cid) s.shared { quantum := false, clkCount :=
      clk }).bind (bdmaBusAddr? s.shared.filter) = none)
    (hMem2 : (bioStepMemAddr? cid (s.cores.get cid) s'.shared { quantum := false, clkCount :=
      clk }).bind (bdmaBusAddr? s'.shared.filter) = none)
    (hObs : obs = { pc := (s.cores.get cid).pc, memAddr? := none, status := st })
    (hIm012 : ∀ o, o ≠ 3 → sh1.imems.get o = sh2.imems.get o)
    (hFif : sh1.fifos = sh2.fifos) (hEb : sh1.eventBits = sh2.eventBits) (hFe : sh1.fifoEvents =
      sh2.fifoEvents)
    (hIm3 : sh2.imems.get 3 = s'.shared.imems.get 3) (hExt : sh2.extMem = s'.shared.extMem)
    (hFlt : sh2.filter = s'.shared.filter) (hGpio : sh2.gpio = s'.shared.gpio) (hIrq : sh2.irqCfg =
      s'.shared.irqCfg) :
    let r₁ := stepSystem s (.coreStep cid clk)
    let r₂ := stepSystem s' (.coreStep cid clk)
    r₁.2 = r₂.2 ∧ bioBdmaObs cid s clk = bioBdmaObs cid s' clk ∧ bioBdmaObs cid s clk = obs ∧
    DmaStateEq012 r₁.1 r₂.1 ∧ DmaStateEq3 s' r₂.1 ∧
    r₂.1.quantumEpoch = s'.quantumEpoch ∧ r₂.1.shared.gpio = s'.shared.gpio ∧ r₂.1.shared.irqCfg =
      s'.shared.irqCfg := by
  have hEn' : s'.coreEnabled.get cid = true := (h012.2.1 cid hc3).symm.trans hEn
  have hC' : s'.cores.get cid = s.cores.get cid := (h012.1 cid hc3).symm
  rw [show stepSystem s (.coreStep cid clk) =
    ({ s with cores := s.cores.set cid cNew, shared := sh1 }, some st) by simp [stepSystem, hEn,
      h1],
    show stepSystem s' (.coreStep cid clk) =
      ({ s' with cores := s'.cores.set cid cNew, shared := sh2 }, some st) by simp [stepSystem,
        hEn', hC', h2],
    show bioBdmaObs cid s clk =
      { pc := (s.cores.get cid).pc, memAddr? := none, status := st } by simp [bioBdmaObs,
        bioCoreObs, hEn, h1, hMem1],
    show bioBdmaObs cid s' clk =
      { pc := (s.cores.get cid).pc, memAddr? := none, status := st } by simp [bioBdmaObs,
        bioCoreObs, hEn', hC', h2, hMem2]]
  refine ⟨rfl, rfl, hObs.symm, ⟨fun o ho => ?_, h012.2.1, hIm012, hFif, hEb, hFe⟩,
    ⟨(Vec4.get_set_of_ne _ hc3 _).symm, rfl, hIm3.symm, hExt.symm, hFlt.symm⟩, rfl, hGpio, hIrq⟩
  by_cases hoc : o = cid
  · subst hoc
    simp [Vec4.get_set_same]
  · simp [Vec4.get_set_of_ne _ (Ne.symm hoc), h012.1 o ho]

private theorem fifos_after_push {p0 p1 p2 : Nat} (c : Fin 3) {f' : FifoId} {val : W32}
    {fifos : Vec4 BioFifo} {strm : FifoId → Nat → W32}
    (hp : progOf c p0 p1 p2 < (tagOf c).length) (ht : (tagOf c)[progOf c p0 p1 p2]'hp = .push f')
    (hWr : (fifos.get f').writable = true) (hFb : xSk.totPop f' p0 p1 p2 ≤ xSk.totPush f' p0 p1 p2)
    (hvEq : val = strm f' (xSk.totPush f' p0 p1 p2))
    (hF : ∀ f : FifoId, (fifos.get f).entries =
      streamSlice (strm f) (xSk.totPop f p0 p1 p2) (xSk.totPush f p0 p1 p2)) :
    let q0 := if c = 0 then p0 + 1 else p0
    let q1 := if c = 1 then p1 + 1 else p1
    let q2 := if c = 2 then p2 + 1 else p2
    ∀ f : FifoId, ((fifos.set f' ((fifos.get f').push val)).get f).entries =
      streamSlice (strm f) (xSk.totPop f q0 q1 q2) (xSk.totPush f q0 q1 q2) := by
  intro q0 q1 q2 f
  have hP := cntStep_of_cid3 c hp (.push f) (.push f') ht
  have hR := cntStep_of_cid3 c hp (.pop f) (.push f') ht
  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hR
  unfold StaticKahn3.totPush StaticKahn3.totPop countPush countPop
  by_cases hf : f = f'
  · subst hf
    simp only [Vec4.get_set_same, BioFifo.push, hWr, ↓reduceIte]
    simp only [beq_self_eq_true, ↓reduceIte] at hP
    rw [hF f, hvEq]
    have hPushEq : x25519InitFifoLen f + (xSk.tags0.take q0).count (.push f) +
        (xSk.tags1.take q1).count (.push f) + (xSk.tags2.take q2).count (.push f) =
          xSk.totPush f p0 p1 p2 + 1 := by
      unfold StaticKahn3.totPush countPush
      dsimp only [q0, q1, q2]
      omega
    dsimp only [q0, q1, q2] at hR hPushEq
    rw [hR, hPushEq]
    exact streamSlice_push _ hFb
  · simp only [Vec4.get_set_of_ne _ (Ne.symm hf)]
    simp only [show (CommTag.push f' == .push f) = false by simp [Ne.symm hf], Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero] at hP
    rw [hF f]
    unfold StaticKahn3.totPush StaticKahn3.totPop countPush countPop
    dsimp only [q0, q1, q2]
    congr 1 <;> omega

private theorem fifos_after_pop {p0 p1 p2 : Nat} (c : Fin 3) {f' : FifoId} {val : W32}
    {fifos : Vec4 BioFifo} {strm : FifoId → Nat → W32}
    (hp : progOf c p0 p1 p2 < (tagOf c).length) (ht : (tagOf c)[progOf c p0 p1 p2]'hp = .pop f')
    (hEnt : (fifos.get f').entries =
      val :: streamSlice (strm f') (xSk.totPop f' p0 p1 p2 + 1) (xSk.totPush f' p0 p1 p2))
    (hF : ∀ f : FifoId, (fifos.get f).entries =
      streamSlice (strm f) (xSk.totPop f p0 p1 p2) (xSk.totPush f p0 p1 p2)) :
    let q0 := if c = 0 then p0 + 1 else p0
    let q1 := if c = 1 then p1 + 1 else p1
    let q2 := if c = 2 then p2 + 1 else p2
    ∀ f : FifoId, ((fifos.set f' ((fifos.get f').pop.2)).get f).entries =
      streamSlice (strm f) (xSk.totPop f q0 q1 q2) (xSk.totPush f q0 q1 q2) := by
  intro q0 q1 q2 f
  have hP := cntStep_of_cid3 c hp (.push f) (.pop f') ht
  have hR := cntStep_of_cid3 c hp (.pop f) (.pop f') ht
  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hP
  unfold StaticKahn3.totPush StaticKahn3.totPop countPush countPop
  by_cases hf : f = f'
  · subst hf
    simp only [Vec4.get_set_same, BioFifo.pop, hEnt]
    simp only [beq_self_eq_true, ↓reduceIte] at hR
    have hPushEq : x25519InitFifoLen f + (xSk.tags0.take q0).count (.push f) +
        (xSk.tags1.take q1).count (.push f) + (xSk.tags2.take q2).count (.push f) =
          xSk.totPush f p0 p1 p2 := by
      unfold StaticKahn3.totPush countPush
      dsimp only [q0, q1, q2]
      omega
    dsimp only [q0, q1, q2] at hPushEq
    rw [hPushEq, hR]
    rfl
  · simp only [Vec4.get_set_of_ne _ (Ne.symm hf)]
    simp only [show (CommTag.pop f' == .pop f) = false by simp [Ne.symm hf], Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero] at hR
    rw [hF f]
    unfold StaticKahn3.totPush StaticKahn3.totPop countPush countPop
    dsimp only [q0, q1, q2]
    congr 1 <;> omega

private theorem evBits_after_setClr {p0 p1 p2 : Nat} (c b : Fin 3) (isSet : Bool)
    (hp : progOf c p0 p1 p2 < (tagOf c).length)
    (ht : (tagOf c)[progOf c p0 p1 p2]'hp = if isSet then .setEv b else .clrEv b)
    (hBal : countSetEv xSk.tags0 b p0 + countSetEv xSk.tags1 b p1 + countSetEv xSk.tags2 b p2 =
        countClrEv xSk.tags0 b p0 + countClrEv xSk.tags1 b p1 + countClrEv xSk.tags2 b p2 +
          if isSet then 0 else 1) :
    let q0 := if c = 0 then p0 + 1 else p0
    let q1 := if c = 1 then p1 + 1 else p1
    let q2 := if c = 2 then p2 + 1 else p2
    (if isSet then xSk.evBits p0 p1 p2 ||| bitMask24 b else xSk.evBits p0 p1 p2 &&& ~~~bitMask24 b)
      = xSk.evBits q0 q1 q2 := by
  intro q0 q1 q2
  have hOn (b' : Fin 3) : xSk.evBitOn b' q0 q1 q2 = if b' =
    b then isSet else xSk.evBitOn b' p0 p1 p2 := by
    unfold StaticKahn3.evBitOn countSetEv countClrEv
    dsimp only [q0, q1, q2]
    cases isSet <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ht hBal
      rw [cntStep_of_cid3 c hp (.setEv b') _ ht, cntStep_of_cid3 c hp (.clrEv b') _ ht]
      by_cases hbb : b' = b
      · subst hbb
        unfold countSetEv countClrEv at hBal
        simp [hBal]
      · simp [beq_iff_eq, Ne.symm hbb, hbb])
  unfold StaticKahn3.evBits
  dsimp only [q0, q1, q2] at hOn ⊢
  cases isSet
  · rw [ite_eq_right Bool.false_ne_true, packEvBits_clr]
    rcases fin3_cases b with rfl | rfl | rfl <;> simp [hOn 0, hOn 1, hOn 2]
  · rw [ite_eq_left rfl, packEvBits_set]
    rcases fin3_cases b with rfl | rfl | rfl <;> simp [hOn 0, hOn 1, hOn 2]

private theorem fifos_at_clk01 {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 clk : BitVec 30} {p0 p1 p2 : Nat} {s : BioSystem} (c : Fin 3)
    (hm : xKM inp bio0 clk0 clk1 p0 p1 p2 (isolate012 s)) :
    ∀ f : FifoId, (s.shared.fifos.get f).entries =
      streamSlice (x25519KahnRun3.stream inp bio0 (xClk0 c (progOf c p0 p1 p2) clk clk0)
        (xClk1 c (progOf c p0 p1 p2) clk clk1) f) (xSk.totPop f p0 p1 p2)
          (xSk.totPush f p0 p1 p2) := fun f => by
  have hS := hm.2.2.2.1
  have hF0 := hm.2.2.2.2.2.2.2.2.2.2.1 f
  rw [← (dmaStateEq012_isolate012 s).2.2.2.1] at hF0
  rw [hF0]
  by_cases h0 : c = 0 ∧ progOf c p0 p1 p2 = xSk.idxClk0
  · rcases h0 with ⟨rfl, hp0⟩
    dsimp only [progOf] at hp0
    subst hp0
    have hEmp := (x25519KahnRun3.hAtClk0 p1 p2 hS).1 f
    rw [streamSlice_empty _ (Nat.le_of_eq hEmp.symm), streamSlice_empty _ (Nat.le_of_eq hEmp.symm)]
  · by_cases h1 : c = 0 ∧ progOf c p0 p1 p2 = xSk.idxClk1
    · rcases h1 with ⟨rfl, hp1⟩
      simp only [progOf_0] at hp1
      subst hp1
      have hne0 : xSk.idxClk1 ≠ xSk.idxClk0 := by
        have := xSk.hClkLt0
        omega
      simp [xClk0, xClk1, hne0]
      exact streamSlice_congr fun i _ hi =>
        x25519KahnRun3.hStreamClk1Indep inp bio0 clk0 clk1 clk f i fun hf => by
        subst hf
        have := xSk.hBeforeClk1 _ p1 p2 hS (Nat.le_refl _)
        dsimp only [StaticKahn3.totPush, xSk] at hi this ⊢
        omega
    · simp only [xClk0, xClk1, h0, h1, ↓reduceIte]

private theorem activeStep_perClk {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 clk : BitVec 30} {p0 p1 p2 : Nat} {s s' : BioSystem}
    {cid : CoreId} (cid3 : Fin 3) {ci : CoreImg} {allowSet allowClr : Bool} {evSetPc : Nat}
    {ev : CommEvent} {c' : BioCoreState} {im' : Imem}
    (hm : xKM inp bio0 clk0 clk1 p0 p1 p2 (isolate012 s))
    (hc3 : cid ≠ 3) (hEn : s.coreEnabled.get cid = true)
    (hImLd : TargetImemsLoaded .x25519_3bio s.shared.imems)
    (hCidVal : cid.val = cid3.val)
    (hCi : (cid3 = 0 → ci = c0Img) ∧ (cid3 = 1 → ci = c1Img) ∧ (cid3 = 2 → ci = c2Img))
    (hTB2 : ci.textBytes + 2 ≤ 0x1000) (hp : progOf cid3 p0 p1 p2 < (tagOf cid3).length)
    (hPcOk : checkPcMemAndEv ci allowSet allowClr evSetPc
      ((pcOf cid3)[progOf cid3 p0 p1 p2]'(pcOf_len cid3 ▸ hp)) = true)
    (hPcVal : (s.cores.get cid).pc = (pcOf cid3)[progOf cid3 p0 p1 p2]'(pcOf_len cid3 ▸ hp))
    (hEvM : EventMatchesSpec xSk
      (x25519KahnRun3.stream inp bio0 (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
        (xClk1 cid3 (progOf cid3 p0 p1 p2) clk clk1)) (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
        (xClk1 cid3 (progOf cid3 p0 p1 p2) clk clk1) cid3 (progOf cid3 p0 p1 p2)
        ((pcOf cid3)[progOf cid3 p0 p1 p2]'(pcOf_len cid3 ▸ hp))
          ((tagOf cid3)[progOf cid3 p0 p1 p2]'hp) ((s.cores.get cid).pc, ev))
    (hSt : StepMatchesComm ci cid (s.cores.get cid) (s.shared.imems.get cid) c' im' ev)
    (hNextAt : xEn p0 p1 p2 ((tagOf cid3)[progOf cid3 p0 p1 p2]'hp) →
      (cid3 = 0 → Core0At x25519KahnRun3 inp bio0 (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
        (xClk1 cid3 (progOf cid3 p0 p1 p2) clk clk1) (p0 + 1) c' im') ∧
      (cid3 = 1 → Core1At x25519KahnRun3 inp bio0 (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
        (p1 + 1) c' im') ∧
      (cid3 = 2 → Core2At x25519KahnRun3 inp bio0 (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
        (p2 + 1) c' im'))
    (h012 : DmaStateEq012 s s') :
    let r₁ := stepSystem s (.coreStep cid clk)
    let r₂ := stepSystem s' (.coreStep cid clk)
    r₁.2 = r₂.2 ∧ bioBdmaObs cid s clk = bioBdmaObs cid s' clk ∧
    bioBdmaObs cid s clk = x25519SpecObs cid p0 p1 p2 ∧ DmaStateEq012 r₁.1 r₂.1 ∧
      DmaStateEq3 s' r₂.1 ∧
    r₂.1.quantumEpoch = s'.quantumEpoch ∧ r₂.1.shared.gpio = s'.shared.gpio ∧ r₂.1.shared.irqCfg =
      s'.shared.irqCfg ∧
    (s' = s → let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
      ∃ clk0' clk1', xKM inp bio0 clk0' clk1' q0 q1 q2 (isolate012 r₁.1)) := by
  have hS := hm.2.2.2.1
  have hIso012 := dmaStateEq012_isolate012 s
  let p := progOf cid3 p0 p1 p2
  let clk0' := xClk0 cid3 p clk clk0
  let clk1' := xClk1 cid3 p clk clk1
  let q0 := if cid3 = 0 then p0 + 1 else p0
  let q1 := if cid3 = 1 then p1 + 1 else p1
  let q2 := if cid3 = 2 then p2 + 1 else p2
  have hFifosS := fifos_at_clk01 (clk := clk) cid3 hm
  have hAggS : s.shared.aggregatedEvents = (xSk.evBits p0 p1 p2).zeroExtend 32 := by
    rw [aggregatedEvents_empty_fe s.shared (hIso012.2.2.2.2.2 ▸ hm.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hIso012.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1]
  have hIm' : s'.shared.imems.get cid = s.shared.imems.get cid := (h012.2.2.1 cid hc3).symm
  have hAgg' : s'.shared.aggregatedEvents = s.shared.aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [h012.2.2.2.1, h012.2.2.2.2.1, h012.2.2.2.2.2]
  have hMem1 := stepMatchesComm_bdmaBusAddr_none (clk := clk) hTB2 (hPcVal.symm ▸ hPcOk) rfl hSt
  have hMem2 := stepMatchesComm_bdmaBusAddr_none (clk := clk) hTB2 (hPcVal.symm ▸ hPcOk) hIm' hSt
  have hNextProg : (xEn p0 p1 p2 ((tagOf cid3)[p]'hp) → x25519NextProg cid p0 p1 p2 =
    (q0, q1, q2)) ∧
      (¬ xEn p0 p1 p2 ((tagOf cid3)[p]'hp) → x25519NextProg cid p0 p1 p2 = (p0, p1, p2)) := by
    rcases fin3_cases cid3 with rfl | rfl | rfl <;> (
      simp only [p, tagOf_0, tagOf_1, tagOf_2, progOf_0, progOf_1, progOf_2] at hp ⊢
      exact ⟨fun h => by simp [x25519NextProg, hCidVal, hp, h, q0, q1, q2],
             fun h => by simp [x25519NextProg, hCidVal, hp, h]⟩)
  have hSpecObsEq : ∀ (t : CommTag) (ht : (tagOf cid3)[p]'hp = t) (st : StepStatus),
      (letI := Classical.propDecidable
       match t with
       | .push f => if xEn p0 p1 p2 (.push f) then .stepped else .blocked (.fifoFull f)
       | .pop f => if xEn p0 p1 p2 (.pop f) then .stepped else .blocked (.fifoEmpty f)
       | .waitEv b => if xEn p0 p1 p2 (.waitEv b) then .stepped else .blocked .event
       | .halt => .trapped | _ => .stepped) = st →
      x25519SpecObs cid p0 p1 p2 = { pc := (s.cores.get cid).pc, memAddr? := none, status := st } :=
        fun t ht st hstEq => by
    rcases fin3_cases cid3 with rfl | rfl | rfl <;> (
      simp only [p, tagOf_0, tagOf_1, tagOf_2, pcOf_0, pcOf_1, pcOf_2, progOf_0, progOf_1,
        progOf_2] at hp ht hPcVal
      unfold x25519SpecObs
      rw [hCidVal]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hp, ↓reduceDIte, ht, hPcVal]
      cases t <;> simp_all)
  have hNoMove : { s with cores := s.cores.set cid (s.cores.get cid) } = s := by
    cases s
    simp [vec4_set_get_same]
  have hPack : ∀ {cNew : BioCoreState} {sh1 sh2 : BioSharedState} {st : StepStatus},
      stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk } =
        (cNew, sh1, st) →
      stepCore cid (s.cores.get cid) s'.shared { quantum := false, clkCount := clk } =
        (cNew, sh2, st) →
      x25519SpecObs cid p0 p1 p2 = { pc := (s.cores.get cid).pc, memAddr? := none, status := st } →
      (∀ o, o ≠ 3 → sh1.imems.get o = sh2.imems.get o) →
      sh1.fifos = sh2.fifos → sh1.eventBits = sh2.eventBits → sh1.fifoEvents = sh2.fifoEvents →
      sh2.imems.get 3 = s'.shared.imems.get 3 → sh2.extMem = s'.shared.extMem →
      sh2.filter = s'.shared.filter → sh2.gpio = s'.shared.gpio → sh2.irqCfg = s'.shared.irqCfg →
      (let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
       ∃ clk0' clk1',
         xKM inp bio0 clk0' clk1' q0 q1 q2 (isolate012
           { s with cores := s.cores.set cid cNew, shared := sh1 })) →
      let r₁ := stepSystem s (.coreStep cid clk)
      let r₂ := stepSystem s' (.coreStep cid clk)
      r₁.2 = r₂.2 ∧ bioBdmaObs cid s clk = bioBdmaObs cid s' clk ∧ bioBdmaObs cid s clk =
        x25519SpecObs cid p0 p1 p2 ∧
      DmaStateEq012 r₁.1 r₂.1 ∧ DmaStateEq3 s' r₂.1 ∧ r₂.1.quantumEpoch = s'.quantumEpoch ∧
      r₂.1.shared.gpio = s'.shared.gpio ∧ r₂.1.shared.irqCfg = s'.shared.irqCfg ∧
      (s' = s → let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
        ∃ clk0' clk1', xKM inp bio0 clk0' clk1' q0 q1 q2 (isolate012 r₁.1)) :=
    fun {cNew sh1 _ _} h1 h2 hObs hIm0 hFif hEb hFe hIm3 hExt hFlt hGpio hIrq hKm =>
      let hCore :=
        activeStep_goal_of_step hc3 h012 hEn h1 h2 hMem1 hMem2 hObs hIm0 hFif hEb hFe hIm3 hExt hFlt
          hGpio hIrq
      ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2.1, hCore.2.2.2.2.2.1,
        hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2, fun _ => by
          rw [show (stepSystem s (.coreStep cid clk)).1 =
            { s with cores := s.cores.set cid cNew, shared := sh1 } by simp [stepSystem, hEn, h1]]
          exact hKm⟩
  have hNoFif (t : CommTag) (ht : (tagOf cid3)[p]'hp = t)
      (hNe : ∀ f : FifoId, t ≠ .push f ∧ t ≠ .pop f := by simp) :=
    fifos_same_of_noFifo cid3 hp t ht hNe hFifosS
  have hNoEv (t : CommTag) (ht : (tagOf cid3)[p]'hp = t)
      (hNe : ∀ b : Fin 3, t ≠ .setEv b ∧ t ≠ .clrEv b := by simp) :
      s.shared.eventBits = xSk.evBits q0 q1 q2 := by
    rw [hIso012.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1, evBits_same_of_noEv cid3 hp t ht hNe]
  have hFeEq : s.shared.fifoEvents = {} := hIso012.2.2.2.2.2 ▸ hm.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMkNext {shNew : BioSharedState} (hEnT : xEn p0 p1 p2 ((tagOf cid3)[p]'hp))
      (hIm'Ld : ci.Loaded im') (hImEq : shNew.imems = s.shared.imems.set cid im')
      (hFif : ∀ f : FifoId, (shNew.fifos.get f).entries =
        streamSlice (x25519KahnRun3.stream inp bio0 clk0' clk1' f) (xSk.totPop f q0 q1 q2)
          (xSk.totPush f q0 q1 q2))
      (hEvB : shNew.eventBits = xSk.evBits q0 q1 q2) (hFe : shNew.fifoEvents = {}) :
      let (r0, r1, r2) := x25519NextProg cid p0 p1 p2
      ∃ clk0' clk1',
        xKM inp bio0 clk0' clk1' r0 r1 r2 (isolate012
          { s with cores := s.cores.set cid c', shared := shNew }) := by
    rw [hNextProg.1 hEnT]
    exact ⟨clk0', clk1',
      kahnMatches_mkNext hm hImLd hCidVal hCi rfl rfl hp hEnT hIm'Ld
        (hNextAt hEnT) hImEq hFif hEvB hFe⟩
  have hPackStep {sh1 sh2 : BioSharedState} {st : StepStatus}
      (h1 : stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk } =
        (c', sh1, st))
      (h2 : stepCore cid (s.cores.get cid) s'.shared { quantum := false, clkCount := clk } =
        (c', sh2, st))
      (hObs : x25519SpecObs cid p0 p1 p2 =
        { pc := (s.cores.get cid).pc, memAddr? := none, status := st })
      (hIm'Ld : ci.Loaded (s.shared.imems.get cid))
      (hEnT : xEn p0 p1 p2 ((tagOf cid3)[p]'hp))
      (hFif : ∀ f : FifoId, (sh1.fifos.get f).entries =
        streamSlice (x25519KahnRun3.stream inp bio0 clk0' clk1' f) (xSk.totPop f q0 q1 q2)
          (xSk.totPush f q0 q1 q2))
      (hEvB : sh1.eventBits = xSk.evBits q0 q1 q2)
      (hFif12 : sh1.fifos = sh2.fifos := by rw [h012.2.2.2.1])
      (hEb12 : sh1.eventBits = sh2.eventBits := by rw [h012.2.2.2.2.1])
      (hIm1 : sh1.imems = s.shared.imems := by rfl)
      (hIm2 : sh2.imems = s'.shared.imems := by rfl)
      (hFe1 : sh1.fifoEvents = s.shared.fifoEvents := by rfl)
      (hFe2 : sh2.fifoEvents = s'.shared.fifoEvents := by rfl)
      (hExt2 : sh2.extMem = s'.shared.extMem := by rfl)
      (hFlt2 : sh2.filter = s'.shared.filter := by rfl)
      (hGpio2 : sh2.gpio = s'.shared.gpio := by rfl)
      (hIrq2 : sh2.irqCfg = s'.shared.irqCfg := by rfl)
      (hImEq : im' = s.shared.imems.get cid := by rfl) :=
    hPack h1 h2 hObs
      (fun o ho => by
        rw [hIm1, hIm2]
        exact h012.2.2.1 o ho)
      hFif12 hEb12
      (by
        rw [hFe1, hFe2]
        exact h012.2.2.2.2.2)
      (by rw [hIm2]) hExt2 hFlt2 hGpio2 hIrq2
      (hMkNext hEnT (hImEq ▸ hIm'Ld) (by rw [hIm1, hImEq, vec4_set_get_same]) hFif hEvB
        (hFe1.trans hFeEq))
  have hPackBlk {st : StepStatus}
      (h1 : stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk } =
        (s.cores.get cid, s.shared, st))
      (h2 : stepCore cid (s.cores.get cid) s'.shared { quantum := false, clkCount := clk } =
        (s.cores.get cid, s'.shared, st))
      (hObs : x25519SpecObs cid p0 p1 p2 =
        { pc := (s.cores.get cid).pc, memAddr? := none, status := st })
      (hEnF : ¬ xEn p0 p1 p2 ((tagOf cid3)[p]'hp)) :=
    hPack h1 h2 hObs h012.2.2.1 h012.2.2.2.1 h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl
      (by
        rw [hNextProg.2 hEnF, hNoMove]
        exact ⟨clk0, clk1, hm⟩)
  rcases hEvM with ⟨_, hEvRel⟩
  cases ht : (tagOf cid3)[p]'hp with
  | «local» =>
    rw [ht] at hEvRel
    cases ev <;> try exact hEvRel.elim
    exact hPack (hSt.2.2.2.2.2.2.2 s.shared clk rfl) (hSt.2.2.2.2.2.2.2 s'.shared clk hIm')
      (hSpecObsEq .local ht .stepped rfl)
      (fun o ho => by
        by_cases hoc : o = cid
        · subst hoc
          simp [Vec4.get_set_same]
        · simp [Vec4.get_set_of_ne _ (Ne.symm hoc), h012.2.2.1 o ho])
      h012.2.2.2.1 h012.2.2.2.2.1 h012.2.2.2.2.2 (Vec4.get_set_of_ne _ hc3 _) rfl rfl rfl rfl
      (hMkNext (by simp [ht, kahnTagEnabled]) hSt.2.1 rfl
        (hNoFif .local ht) (hNoEv .local ht) hFeEq)
  | push fid =>
    rw [ht] at hEvRel
    cases ev with
    | push f' val =>
      rcases hEvRel with ⟨rfl, hvEq⟩
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hPushSt⟩
      have hFb := xSk.hFifoBounds p0 p1 p2 hS f'
      have hLenF : (s.shared.fifos.get f').entries.length =
          xSk.totPush f' p0 p1 p2 - xSk.totPop f' p0 p1 p2 := by
        rw [hFifosS f', streamSlice_length]
      by_cases hEnP : xEn p0 p1 p2 (.push f')
      · have hWr : (s.shared.fifos.get f').writable = true := by
          simp only [BioFifo.writable, decide_eq_true_eq, hLenF]
          simp only [kahnTagEnabled] at hEnP
          dsimp only [StaticKahn3.totPush, StaticKahn3.totPop, xSk] at hFb hEnP ⊢
          omega
        have hIdxEq : xSk.totPush f' p0 p1 p2 = xSk.pushIdx cid3 f' p := by
          have h := xSk.hPushIdx p0 p1 p2 hS cid3 f'
          rcases fin3_cases cid3 with rfl | rfl | rfl <;> exact h hp ht
        exact hPackStep ((hPushSt s.shared clk rfl).2 hWr)
          ((hPushSt s'.shared clk hIm').2 (h012.2.2.2.1 ▸ hWr))
          (hSpecObsEq (.push f') ht .stepped (by simp [hEnP])) hIm'Ld (by simpa [ht] using hEnP)
          (fifos_after_push cid3 hp ht hWr hFb.1 (hvEq.trans (by rw [hIdxEq])) hFifosS)
          (hNoEv (.push f') ht)
      · have hFull : (s.shared.fifos.get f').writable = false := by
          simp only [BioFifo.writable, decide_eq_false_iff_not, hLenF]
          simp only [kahnTagEnabled] at hEnP
          dsimp only [StaticKahn3.totPush, StaticKahn3.totPop, xSk] at hFb hEnP ⊢
          omega
        exact hPackBlk ((hPushSt s.shared clk rfl).1 hFull)
          ((hPushSt s'.shared clk hIm').1 (h012.2.2.2.1 ▸ hFull))
          (hSpecObsEq (.push f') ht (.blocked (.fifoFull f')) (by simp [hEnP]))
          (by simpa [ht] using hEnP)
    | _ => exact hEvRel.elim
  | pop fid =>
    rw [ht] at hEvRel
    cases ev with
    | pop f' val =>
      rcases hEvRel with ⟨rfl, hvEq⟩
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hPopSt⟩
      have hFb := xSk.hFifoBounds p0 p1 p2 hS f'
      by_cases hEnP : xEn p0 p1 p2 (.pop f')
      · have hIdxEq : xSk.totPop f' p0 p1 p2 = xSk.popIdx cid3 f' p := by
          have h := xSk.hPopIdx p0 p1 p2 hS cid3 f'
          rcases fin3_cases cid3 with rfl | rfl | rfl <;> exact h hp ht
        have hEnt : (s.shared.fifos.get f').entries =
            val :: streamSlice (x25519KahnRun3.stream inp bio0 clk0' clk1' f')
              (xSk.totPop f' p0 p1 p2 + 1) (xSk.totPush f' p0 p1 p2) := by
          rw [hFifosS f', hvEq, ← hIdxEq]
          exact streamSlice_pop _ hEnP
        exact hPackStep ((hPopSt s.shared clk rfl).2 _ hEnt)
          ((hPopSt s'.shared clk hIm').2 _ (h012.2.2.2.1 ▸ hEnt))
          (hSpecObsEq (.pop f') ht .stepped (by simp [hEnP])) hIm'Ld (by simpa [ht] using hEnP)
          (fifos_after_pop cid3 hp ht hEnt hFifosS) (hNoEv (.pop f') ht)
      · have hEmp : (s.shared.fifos.get f').readable = false := by
          simp only [kahnTagEnabled] at hEnP
          have hLe : xSk.totPush f' p0 p1 p2 ≤ xSk.totPop f' p0 p1 p2 := by
            dsimp only [StaticKahn3.totPush, StaticKahn3.totPop, xSk] at hFb hEnP ⊢
            omega
          simp [BioFifo.readable, hFifosS f', streamSlice_empty _ hLe]
        exact hPackBlk ((hPopSt s.shared clk rfl).1 hEmp)
          ((hPopSt s'.shared clk hIm').1 (h012.2.2.2.1 ▸ hEmp))
          (hSpecObsEq (.pop f') ht (.blocked (.fifoEmpty f')) (by simp [hEnP]))
          (by simpa [ht] using hEnP)
    | _ => exact hEvRel.elim
  | setEv b =>
    rw [ht] at hEvRel
    cases ev with
    | setEv m =>
      subst hEvRel
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hSetSt⟩
      have hEq0 : countSetEv xSk.tags0 b p0 + countSetEv xSk.tags1 b p1 +
          countSetEv xSk.tags2 b p2 =
          countClrEv xSk.tags0 b p0 + countClrEv xSk.tags1 b p1 +
            countClrEv xSk.tags2 b p2 + 0 := by
        have h := xSk.hSetEv0 p0 p1 p2 hS cid3 b
        rcases fin3_cases cid3 with rfl | rfl | rfl <;> exact h hp ht
      exact hPackStep (hSetSt s.shared clk rfl) (hSetSt s'.shared clk hIm')
        (hSpecObsEq (.setEv b) ht .stepped rfl) hIm'Ld (by simp [ht, kahnTagEnabled])
        (hNoFif (.setEv b) ht)
        (by
          rw [hIso012.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1]
          exact evBits_after_setClr cid3 b true hp ht hEq0)
    | _ => exact hEvRel.elim
  | clrEv b =>
    rw [ht] at hEvRel
    cases ev with
    | clrEv m =>
      subst hEvRel
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hClrSt⟩
      have hEq1 : countSetEv xSk.tags0 b p0 + countSetEv xSk.tags1 b p1 +
          countSetEv xSk.tags2 b p2 =
          countClrEv xSk.tags0 b p0 + countClrEv xSk.tags1 b p1 +
            countClrEv xSk.tags2 b p2 + 1 := by
        have h := xSk.hClrEv1 p0 p1 p2 hS cid3 b
        rcases fin3_cases cid3 with rfl | rfl | rfl <;> exact h hp ht
      exact hPackStep (hClrSt s.shared clk rfl) (hClrSt s'.shared clk hIm')
        (hSpecObsEq (.clrEv b) ht .stepped rfl) hIm'Ld (by simp [ht, kahnTagEnabled])
        (hNoFif (.clrEv b) ht)
        (by
          rw [hIso012.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1]
          exact evBits_after_setClr cid3 b false hp ht hEq1)
    | _ => exact hEvRel.elim
  | waitEv b =>
    rw [ht] at hEvRel
    cases ev with
    | waitEv m obs =>
      rcases hEvRel with ⟨rfl, rfl⟩
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, _, hWaitSt⟩
      have hMaskEq :=
        packEvBits_and_mask (xSk.evBitOn 0 p0 p1 p2) (xSk.evBitOn 1 p0 p1 p2)
          (xSk.evBitOn 2 p0 p1 p2) b
      by_cases hEnW : xEn p0 p1 p2 (.waitEv b)
      · have hnz : (bitMask32 b &&& s.shared.aggregatedEvents) ≠ 0#32 := by
          rw [hAggS]
          intro hz
          have h1 := beq_iff_eq.mpr hz
          unfold StaticKahn3.evBits at h1
          rw [hMaskEq] at h1
          have hbT : xSk.evBitOn b p0 p1 p2 = true := by
            simpa [StaticKahn3.evBitOn, kahnTagEnabled] using hEnW
          rcases fin3_cases b with rfl | rfl | rfl <;> simp [hbT] at h1
        have hObsW : s.shared.aggregatedEvents = (xSk.waitObs cid3 p).zeroExtend 32 := by
          rw [hAggS]
          have hEvEq : xSk.evBits p0 p1 p2 = xSk.waitObs cid3 p := by
            have h := xSk.hWaitObs p0 p1 p2 hS cid3 b
            rcases fin3_cases cid3 with rfl | rfl | rfl <;> exact h hp ht hEnW
          rw [hEvEq]
        exact hPackStep ((hWaitSt s.shared clk rfl).2 hnz hObsW)
          ((hWaitSt s'.shared clk hIm').2 (hAgg'.symm ▸ hnz) (hAgg'.trans hObsW))
          (hSpecObsEq (.waitEv b) ht .stepped (by simp [hEnW])) hIm'Ld (by simpa [ht] using hEnW)
          (hNoFif (.waitEv b) ht) (hNoEv (.waitEv b) ht)
      · have hz : (bitMask32 b &&& s.shared.aggregatedEvents) = 0#32 := by
          rw [hAggS]
          apply beq_iff_eq.mp
          unfold StaticKahn3.evBits
          rw [hMaskEq]
          have hbF : xSk.evBitOn b p0 p1 p2 = false := by
            simpa [StaticKahn3.evBitOn, kahnTagEnabled] using hEnW
          rcases fin3_cases b with rfl | rfl | rfl <;> simp [hbF]
        exact hPackBlk ((hWaitSt s.shared clk rfl).1 hz)
          ((hWaitSt s'.shared clk hIm').1 (hAgg'.symm ▸ hz))
          (hSpecObsEq (.waitEv b) ht (.blocked .event) (by simp [hEnW]))
          (by simpa [ht] using hEnW)
    | _ => exact hEvRel.elim
  | readClk =>
    rw [ht] at hEvRel
    cases ev with
    | readClk obs =>
      have hIs0 : cid3 = 0 ∧ (p = xSk.idxClk0 ∨ p = xSk.idxClk1) := by
        rcases fin3_cases cid3 with rfl | rfl | rfl
        · exact ⟨rfl, xSk.hNoOtherClk0 p hp ht⟩
        · exact absurd ht (xSk.hNoClk1 p hp)
        · exact absurd ht (xSk.hNoClk2 p hp)
      have hObsClk : obs = clk := by
        rw [hEvRel]
        rcases hIs0 with ⟨rfl, h0 | h1⟩
        · simp [p, xClk0, h0]
        · have hne : xSk.idxClk1 ≠ xSk.idxClk0 := Nat.ne_of_gt xSk.hClkLt0
          simp [p, xClk1, h1, hne]
      subst hObsClk
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hClkSt⟩
      exact hPackStep (hClkSt s.shared rfl) (hClkSt s'.shared hIm')
        (hSpecObsEq .readClk ht .stepped rfl) hIm'Ld (by simp [ht, kahnTagEnabled])
        (hNoFif .readClk ht) (hNoEv .readClk ht)
    | _ => exact hEvRel.elim
  | halt =>
    rw [ht] at hEvRel
    cases ev with
    | halt =>
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, hHaltSt⟩
      exact hPackStep (hHaltSt s.shared clk rfl) (hHaltSt s'.shared clk hIm')
        (hSpecObsEq .halt ht .trapped rfl) hIm'Ld (by simp [ht, kahnTagEnabled])
        (hNoFif .halt ht) (hNoEv .halt ht)
    | _ => exact hEvRel.elim

@[expose] public section

theorem kahnMatches_coreStep_full {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {s : BioSystem}
    (hm : KahnMatches x25519KahnRun3 inp bio0 clk0 clk1 p0 p1 p2 (isolate012 s))
    {cid : CoreId} (hc3 : cid ≠ 3) :
    s.coreEnabled.get cid = true ∧
    (s.cores.get cid).pc = (x25519SpecObs cid p0 p1 p2).pc ∧
    Dma012StepConfined cid s ∧
    NoQuantumAccess cid (s.cores.get cid) s.shared ∧
    (∀ clk : BitVec 30,
      bioBdmaObs cid s clk = x25519SpecObs cid p0 p1 p2 ∧
      let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
      ∃ clk0' clk1',
        KahnMatches x25519KahnRun3 inp bio0 clk0' clk1' q0 q1 q2
          (isolate012 (stepSystem s (.coreStep cid clk)).1)) := by
  have hBnd := xSk.hBounds p0 p1 p2 hm.2.2.2.1
  have hIso012 := dmaStateEq012_isolate012 s
  have hC012 : cid = 0 ∨ cid = 1 ∨ cid = 2 := by
    rcases cid with ⟨_ | _ | _ | _ | _, _⟩ <;> first | exact absurd rfl hc3 | omega | simp
  have hEn : s.coreEnabled.get cid = true := by
    have h1 := congrArg (fun v : Vec4 Bool => v.get cid) hm.2.2.2.2.2.2.2.2.1
    rw [hm.2.2.1.1 cid, ← hIso012.2.1 cid hc3] at h1
    rcases hC012 with rfl | rfl | rfl <;> exact h1.trans (by decide)
  have hImLd : TargetImemsLoaded .x25519_3bio s.shared.imems := by
    rw [targetImemsLoaded_x25519_3bio_iff]
    have h1 := (targetImemsLoaded_x25519_3bio_iff _).mp hm.2.2.2.2.2.2.2.2.2.1
    exact ⟨hIso012.2.2.1 0 (by decide) ▸ h1.1, hIso012.2.2.1 1 (by decide) ▸ h1.2.1,
      hIso012.2.2.1 2 (by decide) ▸ h1.2.2⟩
  have hWrap : ∀ (cid3 : Fin 3) (ci : CoreImg) (allowSet allowClr : Bool) (evSetPc : Nat),
      cid.val = cid3.val →
        ((cid3 = 0 → ci = c0Img) ∧ (cid3 = 1 → ci = c1Img) ∧ (cid3 = 2 → ci = c2Img)) →
      ci.textBytes + 2 ≤ 0x1000 → ∀ (hp : progOf cid3 p0 p1 p2 < (tagOf cid3).length),
      checkPcMemAndEv ci allowSet allowClr evSetPc
        ((pcOf cid3)[progOf cid3 p0 p1 p2]'(pcOf_len cid3 ▸ hp)) = true →
      (∀ clk : BitVec 30, (s.cores.get cid).pc =
        (pcOf cid3)[progOf cid3 p0 p1 p2]'(pcOf_len cid3 ▸ hp) ∧
        ∃ (ev : CommEvent) (c' : BioCoreState) (im' : Imem),
          EventMatchesSpec xSk
            (x25519KahnRun3.stream inp bio0 (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
            (xClk1 cid3 (progOf cid3 p0 p1 p2) clk clk1))
              (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
            (xClk1 cid3 (progOf cid3 p0 p1 p2) clk clk1) cid3 (progOf cid3 p0 p1 p2)
            ((pcOf cid3)[progOf cid3 p0 p1 p2]'(pcOf_len cid3 ▸ hp))
              ((tagOf cid3)[progOf cid3 p0 p1 p2]'hp) ((s.cores.get cid).pc, ev) ∧
          StepMatchesComm ci cid (s.cores.get cid) (s.shared.imems.get cid) c' im' ev ∧
          (xEn p0 p1 p2 ((tagOf cid3)[progOf cid3 p0 p1 p2]'hp) →
            (cid3 = 0 → Core0At x25519KahnRun3 inp bio0 (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
              (xClk1 cid3 (progOf cid3 p0 p1 p2) clk clk1) (p0 + 1) c' im') ∧
            (cid3 = 1 → Core1At x25519KahnRun3 inp bio0 (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
              (p1 + 1) c' im') ∧
            (cid3 = 2 → Core2At x25519KahnRun3 inp bio0 (xClk0 cid3 (progOf cid3 p0 p1 p2) clk clk0)
              (p2 + 1) c' im'))) →
      (s.cores.get cid).pc = (x25519SpecObs cid p0 p1 p2).pc ∧ Dma012StepConfined cid s ∧
      NoQuantumAccess cid (s.cores.get cid) s.shared ∧
      ∀ clk : BitVec 30, bioBdmaObs cid s clk = x25519SpecObs cid p0 p1 p2 ∧
        let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
        ∃ clk0' clk1',
          xKM inp bio0 clk0' clk1' q0 q1 q2 (isolate012 (stepSystem s (.coreStep cid clk)).1) := by
    intro cid3 ci allowSet allowClr evSetPc hCidVal hCi hTB2 hp hPcOk hStepOf
    have hPcVal := (hStepOf 0#30).1
    have hObsPm : (x25519SpecObs cid p0 p1 p2).pc =
      (pcOf cid3)[progOf cid3 p0 p1 p2]'(pcOf_len cid3 ▸ hp) ∧
        (x25519SpecObs cid p0 p1 p2).memAddr? = none := by
      rcases fin3_cases cid3 with rfl | rfl | rfl <;> (
        simp only [tagOf_0, tagOf_1, tagOf_2, pcOf_0, pcOf_1, pcOf_2, progOf_0, progOf_1,
          progOf_2] at hp ⊢
        unfold x25519SpecObs
        rw [hCidVal]
        simp [hp])
    refine ⟨hPcVal.trans hObsPm.1.symm, fun s' clk h012 => ?_,
      (hStepOf 0#30).2.choose_spec.choose_spec.choose_spec.2.1.2.2.2.2.1 s.shared rfl, fun clk =>
        ?_⟩
    · obtain ⟨_, ev, c', im', hEvM, hSt, hNextAt⟩ := hStepOf clk
      have h := activeStep_perClk cid3 hm hc3 hEn hImLd hCidVal hCi hTB2 hp hPcOk hPcVal hEvM hSt
        hNextAt h012
      exact ⟨h.1, h.2.1, by rw [h.2.2.1, hObsPm.2], h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    · obtain ⟨_, ev, c', im', hEvM, hSt, hNextAt⟩ := hStepOf clk
      have h := activeStep_perClk cid3 hm hc3 hEn hImLd hCidVal hCi hTB2 hp hPcOk hPcVal hEvM hSt
        hNextAt (.refl s)
      exact ⟨h.2.2.1, h.2.2.2.2.2.2.2.2 rfl⟩
  have hIdleWrap : ∀ (pcExp : W32) (stExp : StepStatus),
      (s.cores.get cid).pc = pcExp →
      x25519SpecObs cid p0 p1 p2 = { pc := pcExp, memAddr? := none, status := stExp } →
      x25519NextProg cid p0 p1 p2 = (p0, p1, p2) →
      NoQuantumAccess cid (s.cores.get cid) s.shared →
      (∀ sh clk, sh.imems.get cid = s.shared.imems.get cid →
        stepCore cid (s.cores.get cid) sh { quantum := false, clkCount := clk } =
          (s.cores.get cid, sh, stExp)) →
      (∀ sh clk, sh.imems.get cid = s.shared.imems.get cid →
        (bioStepMemAddr? cid (s.cores.get cid) sh { quantum := false, clkCount :=
          clk }).bind (bdmaBusAddr? sh.filter) = none) →
      (s.cores.get cid).pc = (x25519SpecObs cid p0 p1 p2).pc ∧ Dma012StepConfined cid s ∧
      NoQuantumAccess cid (s.cores.get cid) s.shared ∧
      ∀ clk : BitVec 30, bioBdmaObs cid s clk = x25519SpecObs cid p0 p1 p2 ∧
        let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
        ∃ clk0' clk1',
          xKM inp bio0 clk0' clk1' q0 q1 q2 (isolate012 (stepSystem s (.coreStep cid clk)).1) :=
    fun pcExp stExp hpc hObs hProg hNq hSt hMem =>
      ⟨by rw [hpc, hObs], fun s' clk h012 =>
        let hIm' := (h012.2.2.1 cid hc3).symm
        let hCore := activeStep_goal_of_step (obs := x25519SpecObs cid p0 p1 p2) hc3 h012 hEn
          (hSt s.shared clk rfl) (hSt s'.shared clk hIm') (hMem s.shared clk rfl)
            (hMem s'.shared clk hIm')
          (by rw [hpc,
            hObs]) h012.2.2.1 h012.2.2.2.1 h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl
        ⟨hCore.1, hCore.2.1, by rw [hCore.2.2.1, hObs], hCore.2.2.2.1, hCore.2.2.2.2.1,
          hCore.2.2.2.2.2.1,
          hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2⟩,
       hNq, fun clk => by
        have hEq : (stepSystem s (.coreStep cid clk)).1 = s := by
          unfold stepSystem
          simp only [hEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSt s.shared clk rfl]
          cases s
          simp [vec4_set_get_same]
        rw [hEq, hProg, hObs]
        exact ⟨by simp [bioBdmaObs, bioCoreObs, hEn, hSt s.shared clk rfl, hMem s.shared clk rfl,
          hpc], clk0, clk1, hm⟩⟩
  refine ⟨hEn, ?_⟩
  rcases hC012 with rfl | rfl | rfl
  · by_cases hp : p0 < xSk.tags0.length
    · refine hWrap 0 c0Img true true 0x0b70 rfl ⟨fun _ => rfl, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
        (by decide) hp (c0Pcs_elem_ok _) fun clk => ?_
      have hInfo := (core0At_stepSpec x25519KahnRun3_lastPc hm.2.2.2.2.1 hBnd.1).2 hp clk
      rw [← hIso012.1 0 (by decide), ← hIso012.2.2.1 0 (by decide)] at hInfo
      obtain ⟨hpc, ev, c0', im0', hEvM, hSt, hNext⟩ := hInfo
      exact ⟨hpc, ev, c0', im0', by simpa [xClk0, xClk1] using hEvM, hSt,
        fun _ => ⟨fun _ => by simpa [xClk0, xClk1] using hNext, fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩⟩
    · obtain ⟨htr, hpc⟩ := (core0At_stepSpec x25519KahnRun3_lastPc hm.2.2.2.2.1 hBnd.1).1 (by
        have := hBnd.1
        dsimp only [xSk] at hp this
        omega)
      rw [← hIso012.1 0 (by decide)] at htr hpc
      exact hIdleWrap 0x0ef8#32 (.blocked .trapped) hpc (by simp [x25519SpecObs,
        hp]) (by simp [x25519NextProg, hp])
        (noQuantumAccess_of_trapped 0 _ _ htr) (fun _ _ _ => by simp [stepCore, htr]) (fun _ _ _ =>
          by simp [bioStepMemAddr?, htr])
  · by_cases hp : p1 < xSk.tags1.length
    · refine hWrap 1 c1Img false false 0 rfl ⟨fun h => absurd h (by decide), fun _ => rfl, fun h =>
        absurd h (by decide)⟩
        (by decide) hp (c1Pcs_elem_ok _) fun clk => ?_
      have hInfo := (workerAt_stepSpec xSk.hLen1 hm.2.2.2.2.2.1).2 hp clk1
      rw [← hIso012.1 1 (by decide), ← hIso012.2.2.1 1 (by decide)] at hInfo
      obtain ⟨hpc, ev, c1', im1', hEvM, hSt, hNext⟩ := hInfo
      exact ⟨hpc, ev, c1', im1', by simpa [xClk0, xClk1] using hEvM, hSt,
        fun _ => ⟨fun h => absurd h (by decide), fun _ => hNext, fun h => absurd h (by decide)⟩⟩
    · obtain ⟨hPk, hpc⟩ := (workerAt_stepSpec xSk.hLen1 hm.2.2.2.2.2.1).1 (by
        have := hBnd.2.1
        simp only [xSk] at hp this ⊢
        omega)
      rw [← hIso012.1 1 (by decide), ← hIso012.2.2.1 1 (by decide)] at hPk
      rw [← hIso012.1 1 (by decide)] at hpc
      have hL1 := ((targetImemsLoaded_x25519_3bio_iff _).mp hImLd).2.1
      exact hIdleWrap 0x0f58#32 .stepped hpc (by simp [x25519SpecObs, hp]) (by simp [x25519NextProg,
        hp])
        (hPk.2.2 s.shared 0#30 rfl).1 (fun sh clk him => (hPk.2.2 sh clk him).2)
        (fun sh clk him => by simp [c1Park_memAddr_none (him.symm ▸ hL1) hpc])
  · by_cases hp : p2 < xSk.tags2.length
    · refine hWrap 2 c2Img true false 0x0c12 rfl ⟨fun h => absurd h (by decide), fun h =>
        absurd h (by decide), fun _ => rfl⟩
        (by decide) hp (c2Pcs_elem_ok _) fun clk => ?_
      have hInfo := (workerAt_stepSpec xSk.hLen2 hm.2.2.2.2.2.2.1).2 hp clk1
      rw [← hIso012.1 2 (by decide), ← hIso012.2.2.1 2 (by decide)] at hInfo
      obtain ⟨hpc, ev, c2', im2', hEvM, hSt, hNext⟩ := hInfo
      exact ⟨hpc, ev, c2', im2', by simpa [xClk0, xClk1] using hEvM, hSt,
        fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hNext⟩⟩
    · obtain ⟨hPk, hpc⟩ := (workerAt_stepSpec xSk.hLen2 hm.2.2.2.2.2.2.1).1 (by
        have := hBnd.2.2
        simp only [xSk] at hp this ⊢
        omega)
      rw [← hIso012.1 2 (by decide), ← hIso012.2.2.1 2 (by decide)] at hPk
      rw [← hIso012.1 2 (by decide)] at hpc
      have hL2 := ((targetImemsLoaded_x25519_3bio_iff _).mp hImLd).2.2
      exact hIdleWrap 0x0e24#32 .stepped hpc (by simp [x25519SpecObs, hp]) (by simp [x25519NextProg,
        hp])
        (hPk.2.2 s.shared 0#30 rfl).1 (fun sh clk him => (hPk.2.2 sh clk him).2)
        (fun sh clk him => by simp [c2Park_memAddr_none (him.symm ▸ hL2) hpc])

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
