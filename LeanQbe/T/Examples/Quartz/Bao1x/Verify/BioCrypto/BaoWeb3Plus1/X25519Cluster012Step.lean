/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012Spec

/-!
# Per-Step Kahn Confinement & Constant-Time Helper (`BaoWeb3Plus1.X25519Cluster012Step`)

Private-helper module proving `kahnMatches_coreStep_full` for `x25519_3core_c{0,1,2}`:
every active or parked Cluster `012` step is `Dma012StepConfined` (zero external BDMA bus traffic,
exact secret-independent `x25519SpecObs`, exact secret-independent next progress triple
`x25519NextProg`), `NoQuantumAccess`, and preserves `KahnMatches x25519KahnRun3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

@[expose] public section

private theorem cntStep_of_cid3 {cid3 : Fin 3} {p0 p1 p2 p : Nat} {tags : List CommTag}
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with
      | 0 => x25519KahnRun3.sk.tags0
      | 1 => x25519KahnRun3.sk.tags1
      | _ => x25519KahnRun3.sk.tags2)
    (hp : p < tags.length) (x t : CommTag) (ht : tags[p]'hp = t) :
    let q0 := if cid3 = 0 then p0 + 1 else p0
    let q1 := if cid3 = 1 then p1 + 1 else p1
    let q2 := if cid3 = 2 then p2 + 1 else p2
    (x25519KahnRun3.sk.tags0.take q0).count x +
    (x25519KahnRun3.sk.tags1.take q1).count x +
    (x25519KahnRun3.sk.tags2.take q2).count x =
    (x25519KahnRun3.sk.tags0.take p0).count x +
    (x25519KahnRun3.sk.tags1.take p1).count x +
    (x25519KahnRun3.sk.tags2.take p2).count x + if t == x then 1 else 0 := by
  have hSucc : ∀ (ts : List CommTag) (k : Nat) (hk : k < ts.length),
      (ts.take (k + 1)).count x = (ts.take k).count x + if ts[k]'hk == x then 1 else 0 := by
    intro ts k hk
    rw [List.take_succ_eq_append_getElem hk, List.count_append, List.count_singleton]
  have hCid3 : cid3 = 0 ∨ cid3 = 1 ∨ cid3 = 2 := by
    rcases cid3 with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp
  rcases hCid3 with rfl | rfl | rfl <;> (
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
    subst hpEq
    subst hTags
    have hs := hSucc _ _ hp
    rw [ht] at hs
    simp only [↓reduceIte, show ¬((0 : Fin 3) = 1) by decide,
      show ¬((0 : Fin 3) = 2) by decide, show ¬((1 : Fin 3) = 0) by decide,
      show ¬((1 : Fin 3) = 2) by decide, show ¬((2 : Fin 3) = 0) by decide,
      show ¬((2 : Fin 3) = 1) by decide, hs]
    omega)

private theorem evBits_same_of_noEv {cid3 : Fin 3} {p0 p1 p2 p : Nat} {tags : List CommTag}
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with
      | 0 => x25519KahnRun3.sk.tags0
      | 1 => x25519KahnRun3.sk.tags1
      | _ => x25519KahnRun3.sk.tags2)
    (hp : p < tags.length) (t : CommTag) (ht : tags[p]'hp = t)
    (hno : ∀ b, t ≠ .setEv b ∧ t ≠ .clrEv b) :
    x25519KahnRun3.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
      (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      x25519KahnRun3.sk.evBits p0 p1 p2 := by
  unfold StaticKahn3.evBits StaticKahn3.evBitOn countSetEv countClrEv
  congr 1 <;> (
    rw [cntStep_of_cid3 hpEq hTags hp (.setEv _) t ht,
        cntStep_of_cid3 hpEq hTags hp (.clrEv _) t ht]
    simp [beq_false_of_ne (hno _).1, beq_false_of_ne (hno _).2])

private theorem fifos_same_of_noFifo {cid3 : Fin 3} {p0 p1 p2 p : Nat} {tags : List CommTag}
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with
      | 0 => x25519KahnRun3.sk.tags0
      | 1 => x25519KahnRun3.sk.tags1
      | _ => x25519KahnRun3.sk.tags2)
    (hp : p < tags.length) (t : CommTag) (ht : tags[p]'hp = t)
    (hno : ∀ f, t ≠ .push f ∧ t ≠ .pop f)
    {s : BioSystem} {st : FifoId → Nat → W32}
    (hFifosS : ∀ f : FifoId, (s.shared.fifos.get f).entries =
      streamSlice (st f) (x25519KahnRun3.sk.totPop f p0 p1 p2)
        (x25519KahnRun3.sk.totPush f p0 p1 p2)) :
    ∀ f : FifoId, (s.shared.fifos.get f).entries =
      streamSlice (st f)
        (x25519KahnRun3.sk.totPop f (if cid3 = 0 then p0 + 1 else p0)
          (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2))
        (x25519KahnRun3.sk.totPush f (if cid3 = 0 then p0 + 1 else p0)
          (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2)) := by
  intro f
  rw [hFifosS f]
  have hP := cntStep_of_cid3 hpEq hTags hp (.push f) t ht
  have hR := cntStep_of_cid3 hpEq hTags hp (.pop f) t ht
  simp only [beq_false_of_ne (hno f).1, beq_false_of_ne (hno f).2, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero] at hP hR
  unfold StaticKahn3.totPop StaticKahn3.totPush countPop countPush
  congr 1
  · omega
  · omega

private theorem activeStep_goal_of_step {s s' : BioSystem} {cid : CoreId} {clk : BitVec 30}
    {cNew : BioCoreState} {sh1 sh2 : BioSharedState} {st : StepStatus} {obs : BioObsEvent}
    (hc3 : cid ≠ 3) (h012 : DmaStateEq012 s s')
    (hEn : s.coreEnabled.get cid = true)
    (h1 : stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk } =
      (cNew, sh1, st))
    (h2 : stepCore cid (s.cores.get cid) s'.shared { quantum := false, clkCount := clk } =
      (cNew, sh2, st))
    (hMem1 : (bioStepMemAddr? cid (s.cores.get cid) s.shared
      { quantum := false, clkCount := clk }).bind (bdmaBusAddr? s.shared.filter) = none)
    (hMem2 : (bioStepMemAddr? cid (s.cores.get cid) s'.shared
      { quantum := false, clkCount := clk }).bind (bdmaBusAddr? s'.shared.filter) = none)
    (hObs : obs = { pc := (s.cores.get cid).pc, memAddr? := none, status := st })
    (hIm012 : ∀ o, o ≠ 3 → sh1.imems.get o = sh2.imems.get o)
    (hFif : sh1.fifos = sh2.fifos) (hEb : sh1.eventBits = sh2.eventBits)
    (hFe : sh1.fifoEvents = sh2.fifoEvents)
    (hIm3 : sh2.imems.get 3 = s'.shared.imems.get 3)
    (hExt : sh2.extMem = s'.shared.extMem) (hFlt : sh2.filter = s'.shared.filter)
    (hGpio : sh2.gpio = s'.shared.gpio) (hIrq : sh2.irqCfg = s'.shared.irqCfg) :
    let r₁ := stepSystem s (.coreStep cid clk)
    let r₂ := stepSystem s' (.coreStep cid clk)
    r₁.2 = r₂.2 ∧ bioBdmaObs cid s clk = bioBdmaObs cid s' clk ∧
    bioBdmaObs cid s clk = obs ∧
    DmaStateEq012 r₁.1 r₂.1 ∧ DmaStateEq3 s' r₂.1 ∧
    r₂.1.quantumEpoch = s'.quantumEpoch ∧ r₂.1.shared.gpio = s'.shared.gpio ∧
    r₂.1.shared.irqCfg = s'.shared.irqCfg := by
  have hEn' : s'.coreEnabled.get cid = true := (h012.2.1 cid hc3).symm.trans hEn
  have hC' : s'.cores.get cid = s.cores.get cid := (h012.1 cid hc3).symm
  have hS1 : stepSystem s (.coreStep cid clk) =
      ({ s with cores := s.cores.set cid cNew, shared := sh1 }, some st) := by
    simp [stepSystem, hEn, h1]
  have hS2 : stepSystem s' (.coreStep cid clk) =
      ({ s' with cores := s'.cores.set cid cNew, shared := sh2 }, some st) := by
    simp [stepSystem, hEn', hC', h2]
  have hO1 : bioBdmaObs cid s clk =
      { pc := (s.cores.get cid).pc, memAddr? := none, status := st } := by
    simp [bioBdmaObs, bioCoreObs, hEn, h1, hMem1]
  have hO2 : bioBdmaObs cid s' clk =
      { pc := (s.cores.get cid).pc, memAddr? := none, status := st } := by
    simp [bioBdmaObs, bioCoreObs, hEn', hC', h2, hMem2]
  rw [hS1, hS2, hO1, hO2]
  refine ⟨rfl, rfl, hObs.symm, ⟨fun o ho => ?_, h012.2.1, hIm012, hFif, hEb, hFe⟩,
    ⟨(Vec4.get_set_of_ne _ hc3 _).symm, rfl, hIm3.symm, hExt.symm, hFlt.symm⟩,
    rfl, hGpio, hIrq⟩
  by_cases hoc : o = cid
  · subst hoc
    simp [Vec4.get_set_same]
  · simp [Vec4.get_set_of_ne _ (Ne.symm hoc), h012.1 o ho]

private theorem fifos_after_push {p0 p1 p2 p : Nat} {cid3 : Fin 3}
    {tags : List CommTag} {f' : FifoId} {val : W32}
    {fifos : Vec4 BioFifo} {strm : FifoId → Nat → W32}
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with
      | 0 => x25519KahnRun3.sk.tags0
      | 1 => x25519KahnRun3.sk.tags1
      | _ => x25519KahnRun3.sk.tags2)
    (hp : p < tags.length) (ht : tags[p]'hp = .push f')
    (hWr : (fifos.get f').writable = true)
    (hFb : x25519KahnRun3.sk.totPop f' p0 p1 p2 ≤ x25519KahnRun3.sk.totPush f' p0 p1 p2)
    (hvEq : val = strm f' (x25519KahnRun3.sk.totPush f' p0 p1 p2))
    (hFifosS : ∀ f : FifoId, (fifos.get f).entries =
      streamSlice (strm f)
        (x25519KahnRun3.sk.totPop f p0 p1 p2) (x25519KahnRun3.sk.totPush f p0 p1 p2)) :
    let q0 := if cid3 = 0 then p0 + 1 else p0
    let q1 := if cid3 = 1 then p1 + 1 else p1
    let q2 := if cid3 = 2 then p2 + 1 else p2
    ∀ f : FifoId, ((fifos.set f' ((fifos.get f').push val)).get f).entries =
      streamSlice (strm f)
        (x25519KahnRun3.sk.totPop f q0 q1 q2) (x25519KahnRun3.sk.totPush f q0 q1 q2) := by
  intro q0 q1 q2 f
  have hP := cntStep_of_cid3 hpEq hTags hp (.push f) (.push f') ht
  have hR := cntStep_of_cid3 hpEq hTags hp (.pop f) (.push f') ht
  dsimp only at hP hR
  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hR
  unfold StaticKahn3.totPush StaticKahn3.totPop countPush countPop
  by_cases hf : f = f'
  · subst hf
    simp only [Vec4.get_set_same, BioFifo.push, hWr, ↓reduceIte]
    simp only [beq_self_eq_true, ↓reduceIte] at hP
    rw [hFifosS f, hvEq]
    have hPushEq : x25519InitFifoLen f +
        (x25519KahnRun3.sk.tags0.take q0).count (.push f) +
        (x25519KahnRun3.sk.tags1.take q1).count (.push f) +
        (x25519KahnRun3.sk.tags2.take q2).count (.push f) =
        x25519KahnRun3.sk.totPush f p0 p1 p2 + 1 := by
      unfold StaticKahn3.totPush countPush
      dsimp only [q0, q1, q2]
      omega
    dsimp only [q0, q1, q2] at hR hPushEq
    rw [hR, hPushEq]
    exact streamSlice_push _ hFb
  · simp only [Vec4.get_set_of_ne _ (Ne.symm hf)]
    simp only [show (CommTag.push f' == .push f) = false by simp [Ne.symm hf],
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hP
    rw [hFifosS f]
    unfold StaticKahn3.totPush StaticKahn3.totPop countPush countPop
    dsimp only [q0, q1, q2]
    congr 1 <;> omega

private theorem fifos_after_pop {p0 p1 p2 p : Nat} {cid3 : Fin 3}
    {tags : List CommTag} {f' : FifoId} {val : W32}
    {fifos : Vec4 BioFifo} {strm : FifoId → Nat → W32}
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with
      | 0 => x25519KahnRun3.sk.tags0
      | 1 => x25519KahnRun3.sk.tags1
      | _ => x25519KahnRun3.sk.tags2)
    (hp : p < tags.length) (ht : tags[p]'hp = .pop f')
    (hEnt : (fifos.get f').entries =
      val :: streamSlice (strm f')
        (x25519KahnRun3.sk.totPop f' p0 p1 p2 + 1) (x25519KahnRun3.sk.totPush f' p0 p1 p2))
    (hFifosS : ∀ f : FifoId, (fifos.get f).entries =
      streamSlice (strm f)
        (x25519KahnRun3.sk.totPop f p0 p1 p2) (x25519KahnRun3.sk.totPush f p0 p1 p2)) :
    let q0 := if cid3 = 0 then p0 + 1 else p0
    let q1 := if cid3 = 1 then p1 + 1 else p1
    let q2 := if cid3 = 2 then p2 + 1 else p2
    ∀ f : FifoId, ((fifos.set f' ((fifos.get f').pop.2)).get f).entries =
      streamSlice (strm f)
        (x25519KahnRun3.sk.totPop f q0 q1 q2) (x25519KahnRun3.sk.totPush f q0 q1 q2) := by
  intro q0 q1 q2 f
  have hP := cntStep_of_cid3 hpEq hTags hp (.push f) (.pop f') ht
  have hR := cntStep_of_cid3 hpEq hTags hp (.pop f) (.pop f') ht
  dsimp only at hP hR
  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hP
  unfold StaticKahn3.totPush StaticKahn3.totPop countPush countPop
  by_cases hf : f = f'
  · subst hf
    simp only [Vec4.get_set_same, BioFifo.pop, hEnt]
    simp only [beq_self_eq_true, ↓reduceIte] at hR
    have hPushEq : x25519InitFifoLen f +
        (x25519KahnRun3.sk.tags0.take q0).count (.push f) +
        (x25519KahnRun3.sk.tags1.take q1).count (.push f) +
        (x25519KahnRun3.sk.tags2.take q2).count (.push f) =
        x25519KahnRun3.sk.totPush f p0 p1 p2 := by
      unfold StaticKahn3.totPush countPush
      dsimp only [q0, q1, q2]
      omega
    dsimp only [q0, q1, q2] at hPushEq
    rw [hPushEq, hR]
    rfl
  · simp only [Vec4.get_set_of_ne _ (Ne.symm hf)]
    simp only [show (CommTag.pop f' == .pop f) = false by simp [Ne.symm hf],
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hR
    rw [hFifosS f]
    unfold StaticKahn3.totPush StaticKahn3.totPop countPush countPop
    dsimp only [q0, q1, q2]
    congr 1 <;> omega

private theorem evBits_after_setClr {p0 p1 p2 p : Nat} {cid3 b : Fin 3}
    {tags : List CommTag} (isSet : Bool)
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with
      | 0 => x25519KahnRun3.sk.tags0
      | 1 => x25519KahnRun3.sk.tags1
      | _ => x25519KahnRun3.sk.tags2)
    (hp : p < tags.length)
    (ht : tags[p]'hp = if isSet then .setEv b else .clrEv b)
    (hBal : countSetEv x25519KahnRun3.sk.tags0 b p0 +
        countSetEv x25519KahnRun3.sk.tags1 b p1 + countSetEv x25519KahnRun3.sk.tags2 b p2 =
        countClrEv x25519KahnRun3.sk.tags0 b p0 +
        countClrEv x25519KahnRun3.sk.tags1 b p1 + countClrEv x25519KahnRun3.sk.tags2 b p2 +
        if isSet then 0 else 1) :
    let q0 := if cid3 = 0 then p0 + 1 else p0
    let q1 := if cid3 = 1 then p1 + 1 else p1
    let q2 := if cid3 = 2 then p2 + 1 else p2
    (if isSet then x25519KahnRun3.sk.evBits p0 p1 p2 ||| bitMask24 b
     else x25519KahnRun3.sk.evBits p0 p1 p2 &&& ~~~bitMask24 b) =
      x25519KahnRun3.sk.evBits q0 q1 q2 := by
  intro q0 q1 q2
  have hb012 : b = 0 ∨ b = 1 ∨ b = 2 := by
    rcases b with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp
  have hOn (b' : Fin 3) : x25519KahnRun3.sk.evBitOn b' q0 q1 q2 =
      if b' = b then isSet else x25519KahnRun3.sk.evBitOn b' p0 p1 p2 := by
    unfold StaticKahn3.evBitOn countSetEv countClrEv
    dsimp only [q0, q1, q2]
    cases isSet
    · simp only [Bool.false_eq_true, ↓reduceIte] at ht hBal
      rw [cntStep_of_cid3 hpEq hTags hp (.setEv b') (.clrEv b) ht,
          cntStep_of_cid3 hpEq hTags hp (.clrEv b') (.clrEv b) ht]
      by_cases hbb : b' = b
      · subst hbb
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero]
        unfold countSetEv countClrEv at hBal
        simp [hBal]
      · simp only [beq_iff_eq, CommTag.clrEv.injEq, Ne.symm hbb, reduceCtorEq,
          ↓reduceIte, Nat.add_zero, hbb]
    · simp only [↓reduceIte, Nat.add_zero] at ht hBal
      rw [cntStep_of_cid3 hpEq hTags hp (.setEv b') (.setEv b) ht,
          cntStep_of_cid3 hpEq hTags hp (.clrEv b') (.setEv b) ht]
      by_cases hbb : b' = b
      · subst hbb
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero]
        unfold countSetEv countClrEv at hBal
        simp [hBal]
      · simp only [beq_iff_eq, CommTag.setEv.injEq, Ne.symm hbb, reduceCtorEq,
          ↓reduceIte, Nat.add_zero, hbb]
  unfold StaticKahn3.evBits
  dsimp only [q0, q1, q2] at hOn ⊢
  cases isSet
  · rw [ite_eq_right Bool.false_ne_true, packEvBits_clr]
    rcases hb012 with rfl | rfl | rfl <;> simp [hOn 0, hOn 1, hOn 2]
  · rw [ite_eq_left rfl, packEvBits_set]
    rcases hb012 with rfl | rfl | rfl <;> simp [hOn 0, hOn 1, hOn 2]

private theorem fifos_at_clk01 {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 clk : BitVec 30} {p0 p1 p2 p : Nat} {s : BioSystem} {cid3 : Fin 3}
    (hm : KahnMatches x25519KahnRun3 inp bio0 clk0 clk1 p0 p1 p2 (isolate012 s))
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2) :
    let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
    let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
      else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
    ∀ f : FifoId, (s.shared.fifos.get f).entries =
      streamSlice (x25519KahnRun3.stream inp bio0 clk0' clk1' f)
        (x25519KahnRun3.sk.totPop f p0 p1 p2) (x25519KahnRun3.sk.totPush f p0 p1 p2) := by
  intro clk0' clk1' f
  have hS := hm.2.2.2.1
  have hF0 := hm.2.2.2.2.2.2.2.2.2.2.1 f
  rw [← (dmaStateEq012_isolate012 s).2.2.2.1] at hF0
  rw [hF0]
  by_cases h0 : cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0
  · rcases h0 with ⟨rfl, hp0⟩
    simp only [Fin.val_zero] at hpEq
    have hp0Eq : p0 = x25519KahnRun3.sk.idxClk0 := hpEq.symm.trans hp0
    subst hp0Eq
    have hEmp := (x25519KahnRun3.hAtClk0 p1 p2 hS).1 f
    rw [streamSlice_empty _ (Nat.le_of_eq hEmp.symm),
        streamSlice_empty _ (Nat.le_of_eq hEmp.symm)]
  · by_cases h1 : cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1
    · rcases h1 with ⟨rfl, hp1⟩
      simp only [Fin.val_zero] at hpEq
      have hp0Eq : p0 = x25519KahnRun3.sk.idxClk1 := hpEq.symm.trans hp1
      subst hp0Eq
      have hne0 : x25519KahnRun3.sk.idxClk1 ≠ x25519KahnRun3.sk.idxClk0 := by
        have := x25519KahnRun3.sk.hClkLt0
        omega
      simp only [clk0', clk1', hp1, hne0, and_false, and_true, ↓reduceIte]
      exact streamSlice_congr fun i _ hi =>
        x25519KahnRun3.hStreamClk1Indep inp bio0 clk0 clk1 clk f i fun hf => by
          subst hf
          have hBef := x25519KahnRun3.sk.hBeforeClk1 _ p1 p2 hS (Nat.le_refl _)
          dsimp only [StaticKahn3.totPush] at hi
          omega
    · simp only [clk0', clk1', h0, h1, ↓reduceIte]

private theorem activeStep_perClk {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 clk : BitVec 30} {p0 p1 p2 : Nat} {s s' : BioSystem}
    {cid : CoreId} {cid3 : Fin 3} {ci : CoreImg} {allowSet allowClr : Bool} {evSetPc : Nat}
    {p : Nat} {tags : List CommTag} {pcs : List W32}
    {ev : CommEvent} {c' : BioCoreState} {im' : Imem}
    (hm : KahnMatches x25519KahnRun3 inp bio0 clk0 clk1 p0 p1 p2 (isolate012 s))
    (hc3 : cid ≠ 3) (hEn : s.coreEnabled.get cid = true)
    (hImLd : TargetImemsLoaded .x25519_3bio s.shared.imems)
    (hCidVal : cid.val = cid3.val)
    (hCi : (cid3 = 0 → ci = c0Img) ∧ (cid3 = 1 → ci = c1Img) ∧ (cid3 = 2 → ci = c2Img))
    (hTB2 : ci.textBytes + 2 ≤ 0x1000)
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with
      | 0 => x25519KahnRun3.sk.tags0
      | 1 => x25519KahnRun3.sk.tags1
      | _ => x25519KahnRun3.sk.tags2)
    (hPcs : pcs = match cid3.val with
      | 0 => x25519KahnRun3.sk.pcs0
      | 1 => x25519KahnRun3.sk.pcs1
      | _ => x25519KahnRun3.sk.pcs2)
    (hLen : pcs.length = tags.length) (hp : p < tags.length)
    (hPcOk : checkPcMemAndEv ci allowSet allowClr evSetPc (pcs[p]'(hLen ▸ hp)) = true)
    (hPcVal : (s.cores.get cid).pc = pcs[p]'(hLen ▸ hp))
    (hEvM :
      let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
      let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
        else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
      EventMatchesSpec x25519KahnRun3.sk (x25519KahnRun3.stream inp bio0 clk0' clk1')
        clk0' clk1' cid3 p (pcs[p]'(hLen ▸ hp)) (tags[p]'hp) ((s.cores.get cid).pc, ev))
    (hSt : StepMatchesComm ci cid (s.cores.get cid) (s.shared.imems.get cid) c' im' ev)
    (hNextAt :
      let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
      let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
        else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
      kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1 x25519KahnRun3.sk.tags2
        p0 p1 p2 (tags[p]'hp) →
      (cid3 = 0 → Core0At x25519KahnRun3 inp bio0 clk0' clk1' (p0 + 1) c' im') ∧
      (cid3 = 1 → Core1At x25519KahnRun3 inp bio0 clk0' (p1 + 1) c' im') ∧
      (cid3 = 2 → Core2At x25519KahnRun3 inp bio0 clk0' (p2 + 1) c' im'))
    (h012 : DmaStateEq012 s s') :
    let r₁ := stepSystem s (.coreStep cid clk)
    let r₂ := stepSystem s' (.coreStep cid clk)
    r₁.2 = r₂.2 ∧ bioBdmaObs cid s clk = bioBdmaObs cid s' clk ∧
    bioBdmaObs cid s clk = x25519SpecObs cid p0 p1 p2 ∧
    DmaStateEq012 r₁.1 r₂.1 ∧ DmaStateEq3 s' r₂.1 ∧
    r₂.1.quantumEpoch = s'.quantumEpoch ∧ r₂.1.shared.gpio = s'.shared.gpio ∧
    r₂.1.shared.irqCfg = s'.shared.irqCfg ∧
    (s' = s →
      let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
      ∃ clk0' clk1',
        KahnMatches x25519KahnRun3 inp bio0 clk0' clk1' q0 q1 q2 (isolate012 r₁.1)) := by
  have hS := hm.2.2.2.1
  have hIso012 := dmaStateEq012_isolate012 s
  have hCid3 : cid3 = 0 ∨ cid3 = 1 ∨ cid3 = 2 := by
    rcases cid3 with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp
  let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
  let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
    else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
  let q0 := if cid3 = 0 then p0 + 1 else p0
  let q1 := if cid3 = 1 then p1 + 1 else p1
  let q2 := if cid3 = 2 then p2 + 1 else p2
  have hFifosS := fifos_at_clk01 (clk := clk) hm hpEq
  have hAggS : s.shared.aggregatedEvents =
      (x25519KahnRun3.sk.evBits p0 p1 p2).zeroExtend 32 := by
    rw [aggregatedEvents_empty_fe s.shared (hIso012.2.2.2.2.2 ▸ hm.2.2.2.2.2.2.2.2.2.2.2.2.1),
      hIso012.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1]
  have hIm' : s'.shared.imems.get cid = s.shared.imems.get cid := (h012.2.2.1 cid hc3).symm
  have hAgg' : s'.shared.aggregatedEvents = s.shared.aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [h012.2.2.2.1, h012.2.2.2.2.1, h012.2.2.2.2.2]
  have hMem1 : (bioStepMemAddr? cid (s.cores.get cid) s.shared
      { quantum := false, clkCount := clk }).bind (bdmaBusAddr? s.shared.filter) = none :=
    stepMatchesComm_bdmaBusAddr_none hTB2 (hPcVal.symm ▸ hPcOk) rfl hSt
  have hMem2 : (bioStepMemAddr? cid (s.cores.get cid) s'.shared
      { quantum := false, clkCount := clk }).bind (bdmaBusAddr? s'.shared.filter) = none :=
    stepMatchesComm_bdmaBusAddr_none hTB2 (hPcVal.symm ▸ hPcOk) hIm' hSt
  have hNextProg :
      (kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1 x25519KahnRun3.sk.tags2
          p0 p1 p2 (tags[p]'hp) → x25519NextProg cid p0 p1 p2 = (q0, q1, q2)) ∧
      (¬ kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1 x25519KahnRun3.sk.tags2
          p0 p1 p2 (tags[p]'hp) → x25519NextProg cid p0 p1 p2 = (p0, p1, p2)) := by
    rcases hCid3 with rfl | rfl | rfl <;>
      (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
       subst hpEq
       subst hTags
       refine ⟨fun h => by simp [x25519NextProg, hCidVal, hp, h, q0, q1, q2],
         fun h => by simp [x25519NextProg, hCidVal, hp, h]⟩)
  have hSpecObsEq : ∀ (t : CommTag) (ht : tags[p]'hp = t) (st : StepStatus),
      (letI := Classical.propDecidable
       match t with
       | .push f => if kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
           x25519KahnRun3.sk.tags2 p0 p1 p2 (.push f) then .stepped else .blocked (.fifoFull f)
       | .pop f => if kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
           x25519KahnRun3.sk.tags2 p0 p1 p2 (.pop f) then .stepped else .blocked (.fifoEmpty f)
       | .waitEv b => if kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
           x25519KahnRun3.sk.tags2 p0 p1 p2 (.waitEv b) then .stepped else .blocked .event
       | .halt => .trapped
       | _ => .stepped) = st →
      x25519SpecObs cid p0 p1 p2 =
        { pc := (s.cores.get cid).pc, memAddr? := none, status := st } := by
    intro t ht st hstEq
    rcases hCid3 with rfl | rfl | rfl <;> (
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags hPcs
      subst hpEq
      subst hTags
      subst hPcs
      unfold x25519SpecObs
      rw [hCidVal]
      simp only [hp, ↓reduceDIte, ht, hPcVal]
      cases t <;> simp_all)
  have hImEq012 : ∀ (imNew : Imem) (o : CoreId), o ≠ 3 →
      (s.shared.imems.set cid imNew).get o = (s'.shared.imems.set cid imNew).get o :=
    fun imNew o ho => by
      by_cases hoc : o = cid
      · subst hoc
        simp [Vec4.get_set_same]
      · simp [Vec4.get_set_of_ne _ (Ne.symm hoc), h012.2.2.1 o ho]
  have hNoMove : { s with cores := s.cores.set cid (s.cores.get cid) } = s := by
    cases s
    simp [vec4_set_get_same]
  have hPack : ∀ {cNew : BioCoreState} {sh1 sh2 : BioSharedState} {st : StepStatus},
      stepCore cid (s.cores.get cid) s.shared { quantum := false, clkCount := clk } =
        (cNew, sh1, st) →
      stepCore cid (s.cores.get cid) s'.shared { quantum := false, clkCount := clk } =
        (cNew, sh2, st) →
      x25519SpecObs cid p0 p1 p2 =
        { pc := (s.cores.get cid).pc, memAddr? := none, status := st } →
      (∀ o, o ≠ 3 → sh1.imems.get o = sh2.imems.get o) →
      sh1.fifos = sh2.fifos → sh1.eventBits = sh2.eventBits → sh1.fifoEvents = sh2.fifoEvents →
      sh2.imems.get 3 = s'.shared.imems.get 3 → sh2.extMem = s'.shared.extMem →
      sh2.filter = s'.shared.filter → sh2.gpio = s'.shared.gpio → sh2.irqCfg = s'.shared.irqCfg →
      (let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
       ∃ clk0' clk1',
         KahnMatches x25519KahnRun3 inp bio0 clk0' clk1' q0 q1 q2
           (isolate012 { s with cores := s.cores.set cid cNew, shared := sh1 })) →
      let r₁ := stepSystem s (.coreStep cid clk)
      let r₂ := stepSystem s' (.coreStep cid clk)
      r₁.2 = r₂.2 ∧ bioBdmaObs cid s clk = bioBdmaObs cid s' clk ∧
      bioBdmaObs cid s clk = x25519SpecObs cid p0 p1 p2 ∧
      DmaStateEq012 r₁.1 r₂.1 ∧ DmaStateEq3 s' r₂.1 ∧
      r₂.1.quantumEpoch = s'.quantumEpoch ∧ r₂.1.shared.gpio = s'.shared.gpio ∧
      r₂.1.shared.irqCfg = s'.shared.irqCfg ∧
      (s' = s →
        let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
        ∃ clk0' clk1',
          KahnMatches x25519KahnRun3 inp bio0 clk0' clk1' q0 q1 q2 (isolate012 r₁.1)) := by
    intro cNew sh1 sh2 st h1 h2 hObs hIm0 hFif hEb hFe hIm3 hExt hFlt hGpio hIrq hKm
    have hCore := activeStep_goal_of_step hc3 h012 hEn h1 h2 hMem1 hMem2 hObs
      hIm0 hFif hEb hFe hIm3 hExt hFlt hGpio hIrq
    refine ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2.1,
      hCore.2.2.2.2.2.1, hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2, fun _ => ?_⟩
    have hS1 : (stepSystem s (.coreStep cid clk)).1 =
        { s with cores := s.cores.set cid cNew, shared := sh1 } := by
      simp [stepSystem, hEn, h1]
    rw [hS1]
    exact hKm
  have hNoFif (t : CommTag) (ht : tags[p]'hp = t)
      (hNe : ∀ f : FifoId, t ≠ .push f ∧ t ≠ .pop f) :
      ∀ f : FifoId, (s.shared.fifos.get f).entries =
        streamSlice (x25519KahnRun3.stream inp bio0 clk0' clk1' f)
          (x25519KahnRun3.sk.totPop f q0 q1 q2) (x25519KahnRun3.sk.totPush f q0 q1 q2) :=
    fifos_same_of_noFifo hpEq hTags hp t ht hNe hFifosS
  have hNoEv (t : CommTag) (ht : tags[p]'hp = t)
      (hNe : ∀ b : Fin 3, t ≠ .setEv b ∧ t ≠ .clrEv b) :
      s.shared.eventBits = x25519KahnRun3.sk.evBits q0 q1 q2 := by
    rw [hIso012.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1,
      evBits_same_of_noEv hpEq hTags hp t ht hNe]
  have hFeEq : s.shared.fifoEvents = {} :=
    hIso012.2.2.2.2.2 ▸ hm.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMkNext {shNew : BioSharedState}
      (hEnT : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
        x25519KahnRun3.sk.tags2 p0 p1 p2 (tags[p]'hp))
      (hIm'Ld : ci.Loaded im') (hImEq : shNew.imems = s.shared.imems.set cid im')
      (hFif : ∀ f : FifoId, (shNew.fifos.get f).entries =
        streamSlice (x25519KahnRun3.stream inp bio0 clk0' clk1' f)
          (x25519KahnRun3.sk.totPop f q0 q1 q2) (x25519KahnRun3.sk.totPush f q0 q1 q2))
      (hEvB : shNew.eventBits = x25519KahnRun3.sk.evBits q0 q1 q2)
      (hFe : shNew.fifoEvents = {}) :
      let (r0, r1, r2) := x25519NextProg cid p0 p1 p2
      ∃ clk0' clk1',
        KahnMatches x25519KahnRun3 inp bio0 clk0' clk1' r0 r1 r2
          (isolate012 { s with cores := s.cores.set cid c', shared := shNew }) := by
    rw [hNextProg.1 hEnT]
    exact ⟨clk0', clk1', kahnMatches_mkNext hm hImLd hCidVal hCi hpEq hTags hp hEnT
      hIm'Ld (hNextAt hEnT) hImEq hFif hEvB hFe⟩
  rcases hEvM with ⟨_, hEvRel⟩
  cases ht : tags[p]'hp with
  | «local» =>
    rw [ht] at hEvRel
    cases ev <;> try exact hEvRel.elim
    refine hPack (hSt.2.2.2.2.2.2.2 s.shared clk rfl) (hSt.2.2.2.2.2.2.2 s'.shared clk hIm')
      (hSpecObsEq .local ht .stepped rfl) (hImEq012 im') h012.2.2.2.1 h012.2.2.2.2.1
      h012.2.2.2.2.2 (Vec4.get_set_of_ne _ hc3 _) rfl rfl rfl rfl
      (hMkNext (by simp [ht, kahnTagEnabled]) hSt.2.1 rfl
        (hNoFif .local ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩))
        (hNoEv .local ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩)) hFeEq)
  | push fid =>
    rw [ht] at hEvRel
    cases ev with
    | push f' val =>
      rcases hEvRel with ⟨rfl, hvEq⟩
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hPushSt⟩
      have hFb := x25519KahnRun3.sk.hFifoBounds p0 p1 p2 hS f'
      have hLenF : (s.shared.fifos.get f').entries.length =
          x25519KahnRun3.sk.totPush f' p0 p1 p2 - x25519KahnRun3.sk.totPop f' p0 p1 p2 := by
        rw [hFifosS f', streamSlice_length]
      by_cases hEnP : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
          x25519KahnRun3.sk.tags2 p0 p1 p2 (.push f')
      · have hWr : (s.shared.fifos.get f').writable = true := by
          simp only [BioFifo.writable, decide_eq_true_eq, hLenF]
          simp only [kahnTagEnabled] at hEnP
          dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢
          omega
        refine hPack ((hPushSt s.shared clk rfl).2 hWr)
          ((hPushSt s'.shared clk hIm').2 (h012.2.2.2.1 ▸ hWr))
          (hSpecObsEq (.push f') ht .stepped (by simp [hEnP])) h012.2.2.1
          (by rw [h012.2.2.2.1]) h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl ?_
        have hIdxEq : x25519KahnRun3.sk.totPush f' p0 p1 p2 =
            x25519KahnRun3.sk.pushIdx cid3 f' p := by
          have h := x25519KahnRun3.sk.hPushIdx p0 p1 p2 hS cid3 f'
          dsimp only at h
          rcases hCid3 with rfl | rfl | rfl <;>
            (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
             subst hpEq
             subst hTags
             exact h hp ht)
        exact hMkNext (by simpa [ht] using hEnP) hIm'Ld (by rw [vec4_set_get_same])
          (fifos_after_push hpEq hTags hp ht hWr hFb.1 (hvEq.trans (by rw [hIdxEq])) hFifosS)
          (hNoEv (.push f') ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩)) hFeEq
      · have hFull : (s.shared.fifos.get f').writable = false := by
          simp only [BioFifo.writable, decide_eq_false_iff_not, hLenF]
          simp only [kahnTagEnabled] at hEnP
          dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢
          omega
        refine hPack ((hPushSt s.shared clk rfl).1 hFull)
          ((hPushSt s'.shared clk hIm').1 (h012.2.2.2.1 ▸ hFull))
          (hSpecObsEq (.push f') ht (.blocked (.fifoFull f')) (by simp [hEnP])) h012.2.2.1
          h012.2.2.2.1 h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl ?_
        rw [hNextProg.2 (by simpa [ht] using hEnP), hNoMove]
        exact ⟨clk0, clk1, hm⟩
    | _ => exact hEvRel.elim
  | pop fid =>
    rw [ht] at hEvRel
    cases ev with
    | pop f' val =>
      rcases hEvRel with ⟨rfl, hvEq⟩
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hPopSt⟩
      have hFb := x25519KahnRun3.sk.hFifoBounds p0 p1 p2 hS f'
      by_cases hEnP : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
          x25519KahnRun3.sk.tags2 p0 p1 p2 (.pop f')
      · have hIdxEq : x25519KahnRun3.sk.totPop f' p0 p1 p2 =
            x25519KahnRun3.sk.popIdx cid3 f' p := by
          have h := x25519KahnRun3.sk.hPopIdx p0 p1 p2 hS cid3 f'
          dsimp only at h
          rcases hCid3 with rfl | rfl | rfl <;>
            (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
             subst hpEq
             subst hTags
             exact h hp ht)
        have hEnt : (s.shared.fifos.get f').entries =
            val :: streamSlice (x25519KahnRun3.stream inp bio0 clk0' clk1' f')
              (x25519KahnRun3.sk.totPop f' p0 p1 p2 + 1)
              (x25519KahnRun3.sk.totPush f' p0 p1 p2) := by
          rw [hFifosS f', hvEq, ← hIdxEq]
          exact streamSlice_pop _ hEnP
        exact hPack ((hPopSt s.shared clk rfl).2 _ hEnt)
          ((hPopSt s'.shared clk hIm').2 _ (h012.2.2.2.1 ▸ hEnt))
          (hSpecObsEq (.pop f') ht .stepped (by simp [hEnP])) h012.2.2.1
          (by rw [h012.2.2.2.1]) h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl
          (hMkNext (by simpa [ht] using hEnP) hIm'Ld (by rw [vec4_set_get_same])
            (fifos_after_pop hpEq hTags hp ht hEnt hFifosS)
            (hNoEv (.pop f') ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩)) hFeEq)
      · have hEmp : (s.shared.fifos.get f').readable = false := by
          have hLe : x25519KahnRun3.sk.totPush f' p0 p1 p2 ≤
              x25519KahnRun3.sk.totPop f' p0 p1 p2 := by
            simp only [kahnTagEnabled] at hEnP
            dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢
            omega
          simp [BioFifo.readable, hFifosS f', streamSlice_empty _ hLe]
        refine hPack ((hPopSt s.shared clk rfl).1 hEmp)
          ((hPopSt s'.shared clk hIm').1 (h012.2.2.2.1 ▸ hEmp))
          (hSpecObsEq (.pop f') ht (.blocked (.fifoEmpty f')) (by simp [hEnP])) h012.2.2.1
          h012.2.2.2.1 h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl ?_
        rw [hNextProg.2 (by simpa [ht] using hEnP), hNoMove]
        exact ⟨clk0, clk1, hm⟩
    | _ => exact hEvRel.elim
  | setEv b =>
    rw [ht] at hEvRel
    cases ev with
    | setEv m =>
      subst hEvRel
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hSetSt⟩
      have hEq0 : countSetEv x25519KahnRun3.sk.tags0 b p0 +
          countSetEv x25519KahnRun3.sk.tags1 b p1 + countSetEv x25519KahnRun3.sk.tags2 b p2 =
          countClrEv x25519KahnRun3.sk.tags0 b p0 + countClrEv x25519KahnRun3.sk.tags1 b p1 +
          countClrEv x25519KahnRun3.sk.tags2 b p2 + 0 := by
        have h := x25519KahnRun3.sk.hSetEv0 p0 p1 p2 hS cid3 b
        dsimp only at h
        rcases hCid3 with rfl | rfl | rfl <;>
          (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
           subst hpEq
           subst hTags
           exact h hp ht)
      exact hPack (hSetSt s.shared clk rfl) (hSetSt s'.shared clk hIm')
        (hSpecObsEq (.setEv b) ht .stepped rfl) h012.2.2.1 h012.2.2.2.1
        (by rw [h012.2.2.2.2.1]) h012.2.2.2.2.2 rfl rfl rfl rfl rfl
        (hMkNext (by simp [ht, kahnTagEnabled]) hIm'Ld (by rw [vec4_set_get_same])
          (hNoFif (.setEv b) ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩))
          (by
            rw [hIso012.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1]
            exact evBits_after_setClr true hpEq hTags hp ht hEq0) hFeEq)
    | _ => exact hEvRel.elim
  | clrEv b =>
    rw [ht] at hEvRel
    cases ev with
    | clrEv m =>
      subst hEvRel
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hClrSt⟩
      have hEq1 : countSetEv x25519KahnRun3.sk.tags0 b p0 +
          countSetEv x25519KahnRun3.sk.tags1 b p1 + countSetEv x25519KahnRun3.sk.tags2 b p2 =
          countClrEv x25519KahnRun3.sk.tags0 b p0 + countClrEv x25519KahnRun3.sk.tags1 b p1 +
          countClrEv x25519KahnRun3.sk.tags2 b p2 + 1 := by
        have h := x25519KahnRun3.sk.hClrEv1 p0 p1 p2 hS cid3 b
        dsimp only at h
        rcases hCid3 with rfl | rfl | rfl <;>
          (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
           subst hpEq
           subst hTags
           exact h hp ht)
      exact hPack (hClrSt s.shared clk rfl) (hClrSt s'.shared clk hIm')
        (hSpecObsEq (.clrEv b) ht .stepped rfl) h012.2.2.1 h012.2.2.2.1
        (by rw [h012.2.2.2.2.1]) h012.2.2.2.2.2 rfl rfl rfl rfl rfl
        (hMkNext (by simp [ht, kahnTagEnabled]) hIm'Ld (by rw [vec4_set_get_same])
          (hNoFif (.clrEv b) ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩))
          (by
            rw [hIso012.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1]
            exact evBits_after_setClr false hpEq hTags hp ht hEq1) hFeEq)
    | _ => exact hEvRel.elim
  | waitEv b =>
    rw [ht] at hEvRel
    cases ev with
    | waitEv m obs =>
      rcases hEvRel with ⟨rfl, rfl⟩
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, _, hWaitSt⟩
      have hMaskEq := packEvBits_and_mask (x25519KahnRun3.sk.evBitOn 0 p0 p1 p2)
        (x25519KahnRun3.sk.evBitOn 1 p0 p1 p2) (x25519KahnRun3.sk.evBitOn 2 p0 p1 p2) b
      have hb012 : b = 0 ∨ b = 1 ∨ b = 2 := by
        rcases b with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp
      by_cases hEnW : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
          x25519KahnRun3.sk.tags2 p0 p1 p2 (.waitEv b)
      · have hnz : (bitMask32 b &&& s.shared.aggregatedEvents) ≠ 0#32 := by
          rw [hAggS]
          intro hz
          have h1 := beq_iff_eq.mpr hz
          unfold StaticKahn3.evBits at h1
          rw [hMaskEq] at h1
          have hbT : x25519KahnRun3.sk.evBitOn b p0 p1 p2 = true := by
            simpa [StaticKahn3.evBitOn, kahnTagEnabled] using hEnW
          rcases hb012 with rfl | rfl | rfl <;> simp [hbT] at h1
        have hObsW : s.shared.aggregatedEvents =
            (x25519KahnRun3.sk.waitObs cid3 p).zeroExtend 32 := by
          rw [hAggS]
          have hEvEq : x25519KahnRun3.sk.evBits p0 p1 p2 = x25519KahnRun3.sk.waitObs cid3 p := by
            have h := x25519KahnRun3.sk.hWaitObs p0 p1 p2 hS cid3 b
            dsimp only at h
            rcases hCid3 with rfl | rfl | rfl <;>
              (simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
               subst hpEq
               subst hTags
               exact h hp ht hEnW)
          rw [hEvEq]
        exact hPack ((hWaitSt s.shared clk rfl).2 hnz hObsW)
          ((hWaitSt s'.shared clk hIm').2 (hAgg'.symm ▸ hnz) (hAgg'.trans hObsW))
          (hSpecObsEq (.waitEv b) ht .stepped (by simp [hEnW])) h012.2.2.1 h012.2.2.2.1
          h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl
          (hMkNext (by simpa [ht] using hEnW) hIm'Ld (by rw [vec4_set_get_same])
            (hNoFif (.waitEv b) ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩))
            (hNoEv (.waitEv b) ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩)) hFeEq)
      · have hz : (bitMask32 b &&& s.shared.aggregatedEvents) = 0#32 := by
          rw [hAggS]
          apply beq_iff_eq.mp
          unfold StaticKahn3.evBits
          rw [hMaskEq]
          have hbF : x25519KahnRun3.sk.evBitOn b p0 p1 p2 = false := by
            simpa [StaticKahn3.evBitOn, kahnTagEnabled] using hEnW
          rcases hb012 with rfl | rfl | rfl <;> simp [hbF]
        refine hPack ((hWaitSt s.shared clk rfl).1 hz)
          ((hWaitSt s'.shared clk hIm').1 (hAgg'.symm ▸ hz))
          (hSpecObsEq (.waitEv b) ht (.blocked .event) (by simp [hEnW])) h012.2.2.1 h012.2.2.2.1
          h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl ?_
        rw [hNextProg.2 (by simpa [ht] using hEnW), hNoMove]
        exact ⟨clk0, clk1, hm⟩
    | _ => exact hEvRel.elim
  | readClk =>
    rw [ht] at hEvRel
    cases ev with
    | readClk obs =>
      have hIs0 : cid3 = 0 ∧
          (p = x25519KahnRun3.sk.idxClk0 ∨ p = x25519KahnRun3.sk.idxClk1) := by
        rcases hCid3 with rfl | rfl | rfl
        · subst hTags
          exact ⟨rfl, x25519KahnRun3.sk.hNoOtherClk0 p hp ht⟩
        · subst hTags
          exact absurd ht (x25519KahnRun3.sk.hNoClk1 p hp)
        · subst hTags
          exact absurd ht (x25519KahnRun3.sk.hNoClk2 p hp)
      have hObsClk : obs = clk := by
        rw [hEvRel]
        rcases hIs0 with ⟨rfl, h0 | h1⟩
        · simp [h0]
        · have hne : x25519KahnRun3.sk.idxClk1 ≠ x25519KahnRun3.sk.idxClk0 := by
            have := x25519KahnRun3.sk.hClkLt0
            omega
          simp [h1, hne]
      subst hObsClk
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, _, hClkSt⟩
      exact hPack (hClkSt s.shared rfl) (hClkSt s'.shared hIm')
        (hSpecObsEq .readClk ht .stepped rfl) h012.2.2.1 h012.2.2.2.1
        h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl
        (hMkNext (by simp [ht, kahnTagEnabled]) hIm'Ld (by rw [vec4_set_get_same])
          (hNoFif .readClk ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩))
          (hNoEv .readClk ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩)) hFeEq)
    | _ => exact hEvRel.elim
  | halt =>
    rw [ht] at hEvRel
    cases ev with
    | halt =>
      rcases hSt with ⟨_, hIm'Ld, _, _, _, rfl, _, hHaltSt⟩
      exact hPack (hHaltSt s.shared clk rfl) (hHaltSt s'.shared clk hIm')
        (hSpecObsEq .halt ht .trapped rfl) h012.2.2.1 h012.2.2.2.1
        h012.2.2.2.2.1 h012.2.2.2.2.2 rfl rfl rfl rfl rfl
        (hMkNext (by simp [ht, kahnTagEnabled]) hIm'Ld (by rw [vec4_set_get_same])
          (hNoFif .halt ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩))
          (hNoEv .halt ht (fun _ => ⟨CommTag.noConfusion, CommTag.noConfusion⟩)) hFeEq)
    | _ => exact hEvRel.elim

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
  have hBnd := x25519KahnRun3.sk.hBounds p0 p1 p2 hm.2.2.2.1
  have hIso012 := dmaStateEq012_isolate012 s
  have hEn : s.coreEnabled.get cid = true := by
    have h1 := congrArg (fun v : Vec4 Bool => v.get cid) hm.2.2.2.2.2.2.2.2.1
    rw [hm.2.2.1.1 cid, ← hIso012.2.1 cid hc3] at h1
    have hC012 : cid = 0 ∨ cid = 1 ∨ cid = 2 := by
      rcases cid with ⟨_ | _ | _ | _ | _, _⟩
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact absurd rfl hc3
      · omega
    rcases hC012 with rfl | rfl | rfl
    · exact h1.trans (by decide)
    · exact h1.trans (by decide)
    · exact h1.trans (by decide)
  have hImLd : TargetImemsLoaded .x25519_3bio s.shared.imems := by
    rw [targetImemsLoaded_x25519_3bio_iff]
    have h1 := (targetImemsLoaded_x25519_3bio_iff _).mp hm.2.2.2.2.2.2.2.2.2.1
    exact ⟨hIso012.2.2.1 0 (by decide) ▸ h1.1, hIso012.2.2.1 1 (by decide) ▸ h1.2.1,
      hIso012.2.2.1 2 (by decide) ▸ h1.2.2⟩
  have hWrap : ∀ (cid3 : Fin 3) (ci : CoreImg) (allowSet allowClr : Bool) (evSetPc : Nat)
      (hCidVal : cid.val = cid3.val)
      (hCi : (cid3 = 0 → ci = c0Img) ∧ (cid3 = 1 → ci = c1Img) ∧ (cid3 = 2 → ci = c2Img))
      (hTB2 : ci.textBytes + 2 ≤ 0x1000) (p : Nat) (tags : List CommTag) (pcs : List W32)
      (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
      (hTags : tags = match cid3.val with
        | 0 => x25519KahnRun3.sk.tags0
        | 1 => x25519KahnRun3.sk.tags1
        | _ => x25519KahnRun3.sk.tags2)
      (hPcs : pcs = match cid3.val with
        | 0 => x25519KahnRun3.sk.pcs0
        | 1 => x25519KahnRun3.sk.pcs1
        | _ => x25519KahnRun3.sk.pcs2)
      (hLen : pcs.length = tags.length) (hp : p < tags.length)
      (hPcOk : checkPcMemAndEv ci allowSet allowClr evSetPc (pcs[p]'(hLen ▸ hp)) = true)
      (hStepOf : ∀ clk : BitVec 30,
        (s.cores.get cid).pc = pcs[p]'(hLen ▸ hp) ∧
        let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
        let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
          else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
        ∃ (ev : CommEvent) (c' : BioCoreState) (im' : Imem),
          EventMatchesSpec x25519KahnRun3.sk (x25519KahnRun3.stream inp bio0 clk0' clk1')
            clk0' clk1' cid3 p (pcs[p]'(hLen ▸ hp)) (tags[p]'hp) ((s.cores.get cid).pc, ev) ∧
          StepMatchesComm ci cid (s.cores.get cid) (s.shared.imems.get cid) c' im' ev ∧
          (kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1 x25519KahnRun3.sk.tags2
              p0 p1 p2 (tags[p]'hp) →
            (cid3 = 0 → Core0At x25519KahnRun3 inp bio0 clk0' clk1' (p0 + 1) c' im') ∧
            (cid3 = 1 → Core1At x25519KahnRun3 inp bio0 clk0' (p1 + 1) c' im') ∧
            (cid3 = 2 → Core2At x25519KahnRun3 inp bio0 clk0' (p2 + 1) c' im'))),
      (s.cores.get cid).pc = (x25519SpecObs cid p0 p1 p2).pc ∧
      Dma012StepConfined cid s ∧ NoQuantumAccess cid (s.cores.get cid) s.shared ∧
      (∀ clk : BitVec 30,
        bioBdmaObs cid s clk = x25519SpecObs cid p0 p1 p2 ∧
        let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
        ∃ clk0' clk1',
          KahnMatches x25519KahnRun3 inp bio0 clk0' clk1' q0 q1 q2
            (isolate012 (stepSystem s (.coreStep cid clk)).1)) := by
    intro cid3 ci allowSet allowClr evSetPc hCidVal hCi hTB2 p tags pcs hpEq hTags hPcs hLen hp
      hPcOk hStepOf
    have hCid3 : cid3 = 0 ∨ cid3 = 1 ∨ cid3 = 2 := by
      rcases cid3 with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp
    have hPcVal : (s.cores.get cid).pc = pcs[p]'(hLen ▸ hp) := (hStepOf 0#30).1
    have hObsPm : (x25519SpecObs cid p0 p1 p2).pc = pcs[p]'(hLen ▸ hp) ∧
        (x25519SpecObs cid p0 p1 p2).memAddr? = none := by
      rcases hCid3 with rfl | rfl | rfl <;> (
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags hPcs
        subst hpEq
        subst hTags
        subst hPcs
        unfold x25519SpecObs
        rw [hCidVal]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hp, ↓reduceDIte, and_self])
    refine ⟨hPcVal.trans hObsPm.1.symm, fun s' clk h012 => ?_, ?_, fun clk => ?_⟩
    · obtain ⟨_, ev, c', im', hEvM, hSt, hNextAt⟩ := hStepOf clk
      have h := activeStep_perClk hm hc3 hEn hImLd hCidVal hCi hTB2 hpEq hTags hPcs hLen hp
        hPcOk hPcVal hEvM hSt hNextAt h012
      exact ⟨h.1, h.2.1, by rw [h.2.2.1, hObsPm.2], h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    · obtain ⟨_, _, _, _, _, hSt, _⟩ := hStepOf 0#30
      exact hSt.2.2.2.2.1 s.shared rfl
    · obtain ⟨_, ev, c', im', hEvM, hSt, hNextAt⟩ := hStepOf clk
      have h := activeStep_perClk hm hc3 hEn hImLd hCidVal hCi hTB2 hpEq hTags hPcs hLen hp
        hPcOk hPcVal hEvM hSt hNextAt (.refl s)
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
        (bioStepMemAddr? cid (s.cores.get cid) sh { quantum := false, clkCount := clk }).bind
          (bdmaBusAddr? sh.filter) = none) →
      (s.cores.get cid).pc = (x25519SpecObs cid p0 p1 p2).pc ∧
      Dma012StepConfined cid s ∧ NoQuantumAccess cid (s.cores.get cid) s.shared ∧
      (∀ clk : BitVec 30,
        bioBdmaObs cid s clk = x25519SpecObs cid p0 p1 p2 ∧
        let (q0, q1, q2) := x25519NextProg cid p0 p1 p2
        ∃ clk0' clk1',
          KahnMatches x25519KahnRun3 inp bio0 clk0' clk1' q0 q1 q2
            (isolate012 (stepSystem s (.coreStep cid clk)).1)) := by
    intro pcExp stExp hpc hObs hProg hNq hSt hMem
    refine ⟨by rw [hpc, hObs], fun s' clk h012 => ?_, hNq, fun clk => ?_⟩
    · have hIm' : s'.shared.imems.get cid = s.shared.imems.get cid := (h012.2.2.1 cid hc3).symm
      have hCore := activeStep_goal_of_step (obs := x25519SpecObs cid p0 p1 p2) hc3 h012 hEn
        (hSt s.shared clk rfl) (hSt s'.shared clk hIm') (hMem s.shared clk rfl)
        (hMem s'.shared clk hIm') (by rw [hpc, hObs]) h012.2.2.1 h012.2.2.2.1 h012.2.2.2.2.1
        h012.2.2.2.2.2 rfl rfl rfl rfl rfl
      exact ⟨hCore.1, hCore.2.1, by rw [hCore.2.2.1, hObs], hCore.2.2.2.1, hCore.2.2.2.2.1,
        hCore.2.2.2.2.2.1, hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2⟩
    · have hEq : (stepSystem s (.coreStep cid clk)).1 = s := by
        unfold stepSystem
        simp only [hEn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSt s.shared clk rfl]
        cases s
        simp [vec4_set_get_same]
      rw [hEq, hProg, hObs]
      exact ⟨by simp [bioBdmaObs, bioCoreObs, hEn, hSt s.shared clk rfl, hMem s.shared clk rfl,
        hpc], clk0, clk1, hm⟩
  have hC012 : cid = 0 ∨ cid = 1 ∨ cid = 2 := by
    rcases cid with ⟨_ | _ | _ | _ | _, hn⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact absurd rfl hc3
    · omega
  refine ⟨hEn, ?_⟩
  rcases hC012 with rfl | rfl | rfl
  · by_cases hp : p0 < x25519KahnRun3.sk.tags0.length
    · refine hWrap 0 c0Img true true 0x0b70 rfl
        ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        (by decide) p0 _ _ rfl rfl rfl x25519KahnRun3.sk.hLen0 hp (c0Pcs_elem_ok _) fun clk => ?_
      have hInfo := (core0At_stepSpec x25519KahnRun3_lastPc hm.2.2.2.2.1 hBnd.1).2 hp clk
      rw [← hIso012.1 0 (by decide), ← hIso012.2.2.1 0 (by decide)] at hInfo
      obtain ⟨hpc, ev, c0', im0', hEvM, hSt, hNext⟩ := hInfo
      exact ⟨hpc, ev, c0', im0', by simpa using hEvM, hSt,
        fun _ => ⟨fun _ => by simpa using hNext,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
    · have hpEq : p0 = x25519KahnRun3.sk.tags0.length := by omega
      obtain ⟨htr, hpc⟩ := (core0At_stepSpec x25519KahnRun3_lastPc hm.2.2.2.2.1 hBnd.1).1 hpEq
      rw [← hIso012.1 0 (by decide)] at htr hpc
      exact hIdleWrap 0x0ef8#32 (.blocked .trapped) hpc (by simp [x25519SpecObs, hp])
        (by simp [x25519NextProg, hp]) (noQuantumAccess_of_trapped 0 _ _ htr)
        (fun sh clk _ => by simp [stepCore, htr]) (fun sh clk _ => by simp [bioStepMemAddr?, htr])
  · by_cases hp : p1 < x25519KahnRun3.sk.tags1.length
    · refine hWrap 1 c1Img false false 0 rfl
        ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
        (by decide) p1 _ _ rfl rfl rfl x25519KahnRun3.sk.hLen1 hp (c1Pcs_elem_ok _) fun clk => ?_
      have hInfo := (workerAt_stepSpec x25519KahnRun3.sk.hLen1 hm.2.2.2.2.2.1).2 hp clk1
      rw [← hIso012.1 1 (by decide), ← hIso012.2.2.1 1 (by decide)] at hInfo
      obtain ⟨hpc, ev, c1', im1', hEvM, hSt, hNext⟩ := hInfo
      exact ⟨hpc, ev, c1', im1', by simpa using hEvM, hSt,
        fun _ => ⟨fun h => absurd h (by decide), fun _ => hNext,
          fun h => absurd h (by decide)⟩⟩
    · have hpEq : p1 = x25519KahnRun3.sk.tags1.length := by omega
      obtain ⟨hPk, hpc⟩ := (workerAt_stepSpec x25519KahnRun3.sk.hLen1 hm.2.2.2.2.2.1).1 hpEq
      rw [← hIso012.1 1 (by decide), ← hIso012.2.2.1 1 (by decide)] at hPk
      rw [← hIso012.1 1 (by decide)] at hpc
      have hL1 : c1Img.Loaded (s.shared.imems.get 1) :=
        ((targetImemsLoaded_x25519_3bio_iff _).mp hImLd).2.1
      exact hIdleWrap 0x0f58#32 .stepped hpc (by simp [x25519SpecObs, hp])
        (by simp [x25519NextProg, hp]) (hPk.2.2 s.shared 0#30 rfl).1
        (fun sh clk him => (hPk.2.2 sh clk him).2)
        (fun sh clk him => by simp [c1Park_memAddr_none (him.symm ▸ hL1) hpc])
  · by_cases hp : p2 < x25519KahnRun3.sk.tags2.length
    · refine hWrap 2 c2Img true false 0x0c12 rfl
        ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl⟩
        (by decide) p2 _ _ rfl rfl rfl x25519KahnRun3.sk.hLen2 hp (c2Pcs_elem_ok _) fun clk => ?_
      have hInfo := (workerAt_stepSpec x25519KahnRun3.sk.hLen2 hm.2.2.2.2.2.2.1).2 hp clk1
      rw [← hIso012.1 2 (by decide), ← hIso012.2.2.1 2 (by decide)] at hInfo
      obtain ⟨hpc, ev, c2', im2', hEvM, hSt, hNext⟩ := hInfo
      exact ⟨hpc, ev, c2', im2', by simpa using hEvM, hSt,
        fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => hNext⟩⟩
    · have hpEq : p2 = x25519KahnRun3.sk.tags2.length := by omega
      obtain ⟨hPk, hpc⟩ := (workerAt_stepSpec x25519KahnRun3.sk.hLen2 hm.2.2.2.2.2.2.1).1 hpEq
      rw [← hIso012.1 2 (by decide), ← hIso012.2.2.1 2 (by decide)] at hPk
      rw [← hIso012.1 2 (by decide)] at hpc
      have hL2 : c2Img.Loaded (s.shared.imems.get 2) :=
        ((targetImemsLoaded_x25519_3bio_iff _).mp hImLd).2.2
      exact hIdleWrap 0x0e24#32 .stepped hpc (by simp [x25519SpecObs, hp])
        (by simp [x25519NextProg, hp]) (hPk.2.2 s.shared 0#30 rfl).1
        (fun sh clk him => (hPk.2.2 sh clk him).2)
        (fun sh clk him => by simp [c2Park_memAddr_none (him.symm ▸ hL2) hpc])

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
