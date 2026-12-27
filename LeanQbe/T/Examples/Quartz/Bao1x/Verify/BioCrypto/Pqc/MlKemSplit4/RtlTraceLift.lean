/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.KahnCompose
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core

/-!
# 5-Wave Canonical Execution, Full `(pc, memAccess, status)` CT & `qPicoRv32` RTL Lift
(`BioCrypto.Pqc.MlKemSplit4.RtlTraceLift`)

Completes the full execution & hardware-RTL stack across ALL **24** SHA-256-pinned multi-core
ML-KEM binaries (`k4_row4_{512,768,1024}_c{0..3}` and `k4_split4_{512,768,1024}_c{0..3}`):

1. **Constructive 5-Wave 215-Step Execution & Full `(pc, memAccess, status)` CT:**
   `mlkem4Bio_canonical_exec_and_full_ct` proves that executing `mlkem4BioCanonicalEvs fam clk`
   from ANY two `CryptoBioReadyState`s (with arbitrary secret SRAM payloads & clocks) reaches
   `MlKem4BioAllDone fam lvl` via `BioSystemSteps`, produces **IDENTICAL** full
   `(pc, memAccess, status)` `bioSysObsTrace cid` on all 4 cores `cid ∈ {0, 1, 2, 3}`, and
   satisfies `ImemRam.qImemRam_obs_irrelevant`.
2. **Direct Full-Run `1,202`-FF Fabricated Quartz `qPicoRv32` RTL Lift From Hardware Reset:**
   `mlkem4Bio_qPicoRv32_full_run_from_reset` lifts every core's full `N(fam, cid)`-step session
   directly from active-low hardware reset (`rstInp.resetn = 0#1`) onto `runPicoCoreStream`
   (`qPicoRv32.stepFn`) under arbitrary `BusLive readys` wait states and arbitrary non-quantum
   `envs` via `KrakenKit.coreIoExec_from_reset_to_qPicoRv32`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Constructive 5-Wave Schedule & Full `(pc, memAccess, status)` Multi-Core CT -/

private theorem run_core_wave {fam lvl} (cid : CoreId) (clk : BitVec 30) :
    ∀ (m : Nat) (p : Vec4 Nat) (bio : BioSystem),
      MlKem4BioSysAt fam lvl p bio →
      p.get cid + m ≤ mlkem4BioSessionLen fam cid →
      (∀ j, j < m → ∀ m32, (symStepInfoAt fam lvl cid (p.get cid + j)).1 = .evWait m32 →
        (m32 &&& bio.shared.aggregatedEvents) ≠ 0#32) →
      let evs := List.replicate m (BioEvent.coreStep cid clk)
      let bio' := runTrace bio evs
      MlKem4BioSysAt fam lvl (p.set cid (p.get cid + m)) bio' ∧
      (∀ o : CoreId, bioSysObsTrace o bio evs =
        if o = cid then
          (List.range m).map fun j => (symStepInfoAt fam lvl cid (p.get cid + j)).2
        else
          List.replicate m
            { pc := (bio.cores.get o).pc
              memAccess := bioCoreMemAccess o (bio.cores.get o) bio.shared
              status := none }) := by
  intro m
  induction m with
  | zero =>
    intro p bio h _ _
    have hset : p.set cid (p.get cid) = p := by
      rcases p with ⟨a, b, c, d⟩
      rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl
    refine ⟨by simpa [runTrace, hset] using h, fun o => by split <;> rfl⟩
  | succ k ih =>
    intro p bio h hbd hwait
    have hlt : p.get cid < mlkem4BioSessionLen fam cid := by omega
    have hcan : CoreCanAdvance fam lvl cid p bio := by
      refine ⟨hlt, ?_⟩
      cases hio : (symStepInfoAt fam lvl cid (p.get cid)).1 with
      | evWait m32 => exact hwait 0 (Nat.zero_lt_succ k) m32 (by simpa using hio)
      | _ => trivial
    have hs1 := (mlkem4BioSysAt_coreStep h cid clk).1 hcan
    let bio1 := (stepSystem bio (.coreStep cid clk)).1
    have hwait1 : ∀ j, j < k → ∀ m32,
        (symStepInfoAt fam lvl cid ((p.set cid (p.get cid + 1)).get cid + j)).1 = .evWait m32 →
        (m32 &&& bio1.shared.aggregatedEvents) ≠ 0#32 := by
      intro j hj m32 heq
      rw [Vec4.get_set_same] at heq
      have hidx : p.get cid + 1 + j = p.get cid + (j + 1) := by omega
      rw [hidx] at heq
      have hne0 := hwait (j + 1) (by omega) m32 heq
      have halign := (mlkem4Bio_io_and_key_cert fam lvl cid).1
      unfold checkSessionIoAlignment at halign
      simp only [Bool.and_eq_true] at halign
      have hk := List.all_eq_true.mp halign.2 (p.get cid + (j + 1)) (List.mem_range.mpr (by omega))
      rw [heq] at hk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
      have hev1 : bio1.shared.eventBits =
          expectedEventBits fam (p.set cid (p.get cid + 1)) := hs1.1.2.2.2.2
      have hmonoBit : ∀ (b : Fin 4),
          ((1#32 <<< b.val) &&& bio.shared.aggregatedEvents) ≠ 0#32 →
          ((1#32 <<< b.val) &&& bio1.shared.aggregatedEvents) ≠ 0#32 := fun b hneB => by
        have hb := (evMask_and_agg_iff bio.shared b h.2.2.2.2).mp hneB
        refine (evMask_and_agg_iff bio1.shared b hev1).mpr ?_
        rcases b with ⟨bi, hbi⟩
        rcases p with ⟨p0, p1, p2, p3⟩
        match bi, hbi with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> (
            simp [Vec4.get, Vec4.set] at hb ⊢
            omega)
      rcases hk.2.2 with ((h1 | h2) | h3) | h4
      · rw [h1.1.1] at hne0 ⊢
        exact hmonoBit ⟨0, by decide⟩ hne0
      · rw [h2.1.1] at hne0 ⊢
        exact hmonoBit ⟨1, by decide⟩ hne0
      · rw [h3.1.1] at hne0 ⊢
        exact hmonoBit ⟨2, by decide⟩ hne0
      · rw [h4.1.1] at hne0 ⊢
        exact hmonoBit ⟨3, by decide⟩ hne0
    have hbd1 : (p.set cid (p.get cid + 1)).get cid + k ≤ mlkem4BioSessionLen fam cid := by
      rw [Vec4.get_set_same]
      omega
    have hrec := ih (p.set cid (p.get cid + 1)) bio1 hs1.1 hbd1 hwait1
    have hsetMerge : (p.set cid (p.get cid + 1)).set cid ((p.set cid (p.get cid + 1)).get cid + k) =
        p.set cid (p.get cid + (k + 1)) := by
      rw [Vec4.get_set_same, show p.get cid + 1 + k = p.get cid + (k + 1) by omega]
      rcases p with ⟨a, b, c, d⟩
      rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl
    refine ⟨by simpa [List.replicate_succ, runTrace, hsetMerge] using hrec.1, fun o => ?_⟩
    simp only [List.replicate_succ, bioSysObsTrace]
    by_cases ho : o = cid
    · subst ho
      simp only [↓reduceIte]
      have hrecO := hrec.2 o
      simp only [↓reduceIte, Vec4.get_set_same] at hrecO
      change _ :: bioSysObsTrace o bio1 (List.replicate k (.coreStep o clk)) = _
      rw [hrecO]
      have hobs1 : { pc := (bio.cores.get o).pc
                     memAccess := bioCoreMemAccess o (bio.cores.get o) bio.shared
                     status := (stepSystem bio (.coreStep o clk)).2 : BioObsStep } =
          (symStepInfoAt fam lvl o (p.get o)).2 := by
        have hso := hs1.2.2.1
        unfold bioCoreStepObs at hso
        have hstEq : (stepSystem bio (.coreStep o clk)).2 =
            some (stepCore o (bio.cores.get o) bio.shared
              { quantum := false, clkCount := clk }).2.2 := by
          unfold stepSystem
          simp [h.1 o]
        rw [hstEq]
        exact hso
      rw [hobs1, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      have hmapEq : (fun j => (symStepInfoAt fam lvl o (p.get o + 1 + j)).2) =
          (fun j => (symStepInfoAt fam lvl o (p.get o + j)).2) ∘ Nat.succ := by
        funext j
        dsimp only [Function.comp_apply]
        rw [show p.get o + 1 + j = p.get o + j.succ by omega]
      rw [hmapEq]
    · simp only [ho, ↓reduceIte]
      have hrecO := hrec.2 o
      simp only [ho, ↓reduceIte] at hrecO
      change _ :: bioSysObsTrace o bio1 (List.replicate k (.coreStep cid clk)) = _
      rw [hrecO]
      have hotherCore : bio1.cores.get o = bio.cores.get o := hs1.2.2.2.1 o ho
      have hotherImem : bio1.shared.imems.get o = bio.shared.imems.get o := hs1.2.2.2.2.1 o ho
      have hotherFlt : bio1.shared.filter = bio.shared.filter := hs1.2.2.2.2.2.1
      have hotherExt : bio1.shared.extMem = bio.shared.extMem := hs1.2.2.2.2.2.2.1
      have hmaOther : bioCoreMemAccess o (bio1.cores.get o) bio1.shared =
          bioCoreMemAccess o (bio.cores.get o) bio.shared := by
        rw [hotherCore]
        have hreadW : ∀ a, bioReadWord32 o bio1.shared a = bioReadWord32 o bio.shared a := by
          intro a
          unfold bioReadWord32
          rw [hotherFlt, hotherImem, hotherExt]
        unfold bioCoreMemAccess bioFetchHalf bioFetchWord32 bioReadHalf
        simp only [hreadW]
      rw [hmaOther, hotherCore]
      simp [Ne.symm ho]

private theorem runTrace_append_local (s₀ : BioSystem) (e1 e2 : List BioEvent) :
    runTrace s₀ (e1 ++ e2) = runTrace (runTrace s₀ e1) e2 := by
  induction e1 generalizing s₀ with
  | nil => rfl
  | cons ev rest ih => exact ih _

private theorem bioSysObsTrace_append (cid : CoreId) (s₀ : BioSystem) (e1 e2 : List BioEvent) :
    bioSysObsTrace cid s₀ (e1 ++ e2) =
      bioSysObsTrace cid s₀ e1 ++ bioSysObsTrace cid (runTrace s₀ e1) e2 := by
  induction e1 generalizing s₀ with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, bioSysObsTrace, runTrace]
    exact congrArg (_ :: ·) (ih _)

private theorem agg_ev_bit_of_0x0f (sh : BioSharedState) (he : sh.eventBits = 0x0f#24)
    (b : Fin 4) : ((1#32 <<< b.val) &&& sh.aggregatedEvents) ≠ 0#32 := by
  have hdec : ∀ k : Fin 4, (0x0f#24 : BitVec 24).getLsbD k.val = true := by decide
  refine (agg_ev_bit_iff sh b.val b.isLt).mpr ?_
  rw [he]
  exact hdec b

/-- **Constructive 4-Core Execution & Full `(pc, memAccess, status)` Constant-Time Theorem
(`mlkem4Bio_canonical_exec_and_full_ct`, All 24 Binaries):**
Executing `mlkem4BioCanonicalEvs fam clk` from ANY two ready 4-core states `bio0₁, bio0₂`
(with arbitrary different secret SRAM payloads `[sp₀ + 48 .. 4096)` and arbitrary clocks!):
1. Reaches `MlKem4BioAllDone fam lvl` via `BioSystemSteps`,
2. Produces **IDENTICAL** full `(pc, memAccess, status)` `bioSysObsTrace cid` on ALL 4 cores
   `cid ∈ {0, 1, 2, 3}`, AND
3. Satisfies private-SRAM single-cycle `qImemRam_obs_irrelevant`! -/
theorem mlkem4Bio_canonical_exec_and_full_ct (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0₂) :
    let evs₁ := mlkem4BioCanonicalEvs fam clk₁
    let evs₂ := mlkem4BioCanonicalEvs fam clk₂
    let bioDone₁ := runTrace (feedMlKem4BioSession bio0₁) evs₁
    let bioDone₂ := runTrace (feedMlKem4BioSession bio0₂) evs₂
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ (feedMlKem4BioSession bio0₁) bioDone₁ ∧
    BioSystemSteps evs₂ (feedMlKem4BioSession bio0₂) bioDone₂ ∧
    MlKem4BioAllDone fam lvl bioDone₁ ∧
    MlKem4BioAllDone fam lvl bioDone₂ ∧
    (∀ cid : CoreId,
      bioSysObsTrace cid (feedMlKem4BioSession bio0₁) evs₁ =
        bioSysObsTrace cid (feedMlKem4BioSession bio0₂) evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) := by
  have hrunOne : ∀ (bio0 : BioSystem) (clk : BitVec 30),
      CryptoBioReadyState 15#4 (MlKem4BioImemsLoaded fam lvl) bio0 →
      MlKem4BioAllDone fam lvl (runTrace (feedMlKem4BioSession bio0)
        (mlkem4BioCanonicalEvs fam clk)) ∧
      ∀ cid : CoreId,
        bioSysObsTrace cid (feedMlKem4BioSession bio0) (mlkem4BioCanonicalEvs fam clk) =
          let idle (k : Nat) (m : Nat) : List BioObsStep :=
            List.replicate m
              { pc := BitVec.ofNat 32 (symStateAt fam lvl cid k).pc
                memAccess :=
                  if (symStateAt fam lvl cid k).trapped then none
                  else (symStepInfoAt fam lvl cid k).2.memAccess
                status := none }
          let active (a m : Nat) : List BioObsStep :=
            (List.range m).map fun j => (symStepInfoAt fam lvl cid (a + j)).2
          let s1 := evSetStep fam 1 + 1
          let s2 := evSetStep fam 2 + 1
          let s3 := evSetStep fam 3 + 1
          let n0 := mlkem4BioSessionLen fam 0
          let r1 := mlkem4BioSessionLen fam 1 - s1
          let r2 := mlkem4BioSessionLen fam 2 - s2
          let r3 := mlkem4BioSessionLen fam 3 - s3
          match cid.val with
          | 0 => idle 0 s1 ++ idle 0 s2 ++ idle 0 s3 ++ active 0 n0 ++
              idle n0 r1 ++ idle n0 r2 ++ idle n0 r3
          | 1 => active 0 s1 ++ idle s1 s2 ++ idle s1 s3 ++ idle s1 n0 ++
              active s1 r1 ++ idle (mlkem4BioSessionLen fam 1) r2 ++
              idle (mlkem4BioSessionLen fam 1) r3
          | 2 => idle 0 s1 ++ active 0 s2 ++ idle s2 s3 ++ idle s2 n0 ++
              idle s2 r1 ++ active s2 r2 ++ idle (mlkem4BioSessionLen fam 2) r3
          | _ => idle 0 s1 ++ idle 0 s2 ++ active 0 s3 ++ idle s3 n0 ++
              idle s3 r1 ++ idle s3 r2 ++ active s3 r3 := by
    intro bio0 clk hR
    have h0 := mlkem4BioSysAt_init fam lvl hR
    have hcheckWait : ∀ (c : CoreId) (k : Nat), k < mlkem4BioSessionLen fam c →
        ∀ m32, (symStepInfoAt fam lvl c k).1 = .evWait m32 →
        (m32 = 1#32 ∧ c = 2 ∧ k < evSetStep fam 2) ∨
        (m32 = 2#32 ∧ c = 3 ∧ k < evSetStep fam 3) ∨
        (m32 = 4#32 ∧ c = 0 ∧ k < evSetStep fam 0) ∨
        (m32 = 8#32 ∧ c ≠ 0 ∧ evSetStep fam c < k) := by
      intro c k hk m32 heq
      have ha := (mlkem4Bio_io_and_key_cert fam lvl c).1
      unfold checkSessionIoAlignment at ha
      simp only [Bool.and_eq_true] at ha
      have hk' := List.all_eq_true.mp ha.2 k (List.mem_range.mpr hk)
      rw [heq] at hk'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
        decide_eq_true_eq] at hk'
      rcases hk'.2.2 with ((h1 | h2) | h3) | h4
      · exact .inl ⟨h1.1.1, h1.1.2, h1.2⟩
      · exact .inr (.inl ⟨h2.1.1, h2.1.2, h2.2⟩)
      · exact .inr (.inr (.inl ⟨h3.1.1, h3.1.2, h3.2⟩))
      · exact .inr (.inr (.inr ⟨h4.1.1, h4.1.2, h4.2⟩))
    have hltEv : ∀ c : CoreId, evSetStep fam c < mlkem4BioSessionLen fam c := fun c => by
      have ha := (mlkem4Bio_io_and_key_cert fam lvl c).1
      unfold checkSessionIoAlignment at ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ha.1
    have hmaAt : ∀ (p : Vec4 Nat) (b : BioSystem) (c : CoreId),
        MlKem4BioSysAt fam lvl p b →
        bioCoreMemAccess c (b.cores.get c) b.shared =
          if (symStateAt fam lvl c (p.get c)).trapped then none
          else (symStepInfoAt fam lvl c (p.get c)).2.memAccess := by
      intro p b c hb
      by_cases hlt : p.get c < mlkem4BioSessionLen fam c
      · have ha := (mlkem4Bio_io_and_key_cert fam lvl c).1
        unfold checkSessionIoAlignment at ha
        simp only [Bool.and_eq_true] at ha
        have hk := List.all_eq_true.mp ha.2 (p.get c) (List.mem_range.mpr hlt)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
        simp only [hk.1, Bool.false_eq_true, ↓reduceIte]
        have hsnd := mlkem4Bio_step_at_sound fam lvl c hlt (hb.2.2.1 c)
        dsimp only at hsnd
        generalize hinf : symStepInfoAt fam lvl c (p.get c) = inf at hsnd
        rcases inf with ⟨io, obs⟩
        have hmaOf : ∀ {c' sh' ops},
            CoreObsExec c (b.cores.get c) b.shared [0#30] c' sh' ops
              [(b.cores.get c).pc] [obs] →
            bioCoreMemAccess c (b.cores.get c) b.shared = obs.memAccess := fun hobs => by
          have hot := hobs.obs_eq
          simp only [nonQuantumEnvs, bioCoreObsTrace, List.map_cons, List.map_nil] at hot
          rcases stepCore c (b.cores.get c) b.shared { quantum := false, clkCount := 0#30 } with
            ⟨_, _, _⟩
          simp only [List.cons.injEq, and_true] at hot
          exact congrArg BioObsStep.memAccess hot
        cases io with
        | pure =>
          obtain ⟨_, _, hobs, _⟩ := hsnd 0#30
          exact hmaOf hobs
        | fifoPop fid cmd =>
          rw [hinf] at hk
          simp only [Bool.and_eq_true, beq_iff_eq] at hk
          rcases hk.2.1 with ⟨rfl, hcmds⟩
          obtain ⟨_, hobs, _⟩ := hsnd.2 _ ((hb.2.2.2.1 fid).trans hcmds) 0#30
          exact hmaOf hobs
        | evSet _ =>
          obtain ⟨_, hobs, _⟩ := hsnd 0#30
          exact hmaOf hobs
        | evClr _ =>
          obtain ⟨_, hobs, _⟩ := hsnd 0#30
          exact hmaOf hobs
        | evWait m32 =>
          let shRdy : BioSharedState := { b.shared with eventBits := 0x0f#24 }
          have hmR : SymStateMatches fam lvl c (symStateAt fam lvl c (p.get c))
              (b.cores.get c) (shRdy.imems.get c) := hb.2.2.1 c
          have hsndR := mlkem4Bio_step_at_sound fam lvl c hlt hmR
          dsimp only at hsndR
          rw [hinf] at hsndR
          have hrdy : (m32 &&& shRdy.aggregatedEvents) ≠ 0#32 := by
            rcases hcheckWait c (p.get c) hlt m32 (by rw [hinf]) with
              ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
            · exact agg_ev_bit_of_0x0f shRdy rfl ⟨0, by decide⟩
            · exact agg_ev_bit_of_0x0f shRdy rfl ⟨1, by decide⟩
            · exact agg_ev_bit_of_0x0f shRdy rfl ⟨2, by decide⟩
            · exact agg_ev_bit_of_0x0f shRdy rfl ⟨3, by decide⟩
          obtain ⟨_, hobs, _⟩ := hsndR.2.2.2 hrdy 0#30
          have hot := hobs.obs_eq
          simp only [nonQuantumEnvs, bioCoreObsTrace, List.map_cons, List.map_nil] at hot
          rcases stepCore c (b.cores.get c) shRdy { quantum := false, clkCount := 0#30 } with
            ⟨_, _, _⟩
          simp only [List.cons.injEq, and_true] at hot
          exact congrArg BioObsStep.memAccess hot
        | halt =>
          obtain ⟨hobs, _⟩ := hsnd 0#30
          exact hmaOf hobs
      · have heq : p.get c = mlkem4BioSessionLen fam c := by
          have := hb.2.1 c
          omega
        have htr : (symStateAt fam lvl c (p.get c)).trapped = true := by
          rw [heq]
          exact (mlkem4Bio_symTrace_cert fam lvl c).2.1
        have htrC : (b.cores.get c).trapped = true := (hb.2.2.1 c).2.2.1.trans htr
        simp [htr, bioCoreMemAccess, htrC]
    let s1 := evSetStep fam 1 + 1
    let s2 := evSetStep fam 2 + 1
    let s3 := evSetStep fam 3 + 1
    let n0 := mlkem4BioSessionLen fam 0
    let r1 := mlkem4BioSessionLen fam 1 - s1
    let r2 := mlkem4BioSessionLen fam 2 - s2
    let r3 := mlkem4BioSessionLen fam 3 - s3
    let b0 := feedMlKem4BioSession bio0
    have hs1Le : s1 ≤ mlkem4BioSessionLen fam 1 := by
      have := hltEv 1
      omega
    have hs2Le : s2 ≤ mlkem4BioSessionLen fam 2 := by
      have := hltEv 2
      omega
    have hs3Le : s3 ≤ mlkem4BioSessionLen fam 3 := by
      have := hltEv 3
      omega
    have hw1 := run_core_wave 1 clk s1 ⟨0, 0, 0, 0⟩ b0 h0
      (by
        change 0 + s1 ≤ mlkem4BioSessionLen fam 1
        omega)
      (fun j hj m32 heq => by
        change (symStepInfoAt fam lvl 1 (0 + j)).1 = .evWait m32 at heq
        rcases hcheckWait 1 (0 + j) (by omega) m32 heq with
          ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hgt⟩
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · omega)
    let b1 := runTrace b0 (List.replicate s1 (.coreStep 1 clk))
    let p1 : Vec4 Nat := ⟨0, s1, 0, 0⟩
    have hb1 : MlKem4BioSysAt fam lvl p1 b1 := by simpa [p1, Vec4.set, Vec4.get] using hw1.1
    have hw2 := run_core_wave 2 clk s2 p1 b1 hb1
      (by
        change 0 + s2 ≤ mlkem4BioSessionLen fam 2
        omega)
      (fun j hj m32 heq => by
        change (symStepInfoAt fam lvl 2 (0 + j)).1 = .evWait m32 at heq
        rcases hcheckWait 2 (0 + j) (by omega) m32 heq with
          ⟨rfl, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hgt⟩
        · exact (evMask_and_agg_iff b1.shared ⟨0, by decide⟩ hb1.2.2.2.2).mpr
            (by
              change evSetStep fam 1 < s1
              omega)
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · omega)
    let b2 := runTrace b1 (List.replicate s2 (.coreStep 2 clk))
    let p2 : Vec4 Nat := ⟨0, s1, s2, 0⟩
    have hb2 : MlKem4BioSysAt fam lvl p2 b2 := by simpa [p1, p2, Vec4.set, Vec4.get] using hw2.1
    have hw3 := run_core_wave 3 clk s3 p2 b2 hb2
      (by
        change 0 + s3 ≤ mlkem4BioSessionLen fam 3
        omega)
      (fun j hj m32 heq => by
        change (symStepInfoAt fam lvl 3 (0 + j)).1 = .evWait m32 at heq
        rcases hcheckWait 3 (0 + j) (by omega) m32 heq with
          ⟨_, hc, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hgt⟩
        · exact absurd hc (by decide)
        · exact (evMask_and_agg_iff b2.shared ⟨1, by decide⟩ hb2.2.2.2.2).mpr
            (by
              change evSetStep fam 2 < s2
              omega)
        · exact absurd hc (by decide)
        · omega)
    let b3 := runTrace b2 (List.replicate s3 (.coreStep 3 clk))
    let p3 : Vec4 Nat := ⟨0, s1, s2, s3⟩
    have hb3 : MlKem4BioSysAt fam lvl p3 b3 := by simpa [p2, p3, Vec4.set, Vec4.get] using hw3.1
    have hw4 := run_core_wave 0 clk n0 p3 b3 hb3
      (by
        change 0 + n0 ≤ mlkem4BioSessionLen fam 0
        omega)
      (fun j hj m32 heq => by
        change (symStepInfoAt fam lvl 0 (0 + j)).1 = .evWait m32 at heq
        rcases hcheckWait 0 (0 + j) (by omega) m32 heq with
          ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hc, _⟩
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · exact (evMask_and_agg_iff b3.shared ⟨2, by decide⟩ hb3.2.2.2.2).mpr
            (by
              change evSetStep fam 3 < s3
              omega)
        · exact absurd rfl hc)
    let b4 := runTrace b3 (List.replicate n0 (.coreStep 0 clk))
    let p4 : Vec4 Nat := ⟨n0, s1, s2, s3⟩
    have hb4 : MlKem4BioSysAt fam lvl p4 b4 := by simpa [p3, p4, Vec4.set, Vec4.get] using hw4.1
    have h0LtN0 : evSetStep fam 0 < n0 := hltEv 0
    have hw5 := run_core_wave 1 clk r1 p4 b4 hb4
      (by
        change s1 + r1 ≤ mlkem4BioSessionLen fam 1
        omega)
      (fun j hj m32 heq => by
        change (symStepInfoAt fam lvl 1 (s1 + j)).1 = .evWait m32 at heq
        rcases hcheckWait 1 (s1 + j) (by omega) m32 heq with
          ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨rfl, _, _⟩
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · exact (evMask_and_agg_iff b4.shared ⟨3, by decide⟩ hb4.2.2.2.2).mpr h0LtN0)
    let b5 := runTrace b4 (List.replicate r1 (.coreStep 1 clk))
    let p5 : Vec4 Nat := ⟨n0, mlkem4BioSessionLen fam 1, s2, s3⟩
    have hb5 : MlKem4BioSysAt fam lvl p5 b5 := by
      have heq1 : s1 + r1 = mlkem4BioSessionLen fam 1 := by omega
      simpa [p4, p5, Vec4.set, Vec4.get, heq1] using hw5.1
    have hw6 := run_core_wave 2 clk r2 p5 b5 hb5
      (by
        change s2 + r2 ≤ mlkem4BioSessionLen fam 2
        omega)
      (fun j hj m32 heq => by
        change (symStepInfoAt fam lvl 2 (s2 + j)).1 = .evWait m32 at heq
        rcases hcheckWait 2 (s2 + j) (by omega) m32 heq with
          ⟨rfl, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨rfl, _, _⟩
        · exact (evMask_and_agg_iff b5.shared ⟨0, by decide⟩ hb5.2.2.2.2).mpr (hltEv 1)
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · exact (evMask_and_agg_iff b5.shared ⟨3, by decide⟩ hb5.2.2.2.2).mpr h0LtN0)
    let b6 := runTrace b5 (List.replicate r2 (.coreStep 2 clk))
    let p6 : Vec4 Nat := ⟨n0, mlkem4BioSessionLen fam 1, mlkem4BioSessionLen fam 2, s3⟩
    have hb6 : MlKem4BioSysAt fam lvl p6 b6 := by
      have heq2 : s2 + r2 = mlkem4BioSessionLen fam 2 := by omega
      simpa [p5, p6, Vec4.set, Vec4.get, heq2] using hw6.1
    have hw7 := run_core_wave 3 clk r3 p6 b6 hb6
      (by
        change s3 + r3 ≤ mlkem4BioSessionLen fam 3
        omega)
      (fun j hj m32 heq => by
        change (symStepInfoAt fam lvl 3 (s3 + j)).1 = .evWait m32 at heq
        rcases hcheckWait 3 (s3 + j) (by omega) m32 heq with
          ⟨_, hc, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hc, _⟩ | ⟨rfl, _, _⟩
        · exact absurd hc (by decide)
        · exact (evMask_and_agg_iff b6.shared ⟨1, by decide⟩ hb6.2.2.2.2).mpr (hltEv 2)
        · exact absurd hc (by decide)
        · exact (evMask_and_agg_iff b6.shared ⟨3, by decide⟩ hb6.2.2.2.2).mpr h0LtN0)
    let b7 := runTrace b6 (List.replicate r3 (.coreStep 3 clk))
    let p7 : Vec4 Nat := ⟨n0, mlkem4BioSessionLen fam 1, mlkem4BioSessionLen fam 2,
      mlkem4BioSessionLen fam 3⟩
    have hb7 : MlKem4BioSysAt fam lvl p7 b7 := by
      have heq3 : s3 + r3 = mlkem4BioSessionLen fam 3 := by omega
      simpa [p6, p7, Vec4.set, Vec4.get, heq3] using hw7.1
    have hrunEq : runTrace b0 (mlkem4BioCanonicalEvs fam clk) = b7 := by
      simp only [mlkem4BioCanonicalEvs, runTrace_append_local]
      rfl
    have hrank0 : vec4Rank fam p7 = 0 := by
      unfold vec4Rank
      simp [p7, n0, Vec4.get]
    refine ⟨hrunEq ▸ mlkem4BioSysAt_rank_zero_done hb7 hrank0, fun cid => ?_⟩
    simp only [mlkem4BioCanonicalEvs, bioSysObsTrace_append, runTrace_append_local]
    change bioSysObsTrace cid b0 (List.replicate s1 (.coreStep 1 clk)) ++
        bioSysObsTrace cid b1 (List.replicate s2 (.coreStep 2 clk)) ++
        bioSysObsTrace cid b2 (List.replicate s3 (.coreStep 3 clk)) ++
        bioSysObsTrace cid b3 (List.replicate n0 (.coreStep 0 clk)) ++
        bioSysObsTrace cid b4 (List.replicate r1 (.coreStep 1 clk)) ++
        bioSysObsTrace cid b5 (List.replicate r2 (.coreStep 2 clk)) ++
        bioSysObsTrace cid b6 (List.replicate r3 (.coreStep 3 clk)) = _
    rw [hw1.2 cid, hw2.2 cid, hw3.2 cid, hw4.2 cid, hw5.2 cid, hw6.2 cid, hw7.2 cid]
    have hpc : ∀ (p : Vec4 Nat) (b : BioSystem), MlKem4BioSysAt fam lvl p b →
        (b.cores.get cid).pc = BitVec.ofNat 32 (symStateAt fam lvl cid (p.get cid)).pc :=
      fun _ _ hb => (hb.2.2.1 cid).2.1
    rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte, show (0 : CoreId) ≠ 1 by decide, show (0 : CoreId) ≠ 2 by decide,
        show (0 : CoreId) ≠ 3 by decide]
      rw [hpc _ _ h0, hpc _ _ hb1, hpc _ _ hb2, hpc _ _ hb4, hpc _ _ hb5, hpc _ _ hb6,
        hmaAt _ _ _ h0, hmaAt _ _ _ hb1, hmaAt _ _ _ hb2, hmaAt _ _ _ hb4, hmaAt _ _ _ hb5,
        hmaAt _ _ _ hb6]
      rfl
    · simp only [↓reduceIte, show (1 : CoreId) ≠ 0 by decide, show (1 : CoreId) ≠ 2 by decide,
        show (1 : CoreId) ≠ 3 by decide]
      rw [hpc _ _ hb1, hpc _ _ hb2, hpc _ _ hb3, hpc _ _ hb5, hpc _ _ hb6,
        hmaAt _ _ _ hb1, hmaAt _ _ _ hb2, hmaAt _ _ _ hb3, hmaAt _ _ _ hb5, hmaAt _ _ _ hb6]
      rfl
    · simp only [↓reduceIte, show (2 : CoreId) ≠ 0 by decide, show (2 : CoreId) ≠ 1 by decide,
        show (2 : CoreId) ≠ 3 by decide]
      rw [hpc _ _ h0, hpc _ _ hb2, hpc _ _ hb3, hpc _ _ hb4, hpc _ _ hb6,
        hmaAt _ _ _ h0, hmaAt _ _ _ hb2, hmaAt _ _ _ hb3, hmaAt _ _ _ hb4, hmaAt _ _ _ hb6]
      rfl
    · simp only [↓reduceIte, show (3 : CoreId) ≠ 0 by decide, show (3 : CoreId) ≠ 1 by decide,
        show (3 : CoreId) ≠ 2 by decide]
      rw [hpc _ _ h0, hpc _ _ hb1, hpc _ _ hb3, hpc _ _ hb4, hpc _ _ hb5,
        hmaAt _ _ _ h0, hmaAt _ _ _ hb1, hmaAt _ _ _ hb3, hmaAt _ _ _ hb4, hmaAt _ _ _ hb5]
      rfl
  have h1 := hrunOne bio0₁ clk₁ hR₁
  have h2 := hrunOne bio0₂ clk₂ hR₂
  refine ⟨fun ev hm => ?_, bioSystemSteps_of_runTrace _ _, bioSystemSteps_of_runTrace _ _,
    h1.1, h2.1, fun cid => (h1.2 cid).trans (h2.2 cid).symm, qImemRam_obs_irrelevant⟩
  simp only [mlkem4BioCanonicalEvs, List.mem_append, List.mem_replicate] at hm
  rcases hm with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
    ⟨_, rfl⟩ <;> trivial

/-! ## 2. Direct Full-Run `1,202`-FF Fabricated `qPicoRv32` RTL Lift (All 24 Binaries) -/

/-- Chain all `N(fam, cid)` steps of core `cid` into one clock-polymorphic `CoreIoExec`
whenever the shared barrier bits needed by `cid` are already present in `sh₀.eventBits`
(`0x0f#24`) and `sh₀.fifos.get cid` holds `[barrier, halt]`. -/
theorem mlkem4Bio_core_full_coreIoExec (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    (cid : CoreId) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hc0 : c₀.pc = 0#32 ∧ c₀.trapped = false ∧ c₀.pendingWb = none)
    (him : ImemMatchesBioImg (mlkem4BioImg fam lvl cid) (sh₀.imems.get cid))
    (hfifo : (sh₀.fifos.get cid).entries = mlkem4BioSessionCmds)
    (hev : sh₀.eventBits = 0x0f#24)
    {clks : List (BitVec 30)} (hlen : clks.length = mlkem4BioSessionLen fam cid) :
    ∃ c' sh' ops,
      CoreIoExec cid c₀ sh₀ clks c' sh' ops (mlkem4BioFullPcs fam lvl cid) ∧
      ImemMatchesBioImg (mlkem4BioImg fam lvl cid) (sh'.imems.get cid) ∧
      c'.trapped = true ∧ c'.regs.X3 = 3329#32 ∧
      (sh'.imems.get cid).readWord (BitVec.ofNat 10 ((4096 - mlkem4BioStackBytes fam lvl) / 4)) =
        4#32 ∧
      (sh'.imems.get cid).readWord
        (BitVec.ofNat 10 ((4096 - mlkem4BioStackBytes fam lvl) / 4 + 3)) = 0x6ba8f301#32 ∧
      (sh'.fifos.get cid).entries = [] := by
  have hgo : ∀ (k : Nat) (hk : k ≤ mlkem4BioSessionLen fam cid) (cs : List (BitVec 30)),
      cs.length = mlkem4BioSessionLen fam cid - k →
      ∀ (c : BioCoreState) (sh : BioSharedState),
        SymStateMatches fam lvl cid (symStateAt fam lvl cid k) c (sh.imems.get cid) →
        (sh.fifos.get cid).entries = symCmdsAt fam lvl cid k →
        sh.eventBits = 0x0f#24 →
        ∃ c' sh' ops pcs,
          CoreIoExec cid c sh cs c' sh' ops pcs ∧
          SymStateMatches fam lvl cid (symStateAt fam lvl cid (mlkem4BioSessionLen fam cid))
            c' (sh'.imems.get cid) ∧
          (sh'.fifos.get cid).entries = [] ∧
          sh'.eventBits = 0x0f#24 ∧
          pcs = (List.range (mlkem4BioSessionLen fam cid - k)).map
            (fun j => (symStepInfoAt fam lvl cid (k + j)).2.pc) := by
    intro k hk cs
    induction cs generalizing k with
    | nil =>
      intro hlen0 c sh hm hf he
      have hkeq : k = mlkem4BioSessionLen fam cid := by
        simp at hlen0
        omega
      subst hkeq
      have hsym := mlkem4Bio_symTrace_cert fam lvl cid
      exact ⟨c, sh, [], [], CoreIoExec.refl cid c sh, hm, hf.trans hsym.2.2.1, he, by simp⟩
    | cons clk rest ih =>
      intro hlenS c sh hm hf he
      have hlt : k < mlkem4BioSessionLen fam cid := by
        simp at hlenS
        omega
      have halign := (mlkem4Bio_io_and_key_cert fam lvl cid).1
      unfold checkSessionIoAlignment at halign
      simp only [Bool.and_eq_true] at halign
      have hkAl := List.all_eq_true.mp halign.2 k (List.mem_range.mpr hlt)
      have hsnd := mlkem4Bio_step_at_sound fam lvl cid hlt hm
      dsimp only at hsnd
      generalize hinf : symStepInfoAt fam lvl cid k = inf at hsnd hkAl
      rcases inf with ⟨io, obs⟩
      have hstep1 : ∃ c1 sh1 op1,
          CoreIoExec cid c sh [clk] c1 sh1 op1 [c.pc] ∧
          SymStateMatches fam lvl cid (symStateAt fam lvl cid (k + 1)) c1 (sh1.imems.get cid) ∧
          (sh1.fifos.get cid).entries = symCmdsAt fam lvl cid (k + 1) ∧
          sh1.eventBits = 0x0f#24 ∧ c.pc = obs.pc := by
        have hpcObs : ∀ {c1 sh1 op1},
            CoreObsExec cid c sh [clk] c1 sh1 op1 [c.pc] [obs] → c.pc = obs.pc := fun hobs => by
          have hot := hobs.obs_eq
          simp only [nonQuantumEnvs, bioCoreObsTrace, List.map_cons, List.map_nil] at hot
          rcases stepCore cid c sh { quantum := false, clkCount := clk } with ⟨_, _, _⟩
          simp only [List.cons.injEq, and_true] at hot
          exact congrArg BioObsStep.pc hot
        cases io with
        | pure =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hkAl
          obtain ⟨c1, sh1, hobs, hm1, _, _, hfi, hev1⟩ := hsnd clk
          exact ⟨c1, sh1, [], hobs.io, hm1, by rw [hfi, hf, hkAl.2.1], hev1.trans he, hpcObs hobs⟩
        | fifoPop fid cmd =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hkAl
          rcases hkAl.2.1 with ⟨rfl, hcmds⟩
          have hent : (sh.fifos.get fid).entries = cmd :: symCmdsAt fam lvl fid (k + 1) :=
            hf.trans hcmds
          obtain ⟨c1, hobs, hm1⟩ := hsnd.2 _ hent clk
          have hpop : ((sh.fifos.get fid).pop.2).entries = symCmdsAt fam lvl fid (k + 1) := by
            cases hff : sh.fifos.get fid with
            | mk es lr =>
              simp only [hff] at hent
              simp [BioFifo.pop, hent]
          exact ⟨c1, _, [.fifoPop fid cmd], hobs.io, hm1,
            by
              rw [Vec4.get_set_same]
              exact hpop,
            he, hpcObs hobs⟩
        | evSet m24 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hkAl
          rcases hkAl.2 with ⟨⟨hcmds, _⟩, rfl⟩
          obtain ⟨c1, hobs, hm1⟩ := hsnd clk
          have hor : (0x0f#24 : BitVec 24) ||| coreEvSetMask24 cid = 0x0f#24 := by
            rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
          exact ⟨c1, _, [.evSet (coreEvSetMask24 cid)], hobs.io, hm1, hf.trans hcmds.symm,
            by
              dsimp only
              rw [he, hor],
            hpcObs hobs⟩
        | evClr m24 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hkAl
          rcases hkAl.2 with ⟨⟨⟨hcmds, _⟩, rfl⟩, _⟩
          obtain ⟨c1, hobs, hm1⟩ := hsnd clk
          exact ⟨c1, _, [.evClr 0xf0#24], hobs.io, hm1, hf.trans hcmds.symm,
            by
              dsimp only
              rw [he]
              decide,
            hpcObs hobs⟩
        | evWait m32 =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hkAl
          have hrdy : (m32 &&& sh.aggregatedEvents) ≠ 0#32 := by
            have hm4 : m32 = 1#32 ∨ m32 = 2#32 ∨ m32 = 4#32 ∨ m32 = 8#32 := by
              rcases hkAl.2.2 with ((h1 | h2) | h3) | h4
              · exact .inl h1.1.1
              · exact .inr (.inl h2.1.1)
              · exact .inr (.inr (.inl h3.1.1))
              · exact .inr (.inr (.inr h4.1.1))
            rcases hm4 with rfl | rfl | rfl | rfl
            · exact agg_ev_bit_of_0x0f sh he ⟨0, by decide⟩
            · exact agg_ev_bit_of_0x0f sh he ⟨1, by decide⟩
            · exact agg_ev_bit_of_0x0f sh he ⟨2, by decide⟩
            · exact agg_ev_bit_of_0x0f sh he ⟨3, by decide⟩
          obtain ⟨c1, hobs, hm1⟩ := hsnd.2.2.2 hrdy clk
          exact ⟨c1, sh, [.evWait m32 sh.aggregatedEvents], hobs.io, hm1,
            hf.trans hkAl.2.1.1.symm, he, hpcObs hobs⟩
        | halt =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hkAl
          obtain ⟨hobs, hm1⟩ := hsnd clk
          exact ⟨_, sh, [.halt], hobs.io, hm1, hf.trans hkAl.2.1.1.symm, he, hpcObs hobs⟩
      obtain ⟨c1, sh1, op1, hio1, hm1, hf1, he1, hpc1⟩ := hstep1
      have hlenR : rest.length = mlkem4BioSessionLen fam cid - (k + 1) := by
        simp at hlenS
        omega
      obtain ⟨c', sh', opR, pcsR, hioR, hm', hf', he', hpcsR⟩ :=
        ih (k + 1) (by omega) hlenR c1 sh1 hm1 hf1 he1
      refine ⟨c', sh', op1 ++ opR, c.pc :: pcsR, hio1.trans hioR, hm', hf', he', ?_⟩
      rw [show mlkem4BioSessionLen fam cid - k = (mlkem4BioSessionLen fam cid - (k + 1)) + 1
          by omega, List.range_succ_eq_map, List.map_cons, List.map_map, hpcsR, hpc1]
      congr 1
      · simp [hinf]
      · apply List.map_congr_left
        intro j _
        dsimp only [Function.comp_apply]
        rw [show k + 1 + j = k + (j + 1) by omega]
  have hm0 : SymStateMatches fam lvl cid (symStateAt fam lvl cid 0) c₀ (sh₀.imems.get cid) := by
    unfold SymStateMatches symStateAt runSymPrefix SymCoreState.init
    dsimp only
    refine ⟨him, hc0.1, hc0.2.1, hc0.2.2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact fun _ h => nomatch h
  obtain ⟨c', sh', ops, pcs, hio, hm', hf', _, hpcs⟩ :=
    hgo 0 (Nat.zero_le _) clks (by simpa using hlen) c₀ sh₀ hm0 hfifo hev
  have hpcsEq : pcs = mlkem4BioFullPcs fam lvl cid := by
    rw [hpcs, Nat.sub_zero]
    have hchk : (List.range (mlkem4BioSessionLen fam cid)).map
        (fun j => (symStepInfoAt fam lvl cid (0 + j)).2.pc) =
        mlkem4BioFullPcs fam lvl cid := by
      cases fam <;> cases lvl <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
    exact hchk
  have hsym := mlkem4Bio_symTrace_cert fam lvl cid
  exact ⟨c', sh', ops, hpcsEq ▸ hio, hm'.1, hm'.2.2.1.trans hsym.2.1,
    hm'.2.2.2.2.2.2.1 3329#32 hsym.2.2.2.2.1,
    hm'.2.2.2.2.2.2.2.2.2.2.2.2.1 4#32 hsym.2.2.2.1,
    hm'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0x6ba8f301#32 hsym.2.2.2.2.2.1, hf'⟩

/-- **Direct Full-Run `1,202`-FF Fabricated Quartz `qPicoRv32` RTL Lift From Hardware Reset
(All 24 Binaries, ZERO Kraken Types in Statement):**
Starting directly from active-low hardware reset (`rstInp.resetn = 0#1`) on fabricated
`qPicoRv32.stepFn` for ANY of the 24 binaries `(fam, lvl, cid)` under arbitrary `BusLive readys`
wait states and arbitrary non-quantum `envs`, lifts the ENTIRE `mlkem4BioSessionLen fam cid`-step
session (`_start → cmd_loop(barrier) → do_barrier → cmd_loop(halt) → do_halt`) onto
`runPicoCoreStream`, reaching `trapped = true`, `gp = 3329`, `sp[0] = 4`, `sp[12] = 0x6ba8f301`,
drained FIFO `cid`, and intact IMEM! -/
theorem mlkem4Bio_qPicoRv32_full_run_from_reset (fam : MlKem4BioFamily) (lvl : MlKemSecLevel)
    (cid : CoreId) (q0 : PicoRv32State) (core0 : BioCoreState) (shared : BioSharedState)
    (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesBioImg (mlkem4BioImg fam lvl cid) (shared.imems.get cid))
    (hfifo : (shared.fifos.get cid).entries = mlkem4BioSessionCmds)
    (hev : shared.eventBits = 0x0f#24)
    (hPre : ∀ c sh t,
      (∃ es : List BioCoreEnv, bioCoreSteps cid (BioCoreState.reset core0) shared es = (c, sh)) →
      StepPrecondStream cid c sh (envs t)) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let n := mlkem4BioSessionLen fam cid
    let spW := (4096 - mlkem4BioStackBytes fam lvl) / 4
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      ImemMatchesBioImg (mlkem4BioImg fam lvl cid) (shared'.imems.get cid) ∧
      core'.trapped = true ∧
      core'.regs.X3 = 3329#32 ∧
      (shared'.imems.get cid).readWord (BitVec.ofNat 10 spW) = 4#32 ∧
      (shared'.imems.get cid).readWord (BitVec.ofNat 10 (spW + 3)) = 0x6ba8f301#32 ∧
      (shared'.fifos.get cid).entries = [] := by
  have hBioStepsApp : ∀ (c : BioCoreState) (sh : BioSharedState) (e1 e2 : List BioCoreEnv),
      let (c1, sh1) := bioCoreSteps cid c sh e1
      bioCoreSteps cid c sh (e1 ++ e2) = bioCoreSteps cid c1 sh1 e2 := by
    intro c sh e1 e2
    induction e1 generalizing c sh with
    | nil => rfl
    | cons e r ih =>
      simp only [List.cons_append, bioCoreSteps]
      rcases stepCore cid c sh e with ⟨c', sh', _⟩
      exact ih c' sh'
  exact coreIoExec_from_reset_to_qPicoRv32 cid q0 core0 shared rstInp envs readys t0
    (mlkem4BioSessionLen fam cid) hlive hregs0 hnqr0 hrst hnqrPc0 hNoQEnv
    (Inv := fun c sh => ∃ es : List BioCoreEnv,
      bioCoreSteps cid (BioCoreState.reset core0) shared es = (c, sh))
    (Post := fun c' sh' =>
      ImemMatchesBioImg (mlkem4BioImg fam lvl cid) (sh'.imems.get cid) ∧
      c'.trapped = true ∧ c'.regs.X3 = 3329#32 ∧
      (sh'.imems.get cid).readWord (BitVec.ofNat 10 ((4096 - mlkem4BioStackBytes fam lvl) / 4)) =
        4#32 ∧
      (sh'.imems.get cid).readWord
        (BitVec.ofNat 10 ((4096 - mlkem4BioStackBytes fam lvl) / 4 + 3)) = 0x6ba8f301#32 ∧
      (sh'.fifos.get cid).entries = [])
    ⟨[], rfl⟩ hPre
    (fun c sh tRd tWb ⟨es, hes⟩ => by
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      refine ⟨es ++ [e], ?_⟩
      have ha := hBioStepsApp (BioCoreState.reset core0) shared es [e]
      rw [hes] at ha
      rw [ha]
      rfl)
    fun clks hlen => by
      obtain ⟨c', sh', ops, hio, h1, h2, h3, h4, h5, h6⟩ :=
        mlkem4Bio_core_full_coreIoExec fam lvl cid (c₀ := BioCoreState.reset core0)
          ⟨rfl, rfl, rfl⟩ him hfifo hev hlen
      exact ⟨c', sh', ops, mlkem4BioFullPcs fam lvl cid, hio, h1, h2, h3, h4, h5, h6⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4
