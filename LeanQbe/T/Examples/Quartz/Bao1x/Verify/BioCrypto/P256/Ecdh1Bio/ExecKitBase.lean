/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.ImageKit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Compositional `EcdhExec` Judgment & Master Pure-Kraken Bridge (`Ecdh1Bio.ExecKit`)

1. **`EcdhExec` & `EcdhFullExec`**: unified pure-`BioIsa` multi-step execution judgments carrying:
   - `CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs`
   - Exact `(pc, memAccess, status)` observation trace `bioCoreObsTrace ... = obs`
   - `EcdhImemLoaded` preservation at every prefix `k ≤ clks.length`
   - `StepPrecondStream` at every prefix `k < clks.length` (for `qPicoRv32` stream lift)
   - `ExactCycleStepPrecond` + `ImgMatchesStep` at every prefix (for `RtlCycleSoundness`)!
2. **`EcdhExec.toExactCycleTrace`**: converts any constant-clock `EcdhExec` directly into
   `RtlCycleSoundness.ExactCycleTrace`.
3. **`ecdhExec_of_eventually_pred`**: master 1-shot bridge lifting ANY
   `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)` theorem (including all 9
   landed `P256.Subr` kernels and all pure subroutines) directly into `EcdhExec`, preserving
   `BioKrakenRelScratch`, `EcdhDmemDom`, and `EcdhImemLoaded`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `EcdhExec` & `EcdhFullExec` Judgments -/

/-- Unified pre-halt multi-step execution judgment on Core 0 over `p256_ecdh_1core`:
bundles `CoreIoExec`, exact `BioObsStep` observation trace, prefix `EcdhImemLoaded`,
`StepPrecondStream`, even-PC invariant, and `ExactCycleStepPrecond` + `ImgMatchesStep`
for `RtlCycleSoundness`. -/
structure EcdhExec (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) (obs : List BioObsStep) : Prop where
  io : CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs
  obs_eq : bioCoreObsTrace 0 c₀ sh₀ (nonQuantumEnvs clks) = obs
  imem_at : ∀ k ≤ clks.length,
    EcdhImemLoaded (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))).2.imems
  pre_at : ∀ k < clks.length, ∀ env,
    let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
    StepPrecondStream 0 ck shk env
  pcs_even : ∀ pc ∈ pcs, pc &&& ~~~1#32 = pc
  exact_at : ∀ (k : Nat) (hk : k < clks.length),
    let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
    let env : BioCoreEnv := { quantum := false, clkCount := clks[k] }
    ExactCycleStepPrecond 0 ck shk env ∧
    ImgMatchesStep 0 p256_ecdh_1core shk (ck.pc &&& ~~~1#32) (stepCore 0 ck shk env).1.pc

/-- Full execution judgment including the final `.hword 0x0000` clean halt trap at `0x0264#32`. -/
structure EcdhFullExec (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) (obs : List BioObsStep) : Prop where
  io : CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs
  obs_eq : bioCoreObsTrace 0 c₀ sh₀ (nonQuantumEnvs clks) = obs
  imem_at : ∀ k ≤ clks.length,
    EcdhImemLoaded (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))).2.imems
  pre_at : ∀ k < clks.length, ∀ env,
    let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
    StepPrecondStream 0 ck shk env

theorem EcdhExec.refl {c : BioCoreState} {sh : BioSharedState} (him : EcdhImemLoaded sh.imems) :
    EcdhExec c sh [] c sh [] [] [] where
  io := CoreIoExec.refl 0 c sh
  obs_eq := rfl
  imem_at := fun k hk => by cases Nat.eq_zero_of_le_zero hk; exact him
  pre_at := fun _ hk => (Nat.not_lt_zero _ hk).elim
  pcs_even := fun _ h => (List.not_mem_nil h).elim
  exact_at := fun _ hk => (Nat.not_lt_zero _ hk).elim

theorem EcdhExec.trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {clks₁ clks₂ : List (BitVec 30)} {ops₁ ops₂ : List BioIoOp}
    {pcs₁ pcs₂ : List (BitVec 32)} {obs₁ obs₂ : List BioObsStep}
    (h₁ : EcdhExec c₀ sh₀ clks₁ c₁ sh₁ ops₁ pcs₁ obs₁)
    (h₂ : EcdhExec c₁ sh₁ clks₂ c₂ sh₂ ops₂ pcs₂ obs₂) :
    EcdhExec c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) (obs₁ ++ obs₂) where
  io := h₁.io.trans h₂.io
  obs_eq := by
    have hE : nonQuantumEnvs (clks₁ ++ clks₂) = nonQuantumEnvs clks₁ ++ nonQuantumEnvs clks₂ := by
      simp [nonQuantumEnvs]
    rw [hE]
    have hA := bioCoreObsTrace_append_steps 0 c₀ sh₀ (nonQuantumEnvs clks₁) (nonQuantumEnvs clks₂)
    rw [h₁.io.run_eq] at hA
    rw [hA, h₁.obs_eq, h₂.obs_eq]
  imem_at := fun k hk => by
    by_cases hle : k ≤ clks₁.length
    · rw [List.take_append_of_le_length hle]; exact h₁.imem_at k hle
    · have hgt : clks₁.length ≤ k := by omega
      rw [List.take_append, List.take_of_length_le hgt]
      have hE : nonQuantumEnvs (clks₁ ++ clks₂.take (k - clks₁.length)) =
          nonQuantumEnvs clks₁ ++ nonQuantumEnvs (clks₂.take (k - clks₁.length)) := by
        simp [nonQuantumEnvs]
      rw [hE, bioCoreSteps_append, h₁.io.run_eq]
      exact h₂.imem_at (k - clks₁.length) (by rw [List.length_append] at hk; omega)
  pre_at := fun k hk env => by
    by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (by omega)]; exact h₁.pre_at k hlt env
    · have hge : clks₁.length ≤ k := by omega
      rw [List.take_append, List.take_of_length_le hge]
      have hE : nonQuantumEnvs (clks₁ ++ clks₂.take (k - clks₁.length)) =
          nonQuantumEnvs clks₁ ++ nonQuantumEnvs (clks₂.take (k - clks₁.length)) := by
        simp [nonQuantumEnvs]
      rw [hE, bioCoreSteps_append, h₁.io.run_eq]
      exact h₂.pre_at (k - clks₁.length) (by rw [List.length_append] at hk; omega) env
  pcs_even := fun pc hmem =>
    (List.mem_append.mp hmem).elim (h₁.pcs_even pc) (h₂.pcs_even pc)
  exact_at := fun k hk => by
    by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt]
      exact h₁.exact_at k hlt
    · have hge : clks₁.length ≤ k := by omega
      rw [List.take_append, List.take_of_length_le hge, List.getElem_append_right hge]
      have hE : nonQuantumEnvs (clks₁ ++ clks₂.take (k - clks₁.length)) =
          nonQuantumEnvs clks₁ ++ nonQuantumEnvs (clks₂.take (k - clks₁.length)) := by
        simp [nonQuantumEnvs]
      rw [hE, bioCoreSteps_append, h₁.io.run_eq]
      exact h₂.exact_at (k - clks₁.length) (by rw [List.length_append] at hk; omega)

/-- Single-step constructor for `EcdhExec`. -/
theorem EcdhExec.single {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clk : BitVec 30} {ops : List BioIoOp} {ma : Option (Bool × BitVec 32 × Nat)}
    (hio : CoreIoExec 0 c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc])
    (him0 : EcdhImemLoaded sh₀.imems) (him1 : EcdhImemLoaded sh₁.imems)
    (hpre : ∀ e : BioCoreEnv, StepPrecondStream 0 c₀ sh₀ e)
    (heven : c₀.pc &&& ~~~1#32 = c₀.pc)
    (hma : bioCoreMemAccess 0 c₀ sh₀ = ma)
    (hst : (stepCore 0 c₀ sh₀ { quantum := false, clkCount := clk }).2.2 = .stepped)
    (hex : ExactCycleStepPrecond 0 c₀ sh₀ { quantum := false, clkCount := clk })
    (himg : ImgMatchesStep 0 p256_ecdh_1core sh₀ c₀.pc c₁.pc) :
    EcdhExec c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc]
      [{ pc := c₀.pc, memAccess := ma, status := some .stepped }] where
  io := hio
  obs_eq := by
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreObsTrace, hma]
    rcases h : stepCore 0 c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c', sh', s⟩
    rw [h] at hst; subst hst; rfl
  imem_at := fun k hk => by
    cases k with
    | zero => exact him0
    | succ m =>
      have hm : m = 0 := by simp at hk; omega
      subst hm; simpa [List.take_length, hio.run_eq] using him1
  pre_at := fun k hk e => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hpre e
  pcs_even := fun pc hmem => by
    have heq := List.mem_singleton.mp hmem; subst heq; exact heven
  exact_at := fun k hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    have hst1 : (stepCore 0 c₀ sh₀ { quantum := false, clkCount := clk }).1 = c₁ := by
      have hr := hio.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr
      rcases h : stepCore 0 c₀ sh₀ { quantum := false, clkCount := clk } with ⟨c', sh', s⟩
      rw [h] at hr; exact (Prod.mk.inj hr).1
    change ExactCycleStepPrecond 0 c₀ sh₀ { quantum := false, clkCount := clk } ∧
      ImgMatchesStep 0 p256_ecdh_1core sh₀ (c₀.pc &&& ~~~1#32)
        (stepCore 0 c₀ sh₀ { quantum := false, clkCount := clk }).1.pc
    rw [heven, hst1]
    exact ⟨hex, himg⟩

/-- Convert any constant-clock `EcdhExec` directly into `RtlCycleSoundness.ExactCycleTrace`. -/
theorem EcdhExec.toExactCycleTrace {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {pcs : List (BitVec 32)} {ops : List BioIoOp} {obs : List BioObsStep}
    (clk0 : BitVec 30)
    (h : EcdhExec c₀ sh₀ (List.replicate pcs.length clk0) c₁ sh₁ ops pcs obs) :
    ExactCycleTrace 0 p256_ecdh_1core { quantum := false, clkCount := clk0 } pcs c₀ sh₀ c₁ sh₁ := by
  let env0 : BioCoreEnv := { quantum := false, clkCount := clk0 }
  suffices ∀ (k : Nat) (_hk : k ≤ pcs.length),
      let p := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))
      ExactCycleTrace 0 p256_ecdh_1core env0 (pcs.drop k) p.1 p.2 c₁ sh₁ by
    simpa [List.take_zero, List.drop_zero, nonQuantumEnvs,
      bioCoreSteps] using this 0 (Nat.zero_le _)
  intro k hk
  induction hd : pcs.length - k generalizing k with
  | zero =>
    have hkeq : k = pcs.length := by omega
    subst hkeq
    rw [List.drop_of_length_le (Nat.le_refl _)]
    have htk : (List.replicate pcs.length clk0).take pcs.length = List.replicate pcs.length clk0 :=
      List.take_of_length_le (by simp)
    dsimp only; rw [htk, h.io.run_eq]
    exact .nil c₁ sh₁
  | succ m ih =>
    have hlt : k < pcs.length := by omega
    have hlen : (List.replicate pcs.length clk0).length = pcs.length := List.length_replicate
    have hpcK := h.io.pcs_at k (by omega)
    have hexK := h.exact_at k (by omega)
    have hclkK : (List.replicate pcs.length clk0)[k]'(by omega) = clk0 := List.getElem_replicate _
    have hstepNext :
        bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs ((List.replicate pcs.length clk0).take (k + 1))) =
          let p := bioCoreSteps 0 c₀ sh₀
            (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))
          let r := stepCore 0 p.1 p.2 env0
          (r.1, r.2.1) := by
      have htk1 : (List.replicate pcs.length clk0).take (k + 1) =
          (List.replicate pcs.length clk0).take k ++ [clk0] := by
        rw [List.take_succ_eq_append_getElem (by omega), hclkK]
      rw [htk1]
      have hE : nonQuantumEnvs ((List.replicate pcs.length clk0).take k ++ [clk0]) =
          nonQuantumEnvs ((List.replicate pcs.length clk0).take k) ++ [env0] := by
        simp [nonQuantumEnvs, env0]
      rw [hE, bioCoreSteps_append]
      rfl
    have hrest := ih (k + 1) (by omega) (by omega)
    dsimp only at hexK hpcK hrest ⊢
    rw [hclkK] at hexK
    rw [hstepNext] at hrest
    dsimp only at hrest
    rcases hst : stepCore 0
        (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))).1
        (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))).2
        env0 with ⟨cNext, shNext, stNext⟩
    rw [hst] at hexK hrest
    dsimp only at hexK hrest
    have hpcEven : (bioCoreSteps 0 c₀ sh₀
        (nonQuantumEnvs ((List.replicate pcs.length clk0).take k))).1.pc &&& ~~~1#32 = pcs[k] := by
      rw [hpcK]; exact h.pcs_even _ (List.getElem_mem hlt)
    rw [List.drop_eq_getElem_cons hlt]
    have hnext : match pcs.drop (k + 1) with | [] => True | pc2 :: _ => cNext.pc = pc2 := by
      by_cases hk1 : k + 1 < pcs.length
      · rw [List.drop_eq_getElem_cons hk1]
        have hpcK1 := h.io.pcs_at (k + 1) (by omega)
        rw [hstepNext] at hpcK1
        dsimp only at hpcK1
        rw [hst] at hpcK1
        exact hpcK1
      · rw [List.drop_of_length_le (by omega)]
        trivial
    exact .cons hpcEven hexK.1 hst (hpcEven ▸ hexK.2) hnext hrest

/-! ## 2. Master Pure-Kraken Bridge (`ecdhExec_of_eventually_pred`) -/

/-- `dmem` domain invariant for `p256_ecdh_1core`: every byte in `dmem` lies in `[0x0bf0, 0x1000)`
(strictly disjoint from `.text` `[0x0000, 0x0bf0)` and inside 4 KiB BIO SRAM). -/
def EcdhDmemDom (dm : Mem 32) : Prop :=
  ∀ a : BitVec 32, a ∈ dm → 0x0bf0 ≤ a.toNat ∧ a.toNat < 0x1000

private theorem routeAddr_local_lt (cfg : FilterConfig) {a : BitVec 32} (h : a.toNat < 0x1000) :
    routeAddr cfg a = .localRam ((a &&& ~~~3#32).extractLsb' 2 10) := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold routeAddr; dsimp only; rw [htop]; rfl

theorem bioWriteMasked_preserves_ecdhImem (sh : BioSharedState)
    (addr wdata : BitVec 32) (strb : BitVec 4)
    (hlo : 0x0d30 ≤ addr.toNat) (hhi : addr.toNat < 0x1000) :
    (bioWriteMasked 0 sh addr wdata strb).extMem = sh.extMem ∧
    (∀ i : Nat, i < 836 →
      ((bioWriteMasked 0 sh addr wdata strb).imems.get 0).readWord (BitVec.ofNat 10 i) =
        (sh.imems.get 0).readWord (BitVec.ofNat 10 i)) ∧
    (∀ a : BitVec 32, a.toNat < 0x0d30 →
      bioReadWord32 0 (bioWriteMasked 0 sh addr wdata strb) a = bioReadWord32 0 sh a) := by
  have hrt := routeAddr_local_lt sh.filter hhi
  have hwidx : ((addr &&& ~~~3#32).extractLsb' 2 10).toNat ≥ 844 := by wnf_omega
  have hEqW : ∀ w : BitVec 10, w.toNat < 844 →
      ((bioWriteMasked 0 sh addr wdata strb).imems.get 0).readWord w =
        (sh.imems.get 0).readWord w := fun w hw => by
    unfold bioWriteMasked; rw [hrt]
    dsimp only; rw [Vec4.get_set_same]
    unfold WordMem.writeMasked; split
    · rfl
    · exact WordMem.readWord_writeWord_ne _
        (fun heq => by have := congrArg BitVec.toNat heq; omega) _
  refine ⟨by
    unfold bioWriteMasked; rw [hrt], fun i hi => hEqW (BitVec.ofNat 10 i) (by
      simp only [BitVec.toNat_ofNat]; omega), fun a ha => ?_⟩
  unfold bioReadWord32
  rw [show (bioWriteMasked 0 sh addr wdata strb).filter = sh.filter by
        unfold bioWriteMasked; rw [hrt],
    routeAddr_local_lt sh.filter (by omega)]
  exact hEqW _ (by wnf_omega)

private theorem isRv32eScratch_not_bio {r : Reg} (h : isRv32eScratchReg r = true) :
    r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧
    r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x30 := by
  cases r <;> first
    | exact absurd h (by decide)
    | exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide⟩

theorem bioFetchHalf_3054 {sh : BioSharedState} (him : EcdhImemLoaded sh.imems) :
    bioFetchHalf 0 sh 3054#32 = 0#16 := by
  unfold bioFetchHalf bioReadHalf
  rw [imem_readWord_eq_hws him (by decide)]
  have hb : (3054#32 : BitVec 32).getLsbD 1 = true := by decide
  rw [hb, ite_eq_left rfl]
  have h1527 : p256_ecdh_1core.textHalfwords.getD 1527 0#16 = 0#16 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [ecdhTextHws_length]; decide)]; rfl
  rw [show 2 * ((3054#32 : BitVec 32).toNat / 4) + 1 = 1527 by decide, h1527]
  generalize p256_ecdh_1core.textHalfwords.getD
    (2 * ((3054#32 : BitVec 32).toNat / 4)) 0#16 = lo
  wnf_bv

theorem bioFetchWord32_3052 {sh : BioSharedState} (him : EcdhImemLoaded sh.imems) :
    bioFetchWord32 0 sh 3052#32 = ecdhWord32At 3052#32 := by
  have hhiE : ecdhHalfAt (3052#32 + 2#32) = 0#16 := by decide +kernel
  unfold bioFetchWord32 ecdhWord32At
  rw [show bioReadHalf 0 sh 3052#32 = bioFetchHalf 0 sh 3052#32 from rfl,
    show bioReadHalf 0 sh (3052#32 + 2#32) = bioFetchHalf 0 sh 3054#32 from rfl,
    bioFetchHalf_eq_ecdhHalfAt him (by decide), bioFetchHalf_3054 him, hhiE]

theorem noQuantaRdAt_3052 {sh : BioSharedState} (him : EcdhImemLoaded sh.imems) :
    NoQuantaRdAt 0 sh 3052#32 := by
  unfold NoQuantaRdAt picoLatchedWord; dsimp only
  rw [bioFetchHalf_eq_ecdhHalfAt him (by decide), bioFetchWord32_3052 him, picoDecodeAll_eq_direct]
  decide +kernel

theorem noQuantaRdAt_3054 {sh : BioSharedState} (him : EcdhImemLoaded sh.imems) :
    NoQuantaRdAt 0 sh 3054#32 := by
  unfold NoQuantaRdAt picoLatchedWord; dsimp only
  rw [bioFetchHalf_3054 him,
    show ((3054#32 : BitVec 32).getLsbD 1 && (0#16 : BitVec 16).extractLsb' 0 2 != 3#2) = true
      by decide,
    ite_eq_left rfl, picoDecodeAll_eq_direct]
  decide +kernel

theorem noQuantaRdAt_of_validPc {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc : BitVec 32} (hv : isValidEcdhPc pc = true) : NoQuantaRdAt 0 sh pc := by
  have hv' := hv
  unfold isValidEcdhPc at hv'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv'
  by_cases hlt : pc.toNat + 2 < 3054
  · exact noQuantaRdAt_of_checkImg him hlt (ecdh1_noQuantaRd_of_valid hv)
  · have hEq : pc = 3052#32 := BitVec.eq_of_toNat_eq (by simp; omega)
    exact hEq ▸ noQuantaRdAt_3052 him

/-- Extract decoded pure-instruction metadata from `isPureEcdhPc pc = true`. -/
theorem ecdh_purePc_meta {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc : BitVec 32} (hp : isPureEcdhPc pc = true) :
    pc.toNat % 2 = 0 ∧ pc.toNat < 3054 ∧ pc.toNat ≠ 0x0264 ∧
    ∃ d,
      bioDecode (bioFetchHalf 0 sh pc) (bioFetchWord32 0 sh pc) = some d ∧
      bioWellFormedInstr d = true ∧ bioRefinableInstr d = true ∧
      isPureRv32eScratchBioInstr d = true ∧ checkEcdhPureExtra d = true ∧
      NoQuantaRdAt 0 sh pc ∧
      NoQuantaRdAt 0 sh (pc + BitVec.ofNat 32 d.size) ∧
      decodeMemAccessSpec (bioFetchHalf 0 sh pc) (bioFetchWord32 0 sh pc) =
        opMemAccessSpec d.instr.op ∧
      isRv32Int64MemOp d.instr.op = true ∧
      checkEcdhBranchSafe pc d.size d.instr.op = true ∧
      pc.toNat + d.size ≤ 3054 := by
  unfold isPureEcdhPc at hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  have hv := hp.1
  have hnio := hp.2
  have hv' := hv
  unfold isValidEcdhPc at hv'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv'
  have heven : pc.toNat % 2 = 0 := hv'.1.1
  have hlt : pc.toNat < 3054 := by omega
  have hne264 : pc.toNat ≠ 0x0264 := fun heq => by
    rw [heq] at hnio; exact absurd hnio (by decide)
  have hok := ecdh1_instrAt_ok hv
  unfold checkEcdhInstrAt at hok
  rw [show (pc.toNat == 0x0264) = false from beq_false_of_ne hne264] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hok
  cases hdec : bioDecode (ecdhHalfAt pc) (ecdhWord32At pc) with
  | none => rw [hdec] at hok; cases hok
  | some d =>
    rw [hdec] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hwf, href⟩, _⟩, hnq1⟩, hmemD⟩, hint⟩, hbr⟩, hor⟩ := hok
    have ⟨hpure, hextra⟩ : isPureRv32eScratchBioInstr d = true ∧ checkEcdhPureExtra d = true := by
      rcases hor with hio | hpe
      · rw [hnio] at hio; cases hio
      · exact hpe
    have hszLe : d.size = 2 ∨ d.size = 4 := by
      have := (bioDecode_spec hdec).2.2.1; omega
    have hpcEnd : pc.toNat + d.size ≤ 3054 := by
      rcases hszLe with h2 | h4
      · omega
      · by_cases h52 : pc.toNat = 3052
        · have hpcEq : pc = 3052#32 := BitVec.eq_of_toNat_eq (by simp [h52])
          subst hpcEq
          have h16 : ((ecdhHalfAt 3052#32).extractLsb' 0 2 == 3#2) = false := by decide +kernel
          unfold bioDecode at hdec
          rw [ite_eq_right (by rw [h16]; decide)] at hdec
          cases hd16 : decode16 .RV32 (ecdhHalfAt 3052#32) with
          | none => rw [hd16] at hdec; cases hdec
          | some ins =>
            rw [hd16] at hdec; dsimp only at hdec
            split at hdec
            · cases hdec
            · cases hdec; cases h4
        · omega
    have hfetchH : bioFetchHalf 0 sh pc = ecdhHalfAt pc := bioFetchHalf_eq_ecdhHalfAt him hlt
    have hfetchW : bioFetchWord32 0 sh pc = ecdhWord32At pc := by
      by_cases hlt52 : pc.toNat + 2 < 3054
      · exact bioFetchWord32_eq_ecdhWord32At him hlt52
      · have hpcEq : pc = 3052#32 := BitVec.eq_of_toNat_eq (by simp; omega)
        subst hpcEq; exact bioFetchWord32_3052 him
    have hnq1' : NoQuantaRdAt 0 sh (pc + BitVec.ofNat 32 d.size) := by
      by_cases hlt1 : (pc + BitVec.ofNat 32 d.size).toNat + 2 < 3054
      · exact noQuantaRdAt_of_checkImg him hlt1 hnq1
      · have hval : (pc + BitVec.ofNat 32 d.size).toNat = 3052 ∨
            (pc + BitVec.ofNat 32 d.size).toNat = 3054 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt1 ⊢; omega
        rcases hval with h52 | h54
        · have hEq : pc + BitVec.ofNat 32 d.size = 3052#32 := BitVec.eq_of_toNat_eq h52
          rw [hEq]; exact noQuantaRdAt_3052 him
        · have hEq : pc + BitVec.ofNat 32 d.size = 3054#32 := BitVec.eq_of_toNat_eq h54
          rw [hEq]; exact noQuantaRdAt_3054 him
    rw [hfetchH, hfetchW]
    exact ⟨heven, hlt, hne264, d, hdec, hwf, href, hpure, hextra,
      noQuantaRdAt_of_validPc him hv, hnq1', hmemD, hint, hbr, hpcEnd⟩

private theorem evalBioEffects_gpio_comm (g : GpioState) (s : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) :
    evalBioEffects 0 { s with gpio := g } eff =
      (evalBioEffects 0 s eff).map fun p => (p.1, { p.2 with gpio := g }) := by
  have hWr : ∀ sh a w strb, bioWriteMasked 0 { sh with gpio := g } a w strb =
      { bioWriteMasked 0 sh a w strb with gpio := g } :=
    fun sh a _ _ => by cases hr : routeAddr sh.filter a <;> simp [bioWriteMasked, hr]
  induction eff generalizing s with
  | done _ => rfl
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_rmw _ _ _ _ _ _ | undefined _ => rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () s
  | nonmem_load _ _ _ _ ih => exact ih _ _ s
  | nonmem_store _ _ _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
    split <;> try split
    all_goals (rw [hWr]; exact ih _ _)

theorem bioCoreGpioIrrel_of_pure {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) :
    BioCoreGpioIrrel 0 c sh := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  unfold opUsesOnlyRv32eScratchRegs at hop; simp only [Bool.and_eq_true] at hop
  intro env g
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed 0 c { sh with gpio := g } env hnt hnp hdec hwf]
  have hRd : ∀ r : Reg, r ≠ .x21 →
      readBioReg 0 c { sh with gpio := g } env r = readBioReg 0 c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs 0 c { sh with gpio := g } env d.instr.op =
      archEvalRegs 0 c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2 <;>
      simp only [h1, h2] at hop ⊢
    · rw [hRd _ (isRv32eScratch_not_bio hop.2).2.2.2.2.2.1]
    · rw [hRd _ (isRv32eScratch_not_bio hop.1.2).2.2.2.2.2.1]
    · rw [hRd _ (isRv32eScratch_not_bio hop.1.2).2.2.2.2.2.1,
        hRd _ (isRv32eScratch_not_bio hop.2).2.2.2.2.2.1]
  have hWr : ∀ s a w strb, bioWriteMasked 0 { s with gpio := g } a w strb =
      { bioWriteMasked 0 s a w strb with gpio := g } :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hMis : ∀ s rf rng npc op, execMisalignedFallback 0 { s with gpio := g } rf rng npc op =
      (execMisalignedFallback 0 s rf rng npc op).map fun p => (p.1, p.2.1, { p.2.2 with gpio :=
        g }) := by
    intro s rf rng npc op
    unfold execMisalignedFallback
    cases op <;> try rfl
    all_goals (simp only [bioWriteHalf, bioWriteWord32, hWr]; rfl)
  have hdp : execBioDatapathOp 0 { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g }
      (archEvalRegs 0 c sh env d.instr.op) (c.pc &&& ~~~1#32) d.instr.op d.size
      (opArchRd d.instr.op) =
      (execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 0 c sh env d.instr.op) (c.pc &&& ~~~1#32) d.instr.op d.size
        (opArchRd d.instr.op)).map
        fun p => (p.1, p.2.1, { p.2.2 with gpio := g }) := by
    unfold execBioDatapathOp
    dsimp only
    rw [evalBioEffects_gpio_comm]
    cases evalBioEffects 0 (popMaskedFifos sh (archFifoRdMask d.instr.op)) _ with
    | some _ => rfl
    | none => exact hMis _ _ _ _ _
  have hcw : ∀ s r, checkWriteBlock { s with gpio := g } env r = checkWriteBlock s env r :=
    fun _ r => by cases r <;> rfl
  have hadw : ∀ s r v, isRv32eScratchReg r = true →
      applyDeviceWrite c { s with gpio := g } r v =
        let res := applyDeviceWrite c s r v
        (res.1, { res.2 with gpio := g }) := fun s r v hr => by
    have nb := isRv32eScratch_not_bio hr
    cases r <;> first
      | rfl | exact absurd rfl nb.2.2.2.2.2.1 | exact absurd rfl nb.2.2.2.2.2.2.1
      | exact absurd rfl nb.2.2.2.2.2.2.2.1 | exact absurd rfl nb.2.2.2.2.2.2.2.2.1
      | exact absurd rfl nb.2.2.2.2.2.2.2.2.2.1
  unfold stepCoreCleanOp
  dsimp only
  rw [show checkArchReadBlock c { sh with gpio := g } d.instr.op =
      checkArchReadBlock c sh d.instr.op from rfl, hEval]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [show popMaskedFifos { sh with gpio := g } (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl, hdp]
    cases execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 0 c sh env d.instr.op) (c.pc &&& ~~~1#32) d.instr.op d.size
        (opArchRd d.instr.op) with
    | none => rfl
    | some p =>
      rcases p with ⟨nextPc, wdata?, sh2⟩
      dsimp only [Option.map]
      cases hrd : opArchRd d.instr.op with
      | none => cases wdata? <;> rfl
      | some rd =>
        cases wdata? with
        | none => rfl
        | some wdata =>
          rw [hrd] at hop
          dsimp only
          rw [hcw]
          cases checkWriteBlock sh2 env rd with
          | some _ => dsimp only; split <;> rfl
          | none =>
            dsimp only
            rw [hadw sh2 rd wdata hop.1.1]

theorem pureExtra_blocks_none {core : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr}
    (hex : checkEcdhPureExtra d = true) :
    bioFifoRdMask d = 0#4 ∧
    checkReadBlock core sh env d = none ∧
    (∀ r, d.rd = some r → checkWriteBlock sh env r = none) := by
  unfold checkEcdhPureExtra at hex
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hex
  obtain ⟨⟨⟨⟨hm0, hnq⟩, hne⟩, hrd⟩, _⟩ := hex
  refine ⟨hm0, ?_, ?_⟩
  · unfold checkReadBlock; rw [hm0, hnq, hne]; rfl
  · intro r hr
    rw [hr] at hrd
    have nb := isRv32eScratch_not_bio hrd
    cases r <;> first
      | rfl | exact absurd rfl nb.1 | exact absurd rfl nb.2.1 | exact absurd rfl nb.2.2.1
      | exact absurd rfl nb.2.2.2.1 | exact absurd rfl nb.2.2.2.2.1

theorem pureStep_store_addr_in_stack {img : ByteArray}
    {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch 0 img 0#32 core sh ks)
    (hex : checkEcdhPureExtra d = true)
    (hfd : fetchDecode Config.rv32imc img 0#32 ks.pc = some (d.size, d.instr))
    (hlok : EcdhPureLeakOk (byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks))
    {k : PicoStoreKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (hop : d.instr.op = k.toOp rs1 rs2 imm64) (env : BioCoreEnv) :
    let addr := (buildKrakenEvalRegs 0 core sh env d).get rs1 + imm64.toBitVec.setWidth 32
    0x0d30 ≤ addr.toNat ∧ addr.toNat < 0x1000 := by
  unfold checkEcdhPureExtra at hex
  simp only [Bool.and_eq_true, beq_iff_eq] at hex
  have hst := hex.2
  rw [hop] at hst
  have hregEq : ∀ {r₁ r₂ : Reg}, (r₁ == r₂) = true → isRv32eScratchReg r₂ = true → r₁ = r₂ := by
    intro r₁ r₂ h h2
    cases r₂ <;> first
      | exact absurd h2 (by decide)
      | (cases r₁ <;> first | rfl | cases h)
  have ⟨hr1, hsc⟩ : d.raddr1 = rs1 ∧ isRv32eScratchReg rs1 = true := by
    cases k <;> (
      simp only [PicoStoreKind.toOp, Bool.and_eq_true] at hst
      exact ⟨hregEq hst.1 hst.2, hst.2⟩)
  have hRead : ∀ r : Reg, isRv32eScratchReg r = true →
      readBioReg 0 core sh env r = ks.data.regs.get r := fun r hr => by
    by_cases h16 : r.toNat < 16
    · have : readBioReg 0 core sh env r = core.regs.get r := by
        cases r <;> first | rfl | exact absurd h16 (by decide)
      rw [this]; exact (hrel.regsEq r h16).symm
    · cases r with
      | x26 => exact hrel.x26Eq.symm
      | x27 => exact hrel.x27Eq.symm
      | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
  have hEvalEq : (buildKrakenEvalRegs 0 core sh env d).get rs1 = ks.data.regs.get rs1 := by
    unfold buildKrakenEvalRegs
    rw [hr1]
    have hlt0 : rs1.toNat < 16 → core.regs.toRegFile.get rs1 = ks.data.regs.get rs1 :=
      fun h => by rw [BioRegs.toRegFile_get_lt16 _ h, (hrel.regsEq rs1 h).symm]
    by_cases heq : d.raddr2 = rs1
    · rw [heq]
      by_cases h16 : rs1.toNat ≥ 16
      · have hne0 : rs1 ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
        rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hRead rs1 hsc]
      · rw [ite_eq_right h16, ite_eq_right h16]; exact hlt0 (by omega)
    · by_cases h2 : d.raddr2.toNat ≥ 16
      · rw [ite_eq_left h2, RegFile.get_set_of_ne _ heq]
        by_cases h16 : rs1.toNat ≥ 16
        · have hne0 : rs1 ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
          rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hRead rs1 hsc]
        · rw [ite_eq_right h16]; exact hlt0 (by omega)
      · rw [ite_eq_right h2]
        by_cases h16 : rs1.toNat ≥ 16
        · have hne0 : rs1 ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
          rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hRead rs1 hsc]
        · rw [ite_eq_right h16]; exact hlt0 (by omega)
  dsimp only
  rw [hEvalEq]
  unfold byteStepDelta at hlok
  rw [hfd] at hlok
  dsimp only at hlok
  have h2 := hlok.2
  rw [hop] at h2
  cases k <;> simp only [PicoStoreKind.toOp, Operation.leakEvents, Operation.ctClass,
    MemExpr.eval, ConstExpr.interp!, EcdhPureLeakOk] at h2 <;> exact h2.1

/-- Effect-tree store-address safety: every `.nonmem_store` inside `eff` writes within
`[0x0d30, 0x1000)`. -/
private def EffectsStoresInStack : Kraken.RISCV.Effects 32 → Prop
  | .done _ | .unimplemented _ | .gp_unaligned _ _ | .divide_error | .unaligned_sp _
  | .nonmem_rmw .. | @Kraken.Effects.undefined _ _ _ _ _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    EffectsStoresInStack (ok ())
  | .nonmem_load _ _ _ ret => ∀ v dm, EffectsStoresInStack (ret v dm)
  | .nonmem_store _ addr _ ret =>
    (0x0d30 ≤ addr.toNat ∧ addr.toNat < 0x1000) ∧ ∀ dm, EffectsStoresInStack (ret dm)

private theorem evalBioEffects_preserves_imem_ext {sh : BioSharedState}
    (him : EcdhImemLoaded sh.imems) {eff : Kraken.RISCV.Effects 32}
    (hsafe : EffectsStoresInStack eff) {st' : MachineState 32} {sh' : BioSharedState}
    (hev : evalBioEffects 0 sh eff = some (st', sh')) :
    EcdhImemLoaded sh'.imems ∧ sh'.extMem = sh.extMem := by
  induction eff generalizing sh with
  | done _ => cases hev; exact ⟨him, rfl⟩
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_rmw _ _ _ _ _ _ | undefined _ => cases hev
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () him hsafe hev
  | nonmem_load _ _ _ _ ih => exact ih _ _ him (hsafe _ _) hev
  | nonmem_store _ addr bs _ ih =>
    have hnd : ∀ a w s, 0x0d30 ≤ a.toNat ∧ a.toNat < 0x1000 →
        EcdhImemLoaded (bioWriteMasked 0 sh a w s).imems ∧
        (bioWriteMasked 0 sh a w s).extMem = sh.extMem := fun a w s ha =>
      ⟨fun i hi => by
        have hi836 : i < 836 := by
          change i < ecdhImemWords.length at hi; rwa [ecdhImemWords_length] at hi
        rw [(bioWriteMasked_preserves_ecdhImem sh a w s ha.1 ha.2).2.1 i hi836]
        exact him i hi,
       (bioWriteMasked_preserves_ecdhImem sh a w s ha.1 ha.2).1⟩
    have him1 : EcdhImemLoaded (if bs.length == 1 then bioWriteByte 0 sh addr (BitVec.ofBytes 8 bs)
        else if bs.length == 2 then bioWriteHalf 0 sh addr (BitVec.ofBytes 16 bs)
        else bioWriteWord32 0 sh addr (BitVec.ofBytes 32 bs)).imems ∧
        (if bs.length == 1 then bioWriteByte 0 sh addr (BitVec.ofBytes 8 bs)
        else if bs.length == 2 then bioWriteHalf 0 sh addr (BitVec.ofBytes 16 bs)
        else bioWriteWord32 0 sh addr (BitVec.ofBytes 32 bs)).extMem = sh.extMem := by
      split
      · exact hnd _ _ _ hsafe.1
      · split <;> exact hnd _ _ _ hsafe.1
    have hrest := ih _ him1.1 (hsafe.2 _) hev
    exact ⟨hrest.1, hrest.2.trans him1.2⟩

private theorem effectsStoresInStack_of_nonStore (op : Operation) (rf : RegFile 32)
    (rng : Std.Rco Int64) (kSeq : MachineData 32 → Kraken.RISCV.Effects 32)
    (kJmp : Int64 → MachineData 32 → Kraken.RISCV.Effects 32)
    (hkSeq : ∀ d, EffectsStoresInStack (kSeq d))
    (hkJmp : ∀ t d, EffectsStoresInStack (kJmp t d))
    (hns : ∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64), op ≠ k.toOp rs1 rs2 imm64)
    (hint : isRv32Int64MemOp op = true) :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    EffectsStoresInStack (op.interp Config.rv32imc rng ⟨rf, ∅, {}⟩ kSeq kJmp) := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hreq : ∀ (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32),
      EffectsStoresInStack (ok ()) →
      EffectsStoresInStack (Kraken.require_access Kraken.Effects.require_read_access a b ok) := by
    intro a b ok hok
    dsimp only [Kraken.require_access]
    split <;> exact hok
  cases op with
  | SB rs2 dst =>
    rcases dst with ⟨rs1, ce⟩
    cases ce with
    | int64 imm64 => exact absurd rfl (hns .sb rs1 rs2 imm64)
    | _ => simp [isRv32Int64MemOp] at hint
  | SH rs2 dst =>
    rcases dst with ⟨rs1, ce⟩
    cases ce with
    | int64 imm64 => exact absurd rfl (hns .sh rs1 rs2 imm64)
    | _ => simp [isRv32Int64MemOp] at hint
  | SW rs2 dst =>
    rcases dst with ⟨rs1, ce⟩
    cases ce with
    | int64 imm64 => exact absurd rfl (hns .sw rs1 rs2 imm64)
    | _ => simp [isRv32Int64MemOp] at hint
  | SD _ _ => simp [isRv32Int64MemOp] at hint
  | _ =>
    dsimp only [Operation.interp, MachineData.load, MachineData.setReg, Mem.loadInt]
    all_goals repeat (first
      | trivial
      | exact hkSeq _
      | exact hkJmp _ _
      | (split <;> try (first | trivial | exact hkSeq _ | exact hkJmp _ _))
      | (apply hreq; exact hkSeq _)
      | (apply hreq; intro _ _; exact hkSeq _)
      | (intro _ _))

theorem pureStep_preserves_imem_ext {img : ByteArray}
    {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch 0 img 0#32 core sh ks)
    (him : EcdhImemLoaded sh.imems)
    (hex : checkEcdhPureExtra d = true)
    (hint : isRv32Int64MemOp d.instr.op = true)
    (hdec : bioDecode (bioFetchHalf 0 sh (core.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (core.pc &&& ~~~1#32)) = some d)
    (hfd : fetchDecode Config.rv32imc img 0#32 ks.pc = some (d.size, d.instr))
    (hlok : EcdhPureLeakOk (byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 ks))
    (env : BioCoreEnv) :
    EcdhImemLoaded (stepCore 0 core sh env).2.1.imems ∧
    (stepCore 0 core sh env).2.1.extMem = sh.extMem := by
  have ⟨hmask0, hrb0, _⟩ := pureExtra_blocks_none (core := core) (sh := sh) (env := env) hex
  have hnoim : ∀ (s : BioSharedState) (r : Reg) (v : BitVec 32),
      (applyDeviceWrite core s r v).2.imems = s.imems ∧
      (applyDeviceWrite core s r v).2.extMem = s.extMem :=
        fun _ r _ => by cases r <;> exact ⟨rfl, rfl⟩
  have hnd : ∀ a w s, 0x0d30 ≤ a.toNat ∧ a.toNat < 0x1000 →
      EcdhImemLoaded (bioWriteMasked 0 sh a w s).imems ∧
      (bioWriteMasked 0 sh a w s).extMem = sh.extMem := fun a w s ha =>
    ⟨fun i hi => by
      have hi836 : i < 836 := by
        change i < ecdhImemWords.length at hi; rwa [ecdhImemWords_length] at hi
      rw [(bioWriteMasked_preserves_ecdhImem sh a w s ha.1 ha.2).2.1 i hi836]
      exact him i hi,
     (bioWriteMasked_preserves_ecdhImem sh a w s ha.1 ha.2).1⟩
  have hdpIm : ∀ p, execBioDatapath 0 sh (buildKrakenEvalRegs 0 core sh env d)
      (core.pc &&& ~~~1#32) d = some p →
      EcdhImemLoaded p.2.2.imems ∧ p.2.2.extMem = sh.extMem := by
    intro p hdp
    unfold execBioDatapath execBioDatapathOp at hdp
    dsimp only at hdp
    split at hdp
    · rename_i st' sh' hev
      cases hdp
      by_cases hst : ∃ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
          d.instr.op = k.toOp rs1 rs2 imm64
      · rcases hst with ⟨k, rs1, rs2, imm64, hop⟩
        have ha := pureStep_store_addr_in_stack hrel hex hfd hlok hop env
        letI : Kraken.Labels := ⟨fun _ => none⟩
        have hreqW : ∀ (a b : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32),
            EffectsStoresInStack (ok ()) →
            EffectsStoresInStack
              (Kraken.require_access Kraken.Effects.require_write_access a b ok) := by
          intro a b ok hok; dsimp only [Kraken.require_access]; split <;> exact hok
        have hsafe : EffectsStoresInStack
            (Operation.interp Config.rv32imc d.instr.op
              ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
               Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
                 BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩
              { regs := buildKrakenEvalRegs 0 core sh env d, dmem := ∅, csrs := {} }
              (fun d' => .done ⟨d',
                Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
                  BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩)
              (fun tgt d' => .done ⟨d',
                Int64.ofBitVec (((tgt.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)⟩)) := by
          rw [hop]
          have hstCase : ∀ (mw : MemWidth) (v : BitVec mw.bits),
              EffectsStoresInStack
                (if (!isAligned mw ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
                    imm64.toBitVec.setWidth 32)) = true then
                  .gp_unaligned ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
                    imm64.toBitVec.setWidth 32) mw.bytes
                else
                  Kraken.require_access Kraken.Effects.require_write_access
                    ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
                      imm64.toBitVec.setWidth 32)
                    (BitVec.ofNat 32 mw.bytes) fun _ =>
                    match Mem.loadInt (∅ : Mem 32)
                        ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
                          imm64.toBitVec.setWidth 32) mw.bytes with
                    | some _ =>
                      let dm1 := Mem.storeInt (∅ : Mem 32)
                        ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
                          imm64.toBitVec.setWidth 32) mw.bytes v.toInt
                      .done ⟨{ regs := buildKrakenEvalRegs 0 core sh env d, dmem := dm1, csrs :=
                        {} },
                        Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
                          BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩
                    | none =>
                      .nonmem_store (∅ : Mem 32)
                        ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
                          imm64.toBitVec.setWidth 32) (v.toBytes mw.bytes) fun dm' =>
                        .done ⟨{ regs := buildKrakenEvalRegs 0 core sh env d, dmem := dm', csrs :=
                          {} },
                          Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
                            BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩) := by
            intro mw v
            by_cases hal : (!isAligned mw ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
                imm64.toBitVec.setWidth 32)) = true
            · rw [ite_eq_left hal]; trivial
            · rw [ite_eq_right hal]
              apply hreqW
              cases Mem.loadInt (∅ : Mem 32) _ _ <;> first | trivial | exact ⟨ha, fun _ => trivial⟩
          cases k with
          | sb => exact hstCase .W8 _
          | sh => exact hstCase .W16 _
          | sw => exact hstCase .W32 _
        exact evalBioEffects_preserves_imem_ext him hsafe hev
      · have hns : ∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
            d.instr.op ≠ k.toOp rs1 rs2 imm64 :=
          fun k rs1 rs2 imm64 h => hst ⟨k, rs1, rs2, imm64, h⟩
        exact evalBioEffects_preserves_imem_ext him
          (effectsStoresInStack_of_nonStore d.instr.op _ _
            (fun d' => .done ⟨d', _⟩) (fun tgt d' => .done ⟨d', _⟩)
            (fun _ => trivial) (fun _ _ => trivial) hns hint) hev
    · unfold execMisalignedFallback at hdp
      cases hop : d.instr.op with
      | SH rs2 dst =>
        rcases dst with ⟨rs1, ce⟩
        cases ce with
        | int64 imm64 =>
          have ha := pureStep_store_addr_in_stack hrel hex hfd hlok (k := .sh) hop env
          rw [hop] at hdp; dsimp only [MemExpr.eval, ConstExpr.interp!] at hdp
          cases hdp; exact hnd _ _ _ ha
        | _ => simp [hop, isRv32Int64MemOp] at hint
      | SW rs2 dst =>
        rcases dst with ⟨rs1, ce⟩
        cases ce with
        | int64 imm64 =>
          have ha := pureStep_store_addr_in_stack hrel hex hfd hlok (k := .sw) hop env
          rw [hop] at hdp; dsimp only [MemExpr.eval, ConstExpr.interp!] at hdp
          cases hdp; exact hnd _ _ _ ha
        | _ => simp [hop, isRv32Int64MemOp] at hint
      | LH _ _ | LHU _ _ | LW _ _ => rw [hop] at hdp; cases hdp; exact ⟨him, rfl⟩
      | _ => rw [hop] at hdp; cases hdp
  unfold stepCore
  rw [hrel.notTrapped, hrel.noPending]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec, hrb0, hmask0, popMaskedFifos_zero]
  cases hdp : execBioDatapath 0 sh (buildKrakenEvalRegs 0 core sh env d)
      (core.pc &&& ~~~1#32) d with
  | none => exact ⟨him, rfl⟩
  | some p =>
    rcases p with ⟨_, wdata?, sh2⟩
    have him2 := hdpIm _ hdp
    cases d.rd <;> cases wdata? <;> try exact him2
    rename_i rd wdata
    dsimp only
    cases checkWriteBlock sh2 env rd with
    | none => dsimp only; rw [(hnoim sh2 rd wdata).1, (hnoim sh2 rd wdata).2]; exact him2
    | some _ => dsimp only; split <;> first | exact him2 | exact ⟨him, rfl⟩

theorem byteStepCT_step_exists {img : ByteArray} {st : MachineStateCT 32}
    {Q : MachineStateCT 32 → Prop}
    (h : byteStepCT Config.rv32imc CtProfile.bao1x img 0#32 st Q) :
    ∃ ms', byteStepRel Config.rv32imc img 0#32 st.ms ms' ∧
      Q ⟨ms', st.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 st.ms⟩ :=
  byteStepRel_exists (cfg := Config.rv32imc) (img := img) (baseAddr := 0#32) (st := st.ms) h

theorem pcInImage_of_valid {img : ByteArray} (hsz : img.size = 3054)
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 img 0#32 c sh ks)
    (hv : isValidEcdhPc c.pc = true) :
    pcInImage 0#32 img.size ks.pc := by
  unfold isValidEcdhPc at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hpcNat : ks.pc.toUInt64.toNat = c.pc.toNat := by rw [hrel.pcEq]; wnf_omega
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  refine ⟨by rw [h0, hsz]; decide, by rw [hpcNat, h0]; omega, by rw [hpcNat, hsz, h0]; omega⟩

theorem eventually_byteStepCT_leak_decomp {img : ByteArray}
    {st : MachineStateCT 32} {P : MachineState 32 → Prop} {T : LeakTrace 32}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img 0#32)
      (fun st' => P st'.ms ∧ st'.leak = T) st) :
    ∃ Ltail, T = st.leak ++ Ltail ∧
      (pcInImage 0#32 img.size st.ms.pc → Ltail = [] → P st.ms) ∧
      (∀ pc sz rest, Ltail = .fetch pc sz :: rest →
        pcInImage 0#32 img.size st.ms.pc →
        st.ms.pc.toBitVec.setWidth 32 = pc) := by
  induction hev with
  | done st hdone =>
    exact ⟨[], by simpa using hdone.2.symm, fun _ _ => hdone.1, fun _ _ _ h => nomatch h⟩
  | step st mid_p hstep _ ih =>
    obtain ⟨ms1, hr1, hmid1⟩ := byteStepCT_step_exists hstep
    obtain ⟨L1, hT1, _, _⟩ := ih
      ⟨ms1, st.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 st.ms⟩ hmid1
    refine ⟨byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 st.ms ++ L1,
      by rw [hT1, List.append_assoc], ?_, ?_⟩
    · intro hin hnil
      have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img 0#32 st.ms = [] :=
        (List.append_eq_nil_iff.mp hnil).1
      obtain ⟨_, _, _, hΔ, _⟩ := byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr1
      rw [hΔ] at hΔnil; cases hΔnil
    · intro pc sz rest heq hin
      obtain ⟨_, _, _, hΔ, _⟩ := byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr1
      rw [hΔ, List.cons_append] at heq
      exact (LeakEvent.fetch.inj (List.cons.inj heq).1).1

theorem fetchDecode_eq_of_imem {img : ByteArray}
    (hszImg : img.size = 3054)
    (hu16Img : ∀ k, k < 1527 → readU16LE img (2 * k) = p256_ecdh_1core.textHalfwords.getD k 0#16)
    {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch 0 img 0#32 core sh ks)
    (him : EcdhImemLoaded sh.imems)
    (hin : pcInImage 0#32 img.size ks.pc)
    (hdec : bioDecode (bioFetchHalf 0 sh core.pc) (bioFetchWord32 0 sh core.pc) = some d)
    {sz : Nat} {ins : Instr}
    (hfd : fetchDecode Config.rv32imc img 0#32 ks.pc = some (sz, ins)) :
    d.size = sz ∧ d.instr = ins := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by rw [hrel.pcEq]; wnf_omega
  have hlt : core.pc.toNat < 3054 := by
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    have := hin.2.2; rw [hpcNat, hszImg, h0] at this; omega
  have heven : core.pc.toNat % 2 = 0 := by
    have :=
      hrel.pcEven; simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
    omega
  have hlo : readU16LE img core.pc.toNat = bioFetchHalf 0 sh core.pc := by
    rw [bioFetchHalf_eq_img him hlt]
    have h1 := hu16Img (core.pc.toNat / 2) (by omega)
    rw [show 2 * (core.pc.toNat / 2) = core.pc.toNat by omega] at h1
    exact h1
  unfold fetchDecode at hfd
  rw [ite_eq_left hin, hpcNat] at hfd
  have hal : core.pc.toNat % Config.rv32imc.ialign = 0 := heven
  simp only [hal, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero] at hfd
  have h2 : core.pc.toNat + 2 ≤ img.size := by rw [hszImg]; omega
  rw [ite_eq_left h2, hlo] at hfd
  by_cases h32 : ((bioFetchHalf 0 sh core.pc).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32] at hfd
    by_cases h4 : core.pc.toNat + 4 ≤ img.size
    · rw [ite_eq_left h4] at hfd
      have hw32 : readU32LE img core.pc.toNat = bioFetchWord32 0 sh core.pc := by
        rw [hszImg] at h4
        rw [bioFetchWord32_eq_img him (by omega)]
        unfold fetchWord32AtImg fetchHalfAtImg
        have hlo0 := hu16Img (core.pc.toNat / 2) (by omega)
        have hhi0 := hu16Img (core.pc.toNat / 2 + 1) (by omega)
        rw [show 2 * (core.pc.toNat / 2) = core.pc.toNat by omega] at hlo0
        rw [show 2 * (core.pc.toNat / 2 + 1) = core.pc.toNat + 2 by omega] at hhi0
        have hpc2 : (core.pc + 2#32).toNat / 2 = core.pc.toNat / 2 + 1 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [show readU32LE img core.pc.toNat =
          readU16LE img (core.pc.toNat + 2) ++ readU16LE img core.pc.toNat from by
            unfold readU32LE readU16LE
            generalize byteAt img (core.pc.toNat + 3) = b3
            generalize byteAt img (core.pc.toNat + 2) = b2
            generalize byteAt img (core.pc.toNat + 1) = b1
            generalize byteAt img core.pc.toNat = b0; wnf_bv]
        rw [hhi0, hlo0, hpc2]
      rw [hw32, show Config.rv32imc.hasExt32 = false from rfl] at hfd
      dsimp only at hfd
      unfold bioDecode at hdec; rw [ite_eq_left h32] at hdec
      cases hd32 : decode32 .RV32 (bioFetchWord32 0 sh core.pc) with
      | none => rw [hd32] at hfd; cases hfd
      | some ins0 =>
        rw [hd32] at hfd hdec; dsimp only at hfd hdec
        cases hfd
        split at hdec <;> cases hdec; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h4] at hfd; cases hfd
  · rw [ite_eq_right h32] at hfd
    unfold bioDecode at hdec; rw [ite_eq_right h32] at hdec
    cases hd16 : decode16 .RV32 (bioFetchHalf 0 sh core.pc) with
    | none => simp [hd16] at hfd
    | some ins0 =>
      simp only [↓reduceIte, hd16] at hfd
      cases hfd
      rw [hd16] at hdec; dsimp only at hdec
      split at hdec <;> cases hdec; exact ⟨rfl, rfl⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
