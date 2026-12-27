/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.StreamCert
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.MainLoop
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Full `BioIsa.stepCore` Driver for `p256_verify_1core` (`Verify1Bio.Driver`)

Chains the complete linked binary `p256_verify_1core` (`0x0000..0x0b9a`) directly over
`BioIsa.stepCore` with full `StepPrecondStream` discharge at every step:
1. `_start` (`0x000..0x004`) + `main` prologue (`0x9e4..0x9ea`) — 5 pure steps,
2. 40-word FIFO 0 pop loop (`0x9ee..0x9f6`) — 200 steps (`40 × (1 IO pop + 4 pure)`),
3. Start cycle counter read & stack spill (`0x9f8..0x9fa`) — 2 steps (Stage 1 = `207` steps),
4. Pure P-256 ECDSA verify body `main_pure_spec` (`0x9fe..0xb8e`) — `N_main` pure steps,
5. End cycle counter read, delta, FIFO 2/3 pushes, and `0x0000` halt trap (`0xb8e..0x0b9a`) —
   6 steps (Stage 2 = `N_main + 6` steps).

Exports **ZERO Kraken types** in public theorem signatures (`p256_verify_1core_twoStage` and
`p256_verify_1core_exec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Pure Shared-State Framing & Two-Stage `qPicoRv32` Lift (ZERO Kraken Types) -/

/-- Shared-state preservation outside core `cid`'s local RAM and FIFOs (preserving GPIO, events,
filter, IRQ config, all external BDMA memory `≥ 0x1000`, and all other cores' local IMEMs). -/
def VerifySharedFrame (cid : CoreId) (sh₀ sh₁ : BioSharedState) : Prop :=
  sh₁.gpio = sh₀.gpio ∧
  sh₁.eventBits = sh₀.eventBits ∧
  sh₁.fifoEvents = sh₀.fifoEvents ∧
  sh₁.filter = sh₀.filter ∧
  sh₁.irqCfg = sh₀.irqCfg ∧
  (∀ w : BitVec 30, 1024 ≤ w.toNat → sh₁.extMem.readWord w = sh₀.extMem.readWord w) ∧
  (∀ other : CoreId, other ≠ cid → sh₁.imems.get other = sh₀.imems.get other)

theorem VerifySharedFrame.refl (cid : CoreId) (sh : BioSharedState) :
    VerifySharedFrame cid sh sh :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem VerifySharedFrame.trans {cid : CoreId} {s0 s1 s2 : BioSharedState}
    (h1 : VerifySharedFrame cid s0 s1) (h2 : VerifySharedFrame cid s1 s2) :
    VerifySharedFrame cid s0 s2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   fun w hw => (h2.2.2.2.2.2.1 w hw).trans (h1.2.2.2.2.2.1 w hw),
   fun o ho => (h2.2.2.2.2.2.2 o ho).trans (h1.2.2.2.2.2.2 o ho)⟩

/-- Little-endian natural number value of a list of 32-bit words (pure, zero Kraken imports). -/
def words32Nat : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * words32Nat ws

private theorem words32Nat_eq_evalWords32 : ∀ ws : List (BitVec 32), words32Nat ws = evalWords32 ws
  | [] => rfl
  | w :: ws => by
    simp only [words32Nat, evalWords32, List.map_cons, LimbGrind.evalRadix,
      words32Nat_eq_evalWords32 ws]

/-- Convert 8 little-endian 32-bit words into a 32-byte big-endian ECDSA scalar/coordinate. -/
def words8ToBe32 (ws : List (BitVec 32)) : List UInt8 :=
  ecdsaNatToBe32 (words32Nat ws)

private theorem streamSampleAligned_append (envs : Nat → BioCoreEnv) :
    ∀ (e1 e2 : List BioCoreEnv) (t0 K1 K2 : Nat),
      StreamSampleAligned envs t0 K1 e1 →
      StreamSampleAligned envs (t0 + K1) K2 e2 →
      StreamSampleAligned envs t0 (K1 + K2) (e1 ++ e2)
  | [], e2, t0, K1, K2, h1, h2 => by
    simp only [StreamSampleAligned] at h1
    subst h1
    simpa only [List.nil_append, Nat.add_zero, Nat.zero_add] using h2
  | e :: rest, e2, t0, K1, K2, h1, h2 => by
    rcases h1 with ⟨k1, tRd, tWb, hk1, hle, htr1, htr2, hwb, heq, hrest⟩
    refine ⟨k1, tRd, tWb, hk1, by omega, htr1, htr2, hwb, heq, ?_⟩
    have hadd : K1 + K2 - k1 = (K1 - k1) + K2 := by omega
    rw [hadd]
    exact streamSampleAligned_append envs rest e2 (t0 + k1) (K1 - k1) K2 hrest
      (by rwa [Nat.add_assoc, Nat.add_sub_of_le hle])

private theorem bioCoreSteps_append_drv (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e1 e2 : List BioCoreEnv) :
    bioCoreSteps cid c sh (e1 ++ e2) =
      let (c1, sh1) := bioCoreSteps cid c sh e1
      bioCoreSteps cid c1 sh1 e2 := by
  induction e1 generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    dsimp only [List.cons_append, bioCoreSteps]
    exact ih _ _

private theorem verifyBioExecPure_stepPrecond_at {cid c sh c' sh' envs}
    (h : VerifyBioExecPure cid c sh c' sh' envs) :
    ∀ (k : Nat) (_hk : k < envs.length) (e : BioCoreEnv),
      let (ck, shk) := bioCoreSteps cid c sh (envs.take k)
      StepPrecondStream cid ck shk e := by
  induction h with
  | nil => intro k hk; cases hk
  | step hpre hst _ ih =>
    intro k hk e
    cases k with
    | zero => exact hpre e
    | succ m =>
      dsimp only [List.take_succ_cons, bioCoreSteps]
      rw [hst]
      exact ih m (Nat.lt_of_succ_lt_succ hk) e

private theorem verifyBioExecPure_to_bioCoreSteps_fn {cid c sh c' sh' envs}
    (h : VerifyBioExecPure cid c sh c' sh' envs) :
    bioCoreSteps cid c sh envs = (c', sh') := by
  induction h with
  | nil => rfl
  | step _ hst _ ih =>
    dsimp only [bioCoreSteps]
    rw [hst]
    exact ih

private theorem verifyBioExec_stepPrecond_at_drv {cid c sh c' sh' envs}
    (h : VerifyBioExec cid c sh c' sh' envs) :
    ∀ (k : Nat) (_hk : k < envs.length) (e : BioCoreEnv),
      let (ck, shk) := bioCoreSteps cid c sh (envs.take k)
      StepPrecondStream cid ck shk e := by
  induction h with
  | nil => intro k hk; cases hk
  | step hpre hst _ ih =>
    intro k hk e
    cases k with
    | zero => exact hpre e
    | succ m =>
      dsimp only [List.take_succ_cons, bioCoreSteps]
      rw [hst]
      exact ih m (Nat.lt_of_succ_lt_succ hk) e
  | trapStep hpre _ =>
    intro k hk e
    cases k with
    | zero => exact hpre e
    | succ m => simp at hk

/-- Two-stage streaming `qPicoRv32` lift discharging `StepPrecondStream` when Stage 2's step count
`N₂` may depend on Stage 1's sampled clock environment `e1`, while Stage 2 itself has fixed step
count `N₂` independent of Stage 2's `e2`. -/
theorem qPicoRv32_of_twoStage_verifyBioExec
    {cid : CoreId} {N₁ : Nat}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {fC1 : List BioCoreEnv → BioCoreState} {fS1 : List BioCoreEnv → BioSharedState}
    {Post : List BioCoreEnv → List BioCoreEnv → BioCoreState → BioSharedState → Prop}
    (hStage1 : ∀ e1 : List BioCoreEnv, e1.length = N₁ →
      VerifyBioExecPure cid core₀ shared₀ (fC1 e1) (fS1 e1) e1)
    (hStage2 : ∀ e1 : List BioCoreEnv, e1.length = N₁ →
      ∃ (N₂ : Nat) (fC2 : List BioCoreEnv → BioCoreState) (fS2 : List BioCoreEnv → BioSharedState),
        ∀ e2 : List BioCoreEnv, e2.length = N₂ →
          VerifyBioExec cid (fC1 e1) (fS1 e1) (fC2 e2) (fS2 e2) e2 ∧
          (fC2 e2).trapped = true ∧
          Post e1 e2 (fC2 e2) (fS2 e2))
    (q : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q core₀ shared₀) :
    ∃ (e1 e2 : List BioCoreEnv) (K : Nat) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      e1.length = N₁ ∧
      K ≥ (e1 ++ e2).length ∧
      StreamSampleAligned envs t0 K (e1 ++ e2) ∧
      runPicoCoreStream cid q shared₀ envs readys t0 K = (q', sh') ∧
      bioCoreSteps cid core₀ shared₀ (e1 ++ e2) = (c', sh') ∧
      VerifyBioExec cid core₀ shared₀ c' sh' (e1 ++ e2) ∧
      CoreBoundaryRel cid q' c' sh' ∧
      c'.trapped = true ∧
      Post e1 e2 c' sh' := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ (pre : List BioCoreEnv), bioCoreSteps cid core₀ shared₀ pre = (c, sh)
  have hInv0 : Inv core₀ shared₀ := ⟨[], rfl⟩
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh' := by
    rintro c sh tRd tWb ⟨pre, hpre⟩
    dsimp only
    let stepEnv : BioCoreEnv :=
      { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    refine ⟨pre ++ [stepEnv], ?_⟩
    rw [bioCoreSteps_append_drv, hpre]
    rfl
  have hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t) := by
    rintro c sh t ⟨pre, hpre⟩
    by_cases hlt1 : pre.length < N₁
    · let full1 := pre ++ List.replicate (N₁ - pre.length) ({} : BioCoreEnv)
      have hf1L : full1.length = N₁ := by simp [full1]; omega
      have he1 := hStage1 full1 hf1L
      have htk : full1.take pre.length = pre := by simp [full1]
      have hsp := verifyBioExecPure_stepPrecond_at he1 pre.length (by omega) (envs t)
      rw [htk] at hsp
      dsimp only at hsp
      rw [hpre] at hsp
      exact hsp
    · let e1 := pre.take N₁
      let tail := pre.drop N₁
      have he1L : e1.length = N₁ := by simp [e1]; omega
      have hsplit : pre = e1 ++ tail := (List.take_append_drop N₁ pre).symm
      have he1 := hStage1 e1 he1L
      have hrun1 := verifyBioExecPure_to_bioCoreSteps_fn he1
      rw [hsplit, bioCoreSteps_append_drv, hrun1] at hpre
      dsimp only at hpre
      obtain ⟨N₂, fC2, fS2, hs2⟩ := hStage2 e1 he1L
      by_cases hlt2 : tail.length < N₂
      · let full2 := tail ++ List.replicate (N₂ - tail.length) ({} : BioCoreEnv)
        have hf2L : full2.length = N₂ := by simp [full2]; omega
        have ⟨he2, _, _⟩ := hs2 full2 hf2L
        have htk : full2.take tail.length = tail := by simp [full2]
        have hsp := verifyBioExec_stepPrecond_at_drv he2 tail.length (by omega) (envs t)
        rw [htk] at hsp
        dsimp only at hsp
        rw [hpre] at hsp
        exact hsp
      · let e2 := tail.take N₂
        let rem := tail.drop N₂
        have he2L : e2.length = N₂ := by simp [e2]; omega
        have ⟨he2, htr2, _⟩ := hs2 e2 he2L
        have hrun2 := he2.to_bioCoreSteps_fn
        have hstay : ∀ (xs : List BioCoreEnv) (cx : BioCoreState) (shx : BioSharedState),
            cx.trapped = true → bioCoreSteps cid cx shx xs = (cx, shx) := by
          intro xs
          induction xs with
          | nil => intro _ _ _; rfl
          | cons e rest ih =>
            intro cx shx htr
            dsimp only [bioCoreSteps]
            rw [stepCore_trapped_idempotent cid cx shx e htr]
            exact ih cx shx htr
        have htsplit : tail = e2 ++ rem := (List.take_append_drop N₂ tail).symm
        rw [htsplit, bioCoreSteps_append_drv, hrun2] at hpre
        dsimp only at hpre
        rw [hstay rem _ _ htr2] at hpre
        cases hpre
        unfold StepPrecondStream StepPrecond
        simp [htr2]
  obtain ⟨K1, e1, q1, hK1, he1L, halign1, hrun1, hrel1⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream cid q core₀ shared₀ envs readys t0 N₁ hlive hrel
      Inv hInv0 hInvPre hInvNext
  have hEx1 := hStage1 e1 he1L
  have hfn1 := verifyBioExecPure_to_bioCoreSteps_fn hEx1
  rw [hfn1] at hrun1 hrel1
  obtain ⟨N₂, fC2, fS2, hs2⟩ := hStage2 e1 he1L
  obtain ⟨K2, e2, q2, hK2, he2L, halign2, hrun2, hrel2⟩ :=
    qPicoRv32_of_verifyBioExec_family (cid := cid) (N := N₂) (core₀ := fC1 e1) (shared₀ := fS1 e1)
      (fCore := fC2) (fShared := fS2) (fun e2 h => let r := hs2 e2 h; ⟨r.1, r.2.1⟩)
      q1 envs readys (t0 + K1) hlive hrel1
  have ⟨hEx2, hTr2, hPost2⟩ := hs2 e2 he2L
  have hExAll : VerifyBioExec cid core₀ shared₀ (fC2 e2) (fS2 e2) (e1 ++ e2) :=
    hEx1.transExec hEx2
  refine ⟨e1, e2, K1 + K2, q2, fC2 e2, fS2 e2, he1L, by simp [he1L, he2L]; omega,
    streamSampleAligned_append envs e1 e2 t0 K1 K2 halign1 halign2, ?_, hExAll.to_bioCoreSteps_fn,
    hExAll, hrel2, hTr2, hPost2⟩
  rw [runPicoCoreStream_add, hrun1]
  exact hrun2

/-! ## 2. Lifting `Eventually verifyStep` to `VerifyBioExecPure` -/

private theorem verify1_dmem_dom_of_mem_At (ws : List (BitVec 32)) (hL : ws.length = 281) :
    ∀ a : BitVec 32, a ∈ (words32ToBytes ws).At 0x0b9c#32 ↔
      0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000 := by
  intro a
  rw [_root_.mem_At_iff, words32ToBytes_length, hL]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0b9c#32 : BitVec 32).toNat = 0x0b9c from rfl]
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨a.toNat - 0x0b9c, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (0x0b9c#32 : BitVec 32).toNat = 0x0b9c from rfl]
    omega

private theorem verifyTextLoaded_preserved {cid : CoreId} {dmem : Mem 32}
    {sh₀ sh₁ : BioSharedState}
    (hdom : ∀ a : BitVec 32, a ∈ dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000)
    (hoff : bioOffDmemPreserved cid dmem sh₀ sh₁)
    (htxt : VerifyTextLoaded cid sh₀) : VerifyTextLoaded cid sh₁ := by
  intro i hi
  rw [hoff.2.1 (BitVec.ofNat 10 i) ?_]
  · exact htxt i hi
  · intro k hk hmem
    have hbd := (hdom _).mp hmem
    have htoNat : ((0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k).toNat = 4 * i + k := by
      have hi10 : i < 1024 := by omega
      have hk4 : k < 4 := hk
      wnf_omega
    omega

private theorem int64_toUInt64_toNat_zeroExtend (x : BitVec 32) :
    (Int64.ofBitVec (x.zeroExtend 64)).toUInt64.toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 64 :=
    Nat.lt_trans x.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 32 < 64))
  simp only [Int64.ofBitVec, UInt64.toNat, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hlt]

private theorem int64_ofNat_eq_zeroExtend {n : Nat} (hn : n < 2 ^ 32) :
    Int64.ofNat n = Int64.ofBitVec ((BitVec.ofNat 32 n).zeroExtend 64) := by
  have h64 : n < 2 ^ 64 :=
    Nat.lt_trans hn (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 32 < 64))
  apply congrArg Int64.ofBitVec
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt h64]

private theorem bv32_and_not1_of_lsb_false {x : BitVec 32} (h : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by wnf_bv

private theorem lt_pow32_of_lt_4096 {n : Nat} (h : n < 4096) : n < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (show n < 2 ^ 12 by omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 12 ≤ 32))

private theorem bv32_add_imm4_drv (base : BitVec 32) (k : Nat) :
    base + BitVec.ofNat 32 (4 * k) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, show (4 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 4 by decide,
    ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]

private theorem store_addr_in_dmem_of_byteStep1
    {img : ByteArray} {ks : MachineState 32} {Q : MachineState 32 → Prop}
    {cid : CoreId} {c : BioCoreState} {sh : BioSharedState} {e : BioCoreEnv}
    {off : Nat} {d : DecodedBioInstr} {k : PicoStoreKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (himg : img = verify1TextImg)
    (hrel : BioKrakenRelScratch cid img 0#32 c sh ks)
    (htxt : VerifyTextLoaded cid sh)
    (hpcBv : c.pc = BitVec.ofNat 32 off) (heven : off % 2 = 0) (hbnd : off + 4 ≤ 2970)
    (hin : pcInImage 0#32 img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img 0#32 ks Q)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true)
    (hop : d.instr.op = k.toOp rs1 rs2 imm64) :
    ((buildKrakenEvalRegs cid c sh e d).get rs1 + imm64.toBitVec.setWidth 32) ∈ ks.data.dmem := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = off := by
    rw [hrel.pcEq, int64_toUInt64_toNat_zeroExtend, hpcBv, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_pow32_of_lt_4096 (by omega))
  have hpcEven : c.pc &&& ~~~1#32 = c.pc := bv32_and_not1_of_lsb_false hrel.pcEven
  rw [hpcEven, hpcBv, bioFetchHalf_verify_text cid sh htxt off (by omega),
    bioFetchWord32_verify_text cid sh htxt off (by omega) (by omega)] at hdec
  have hfdEq := fetchDecode_verify1TextImg_eq heven hbnd
  have hpcK : ks.pc = Int64.ofNat off := by
    rw [hrel.pcEq, hpcBv]
    exact (int64_ofNat_eq_zeroExtend (lt_pow32_of_lt_4096 (by omega))).symm
  rw [himg, hpcK, hfdEq] at hfd
  have hloEq : verifyHwAt off = chunkedHwAt verify1Chunks (off / 2) := by
    unfold verifyHwAt; rw [ite_eq_left (by omega : off / 2 < 1485)]
  have hhiEq : verifyHwAt (off + 2) = chunkedHwAt verify1Chunks (off / 2 + 1) := by
    unfold verifyHwAt; rw [show (off + 2) / 2 = off / 2 + 1 by omega, ite_eq_left (by omega)]
  have hmatch : d.size = sz ∧ d.instr = ins := by
    unfold chunkedFetch at hfd
    unfold bioDecode verifyW32At at hdec
    rw [hloEq, hhiEq] at hdec
    by_cases h32 : ((chunkedHwAt verify1Chunks (off / 2)).extractLsb' 0 2 == 3#2) = true
    · rw [ite_eq_left h32] at hfd hdec
      cases hd32 : decode32 .RV32 (chunkedHwAt verify1Chunks (off / 2 + 1) ++
          chunkedHwAt verify1Chunks (off / 2)) with
      | none => rw [hd32] at hfd; cases hfd
      | some ins0 =>
        rw [hd32] at hfd hdec
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfd
        rcases hfd with ⟨rfl, rfl⟩
        dsimp only at hdec
        split at hdec
        · cases hdec
        · simp only [Option.some.injEq] at hdec; subst hdec; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h32] at hfd hdec
      cases hd16 : decode16 .RV32 (chunkedHwAt verify1Chunks (off / 2)) with
      | none => rw [hd16] at hfd; cases hfd
      | some ins0 =>
        rw [hd16] at hfd hdec
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfd
        rcases hfd with ⟨rfl, rfl⟩
        dsimp only at hdec
        split at hdec
        · cases hdec
        · simp only [Option.some.injEq] at hdec; subst hdec; exact ⟨rfl, rfl⟩
  have hs1Pure : isRv32eScratchReg rs1 = true := by
    have hpOp := ((Bool.and_eq_true _ _).mp hpure).2
    unfold opUsesOnlyRv32eScratchRegs at hpOp
    rw [hop] at hpOp
    cases k <;> simp [PicoStoreKind.toOp, opSrcRegs] at hpOp <;> exact hpOp.1.2
  have hread : readBioReg cid c sh e rs1 = ks.data.regs.get rs1 := by
    cases rs1 <;> first
      | exact absurd hs1Pure (by decide)
      | (dsimp only [readBioReg]; exact (RegFile.get_x0 _).symm)
      | (dsimp only [readBioReg]; exact hrel.x26Eq.symm)
      | (dsimp only [readBioReg]; exact hrel.x27Eq.symm)
      | (dsimp only [readBioReg]; refine (hrel.regsEq _ ?_).symm; decide)
  have hr1Match : d.raddr1 = rs1 := by
    have hpm := (bioDecode_spec hdec).2.1.1 rs1
    rw [hop] at hpm
    exact (hpm (by cases k <;> rfl)).1
  have hbuildEq : (buildKrakenEvalRegs cid c sh e d).get rs1 = ks.data.regs.get rs1 := by
    unfold buildKrakenEvalRegs
    dsimp only
    by_cases h0 : rs1 = .x0
    · subst h0; rw [RegFile.get_x0, RegFile.get_x0]
    · by_cases h16 : rs1.toNat ≥ 16
      · by_cases h2 : d.raddr2 = rs1
        · rw [h2, ite_eq_left h16, RegFile.get_set_same _ h0]; exact hread
        · by_cases h2ge : d.raddr2.toNat ≥ 16
          · rw [ite_eq_left h2ge, RegFile.get_set_of_ne _ h2, hr1Match,
              ite_eq_left h16, RegFile.get_set_same _ h0]; exact hread
          · rw [ite_eq_right h2ge, hr1Match, ite_eq_left h16, RegFile.get_set_same _ h0]
            exact hread
      · have hlt16 : rs1.toNat < 16 := by omega
        have hbase : c.regs.toRegFile.get rs1 = ks.data.regs.get rs1 := by
          rw [BioRegs.toRegFile_get_lt16 _ hlt16, ← hrel.regsEq rs1 hlt16]
        by_cases h2ge : d.raddr2.toNat ≥ 16
        · have hne2 : d.raddr2 ≠ rs1 := fun h => by subst h; omega
          rw [ite_eq_left h2ge, RegFile.get_set_of_ne _ hne2, hr1Match,
            ite_eq_right h16]; exact hbase
        · rw [ite_eq_right h2ge, hr1Match, ite_eq_right h16]; exact hbase
  rw [hbuildEq]
  have hins : ins = ⟨k.toOp rs1 rs2 imm64⟩ := by
    cases ins with
    | mk op =>
      have h1 : op = d.instr.op := congrArg Instr.op hmatch.2.symm
      rw [h1, hop]
  rw [hins] at hexec
  have hloadSome : ∃ (n : Nat) (i0 : Int), n > 0 ∧
      Mem.loadInt ks.data.dmem (ks.data.regs.get rs1 + imm64.toBitVec.setWidth 32) n = some i0 := by
    have hreq : ∀ {addr len : BitVec 32} {k0 : Unit → Effects 32},
        effectsReach ks' (Kraken.require_access .require_write_access addr len k0) →
        effectsReach ks' (k0 ()) := by
      intro addr len k0 h
      unfold Kraken.require_access at h
      dsimp only at h
      split at h <;> exact h
    have hstore_reach : ∀ {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
        {ret : MachineData 32 → Effects 32},
        effectsReach ks' (ks.data.store addr v ret) →
        ∃ i0, ks.data.dmem.loadInt addr mw.bytes = some i0 := by
      intro mw addr v ret h
      unfold MachineData.store at h
      by_cases hal : (!isAligned mw addr) = true
      · rw [ite_eq_left hal] at h; cases h
      · rw [ite_eq_right hal] at h
        have h1 := hreq h
        cases hld : ks.data.dmem.loadInt addr mw.bytes with
        | none => rw [hld] at h1; cases h1
        | some i0 => exact ⟨i0, rfl⟩
    cases k <;> (
      dsimp only [PicoStoreKind.toOp, execDecoded, Instr.interp, Operation.interp, Config.rv32imc,
        MemExpr.eval, ConstExpr.interp!, effectsReach] at hexec
      obtain ⟨i0, hld⟩ := hstore_reach hexec
      exact ⟨_, i0, by decide, hld⟩)
  obtain ⟨n, i0, hn, hld⟩ := hloadSome
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, Option.map_eq_some_iff] at hld
  obtain ⟨bs, hbs, _⟩ := hld
  cases n with
  | zero => cases hn
  | succ m =>
    simp only [List.range_succ_eq_map, List.map_cons, List.mapM_cons, id_eq,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hbs
    obtain ⟨b0, hb0, _, _, _⟩ := hbs
    rw [BitVec.add_zero, Std.ExtHashMap.get?_eq_getElem?] at hb0
    exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hb0]; rfl)

/-- Single-step lifter from `verifyStep ks Q` to a 1-step `VerifyBioExecPure cid c sh c' sh' [e]`.
  -/
private theorem verifyStep1_to_bioExecPure
    {cid : CoreId} {Q : MachineState 32 → Prop}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hstep : verifyStep ks Q)
    (hrel : BioKrakenRelScratch cid verify1TextImg 0#32 c sh ks)
    (htxt : VerifyTextLoaded cid sh)
    (hdom : ∀ a : BitVec 32, a ∈ ks.data.dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ e : BioCoreEnv, VerifyBioExecPure cid c sh c' sh' [e]) ∧
      BioKrakenRelScratch cid verify1TextImg 0#32 c' sh' ks' ∧
      VerifyTextLoaded cid sh' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000) ∧
      sh'.fifos = sh.fifos ∧
      VerifySharedFrame cid sh sh' ∧
      Q ks' := by
  obtain ⟨heven, hbnd, hpure, hbyte⟩ := hstep
  let off := ks.pc.toUInt64.toNat
  have hpcNat : off = c.pc.toNat := by
    dsimp only [off]; rw [hrel.pcEq]; exact int64_toUInt64_toNat_zeroExtend c.pc
  have hoffLt : off < 4096 := by omega
  have hpcBv : c.pc = BitVec.ofNat 32 off := by
    apply BitVec.eq_of_toNat_eq
    rw [← hpcNat, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (lt_pow32_of_lt_4096 hoffLt)).symm
  have hszImg : verify1TextImg.size = 2970 := verify1TextImg_size
  generalize himg : verify1TextImg = img at hrel hbyte hszImg ⊢
  have hin : pcInImage 0#32 img.size ks.pc := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hszImg, show (0#32 : BitVec 32).toNat = 0 from rfl]
      exact Nat.le_of_lt (lt_pow32_of_lt_4096 (by decide))
    · simp [BitVec.toNat_ofNat]
    · change off < (0#32 : BitVec 32).toNat + img.size
      rw [hszImg, show (0#32 : BitVec 32).toNat = 0 from rfl]; omega
  have hpcEven : c.pc &&& ~~~1#32 = c.pc := bv32_and_not1_of_lsb_false hrel.pcEven
  have hbio : match bioDecode (bioFetchHalf cid sh c.pc) (bioFetchWord32 cid sh c.pc) with
      | some d => isPureRv32eScratchBioInstr d = true
      | none => False := by
    have hfh : bioFetchHalf cid sh c.pc = verifyHwAt off := by
      rw [hpcBv]; exact bioFetchHalf_verify_text cid sh htxt off (by omega)
    have hfw : bioFetchWord32 cid sh c.pc = verifyW32At off := by
      rw [hpcBv]; exact bioFetchWord32_verify_text cid sh htxt off (by omega) (by omega)
    rw [hfh, hfw]
    have hkLt : off / 2 < 1485 := by omega
    have hloEq : verifyHwAt off = chunkedHwAt verify1Chunks (off / 2) := by
      unfold verifyHwAt; rw [ite_eq_left hkLt]
    unfold chunkedPure at hpure
    rw [← hloEq] at hpure
    by_cases h32 : ((verifyHwAt off).extractLsb' 0 2 == 3#2) = true
    · rw [ite_eq_left h32] at hpure
      have hhiEq : verifyHwAt (off + 2) = chunkedHwAt verify1Chunks (off / 2 + 1) := by
        unfold verifyHwAt; rw [show (off + 2) / 2 = off / 2 + 1 by omega, ite_eq_left (by omega)]
      have hwEq : chunkedHwAt verify1Chunks (off / 2 + 1) ++ verifyHwAt off = verifyW32At off := by
        unfold verifyW32At; rw [hhiEq]
      rw [hwEq] at hpure
      cases hd : bioDecode (verifyHwAt off) (verifyW32At off) with
      | none => rw [hd] at hpure; cases hpure
      | some d => rw [hd] at hpure; exact hpure
    · rw [ite_eq_right h32] at hpure
      have hbd : bioDecode (verifyHwAt off) (verifyW32At off) =
          bioDecode (verifyHwAt off) (0#16 ++ verifyHwAt off) := by
        unfold bioDecode; rw [ite_eq_right h32, ite_eq_right h32]
      rw [← hbd] at hpure
      cases hd : bioDecode (verifyHwAt off) (verifyW32At off) with
      | none => rw [hd] at hpure; cases hpure
      | some d => rw [hd] at hpure; exact hpure
  have hpre : ∀ e : BioCoreEnv, StepPrecondStream cid c sh e :=
    stepPrecondStream_of_pure_verify htxt hrel.notTrapped hrel.noPending hpcBv heven hbnd hpure
      (fun d k rs1 rs2 imm64 e hdec hop => by
        have hpD : isPureRv32eScratchBioInstr d = true := by
          rw [hpcEven] at hdec; rw [hdec] at hbio; exact hbio
        exact (hdom _).mp (store_addr_in_dmem_of_byteStep1 himg.symm hrel htxt hpcBv heven hbnd
          hin hbyte hdec hpD hop))
  let env0 : BioCoreEnv := {}
  have hsim := stepCore_simulates_byteStep1_scratch (env := env0) hrel hin hbyte hbio
  obtain ⟨hst0, hfif0, hgp0, hev0, hfev0, hfil0, hirq0, hoth0, hoff0, ks1, hdom1Eq, hrel1, hQ1⟩ :=
    hsim
  rcases hres0 : stepCore cid c sh env0 with ⟨c1, sh1, st1⟩
  rw [hres0] at hst0 hfif0 hgp0 hev0 hfev0 hfil0 hirq0 hoth0 hoff0 hrel1
  dsimp only at hst0 hfif0 hgp0 hev0 hfev0 hfil0 hirq0 hoth0 hoff0 hrel1
  subst hst0
  have hdom1 : ∀ a : BitVec 32, a ∈ ks1.data.dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000 :=
    fun a => (hdom1Eq a).trans (hdom a)
  have htxt1 : VerifyTextLoaded cid sh1 := verifyTextLoaded_preserved hdom hoff0 htxt
  have hdecSome : ∃ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d ∧
      isPureRv32eScratchBioInstr d = true := by
    rw [hpcEven]
    cases hd : bioDecode (bioFetchHalf cid sh c.pc) (bioFetchWord32 cid sh c.pc) with
    | none => rw [hd] at hbio; exact hbio.elim
    | some d => rw [hd] at hbio; exact ⟨d, rfl, hbio⟩
  obtain ⟨d, hdec, hpD⟩ := hdecSome
  have hext1 : ∀ w : BitVec 30, 1024 ≤ w.toNat → sh1.extMem.readWord w = sh.extMem.readWord w := by
    intro w hw
    refine hoff0.2.2 w fun k hk hmem => ?_
    have hlt := ((hdom _).mp hmem).2
    have htoNat : ((w ++ 0#2) + BitVec.ofNat 32 k).toNat = 4 * w.toNat + k := by
      have hwLt := w.isLt
      wnf_omega
    exact absurd hlt (by omega)
  have hirrel : ∀ env : BioCoreEnv, stepCore cid c sh env = (c1, sh1, .stepped) := fun env => by
    rw [stepCore_env_irrelevant_of_pureRv32eScratch cid c sh env env0 hrel.notTrapped
      hrel.noPending hdec hpD, hres0]
  exact ⟨c1, sh1, ks1, fun e => .step hpre (hirrel e) (.nil _ _), hrel1, htxt1, hdom1, hfif0,
    ⟨hgp0, hev0, hfev0, hfil0, hirq0, hext1, hoth0⟩, hQ1⟩

/-- **One-Shot Lifter from `Eventually verifyStep` to `VerifyBioExecPure`:**
Lifts any pure `p256_verify_1core` `Eventually verifyStep` derivation into `VerifyBioExecPure`
with `StepPrecondStream` discharged at every step, fixed step count `N` independent of `envs`,
and full `BioKrakenRelScratch` + `VerifyTextLoaded` + `VerifySharedFrame` preservation. -/
private theorem verifyStep_to_bioExecPure
    {cid : CoreId} {post : MachineState 32 → Prop}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hEv : Eventually verifyStep post ks)
    (hrel : BioKrakenRelScratch cid verify1TextImg 0#32 c sh ks)
    (htxt : VerifyTextLoaded cid sh)
    (hdom : ∀ a : BitVec 32, a ∈ ks.data.dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000) :
    ∃ (N : Nat) (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ envs : List BioCoreEnv, envs.length = N → VerifyBioExecPure cid c sh c' sh' envs) ∧
      BioKrakenRelScratch cid verify1TextImg 0#32 c' sh' ks' ∧
      VerifyTextLoaded cid sh' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000) ∧
      sh'.fifos = sh.fifos ∧
      VerifySharedFrame cid sh sh' ∧
      post ks' := by
  induction hEv generalizing c sh with
  | done s hp =>
    refine ⟨0, c, sh, s, fun envs hlen => ?_, hrel, htxt, hdom, rfl,
      VerifySharedFrame.refl cid sh, hp⟩
    cases envs with
    | nil => exact .nil c sh
    | cons _ _ => simp at hlen
  | step s Q hstep _ ih =>
    obtain ⟨c1, sh1, ks1, hEx1, hrel1, htxt1, hdom1, hfif1, hfr1, hQ1⟩ :=
      verifyStep1_to_bioExecPure hstep hrel htxt hdom
    obtain ⟨N, c', sh', ks', hEx, hrel', htxt', hdom', hfif', hfr', hpost⟩ :=
      ih ks1 hQ1 hrel1 htxt1 hdom1
    refine ⟨N + 1, c', sh', ks', fun envs hlen => ?_, hrel', htxt', hdom', hfif'.trans hfif1,
      hfr1.trans hfr', hpost⟩
    cases envs with
    | nil => simp at hlen
    | cons e rest => exact (hEx1 e).trans (hEx rest (by simp at hlen; omega))

/-! ## 3. Five Compressed `c.mv` BIO IO 1-Step Rules (`0x9ee`, `0x9f8`, `0xb8e`, `0xb96`,
  `0xb98`) -/

private noncomputable def io_dec_check (off : Nat) (rd rs1 rs2 : Reg) : Bool :=
  match bioDecode (verifyHwAt off) (verifyW32At off) with
  | some d =>
    bioWellFormedInstr d && (d.size == 2) &&
    (match d.instr.op with
     | .ADD r1 r2 r3 => decide (r1 = rd ∧ r2 = rs1 ∧ r3 = rs2)
     | _ => false)
  | none => false

private theorem io_dec_9ee : io_dec_check 0x9ee .x13 .x0 .x16 = true := by decide
private theorem io_dec_9f8 : io_dec_check 0x9f8 .x13 .x0 .x31 = true := by decide
private theorem io_dec_b8e : io_dec_check 0xb8e .x11 .x0 .x31 = true := by decide
private theorem io_dec_b96 : io_dec_check 0xb96 .x18 .x0 .x10 = true := by decide
private theorem io_dec_b98 : io_dec_check 0xb98 .x19 .x0 .x11 = true := by decide

private theorem io_dec_unpack {off : Nat} {rd rs1 rs2 : Reg} (h : io_dec_check off rd rs1 rs2 =
  true) :
    ∃ d, bioDecode (verifyHwAt off) (verifyW32At off) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD rd rs1 rs2 := by
  unfold io_dec_check at h
  cases hd : bioDecode (verifyHwAt off) (verifyW32At off) with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hwf, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | ADD r1 r2 r3 =>
      rw [hop] at hopm
      obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hopm
      exact ⟨d, rfl, hwf, hsz, hop⟩
    | _ => rw [hop] at hopm; cases hopm

private theorem execBioDatapathOp_add_x0 (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc32 : BitVec 32) (rd rs2 : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc32 (.ADD rd .x0 rs2) sz (some rd) =
      some ((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32, some (rf.get rs2), sh) := by
  unfold execBioDatapathOp
  dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, Option.map]
  simp only [isFenceOp, Bool.false_eq_true, ↓reduceIte, RegFile.get_x0, BitVec.zero_add,
    RegFile.get_set_same _ hrd0]
  congr 2
  have h1 : ∀ a : BitVec 32,
      BitVec.setWidth 32 (Int64.ofBitVec ((a &&& ~~~1#32).zeroExtend 64)).toBitVec &&& ~~~1#32 =
        a &&& ~~~1#32 :=
    fun a => by wnf_bv
  exact h1 (pc32 + BitVec.ofNat 32 sz)

private theorem bioKrakenRelScratch_update_reg {cid : CoreId} {c : BioCoreState}
    {sh sh' : BioSharedState} {ks : MachineState 32}
    {rd : Reg} {v : BitVec 32} {nextOff : Nat}
    (hrel : BioKrakenRelScratch cid verify1TextImg 0#32 c sh ks)
    (hrdLt : rd.toNat < 16) (hrdNe0 : rd ≠ .x0) (heven : nextOff % 2 = 0)
    (hlt : nextOff < 4096)
    (hImem : sh'.imems = sh.imems) (hExt : sh'.extMem = sh.extMem) (hFil : sh'.filter = sh.filter) :
    BioKrakenRelScratch cid verify1TextImg 0#32
      { c with regs := c.regs.set rd v, pc := BitVec.ofNat 32 nextOff } sh'
      ⟨{ ks.data with regs := ks.data.regs.set rd v }, Int64.ofNat nextOff⟩ := by
  have hlt32 : nextOff < 2 ^ 32 := lt_pow32_of_lt_4096 hlt
  have hmemEq' : bioMemAgrees cid sh' ks.data.dmem := by
    intro a b hg
    have h1 := hrel.memEq a b hg
    unfold bioReadByte bioReadWord32 routeAddr at h1 ⊢
    rw [hImem, hExt, hFil]; exact h1
  have hcodeEq' : bioCodeMatchesImage cid sh' verify1TextImg 0#32 := by
    refine ⟨hrel.codeEq.1, fun off hoff => ?_, fun off hoff => ?_⟩
    · have := hrel.codeEq.2.1 off hoff; unfold isFlatBioAddr at this ⊢; rwa [hFil]
    · have := hrel.codeEq.2.2 off hoff
      unfold bioReadByte bioReadWord32 routeAddr at this ⊢
      rw [hImem, hExt, hFil]; exact this
  refine ⟨⟨hrel.notTrapped, hrel.noPending, ?_, int64_ofNat_eq_zeroExtend hlt32, ?_, hmemEq',
    by unfold BioNoAliasDom at *; rw [hFil]; exact hrel.memDom, hcodeEq', hrel.codeDisj⟩, ?_, ?_⟩
  · simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_zero,
      Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt hlt32, heven]; rfl
  · intro r hr
    by_cases heq : r = rd
    · subst heq
      rw [RegFile.get_set_same _ hrdNe0, BioRegs.get_set_same _ hrdNe0 hrdLt]
    · rw [RegFile.get_set_of_ne _ (Ne.symm heq), BioRegs.get_set_of_ne _ (Ne.symm heq)]
      exact hrel.regsEq r hr
  · have hne26 : rd ≠ .x26 := fun h => by subst h; exact absurd hrdLt (by decide)
    rw [RegFile.get_set_of_ne _ hne26]; exact hrel.x26Eq
  · have hne27 : rd ≠ .x27 := fun h => by subst h; exact absurd hrdLt (by decide)
    rw [RegFile.get_set_of_ne _ hne27]; exact hrel.x27Eq

private theorem bioExec1_fifoPop0_9ee {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {w : BitVec 32} {rest : List (BitVec 32)}
    (hrel : BioKrakenRelScratch cid verify1TextImg 0#32 c sh ks)
    (htxt : VerifyTextLoaded cid sh) (hload : VerifyImageLoaded cid sh)
    (hpc : c.pc = 0x9ee#32) (hf0 : (sh.fifos.get 0).entries = w :: rest) :
    let c' : BioCoreState := { c with regs := c.regs.set .x13 w, pc := 0x9f0#32 }
    let sh' : BioSharedState := { sh with fifos := sh.fifos.set 0 { entries := rest, lastRead :=
      w } }
    (∀ e : BioCoreEnv, VerifyBioExecPure cid c sh c' sh' [e]) ∧
    BioKrakenRelScratch cid verify1TextImg 0#32 c' sh'
      ⟨{ ks.data with regs := ks.data.regs.set .x13 w }, Int64.ofNat 0x9f0⟩ ∧
    VerifyTextLoaded cid sh' ∧ VerifyImageLoaded cid sh' ∧
    VerifySharedFrame cid sh sh' := by
  obtain ⟨d, hdec, hwf, hsz, hop⟩ := io_dec_unpack io_dec_9ee
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 0x9ee := by rw [hpc]; decide
  have hdecAt : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc32, bioFetchHalf_verify_text cid sh htxt 0x9ee (by decide),
      bioFetchWord32_verify_text cid sh htxt 0x9ee (by decide) (by decide)]
    exact hdec
  have hpre := stepPrecondStream_of_io_cmv hload hrel.notTrapped hrel.noPending hpc (by simp)
    hdec hwf hsz hop
  have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
      ({ c with regs := c.regs.set .x13 w, pc := 0x9f0#32 },
       { sh with fifos := sh.fifos.set 0 { entries := rest, lastRead := w } }, .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hrel.notTrapped hrel.noPending hdecAt hwf,
      hop, hsz]
    unfold stepCoreCleanOp
    rw [hpc32]
    have hchk : checkArchReadBlock c sh (.ADD .x13 .x0 .x16) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADD .x13 .x0 .x16) = 1#4 by decide,
        show archEventRd (.ADD .x13 .x0 .x16) = false by decide]
      simp [firstEmptyFifo, BioFifo.readable, hf0]
    have hmask : archFifoRdMask (.ADD .x13 .x0 .x16) = 1#4 := by decide
    have hpcN : (BitVec.ofNat 32 0x9ee + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x9f0#32 := by decide
    have hrd : opArchRd (.ADD .x13 .x0 .x16) = some .x13 := rfl
    have hget16 : (archEvalRegs cid c sh e (.ADD .x13 .x0 .x16)).get .x16 = w := by
      unfold archEvalRegs; dsimp only [opSrcRegs]
      rw [ite_eq_left (by decide : Reg.toNat .x16 ≥ 16),
        RegFile.get_set_same _ (by decide : Reg.x16 ≠ .x0)]
      simp [readBioReg, BioFifo.peek, hf0]
    have hpop0 : popMaskedFifos sh 1#4 =
        { sh with fifos := sh.fifos.set 0 { entries := rest, lastRead := w } } := by
      rcases sh with ⟨⟨f0, f1, f2, f3⟩, _, _, _, _, _, _, _⟩
      have hf0' : f0.entries = w :: rest := hf0
      simp [popMaskedFifos, BioFifo.pop, Vec4.set, Vec4.get, hf0']
    rw [hchk, hmask, hpop0, hrd]
    dsimp only
    rw [execBioDatapathOp_add_x0 cid _ _ _ .x13 .x16 2 (by decide), hget16, hpcN]
    rfl
  refine ⟨fun e => .step hpre (hstep e) (.nil _ _),
    bioKrakenRelScratch_update_reg hrel (by decide) (by decide) (by decide) (by decide) rfl rfl rfl,
    htxt, hload, VerifySharedFrame.refl cid sh⟩

private theorem bioExec1_readClk_at {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {off : Nat} {rd : Reg}
    (hrel : BioKrakenRelScratch cid verify1TextImg 0#32 c sh ks)
    (htxt : VerifyTextLoaded cid sh) (hload : VerifyImageLoaded cid sh)
    (hmem : off ∈ [0x9ee, 0x9f8, 0xb8e, 0xb96, 0xb98])
    (hdecChk : io_dec_check off rd .x0 .x31 = true)
    (hrdPair : rd = .x13 ∨ rd = .x11)
    (hpc : c.pc = BitVec.ofNat 32 off) (e : BioCoreEnv) :
    let v : BitVec 32 := BitVec.ofNat 2 cid.val ++ e.clkCount
    let c' : BioCoreState := { c with regs := c.regs.set rd v, pc := BitVec.ofNat 32 (off + 2) }
    VerifyBioExecPure cid c sh c' sh [e] ∧
    BioKrakenRelScratch cid verify1TextImg 0#32 c' sh
      ⟨{ ks.data with regs := ks.data.regs.set rd v }, Int64.ofNat (off + 2)⟩ := by
  obtain ⟨d, hdec, hwf, hsz, hop⟩ := io_dec_unpack hdecChk
  have hoffB : off % 2 = 0 ∧ off + 4 ≤ 2972 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
  have hoffLt32 : off < 2 ^ 32 := lt_pow32_of_lt_4096 (by omega)
  have hoff2Lt32 : off + 2 < 2 ^ 32 := lt_pow32_of_lt_4096 (by omega)
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by rw [hpc]; wnf_omega
  have hdecAt : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc32, bioFetchHalf_verify_text cid sh htxt off (by omega),
      bioFetchWord32_verify_text cid sh htxt off (by omega) (by omega)]
    exact hdec
  have hpre := stepPrecondStream_of_io_cmv hload hrel.notTrapped hrel.noPending hpc hmem
    hdec hwf hsz hop
  have hpcN : (BitVec.ofNat 32 off + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (off + 2) := by wnf_omega
  have hstep : stepCore cid c sh e =
      ({ c with regs := c.regs.set rd (BitVec.ofNat 2 cid.val ++ e.clkCount),
                pc := BitVec.ofNat 32 (off + 2) }, sh, .stepped) := by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hrel.notTrapped hrel.noPending hdecAt hwf,
      hop, hsz]
    unfold stepCoreCleanOp
    rw [hpc32]
    rcases hrdPair with rfl | rfl
    · have hchk : checkArchReadBlock c sh (.ADD .x13 .x0 .x31) = none := by
        unfold checkArchReadBlock
        rw [show archFifoRdMask (.ADD .x13 .x0 .x31) = 0#4 from rfl,
          show firstEmptyFifo sh 0#4 = none from rfl]; rfl
      have hmask : archFifoRdMask (.ADD .x13 .x0 .x31) = 0#4 := rfl
      have hget31 : (archEvalRegs cid c sh e (.ADD .x13 .x0 .x31)).get .x31 =
          BitVec.ofNat 2 cid.val ++ e.clkCount := by
        unfold archEvalRegs; dsimp only [opSrcRegs]
        rw [ite_eq_left (by decide : Reg.toNat .x31 ≥ 16),
          RegFile.get_set_same _ (by decide : Reg.x31 ≠ .x0)]
        rfl
      rw [hchk, hmask, popMaskedFifos_zero, show opArchRd (.ADD .x13 .x0 .x31) = some .x13 from rfl]
      dsimp only
      rw [execBioDatapathOp_add_x0 cid _ _ _ .x13 .x31 2 (by decide), hget31, hpcN]
      rfl
    · have hchk : checkArchReadBlock c sh (.ADD .x11 .x0 .x31) = none := by
        unfold checkArchReadBlock
        rw [show archFifoRdMask (.ADD .x11 .x0 .x31) = 0#4 from rfl,
          show firstEmptyFifo sh 0#4 = none from rfl]; rfl
      have hmask : archFifoRdMask (.ADD .x11 .x0 .x31) = 0#4 := rfl
      have hget31 : (archEvalRegs cid c sh e (.ADD .x11 .x0 .x31)).get .x31 =
          BitVec.ofNat 2 cid.val ++ e.clkCount := by
        unfold archEvalRegs; dsimp only [opSrcRegs]
        rw [ite_eq_left (by decide : Reg.toNat .x31 ≥ 16),
          RegFile.get_set_same _ (by decide : Reg.x31 ≠ .x0)]
        rfl
      rw [hchk, hmask, popMaskedFifos_zero, show opArchRd (.ADD .x11 .x0 .x31) = some .x11 from rfl]
      dsimp only
      rw [execBioDatapathOp_add_x0 cid _ _ _ .x11 .x31 2 (by decide), hget31, hpcN]
      rfl
  rcases hrdPair with rfl | rfl
  · exact ⟨.step hpre hstep (.nil _ _),
      bioKrakenRelScratch_update_reg hrel (by decide) (by decide) (by omega) (by omega) rfl rfl rfl⟩
  · exact ⟨.step hpre hstep (.nil _ _),
      bioKrakenRelScratch_update_reg hrel (by decide) (by decide) (by omega) (by omega) rfl rfl rfl⟩

private theorem bioExec1_fifoPush_at {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {off : Nat} {fid : FifoId} {fReg rs : Reg}
    (hrel : BioKrakenRelScratch cid verify1TextImg 0#32 c sh ks)
    (htxt : VerifyTextLoaded cid sh) (hload : VerifyImageLoaded cid sh)
    (hmem : off ∈ [0x9ee, 0x9f8, 0xb8e, 0xb96, 0xb98])
    (hdecChk : io_dec_check off fReg .x0 rs = true)
    (hfPair : (fReg = .x18 ∧ fid = 2 ∧ rs = .x10) ∨ (fReg = .x19 ∧ fid = 3 ∧ rs = .x11))
    (hpc : c.pc = BitVec.ofNat 32 off)
    (hwr : (sh.fifos.get fid).writable = true) :
    let v : BitVec 32 := ks.data.regs.get rs
    let c' : BioCoreState := { c with pc := BitVec.ofNat 32 (off + 2) }
    let sh' : BioSharedState := { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
    (∀ e : BioCoreEnv, VerifyBioExecPure cid c sh c' sh' [e]) ∧
    BioKrakenRelScratch cid verify1TextImg 0#32 c' sh' ⟨ks.data, Int64.ofNat (off + 2)⟩ ∧
    VerifyTextLoaded cid sh' ∧ VerifyImageLoaded cid sh' ∧
    VerifySharedFrame cid sh sh' := by
  obtain ⟨d, hdec, hwf, hsz, hop⟩ := io_dec_unpack hdecChk
  have hoffB : off % 2 = 0 ∧ off + 4 ≤ 2972 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
  have hoffLt32 : off < 2 ^ 32 := lt_pow32_of_lt_4096 (by omega)
  have hoff2Lt32 : off + 2 < 2 ^ 32 := lt_pow32_of_lt_4096 (by omega)
  have hpc32 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 off := by rw [hpc]; wnf_omega
  have hdecAt : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc32, bioFetchHalf_verify_text cid sh htxt off (by omega),
      bioFetchWord32_verify_text cid sh htxt off (by omega) (by omega)]
    exact hdec
  have hpre := stepPrecondStream_of_io_cmv hload hrel.notTrapped hrel.noPending hpc hmem
    hdec hwf hsz hop
  have hpcN : (BitVec.ofNat 32 off + BitVec.ofNat 32 2) &&& ~~~1#32 =
      BitVec.ofNat 32 (off + 2) := by wnf_omega
  have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
      ({ c with pc := BitVec.ofNat 32 (off + 2) },
       { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (ks.data.regs.get rs)) },
       .stepped) := by
    intro e
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hrel.notTrapped hrel.noPending hdecAt hwf,
      hop, hsz]
    unfold stepCoreCleanOp
    rw [hpc32]
    rcases hfPair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hchk : checkArchReadBlock c sh (.ADD .x18 .x0 .x10) = none := by
        unfold checkArchReadBlock
        rw [show archFifoRdMask (.ADD .x18 .x0 .x10) = 0#4 from rfl,
          show firstEmptyFifo sh 0#4 = none from rfl]; rfl
      have hmask : archFifoRdMask (.ADD .x18 .x0 .x10) = 0#4 := rfl
      have hget10 : (archEvalRegs cid c sh e (.ADD .x18 .x0 .x10)).get .x10 =
          ks.data.regs.get .x10 := by
        unfold archEvalRegs; dsimp only [opSrcRegs]
        rw [ite_eq_right (by decide : ¬Reg.toNat .x10 ≥ 16),
          ite_eq_right (by decide : ¬Reg.toNat .x0 ≥ 16),
          BioRegs.toRegFile_get_lt16 _ (by decide), ← hrel.regsEq .x10 (by decide)]
      rw [hchk, hmask, popMaskedFifos_zero, show opArchRd (.ADD .x18 .x0 .x10) = some .x18 from rfl]
      dsimp only
      rw [execBioDatapathOp_add_x0 cid _ _ _ .x18 .x10 2 (by decide), hget10, hpcN]
      dsimp only
      rw [show checkWriteBlock sh e .x18 = none by
        unfold checkWriteBlock; dsimp only; exact ite_eq_left hwr]
      rfl
    · have hchk : checkArchReadBlock c sh (.ADD .x19 .x0 .x11) = none := by
        unfold checkArchReadBlock
        rw [show archFifoRdMask (.ADD .x19 .x0 .x11) = 0#4 from rfl,
          show firstEmptyFifo sh 0#4 = none from rfl]; rfl
      have hmask : archFifoRdMask (.ADD .x19 .x0 .x11) = 0#4 := rfl
      have hget11 : (archEvalRegs cid c sh e (.ADD .x19 .x0 .x11)).get .x11 =
          ks.data.regs.get .x11 := by
        unfold archEvalRegs; dsimp only [opSrcRegs]
        rw [ite_eq_right (by decide : ¬Reg.toNat .x11 ≥ 16),
          ite_eq_right (by decide : ¬Reg.toNat .x0 ≥ 16),
          BioRegs.toRegFile_get_lt16 _ (by decide), ← hrel.regsEq .x11 (by decide)]
      rw [hchk, hmask, popMaskedFifos_zero, show opArchRd (.ADD .x19 .x0 .x11) = some .x19 from rfl]
      dsimp only
      rw [execBioDatapathOp_add_x0 cid _ _ _ .x19 .x11 2 (by decide), hget11, hpcN]
      dsimp only
      rw [show checkWriteBlock sh e .x19 = none by
        unfold checkWriteBlock; dsimp only; exact ite_eq_left hwr]
      rfl
  have hrel' : BioKrakenRelScratch cid verify1TextImg 0#32
      { c with pc := BitVec.ofNat 32 (off + 2) }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (ks.data.regs.get rs)) }
      ⟨ks.data, Int64.ofNat (off + 2)⟩ := by
    refine ⟨⟨hrel.notTrapped, hrel.noPending, ?_,
      int64_ofNat_eq_zeroExtend hoff2Lt32, hrel.regsEq, hrel.memEq,
      hrel.memDom, hrel.codeEq, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩
    have hmod : (off + 2) % 2 = 0 := by omega
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_zero,
      Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt hoff2Lt32, hmod]
    rfl
  exact ⟨fun e => .step hpre (hstep e) (.nil _ _), hrel', htxt, hload,
    VerifySharedFrame.refl cid sh⟩

/-! ## 4. Pure `verifyStep` Snippets for `_start`, Prologue, Pop-Loop Body, `0x9fa`, & Epilogue -/

private theorem start_prologue_verifyStep {d : MachineData 32} {post : MachineState 32 → Prop}
    (hpost : ∀ d' : MachineData 32,
      d'.dmem = d.dmem →
      d'.regs.get .x2 = 0x0df0#32 →
      d'.regs.get .x10 = 0x0eb0#32 →
      d'.regs.get .x12 = 40#32 →
      post ⟨d', Int64.ofNat 0x9ee⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0⟩ := by
  refine verifyStep_alu (pc := 0x000) (sz := 4) (op := .LUI .x2 (.int64 1)) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0x004) (sz := 4) (tgt := 0x9e4) (rd := .x0) (off := 2528)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_aluRun (pc := 0x9e4) (n := 3) (pcEnd := 0x9ee)
    (ops := [(0x9e4, .ADDI .x2 .x2 (.int64 (-528))),
      (0x9e8, .ADDI .x10 .x2 (.int64 192)),
      (0x9ea, .ADDI .x12 .x0 (.int64 40))]) (by decide) ?_
  exact .done _ (hpost _ rfl (by vreg_norm; decide) (by vreg_norm; decide) (by vreg_norm; decide))

private theorem pop_body_verifyStep {d : MachineData 32}
    {ws : List (BitVec 32)} {w : BitVec 32} {idx k : Nat}
    {R : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hwsL : ws.length = 96) (hidx : idx < 40) (hk : k < 40)
    (hsp : d.regs.get .x2 = 0x0df0#32)
    (hx10 : d.regs.get .x10 = 0x0df0#32 + BitVec.ofNat 32 (4 * (48 + idx)))
    (hx12 : d.regs.get .x12 = BitVec.ofNat 32 (k + 1))
    (hx13 : d.regs.get .x13 = w)
    (hmem : d.dmem =⋆ WordsAt 0x0df0#32 ws ⋆ R)
    (hro : HasVerifyRodata d.dmem)
    (hpost : ∀ d' : MachineData 32,
      d'.regs.get .x2 = 0x0df0#32 →
      d'.regs.get .x10 = 0x0df0#32 + BitVec.ofNat 32 (4 * (48 + idx + 1)) →
      d'.regs.get .x12 = BitVec.ofNat 32 k →
      (d'.dmem =⋆ WordsAt 0x0df0#32 (ws.set (48 + idx) w) ⋆ R) →
      HasVerifyRodata d'.dmem →
      post ⟨d', if k ≠ 0 then Int64.ofNat 0x9ee else Int64.ofNat 0x9f8⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x9f0⟩ := by
  refine verifyStep_sw_wordsAt (pc := 0x9f0) (sz := 2) (rs2 := .x13) (rs1 := .x10) (off := 0)
    (base := 0x0df0#32) (ws := ws) (i := 48 + idx) (by decide) hmem (by rw [hwsL]; decide)
    (by omega) (by rw [hx10, bv32_add_zero_i64])
    (aligned_base_idx (k := 48 + idx) (by decide)
      (by rw [show (0x0df0#32 : BitVec 32).toNat = 0x0df0 from rfl]; omega)) ?_
  intro dm1 hdm1 hmem1
  have hro1 : HasVerifyRodata dm1 := by
    rw [hdm1]
    exact storeInt_preserves_rodata hro
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (0x0df0#32 : BitVec 32).toNat = 0x0df0 from rfl]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (0x0df0#32 : BitVec 32).toNat = 0x0df0 from rfl]; omega)
  rw [hx13] at hmem1
  refine verifyStep_aluRun (pc := 0x9f2) (n := 2) (pcEnd := 0x9f6)
    (ops := [(0x9f2, .ADDI .x10 .x10 (.int64 4)), (0x9f4, .ADDI .x12 .x12 (.int64 (-1)))])
    (by decide) ?_
  refine verifyStep_bne (pc := 0x9f6) (sz := 2) (tgt := 0x9ee) (rs1 := .x12) (rs2 := .x0)
    (off := -8) (by decide) (by decide) (by decide) (by decide) ?_
  vreg_norm
  rw [hx12, bv32_sub_1_nat k]
  have hcond : (BitVec.ofNat 32 k ≠ 0#32) ↔ k ≠ 0 := by
    constructor
    · intro hne hk0; subst hk0; exact hne rfl
    · intro hne; exact bv32_ofNat_ne_zero (by omega) (lt_pow32_of_lt_4096 (by omega))
  have hpcEq : (if BitVec.ofNat 32 k ≠ 0#32 then Int64.ofNat 0x9ee else Int64.ofNat (0x9f6 + 2)) =
      (if k ≠ 0 then Int64.ofNat 0x9ee else Int64.ofNat 0x9f8) := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_right (fun h => h rfl), ite_eq_right (fun h => h rfl)]
    · rw [ite_eq_left (hcond.mpr hk0), ite_eq_left hk0]
  rw [hpcEq]
  exact .done _ (hpost _ (by vreg_norm; exact hsp)
    (by vreg_norm; rw [hx10, bv32_add_imm4_drv])
    (by vreg_norm) hmem1 hro1)

private theorem byteStep1_of_fetchDecode_drv {img : ByteArray} {d : MachineData 32}
    {pc sz : Nat} {ins : Instr} {Q : MachineState Config.rv32imc.bits → Prop}
    (hsz : img.size = 2970) (heven : pc % 2 = 0) (hbound : pc + 4 ≤ 2970)
    (hfd : fetchDecode Config.rv32imc img 0#32 (Int64.ofNat pc) = some (sz, ins))
    (hcont : (execDecoded Config.rv32imc ⟨d, Int64.ofNat pc⟩ sz ins .done).All Q) :
    byteStep1 Config.rv32imc img 0#32 ⟨d, Int64.ofNat pc⟩ Q := by
  have hto : (Int64.ofNat pc).toUInt64.toNat = pc := by
    simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt
      (Nat.lt_trans (lt_pow32_of_lt_4096 (by omega))
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 32 < 64)))
  have hin : pcInImage (0#32 : BitVec Config.rv32imc.bits) img.size (Int64.ofNat pc) :=
    ⟨by rw [hsz, show (0#32 : BitVec Config.rv32imc.bits).toNat = 0 from rfl]
        exact Nat.le_of_lt (lt_pow32_of_lt_4096 (by decide)),
     by simp [BitVec.toNat_ofNat],
     by simp [hsz, BitVec.toNat_ofNat]; omega⟩
  have hial : Config.rv32imc.ialign = 2 := rfl
  have hext : Config.rv32imc.hasExt32 = false := rfl
  have h0nat : (0#32 : BitVec Config.rv32imc.bits).toNat = 0 := rfl
  unfold fetchDecode at hfd
  rw [ite_eq_left hin] at hfd
  dsimp only at hfd
  rw [hto, hial, heven, ite_eq_left rfl, h0nat, Nat.sub_zero, hsz,
    ite_eq_left (by omega : pc + 2 ≤ 2970)] at hfd
  unfold byteStep1 stepB
  rw [ite_eq_left hin]
  dsimp only
  rw [hto, hial, heven, ite_eq_left rfl, h0nat, Nat.sub_zero, hsz,
    ite_eq_left (by omega : pc + 2 ≤ 2970)]
  by_cases h32 : ((readU16LE img pc).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32, ite_eq_left hbound, hext] at hfd ⊢
    dsimp only at hfd ⊢
    cases hd : decode32 .RV32 (readU32LE img pc) with
    | none => rw [hd] at hfd; cases hfd
    | some ins' => rw [hd] at hfd; cases hfd; exact hcont
  · have hhasC : Config.rv32imc.hasC = true := rfl
    rw [ite_eq_right h32, ite_eq_left hhasC] at hfd ⊢
    cases hd : decode16 .RV32 (readU16LE img pc) with
    | none => rw [hd] at hfd; cases hfd
    | some ins' => rw [hd] at hfd; cases hfd; exact hcont

private theorem verifyStep1_of_fetch {d : MachineData 32} {pc sz : Nat} {ins : Instr}
    {Q : MachineState 32 → Prop}
    (heven : pc % 2 = 0) (hbound : pc + 4 ≤ 2970)
    (hpure : chunkedPure verify1Chunks (pc / 2) = true)
    (hfd : chunkedFetch verify1Chunks (pc / 2) = some (sz, ins))
    (hcont : (execDecoded Config.rv32imc ⟨d, Int64.ofNat pc⟩ sz ins .done).All Q) :
    verifyStep ⟨d, Int64.ofNat pc⟩ Q := by
  have hto : (Int64.ofNat pc).toUInt64.toNat = pc := by
    simp only [Int64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt
      (Nat.lt_trans (lt_pow32_of_lt_4096 (by omega))
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 32 < 64)))
  change (Int64.ofNat pc).toUInt64.toNat % 2 = 0 ∧
    (Int64.ofNat pc).toUInt64.toNat + 4 ≤ 2970 ∧
    chunkedPure verify1Chunks ((Int64.ofNat pc).toUInt64.toNat / 2) = true ∧
    byteStep1 Config.rv32imc verify1TextImg 0#32 ⟨d, Int64.ofNat pc⟩ Q
  rw [hto]
  refine ⟨heven, hbound, hpure, ?_⟩
  have hfd' := (fetchDecode_verify1TextImg_eq heven hbound).trans hfd
  have hsz := verify1TextImg_size
  generalize verify1TextImg = img at hsz hfd' ⊢
  exact byteStep1_of_fetchDecode_drv hsz heven hbound hfd' hcont

private theorem sw_startCyc_verifyStep1 {d : MachineData 32}
    {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {oldSc startCyc flagW : BitVec 32}
    {R : Mem 32 → Prop}
    (hsp : d.regs.get .x2 = 0x0df0#32) (hx13 : d.regs.get .x13 = startCyc)
    (hmem : d.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws oldSc flagW R)
    (hro : HasVerifyRodata d.dmem) :
    verifyStep ⟨d, Int64.ofNat 0x9fa⟩ (fun s' =>
      s'.data.regs.get .x2 = 0x0df0#32 ∧
      (s'.data.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) ∧
      HasVerifyRodata s'.data.dmem ∧
      s'.pc = Int64.ofNat 0x9fe) := by
  have hmemSc : d.dmem =⋆ WordsAt 0x0ff8#32 [oldSc] ⋆
      (WordsAt 0x0d80#32 calStk ⋆ (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆
        (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
          (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))) := by
    unfold MainMem at hmem
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32Ws) (WordsAt 0x0ff8#32 [oldSc])
      (WordsAt 0x0ffc#32 [flagW] ⋆ R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2Ws) (WordsAt 0x0ff8#32 [oldSc])
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))
    have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31Ws) (WordsAt 0x0ff8#32 [oldSc])
      (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
    have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1Ws) (WordsAt 0x0ff8#32 [oldSc])
      (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
    have c5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0ff8#32 [oldSc])
      (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
        (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
    have c6 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0ff8#32 [oldSc])
      (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
        (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
    rw [c1, c2, c3, c4, c5, c6] at hmem
    exact hmem
  refine verifyStep1_of_fetch (pc := 0x9fa) (sz := 4) (ins := ⟨.SW .x13 ⟨.x2, .int64 520⟩⟩)
    (by decide) (by decide) (by decide) (by decide) ?_
  have haddr : d.regs.get .x2 + (520 : Int64).toBitVec.setWidth 32 =
      0x0ff8#32 + BitVec.ofNat 32 (4 * 0) := by
    rw [hsp]; decide
  dsimp only [execDecoded, Instr.interp, Operation.interp, Config.rv32imc, MemExpr.eval,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [haddr, hx13]
  refine store_wordsAt_idx_cont (base := 0x0ff8#32) (ws := [oldSc]) (i := 0) (v := startCyc)
    hmemSc (by simp only [List.length_singleton]; decide) (by simp) (by decide) ?_
  intro dm' hdm' hmem1
  rw [List.set_cons_zero] at hmem1
  dsimp only [Kraken.Effects.All]
  have hnpc : Int64.ofBitVec
      (BitVec.zeroExtend 64 (BitVec.setWidth 32 (Int64.ofNat 0x9fa).toBitVec + 4#32)) =
      Int64.ofNat 0x9fe := by decide
  rw [hnpc]
  have hro1 : HasVerifyRodata dm' := by
    rw [hdm', show (0x0ff8#32 : BitVec 32) + BitVec.ofNat 32 (4 * 0) = 0x0ff8#32 by decide]
    exact storeInt_preserves_rodata hro (by decide) (by decide)
  have hmemRe : dm' =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
    unfold MainMem
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0d80#32 calStk)
      (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
        (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0df0#32 ws)
      (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
        (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
    have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0f70#32 u1Ws)
      (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
    have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0f90#32 x31Ws)
      (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
    have c5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0fb4#32 u2Ws)
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))
    have c6 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0fd4#32 x32Ws)
      (WordsAt 0x0ffc#32 [flagW] ⋆ R)
    rw [c1, c2, c3, c4, c5, c6] at hmem1
    exact hmem1
  exact ⟨hsp, hmemRe, hro1, rfl⟩

private theorem epi_lw_verifyStep1 {d : MachineData 32}
    {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc endCyc flagW resW : BitVec 32}
    {R : Mem 32 → Prop}
    (hsp : d.regs.get .x2 = 0x0df0#32)
    (hx10 : d.regs.get .x10 = resW) (hx11 : d.regs.get .x11 = endCyc)
    (hmem : d.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    verifyStep ⟨d, Int64.ofNat 0xb90⟩ (fun s' =>
      s'.data.dmem = d.dmem ∧ s'.data.regs.get .x10 = resW ∧
      s'.data.regs.get .x11 = endCyc ∧ s'.data.regs.get .x12 = startCyc ∧
      s'.pc = Int64.ofNat 0xb94) := by
  have hhasSc : MemHasU32 d.dmem 0x0ff8#32 startCyc := by
    unfold MainMem at hmem
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32Ws) (WordsAt 0x0ff8#32 [startCyc])
      (WordsAt 0x0ffc#32 [flagW] ⋆ R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2Ws) (WordsAt 0x0ff8#32 [startCyc])
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))
    have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31Ws) (WordsAt 0x0ff8#32 [startCyc])
      (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
    have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1Ws) (WordsAt 0x0ff8#32 [startCyc])
      (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
        (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
    have c5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0ff8#32 [startCyc])
      (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
        (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
    have c6 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0ff8#32 [startCyc])
      (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
        (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
    rw [c1, c2, c3, c4, c5, c6] at hmem
    have hm := memHasWords_of_sep hmem (by simp only [List.length_singleton]; decide)
    simpa using memHasWords_idx hm (by simp only [List.length_singleton]; decide) (i := 0) (by simp)
  refine verifyStep1_of_fetch (pc := 0xb90) (sz := 4) (ins := ⟨.LW .x12 ⟨.x2, .int64 520⟩⟩)
    (by decide) (by decide) (by decide) (by decide) ?_
  have haddr : d.regs.get .x2 + (520 : Int64).toBitVec.setWidth 32 = 0x0ff8#32 := by
    rw [hsp]; decide
  dsimp only [execDecoded, Instr.interp, Operation.interp, Config.rv32imc, MemExpr.eval,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [haddr, load_all_u32_of_has hhasSc (by decide)]
  dsimp only [MachineData.setReg, Kraken.Effects.All]
  have hnpc : Int64.ofBitVec
      (BitVec.zeroExtend 64 (BitVec.setWidth 32 (Int64.ofNat 0xb90).toBitVec + 4#32)) =
      Int64.ofNat 0xb94 := by decide
  rw [hnpc]
  exact ⟨rfl, by rw [RegFile.get_set_of_ne _ (by decide)]; exact hx10,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hx11,
    by rw [RegFile.get_set_same _ (by decide)]; exact BitVec.signExtend_eq startCyc, rfl⟩

private theorem epi_sub_verifyStep1 {d : MachineData 32} {resW endCyc startCyc : BitVec 32}
    (hx10 : d.regs.get .x10 = resW) (hx11 : d.regs.get .x11 = endCyc)
    (hx12 : d.regs.get .x12 = startCyc) :
    verifyStep ⟨d, Int64.ofNat 0xb94⟩ (fun s' =>
      s'.data.dmem = d.dmem ∧ s'.data.regs.get .x10 = resW ∧
      s'.data.regs.get .x11 = endCyc - startCyc ∧ s'.pc = Int64.ofNat 0xb96) := by
  refine verifyStep1_of_fetch (pc := 0xb94) (sz := 2) (ins := ⟨.SUB .x11 .x11 .x12⟩)
    (by decide) (by decide) (by decide) (by decide) ?_
  dsimp only [execDecoded, Instr.interp, Operation.interp, Config.rv32imc, Kraken.Effects.All]
  have hnpc : Int64.ofBitVec
      (BitVec.zeroExtend 64 (BitVec.setWidth 32 (Int64.ofNat 0xb94).toBitVec + 2#32)) =
      Int64.ofNat 0xb96 := by decide
  rw [hnpc]
  exact ⟨rfl, by rw [RegFile.get_set_of_ne _ (by decide)]; exact hx10,
    by rw [RegFile.get_set_same _ (by decide), hx11, hx12], rfl⟩

/-! ## 5. Initial Memory Construction, 40-Word Pop Loop, & Full Two-Stage Driver -/

private theorem rodata_div_arith {i : Nat} (hi : i < 98) :
    (4 * (743 + i) + 2) / 2 = 2 * (743 + i) + 1 ∧
    (4 * (743 + i)) / 2 = 2 * (743 + i) ∧
    (2 * (743 + i) + 1 - 1486) / 2 = i ∧
    (2 * (743 + i) - 1486) / 2 = i ∧
    ¬(2 * (743 + i) + 1 < 1485) ∧
    ¬(2 * (743 + i) < 1485) ∧
    (2 * (743 + i) + 1 == 1485) = false ∧
    (2 * (743 + i) == 1485) = false ∧
    ((2 * (743 + i) + 1) % 2 == 1) = true ∧
    ((2 * (743 + i)) % 2 == 1) = false :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega,
   beq_false_of_ne (by omega), beq_false_of_ne (by omega),
   beq_iff_eq.mpr (by omega), beq_false_of_ne (by omega)⟩

private theorem bioCodeMatchesImage_of_verifyText {cid : CoreId} {sh : BioSharedState}
    (htxt : VerifyTextLoaded cid sh) :
    bioCodeMatchesImage cid sh verify1TextImg 0#32 := by
  have hsz : verify1TextImg.size = 2970 := verify1TextImg_size
  refine ⟨by rw [hsz, show (0#32 : BitVec 32).toNat =
    0 from rfl]; exact Nat.le_of_lt (lt_pow32_of_lt_4096 (by decide)),
    fun off hoff => ?_, fun off hoff => ?_⟩
  · rw [hsz] at hoff
    have hlt : (0#32 + BitVec.ofNat 32 off).toNat < 0x1000 := by
      rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_pow32_of_lt_4096 (by omega))]
      omega
    exact Or.inl hlt
  · rw [hsz] at hoff
    have h16 := readU16LE_verify1TextImg (k := off / 2) (by omega)
    have hbyte : (byteAt verify1TextImg off).toBitVec =
        if off % 2 = 0 then (chunkedHwAt verify1Chunks (off / 2)).extractLsb' 0 8
        else (chunkedHwAt verify1Chunks (off / 2)).extractLsb' 8 8 := by
      unfold readU16LE at h16
      by_cases hp : off % 2 = 0
      · rw [ite_eq_left hp]
        have heq : 2 * (off / 2) = off := by omega
        rw [heq] at h16
        have h1 := congrArg (fun x : BitVec 16 => x.extractLsb' 0 8) h16
        have hlo : ∀ a b : BitVec 8, (a ++ b).extractLsb' 0 8 = b := fun a b => by wnf_bv
        rw [hlo] at h1
        exact h1
      · rw [ite_eq_right hp]
        have heq : 2 * (off / 2) + 1 = off := by omega
        rw [heq] at h16
        have h1 := congrArg (fun x : BitVec 16 => x.extractLsb' 8 8) h16
        have hhi : ∀ a b : BitVec 8, (a ++ b).extractLsb' 8 8 = a := fun a b => by wnf_bv
        rw [hhi] at h1
        exact h1
    have hadd : (0#32 : BitVec 32) + BitVec.ofNat 32 off = BitVec.ofNat 32 off := BitVec.zero_add _
    rw [hadd]
    unfold bioReadByte
    have hword := bioReadWord32_verify_text cid sh htxt off (by omega)
    rw [hword, verifyImgWords_getD_eq (off / 4) (by omega)]
    have hlane : ((BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by
      have : off < 2 ^ 32 := lt_pow32_of_lt_4096 (by omega); wnf_omega
    rw [hlane, hbyte]
    have hdiv0 : (4 * (off / 4)) / 2 = 2 * (off / 4) := by omega
    have hlt0 : 2 * (off / 4) < 1485 := by omega
    have hhw0 : verifyHwAt (4 * (off / 4)) = chunkedHwAt verify1Chunks (2 * (off / 4)) := by
      unfold verifyHwAt; rw [hdiv0, ite_eq_left hlt0]
    have hm : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · have hk : off / 2 = 2 * (off / 4) := by omega
      have hp : off % 2 = 0 := by omega
      rw [hhw0, h, hk, hp]; simp only [ite_true]; wnf_bv
    · have hk : off / 2 = 2 * (off / 4) := by omega
      have hp : off % 2 = 1 := by omega
      rw [hhw0, h, hk, hp]; simp only [show (1 : Nat) ≠ 0 by decide, ite_false]; wnf_bv
    · have hdiv : (4 * (off / 4) + 2) / 2 = 2 * (off / 4) + 1 := by omega
      have hlt1 : 2 * (off / 4) + 1 < 1485 := by omega
      have hhw1 : verifyHwAt (4 * (off / 4) + 2) = chunkedHwAt verify1Chunks (2 * (off / 4) + 1) :=
        by
        unfold verifyHwAt; rw [hdiv, ite_eq_left hlt1]
      have hk : off / 2 = 2 * (off / 4) + 1 := by omega
      have hp : off % 2 = 0 := by omega
      rw [hhw1, h, hk, hp]; simp only [ite_true]; wnf_bv
    · have hdiv : (4 * (off / 4) + 2) / 2 = 2 * (off / 4) + 1 := by omega
      have hlt1 : 2 * (off / 4) + 1 < 1485 := by omega
      have hhw1 : verifyHwAt (4 * (off / 4) + 2) = chunkedHwAt verify1Chunks (2 * (off / 4) + 1) :=
        by
        unfold verifyHwAt; rw [hdiv, ite_eq_left hlt1]
      have hk : off / 2 = 2 * (off / 4) + 1 := by omega
      have hp : off % 2 = 1 := by omega
      rw [hhw1, h, hk, hp]; simp only [show (1 : Nat) ≠ 0 by decide, ite_false]; wnf_bv

private theorem verifyImageLoaded_of_text_rodata {cid : CoreId} {sh : BioSharedState}
    {dm : Mem 32} (htxt : VerifyTextLoaded cid sh) (hro : HasVerifyRodata dm)
    (hag : bioMemAgrees cid sh dm) : VerifyImageLoaded cid sh := by
  intro i hi
  rw [verify_imageBytes_eq] at hi
  by_cases hlt : i < 743
  · exact htxt i hlt
  · have hroIdx : i - 743 < 98 := by omega
    have hiEq : 743 + (i - 743) = i := by omega
    have hroWord : verifyImgWords.getD i 0#32 = verify1RodataWords[i - 743]'(by
        rw [verify1RodataWords_len]; exact hroIdx) := by
      rw [verifyImgWords_getD_eq i (by omega)]
      have h4i : 4 * i = 4 * (743 + (i - 743)) := by omega
      rw [h4i]
      obtain ⟨h1, h2, h3, h4, hne1, hne2, hne3, hne4, hm1, hm2⟩ := rodata_div_arith hroIdx
      unfold verifyHwAt
      rw [h1, h2, ite_eq_right hne1, ite_eq_right hne2, hne3, hne4,
        ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true),
        h3, h4, hm1, hm2, ite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
      have hre : ∀ v : BitVec 32, v.extractLsb' 16 16 ++ v.extractLsb' 0 16 = v := fun v => by
        wnf_bv
      rw [hre, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        change i - 743 < verify1RodataWords.length; rw [verify1RodataWords_len]; exact hroIdx)]
      rfl
    rw [hroWord]
    have hhas := memHasWords_idx hro (by rw [verify1RodataWords_len]; decide) (i := i - 743)
      (by rw [verify1RodataWords_len]; exact hroIdx)
    have haddr : (0x0b9c#32 : BitVec 32) + BitVec.ofNat 32 (4 * (i - 743)) =
        BitVec.ofNat 32 (4 * i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (0x0b9c#32 : BitVec 32).toNat = 0x0b9c from rfl]
      omega
    rw [haddr] at hhas
    have hbytes : ∀ k (hk : k < 4),
        bioReadByte cid sh (BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k) =
          (verify1RodataWords[i - 743]'(by rw [verify1RodataWords_len]; exact hroIdx)).extractLsb'
            (8 * k) 8 := by
      intro k hk
      have hg := hhas k (by simp [u32ToLEBytes]; omega)
      have hb := hag _ _ hg
      rw [hb]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simp [u32ToLEBytes, UInt8.toBitVec_ofBitVec]
    have hwRead : ∀ k (hk : k < 4),
        ((sh.imems.get cid).readWord (BitVec.ofNat 10 i)).extractLsb' (8 * k) 8 =
          (verify1RodataWords[i - 743]'(by rw [verify1RodataWords_len]; exact hroIdx)).extractLsb'
            (8 * k) 8 := by
      intro k hk
      have hb := hbytes k hk
      unfold bioReadByte bioReadWord32 at hb
      have hlt4k : (BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k).toNat < 0x1000 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt4k] at hb
      have hwi : (BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k).extractLsb' 2 10 =
          BitVec.ofNat 10 i := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow]
        omega
      have hln : ((BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k).extractLsb' 0 2).toNat = k := by
        simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.shiftRight_zero]
        omega
      rw [hwi, hln] at hb
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> exact hb
    have h0 := hwRead 0 (by decide)
    have h1 := hwRead 1 (by decide)
    have h2 := hwRead 2 (by decide)
    have h3 := hwRead 3 (by decide)
    have hre4 : ∀ x y : BitVec 32,
        x.extractLsb' 0 8 = y.extractLsb' 0 8 → x.extractLsb' 8 8 = y.extractLsb' 8 8 →
        x.extractLsb' 16 8 = y.extractLsb' 16 8 → x.extractLsb' 24 8 = y.extractLsb' 24 8 →
        x = y := fun x y e0 e1 e2 e3 => by wnf_bv
    exact hre4 _ _ h0 h1 h2 h3

/-- 40-iteration FIFO 0 pop loop (`0x9ee..0x9f6`): consumes `rem` words (`rem.length = cnt`)
from FIFO 0 and stores them into `ws[48 + (40 - cnt) .. 87]`. -/
private theorem fifo0_pop_loop_exec {cid : CoreId} {R : Mem 32 → Prop} :
    ∀ (cnt : Nat) (c : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (ws rem : List (BitVec 32)),
      cnt ≤ 40 → 0 < cnt → ws.length = 96 → rem.length = cnt →
      BioKrakenRelScratch cid verify1TextImg 0#32 c sh ks →
      VerifyTextLoaded cid sh → VerifyImageLoaded cid sh →
      (∀ a : BitVec 32, a ∈ ks.data.dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000) →
      c.pc = 0x9ee#32 →
      (sh.fifos.get 0).entries = rem →
      ks.data.regs.get .x2 = 0x0df0#32 →
      ks.data.regs.get .x10 = 0x0df0#32 + BitVec.ofNat 32 (4 * (48 + (40 - cnt))) →
      ks.data.regs.get .x12 = BitVec.ofNat 32 cnt →
      (ks.data.dmem =⋆ WordsAt 0x0df0#32 ws ⋆ R) →
      HasVerifyRodata ks.data.dmem →
      ∃ (Nloop : Nat) (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
        (ws' : List (BitVec 32)),
        (∀ envs : List BioCoreEnv, envs.length = Nloop →
          VerifyBioExecPure cid c sh c' sh' envs) ∧
        BioKrakenRelScratch cid verify1TextImg 0#32 c' sh' ks' ∧
        VerifyTextLoaded cid sh' ∧ VerifyImageLoaded cid sh' ∧
        (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000) ∧
        c'.pc = 0x9f8#32 ∧
        (sh'.fifos.get 0).entries = [] ∧
        (∀ fid : FifoId, fid ≠ 0 → sh'.fifos.get fid = sh.fifos.get fid) ∧
        VerifySharedFrame cid sh sh' ∧
        ks'.data.regs.get .x2 = 0x0df0#32 ∧
        ws'.length = 96 ∧
        (ws'.drop (48 + (40 - cnt))).take cnt = rem ∧
        (∀ i, i < 48 + (40 - cnt) → ws'[i]? = ws[i]?) ∧
        (ks'.data.dmem =⋆ WordsAt 0x0df0#32 ws' ⋆ R) ∧
        HasVerifyRodata ks'.data.dmem := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro c sh ks ws rem hle _ hwsL hremL hrel htxt hload hdom hpc hf0 hsp hx10 hx12 hmem hro
    rcases rem with _ | ⟨w, tl⟩
    · simp at hremL
    · have htlL : tl.length = k := by simp at hremL; exact hremL
      let idx := 40 - (k + 1)
      obtain ⟨hExPop, hrel1, htxt1, hload1, hfr1⟩ :=
        bioExec1_fifoPop0_9ee hrel htxt hload hpc hf0
      let c1 : BioCoreState := { c with regs := c.regs.set .x13 w, pc := 0x9f0#32 }
      let sh1 : BioSharedState := { sh with fifos := sh.fifos.set 0 { entries := tl, lastRead :=
        w } }
      let ks1 : MachineState 32 := ⟨{ ks.data with regs := ks.data.regs.set .x13 w },
        Int64.ofNat 0x9f0⟩
      have hEvBody := pop_body_verifyStep (d := ks1.data) (ws := ws) (w := w) (idx := idx) (k := k)
        hwsL (by omega) (by omega)
        (by dsimp only [ks1]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hsp)
        (by dsimp only [ks1]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hx10)
        (by dsimp only [ks1]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hx12)
        (by dsimp only [ks1]; rw [RegFile.get_set_same _ (by decide)])
        hmem hro (post := fun s' =>
          s'.data.regs.get .x2 = 0x0df0#32 ∧
          s'.data.regs.get .x10 = 0x0df0#32 + BitVec.ofNat 32 (4 * (48 + idx + 1)) ∧
          s'.data.regs.get .x12 = BitVec.ofNat 32 k ∧
          (s'.data.dmem =⋆ WordsAt 0x0df0#32 (ws.set (48 + idx) w) ⋆ R) ∧
          HasVerifyRodata s'.data.dmem ∧
          s'.pc = if k ≠ 0 then Int64.ofNat 0x9ee else Int64.ofNat 0x9f8)
        (fun d' hsp' hx10' hx12' hmem' hro' => ⟨hsp', hx10', hx12', hmem', hro', rfl⟩)
      obtain ⟨Nbody, c2, sh2, ks2, hEx2, hrel2, htxt2, hdom2, hfif2, hfr2,
        hsp2, hx10_2, hx12_2, hmem2, hro2, hpc2⟩ :=
        verifyStep_to_bioExecPure hEvBody hrel1 htxt1 hdom
      have hload2 : VerifyImageLoaded cid sh2 :=
        verifyImageLoaded_of_text_rodata htxt2 hro2 hrel2.memEq
      have hf0_2 : (sh2.fifos.get 0).entries = tl := by
        rw [hfif2]; simp [Vec4.get_set_same]
      have hfo_2 : ∀ fid : FifoId, fid ≠ 0 → sh2.fifos.get fid = sh.fifos.get fid := fun fid hne =>
        by
        rw [hfif2]; simp [Vec4.get_set_of_ne _ (Ne.symm hne)]
      have hpc2Eq : c2.pc = if k ≠ 0 then 0x9ee#32 else 0x9f8#32 := by
        have h1 : ks2.pc.toUInt64.toNat = c2.pc.toNat := by
          rw [hrel2.pcEq]; exact int64_toUInt64_toNat_zeroExtend c2.pc
        rw [hpc2] at h1
        apply BitVec.eq_of_toNat_eq
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_eq_right (fun h => h rfl)] at h1 ⊢
          rw [← h1]; rfl
        · rw [ite_eq_left hk0] at h1 ⊢
          rw [← h1]; rfl
      cases k with
      | zero =>
        rw [ite_eq_right (fun h => h rfl)] at hpc2Eq
        have htlNil : tl = [] := List.eq_nil_of_length_eq_zero htlL
        subst htlNil
        refine ⟨1 + Nbody, c2, sh2, ks2, ws.set (48 + idx) w, fun envs hlen => ?_,
          hrel2, htxt2, hload2, hdom2, hpc2Eq, hf0_2, hfo_2, hfr1.trans hfr2, hsp2,
          by simp [hwsL], ?_, fun i hi => ?_, hmem2, hro2⟩
        · cases envs with
          | nil => simp at hlen; omega
          | cons e rest =>
            exact (hExPop e).trans (hEx2 rest (by simp at hlen; omega))
        · apply List.ext_getElem (by simp [hwsL, idx])
          intro j hj _
          have hj0 : j = 0 := by simp [hwsL, idx] at hj; omega
          subst hj0
          simp [idx, List.getElem_take, List.getElem_drop, List.getElem_set_self]
        · rw [List.getElem?_set_ne (by omega)]
      | succ m =>
        rw [ite_eq_left (Nat.succ_ne_zero m)] at hpc2Eq
        have hidxNext : 48 + idx + 1 = 48 + (40 - (m + 1)) := by omega
        obtain ⟨Nrest, c3, sh3, ks3, ws3, hExRest, hrel3, htxt3, hload3, hdom3, hpc3, hf0_3,
          hfo_3, hfr3, hsp3, hws3L, hslice3, hpres3, hmem3, hro3⟩ :=
          ih c2 sh2 ks2 (ws.set (48 + idx) w) tl (by omega) (by omega) (by simp [hwsL]) htlL
            hrel2 htxt2 hload2 hdom2 hpc2Eq hf0_2 hsp2
            (by rw [← hidxNext]; exact hx10_2) hx12_2 hmem2 hro2
        refine ⟨1 + Nbody + Nrest, c3, sh3, ks3, ws3, fun envs hlen => ?_,
          hrel3, htxt3, hload3, hdom3, hpc3, hf0_3,
          fun fid hne => (hfo_3 fid hne).trans (hfo_2 fid hne),
          (hfr1.trans hfr2).trans hfr3, hsp3, hws3L, ?_, fun i hi => ?_, hmem3, hro3⟩
        · let e1 := envs.take (1 + Nbody)
          let e2 := envs.drop (1 + Nbody)
          have hspE : envs = e1 ++ e2 := (List.take_append_drop (1 + Nbody) envs).symm
          rw [hspE]
          have he1L : e1.length = 1 + Nbody := by simp [e1, hlen]
          have he2L : e2.length = Nrest := by simp [e2, hlen]
          cases he1 : e1 with
          | nil => rw [he1] at he1L; simp at he1L; omega
          | cons eh et =>
            rw [he1] at he1L
            exact ((hExPop eh).trans (hEx2 et (by simp at he1L; omega))).trans (hExRest e2 he2L)
        · apply List.ext_getElem (by simp [hws3L, htlL]; omega)
          intro j hj _
          have hjLt : j < m + 2 := by simp [hws3L] at hj; omega
          rw [List.getElem_take, List.getElem_drop]
          cases j with
          | zero =>
            have hget := hpres3 (48 + idx) (by omega)
            rw [List.getElem?_eq_getElem (by omega),
              List.getElem?_set_self (by omega)] at hget
            have h0 := Option.some.inj hget
            simpa [idx] using h0
          | succ j' =>
            have h1 := congrArg (fun l : List (BitVec 32) => l[j']?) hslice3
            rw [List.getElem?_eq_getElem (by simp [hws3L]; omega),
              List.getElem?_eq_getElem (by omega)] at h1
            simp only [Option.some.injEq, List.getElem_take, List.getElem_drop] at h1
            have hEq := congrArg (fun t => ws3[t]?)
              (by omega : 48 + (40 - (m + 1 + 1)) + (j' + 1) = 48 + (40 - (m + 1)) + j')
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hEq
            exact (Option.some.inj hEq).trans h1
        · rw [hpres3 i (by omega), List.getElem?_set_ne (by omega)]

/-- Helper splitting `readBioWords cid sh₀ 0x0b9c#32 281` into `.rodata` + gap + `MainMem`. -/
private theorem init_dmem_split {cid : CoreId} {sh₀ : BioSharedState}
    (hload : VerifyImageLoaded cid sh₀) :
    let allWs := readBioWords cid sh₀ 0x0b9c#32 281
    let dmem₀ : Mem 32 := (words32ToBytes allWs).At 0x0b9c#32
    let gapWs := (allWs.drop 98).take 23
    let cal0 := (allWs.drop 121).take 28
    let ws0 := (allWs.drop 149).take 96
    let u10 := (allWs.drop 245).take 8
    let x310 := (allWs.drop 253).take 9
    let u20 := (allWs.drop 262).take 8
    let x320 := (allWs.drop 270).take 9
    let sc0 := allWs[279]'(by rw [readBioWords_length]; decide)
    let fl0 := allWs[280]'(by rw [readBioWords_length]; decide)
    let R0 : Mem 32 → Prop := WordsAt 0x0b9c#32 verify1RodataWords ⋆ WordsAt 0x0d24#32 gapWs
    (dmem₀ =⋆ MainMem cal0 ws0 u10 x310 u20 x320 sc0 fl0 R0) ∧
    HasVerifyRodata dmem₀ ∧
    cal0.length = 28 ∧ ws0.length = 96 ∧ u10.length = 8 ∧ x310.length = 9 ∧
    u20.length = 8 ∧ x320.length = 9 := by
  intro allWs dmem₀ gapWs cal0 ws0 u10 x310 u20 x320 sc0 fl0 R0
  have hallL : allWs.length = 281 := readBioWords_length cid sh₀ 0x0b9c#32 281
  have hroEq : allWs.take 98 = verify1RodataWords := by
    apply List.ext_getElem (by rw [List.length_take, hallL, verify1RodataWords_len]; rfl)
    intro i hi _
    have hi98 : i < 98 := by rw [List.length_take, hallL] at hi; omega
    rw [List.getElem_take, readBioWords_getElem cid sh₀ 0x0b9c#32 (by omega)]
    have haddr : (0x0b9c#32 : BitVec 32) + BitVec.ofNat 32 (4 * i) =
        BitVec.ofNat 32 (4 * (743 + i)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (0x0b9c#32 : BitVec 32).toNat = 0x0b9c from rfl]
      omega
    rw [haddr, bioReadWord32_verify cid sh₀ hload (4 * (743 + i)) (by omega)]
    have hdiv : 4 * (743 + i) / 4 = 743 + i := by omega
    rw [hdiv, verifyImgWords_getD_eq (743 + i) (by omega)]
    obtain ⟨h1, h2, h3, h4, hne1, hne2, hne3, hne4, hm1, hm2⟩ := rodata_div_arith hi98
    unfold verifyHwAt
    rw [h1, h2, ite_eq_right hne1, ite_eq_right hne2, hne3, hne4,
      ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true),
      h3, h4, hm1, hm2, ite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
    have hre : ∀ v : BitVec 32, v.extractLsb' 16 16 ++ v.extractLsb' 0 16 = v := fun v => by
      wnf_bv
    rw [hre, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem
        (by change i < verify1RodataWords.length; rw [verify1RodataWords_len]; exact hi98)]
    rfl
  have hcat : allWs = verify1RodataWords ++ gapWs ++ cal0 ++ ws0 ++ u10 ++ x310 ++ u20 ++ x320 ++
      [sc0] ++ [fl0] := by
    rw [← hroEq]
    apply List.ext_getElem (by simp [hallL, gapWs, cal0, ws0, u10, x310, u20, x320])
    intro i hi _
    simp only [List.append_assoc]
    by_cases h1 : i < 98
    · rw [List.getElem_append_left (by simp [hallL]; omega)]; simp
    · rw [List.getElem_append_right (by simp [hallL]; omega)]
      simp only [List.length_take, hallL, show min 98 281 = 98 by decide]
      by_cases h2 : i - 98 < 23
      · rw [List.getElem_append_left (by simp [gapWs, hallL]; omega)]
        simp [gapWs, show 98 + (i - 98) = i by omega]
      · rw [List.getElem_append_right (by simp [gapWs, hallL]; omega)]
        simp only [gapWs, List.length_take, List.length_drop, hallL,
          show min 23 (281 - 98) = 23 by decide]
        by_cases h3 : i - 98 - 23 < 28
        · rw [List.getElem_append_left (by simp [cal0, hallL]; omega)]
          simp [cal0, show 121 + (i - 98 - 23) = i by omega]
        · rw [List.getElem_append_right (by simp [cal0, hallL]; omega)]
          simp only [cal0, List.length_take, List.length_drop, hallL,
            show min 28 (281 - 121) = 28 by decide]
          by_cases h4 : i - 98 - 23 - 28 < 96
          · rw [List.getElem_append_left (by simp [ws0, hallL]; omega)]
            simp [ws0, show 149 + (i - 98 - 23 - 28) = i by omega]
          · rw [List.getElem_append_right (by simp [ws0, hallL]; omega)]
            simp only [ws0, List.length_take, List.length_drop, hallL,
              show min 96 (281 - 149) = 96 by decide]
            by_cases h5 : i - 98 - 23 - 28 - 96 < 8
            · rw [List.getElem_append_left (by simp [u10, hallL]; omega)]
              simp [u10, show 245 + (i - 98 - 23 - 28 - 96) = i by omega]
            · rw [List.getElem_append_right (by simp [u10, hallL]; omega)]
              simp only [u10, List.length_take, List.length_drop, hallL,
                show min 8 (281 - 245) = 8 by decide]
              by_cases h6 : i - 98 - 23 - 28 - 96 - 8 < 9
              · rw [List.getElem_append_left (by simp [x310, hallL]; omega)]
                simp [x310, show 253 + (i - 98 - 23 - 28 - 96 - 8) = i by omega]
              · rw [List.getElem_append_right (by simp [x310, hallL]; omega)]
                simp only [x310, List.length_take, List.length_drop, hallL,
                  show min 9 (281 - 253) = 9 by decide]
                by_cases h7 : i - 98 - 23 - 28 - 96 - 8 - 9 < 8
                · rw [List.getElem_append_left (by simp [u20, hallL]; omega)]
                  simp [u20, show 262 + (i - 98 - 23 - 28 - 96 - 8 - 9) = i by omega]
                · rw [List.getElem_append_right (by simp [u20, hallL]; omega)]
                  simp only [u20, List.length_take, List.length_drop, hallL,
                    show min 8 (281 - 262) = 8 by decide]
                  by_cases h8 : i - 98 - 23 - 28 - 96 - 8 - 9 - 8 < 9
                  · rw [List.getElem_append_left (by simp [x320, hallL]; omega)]
                    simp [x320, show 270 + (i - 98 - 23 - 28 - 96 - 8 - 9 - 8) = i by omega]
                  · rw [List.getElem_append_right (by simp [x320, hallL]; omega)]
                    simp only [x320, List.length_take, List.length_drop, hallL,
                      show min 9 (281 - 270) = 9 by decide]
                    by_cases h9 : i - 98 - 23 - 28 - 96 - 8 - 9 - 8 - 9 < 1
                    · rw [List.getElem_append_left (by simp; omega)]
                      have hiEq : i = 279 := by omega
                      subst hiEq; rfl
                    · rw [List.getElem_append_right (by simp; omega)]
                      have hiEq : i = 280 := by omega
                      subst hiEq; rfl
  have hW : WordsAt 0x0b9c#32 allWs dmem₀ := rfl
  rw [hcat] at hW
  simp only [List.append_assoc] at hW
  have hroL : verify1RodataWords.length = 98 := verify1RodataWords_len
  have hgapL : gapWs.length = 23 := by simp [gapWs, hallL]
  have hcalL : cal0.length = 28 := by simp [cal0, hallL]
  have hwsL : ws0.length = 96 := by simp [ws0, hallL]
  have hu1L : u10.length = 8 := by simp [u10, hallL]
  have hx31L : x310.length = 9 := by simp [x310, hallL]
  have hu2L : u20.length = 8 := by simp [u20, hallL]
  have hx32L : x320.length = 9 := by simp [x320, hallL]
  rw [WordsAt_append 0x0b9c#32 verify1RodataWords _
        (by simp only [List.length_append, List.length_singleton,
              hroL, hgapL, hcalL, hwsL, hu1L, hx31L, hu2L, hx32L]; decide),
      hroL, show (0x0b9c#32 : BitVec 32) + BitVec.ofNat 32 (4 * 98) = 0x0d24#32 by decide] at hW
  have hro0 : HasVerifyRodata dmem₀ := memHasWords_of_sep hW (by rw [hroL]; decide)
  rw [WordsAt_append 0x0d24#32 gapWs _
        (by simp only [List.length_append, List.length_singleton,
              hgapL, hcalL, hwsL, hu1L, hx31L, hu2L, hx32L]; decide),
      hgapL, show (0x0d24#32 : BitVec 32) + BitVec.ofNat 32 (4 * 23) = 0x0d80#32 by decide,
      WordsAt_append 0x0d80#32 cal0 _
        (by simp only [List.length_append, List.length_singleton,
              hcalL, hwsL, hu1L, hx31L, hu2L, hx32L]; decide),
      hcalL, show (0x0d80#32 : BitVec 32) + BitVec.ofNat 32 (4 * 28) = 0x0df0#32 by decide,
      WordsAt_append 0x0df0#32 ws0 _
        (by simp only [List.length_append, List.length_singleton,
              hwsL, hu1L, hx31L, hu2L, hx32L]; decide),
      hwsL, show (0x0df0#32 : BitVec 32) + BitVec.ofNat 32 (4 * 96) = 0x0f70#32 by decide,
      WordsAt_append 0x0f70#32 u10 _
        (by simp only [List.length_append, List.length_singleton,
              hu1L, hx31L, hu2L, hx32L]; decide),
      hu1L, show (0x0f70#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0f90#32 by decide,
      WordsAt_append 0x0f90#32 x310 _
        (by simp only [List.length_append, List.length_singleton,
              hx31L, hu2L, hx32L]; decide),
      hx31L, show (0x0f90#32 : BitVec 32) + BitVec.ofNat 32 (4 * 9) = 0x0fb4#32 by decide,
      WordsAt_append 0x0fb4#32 u20 _
        (by simp only [List.length_append, List.length_singleton,
              hu2L, hx32L]; decide),
      hu2L, show (0x0fb4#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0fd4#32 by decide,
      WordsAt_append 0x0fd4#32 x320 _
        (by simp only [List.length_append, List.length_singleton, hx32L]; decide),
      hx32L, show (0x0fd4#32 : BitVec 32) + BitVec.ofNat 32 (4 * 9) = 0x0ff8#32 by decide,
      WordsAt_append 0x0ff8#32 [sc0] [fl0] (by simp only [List.length_singleton]; decide),
      List.length_singleton,
      show (0x0ff8#32 : BitVec 32) + BitVec.ofNat 32 (4 * 1) = 0x0ffc#32 by decide] at hW
  have hMain : dmem₀ =⋆ MainMem cal0 ws0 u10 x310 u20 x320 sc0 fl0 R0 := by
    unfold MainMem R0
    rw [← Std.ExtHashMap.sep_assoc (WordsAt 0x0b9c#32 verify1RodataWords)
      (WordsAt 0x0d24#32 gapWs)] at hW
    have hcomm := Std.ExtHashMap.sep_comm
      (WordsAt 0x0b9c#32 verify1RodataWords ⋆ WordsAt 0x0d24#32 gapWs)
      (WordsAt 0x0d80#32 cal0 ⋆ (WordsAt 0x0df0#32 ws0 ⋆ (WordsAt 0x0f70#32 u10 ⋆
        (WordsAt 0x0f90#32 x310 ⋆ (WordsAt 0x0fb4#32 u20 ⋆ (WordsAt 0x0fd4#32 x320 ⋆
          (WordsAt 0x0ff8#32 [sc0] ⋆ WordsAt 0x0ffc#32 [fl0])))))))
    rw [hcomm] at hW
    simpa only [Std.ExtHashMap.sep_assoc] using hW
  exact ⟨hMain, hro0, hcalL, hwsL, hu1L, hx31L, hu2L, hx32L⟩

/-- **Top-Level Two-Stage Driver Theorem (`p256_verify_1core_twoStage`, ZERO Kraken types!):**
For ANY core `cid`, ANY 40 little-endian 32-bit input words `sWs ++ rWs ++ zWs ++ qxWs ++ qyWs`
in FIFO 0 (`8` words each), empty FIFOs 2 & 3, and `p256_verify_1core` loaded in core `cid`'s
local 4 KiB SRAM:
- **Stage 1 (`N₁` steps, independent of `envs`):** executes `_start`, `main` prologue, 40-word
  FIFO 0 pop loop, start cycle read (`0x9f8`), and stack spill (`0x9fa`) to `pc = 0x9fe#32`.
- **Stage 2 (`N₂` steps, independent of Stage 2's `e2`):** executes `main_pure_spec`, end cycle
  read (`0xb8e`), cycle delta, FIFO 2 push (`1#32` iff `BoringSsl.Ref.ecdsaP256VerifyFixed`
  accepts, else `0#32`), FIFO 3 push (`endClk - startClk`), and `0x0000` halt trap (`0x0b9a`). -/
theorem p256_verify_1core_twoStage
    (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (sWs rWs zWs qxWs qyWs : List (BitVec 32))
    (hsL : sWs.length = 8) (hrL : rWs.length = 8) (hzL : zWs.length = 8)
    (hqxL : qxWs.length = 8) (hqyL : qyWs.length = 8)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none)
    (hPc : c₀.pc = 0#32)
    (hLoad : VerifyImageLoaded cid sh₀)
    (hF0 : (sh₀.fifos.get 0).entries = sWs ++ rWs ++ zWs ++ qxWs ++ qyWs)
    (hF2 : (sh₀.fifos.get 2).entries = [])
    (hF3 : (sh₀.fifos.get 3).entries = []) :
    ∃ (N₁ : Nat) (idxStart : Nat)
      (fC1 : List BioCoreEnv → BioCoreState) (fS1 : List BioCoreEnv → BioSharedState),
      idxStart < N₁ ∧
      (∀ e1 : List BioCoreEnv, e1.length = N₁ →
        VerifyBioExecPure cid c₀ sh₀ (fC1 e1) (fS1 e1) e1) ∧
      (∀ e1 : List BioCoreEnv, e1.length = N₁ →
        ∃ (N₂ : Nat) (idxEnd : Nat)
          (fC2 : List BioCoreEnv → BioCoreState) (fS2 : List BioCoreEnv → BioSharedState),
          idxEnd < N₂ ∧
          ∀ e2 : List BioCoreEnv, e2.length = N₂ →
            VerifyBioExec cid (fC1 e1) (fS1 e1) (fC2 e2) (fS2 e2) e2 ∧
            (fC2 e2).trapped = true ∧
            (fC2 e2).pc = 0x0b9a#32 ∧
            ((fS2 e2).fifos.get 0).entries = [] ∧
            (fS2 e2).fifos.get 1 = sh₀.fifos.get 1 ∧
            ((fS2 e2).fifos.get 2).entries =
              [if ecdsaP256VerifyFixed
                  (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
                  (ecdsaNatToBe32 (words32Nat zWs))
                  (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs))
                then 1#32 else 0#32] ∧
            ((fS2 e2).fifos.get 3).entries =
              [(BitVec.ofNat 2 cid.val ++ (e2.getD idxEnd {}).clkCount) -
               (BitVec.ofNat 2 cid.val ++ (e1.getD idxStart {}).clkCount)] ∧
            VerifyImageLoaded cid (fS2 e2) ∧
            VerifySharedFrame cid sh₀ (fS2 e2)) := by
  let allWs := readBioWords cid sh₀ 0x0b9c#32 281
  let dmem₀ : Mem 32 := (words32ToBytes allWs).At 0x0b9c#32
  let gapWs := (allWs.drop 98).take 23
  let cal0 := (allWs.drop 121).take 28
  let ws0 := (allWs.drop 149).take 96
  let u10 := (allWs.drop 245).take 8
  let x310 := (allWs.drop 253).take 9
  let u20 := (allWs.drop 262).take 8
  let x320 := (allWs.drop 270).take 9
  let sc0 := allWs[279]'(by rw [readBioWords_length]; decide)
  let fl0 := allWs[280]'(by rw [readBioWords_length]; decide)
  let R0 : Mem 32 → Prop := WordsAt 0x0b9c#32 verify1RodataWords ⋆ WordsAt 0x0d24#32 gapWs
  obtain ⟨hMain0, hro0, hcal0L, hws0L, hu10L, hx310L, hu20L, hx320L⟩ := init_dmem_split hLoad
  have hdom0 : ∀ a : BitVec 32, a ∈ dmem₀ ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000 :=
    verify1_dmem_dom_of_mem_At allWs (readBioWords_length _ _ _ _)
  let ks₀ : MachineState 32 := ⟨⟨c₀.toScratchRegFile, dmem₀, {}⟩, Int64.ofNat 0⟩
  have hrel0 : BioKrakenRelScratch cid verify1TextImg 0#32 c₀ sh₀ ks₀ := by
    refine ⟨⟨hNotTrapped, hNoPending, by rw [hPc]; decide,
      by rw [hPc]; exact int64_ofNat_eq_zeroExtend (by decide),
      fun r hr => BioCoreState.toScratchRegFile_get_lt16 c₀ hr,
      bioMemAgrees_of_readBioWords cid sh₀ 0x0b9c#32 281 (by decide) (by decide),
      fun a ha => Or.inl ((hdom0 a).mp ha).2,
      bioCodeMatchesImage_of_verifyText hLoad.toText,
      fun a ha => by
        have hlo := ((hdom0 a).mp ha).1
        rw [verify1TextImg_size]; simp only [BitVec.toNat_ofNat]; omega⟩,
      BioCoreState.toScratchRegFile_get_x26 c₀,
      BioCoreState.toScratchRegFile_get_x27 c₀⟩
  -- Part A: `_start` + `main` prologue (`0x000 → 0x9ee`)
  have hEvStart := start_prologue_verifyStep (d := ks₀.data)
    (post := fun s => s.data.dmem = dmem₀ ∧ s.data.regs.get .x2 = 0x0df0#32 ∧
      s.data.regs.get .x10 = 0x0eb0#32 ∧ s.data.regs.get .x12 = 40#32 ∧ s.pc = Int64.ofNat 0x9ee)
    (fun d' hdm hsp hx10 hx12 => ⟨hdm, hsp, hx10, hx12, rfl⟩)
  obtain ⟨Nstart, c1, sh1, ks1, hExStart, hrel1, htxt1, hdom1, hfif1, hfr1,
    hdm1, hsp1, hx10_1, hx12_1, hpc1⟩ :=
    verifyStep_to_bioExecPure hEvStart hrel0 hLoad.toText hdom0
  have hload1 : VerifyImageLoaded cid sh1 :=
    verifyImageLoaded_of_text_rodata htxt1 (hdm1.symm ▸ hro0) hrel1.memEq
  have hpc1Bv : c1.pc = 0x9ee#32 := by
    have h1 : ks1.pc.toUInt64.toNat = c1.pc.toNat := by
      rw [hrel1.pcEq]; exact int64_toUInt64_toNat_zeroExtend c1.pc
    rw [hpc1] at h1; apply BitVec.eq_of_toNat_eq; rw [← h1]; rfl
  -- Part B: 40-word FIFO 0 pop loop (`0x9ee → 0x9f8`)
  have hmemWs1 : ks1.data.dmem =⋆ WordsAt 0x0df0#32 ws0 ⋆
      (WordsAt 0x0d80#32 cal0 ⋆ MainTail u10 x310 u20 x320 sc0 fl0 R0) := by
    rw [hdm1]
    have hm := hMain0
    rw [mainMem_eq_tail] at hm
    exact Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 cal0) (WordsAt 0x0df0#32 ws0)
      (MainTail u10 x310 u20 x320 sc0 fl0 R0) ▸ hm
  let inWs := sWs ++ rWs ++ zWs ++ qxWs ++ qyWs
  have hinWsL : inWs.length = 40 := by simp [inWs, hsL, hrL, hzL, hqxL, hqyL]
  obtain ⟨Npop, c2, sh2, ks2, ws2, hExPop, hrel2, htxt2, hload2, hdom2, hpc2Bv, hf0_2, hfo_2,
    hfr2, hsp2, hws2L, hslice2, _, hmemWs2, hro2⟩ :=
    fifo0_pop_loop_exec 40 c1 sh1 ks1 ws0 inWs (by decide) (by decide) hws0L hinWsL hrel1 htxt1
      hload1 hdom1 hpc1Bv (by rw [hfif1]; exact hF0) hsp1 (by rw [hx10_1]; decide) hx12_1
      hmemWs1 (hdm1.symm ▸ hro0)
  have hMain2 : ks2.data.dmem =⋆ MainMem cal0 ws2 u10 x310 u20 x320 sc0 fl0 R0 := by
    rw [mainMem_eq_tail]
    exact Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws2) (WordsAt 0x0d80#32 cal0)
      (MainTail u10 x310 u20 x320 sc0 fl0 R0) ▸ hmemWs2
  -- Extract slots 6..10 of `ws2` equal `sWs, rWs, zWs, qxWs, qyWs`!
  have hslots : slotWords ws2 6 = sWs ∧ slotWords ws2 7 = rWs ∧ slotWords ws2 8 = zWs ∧
      slotWords ws2 9 = qxWs ∧ slotWords ws2 10 = qyWs := by
    have hdrop48 : (ws2.drop 48).take 40 = inWs := hslice2
    have hslotEq : ∀ (k : Nat) (hk : k < 5),
        slotWords ws2 (6 + k) = (inWs.drop (8 * k)).take 8 := fun k hk => by
      unfold slotWords
      rw [← hdrop48, List.drop_take, List.take_take, List.drop_drop,
        show 8 * (6 + k) = 48 + 8 * k by omega, show min 8 (40 - 8 * k) = 8 by omega]
    have h6 := hslotEq 0 (by decide)
    have h7 := hslotEq 1 (by decide)
    have h8 := hslotEq 2 (by decide)
    have h9 := hslotEq 3 (by decide)
    have h10 := hslotEq 4 (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h6]; simp only [inWs, Nat.mul_zero, List.drop_zero, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · rw [h7]; simp only [inWs, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show 8 * 1 - sWs.length = 0 by omega, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · rw [h8]; simp only [inWs, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show 8 * 2 - sWs.length - rWs.length = 0 by omega, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · rw [h9]; simp only [inWs, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show 8 * 3 - sWs.length - rWs.length - zWs.length = 0 by omega, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    · rw [h10]; simp only [inWs, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show 8 * 4 - sWs.length - rWs.length - zWs.length - qxWs.length = 0 by omega,
        List.drop_zero, List.take_of_length_le (by omega)]
  -- Part C: `0x9f8` (`readClk` into `x13`) + `0x9fa` (`sw x13, 520(x2)` → `0x9fe`)
  -- Notice `Nsw` for `0x9fa` is 1 step (always 1 `verifyStep_sw_wordsAt`!)
  -- So Stage 1 has `N₁ := Nstart + Npop + 2`, `idxStart := Nstart + Npop`!
  let fC1 : List BioCoreEnv → BioCoreState := fun e1 => (bioCoreSteps cid c₀ sh₀ e1).1
  let fS1 : List BioCoreEnv → BioSharedState := fun e1 => (bioCoreSteps cid c₀ sh₀ e1).2
  have hStage1Full : ∀ e1 : List BioCoreEnv, e1.length = Nstart + Npop + 2 →
      let startCyc : BitVec 32 := BitVec.ofNat 2 cid.val ++ (e1.getD (Nstart + Npop) {}).clkCount
      ∃ (c3 : BioCoreState) (sh3 : BioSharedState) (ks3 : MachineState 32),
        VerifyBioExecPure cid c₀ sh₀ c3 sh3 e1 ∧
        BioKrakenRelScratch cid verify1TextImg 0#32 c3 sh3 ks3 ∧
        VerifyTextLoaded cid sh3 ∧ VerifyImageLoaded cid sh3 ∧
        (∀ a : BitVec 32, a ∈ ks3.data.dmem ↔ 0x0b9c ≤ a.toNat ∧ a.toNat < 0x1000) ∧
        (sh3.fifos.get 0).entries = [] ∧
        (∀ fid : FifoId, fid ≠ 0 → sh3.fifos.get fid = sh₀.fifos.get fid) ∧
        VerifySharedFrame cid sh₀ sh3 ∧
        ks3.data.regs.get .x2 = 0x0df0#32 ∧
        ks3.pc = Int64.ofNat 0x9fe ∧
        (ks3.data.dmem =⋆ MainMem cal0 ws2 u10 x310 u20 x320 startCyc fl0 R0) ∧
        HasVerifyRodata ks3.data.dmem := by
    intro e1 he1L
    dsimp only
    let eStart := e1.take Nstart
    let ePop := (e1.drop Nstart).take Npop
    let eClk := e1.getD (Nstart + Npop) {}
    let eSw := e1.getD (Nstart + Npop + 1) {}
    have he1Split : e1 = eStart ++ ePop ++ [eClk] ++ [eSw] := by
      apply List.ext_getElem (by simp [eStart, ePop, he1L]; omega)
      intro i hi _
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      by_cases h1 : i < Nstart
      · rw [List.getElem_append_left (by simp [eStart, he1L]; omega)]; simp [eStart]
      · rw [List.getElem_append_right (by simp [eStart, he1L]; omega)]
        simp only [eStart, List.length_take, he1L, show min Nstart (Nstart + Npop + 2) =
          Nstart by omega]
        by_cases h2 : i - Nstart < Npop
        · rw [List.getElem_append_left (by simp [ePop, he1L]; omega)]
          simp [ePop, show Nstart + (i - Nstart) = i by omega]
        · rw [List.getElem_append_right (by simp [ePop, he1L]; omega)]
          simp only [ePop, List.length_take, List.length_drop, he1L,
            show min Npop (Nstart + Npop + 2 - Nstart) = Npop by omega]
          by_cases h3 : i - Nstart - Npop = 0
          · have hiEq : i = Nstart + Npop := by omega
            subst hiEq
            simp [eClk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          · have hiEq : i = Nstart + Npop + 1 := by omega
            subst hiEq
            have hidx1 : Nstart + Npop + 1 - Nstart - Npop = 1 := by omega
            simp only [hidx1, List.getElem_cons_succ, List.getElem_cons_zero, eSw,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hExA := hExStart eStart (by simp [eStart, he1L]; omega)
    have hExB := hExPop ePop (by simp [ePop, he1L]; omega)
    let startCyc : BitVec 32 := BitVec.ofNat 2 cid.val ++ eClk.clkCount
    obtain ⟨hExClk, hrel2b⟩ := bioExec1_readClk_at hrel2 htxt2 hload2 (by simp) io_dec_9f8
      (Or.inl rfl) hpc2Bv eClk
    let c2b : BioCoreState := { c2 with regs := c2.regs.set .x13 startCyc, pc := 0x9fa#32 }
    let ks2b : MachineState 32 := ⟨{ ks2.data with regs := ks2.data.regs.set .x13 startCyc },
      Int64.ofNat 0x9fa⟩
    have hStepSw := sw_startCyc_verifyStep1 (d := ks2b.data) (startCyc := startCyc)
      (by dsimp only [ks2b]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hsp2)
      (by dsimp only [ks2b]; rw [RegFile.get_set_same _ (by decide)])
      hMain2 hro2
    obtain ⟨c3, sh3, ks3, hExSw, hrel3, htxt3, hdom3, hfif3, hfr3, hsp3, hMain3, hro3, hpc3⟩ :=
      verifyStep1_to_bioExecPure hStepSw hrel2b htxt2 hdom2
    have hload3 : VerifyImageLoaded cid sh3 :=
      verifyImageLoaded_of_text_rodata htxt3 hro3 hrel3.memEq
    refine ⟨c3, sh3, ks3, ?_, hrel3, htxt3, hload3, hdom3, by rw [hfif3]; exact hf0_2,
      fun fid hne => by rw [hfif3, hfo_2 fid hne, hfif1],
      (hfr1.trans hfr2).trans hfr3, hsp3, hpc3, hMain3, hro3⟩
    rw [he1Split]
    exact ((hExA.trans hExB).trans hExClk).trans (hExSw eSw)
  refine ⟨Nstart + Npop + 2, Nstart + Npop, fC1, fS1, by omega, fun e1 he1L => ?_, fun e1 he1L =>
    ?_⟩
  · obtain ⟨c3, sh3, _, hEx1, _⟩ := hStage1Full e1 he1L
    have hfn := verifyBioExecPure_to_bioCoreSteps_fn hEx1
    dsimp only [fC1, fS1]
    rw [hfn]
    exact hEx1
  · obtain ⟨c3, sh3, ks3, hEx1, hrel3, htxt3, hload3, hdom3, hf0_3, hfo_3, hfr3,
      hsp3, hpc3, hMain3, hro3⟩ := hStage1Full e1 he1L
    have hfn1 := verifyBioExecPure_to_bioCoreSteps_fn hEx1
    have hc3Eq : fC1 e1 = c3 := congrArg Prod.fst hfn1
    have hsh3Eq : fS1 e1 = sh3 := congrArg Prod.snd hfn1
    rw [hc3Eq, hsh3Eq]
    let startCyc : BitVec 32 := BitVec.ofNat 2 cid.val ++ (e1.getD (Nstart + Npop) {}).clkCount
    let expectRes : BitVec 32 :=
      if ecdsaP256VerifyFixed
          (ecdsaP256EncodePubSec1 (words32Nat qxWs) (words32Nat qyWs))
          (ecdsaNatToBe32 (words32Nat zWs))
          (ecdsaNatToBe32 (words32Nat rWs) ++ ecdsaNatToBe32 (words32Nat sWs))
        then 1#32 else 0#32
    -- Stage 2A: Pure `main_pure_spec` (`0x9fe → 0xb8e`)
    have hEvMain : Eventually verifyStep
        (fun s => ∃ cal' ws' u1' x31' u2' x32' flag',
          s.data.regs.get .x2 = 0x0df0#32 ∧ s.data.regs.get .x10 = expectRes ∧
          (s.data.dmem =⋆ MainMem cal' ws' u1' x31' u2' x32' startCyc flag' R0) ∧
          HasVerifyRodata s.data.dmem ∧ s.pc = Int64.ofNat 0xb8e) ks3 := by
      have hks3 : ks3 = ⟨ks3.data, Int64.ofNat 0x9fe⟩ := by cases ks3; simp_all
      rw [hks3]
      refine main_pure_spec (F := fun _ => True) hcal0L hws2L hu10L hx310L hu20L hx320L
        (fun _ _ _ _ _ _ => trivial) hsp3 hMain3 hro3 trivial
        fun d' cal' ws' u1' x31' u2' x32' flag' _ _ _ _ _ _ hsp' hx10' hm' hro' _ => ?_
      refine ⟨cal', ws', u1', x31', u2', x32', flag', hsp', ?_, hm', hro', rfl⟩
      rw [hx10']
      unfold slotVal
      rw [hslots.1, hslots.2.1, hslots.2.2.1, hslots.2.2.2.1, hslots.2.2.2.2,
        ← words32Nat_eq_evalWords32 sWs, ← words32Nat_eq_evalWords32 rWs,
        ← words32Nat_eq_evalWords32 zWs, ← words32Nat_eq_evalWords32 qxWs,
        ← words32Nat_eq_evalWords32 qyWs]
    obtain ⟨Nmain, c4, sh4, ks4, hExMain, hrel4, htxt4, hdom4, hfif4, hfr4,
      cal4, ws4, u14, x314, u24, x324, flag4, hsp4, hx10_4, hMain4, hro4, hpc4⟩ :=
      verifyStep_to_bioExecPure hEvMain hrel3 htxt3 hdom3
    have hload4 : VerifyImageLoaded cid sh4 :=
      verifyImageLoaded_of_text_rodata htxt4 hro4 hrel4.memEq
    have hpc4Bv : c4.pc = 0xb8e#32 := by
      have h1 : ks4.pc.toUInt64.toNat = c4.pc.toNat := by
        rw [hrel4.pcEq]; exact int64_toUInt64_toNat_zeroExtend c4.pc
      rw [hpc4] at h1; apply BitVec.eq_of_toNat_eq; rw [← h1]; rfl
    -- Stage 2B: `0xb8e` (readClk) + `0xb90` (lw) + `0xb94` (sub) + `0xb96` (push2) + `0xb98`
    -- (push3) + `0x0b9a` (halt)
    let fC2 : List BioCoreEnv → BioCoreState := fun e2 => (bioCoreSteps cid c3 sh3 e2).1
    let fS2 : List BioCoreEnv → BioSharedState := fun e2 => (bioCoreSteps cid c3 sh3 e2).2
    refine ⟨Nmain + 6, Nmain, fC2, fS2, by omega, fun e2 he2L => ?_⟩
    let eMain := e2.take Nmain
    let eClk2 := e2.getD Nmain {}
    let eLw := e2.getD (Nmain + 1) {}
    let eSub := e2.getD (Nmain + 2) {}
    let eP2 := e2.getD (Nmain + 3) {}
    let eP3 := e2.getD (Nmain + 4) {}
    let eHalt := e2.getD (Nmain + 5) {}
    have he2Split : e2 = eMain ++ [eClk2] ++ [eLw] ++ [eSub] ++ [eP2] ++ [eP3] ++ [eHalt] := by
      apply List.ext_getElem (by simp [eMain, he2L])
      intro i hi _
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      by_cases h1 : i < Nmain
      · rw [List.getElem_append_left (by simp [eMain, he2L]; omega)]; simp [eMain]
      · rw [List.getElem_append_right (by simp [eMain, he2L]; omega)]
        simp only [eMain, List.length_take, he2L, show min Nmain (Nmain + 6) = Nmain by omega]
        have hcases : i = Nmain ∨ i = Nmain + 1 ∨ i = Nmain + 2 ∨
            i = Nmain + 3 ∨ i = Nmain + 4 ∨ i = Nmain + 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [eClk2, eLw, eSub, eP2, eP3, eHalt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi]
    have hExM := hExMain eMain (by simp [eMain, he2L])
    let endCyc : BitVec 32 := BitVec.ofNat 2 cid.val ++ eClk2.clkCount
    obtain ⟨hExClk2, hrel4b⟩ := bioExec1_readClk_at hrel4 htxt4 hload4 (by simp) io_dec_b8e
      (Or.inr rfl) hpc4Bv eClk2
    let c4b : BioCoreState := { c4 with regs := c4.regs.set .x11 endCyc, pc := 0xb90#32 }
    let ks4b : MachineState 32 :=
      ⟨{ ks4.data with regs := ks4.data.regs.set .x11 endCyc }, Int64.ofNat 0xb90⟩
    have hStepLw := epi_lw_verifyStep1 (d := ks4b.data) (startCyc := startCyc) (endCyc := endCyc)
      (resW := expectRes)
      (by dsimp only [ks4b]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hsp4)
      (by dsimp only [ks4b]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hx10_4)
      (by dsimp only [ks4b]; rw [RegFile.get_set_same _ (by decide)]) hMain4
    obtain ⟨c5, sh5, ks5, hExLw, hrel5, htxt5, hdom5, hfif5, hfr5,
      hdm5, hx10_5, hx11_5, hx12_5, hpc5⟩ :=
      verifyStep1_to_bioExecPure hStepLw hrel4b htxt4 hdom4
    have hStepSub : verifyStep ks5 (fun s' => s'.data.dmem = ks5.data.dmem ∧
        s'.data.regs.get .x10 = expectRes ∧ s'.data.regs.get .x11 = endCyc - startCyc ∧
        s'.pc = Int64.ofNat 0xb96) := by
      have hks5 : ks5 = ⟨ks5.data, Int64.ofNat 0xb94⟩ := by cases ks5; simp_all
      rw [hks5]
      exact epi_sub_verifyStep1 hx10_5 hx11_5 hx12_5
    obtain ⟨c6, sh6, ks6, hExSub, hrel6, htxt6, hdom6, hfif6, hfr6,
      hdm6, hx10_6, hx11_6, hpc6⟩ :=
      verifyStep1_to_bioExecPure hStepSub hrel5 htxt5 hdom5
    have hro6 : HasVerifyRodata ks6.data.dmem := by rw [hdm6, hdm5]; exact hro4
    have hload6 : VerifyImageLoaded cid sh6 :=
      verifyImageLoaded_of_text_rodata htxt6 hro6 hrel6.memEq
    have hpc6Bv : c6.pc = 0xb96#32 := by
      have h1 : ks6.pc.toUInt64.toNat = c6.pc.toNat := by
        rw [hrel6.pcEq]; exact int64_toUInt64_toNat_zeroExtend c6.pc
      rw [hpc6] at h1; apply BitVec.eq_of_toNat_eq; rw [← h1]; rfl
    have hf2_6 : (sh6.fifos.get 2).entries = [] := by
      rw [hfif6, hfif5, hfif4, hfo_3 2 (by decide)]; exact hF2
    have hf3_6 : (sh6.fifos.get 3).entries = [] := by
      rw [hfif6, hfif5, hfif4, hfo_3 3 (by decide)]; exact hF3
    have hwr2 : (sh6.fifos.get 2).writable = true := by
      unfold BioFifo.writable bioFifoDepth; rw [hf2_6]; decide
    obtain ⟨hExP2, hrel7, htxt7, hload7, hfr7⟩ := bioExec1_fifoPush_at hrel6 htxt6 hload6
      (by simp) io_dec_b96 (Or.inl ⟨rfl, rfl, rfl⟩) hpc6Bv hwr2
    let c7 : BioCoreState := { c6 with pc := 0xb98#32 }
    let sh7 : BioSharedState :=
      { sh6 with fifos := sh6.fifos.set 2 ((sh6.fifos.get 2).push (ks6.data.regs.get .x10)) }
    have hwr3 : (sh7.fifos.get 3).writable = true := by
      unfold BioFifo.writable bioFifoDepth; simp [sh7, Vec4.get_set_of_ne, hf3_6]
    obtain ⟨hExP3, hrel8, htxt8, hload8, hfr8⟩ := bioExec1_fifoPush_at hrel7 htxt7 hload7
      (by simp) io_dec_b98 (Or.inr ⟨rfl, rfl, rfl⟩) rfl hwr3
    let c8 : BioCoreState := { c7 with pc := 0x0b9a#32 }
    let sh8 : BioSharedState :=
      { sh7 with fifos := sh7.fifos.set 3 ((sh7.fifos.get 3).push (ks6.data.regs.get .x11)) }
    have hExHalt : VerifyBioExec cid c8 sh8 { c8 with trapped := true } sh8 [eHalt] :=
      verifyBioExec_halt_0b9a cid c8 sh8 eHalt hload8 hrel8.notTrapped hrel8.noPending rfl
    have hExAll2 : VerifyBioExec cid c3 sh3 { c8 with trapped := true } sh8 e2 := by
      rw [he2Split]
      exact (((((hExM.trans hExClk2).trans (hExLw eLw)).trans (hExSub eSub)).trans
        (hExP2 eP2)).trans (hExP3 eP3)).transExec hExHalt
    have hfn2 := hExAll2.to_bioCoreSteps_fn
    have hcF : fC2 e2 = { c8 with trapped := true } := congrArg Prod.fst hfn2
    have hshF : fS2 e2 = sh8 := congrArg Prod.snd hfn2
    rw [hcF, hshF]
    refine ⟨hExAll2, rfl, rfl, ?_, ?_, ?_, ?_, hload8,
      (((((hfr3.trans hfr4).trans hfr5).trans hfr6).trans hfr7).trans hfr8)⟩
    · simp only [sh8, sh7, Vec4.get_set_of_ne _ (by decide : (3 : FifoId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 0), hfif6, hfif5, hfif4]
      exact hf0_3
    · simp only [sh8, sh7, Vec4.get_set_of_ne _ (by decide : (3 : FifoId) ≠ 1),
        Vec4.get_set_of_ne _ (by decide : (2 : FifoId) ≠ 1), hfif6, hfif5, hfif4]
      exact hfo_3 1 (by decide)
    · simp only [sh8, sh7, Vec4.get_set_of_ne _ (by decide : (3 : FifoId) ≠ 2),
        Vec4.get_set_same, BioFifo.push, hwr2, ↓reduceIte, hf2_6, List.nil_append, hx10_6]
      rfl
    · simp only [sh8, Vec4.get_set_same, BioFifo.push, hwr3, ↓reduceIte,
        show (sh7.fifos.get 3).entries = [] by simp [sh7, Vec4.get_set_of_ne, hf3_6],
        List.nil_append, hx11_6]
      rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
