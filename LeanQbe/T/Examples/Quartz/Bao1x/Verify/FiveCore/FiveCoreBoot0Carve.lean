/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0OuterAvoid
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0CryptoCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Loops
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Finale
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519Rfc8032Bridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitProof
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Real-Boot Environment, Causal Digest Patching, & Certified Crypto Wrappers
(`FiveCoreBoot0Carve`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) providing:
1. Concrete real-boot `fiveCoreBaseEnv : MmioEnv 32` (with LCG TRNG passing health checks,
   unmapped M2 pubkey/OWC mirrors, DUART ready, PLL lock, TIMER0 pending, `COMBOHASH_SFR_FR = 1`),
   causal `withWordsFrom` burst patcher, `fiveCoreMmioVal` oracle for `rxRunDirect`, and automatic
   liveness/contract preservation across any `EnvNonDigestEq` causal digest patch.
2. General `Boot0Steps` suffix/monotonicity/no-revisit lemmas (`mmioLog` growth, `countOpt2Ifstart`,
   `stBoot1` halt, `die_no_std` self-loop) + single-step MMIO growth lemmas.
3. Self-contained separation-logic memory carving helpers (zero edits to `Boot0/`).
4. Composed semantic + avoidance wrappers for `DECOMP`, `VERIFY_ST` (`sc1`), and `VERIFY_PH`
   (`validate_image` slots `0..3`, eliminating early-reject via
   `bao1xBoot0_internalSignature_tryFrom_correct`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Concrete Real-Boot Environment & Causal Burst Patching (`@[expose] public`) -/

@[expose] public section

/-- Unmapped M2 read-only mirror bytes (burned-in key slots at `0x603E_0080..0x603E_00FF` and
`0x6040_01A0..0x6040_0243`, and `0x03` across `0x603E_0100..0x603E_FFFF`). -/
def fiveCoreRoM2Byte (a : Nat) : UInt8 :=
  if 0x603E_0080 ≤ a && a < 0x603E_0100 then
    let off := a - 0x603E_0080
    boot0ByteAt (0xBC + 36 * (off / 32) + off % 32)
  else if 0x603E_0100 ≤ a && a < 0x603F_0000 then
    0x03
  else if 0x6040_01A0 ≤ a && a < 0x6040_0220 then
    let off := a - 0x6040_01A0
    if off % 32 < 31 then boot0ByteAt (0xBC + 36 * (off / 32) + off % 32) else 0
  else if 0x6040_0240 ≤ a && a < 0x6040_0244 then
    boot0ByteAt (0xBC + 36 * (a - 0x6040_0240) + 31)
  else 0

/-- Little-endian multi-byte assembly from `fiveCoreRoM2Byte`. -/
def fiveCoreRoM2Read (addr : BitVec 32) : Nat → Nat
  | 0 => 0
  | n + 1 => (fiveCoreRoM2Byte addr.toNat).toNat ||| ((fiveCoreRoM2Read (addr + 1#32) n) <<< 8)

/-- Base `MmioEnv` read function matching Baochip-1x boot hardware + LCG TRNG + unmapped M2. -/
def fiveCoreBaseMmioRead (t : Nat) (addr : BitVec 32) (w : Nat) : BitVec w :=
  if addr == 0x4002_b00c#32 then BitVec.ofNat w 1
  else if addr == 0x4004_0010#32 then BitVec.ofNat w 1
  else if addr == 0xe001_c018#32 then BitVec.ofNat w 1
  else if addr == 0x4004_2008#32 then BitVec.ofNat w 0
  else if (addr &&& 0xFFFF_F000#32) == 0x4002_E000#32 then
    if (addr &&& 0xFF#32) == 0x0C#32 then BitVec.ofNat w 0x10
    else BitVec.ofNat w (((t * 1664525 + 1013904223) ^^^ (t >>> 3)) % 2 ^ 32)
  else if 0x603E_0080 ≤ addr.toNat && addr.toNat < 0x6040_0244 then
    BitVec.ofNat w (fiveCoreRoM2Read addr (w / 8))
  else BitVec.ofNat w 0

/-- Base concrete real-boot `MmioEnv 32` (patched causally per `COMBOHASH` burst). -/
def fiveCoreBaseEnv : MmioEnv 32 where
  mmioRead := fiveCoreBaseMmioRead
  extMip := fun _ => 0#32

/-- Causally patch `env0` from tick `t0` onwards so that 32-bit `COMBOHASH` digest-window reads
`0x4002_0600 + 4 * j` return `ws.getD j 0#32` (used for KAT burst 0 and `sc1` bursts 1–2). -/
def withWordsFrom (t0 : Nat) (env0 : MmioEnv 32) (ws : List (BitVec 32)) : MmioEnv 32 :=
  patchEnvFrom t0 env0 (fun t addr w =>
    if w == 32 && isCombohashDigestAddrB addr then
      (ws.getD ((addr.toNat - 0x4002_0600) / 4) 0#32).setWidth w
    else env0.mmioRead t addr w)

/-- Pure `rxRunDirect` MMIO oracle matching `fiveCoreBaseEnv` (and optional digest words `ws`). -/
def fiveCoreMmioVal (t0 : Nat) (ws : Option (List (BitVec 32)))
    (dt : Nat) (addr : BitVec 32) (w : Nat) : Option (BitVec 32) :=
  if w == 32 && isCombohashDigestAddrB addr then
    match ws with
    | some l => some (l.getD ((addr.toNat - 0x4002_0600) / 4) 0#32)
    | none => none
  else if isCombohashDigestAddrB addr || !(w ≤ 32) then none
  else some ((fiveCoreBaseMmioRead (t0 + dt) addr w).zeroExtend 32)

/-- Challenge message for `validate_image` slot `k : Fin 4` (`VERIFY_PH`). -/
def vexSlotChalMsg (k : Fin 4) : List UInt8 :=
  ed25519phDom2 1 [] ++ vexRBytes ++
    bv256ToLEBytes (bao1xBoot0Pubkeys k).pk ++ sha512 vexStage1SignedPayloadBytes

/-- Challenge message for `boot0` FIDO2 self-check (`VERIFY_ST`). -/
def sc1ChalMsg : List UInt8 :=
  sc1RBytes ++ bv256ToLEBytes (bao1xBoot0Pubkeys ⟨0, by decide⟩).pk ++ sc1MsgBytes

end -- @[expose] public section

/-! ## 2. Environment Liveness, Causal Patching, & `RxEnvAgrees` Bridges -/

public section

theorem withWordsFrom_agrees_lt (t0 : Nat) (env0 : MmioEnv 32) (ws : List (BitVec 32)) :
    ∀ t < t0, ∀ addr w, (withWordsFrom t0 env0 ws).mmioRead t addr w = env0.mmioRead t addr w :=
  patchEnvFrom_agrees_lt t0 env0 _

theorem withWordsFrom_nonDigestEq (t0 : Nat) (env0 : MmioEnv 32) (ws : List (BitVec 32)) :
    EnvNonDigestEq (withWordsFrom t0 env0 ws) env0 := by
  refine ⟨rfl, fun t addr w hNd => ?_⟩
  unfold withWordsFrom patchEnvFrom; dsimp only
  split
  · rfl
  · simp [hNd]

theorem withWordsFrom_steps_lt {t0 n : Nat} {env0 : MmioEnv 32} {ws : List (BitVec 32)}
    {s0 s1 : MmioState 32} (hSteps : Boot0Steps env0 n s0 s1) (hTick : s1.tick ≤ t0) :
    Boot0Steps (withWordsFrom t0 env0 ws) n s0 s1 :=
  patchEnvFrom_steps_lt hSteps hTick

theorem withWordsFrom_avoids_lt {t0 n : Nat} {env0 : MmioEnv 32} {ws : List (BitVec 32)}
    {P : BitVec 32 → Prop} {s0 s1 : MmioState 32}
    (hAv : Boot0StepsAvoids env0 P n s0 s1) (hTick : s1.tick ≤ t0) :
    Boot0StepsAvoids (withWordsFrom t0 env0 ws) P n s0 s1 :=
  patchEnvFrom_avoids_lt hAv hTick

theorem fiveCoreMmioVal_agrees_base {env : MmioEnv 32} (t0 : Nat)
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    RxEnvAgrees t0 env (fiveCoreMmioVal t0 none) := by
  intro dt addr w v h
  unfold fiveCoreMmioVal at h
  by_cases hD : isCombohashDigestAddrB addr = true
  · by_cases h32 : w = 32
    · subst h32; simp [hD] at h
    · have h32f : (w == 32) = false := beq_false_of_ne h32
      simp [hD, h32f] at h
  · have hDf : isCombohashDigestAddrB addr = false := by
      cases hc : isCombohashDigestAddrB addr; rfl; exact absurd hc hD
    by_cases hW : w ≤ 32
    · simp only [hDf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hW, decide_true,
        Bool.not_true, Bool.or_self, Option.some.injEq] at h
      subst h; rw [hNd.2 (t0 + dt) addr w hDf]
      change fiveCoreBaseMmioRead (t0 + dt) addr w =
        ((fiveCoreBaseMmioRead (t0 + dt) addr w).setWidth 32).setWidth w
      exact ((BitVec.setWidth_setWidth_of_le (fiveCoreBaseMmioRead (t0 + dt) addr w) hW).trans
        (BitVec.setWidth_eq _)).symm
    · simp [hDf, hW] at h

theorem fiveCoreMmioVal_agrees_words {env0 : MmioEnv 32} (t0 : Nat) (ws : List (BitVec 32))
    (hNd : EnvNonDigestEq env0 fiveCoreBaseEnv) :
    RxEnvAgrees t0 (withWordsFrom t0 env0 ws) (fiveCoreMmioVal t0 (some ws)) := by
  intro dt addr w v h
  unfold fiveCoreMmioVal at h
  by_cases hD : isCombohashDigestAddrB addr = true
  · by_cases h32 : w = 32
    · subst h32
      simp only [beq_self_eq_true, hD, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold withWordsFrom patchEnvFrom; dsimp only
      rw [ite_eq_right (by omega)]
      simp only [beq_self_eq_true, hD, Bool.and_self, ↓reduceIte, BitVec.setWidth_eq]
    · have h32f : (w == 32) = false := beq_false_of_ne h32
      simp [hD, h32f] at h
  · have hDf : isCombohashDigestAddrB addr = false := by
      cases hc : isCombohashDigestAddrB addr; rfl; exact absurd hc hD
    by_cases hW : w ≤ 32
    · simp only [hDf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hW, decide_true,
        Bool.not_true, Bool.or_self, Option.some.injEq] at h
      subst h
      have hNd' := envNonDigestEq_trans (withWordsFrom_nonDigestEq t0 env0 ws) hNd
      rw [hNd'.2 (t0 + dt) addr w hDf]
      change fiveCoreBaseMmioRead (t0 + dt) addr w =
        ((fiveCoreBaseMmioRead (t0 + dt) addr w).setWidth 32).setWidth w
      exact ((BitVec.setWidth_setWidth_of_le (fiveCoreBaseMmioRead (t0 + dt) addr w) hW).trans
        (BitVec.setWidth_eq _)).symm
    · simp [hDf, hW] at h

theorem fiveCoreEnv_duartReady {env : MmioEnv 32} (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    DuartReadyLiveness env := fun t => ⟨0, by
  rw [Nat.mul_zero, Nat.add_zero, hNd.2 t (HW_DUART_BASE + 8#32) 32 (by decide)]
  unfold fiveCoreBaseEnv fiveCoreBaseMmioRead; simp [HW_DUART_BASE]⟩

theorem fiveCoreEnv_timer0Pending {env : MmioEnv 32} (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    Timer0PendingLiveness env := fun t => ⟨0, by
  rw [Nat.mul_zero, Nat.add_zero, hNd.2 t (HW_TIMER0_BASE + 0x18#32) 32 (by decide)]
  unfold fiveCoreBaseEnv fiveCoreBaseMmioRead; simp [HW_TIMER0_BASE]⟩

theorem fiveCoreEnv_pllLock {env : MmioEnv 32} (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    ∀ t : Nat, env.mmioRead t (HW_SYSCTRL_BASE + 0x010#32) 32 &&& 1#32 = 1#32 := fun t => by
  rw [hNd.2 t (HW_SYSCTRL_BASE + 0x010#32) 32 (by decide)]
  unfold fiveCoreBaseEnv fiveCoreBaseMmioRead; simp [HW_SYSCTRL_BASE]

theorem fiveCoreEnv_vaChReady {env : MmioEnv 32} (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    VaChReady env := fun t => by
  rw [hNd.2 t 0x4002_b00c#32 32 (by decide)]
  unfold fiveCoreBaseEnv fiveCoreBaseMmioRead; simp

theorem fiveCoreEnv_combohashDone {env : MmioEnv 32} (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    CombohashDoneLiveness env := fun t => ⟨0, by
  rw [Nat.mul_zero, Nat.add_zero, hNd.2 t (HW_COMBOHASH_BASE + 0x00c#32) 32 (by decide)]
  unfold fiveCoreBaseEnv fiveCoreBaseMmioRead; simp [HW_COMBOHASH_BASE]⟩

theorem fiveCoreEnv_combohashDoneDriver {env : MmioEnv 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    CombohashDriver.CombohashDoneLiveness env :=
  fiveCoreEnv_combohashDone hNd

noncomputable def fiveCoreEnv_outerContracts {env : MmioEnv 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) : OuterWrapperContracts env :=
  let hLive := fiveCoreEnv_combohashDoneDriver hNd
  { hLive := hLive
  , verifyRaw :=
      { stackWords := 1856
      , hStackPos := by decide
      , run := fun st frame spBase pOut vkPtr sigPtr msgPtr ra prehashed stackW outInit
            axW ayW azW atW pkB sigB msg A hLay hMsg hPc hSp hA0 hA1 hA2 hA3 hA4 hA5 hRa hRaAl
            hSpAl hSpSr hOutAl hOutSr _ hVkNW hVkDom _ hSigSr hMsgLt hMsgNW hMsgDisjSt hRemAl
            hBAX hBAY hBAZ hBAT hAX hAY hAZ hAT hSLt hMem => by
          obtain ⟨k, st', pfxRd, pfxWr, rWords, stackW', rCalcB, hB, hL, hRd, hWr, hOpt2, _, hPc',
            hSp', hCal, hLay', hMem', hSpec⟩ :=
            bao1xBoot0_verify_raw_correct env hLive st frame spBase pOut vkPtr sigPtr msgPtr ra
              prehashed stackW outInit axW ayW azW atW pkB sigB msg A hLay hMsg hPc hSp hA0 hA1
              hA2 hA3 hA4 hA5 hRa hRaAl hSpAl hSpSr hOutAl hOutSr hVkNW hVkDom hSigSr hMsgLt
              hMsgNW hMsgDisjSt hRemAl hBAX hBAY hBAZ hBAT hAX hAY hAZ hAT hSLt hMem
          exact ⟨k, st', pfxRd, pfxWr, rWords, stackW', rCalcB, hB, hL, hRd, hWr, hOpt2, hPc',
            hSp', hCal, hLay', hMem', hSpec⟩ } }

theorem fiveCoreEnv_outerContracts_stackWords {env : MmioEnv 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    (fiveCoreEnv_outerContracts hNd).verifyRaw.stackWords = 1856 := by rfl

/-! ## 3. General `Boot0Steps` Monotonicity, Halt, Self-Loop & Uniqueness Lemmas -/

theorem cw_pc64_to32 (v : BitVec 32) : (pc64 v).toBitVec.setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  unfold pc64
  rw [BitVec.toNat_setWidth, Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide)), Nat.mod_eq_of_lt v.isLt]

private theorem cw_mmioSteps_split {img : ByteArray} {env : MmioEnv bao1xCfg.bits} :
    ∀ {n m : Nat} {s0 s2 : MmioState bao1xCfg.bits},
      MmioByteSteps bao1xCfg img BOOT0_START env (n + m) s0 s2 →
      ∃ s1, MmioByteSteps bao1xCfg img BOOT0_START env n s0 s1 ∧
            MmioByteSteps bao1xCfg img BOOT0_START env m s1 s2
  | 0, _, s0, _, h => ⟨s0, .refl _, by simpa using h⟩
  | n + 1, m, s0, s2, h => by
    rw [Nat.add_right_comm] at h
    cases h with
    | step hs hrest =>
      obtain ⟨s1, hA, hB⟩ := cw_mmioSteps_split hrest
      exact ⟨s1, .step hs hA, hB⟩

private theorem cw_mmioSteps_succ_step {img : ByteArray} {env : MmioEnv bao1xCfg.bits} {k : Nat}
    {s0 s2 : MmioState bao1xCfg.bits}
    (h : MmioByteSteps bao1xCfg img BOOT0_START env (k + 1) s0 s2) :
    ∃ s1, MmioByteStep bao1xCfg img BOOT0_START env s0 s1 ∧
          MmioByteSteps bao1xCfg img BOOT0_START env k s1 s2 := by
  cases h with
  | step hs hrest => exact ⟨_, hs, hrest⟩

theorem cw_boot0Steps_split {env : MmioEnv 32} {n m : Nat} {s0 s2 : MmioState 32}
    (h : Boot0Steps env (n + m) s0 s2) :
    ∃ s1, Boot0Steps env n s0 s1 ∧ Boot0Steps env m s1 s2 :=
  cw_mmioSteps_split h

theorem boot0Steps_suffix_of_le {env : MmioEnv 32} {n m : Nat} {s0 s1 s2 : MmioState 32}
    (h1 : Boot0Steps env n s0 s1) (h2 : Boot0Steps env m s0 s2) (hLe : n ≤ m) :
    Boot0Steps env (m - n) s1 s2 := by
  have hSplit : m = n + (m - n) := by omega
  rw [hSplit] at h2
  obtain ⟨sm, hA, hB⟩ := cw_boot0Steps_split h2
  have hEq : sm = s1 := MmioByteSteps.deterministic hA h1
  subst hEq; exact hB

theorem boot0Steps_mmioLog_ne_of_prefix_grow {env : MmioEnv 32} {n m : Nat}
    {s0 s1 s2 : MmioState 32} (h1 : Boot0Steps env n s0 s1) (h2 : Boot0Steps env m s0 s2)
    (hGrow : s0.mmioLog.length < s1.mmioLog.length) (hLe : n ≤ m) :
    s2.mmioLog ≠ s0.mmioLog := by
  have hTail := boot0Steps_suffix_of_le h1 h2 hLe
  rcases boot0Steps_mmioLogExtends hTail with ⟨pfx, hEq⟩
  intro hC; rw [hC] at hEq
  have hL := congrArg List.length hEq; rw [List.length_append] at hL; omega

theorem boot0Steps_countOpt2_ge_of_prefix {env : MmioEnv 32} {n m : Nat}
    {s0 s1 s2 : MmioState 32} {pfx1 pfx2 : List (MmioEvent 32)}
    (h1 : Boot0Steps env n s0 s1) (h2 : Boot0Steps env m s0 s2) (hLe : n ≤ m)
    (hL1 : s1.mmioLog = pfx1 ++ s0.mmioLog) (hL2 : s2.mmioLog = pfx2 ++ s0.mmioLog) :
    countOpt2Ifstart pfx1 ≤ countOpt2Ifstart pfx2 := by
  have hTail := boot0Steps_suffix_of_le h1 h2 hLe
  rcases boot0Steps_mmioLogExtends hTail with ⟨pfxT, hEq⟩
  rw [hL2, hL1, ← List.append_assoc] at hEq
  have hP : pfx2 = pfxT ++ pfx1 := List.append_cancel_right hEq
  rw [hP, countOpt2Ifstart_append]; omega

theorem boot0Steps_no_revisit_of_avoid_and_grow {env : MmioEnv 32} {n : Nat}
    {pc : BitVec 32} {s0 s1 : MmioState 32}
    (h1 : Boot0Steps env n s0 s1)
    (hAv : ∀ j, 1 ≤ j → j < n → ∀ sj, Boot0Steps env j s0 sj → pc32 sj ≠ pc)
    (hGrow : s0.mmioLog.length < s1.mmioLog.length) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m s0 s2 → s2.mach.pc = pc64 pc → s2.mmioLog ≠ s0.mmioLog := by
  intro m hm s2 h2 hPc2
  by_cases hLt : m < n
  · exfalso; exact hAv m hm hLt s2 h2 (by unfold pc32; rw [hPc2]; exact cw_pc64_to32 pc)
  · exact boot0Steps_mmioLog_ne_of_prefix_grow h1 h2 hGrow (by omega)

theorem boot0Steps_no_revisit_of_avoid_and_halt {env : MmioEnv 32} {n : Nat}
    {pc : BitVec 32} {s0 sHalt : MmioState 32}
    (h1 : Boot0Steps env n s0 sHalt)
    (hAv : ∀ j, 1 ≤ j → j < n → ∀ sj, Boot0Steps env j s0 sj → pc32 sj ≠ pc)
    (hHaltPc : sHalt.mach.pc = pc64 BOOT1_START)
    (hNe : pc ≠ BOOT1_START) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m s0 s2 → s2.mach.pc ≠ pc64 pc := by
  intro m hm s2 h2 hPc2
  by_cases hLt : m < n
  · exact hAv m hm hLt s2 h2 (by unfold pc32; rw [hPc2]; exact cw_pc64_to32 pc)
  · by_cases hEq : m = n
    · subst hEq
      have hS := MmioByteSteps.deterministic h2 h1
      rw [hS, hHaltPc] at hPc2
      have h32 := congrArg (fun p => p.toBitVec.setWidth 32) hPc2
      rw [cw_pc64_to32, cw_pc64_to32] at h32; exact hNe h32.symm
    · have hTail := boot0Steps_suffix_of_le h1 h2 (by omega)
      have hPos : m - n = (m - n - 1) + 1 := by omega
      rw [hPos] at hTail
      obtain ⟨_, hStep, _⟩ := cw_mmioSteps_succ_step hTail
      exact boot0Steps_no_step_at_boot1 hHaltPc hStep

private theorem cw_mmioSteps_selfLoop {img : ByteArray} {env : MmioEnv 32} {loopPc : BitVec 32}
    (hStep : ∀ s : MmioState 32, s.mach.pc = pc64 loopPc →
      ∀ s', MmioByteStep bao1xCfg img BOOT0_START env s s' → s'.mach.pc = pc64 loopPc) :
    ∀ k (s s' : MmioState 32), s.mach.pc = pc64 loopPc →
      MmioByteSteps bao1xCfg img BOOT0_START env k s s' → s'.mach.pc = pc64 loopPc
  | 0, _, _, hp, .refl _ => hp
  | _ + 1, s, s', hp, .step hs hrest => cw_mmioSteps_selfLoop hStep _ _ s' (hStep s hp _ hs) hrest

theorem boot0Steps_no_revisit_of_avoid_and_selfLoop {env : MmioEnv 32} {n : Nat}
    {pc loopPc : BitVec 32} {s0 sLoop : MmioState 32}
    (h1 : Boot0Steps env n s0 sLoop)
    (hAv : ∀ j, 1 ≤ j → j < n → ∀ sj, Boot0Steps env j s0 sj → pc32 sj ≠ pc)
    (hLoopPc : sLoop.mach.pc = pc64 loopPc)
    (hLoopStep : ∀ s : MmioState 32, s.mach.pc = pc64 loopPc →
      ∀ s', Boot0Step env s s' → s'.mach.pc = pc64 loopPc)
    (hNe : pc ≠ loopPc) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m s0 s2 → s2.mach.pc ≠ pc64 pc := by
  intro m hm s2 h2 hPc2
  by_cases hLt : m < n
  · exact hAv m hm hLt s2 h2 (by unfold pc32; rw [hPc2]; exact cw_pc64_to32 pc)
  · have hTail := boot0Steps_suffix_of_le h1 h2 (by omega)
    have hL := cw_mmioSteps_selfLoop hLoopStep (m - n) sLoop s2 hLoopPc hTail
    rw [hL] at hPc2
    have h32 := congrArg (fun p => p.toBitVec.setWidth 32) hPc2
    rw [cw_pc64_to32, cw_pc64_to32] at h32; exact hNe h32.symm

/-- Single-step `SW` to an unmapped MMIO address strictly grows `mmioLog.length` by `1`. -/
theorem cw_step_mmio_sw_grow (env : MmioEnv 32) {x : BitVec 32} {st : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {rs2 breg : Reg} {imm : Int64}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc)
    (hd : boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩))
    (hAl : isAligned .W32 (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) = true)
    (hUnm : realUnmappedAddrB (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) = true) :
    ∃ st1, Boot0Step env st st1 ∧
      st1.mmioLog = .write (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32)
        (st.mach.data.regs.get rs2) 32 :: st.mmioLog ∧
      st.mmioLog.length < st1.mmioLog.length := by
  have hNone : Mem.loadInt st.mach.data.dmem
      (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32) 4 = none :=
    realUnmapped_loadInt_none hInv.2.2.2.2 (realUnmappedAddr_of_bool hUnm) (by decide)
  have hAlF : (!isAligned .W32 (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32)) = false :=
    by
    rw [hAl]; rfl
  let st1 : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
               csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
               pc64 (pc + BitVec.ofNat 32 sz)⟩
    , mmioLog := .write (st.mach.data.regs.get breg + imm.toBitVec.setWidth 32)
        (st.mach.data.regs.get rs2) 32 :: st.mmioLog
    , tick := st.tick + 1 }
  refine ⟨st1, boot0Step_of_eval hPc hd fun uCause => ?_, rfl, by simp [st1]⟩
  unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp! MachineData.store
  dsimp only [Config.bits, Config.xlen, Xlen.bits, Config.priv, bao1xCfg, evalEffectsMmio,
    MemWidth.bytes, MemWidth.bits]
  rw [ite_eq_right (by rw [hAlF]; decide)]
  have hReq : ∀ (orig : MachineState 32) (k : Unit → Effects 32) (a b : BitVec 32),
      evalEffectsMmio PrivMode.M env orig st.tick st.mmioLog
        (Kraken.require_access Kraken.Effects.require_write_access a b k) uCause =
      evalEffectsMmio PrivMode.M env orig st.tick st.mmioLog (k ()) uCause := by
    intro orig k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
  rw [hReq, hNone]
  simp only [evalEffectsMmio, BitVec.setWidth_eq, Int.toBytes_length,
    BitVec.ofInt_ofBytes_toBytes 32 4 rfl, cw_pc64_to32]
  rfl

end -- public section

/-! ## 4. Self-Contained Separation-Logic Memory Carving Helpers (Zero `Boot0/` Edits) -/

public theorem cw_mem_carve_at (dmem : Mem 32) (base : BitVec 32) (bs : List UInt8)
    (hLen : bs.length ≤ 2 ^ 32)
    (hGet : ∀ i (hi : i < bs.length), dmem.get? (base + BitVec.ofNat 32 i) = some bs[i]) :
    ∃ rest : Mem 32,
      (Eq (bs.At base) ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, bs.length ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < bs.length → rest.get? k = none) := by
  let rest : Mem 32 :=
    (List.range bs.length).foldl (fun acc i => acc.erase (base + BitVec.ofNat 32 i)) dmem
  have hRestGet : ∀ k : BitVec 32,
      rest.get? k = if bs.length ≤ (k - base).toNat then dmem.get? k else none :=
    foldl_erase_get? base bs.length dmem hLen
  have hUnion : (bs.At base).union rest = dmem := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        get?_At bs base k hLen, ← Std.ExtHashMap.get?_eq_getElem?,
        ← Std.ExtHashMap.get?_eq_getElem?, hRestGet k]
    by_cases hLt : (k - base).toNat < bs.length
    · rw [List.getElem?_eq_getElem hLt, ite_eq_right (by omega), Option.none_or]
      have hSelf : base + BitVec.ofNat 32 (k - base).toNat = k := by
        have hEq : BitVec.ofNat 32 (k - base).toNat = k - base :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (k - base).isLt)
        rw [hEq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hG := hGet (k - base).toNat hLt
      rw [hSelf] at hG; exact hG.symm
    · have hGe : bs.length ≤ (k - base).toNat := by omega
      rw [List.getElem?_eq_none hGe, ite_eq_left hGe, Option.or_none]
  have hInter : (bs.At base).inter rest = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    by_cases hLt : (k - base).toNat < bs.length
    · exact extHashMap_not_mem_of_get?_none (by rw [hRestGet k, ite_eq_right (by omega)]) hk.2
    · exact extHashMap_not_mem_of_get?_none
        (by rw [Std.ExtHashMap.get?_eq_getElem?, get?_At bs base k hLen,
                List.getElem?_eq_none (by omega)]) hk.1
  refine ⟨rest, ?_, fun k hk => by rw [hRestGet k, ite_eq_left hk],
    fun k hk => by rw [hRestGet k, ite_eq_right (by omega)]⟩
  rw [LeanQbe.T.sep_iff]; exact ⟨bs.At base, rest, hUnion, hInter, rfl, rfl⟩

public theorem cw_mem_carve_sram_words (dmem0 dmem : Mem 32) (base : BitVec 32) (nWords : Nat)
    (hSram : SramMapped dmem0) (hSpan : InSramSpan base (4 * nWords))
    (hAgree : ∀ i < 4 * nWords, dmem.get? (base + BitVec.ofNat 32 i) =
      dmem0.get? (base + BitVec.ofNat 32 i)) :
    ∃ (w : Nat → BitVec 32) (rest : Mem 32),
      ((CryptoRegionV2.word base nWords w).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, 4 * nWords ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < 4 * nWords → rest.get? k = none) := by
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hNW : base.toNat + 4 * nWords < 2 ^ 32 := by have := hSpan.2; omega
  have hEx : ∀ i < 4 * nWords, ∃ b : UInt8, dmem.get? (base + BitVec.ofNat 32 i) = some b := by
    intro i hi; rw [hAgree i hi]
    have hAdd : (base + BitVec.ofNat 32 i).toNat = base.toNat + i :=
      bv32_add_ofNat_toNat_ow (by omega)
    exact hSram _ (by have := hSpan.1; omega) (by have := hSpan.2; omega)
  let bFn : Nat → UInt8 := fun i => if hi : i < 4 * nWords then Classical.choose (hEx i hi) else 0
  let bs : List UInt8 := (List.range (4 * nWords)).map bFn
  have hLen : bs.length = 4 * nWords := by simp [bs]
  have hGet : ∀ i (hi : i < bs.length), dmem.get? (base + BitVec.ofNat 32 i) = some bs[i] := by
    intro i hi; have hi' : i < 4 * nWords := by omega
    simp only [bs, List.getElem_map, List.getElem_range, bFn, hi', ↓reduceDIte]
    exact Classical.choose_spec (hEx i hi')
  obtain ⟨rest, hSep, hOut, hIn⟩ := cw_mem_carve_at dmem base bs (by omega) hGet
  let w : Nat → BitVec 32 := fun j => CombohashDriver.bytesU32LEAt bs (4 * j)
  rw [← wordRegionV2_bytesU32LEAt base nWords bs hLen] at hSep
  exact ⟨w, rest, hSep, fun k hk => hOut k (by omega), fun k hk => hIn k (by omega)⟩

public theorem cw_loadInt1_get? {dmem : Mem 32} {a : BitVec 32} {b : UInt8}
    (h : Mem.loadInt dmem a 1 = some (b.toNat : Int)) : dmem.get? a = some b := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
    id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at h
  cases hG : dmem.get? a with
  | none => rw [hG] at h; cases h
  | some b' =>
    rw [hG] at h
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, Int.ofBytes,
      List.foldr_cons, List.foldr_nil] at h
    have h1 : b'.toBitVec.toNat = b'.toNat := rfl
    have h2 : b.toBitVec.toNat = b.toNat := rfl
    exact congrArg some (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by omega)))

public theorem cw_loadU32_get? {dmem : Mem 32} {a v : BitVec 32} (h : memLoadU32 dmem a v) :
    ∀ j < 4, dmem.get? (a + BitVec.ofNat 32 j) =
      some (UInt8.ofBitVec ((v >>> (8 * j)).setWidth 8)) := by
  unfold memLoadU32 at h
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  change (([0, 1, 2, 3].map fun j => dmem.get? (a + BitVec.ofNat 32 j)).mapM id).map
    Int.ofBytes = some (v.toNat : Int) at h
  simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
    Option.pure_def, Option.bind_eq_bind] at h
  cases h0 : dmem.get? (a + BitVec.ofNat 32 0) with
  | none => rw [h0] at h; cases h
  | some b0 =>
    cases h1 : dmem.get? (a + BitVec.ofNat 32 1) with
    | none => rw [h0, h1] at h; cases h
    | some b1 =>
      cases h2 : dmem.get? (a + BitVec.ofNat 32 2) with
      | none => rw [h0, h1, h2] at h; cases h
      | some b2 =>
        cases h3 : dmem.get? (a + BitVec.ofNat 32 3) with
        | none => rw [h0, h1, h2, h3] at h; cases h
        | some b3 =>
          rw [h0, h1, h2, h3] at h
          simp only [Option.bind_some, Option.map_some, Option.some.injEq,
            Int.ofBytes, List.foldr_cons, List.foldr_nil] at h
          have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
          have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
          have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
          have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
          have hSum : v.toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 +
              b3.toNat * 16777216 := by omega
          intro j hj
          have hC : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hC with rfl | rfl | rfl | rfl
          · rw [h0]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change b0.toNat = ((v >>> 0).setWidth 8).toNat
            rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, hSum]; omega
          · rw [h1]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change b1.toNat = ((v >>> 8).setWidth 8).toNat
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
              hSum]; omega
          · rw [h2]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change b2.toNat = ((v >>> 16).setWidth 8).toNat
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
              hSum]; omega
          · rw [h3]; congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change b3.toNat = ((v >>> 24).setWidth 8).toNat
            rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
              hSum]; omega

public theorem cw_mem_carve_rodata (dmem0 dmem : Mem 32) (off len : Nat)
    (hLayout : Bao1xMmioMemLayout dmem0) (hFit : off + len ≤ bao1xBoot0Size)
    (hAgree : ∀ i < len, dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) =
      dmem0.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.rodata off len).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, len ≤ (k - (BOOT0_START + BitVec.ofNat 32 off)).toNat →
        rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - (BOOT0_START + BitVec.ofNat 32 off)).toNat < len →
        rest.get? k = none) := by
  let bs : List UInt8 := (List.range len).map (fun i => boot0ByteAt (off + i))
  have hLen : bs.length = len := by simp [bs]
  have hSz : bao1xBoot0Size = 93296 := rfl
  have hGet : ∀ i (hi : i < bs.length),
      dmem.get? (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i) = some bs[i] := by
    intro i hi; have hi' : i < len := by omega
    rw [hAgree i hi', BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa [bs, List.getElem_map,
      List.getElem_range] using cw_loadInt1_get? (hLayout.2.1 (off + i) (by omega))
  obtain ⟨rest, hSep, hOut, hIn⟩ := cw_mem_carve_at dmem (BOOT0_START + BitVec.ofNat 32 off)
    bs (by omega) hGet
  have hRo : (CryptoRegionV2.rodata off len).asSep =
      Eq (bs.At (BOOT0_START + BitVec.ofNat 32 off)) := rfl
  rw [← hRo] at hSep
  exact ⟨rest, hSep, fun k hk => hOut k (by omega), fun k hk => hIn k (by omega)⟩

public theorem cw_mem_carve_byte (dmem : Mem 32) (base : BitVec 32) (n : Nat)
    (f : Nat → UInt8) (hLen : n ≤ 2 ^ 32)
    (hGet : ∀ i < n, dmem.get? (base + BitVec.ofNat 32 i) = some (f i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.byte base n f).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, n ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < n → rest.get? k = none) := by
  let bs : List UInt8 := (List.range n).map f
  have hBLen : bs.length = n := by simp [bs]
  obtain ⟨rest, hSep, hOut, hIn⟩ := cw_mem_carve_at dmem base bs (by omega) (fun i hi => by
    have hi' : i < n := by omega
    simpa [bs, List.getElem_map, List.getElem_range] using hGet i hi')
  have hB : (CryptoRegionV2.byte base n f).asSep = Eq (bs.At base) := rfl
  rw [← hB] at hSep
  exact ⟨rest, hSep, fun k hk => hOut k (by omega), fun k hk => hIn k (by omega)⟩

public theorem cw_mem_carve_word (dmem : Mem 32) (base : BitVec 32) (nWords : Nat)
    (w : Nat → BitVec 32) (hLen : 4 * nWords ≤ 2 ^ 32)
    (hGet : ∀ i < nWords, memLoadU32 dmem (base + BitVec.ofNat 32 (4 * i)) (w i)) :
    ∃ rest : Mem 32,
      ((CryptoRegionV2.word base nWords w).asSep ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, 4 * nWords ≤ (k - base).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - base).toNat < 4 * nWords → rest.get? k = none) := by
  let f : Nat → UInt8 := fun idx => UInt8.ofBitVec ((w (idx / 4) >>> (8 * (idx % 4))).setWidth 8)
  have hGetB : ∀ idx < 4 * nWords, dmem.get? (base + BitVec.ofNat 32 idx) = some (f idx) := by
    intro idx hIdx
    have hW := cw_loadU32_get? (hGet (idx / 4) (by omega)) (idx % 4) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (idx / 4) + idx % 4 = idx by omega] at hW
    exact hW
  obtain ⟨rest, hSep, hOut, hIn⟩ := cw_mem_carve_byte dmem base (4 * nWords) f hLen hGetB
  have hEqW : (CryptoRegionV2.byte base (4 * nWords) f).asSep =
      (CryptoRegionV2.word base nWords w).asSep := by
    rw [wordRegionV2_eq_byteRegionV2 base nWords w]
    exact byteRegionV2_congr base (4 * nWords) f (wordBytes w) (fun idx _ => by
      dsimp only [f, wordBytes]; rw [int_toBytes4_eq_u32]
      have hc : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
      rcases hc with h | h | h | h <;> simp [h])
  rw [hEqW] at hSep; exact ⟨rest, hSep, hOut, hIn⟩

public theorem cw_carve_sep_chain2 {m m1 m2 : Mem 32} {P1 P2 : Mem 32 → Prop}
    (h1 : (P1 ⋆ Eq m1) m) (h2 : (P2 ⋆ Eq m2) m1) : (P1 ⋆ P2 ⋆ Eq m2) m := by
  have h12 : (P1 ⋆ (P2 ⋆ Eq m2)) m := by
    rw [LeanQbe.T.sep_iff] at h1 h2 ⊢
    rcases h1 with ⟨a1, _, hu1, hi1, hp1, rfl⟩
    rcases h2 with ⟨a2, _, hu2, hi2, hp2, rfl⟩
    refine ⟨a1, a2.union m2, by rw [hu2]; exact hu1, by rw [hu2]; exact hi1, hp1, ?_⟩
    rw [LeanQbe.T.sep_iff]; exact ⟨a2, m2, rfl, hi2, hp2, rfl⟩
  fperm h12

public theorem cw_sep_det_pair {A B : Mem 32 → Prop}
    (hA : ∀ x y, A x → A y → x = y) (hB : ∀ x y, B x → B y → x = y) :
    ∀ x y, (A ⋆ B) x → (A ⋆ B) y → x = y := by
  intro x y hx hy; rw [LeanQbe.T.sep_iff] at hx hy
  rcases hx with ⟨x1, x2, hux, _, hAx, hBx⟩
  rcases hy with ⟨y1, y2, huy, _, hAy, hBy⟩
  rw [← hux, ← huy, hA x1 y1 hAx hAy, hB x2 y2 hBx hBy]

public theorem cw_sep_det_eq (a : Mem 32) : ∀ x y, Eq a x → Eq a y → x = y :=
  fun _ _ hx hy => hx.symm.trans hy

public theorem cw_layoutPreservingFrame {dmem0 : Mem 32} {spCal : BitVec 32}
    {totalWords : Nat} {F : Mem 32 → Prop}
    (hLay0 : Bao1xMmioMemLayout dmem0) (hSpan : InSramSpan spCal (4 * totalWords))
    (hUnique : ∀ m, F m → ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      m.get? k = dmem0.get? k) :
    LayoutPreservingFrame spCal totalWords F := by
  intro w d hSep
  rw [LeanQbe.T.sep_iff] at hSep
  rcases hSep with ⟨a, rest, hUnion, _, hA, hF⟩
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hNW : spCal.toNat + 4 * totalWords ≤ 2 ^ 32 := by have := hSpan.2; omega
  let bs := (CryptoRegionV2.word spCal totalWords w).toBytes
  have hBsLen : bs.length = 4 * totalWords := word_toBytes_len_v2 spCal totalWords w
  have hA' : a = bs.At spCal := hA.symm
  have hGetOut : ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      d.get? k = dmem0.get? k := fun k hk => by
    rw [← hUnion, hA', Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, get?_At bs spCal k (by omega),
        ← Std.ExtHashMap.get?_eq_getElem?, List.getElem?_eq_none (by omega), Option.or_none]
    exact hUnique rest hF k hk
  have hDisjRom : DisjointSpan spCal (4 * totalWords) BOOT0_START bao1xBoot0Size := by
    have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
    have hS : SRAM_BASE.toNat = 0x6100_0000 := by decide
    have hSz : bao1xBoot0Size = 93296 := rfl
    exact Or.inr (by have := hSpan.1; omega)
  have hRomEq : ∀ off k, off + k ≤ bao1xBoot0Size →
      Mem.loadInt d (BOOT0_START + BitVec.ofNat 32 off) k =
      Mem.loadInt dmem0 (BOOT0_START + BitVec.ofNat 32 off) k := fun off k hFit =>
    loadInt_eq_of_get?_eq fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hGetOut _ (disjointSpan_sub_ge hNW (by
        have : BOOT0_START.toNat = 0x6000_0000 := by decide
        have : bao1xBoot0Size = 93296 := rfl; omega) hDisjRom (by omega))
  refine ⟨?_, fun off h => (hRomEq off 1 (by omega)).trans (hLay0.2.1 off h),
    fun off h => (hRomEq off 2 h).trans (hLay0.2.2.1 off h),
    fun off h => (hRomEq off 4 h).trans (hLay0.2.2.2 off h)⟩
  intro addr hAp wBytes hw
  have hBase : 4 * totalWords ≤ (addr - spCal).toNat := by
    by_cases hGe : 4 * totalWords ≤ (addr - spCal).toNat
    · exact hGe
    · exfalso; have hIn := (bv32_in_span_iff hNW).mp (Nat.lt_of_not_ge hGe)
      exact sram_disjoint_m0_m1 (by have := hSpan.1; omega) (by have := hSpan.2; omega) hAp
  have hNone0 : dmem0.get? addr = none := by
    have hL1 := hLay0.1 addr hAp 1 (by decide)
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hL1
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hL1
    cases hG : dmem0.get? addr with | none => rfl | some _ => rw [hG] at hL1; simp at hL1
  have hNone : d.get? addr = none := (hGetOut addr hBase).trans hNone0
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases wBytes with
  | zero => omega
  | succ m =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, BitVec.add_zero, List.mapM_cons, id_eq, hNone,
      Option.bind_eq_bind]; rfl

public theorem cw_msgPreservingFrame {dmem0 : Mem 32} {spCal msgPtr : BitVec 32}
    {totalWords : Nat} {msg : List UInt8} {F : Mem 32 → Prop}
    (hMsg0 : MemReadsBytes dmem0 msgPtr msg) (hSpan : InSramSpan spCal (4 * totalWords))
    (hMsgNW : msgPtr.toNat + msg.length ≤ 2 ^ 32)
    (hDisj : DisjointSpan spCal (4 * totalWords) msgPtr msg.length)
    (hUnique : ∀ m, F m → ∀ k : BitVec 32, 4 * totalWords ≤ (k - spCal).toNat →
      m.get? k = dmem0.get? k) :
    MsgPreservingFrame spCal totalWords msgPtr msg F := by
  intro w d hSep i hi
  rw [LeanQbe.T.sep_iff] at hSep
  rcases hSep with ⟨a, rest, hUnion, _, hA, hF⟩
  have hTopLt : SRAM_TOP.toNat < 2 ^ 32 := by decide
  have hNW : spCal.toNat + 4 * totalWords ≤ 2 ^ 32 := by have := hSpan.2; omega
  let bs := (CryptoRegionV2.word spCal totalWords w).toBytes
  have hBsLen : bs.length = 4 * totalWords := word_toBytes_len_v2 spCal totalWords w
  have hA' : a = bs.At spCal := hA.symm
  rw [loadInt_eq_of_get?_eq (m1 := d) (m2 := dmem0) fun j hj => by
    have hJ0 : j = 0 := by omega
    subst hJ0; rw [BitVec.add_zero, ← hUnion, hA', Std.ExtHashMap.get?_eq_getElem?,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, get?_At bs spCal _ (by omega),
      ← Std.ExtHashMap.get?_eq_getElem?]
    have hGe := disjointSpan_sub_ge hNW hMsgNW hDisj hi
    rw [List.getElem?_eq_none (by omega), Option.or_none]; exact hUnique rest hF _ hGe]
  exact hMsg0 i hi

public theorem cw_union_get?_some_left {a b : Mem 32} {k : BitVec 32} {v : UInt8}
    (hDisj : a.inter b = ∅) (h : a.get? k = some v) : (a.union b).get? k = some v := by
  have ha : a[k]? = some v := by rwa [← Std.ExtHashMap.get?_eq_getElem?]
  have hb : b[k]? = none := by
    cases hbk : b[k]? with
    | none => rfl
    | some w =>
      exfalso
      have hMemA : k ∈ a := by
        rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ha]; rfl
      have hMemB : k ∈ b := by
        rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hbk]; rfl
      have hIn : k ∈ a.inter b := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hMemA, hMemB⟩
      rw [hDisj] at hIn; exact (Std.ExtHashMap.not_mem_empty (a := k)) hIn
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      hb, ha]; rfl

public theorem cw_union_get?_right_of_none {a b : Mem 32} {k : BitVec 32}
    (h : a.get? k = none) : (a.union b).get? k = b.get? k := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
  have ha : a[k]? = none := by rwa [← Std.ExtHashMap.get?_eq_getElem?]
  rw [ha, Option.or_none, ← Std.ExtHashMap.get?_eq_getElem?]

public theorem cw_memLoadU32_of_wordRegionV2 {dmem : Mem 32} {base : BitVec 32} {nWords : Nat}
    {w : Nat → BitVec 32} {frame : Mem 32 → Prop} (hFit : 4 * nWords ≤ 2 ^ 32)
    (hMem : ((CryptoRegionV2.word base nWords w).asSep ⋆ frame) dmem) (i : Nat) (hi : i < nWords) :
    memLoadU32 dmem (base + BitVec.ofNat 32 (4 * i)) (w i) := by
  rw [LeanQbe.T.sep_iff] at hMem
  rcases hMem with ⟨a, rest, hU, hInter, hA, _⟩
  let bs := (CryptoRegionV2.word base nWords w).toBytes
  have hBsLen : bs.length = 4 * nWords := word_toBytes_len_v2 base nWords w
  have hA' : a = bs.At base := hA.symm
  have hGet : ∀ j < 4, dmem.get? (base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 j) =
      some (UInt8.ofBitVec ((w i >>> (8 * j)).setWidth 8)) := fun j hj => by
    rw [← hU, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hSub : (base + BitVec.ofNat 32 (4 * i + j) - base).toNat = 4 * i + j := by
      rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hEqW := wordRegionV2_eq_byteRegionV2 base nWords w
    have hAt : bs.At base = ((List.range (4 * nWords)).map (wordBytes w)).At base := by
      have hR := congrFun hEqW (bs.At base)
      exact (hR.mp rfl).symm
    have hElem : bs[4 * i + j]'(by omega) = wordBytes w (4 * i + j) := by
      have hG1 := congrArg (fun m => m.get? (base + BitVec.ofNat 32 (4 * i + j))) hAt
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?,
          get?_At bs base _ (by omega),
          get?_At ((List.range (4 * nWords)).map (wordBytes w)) base _ (by simp; omega),
          hSub, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by simp; omega)] at hG1
      simpa [List.getElem_map, List.getElem_range] using Option.some.inj hG1
    apply cw_union_get?_some_left hInter
    rw [hA', Std.ExtHashMap.get?_eq_getElem?, get?_At bs base _ (by omega), hSub,
        List.getElem?_eq_getElem (by omega), hElem]
    dsimp only [wordBytes]
    rw [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega, int_toBytes4_eq_u32]
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp
  unfold memLoadU32
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  change (([0, 1, 2,
    3].map fun j => dmem.get? _).mapM id).map Int.ofBytes = some ((w i).toNat : Int)
  simp only [List.map_cons, List.map_nil, hGet 0 (by decide), hGet 1 (by decide),
    hGet 2 (by decide), hGet 3 (by decide), List.mapM_cons, List.mapM_nil, id_eq,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq]
  unfold Int.ofBytes; simp only [List.foldr_cons, List.foldr_nil]
  have hW : (w i).toNat < 2 ^ 32 := (w i).isLt
  have hb0 : (UInt8.ofBitVec ((w i >>> 0).setWidth 8)).toNat = (w i).toNat % 256 := by
    change ((w i >>> 0).setWidth 8).toNat = _; rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
  have hb1 : (UInt8.ofBitVec ((w i >>> 8).setWidth 8)).toNat = ((w i).toNat / 256) % 256 := by
    change ((w i >>> 8).setWidth 8).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb2 : (UInt8.ofBitVec ((w i >>> 16).setWidth 8)).toNat = ((w i).toNat / 65536) % 256 := by
    change ((w i >>> 16).setWidth 8).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hb3 : (UInt8.ofBitVec ((w i >>> 24).setWidth 8)).toNat = ((w i).toNat / 16777216) % 256 := by
    change ((w i >>> 24).setWidth 8).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((((0 * 256 + ((UInt8.ofBitVec ((w i >>> 24).setWidth 8)).toNat : Int)) * 256 +
      ((UInt8.ofBitVec ((w i >>> 16).setWidth 8)).toNat : Int)) * 256 +
      ((UInt8.ofBitVec ((w i >>> 8).setWidth 8)).toNat : Int)) * 256 +
      ((UInt8.ofBitVec ((w i >>> 0).setWidth 8)).toNat : Int)) = ((w i).toNat : Int)
  rw [hb0, hb1, hb2, hb3]; omega

public theorem cw_natToLEBytes_eq_map (n m : Nat) :
    natToLEBytes n m = (List.range n).map (fun i => UInt8.ofNat ((m / 256 ^ i) % 256)) := by
  induction n generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [natToLEBytes, ih (m / 256), List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.pow_zero, Nat.div_one, List.cons.injEq, true_and]
    apply List.map_congr_left; intro i _
    simp only [Function.comp_apply, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]

public theorem cw_bv256ToLEBytes_eq_map (pk : BitVec 256) :
    (List.range 32).map (fun i => UInt8.ofBitVec (pk.extractLsb' (8 * i) 8)) =
      bv256ToLEBytes pk := by
  unfold bv256ToLEBytes
  rw [cw_natToLEBytes_eq_map]
  apply List.map_congr_left; intro i _
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (pk.extractLsb' (8 * i) 8).toNat = ((pk.toNat / 256 ^ i) % 256) % 256
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  change (pk.toNat / 256 ^ i) % 256 = ((pk.toNat / 256 ^ i) % 256) % 256
  rw [Nat.mod_mod]

public theorem cw_memHasVerifyingKey_of_agree {m1 m2 : Mem 32} {vkPtr : BitVec 32}
    {pk : BitVec 256}
    (hAg : ∀ i < 192, m1.get? (vkPtr + BitVec.ofNat 32 i) = m2.get? (vkPtr + BitVec.ofNat 32 i))
    (hVk : MemHasVerifyingKey m2 vkPtr pk) : MemHasVerifyingKey m1 vkPtr pk := by
  rcases hVk with ⟨hPk, A, hDecA, P, hOnC, hZNe, hEqA,
    ⟨lx, hlx, hbx, hvx⟩, ⟨ly, hly, hby, hvy⟩, ⟨lz, hlz, hbz, hvz⟩, ⟨lt, hlt, hbt, hvt⟩⟩
  have hL : ∀ (off : Nat) (w : BitVec 32), off + 4 ≤ 192 →
      memLoadU32 m2 (vkPtr + BitVec.ofNat 32 off) w →
      memLoadU32 m1 (vkPtr + BitVec.ofNat 32 off) w := fun off w hFit h => by
    unfold memLoadU32 at h ⊢
    rw [loadInt_eq_of_get?_eq (m1 := m1) (m2 := m2) fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hAg (off + j) (by omega)]
    exact h
  have hFe : ∀ (off : Nat) (l : Fin 10 → BitVec 32), off + 40 ≤ 192 →
      (∀ i : Fin 10,
        memLoadU32 m2 (vkPtr + BitVec.ofNat 32 off + BitVec.ofNat 32 (4 * i.val)) (l i)) →
      (∀ i : Fin 10,
        memLoadU32 m1 (vkPtr + BitVec.ofNat 32 off + BitVec.ofNat 32 (4 * i.val)) (l i)) :=
    fun off l hFit h i => by
      have hi := h i
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hi ⊢
      exact hL (off + 4 * i.val) (l i) (by omega) hi
  refine ⟨fun i hi => by
    unfold memLoadU8
    rw [loadInt_eq_of_get?_eq (m1 := m1) (m2 := m2) fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rw [BitVec.add_zero]; exact hAg i (by omega)]
    exact hPk i hi,
    A, hDecA, P, hOnC, hZNe, hEqA,
    ⟨lx, hFe 32 lx (by decide) hlx, hbx, hvx⟩,
    ⟨ly, fun i => by
      have h := hFe 72 ly (by decide) (fun j => by
        rw [show vkPtr + BitVec.ofNat 32 72 = vkPtr + 32#32 + 40#32 by rw [BitVec.add_assoc]; rfl]
        exact hly j) i
      rwa [show vkPtr + BitVec.ofNat 32 72 =
        vkPtr + 32#32 + 40#32 by rw [BitVec.add_assoc]; rfl] at h, hby, hvy⟩,
    ⟨lz, fun i => by
      have h := hFe 112 lz (by decide) (fun j => by
        rw [show vkPtr + BitVec.ofNat 32 112 = vkPtr + 32#32 + 80#32 by rw [BitVec.add_assoc]; rfl]
        exact hlz j) i
      rwa [show vkPtr + BitVec.ofNat 32 112 =
        vkPtr + 32#32 + 80#32 by rw [BitVec.add_assoc]; rfl] at h, hbz, hvz⟩,
    ⟨lt, fun i => by
      have h := hFe 152 lt (by decide) (fun j => by
        rw [show vkPtr + BitVec.ofNat 32 152 = vkPtr + 32#32 + 120#32 by rw [BitVec.add_assoc]; rfl]
        exact hlt j) i
      rwa [show vkPtr + BitVec.ofNat 32 152 =
        vkPtr + 32#32 + 120#32 by rw [BitVec.add_assoc]; rfl] at h, hbt, hvt⟩⟩

public theorem cw_verifyingKey_carve {dmem : Mem 32} {vkPtr : BitVec 32} {pk : BitVec 256}
    (hVkNW : vkPtr.toNat + 192 ≤ 2 ^ 32) (hVk : MemHasVerifyingKey dmem vkPtr pk) :
    let pkB : Nat → UInt8 := fun i => UInt8.ofBitVec (pk.extractLsb' (8 * i) 8)
    ∃ (A P : ExtPoint) (axW ayW azW atW : Nat → BitVec 32) (rest : Mem 32),
      edPointDecode (bv256ToLEBytes pk) = some A ∧ P.Valid ∧ P.Equiv A ∧
      Fe2625Bnd (2 ^ 26) axW ∧ Fe2625Bnd (2 ^ 26) ayW ∧
      Fe2625Bnd (2 ^ 26) azW ∧ Fe2625Bnd (2 ^ 26) atW ∧
      feVal axW % p25519 = P.X % p25519 ∧ feVal ayW % p25519 = P.Y % p25519 ∧
      feVal azW % p25519 = P.Z % p25519 ∧ feVal atW % p25519 = P.T % p25519 ∧
      (VerifyingKeyRegion vkPtr pkB axW ayW azW atW ⋆ Eq rest) dmem ∧
      (∀ k : BitVec 32, 192 ≤ (k - vkPtr).toNat → rest.get? k = dmem.get? k) ∧
      (∀ k : BitVec 32, (k - vkPtr).toNat < 192 → rest.get? k = none) := by
  intro pkB
  rcases hVk with ⟨hPk, A, hDecA, P, hOnC, hZNe, hEqA,
    ⟨lx, hlx, hbx, hvx⟩, ⟨ly, hly, hby, hvy⟩, ⟨lz, hlz, hbz, hvz⟩, ⟨lt, hlt, hbt, hvt⟩⟩
  let axW : Nat → BitVec 32 := fun i => if hi : i < 10 then lx ⟨i, hi⟩ else 0#32
  let ayW : Nat → BitVec 32 := fun i => if hi : i < 10 then ly ⟨i, hi⟩ else 0#32
  let azW : Nat → BitVec 32 := fun i => if hi : i < 10 then lz ⟨i, hi⟩ else 0#32
  let atW : Nat → BitVec 32 := fun i => if hi : i < 10 then lt ⟨i, hi⟩ else 0#32
  have hPack : ∀ i < 40, memLoadU32 dmem
      (vkPtr + 32#32 + BitVec.ofNat 32 (4 * i)) (extPack40 axW ayW azW atW i) := by
    intro i hi; unfold extPack40
    by_cases h10 : i < 10
    · simp only [h10, ↓reduceIte, axW, ↓reduceDIte]; exact hlx ⟨i, h10⟩
    · by_cases h20 : i < 20
      · simp only [h10, h20, ↓reduceIte, ayW, show i - 10 < 10 by omega, ↓reduceDIte]
        have h := hly ⟨i - 10, by omega⟩
        rwa [BitVec.add_assoc (vkPtr + 32#32),
          show (40#32 : BitVec 32) = BitVec.ofNat 32 40 from rfl,
             ← BitVec.ofNat_add, show 40 + 4 * (i - 10) = 4 * i by omega] at h
      · by_cases h30 : i < 30
        · simp only [h10, h20, h30, ↓reduceIte, azW, show i - 20 < 10 by omega, ↓reduceDIte]
          have h := hlz ⟨i - 20, by omega⟩
          rwa [BitVec.add_assoc (vkPtr + 32#32),
            show (80#32 : BitVec 32) = BitVec.ofNat 32 80 from rfl,
               ← BitVec.ofNat_add, show 80 + 4 * (i - 20) = 4 * i by omega] at h
        · simp only [h10, h20, h30, ↓reduceIte, atW, show i - 30 < 10 by omega, ↓reduceDIte]
          have h := hlt ⟨i - 30, by omega⟩
          rwa [BitVec.add_assoc (vkPtr + 32#32),
            show (120#32 : BitVec 32) = BitVec.ofNat 32 120 from rfl,
               ← BitVec.ofNat_add, show 120 + 4 * (i - 30) = 4 * i by omega] at h
  obtain ⟨r1, hS1, hOut1, hIn1⟩ := cw_mem_carve_byte dmem vkPtr 32 pkB (by decide) (fun i hi =>
    cw_loadInt1_get? (hPk i hi))
  obtain ⟨r2, hS2, hOut2, hIn2⟩ := cw_mem_carve_word r1 (vkPtr + 32#32) 40
    (extPack40 axW ayW azW atW) (by decide) (fun i hi => by
      unfold memLoadU32
      rw [loadInt_eq_of_get?_eq (m1 := r1) (m2 := dmem) fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hGe : 32 ≤ (vkPtr + 32#32 + BitVec.ofNat 32 (4 * i + j) - vkPtr).toNat := by
          rw [BitVec.add_assoc, BitVec.add_comm vkPtr, BitVec.add_sub_cancel]
          rw [show (32#32 : BitVec 32) = BitVec.ofNat 32 32 from rfl, ← BitVec.ofNat_add,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        exact hOut1 _ hGe]
      exact hPack i hi)
  have hCh := cw_carve_sep_chain2 hS1 hS2
  rw [← extPointRegion_eq_pack40] at hCh
  refine ⟨A, P, axW, ayW, azW, atW, r2, hDecA, ⟨hOnC, hZNe⟩, hEqA,
    (fun i hi => by simp only [axW, hi, ↓reduceDIte]; exact hbx ⟨i, hi⟩),
    (fun i hi => by simp only [ayW, hi, ↓reduceDIte]; exact hby ⟨i, hi⟩),
    (fun i hi => by simp only [azW, hi, ↓reduceDIte]; exact hbz ⟨i, hi⟩),
    (fun i hi => by simp only [atW, hi, ↓reduceDIte]; exact hbt ⟨i, hi⟩),
    hvx, hvy, hvz, hvt, hCh, fun k hk => ?_, fun k hk => ?_⟩
  · have hSub1 : 32 ≤ (k - vkPtr).toNat := by omega
    have hSub2 : 160 ≤ (k - (vkPtr + 32#32)).toNat := by
      have hEq : k - (vkPtr + 32#32) = (k - vkPtr) - 32#32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hEq, BitVec.toNat_sub]
      have h32n : (32#32 : BitVec 32).toNat = 32 := rfl
      have hLt32 : (k - vkPtr).toNat < 2 ^ 32 := (k - vkPtr).isLt
      rw [h32n]; omega
    exact (hOut2 k hSub2).trans (hOut1 k hSub1)
  · by_cases h32 : (k - vkPtr).toNat < 32
    · by_cases h160 : (k - (vkPtr + 32#32)).toNat < 160
      · exact hIn2 k h160
      · exact (hOut2 k (by omega)).trans (hIn1 k h32)
    · have hSub2 : (k - (vkPtr + 32#32)).toNat < 160 := by
        have hEq : k - (vkPtr + 32#32) = (k - vkPtr) - 32#32 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [hEq, BitVec.toNat_sub]
        have h32n : (32#32 : BitVec 32).toNat = 32 := rfl
        have hLt32 : (k - vkPtr).toNat < 2 ^ 32 := (k - vkPtr).isLt
        rw [h32n]; omega
      exact hIn2 k hSub2

public theorem cw_inv_of_sram_patch {x : BitVec 32} {d0 d1 : Mem 32}
    (hInv0 : FiveCoreRealMemInv x d0)
    (hOut : ∀ a : BitVec 32, (a.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ a.toNat) →
      d1.get? a = d0.get? a)
    (hSram1 : SramMapped d1) :
    FiveCoreRealMemInv x d1 ∧ NonSramEq d0 d1 := by
  have hS0 : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hS1 : SRAM_TOP.toNat = 0x6120_0000 := by decide
  have hNs : NonSramEq d0 d1 := fun a h => hOut a (by omega)
  have hLay : Bao1xMmioMemLayout d1 := by
    refine ⟨fun addr hAp w hw => ?_, fun off h => ?_, fun off h => ?_, fun off h => ?_⟩
    · have hOutA : addr.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ addr.toNat := by
        by_cases hIn : addr.toNat < SRAM_BASE.toNat ∨ SRAM_TOP.toNat ≤ addr.toNat
        · exact hIn
        · exfalso; exact sram_disjoint_m0_m1 (by omega) (by omega) hAp
      have hNone0 : d0.get? addr = none := by
        have hL := hInv0.1.1 addr hAp 1 (by decide)
        rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hL
        simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
          id_eq, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hL
        cases hG : d0.get? addr with | none => rfl | some _ => rw [hG] at hL; simp at hL
      have hNone : d1.get? addr = none := (hOut addr hOutA).trans hNone0
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
      cases w with
      | zero => omega
      | succ m =>
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, BitVec.add_zero, List.mapM_cons, id_eq, hNone,
          Option.bind_eq_bind]; rfl
    · rw [loadInt_eq_of_get?_eq (m1 := d1) (m2 := d0) fun i hi => by
        have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
        have hSz : bao1xBoot0Size = 93296 := rfl
        have hTo : (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i).toNat =
          0x6000_0000 + off + i := by
          rw [vc_bv32_add_ofNat (by rw [vc_bv32_add_ofNat (by omega), hB]; omega),
              vc_bv32_add_ofNat (by omega), hB]
        exact hOut _ (Or.inl (by omega))]
      exact hInv0.1.2.1 off h
    · rw [loadInt_eq_of_get?_eq (m1 := d1) (m2 := d0) fun i hi => by
        have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
        have hSz : bao1xBoot0Size = 93296 := rfl
        have hTo : (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i).toNat =
          0x6000_0000 + off + i := by
          rw [vc_bv32_add_ofNat (by rw [vc_bv32_add_ofNat (by omega), hB]; omega),
              vc_bv32_add_ofNat (by omega), hB]
        exact hOut _ (Or.inl (by omega))]
      exact hInv0.1.2.2.1 off h
    · rw [loadInt_eq_of_get?_eq (m1 := d1) (m2 := d0) fun i hi => by
        have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
        have hSz : bao1xBoot0Size = 93296 := rfl
        have hTo : (BOOT0_START + BitVec.ofNat 32 off + BitVec.ofNat 32 i).toNat =
          0x6000_0000 + off + i := by
          rw [vc_bv32_add_ofNat (by rw [vc_bv32_add_ofNat (by omega), hB]; omega),
              vc_bv32_add_ofNat (by omega), hB]
        exact hOut _ (Or.inl (by omega))]
      exact hInv0.1.2.2.2 off h
  exact ⟨nonSramEq_preserves_realMemInv hNs hLay hSram1 hInv0, hNs⟩

/-! ## 5. Certified Crypto Wrappers (`DECOMP`, `VERIFY_ST`, `VERIFY_PH`) -/

public theorem cw_sep_det_region (r : CryptoRegionV2) : ∀ x y, r.asSep x → r.asSep y → x = y := by
  cases r with
  | empty =>
    intro x y hx hy
    change Std.ExtHashMap.emp x at hx; change Std.ExtHashMap.emp y at hy
    rw [LeanQbe.T.emp_iff] at hx hy; rw [hx, hy]
  | _ => exact fun _ _ hx hy => hx.symm.trans hy

public theorem cw_sep_det_vk (vkPtr : BitVec 32) (pkB : Nat → UInt8)
    (axW ayW azW atW : Nat → BitVec 32) :
    ∀ x y, VerifyingKeyRegion vkPtr pkB axW ayW azW atW x →
      VerifyingKeyRegion vkPtr pkB axW ayW azW atW y → x = y := by
  unfold VerifyingKeyRegion; rw [extPointRegion_eq_pack40]
  exact cw_sep_det_pair (cw_sep_det_region _) (cw_sep_det_region _)

public theorem cw_wordRegion_get?_some {base : BitVec 32} {nWords : Nat} {w : Nat → BitVec 32}
    {m : Mem 32} (hFit : 4 * nWords ≤ 2 ^ 32)
    (hW : (CryptoRegionV2.word base nWords w).asSep m)
    (a : BitVec 32) (hIn : (a - base).toNat < 4 * nWords) :
    ∃ b : UInt8, m.get? a = some b := by
  let bs := (CryptoRegionV2.word base nWords w).toBytes
  have hLen : bs.length = 4 * nWords := word_toBytes_len_v2 base nWords w
  have hEq : m = bs.At base := hW.symm
  rw [hEq, Std.ExtHashMap.get?_eq_getElem?, get?_At bs base a (by omega),
      List.getElem?_eq_getElem (by omega)]
  exact ⟨bs[(a - base).toNat]'(by omega), rfl⟩

public theorem cw_byteRegion_get?_some {base : BitVec 32} {n : Nat} {f : Nat → UInt8}
    {m : Mem 32} (hFit : n ≤ 2 ^ 32) (hB : (CryptoRegionV2.byte base n f).asSep m)
    (a : BitVec 32) (hIn : (a - base).toNat < n) :
    ∃ b : UInt8, m.get? a = some b := by
  let bs := (List.range n).map f
  have hLen : bs.length = n := by simp [bs]
  have hEq : m = bs.At base := hB.symm
  rw [hEq, Std.ExtHashMap.get?_eq_getElem?, get?_At bs base a (by omega),
      List.getElem?_eq_getElem (by omega)]
  exact ⟨bs[(a - base).toNat]'(by omega), rfl⟩

public theorem cw_wordRegion_get?_none {base : BitVec 32} {nWords : Nat} {w : Nat → BitVec 32}
    {m : Mem 32} (_hFit : 4 * nWords ≤ 2 ^ 32)
    (hW : (CryptoRegionV2.word base nWords w).asSep m)
    (a : BitVec 32) (hOut : 4 * nWords ≤ (a - base).toNat) :
    m.get? a = none := by
  let bs := (CryptoRegionV2.word base nWords w).toBytes
  have hLen : bs.length = 4 * nWords := word_toBytes_len_v2 base nWords w
  have hEq : m = bs.At base := hW.symm
  rw [hEq, Std.ExtHashMap.get?_eq_getElem?, get?_At bs base a (by omega),
      List.getElem?_eq_none (by omega)]

public theorem cw_byteRegion_get?_none {base : BitVec 32} {n : Nat} {f : Nat → UInt8}
    {m : Mem 32} (_hFit : n ≤ 2 ^ 32) (hB : (CryptoRegionV2.byte base n f).asSep m)
    (a : BitVec 32) (hOut : n ≤ (a - base).toNat) :
    m.get? a = none := by
  let bs := (List.range n).map f
  have hLen : bs.length = n := by simp [bs]
  have hEq : m = bs.At base := hB.symm
  rw [hEq, Std.ExtHashMap.get?_eq_getElem?, get?_At bs base a (by omega),
      List.getElem?_eq_none (by omega)]

public theorem cw_extPoint160_of_sep {dmem : Mem 32} {outPtr : BitVec 32}
    {xW yW zW tW : Nat → BitVec 32} {A : ExtPoint} {frame : Mem 32 → Prop}
    (hMem : (ExtPointRegion outPtr xW yW zW tW ⋆ frame) dmem)
    (hTX : Fe2625TightBound (fun i => xW i.val)) (hTY : Fe2625TightBound (fun i => yW i.val))
    (hTZ : Fe2625TightBound (fun i => zW i.val)) (hTT : Fe2625TightBound (fun i => tW i.val))
    (hVX : feVal xW % p25519 = A.X) (hVY : feVal yW % p25519 = A.Y)
    (hVZ : feVal zW % p25519 = 1) (hVT : feVal tW % p25519 = A.T)
    (hAVal : A.Valid) (hAZ : A.Z = 1) :
    MemHasExtPoint160 dmem outPtr A := by
  have hPack := extPointRegion_eq_pack40 outPtr xW yW zW tW
  rw [hPack] at hMem
  have hLoad := fun i hi => cw_memLoadU32_of_wordRegionV2 (by decide) hMem i hi
  have hFe : ∀ (off : Nat) (w : Nat → BitVec 32) (v : Nat),
      Fe2625TightBound (fun i => w i.val) → feVal w % p25519 = v →
      (∀ i : Fin 10,
        memLoadU32 dmem (outPtr + BitVec.ofNat 32 off + BitVec.ofNat 32 (4 * i.val)) (w i.val)) →
      MemHasFe2625 dmem (outPtr + BitVec.ofNat 32 off) v := fun off w v hT hV hL =>
    ⟨fun i => w i.val, hL, fun i => fe2625Bnd26_of_tight hT i.val i.isLt, by
      change feVal w % p25519 = v % p25519
      rw [hV, Nat.mod_eq_of_lt (hV ▸ Nat.mod_lt _ p25519_pos)]⟩
  refine ⟨A, hAVal.1, hAVal.2, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · have h := hFe 0 xW A.X hTX hVX (fun i => by
      have h0 := hLoad i.val (by omega)
      unfold extPack40 at h0; simp only [i.isLt, ↓reduceIte] at h0
      simpa [BitVec.add_zero] using h0)
    simpa [BitVec.add_zero] using h
  · exact hFe 40 yW A.Y hTY hVY (fun i => by
      have h0 := hLoad (10 + i.val) (by omega)
      unfold extPack40 at h0
      simp only [show ¬(10 + i.val < 10) by omega, show 10 + i.val < 20 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left] at h0
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 40 + 4 * i.val = 4 * (10 + i.val) by omega]
      exact h0)
  · exact hFe 80 zW A.Z hTZ (hAZ ▸ hVZ) (fun i => by
      have h0 := hLoad (20 + i.val) (by omega)
      unfold extPack40 at h0
      simp only [show ¬(20 + i.val < 10) by omega, show ¬(20 + i.val < 20) by omega,
        show 20 + i.val < 30 by omega, ↓reduceIte, Nat.add_sub_cancel_left] at h0
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 80 + 4 * i.val = 4 * (20 + i.val) by omega]
      exact h0)
  · exact hFe 120 tW A.T hTT hVT (fun i => by
      have h0 := hLoad (30 + i.val) (by omega)
      unfold extPack40 at h0
      simp only [show ¬(30 + i.val < 10) by omega, show ¬(30 + i.val < 20) by omega,
        show ¬(30 + i.val < 30) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at h0
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 120 + 4 * i.val = 4 * (30 + i.val) by omega]
      exact h0)


/-! ## 5. Zero-Digest-Read Transfer Across `withDigestFrom` -/

private theorem cw_evalEffectsMmio_log_extends (env : MmioEnv 32) (orig : MachineState 32)
    (tick : Nat) (log : List (MmioEvent 32)) (e : Effects 32) (uCause : Nat)
    {s' : MachineState 32} {log' : List (MmioEvent 32)}
    (hEval : evalEffectsMmio bao1xCfg.priv env orig tick log e uCause = some (s', log')) :
    ∃ pfx, log' = pfx ++ log := by
  induction e generalizing log with
  | done st =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨_, rfl⟩; exact ⟨[], rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () log hEval
  | nonmem_load dmem addr bytes cont ih =>
    simp only [evalEffectsMmio] at hEval
    obtain ⟨pfx, hp⟩ := ih _ dmem _ hEval
    exact ⟨pfx ++ [.read addr (BitVec.zeroExtend 32 (env.mmioRead tick addr (bytes * 8)))
      (bytes * 8)], by rw [hp, List.append_assoc]; rfl⟩
  | nonmem_store dmem addr bs cont ih =>
    simp only [evalEffectsMmio] at hEval
    obtain ⟨pfx, hp⟩ := ih dmem _ hEval
    exact ⟨pfx ++ [.write addr (BitVec.ofBytes 32 bs) (bs.length * 8)], by
      rw [hp, List.append_assoc]; rfl⟩
  | unimplemented msg =>
    dsimp only [evalEffectsMmio] at hEval
    split at hEval
    · cases hEval
    · simp only [Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨_, rfl⟩; exact ⟨[], rfl⟩
  | gp_unaligned _ _ =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨_, rfl⟩; exact ⟨[], rfl⟩
  | divide_error | unaligned_sp _ | nonmem_rmw _ _ _ _ _ _ | undefined _ => cases hEval

private theorem cw_countDigestReads_read32 (addr val : BitVec 32) (log : List (MmioEvent 32)) :
    countDigestReads (MmioEvent.read addr val 32 :: log) =
      (if 0x4002_0600 ≤ addr.toNat ∧ addr.toNat < 0x4002_0640 then 1 else 0) +
        countDigestReads log := by
  unfold countDigestReads
  simp only [List.countP_cons]
  by_cases h : 0x4002_0600 ≤ addr.toNat ∧ addr.toNat < 0x4002_0640
  · rcases h with ⟨h1, h2⟩; simp [h1, h2]; omega
  · have hF : (decide (0x4002_0600 ≤ addr.toNat) && decide (addr.toNat < 0x4002_0640)) = false := by
      cases h1 : decide (0x4002_0600 ≤ addr.toNat) with
      | false => rfl
      | true =>
        cases h2 : decide (addr.toNat < 0x4002_0640) with
        | false => rfl
        | true => exact False.elim (h ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
    simp [h, hF]

private theorem cw_evalEffectsMmio_withDigestFrom_zero (t0 : Nat) (env0 : MmioEnv 32)
    (msg : List UInt8) (orig : MachineState 32) (tick : Nat) (log : List (MmioEvent 32))
    (e : Effects 32) (uCause : Nat) {s' : MachineState 32} {log' : List (MmioEvent 32)}
    (hEval : evalEffectsMmio bao1xCfg.priv (withDigestFrom t0 env0 msg) orig tick log e uCause =
      some (s', log'))
    (hZero : countDigestReads log' = countDigestReads log) :
    evalEffectsMmio bao1xCfg.priv env0 orig tick log e uCause = some (s', log') := by
  induction e generalizing log with
  | done _ | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_rmw _ _ _ _ _ _ | undefined _ =>
    exact hEval
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () log hEval hZero
  | nonmem_store dmem addr bs cont ih =>
    simp only [evalEffectsMmio] at hEval ⊢
    have hEqC : countDigestReads (MmioEvent.write addr (BitVec.ofBytes 32 bs) (bs.length * 8) ::
        log) = countDigestReads log := by simp [countDigestReads]
    exact ih dmem _ hEval (by rw [hZero, hEqC])
  | nonmem_load dmem addr bytes cont ih =>
    simp only [evalEffectsMmio] at hEval ⊢
    let bits := bytes * 8
    let ev := MmioEvent.read addr
      (BitVec.zeroExtend 32 ((withDigestFrom t0 env0 msg).mmioRead tick addr bits)) bits
    obtain ⟨pfx, hp⟩ := cw_evalEffectsMmio_log_extends (withDigestFrom t0 env0 msg) orig tick
      (ev :: log) (cont (((withDigestFrom t0 env0 msg).mmioRead tick addr bits).toBytes bytes)
        dmem) uCause hEval
    have hCnt : countDigestReads log' = countDigestReads pfx + countDigestReads (ev :: log) := by
      rw [hp, countDigestReads_append]
    have hGe : countDigestReads log ≤ countDigestReads (ev :: log) := by
      unfold countDigestReads; simp only [List.countP_cons]; split <;> omega
    have hEvZero : countDigestReads (ev :: log) = countDigestReads log := by omega
    have hNotDig : (bits == 32 && isCombohashDigestAddrB addr) = false := by
      cases hB : (bits == 32 && isCombohashDigestAddrB addr) with
      | false => rfl
      | true =>
        exfalso
        have h1 : bits = 32 ∧ isCombohashDigestAddrB addr = true := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hB; exact hB
        rcases h1 with ⟨hBits, hD⟩
        unfold isCombohashDigestAddrB at hD
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
        have hEvDig : countDigestReads (ev :: log) = 1 + countDigestReads log := by
          dsimp only [ev]; rw [hBits, cw_countDigestReads_read32, ite_eq_left ⟨hD.1.1, hD.1.2⟩]
        omega
    have hRdEq : (withDigestFrom t0 env0 msg).mmioRead tick addr bits =
      env0.mmioRead tick addr bits := by
      unfold withDigestFrom patchEnvFrom; dsimp only
      split
      · rfl
      · simp [hNotDig]
    rw [hRdEq] at hEval
    exact ih ((env0.mmioRead tick addr bits).toBytes bytes) dmem (MmioEvent.read addr
      (BitVec.zeroExtend 32 (env0.mmioRead tick addr bits)) bits :: log) hEval (by
        have hEvEq : MmioEvent.read addr
            (BitVec.zeroExtend 32 (env0.mmioRead tick addr bits)) bits = ev := by
          dsimp only [ev]; rw [hRdEq]
        rw [hEvEq, hEvZero, hZero])

private theorem cw_mmioSteps_of_withDigestFrom_zero (img : ByteArray) (t0 : Nat)
    (env0 : MmioEnv 32) (msg : List UInt8) :
    ∀ {n : Nat} {s0 s1 : MmioState bao1xCfg.bits},
      MmioByteSteps bao1xCfg img BOOT0_START (withDigestFrom t0 env0 msg) n s0 s1 →
      countDigestReads s1.mmioLog = countDigestReads s0.mmioLog →
      MmioByteSteps bao1xCfg img BOOT0_START env0 n s0 s1
  | 0, _, _, .refl _, _ => .refl _
  | n + 1, a, c, @MmioByteSteps.step _ _ _ _ _ _ b _ hs hrest, hZero => by
    obtain ⟨p1, hp1⟩ := MmioByteStep.log_extends hs
    obtain ⟨p2, hp2⟩ := MmioByteSteps.log_extends hrest
    have hC1 : countDigestReads b.mmioLog = countDigestReads a.mmioLog := by
      have hTot : countDigestReads c.mmioLog =
          countDigestReads p2 + countDigestReads p1 + countDigestReads a.mmioLog := by
        rw [hp2, hp1, countDigestReads_append, countDigestReads_append]; omega
      rw [hp1, countDigestReads_append]; omega
    have hStep0 : MmioByteStep bao1xCfg img BOOT0_START env0 a b := by
      rcases hs with ⟨hIn, hE⟩; refine ⟨hIn, ?_⟩; dsimp only at hE ⊢
      cases hEv : evalEffectsMmio bao1xCfg.priv
        (withDigestFrom t0 env0 msg) _ a.tick a.mmioLog _ _ with
      | none => rw [hEv] at hE; exact False.elim hE
      | some pair =>
        rcases pair with ⟨m', l'⟩
        rw [hEv] at hE; subst hE
        have hEv0 :=
          cw_evalEffectsMmio_withDigestFrom_zero t0 env0 msg _ a.tick a.mmioLog _ _ hEv hC1
        have hMip : (withDigestFrom t0 env0 msg).extMip a.tick = env0.extMip a.tick := rfl
        rw [← hMip, hEv0]
    exact .step hStep0 (cw_mmioSteps_of_withDigestFrom_zero img t0 env0 msg hrest (by omega))

public theorem cw_boot0StepsAvoids_of_withDigestFrom_zero {t0 n : Nat} {env0 : MmioEnv 32}
    {msg : List UInt8} {P : BitVec 32 → Prop} {s0 s1 : MmioState 32} {pfx : List (MmioEvent 32)}
    (hAv : Boot0StepsAvoids (withDigestFrom t0 env0 msg) P n s0 s1)
    (hLog : s1.mmioLog = pfx ++ s0.mmioLog) (hZero : countDigestReads pfx = 0) :
    Boot0StepsAvoids env0 P n s0 s1 := by
  have hCnt : countDigestReads s1.mmioLog = countDigestReads s0.mmioLog := by
    rw [hLog, countDigestReads_append, hZero, Nat.zero_add]
  have hSteps0 := cw_mmioSteps_of_withDigestFrom_zero bao1xBoot0Bytes t0 env0 msg hAv.1 hCnt
  refine ⟨hSteps0, fun j hj sj hSj => ?_⟩
  have hPre := cw_boot0Steps_split (by rw [show j + (n - j) = n by omega]; exact hAv.1)
  obtain ⟨sm, hA, hB⟩ := hPre
  obtain ⟨p1, hp1⟩ := boot0Steps_mmioLogExtends hA
  obtain ⟨p2, hp2⟩ := boot0Steps_mmioLogExtends hB
  have hC1 : countDigestReads sm.mmioLog = countDigestReads s0.mmioLog := by
    have hTot : countDigestReads s1.mmioLog =
        countDigestReads p2 + countDigestReads p1 + countDigestReads s0.mmioLog := by
      rw [hp2, hp1, countDigestReads_append, countDigestReads_append]; omega
    rw [hp1, countDigestReads_append]; omega
  have hA0 := cw_mmioSteps_of_withDigestFrom_zero bao1xBoot0Bytes t0 env0 msg hA hC1
  have hEq : sj = sm := MmioByteSteps.deterministic hSj hA0
  subst hEq; exact hAv.2 j hj sj hA

/-! ## 6. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.cw_boot0StepsAvoids_of_withDigestFrom_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cw_boot0StepsAvoids_of_withDigestFrom_zero

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
