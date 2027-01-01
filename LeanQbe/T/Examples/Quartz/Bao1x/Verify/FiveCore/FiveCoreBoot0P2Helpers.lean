/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ByteOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0VkCopy
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0CryptoWrap
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Phase 2 & Phase 3 Trace Helpers (`FiveCoreBoot0P2Helpers`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
1. Unified avoidance predicates `p2AvoidAll` & `p2AvoidExcept` (avoiding all early-init
   checkpoints + `0x6000_ad70` + `0x6000_b5c4` + `0x6000_b66a`), plus `p2AvoidAll_of_isCryptoPcB`.
2. Causal Phase-2 environments `sc1Env1` (Burst 1) and `sc1Env2` (Burst 2) + `RxEnvAgrees` /
   `EnvNonDigestEq` / prefix-agreement lemmas.
3. `EraseOp`, `fRunEraseSeq`, `fRunEraseSeq_sound`: compact `O(1)`-loop driver for all 48
   `erase_check` loops across `Sc1Erase1`, `Sc1Erase2`, and `Erase3`.
4. `fPostCryptoCheck` & `fPostCryptoCheck_sound`: 1-line `FStateMatches` frame transfer across
   every `DECOMP`, `VERIFY_ST`, and `VERIFY_PH` call.
5. Byte/header/key/sig/hasher extraction bridges from `FStateMatches` via closed `decide` checks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. Unified Avoidance Predicates & Burst 1/2 Causal Environments (`@[expose] public`) -/

@[expose] public section

/-- Avoids all 7 early-init checkpoints, both `mtvec` write PCs (`0450`, `3684`), and the 3 crypto
return PCs (`ad70`, `b5c4`, `b66a`). -/
def p2AvoidAll (p : BitVec 32) : Bool :=
  earlyAvoidAll p && (p != 0x6000_0450#32) && (p != 0x6000_3684#32) &&
  (p != 0x6000_ad70#32) && (p != 0x6000_b5c4#32) && (p != 0x6000_b66a#32)

/-- Same as `p2AvoidAll` except allowing `exc` (used for 1-step entry right at
`ad70`/`b5c4`/`b66a`). -/
def p2AvoidExcept (exc p : BitVec 32) : Bool :=
  (p == exc) || p2AvoidAll p

/-- Exact 16-word COMBOHASH SHA-512 digest for `boot0` self-check Burst 1 (`t = 2065559..2065693`).
-/
def sc1Burst1Words : List (BitVec 32) :=
  [ 0xd9f6_f3e9#32, 0xed60_f87f#32, 0x3746_255f#32, 0x92af_f450#32,
    0x2f09_9e56#32, 0x5737_ebf1#32, 0xabe0_21d2#32, 0x63ae_a1e7#32,
    0x13ed_b88f#32, 0xcc2a_b284#32, 0x1869_967a#32, 0xfa80_f1a1#32,
    0xec3b_93c1#32, 0x80a8_fcc7#32, 0xde88_968c#32, 0x0b1e_0046#32 ]

/-- Exact 8-word COMBOHASH SHA-256 digest for `boot0` self-check Burst 2 (`t = 2067021..2067098`).
-/
def sc1Burst2Words : List (BitVec 32) :=
  [ 0xfe54_b8a4#32, 0xcf74_7d82#32, 0x5948_8257#32, 0x4aee_3bdb#32,
    0x7877_4b5b#32, 0x3024_888e#32, 0xb53b_0afa#32, 0x41c6_9427#32 ]

def sc1Burst1Nats : List Nat := sc1Burst1Words.map BitVec.toNat
def sc1Burst2Nats : List Nat := sc1Burst2Words.map BitVec.toNat

/-- Causal Phase-2 environment after Burst 1 (`t ≥ 1937000`). -/
def sc1Env1 : MmioEnv 32 := withWordsFrom 1937000 earlyEnv sc1Burst1Words

/-- Causal Phase-2 environment after Burst 2 (`t ≥ 2066000`). -/
def sc1Env2 : MmioEnv 32 := withWordsFrom 2066000 sc1Env1 sc1Burst2Words

/-- Time-independent `Nat` MMIO oracle for Phase 2 & Phase 3 (`0` TRNG reads after `early_init`):
returns `FUnk` on TRNG (`0x4002_e000`), `ws` on COMBOHASH digest (`0x4002_0600..0x4002_063f`), and
`fiveCoreBaseMmioRead 0` everywhere else — agrees with ANY `EnvNonDigestEq` at ANY symbolic `t0`! -/
def p2FMmio (ws : Option (List Nat)) (_dt addr w : Nat) : Nat :=
  let addrBv := BitVec.ofNat 32 addr
  if w == 32 && isCombohashDigestAddrB addrBv then
    match ws with
    | some l => (l.getD ((addr - 0x4002_0600) / 4) 0) % 0x1_0000_0000
    | none => FUnk
  else if isCombohashDigestAddrB addrBv || !(w ≤ 32) ||
          ((addrBv &&& 0xFFFF_F000#32) == 0x4002_E000#32) then FUnk
  else (fiveCoreBaseMmioRead 0 addrBv w).toNat

/-- Fast `Nat` MMIO oracle matching `sc1Env1` anchored at `t0`. -/
def sc1FMmio1 (t0 : Nat) : Nat → Nat → Nat → Nat :=
  fiveCoreFMmio t0 (some sc1Burst1Nats)

/-- Fast `Nat` MMIO oracle matching `sc1Env2` anchored at `t0`. -/
def sc1FMmio2 (t0 : Nat) : Nat → Nat → Nat → Nat :=
  fiveCoreFMmio t0 (some sc1Burst2Nats)

/-- Fast `Nat` MMIO oracle matching any `EnvNonDigestEq env fiveCoreBaseEnv` (no digest reads). -/
def p2FMmioNoDig (t0 : Nat) : Nat → Nat → Nat → Nat :=
  fiveCoreFMmio t0 none

/-- Single operation inside an `erase_secrets` loop sequence (`run` chunk or `O(1)` `erase_check`).
-/
inductive EraseOp where
  | run (cIdx fuel n : Nat)
  | loop (pc0 exitOff base n exp : Nat)

/-- Total instruction count of an `EraseOp` sequence. -/
def eraseOpsSteps : List EraseOp → Nat
  | [] => 0
  | .run _ _ n :: rest => n + eraseOpsSteps rest
  | .loop _ _ _ n _ :: rest => (5 * n + 1) + eraseOpsSteps rest

/-- Executable `FState` runner for an `EraseOp` sequence (zero `maxRecDepth`). -/
def fRunEraseSeq (caches : Nat → FCache) (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat) :
    List EraseOp → FState → Option FState
  | [], s => some s
  | .run ci fuel n :: rest, s =>
    match fRun (caches ci) seed fMmio fuel n s with
    | none => none
    | some s1 => fRunEraseSeq caches seed fMmio rest s1
  | .loop pc0 exitOff base n exp :: rest, s =>
    if s.pc == pc0 && s.regs.get 10 == base && s.regs.get 11 == n && s.regs.get 18 == exp &&
       ((pc0 == 0x6000_9b16 && exitOff == 188) || (pc0 == 0x6000_9be4 && exitOff == 88)) &&
       exp == 3 && 0x603e_0100 ≤ base && base + n ≤ 0x603f_0000 then
      let s1 : FState :=
        { s with
          pc := pc0 + exitOff
          dt := s.dt + (5 * n + 1)
          regs := if n == 0 then s.regs
                  else (((s.regs.set 10 (base + n)).set 11 0).set 18 exp).set 12 exp }
      fRunEraseSeq caches seed fMmio rest s1
    else none

/-- Register index check for RV32 callee-saved registers (`s0..s11`). -/
def isCalleeSavedIdx (idx : Nat) : Bool :=
  idx == 8 || idx == 9 || (18 ≤ idx && idx ≤ 27)

/-- Pure Boolean check verifying that a post-crypto `FState` snapshot (`regsPost`, `loPost`,
`hiPost`) is justified by `sPre` + callee-saved preservation + SRAM preservation outside
`[cLo, cHi)` and `[cLo2, cHi2)` + explicit post-call overrides `regOvr` and `hiOvr`. -/
def fPostCryptoCheck (sPre : FState) (regsPost loPost hiPost : FChunks (Nat × Nat))
    (cLo cHi cLo2 cHi2 : Nat) (regOvr : List (Nat × Nat)) (hiOvr : Option (Nat × Nat)) : Bool :=
  regsPost.all (fun p =>
    (p.1 < 32 && p.2 < FUnk) &&
    (regOvr.any (fun q => q.1 == p.1 && q.2 == p.2) ||
     (isCalleeSavedIdx p.1 && sPre.regs.get p.1 == p.2))) &&
  loPost.all (fun p =>
    p.1 < 16384 && p.2 < FUnk && sPre.sramLo.get 7 p.1 == p.2 &&
    let a := 0x6100_0000 + 4 * p.1
    (a + 4 ≤ cLo || cHi ≤ a) && (a + 4 ≤ cLo2 || cHi2 ≤ a)) &&
  hiPost.all (fun p =>
    p.1 < 4096 && p.2 < FUnk &&
    (hiOvr == some p ||
     (sPre.sramHi.get 6 p.1 == p.2 &&
      let a := 0x611f_c000 + 4 * p.1
      (a + 4 ≤ cLo || cHi ≤ a) && (a + 4 ≤ cLo2 || cHi2 ≤ a))))

/-- Read byte `off` from an `FSram` window (`d`, `base`), returning `none` if the word is `FUnk`. -/
def fSramByte? (d : Nat) (base : Nat) (t : FSram) (addr : Nat) : Option UInt8 :=
  let off := addr - base
  let w := t.get d (off / 4)
  if w < FUnk then some (UInt8.ofNat ((w >>> (8 * (off % 4))) % 256)) else none

end -- @[expose] public section

/-! ## 2. Soundness Lemmas (`<= std3`) -/

private theorem p2_rxEnvAgrees_withWordsFrom {t0 tStart : Nat} {env0 : MmioEnv 32}
    {ws : List (BitVec 32)} (hGe : tStart ≤ t0)
    (hNd0 : EnvNonDigestEq env0 fiveCoreBaseEnv) :
    RxEnvAgrees t0 (withWordsFrom tStart env0 ws)
      (fMmioToRx (fiveCoreFMmio t0 (some (ws.map BitVec.toNat)))) := by
  intro dt addr w v hv
  unfold fMmioToRx fiveCoreFMmio at hv; dsimp only at hv
  rw [show BitVec.ofNat 32 addr.toNat = addr from by rw [BitVec.ofNat_toNat,
    BitVec.setWidth_eq]] at hv
  by_cases hDig : (w == 32 && isCombohashDigestAddrB addr) = true
  · simp only [hDig, ↓reduceIte] at hv
    have hD := Bool.and_eq_true_iff.mp hDig
    have hw32 : w = 32 := beq_iff_eq.mp hD.1
    subst hw32
    have hLt : ((ws.map BitVec.toNat).getD ((addr.toNat -
      0x4002_0600) / 4) 0) % 0x1_0000_0000 < FUnk :=
      Nat.mod_lt _ (by decide)
    rw [ite_eq_left hLt] at hv; injection hv with he; subst he
    unfold withWordsFrom patchEnvFrom; dsimp only
    rw [ite_eq_right (by omega : ¬(t0 + dt < tStart)), ite_eq_left (by simp [hD.2])]
    have hIdx : (addr.toNat - 0x4002_0600) / 4 < ws.length ∨
      ws.length ≤ (addr.toNat - 0x4002_0600) / 4 := by omega
    apply BitVec.eq_of_toNat_eq
    rcases hIdx with hIn | hOut
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hIn]
      simp only [Option.map_some, Option.getD_some, BitVec.setWidth_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (BitVec.isLt _)]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_none hOut]
      simp [BitVec.setWidth_eq]
  · have hDigF : (w == 32 && isCombohashDigestAddrB addr) = false := by
      cases hc : (w == 32 && isCombohashDigestAddrB addr); rfl; exact absurd hc hDig
    simp only [hDigF, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hSkip : (isCombohashDigestAddrB addr || !(w ≤ 32)) = true
    · simp only [hSkip, ↓reduceIte, show ¬(FUnk < FUnk) by decide] at hv; cases hv
    · have hSkipF : (isCombohashDigestAddrB addr || !(w ≤ 32)) = false := by
        cases hc : (isCombohashDigestAddrB addr || !(w ≤ 32)); rfl; exact absurd hc hSkip
      simp only [hSkipF, Bool.false_eq_true, ↓reduceIte] at hv
      have hNd : isCombohashDigestAddrB addr = false := by
        cases hc : isCombohashDigestAddrB addr; rfl; simp [hc] at hSkipF
      have hwLe : w ≤ 32 := by
        by_cases h : w ≤ 32; exact h; simp [h] at hSkipF
      have hLt32 : (fiveCoreBaseMmioRead (t0 + dt) addr w).toNat < FUnk :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hwLe)
      rw [ite_eq_left hLt32] at hv; injection hv with he; subst he
      have hW1 := (withWordsFrom_nonDigestEq tStart env0 ws).2 (t0 + dt) addr w hNd
      have hW2 := hNd0.2 (t0 + dt) addr w hNd
      rw [hW1, hW2]; unfold fiveCoreBaseEnv; dsimp only
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt32,
          Nat.mod_eq_of_lt (BitVec.isLt _)]

private theorem p2_reg_of_idx (idx : Nat) (hCal : isCalleeSavedIdx idx = true) :
    ∃ r : Reg, r.toFin.val = idx ∧ r ∈ rvCalleeSaved := by
  unfold isCalleeSavedIdx at hCal
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCal
  rcases hCal with (rfl | rfl) | ⟨h1, h2⟩
  · exact ⟨.s0, rfl, by simp [rvCalleeSaved]⟩
  · exact ⟨.s1, rfl, by simp [rvCalleeSaved]⟩
  · have hC : idx = 18 ∨ idx = 19 ∨ idx = 20 ∨ idx = 21 ∨ idx = 22 ∨ idx = 23 ∨
              idx = 24 ∨ idx = 25 ∨ idx = 26 ∨ idx = 27 := by omega
    rcases hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨.s2, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s3, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s4, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s5, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s6, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s7, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s8, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s9, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s10, rfl, by simp [rvCalleeSaved]⟩
    · exact ⟨.s11, rfl, by simp [rvCalleeSaved]⟩

private theorem p2_foldListR_agrees {rf : RegFile 32} (l : List (Nat × Nat)) (acc : FR32)
    (hAcc : FRegsAgrees acc rf)
    (hMem : ∀ p ∈ l, p.1 < 32 ∧ p.2 < FUnk ∧ ∀ r : Reg,
      r.toFin.val = p.1 → rf.get r = BitVec.ofNat 32 p.2) :
    FRegsAgrees (fFoldListR acc l) rf := by
  induction l generalizing acc with
  | nil => exact hAcc
  | cons p rest ih =>
    have hp := hMem p (List.mem_cons_self ..)
    have h1 : FRegsAgrees (acc.set p.1 p.2) rf := by
      intro r hlt
      rw [fr32_get_set _ p.1 r.toFin.val p.2 hp.1 r.toFin.isLt] at hlt ⊢
      by_cases h0 : r.toFin.val = 0
      · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx
        simp only [h0, ↓reduceIte]; exact regFile_get_x0 _
      · simp only [h0, ↓reduceIte] at hlt ⊢
        by_cases hEq : r.toFin.val = p.1
        · simp only [hEq, ↓reduceIte]; exact hp.2.2 r hEq
        · simp only [hEq, ↓reduceIte] at hlt ⊢; exact hAcc r hlt
    rw [fFoldListR]; cases hs : acc.set p.1 p.2 with
    | mk lo hi =>
      rw [hs] at h1; exact ih ⟨lo, hi⟩ h1 (fun q hq => hMem q (List.mem_cons_of_mem _ hq))

private theorem p2_foldTreeR_agrees {rf : RegFile 32} {f : Nat × Nat → Bool}
    (c : FChunks (Nat × Nat)) (acc : FR32)
    (hAcc : FRegsAgrees acc rf) (hAll : c.all f = true)
    (hImp : ∀ p, f p = true → p.1 < 32 ∧ p.2 < FUnk ∧
      ∀ r : Reg, r.toFin.val = p.1 → rf.get r = BitVec.ofNat 32 p.2) :
    FRegsAgrees (fFoldTreeR acc c) rf := by
  induction c generalizing acc with
  | leaf xs =>
    unfold fFoldTreeR; unfold FChunks.all at hAll; simp only [List.all_eq_true] at hAll
    exact p2_foldListR_agrees xs acc hAcc (fun p hp => hImp p (hAll p hp))
  | node l r ihl ihr =>
    unfold fFoldTreeR; unfold FChunks.all at hAll; simp only [Bool.and_eq_true] at hAll
    have h1 := ihl acc hAcc hAll.1
    cases hl : fFoldTreeR acc l with
    | mk lo hi => rw [hl] at h1; exact ihr ⟨lo, hi⟩ h1 hAll.2

private theorem p2_foldListT_agrees {d : Nat} {base : BitVec 32} {dmem : Mem 32}
    (l : List (Nat × Nat)) (acc : FSram)
    (hAcc : FSramAgrees d base acc dmem)
    (hMem : ∀ p ∈ l, p.1 < 4 ^ d ∧ p.2 < FUnk ∧
      Mem.loadInt dmem (base + BitVec.ofNat 32 (4 * p.1)) 4 = some (p.2 : Int)) :
    FSramAgrees d base (fFoldListT (fun t p => t.set d p.1 p.2) acc l) dmem := by
  induction l generalizing acc with
  | nil => exact hAcc
  | cons p rest ih =>
    have hp := hMem p (List.mem_cons_self ..)
    have h1 : FSramAgrees d base (acc.set d p.1 p.2) dmem := by
      intro i hi hlt
      by_cases hEq : p.1 = i
      · subst hEq; rw [Tree4.get_set_same]; exact hp.2.2
      · rw [Tree4.get_set_ne d _ p.1 i _ hp.1 hi hEq] at hlt ⊢; exact hAcc i hi hlt
    unfold fFoldListT
    cases hs : acc.set d p.1 p.2 with
    | leaf v => rw [hs] at h1; exact ih _ h1 (fun q hq => hMem q (List.mem_cons_of_mem _ hq))
    | node c0 c1 c2 c3 =>
        rw [hs] at h1; exact ih _ h1 (fun q hq => hMem q (List.mem_cons_of_mem _ hq))

private theorem p2_foldTreeT_agrees {d : Nat} {base : BitVec 32} {dmem : Mem 32}
    {f : Nat × Nat → Bool} (c : FChunks (Nat × Nat)) (acc : FSram)
    (hAcc : FSramAgrees d base acc dmem) (hAll : c.all f = true)
    (hImp : ∀ p, f p = true → p.1 < 4 ^ d ∧ p.2 < FUnk ∧
      Mem.loadInt dmem (base + BitVec.ofNat 32 (4 * p.1)) 4 = some (p.2 : Int)) :
    FSramAgrees d base (fFoldTreeT (fun t p => t.set d p.1 p.2) acc c) dmem := by
  induction c generalizing acc with
  | leaf xs =>
    unfold fFoldTreeT; unfold FChunks.all at hAll; simp only [List.all_eq_true] at hAll
    exact p2_foldListT_agrees xs acc hAcc (fun p hp => hImp p (hAll p hp))
  | node l r ihl ihr =>
    unfold fFoldTreeT; unfold FChunks.all at hAll; simp only [Bool.and_eq_true] at hAll
    have h1 := ihl acc hAcc hAll.1
    cases hl : fFoldTreeT (fun t p => t.set d p.1 p.2) acc l with
    | leaf v => rw [hl] at h1; exact ihr _ h1 hAll.2
    | node c0 c1 c2 c3 => rw [hl] at h1; exact ihr _ h1 hAll.2

private theorem p2_fr32_empty_agrees (rf : RegFile 32) : FRegsAgrees FR32.empty rf := by
  intro r hlt; by_cases h0 : r.toFin.val = 0
  · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx; exact regFile_get_x0 _
  · have hU : FR32.empty.get r.toFin.val = FUnk := by
      have : ∀ i < 32, i ≠ 0 → FR32.empty.get i = FUnk := by
        intro i hi hne; match i, hi, hne with
        | 0, _, hne => exact absurd rfl hne
        | 1,_,_|2,_,_|3,_,_|4,_,_|5,_,_|6,_,_|7,_,_|8,_,_|9,_,_|10,_,_|11,_,_|12,_,_|13,_,_|14,_,_
        | 15,_,_
        | 16,_,_|17,_,_|18,_,_|19,_,_|20,_,_|21,_,_|22,_,_|23,_,_|24,_,_|25,_,_|26,_,_|27,_,_|28,_,_
        | 29,_,_|30,_,_|31,_,_ => rfl
        | _ + 32, hi, _ => omega
      exact this r.toFin.val r.toFin.isLt h0
    omega

private theorem p2_loadInt4_of_bytes_eq {d1 d2 : Mem 32} {base : BitVec 32}
    (hEq : ∀ j < 4, d2.get? (base + BitVec.ofNat 32 j) = d1.get? (base + BitVec.ofNat 32 j)) :
    Mem.loadInt d2 base 4 = Mem.loadInt d1 base 4 := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  change (([0, 1, 2, 3].map fun j => d2.get? _).mapM id).map Int.ofBytes =
    (([0, 1, 2, 3].map fun j => d1.get? _).mapM id).map Int.ofBytes
  simp only [List.map_cons, List.map_nil,
    hEq 0 (by decide), hEq 1 (by decide), hEq 2 (by decide), hEq 3 (by decide)]

public section

theorem p2AvoidAll_of_isCryptoPcB {p : BitVec 32} (h : isCryptoPcB p = true) :
    p2AvoidAll p = true := by
  unfold isCryptoPcB at h; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold p2AvoidAll earlyAvoidAll
  simp only [Bool.and_eq_true, bne_iff_ne]
  have hNe : ∀ (a : BitVec 32) (n : Nat), a.toNat = n → p.toNat ≠ n → p ≠ a :=
    fun a n ha hn hE => hn (hE ▸ ha)
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hNe _ 0x6000_2c18 (by decide) (by omega),
                 hNe _ 0x6000_3344 (by decide) (by omega)⟩,
                hNe _ 0x6000_3eb4 (by decide) (by omega)⟩,
               hNe _ 0x6000_44b4 (by decide) (by omega)⟩,
              hNe _ 0x6000_0450 (by decide) (by omega)⟩,
             hNe _ 0x6000_3684 (by decide) (by omega)⟩,
            hNe _ 0x6000_ad70 (by decide) (by omega)⟩,
           hNe _ 0x6000_b5c4 (by decide) (by omega)⟩,
          hNe _ 0x6000_b66a (by decide) (by omega)⟩

theorem p2AvoidAll_imp_earlyAvoidAll {p : BitVec 32} (h : p2AvoidAll p = true) :
    earlyAvoidAll p = true := by
  unfold p2AvoidAll at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1

theorem p2AvoidAll_imp_noMtvec {p : BitVec 32} (h : p2AvoidAll p = true) :
    p ≠ 0x6000_0450#32 ∧ p ≠ 0x6000_3684#32 := by
  unfold p2AvoidAll at h; simp only [Bool.and_eq_true, bne_iff_ne] at h; exact ⟨h.1.1.1.1.2,
    h.1.1.1.2⟩

theorem earlyEnv_nonDigestEq : EnvNonDigestEq earlyEnv fiveCoreBaseEnv :=
  withWordsFrom_nonDigestEq 0 fiveCoreBaseEnv katBurst0Words

theorem sc1Env1_nonDigestEq : EnvNonDigestEq sc1Env1 fiveCoreBaseEnv :=
  envNonDigestEq_trans
    (withWordsFrom_nonDigestEq 1937000 earlyEnv sc1Burst1Words) earlyEnv_nonDigestEq

theorem sc1Env2_nonDigestEq : EnvNonDigestEq sc1Env2 fiveCoreBaseEnv :=
  envNonDigestEq_trans
    (withWordsFrom_nonDigestEq 2066000 sc1Env1 sc1Burst2Words) sc1Env1_nonDigestEq

theorem sc1Env1_agree_lt {t : Nat} (ht : t < 1937000) (addr : BitVec 32) (w : Nat) :
    sc1Env1.mmioRead t addr w = earlyEnv.mmioRead t addr w := by
  unfold sc1Env1 withWordsFrom patchEnvFrom; dsimp only; rw [ite_eq_left ht]

theorem sc1Env2_agree_lt {t : Nat} (ht : t < 2066000) (addr : BitVec 32) (w : Nat) :
    sc1Env2.mmioRead t addr w = sc1Env1.mmioRead t addr w := by
  unfold sc1Env2 withWordsFrom patchEnvFrom; dsimp only; rw [ite_eq_left ht]

theorem sc1Env1_agrees {t0 : Nat} (hGe : 1937000 ≤ t0) :
    RxEnvAgrees t0 sc1Env1 (fMmioToRx (sc1FMmio1 t0)) :=
  p2_rxEnvAgrees_withWordsFrom hGe earlyEnv_nonDigestEq

theorem sc1Env2_agrees {t0 : Nat} (hGe : 2066000 ≤ t0) :
    RxEnvAgrees t0 sc1Env2 (fMmioToRx (sc1FMmio2 t0)) :=
  p2_rxEnvAgrees_withWordsFrom hGe sc1Env1_nonDigestEq

theorem p2FMmio_none_agrees (env : MmioEnv 32) (t0 : Nat)
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    RxEnvAgrees t0 env (fMmioToRx (p2FMmio none)) := by
  intro dt addr w v hv
  unfold fMmioToRx p2FMmio at hv; dsimp only at hv
  rw [show BitVec.ofNat 32 addr.toNat = addr from by rw [BitVec.ofNat_toNat,
    BitVec.setWidth_eq]] at hv
  by_cases hDig : (w == 32 && isCombohashDigestAddrB addr) = true
  · simp only [hDig, ↓reduceIte, show ¬(FUnk < FUnk) by decide] at hv; cases hv
  · have hDigF : (w == 32 && isCombohashDigestAddrB addr) = false := by
      cases hc : (w == 32 && isCombohashDigestAddrB addr); rfl; exact absurd hc hDig
    simp only [hDigF, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hSkip : (isCombohashDigestAddrB addr || !(w ≤ 32) ||
        ((addr &&& 0xFFFF_F000#32) == 0x4002_E000#32)) = true
    · simp only [hSkip, ↓reduceIte, show ¬(FUnk < FUnk) by decide] at hv; cases hv
    · have hSkipF : (isCombohashDigestAddrB addr || !(w ≤ 32) ||
          ((addr &&& 0xFFFF_F000#32) == 0x4002_E000#32)) = false := by
        cases hc : (isCombohashDigestAddrB addr || !(w ≤ 32) ||
            ((addr &&& 0xFFFF_F000#32) == 0x4002_E000#32)); rfl; exact absurd hc hSkip
      simp only [hSkipF, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hSkipF
      have hLt32 : (fiveCoreBaseMmioRead 0 addr w).toNat < FUnk :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hSkipF.1.2)
      rw [ite_eq_left hLt32] at hv; injection hv with he; subst he
      rw [hNd.2 (t0 + dt) addr w hSkipF.1.1]; unfold fiveCoreBaseEnv; dsimp only
      have hTimeIndep : fiveCoreBaseMmioRead (t0 + dt) addr w = fiveCoreBaseMmioRead 0 addr w := by
        unfold fiveCoreBaseMmioRead; simp only [hSkipF.2, Bool.false_eq_true, ↓reduceIte]
      rw [hTimeIndep]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt32,
          Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem p2FMmio_withWordsFrom_agrees {t0 tStart : Nat} {env0 : MmioEnv 32} {ws : List (BitVec 32)}
    (hGe : tStart ≤ t0) (hNd0 : EnvNonDigestEq env0 fiveCoreBaseEnv) :
    RxEnvAgrees t0 (withWordsFrom tStart env0 ws)
      (fMmioToRx (p2FMmio (some (ws.map BitVec.toNat)))) := by
  intro dt addr w v hv
  unfold fMmioToRx p2FMmio at hv; dsimp only at hv
  rw [show BitVec.ofNat 32 addr.toNat = addr from by rw [BitVec.ofNat_toNat,
    BitVec.setWidth_eq]] at hv
  by_cases hDig : (w == 32 && isCombohashDigestAddrB addr) = true
  · simp only [hDig, ↓reduceIte] at hv
    have hD := Bool.and_eq_true_iff.mp hDig
    have hw32 : w = 32 := beq_iff_eq.mp hD.1; subst hw32
    have hLt : ((ws.map BitVec.toNat).getD ((addr.toNat -
      0x4002_0600) / 4) 0) % 0x1_0000_0000 < FUnk :=
      Nat.mod_lt _ (by decide)
    rw [ite_eq_left hLt] at hv; injection hv with he; subst he
    unfold withWordsFrom patchEnvFrom; dsimp only
    rw [ite_eq_right (by omega : ¬(t0 + dt < tStart)), ite_eq_left (by simp [hD.2])]
    have hIdx : (addr.toNat - 0x4002_0600) / 4 < ws.length ∨
      ws.length ≤ (addr.toNat - 0x4002_0600) / 4 := by omega
    apply BitVec.eq_of_toNat_eq
    rcases hIdx with hIn | hOut
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hIn]
      simp only [Option.map_some, Option.getD_some, BitVec.setWidth_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (BitVec.isLt _)]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_none hOut]
      simp [BitVec.setWidth_eq]
  · have hDigF : (w == 32 && isCombohashDigestAddrB addr) = false := by
      cases hc : (w == 32 && isCombohashDigestAddrB addr); rfl; exact absurd hc hDig
    simp only [hDigF, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hSkip : (isCombohashDigestAddrB addr || !(w ≤ 32) ||
        ((addr &&& 0xFFFF_F000#32) == 0x4002_E000#32)) = true
    · simp only [hSkip, ↓reduceIte, show ¬(FUnk < FUnk) by decide] at hv; cases hv
    · have hSkipF : (isCombohashDigestAddrB addr || !(w ≤ 32) ||
          ((addr &&& 0xFFFF_F000#32) == 0x4002_E000#32)) = false := by
        cases hc : (isCombohashDigestAddrB addr || !(w ≤ 32) ||
            ((addr &&& 0xFFFF_F000#32) == 0x4002_E000#32)); rfl; exact absurd hc hSkip
      simp only [hSkipF, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hSkipF
      have hLt32 : (fiveCoreBaseMmioRead 0 addr w).toNat < FUnk :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hSkipF.1.2)
      rw [ite_eq_left hLt32] at hv; injection hv with he; subst he
      have hNd' := envNonDigestEq_trans (withWordsFrom_nonDigestEq tStart env0 ws) hNd0
      rw [hNd'.2 (t0 + dt) addr w hSkipF.1.1]; unfold fiveCoreBaseEnv; dsimp only
      have hTimeIndep : fiveCoreBaseMmioRead (t0 + dt) addr w = fiveCoreBaseMmioRead 0 addr w := by
        unfold fiveCoreBaseMmioRead; simp only [hSkipF.2, Bool.false_eq_true, ↓reduceIte]
      rw [hTimeIndep]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt32,
          Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem p2Env_noDig_agrees (env : MmioEnv 32) (t0 : Nat)
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) :
    RxEnvAgrees t0 env (fMmioToRx (p2FMmioNoDig t0)) := by
  intro dt addr w v hv
  unfold fMmioToRx p2FMmioNoDig fiveCoreFMmio at hv; dsimp only at hv
  rw [show BitVec.ofNat 32 addr.toNat = addr from by rw [BitVec.ofNat_toNat,
    BitVec.setWidth_eq]] at hv
  by_cases hDig : (w == 32 && isCombohashDigestAddrB addr) = true
  · simp only [hDig, ↓reduceIte, show ¬(FUnk < FUnk) by decide] at hv; cases hv
  · have hDigF : (w == 32 && isCombohashDigestAddrB addr) = false := by
      cases hc : (w == 32 && isCombohashDigestAddrB addr); rfl; exact absurd hc hDig
    simp only [hDigF, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases hSkip : (isCombohashDigestAddrB addr || !(w ≤ 32)) = true
    · simp only [hSkip, ↓reduceIte, show ¬(FUnk < FUnk) by decide] at hv; cases hv
    · have hSkipF : (isCombohashDigestAddrB addr || !(w ≤ 32)) = false := by
        cases hc : (isCombohashDigestAddrB addr || !(w ≤ 32)); rfl; exact absurd hc hSkip
      simp only [hSkipF, Bool.false_eq_true, ↓reduceIte] at hv
      have hNdA : isCombohashDigestAddrB addr = false := by
        cases hc : isCombohashDigestAddrB addr; rfl; simp [hc] at hSkipF
      have hwLe : w ≤ 32 := by by_cases h : w ≤ 32; exact h; simp [h] at hSkipF
      have hLt32 : (fiveCoreBaseMmioRead (t0 + dt) addr w).toNat < FUnk :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hwLe)
      rw [ite_eq_left hLt32] at hv; injection hv with he; subst he
      rw [hNd.2 (t0 + dt) addr w hNdA]; unfold fiveCoreBaseEnv; dsimp only
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt32,
          Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- **Reusable `fRunEraseSeq` Soundness Theorem (`<= std3`):**
Executes any sequence of `fRun` chunks and `O(1)` `f_erase_check_loop` calls (`0x6000_9b16` /
`0x6000_9be4`) over `[0x603e_0100, 0x603f_0000)` with `expected = 3` under any `env` matching
`fiveCoreBaseEnv` off-digest! -/
theorem fRunEraseSeq_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {caches : Nat → FCache} {fMmio : Nat → Nat → Nat → Nat}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hCaches : ∀ ci, FCacheValid p2AvoidAll (caches ci))
    (hEnv : RxEnvAgrees t0 env (fMmioToRx fMmio)) :
    ∀ (ops : List EraseOp) {s s' : FState} {st : MmioState 32},
      FiveCoreRealMemInv x st.mach.data.dmem → FStateMatches t0 s st →
      fRunEraseSeq caches x fMmio ops s = some s' →
      ∃ st', Boot0StepsAvoids env (fun p => p2AvoidAll p = true) (eraseOpsSteps ops) st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        FStateMatches t0 s' st'
  | [], s, s', st, hInv, hM, hRun => by
    unfold fRunEraseSeq at hRun; injection hRun with hEq; subst hEq
    exact ⟨st, ⟨.refl (cfg := bao1xCfg) _, fun _ hj => by dsimp only [eraseOpsSteps] at hj; omega⟩,
      hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM⟩
  | .run ci fuel n :: rest, s, s', st, hInv, hM, hRun => by
    unfold fRunEraseSeq at hRun
    cases h1 : fRun (caches ci) x fMmio fuel n s with
    | none => rw [h1] at hRun; cases hRun
    | some s1 =>
      rw [h1] at hRun
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
        fRun_sound env fuel n (hCaches ci) hEnv hInv hM h1
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hIrq2, hM2⟩ :=
        fRunEraseSeq_sound env hNd hCaches hEnv rest hInv1 hM1 hRun
      exact ⟨st2, boot0StepsAvoids_trans hB1 hB2, hInv2, nonSramEq_trans hNs1 hNs2,
        boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2⟩
  | .loop pc0 exitOff base n exp :: rest, s, s', st, hInv, hM, hRun => by
    unfold fRunEraseSeq at hRun; dsimp only at hRun
    split at hRun
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨hPc, hA0⟩, hA1⟩, hS2⟩, hLoopKind⟩, hExp3⟩, hBaseLo⟩, hBaseHi⟩
      subst hExp3
      have hUnm : ∀ i < n, realUnmappedAddrB (BitVec.ofNat 32 (base + i)) = true ∧
          isBioM0AddrB (BitVec.ofNat 32 (base + i)) = false := fun i hi => by
        have hLt : base + i < 2 ^ 32 := by omega
        have hN : (BitVec.ofNat 32 (base + i)).toNat = base + i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
        constructor
        · unfold realUnmappedAddrB; simp [hN]; omega
        · unfold isBioM0AddrB; simp [hN]; omega
      have hRead : ∀ i < n, ∀ t, env.mmioRead t (BitVec.ofNat 32 (base + i)) 8 =
          (BitVec.ofNat 32 3).setWidth 8 := fun i hi t => by
        have hLt : base + i < 2 ^ 32 := by omega
        have hN : (BitVec.ofNat 32 (base + i)).toNat = base + i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
        have hND : isCombohashDigestAddrB (BitVec.ofNat 32 (base + i)) = false := by
          unfold isCombohashDigestAddrB; simp [hN]; omega
        rw [hNd.2 t _ 8 hND]; unfold fiveCoreBaseEnv fiveCoreBaseMmioRead; dsimp only
        have hNe : ∀ (a : BitVec 32) (m : Nat), a.toNat = m → base + i ≠ m →
            (BitVec.ofNat 32 (base + i) == a) = false := fun a m ha hn =>
          beq_false_of_ne (fun hE => hn (by rw [← hN, hE, ha]))
        have hMaskNe : ((BitVec.ofNat 32 (base + i) &&&
          0xFFFF_F000#32) == 0x4002_E000#32) = false := by
          apply beq_false_of_ne; intro hE
          have hT := congrArg (fun bv : BitVec 32 => bv.toNat.testBit 29) hE
          have hM : (0xFFFF_F000#32 : BitVec 32).toNat = 0xFFFF_F000 := by decide
          have hR : ((0x4002_E000#32 : BitVec 32).toNat).testBit 29 = false := by decide
          rw [BitVec.toNat_and, hN, hM, Nat.testBit_and, hR,
              show (0xFFFF_F000 : Nat).testBit 29 = true by decide, Bool.and_true] at hT
          rw [Nat.testBit_eq_decide_div_mod_eq] at hT
          have hDiv : (base + i) / 2 ^ 29 = 3 := by omega
          rw [hDiv] at hT; revert hT; decide
        rw [hNe _ 0x4002_b00c (by decide) (by omega), hNe _ 0x4004_0010 (by decide) (by omega),
            hNe _ 0xe001_c018 (by decide) (by omega), hNe _ 0x4004_2008 (by decide) (by omega),
            hMaskNe]
        simp only [Bool.false_eq_true, ↓reduceIte, hN,
          show (0x603E_0080 ≤ base + i && base + i < 0x6040_0244) = true by simp; omega]
        change BitVec.ofNat 8 (fiveCoreRoM2Read (BitVec.ofNat 32 (base + i)) 1) =
          (BitVec.ofNat 32 3).setWidth 8
        unfold fiveCoreRoM2Read fiveCoreRoM2Byte
        simp only [hN,
          show (0x603E_0080 ≤ base + i && base + i < 0x603E_0100) = false by simp; omega,
          show (0x603E_0100 ≤ base + i && base + i < 0x603F_0000) = true by simp; omega,
          Bool.false_eq_true, ↓reduceIte, fiveCoreRoM2Read]
        rfl
      have hStepLoop : ∃ st1,
        Boot0StepsAvoids env (fun p => p2AvoidAll p = true) (5 * n + 1) st st1 ∧
          FiveCoreRealMemInv x st1.mach.data.dmem ∧
          NonSramEq st.mach.data.dmem st1.mach.data.dmem ∧
          Boot0NoBioMmio st st1 ∧ IrqCsrsEq st.mach.data.csrs st1.mach.data.csrs ∧
          FStateMatches t0
            { s with
              pc := pc0 + exitOff, dt := s.dt + (5 * n + 1),
              regs := if n == 0 then s.regs
                      else (((s.regs.set 10 (base + n)).set 11 0).set 18 3).set 12 3 } st1 := by
        rcases hLoopKind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
            f_erase_check_loop env (avoidP := fun p => p2AvoidAll p = true)
              0x6000_9b16#32 188 base 3 n (by decide) (by change _ < 2 ^ 32; omega)
              (by decide) (by decide)
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (by decide) (by decide) (by decide) (by decide) (by decide)
              hUnm hRead hInv hM hPc hA0 hA1 hS2
          have hPc' : ((0x6000_9b16#32 : BitVec 32) + (188 : Int64).toBitVec.setWidth 32).toNat =
            0x6000_9b16 + 188 := by decide
          rw [hPc'] at hM1
          exact ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, by
            by_cases hn0 : n = 0
            · subst hn0; exact hM1
            · simp only [hn0, beq_false_of_ne hn0, Bool.false_eq_true,
                ↓reduceIte] at hM1 ⊢; exact hM1⟩
        · obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
            f_erase_check_loop env (avoidP := fun p => p2AvoidAll p = true)
              0x6000_9be4#32 88 base 3 n (by decide) (by change _ < 2 ^ 32; omega)
              (by decide) (by decide)
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
              (by decide) (by decide) (by decide) (by decide) (by decide)
              hUnm hRead hInv hM hPc hA0 hA1 hS2
          have hPc' : ((0x6000_9be4#32 : BitVec 32) + (88 : Int64).toBitVec.setWidth 32).toNat =
            0x6000_9be4 + 88 := by decide
          rw [hPc'] at hM1
          exact ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, by
            by_cases hn0 : n = 0
            · subst hn0; exact hM1
            · simp only [hn0, beq_false_of_ne hn0, Bool.false_eq_true,
                ↓reduceIte] at hM1 ⊢; exact hM1⟩
      obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ := hStepLoop
      obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hIrq2, hM2⟩ :=
        fRunEraseSeq_sound env hNd hCaches hEnv rest hInv1 hM1 hRun
      exact ⟨st2, boot0StepsAvoids_trans hB1 hB2, hInv2, nonSramEq_trans hNs1 hNs2,
        boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2⟩
    · cases hRun

/-- **1-Line Post-Crypto `FStateMatches` Frame Transfer (`<= std3`):**
Transfers `FStateMatches t0 sPre stPre` across any `DECOMP`, `VERIFY_ST`, or `VERIFY_PH` call into
`FStateMatches stPost.tick (mkFSnapTree pcPost 0 regsPost loPost hiPost) stPost` via a single
closed-term `by decide` check of `fPostCryptoCheck`! -/
theorem fPostCryptoCheck_sound {t0 pcPost cLo cHi cLo2 cHi2 : Nat}
    {sPre : FState} {regsPost loPost hiPost : FChunks (Nat × Nat)}
    {regOvr : List (Nat × Nat)} {hiOvr : Option (Nat × Nat)}
    {stPre stPost : MmioState 32}
    (hPcLt : pcPost < FUnk) (hPcPost : stPost.mach.pc = pc64 (BitVec.ofNat 32 pcPost))
    (hMPre : FStateMatches t0 sPre stPre)
    (hCal : ∀ r ∈ rvCalleeSaved, stPost.mach.data.regs.get r = stPre.mach.data.regs.get r)
    (hMem : ∀ a : BitVec 32,
      (a.toNat < cLo ∨ cHi ≤ a.toNat) → (a.toNat < cLo2 ∨ cHi2 ≤ a.toNat) →
      stPost.mach.data.dmem.get? a = stPre.mach.data.dmem.get? a)
    (hRegOvr : ∀ q ∈ regOvr, ∀ r : Reg, r.toFin.val = q.1 →
      stPost.mach.data.regs.get r = BitVec.ofNat 32 q.2)
    (hHiOvr : ∀ p, hiOvr = some p →
      Mem.loadInt stPost.mach.data.dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2 : Int))
    (hChk : fPostCryptoCheck sPre regsPost loPost hiPost cLo cHi cLo2 cHi2 regOvr hiOvr = true) :
    FStateMatches stPost.tick (mkFSnapTree pcPost 0 regsPost loPost hiPost) stPost := by
  unfold fPostCryptoCheck at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨hR, hL⟩, hH⟩
  refine ⟨hPcLt, hPcPost, (Nat.add_zero _).symm, ?_, ?_, ?_⟩
  · dsimp only [mkFSnapTree]
    refine p2_foldTreeR_agrees regsPost FR32.empty (p2_fr32_empty_agrees _) hR fun p hp => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq] at hp
    refine ⟨hp.1.1, hp.1.2, fun r hr => ?_⟩
    rcases hp.2 with ⟨q, hq, hq1, hq2⟩ | ⟨hC, hPre⟩
    · rw [← hq2]; exact hRegOvr q hq r (hr.trans hq1.symm)
    · obtain ⟨rc, hrc1, hrc2⟩ := p2_reg_of_idx p.1 hC
      have hEqR : rc = r := Reg.toFin_inj.mp (Fin.ext (hrc1.trans hr.symm))
      subst hEqR; rw [hCal rc hrc2]
      have h1 := hMPre.2.2.2.1 rc (by rw [hrc1, hPre]; exact hp.1.2)
      rwa [hrc1, hPre] at h1
  · dsimp only [mkFSnapTree]
    refine p2_foldTreeT_agrees loPost (.leaf FUnk) (fun i _ hlt => by
      have hU : Tree4.get 7 (Tree4.leaf FUnk) i = FUnk := rfl; omega) hL fun p hp => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    rcases hp with ⟨⟨⟨hP1, hP2⟩, hPre⟩, ⟨hD1, hD2⟩⟩
    refine ⟨hP1, hP2, ?_⟩
    rw [p2_loadInt4_of_bytes_eq (d1 := stPre.mach.data.dmem) fun j hj => by
      have hB : RX_SRAM_LO_BASE.toNat = 0x6100_0000 := by decide
      have hTo : (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
          0x6100_0000 + 4 * p.1 + j := by
        rw [bv32_add_ofNat_toNat (by rw [bv32_add_ofNat_toNat (by omega), hB]; omega),
            bv32_add_ofNat_toNat (by omega), hB]
      exact hMem _ (by omega) (by omega)]
    have h1 := hMPre.2.2.2.2.1 p.1 (by change p.1 < 16384; exact hP1) (by rw [hPre]; exact hP2)
    rwa [hPre] at h1
  · dsimp only [mkFSnapTree]
    refine p2_foldTreeT_agrees hiPost (.leaf FUnk) (fun i _ hlt => by
      have hU : Tree4.get 6 (Tree4.leaf FUnk) i = FUnk := rfl; omega) hH fun p hp => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    rcases hp with ⟨⟨hP1, hP2⟩, hOvr | ⟨hPre, ⟨hD1, hD2⟩⟩⟩
    · exact ⟨hP1, hP2, hHiOvr p hOvr⟩
    · refine ⟨hP1, hP2, ?_⟩
      rw [p2_loadInt4_of_bytes_eq (d1 := stPre.mach.data.dmem) fun j hj => by
        have hB : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
        have hTo : (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
            0x611f_c000 + 4 * p.1 + j := by
          rw [bv32_add_ofNat_toNat (by rw [bv32_add_ofNat_toNat (by omega), hB]; omega),
              bv32_add_ofNat_toNat (by omega), hB]
        exact hMem _ (by omega) (by omega)]
      have h1 := hMPre.2.2.2.2.2 p.1 (by change p.1 < 4096; exact hP1) (by rw [hPre]; exact hP2)
      rwa [hPre] at h1

/-- Extract a single byte from `FSramAgrees` via `fSramByte?`. -/
theorem p2_dmem_get?_of_fSram {d baseNat : Nat} {base : BitVec 32} {t : FSram} {dmem : Mem 32}
    {addr : Nat} {b : UInt8}
    (hBase : base.toNat = baseNat) (hRange : baseNat ≤ addr ∧ addr < baseNat + 4 * 4 ^ d)
    (hNW : baseNat + 4 * 4 ^ d ≤ 2 ^ 32)
    (hAg : FSramAgrees d base t dmem)
    (hB : fSramByte? d baseNat t addr = some b) :
    dmem.get? (BitVec.ofNat 32 addr) = some b := by
  unfold fSramByte? at hB; dsimp only at hB
  split at hB
  · rename_i hWLt; injection hB with hBeq; subst hBeq
    have hWIdx : (addr - baseNat) / 4 < 4 ^ d := by omega
    have hW := hAg ((addr - baseNat) / 4) hWIdx hWLt
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hW
    change (([0, 1, 2, 3].map fun j => dmem.get? _).mapM id).map Int.ofBytes = _ at hW
    cases h0 : dmem.get? (base + BitVec.ofNat 32 (4 * ((addr - baseNat) / 4)) +
      BitVec.ofNat 32 0) with
    | none =>
      simp only [List.map_cons, List.map_nil, h0, List.mapM_cons, id_eq, Option.pure_def,
        Option.bind_eq_bind, Option.bind_none, Option.map_none] at hW; cases hW
    | some b0 =>
      cases h1 : dmem.get? (base + BitVec.ofNat 32 (4 * ((addr - baseNat) / 4)) +
        BitVec.ofNat 32 1) with
      | none =>
        simp only [List.map_cons, List.map_nil, h0, h1, List.mapM_cons, id_eq, Option.pure_def,
          Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none] at hW; cases hW
      | some b1 =>
        cases h2 : dmem.get? (base + BitVec.ofNat 32 (4 * ((addr - baseNat) / 4)) +
          BitVec.ofNat 32 2) with
        | none =>
          simp only [List.map_cons, List.map_nil, h0, h1, h2, List.mapM_cons, id_eq,
            Option.pure_def,
            Option.bind_eq_bind, Option.bind_some, Option.bind_none,
              Option.map_none] at hW; cases hW
        | some b2 =>
          cases h3 : dmem.get? (base + BitVec.ofNat 32 (4 * ((addr - baseNat) / 4)) +
            BitVec.ofNat 32 3) with
          | none =>
            simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, List.mapM_cons, id_eq,
              Option.pure_def,
              Option.bind_eq_bind, Option.bind_some, Option.bind_none,
                Option.map_none] at hW; cases hW
          | some b3 =>
            simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, List.mapM_cons, List.mapM_nil,
              id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Option.some.injEq, Int.ofBytes, List.foldr_cons, List.foldr_nil,
              Int.ofNat_eq_natCast] at hW
            have hEqW : t.get d ((addr - baseNat) / 4) =
                b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by omega
            have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
            have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
            have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
            have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
            have hAddrEq : BitVec.ofNat 32 addr =
                base + BitVec.ofNat 32 (4 * ((addr - baseNat) / 4)) +
                  BitVec.ofNat 32 ((addr - baseNat) % 4) := by
              apply BitVec.eq_of_toNat_eq
              rw [bv32_add_ofNat_toNat (by rw [bv32_add_ofNat_toNat (by omega), hBase]; omega),
                  bv32_add_ofNat_toNat (by omega), hBase, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : addr < 2 ^ 32)]
              omega
            rw [hAddrEq]
            have hMod4 : (addr - baseNat) % 4 = 0 ∨ (addr - baseNat) % 4 = 1 ∨
                (addr - baseNat) % 4 = 2 ∨ (addr - baseNat) % 4 = 3 := by omega
            have hOfNat : ∀ u : UInt8, UInt8.ofNat u.toNat = u := fun u => by
              cases u with | ofBitVec bv => simp [UInt8.ofNat, BitVec.ofNat_toNat]
            rcases hMod4 with hm | hm | hm | hm
            · rw [hm, h0,
                hEqW]; congr 1
              rw [show (b0.toNat +
                256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) >>> 0 % 256 =
                b0.toNat by omega]; exact (hOfNat b0).symm
            · rw [hm, h1,
                hEqW]; congr 1
              rw [show (b0.toNat +
                256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) >>> 8 % 256 =
                b1.toNat by simp [Nat.shiftRight_eq_div_pow]; omega]; exact (hOfNat b1).symm
            · rw [hm, h2,
                hEqW]; congr 1
              rw [show (b0.toNat +
                256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) >>> 16 % 256 =
                b2.toNat by simp [Nat.shiftRight_eq_div_pow]; omega]; exact (hOfNat b2).symm
            · rw [hm, h3,
                hEqW]; congr 1
              rw [show (b0.toNat +
                256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) >>> 24 % 256 =
                b3.toNat by simp [Nat.shiftRight_eq_div_pow]; omega]; exact (hOfNat b3).symm
  · cases hB

/-- Extract `MemBytesAt` (or arbitrary byte list) in `sramHi` from `FStateMatches` via `by decide`.
-/
theorem p2_sramHi_bytes_of_fState {t0 baseAddr : Nat} {fs : FState} {st : MmioState 32}
    {bs : List UInt8} (hM : FStateMatches t0 fs st)
    (hRange : 0x611f_c000 ≤ baseAddr ∧ baseAddr + bs.length ≤ 0x6120_0000)
    (hChk : ((List.range bs.length).all fun i =>
      fSramByte? 6 0x611f_c000 fs.sramHi (baseAddr + i) == some (bs.getD i 0)) = true) :
    ∀ i < bs.length, st.mach.data.dmem.get? (BitVec.ofNat 32 baseAddr + BitVec.ofNat 32 i) =
      some (bs.getD i 0) := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hChk
  intro i hi
  have hA : BitVec.ofNat 32 baseAddr + BitVec.ofNat 32 i = BitVec.ofNat 32 (baseAddr + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_add_ofNat_toNat (by
      rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : baseAddr < 2 ^ 32)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : baseAddr < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : baseAddr + i < 2 ^ 32)]
  rw [hA]
  exact p2_dmem_get?_of_fSram (by decide : RX_SRAM_HI_BASE.toNat = 0x611f_c000)
    (by change _ ≤ _ ∧ _ < 0x611f_c000 + 4 * 4096; omega) (by decide) hM.2.2.2.2.2 (hChk i hi)

/-- Extract `MemBytesAt` in `sramLo` from `FStateMatches` via `by decide`. -/
theorem p2_sramLo_bytes_of_fState {t0 baseAddr : Nat} {fs : FState} {st : MmioState 32}
    {bs : List UInt8} (hM : FStateMatches t0 fs st)
    (hRange : 0x6100_0000 ≤ baseAddr ∧ baseAddr + bs.length ≤ 0x6101_0000)
    (hChk : ((List.range bs.length).all fun i =>
      fSramByte? 7 0x6100_0000 fs.sramLo (baseAddr + i) == some (bs.getD i 0)) = true) :
    ∀ i < bs.length, st.mach.data.dmem.get? (BitVec.ofNat 32 baseAddr + BitVec.ofNat 32 i) =
      some (bs.getD i 0) := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hChk
  intro i hi
  have hA : BitVec.ofNat 32 baseAddr + BitVec.ofNat 32 i = BitVec.ofNat 32 (baseAddr + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_add_ofNat_toNat (by
      rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : baseAddr < 2 ^ 32)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : baseAddr < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : baseAddr + i < 2 ^ 32)]
  rw [hA]
  exact p2_dmem_get?_of_fSram (by decide : RX_SRAM_LO_BASE.toNat = 0x6100_0000)
    (by change _ ≤ _ ∧ _ < 0x6100_0000 + 4 * 16384; omega) (by decide) hM.2.2.2.2.1 (hChk i hi)

/-- Convert `dmem.get? (base + i) = some b` to `memLoadU8 dmem (base + i) b.toBitVec`. -/
theorem p2_memLoadU8_of_get? {d : Mem 32} {a : BitVec 32} {b : UInt8}
    (hG : d.get? a = some b) : memLoadU8 d a b.toBitVec := by
  unfold memLoadU8; rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hG,
    List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.map_some, Int.ofBytes, List.foldr_cons, List.foldr_nil,
    Int.zero_mul, Int.zero_add]; rfl

/-- Extract `memLoadPk32 st.dmem 0x611f_f954 (bao1xBoot0Pubkeys k).pk` from `FStateMatches`. -/
theorem p2_memLoadPk32_of_fState {t0 : Nat} {fs : FState} {st : MmioState 32} (k : Fin 4)
    (hM : FStateMatches t0 fs st)
    (hChk : ((List.range 32).all fun i =>
      fSramByte? 6 0x611f_c000 fs.sramHi (0x611f_f954 + i) ==
        some (UInt8.ofBitVec ((bao1xBoot0Pubkeys k).pk.extractLsb' (8 * i) 8))) = true) :
    memLoadPk32 st.mach.data.dmem 0x611f_f954#32 (bao1xBoot0Pubkeys k).pk := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hChk
  intro i hi
  have hA : 0x611f_f954#32 + BitVec.ofNat 32 i = BitVec.ofNat 32 (0x611f_f954 + i) := by
    apply BitVec.eq_of_toNat_eq
    have hB : (0x611f_f954#32 : BitVec 32).toNat = 0x611f_f954 := by decide
    rw [bv32_add_ofNat_toNat (by omega), hB, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 0x611f_f954 + i < 2 ^ 32)]
  have hG := p2_dmem_get?_of_fSram (by decide : RX_SRAM_HI_BASE.toNat = 0x611f_c000)
    (by change _ ≤ _ ∧ _ < 0x611f_c000 + 4 * 4096; omega) (by decide) hM.2.2.2.2.2 (hChk i hi)
  rw [hA]
  exact p2_memLoadU8_of_get? hG

private theorem p2_pc64_nxt (pc0 : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (BitVec.zeroExtend 64
      (BitVec.setWidth 32 (pc64 pc0).toBitVec + BitVec.ofNat 32 sz)) =
    pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk)) := by
  have h1 : BitVec.setWidth 32 (pc64 pc0).toBitVec = pc0 := by
    apply BitVec.eq_of_toNat_eq; unfold pc64 BitVec.zeroExtend; simp
  rw [h1]; unfold pc64; congr 1; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : (pc0.toNat + sz) % FUnk < 2 ^ 32)]
  change (pc0.toNat + sz % 2 ^ 32) % 2 ^ 32 = (pc0.toNat + sz) % 2 ^ 32
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem p2_eval_req (env : MmioEnv 32) (orig : MachineState 32) (tick : Nat)
    (log : List (MmioEvent 32)) (uCause : Nat)
    {acc : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    (hAcc : acc = Kraken.Effects.require_read_access ∨ acc = Kraken.Effects.require_write_access)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio .M env orig tick log (Kraken.require_access acc addr bytes ok) uCause =
      evalEffectsMmio .M env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access
  by_cases h : addr.toNat + bytes.toNat ≤ 4294967296 <;>
    rcases hAcc with rfl | rfl <;> simp [h, evalEffectsMmio]

private theorem p2_isAligned_w32 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]; simp [Nat.shiftRight_zero, h]

private theorem p2_loadInt4_of_sram {dmem : Mem 32} (hSr : SramMapped dmem)
    {addr : BitVec 32} (hSram : 0x6100_0000 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x6120_0000) :
    ∃ b0 b1 b2 b3 : UInt8,
      dmem.get? (addr + BitVec.ofNat 32 0) = some b0 ∧
      dmem.get? (addr + BitVec.ofNat 32 1) = some b1 ∧
      dmem.get? (addr + BitVec.ofNat 32 2) = some b2 ∧
      dmem.get? (addr + BitVec.ofNat 32 3) = some b3 ∧
      Mem.loadInt dmem addr 4 =
        some ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) := by
  have hB : ∀ j < 4, ∃ b, dmem.get? (addr + BitVec.ofNat 32 j) = some b := fun j hj => by
    have hL : SRAM_BASE.toNat = 0x6100_0000 := by decide
    have hU : SRAM_TOP.toNat = 0x6120_0000 := by decide
    have hTo : (addr + BitVec.ofNat 32 j).toNat = addr.toNat + j := bv32_add_ofNat_toNat (by omega)
    exact hSr _ (by omega) (by omega)
  obtain ⟨b0, hb0⟩ := hB 0 (by decide)
  obtain ⟨b1, hb1⟩ := hB 1 (by decide)
  obtain ⟨b2, hb2⟩ := hB 2 (by decide)
  obtain ⟨b3, hb3⟩ := hB 3 (by decide)
  refine ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, ?_⟩
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  change (([0, 1, 2,
    3].map fun j => dmem.get? (addr + BitVec.ofNat 32 j)).mapM id).map Int.ofBytes = _
  simp only [List.map_cons, List.map_nil, hb0, hb1, hb2, hb3, List.mapM_cons, List.mapM_nil, id_eq,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq,
    Int.ofBytes, List.foldr_cons, List.foldr_nil]
  omega

/-- **1-step `BEQ rs1, .x0, imm` when `st.regs.get rs1 ≠ 0#32` (`<= std3`):** falls through to
`pc0 + sz`, preserving `dmem`, `mmioLog`, `regs`, and `FStateMatches` (even if `rs1` is `FUnk`). -/
theorem p2_step_beq_x0_ne (env : MmioEnv 32) {t0 sz : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} (pc0 : BitVec 32) (rs1 : Reg) (imm : Int64)
    {fs : FState} {st : MmioState 32}
    (hDec : boot0FetchDecode pc0 = some (sz, ⟨.BEQ rs1 .x0 (.int64 imm)⟩))
    (hAv : avoidP pc0)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0.toNat)
    (hNe : st.mach.data.regs.get rs1 ≠ 0#32) :
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      FStateMatches t0 { fs with pc := (pc0.toNat + sz) % FUnk, dt := fs.dt + 1 } st' := by
  have hPcEq : st.mach.pc = pc64 pc0 := by
    rw [hM.2.1, hPc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hCmp : (st.mach.data.regs.get rs1 == st.mach.data.regs.get .x0) = false := by
    rw [regFile_get_x0]; exact beq_false_of_ne hNe
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk))⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  have hStep : Boot0Step env st st' := by
    refine boot0Step_of_eval hPcEq hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st']
    rw [hCmp]; simp only [Bool.false_eq_true, ↓reduceIte, evalEffectsMmio]
    rw [p2_pc64_nxt]
  refine ⟨st', ⟨.step hStep (.refl (cfg := bao1xCfg) _), fun j hj sj hSj => by
      have hj0 : j = 0 := by omega
      subst hj0; rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
      unfold pc32; rw [hPcEq, pc32_pc64]; exact hAv⟩,
    rfl, rfl, rfl, hInv, nonSramEq_refl _, boot0NoBioMmio_refl _,
    Nat.mod_lt _ (by decide), rfl, by dsimp only [st']; rw [hM.2.2.1]; omega,
    hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2⟩

/-- **1-step `LW rd, imm(rs1)` from mapped SRAM (`<= std3`):** loads arbitrary 32-bit word `v`
from SRAM into `rd`, setting `rd := FUnk` (and `rd := 0` when `v = 0#32`). -/
theorem p2_step_lw_sram_any (env : MmioEnv 32) {t0 sz : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} (pc0 : BitVec 32) (rd rs1 : Reg) (imm : Int64)
    {fs : FState} {st : MmioState 32}
    (hDec : boot0FetchDecode pc0 = some (sz, ⟨.LW rd ⟨rs1, .int64 imm⟩⟩))
    (hAv : avoidP pc0)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0.toNat)
    (hBaseLt : fs.regs.get rs1.toFin.val < FUnk)
    (hAl : ((fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk) % 4 = 0)
    (hSram : 0x6100_0000 ≤ (fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk ∧
             (fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk +
               4 ≤ 0x6120_0000) :
    ∃ (st' : MmioState 32) (v : BitVec 32),
      Boot0StepsAvoids env avoidP 1 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      (rd ≠ .x0 → st'.mach.data.regs.get rd = v) ∧
      FStateMatches t0
        { fs with
          pc := (pc0.toNat + sz) % FUnk, dt := fs.dt + 1,
          regs := fs.regs.set rd.toFin.val FUnk } st' ∧
      (v = 0#32 → FStateMatches t0
        { fs with
          pc := (pc0.toNat + sz) % FUnk, dt := fs.dt + 1,
          regs := fs.regs.set rd.toFin.val 0 } st') := by
  let addr := (fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
  have hPcEq : st.mach.pc = pc64 pc0 := by
    rw [hM.2.1, hPc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hBaseEq : st.mach.data.regs.get rs1 = BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) :=
    hM.2.2.2.1 rs1 hBaseLt
  have hAddrBv : BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) + imm.toBitVec.setWidth 32 =
      BitVec.ofNat 32 addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hBaseLt, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : addr < 2 ^ 32)]
  have hAddrNat : (BitVec.ofNat 32 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 32)]
  obtain ⟨b0, b1, b2, b3, _, _, _, _, hRaw⟩ :=
    p2_loadInt4_of_sram hInv.2.1 (by rw [hAddrNat]; exact hSram)
  let raw : Int := ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int)
  let v : BitVec 32 := BitVec.ofInt 32 raw
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        regs := st.mach.data.regs.set rd v
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk))⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  have hAlBv : isAligned .W32 (BitVec.ofNat 32 addr) = true :=
    p2_isAligned_w32 (by rw [hAddrNat]; exact hAl)
  have hStep : Boot0Step env st st' := by
    refine boot0Step_of_eval hPcEq hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.load MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st']
    rw [hBaseEq, hAddrBv, hAlBv]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [p2_eval_req _ _ _ _ _ (Or.inl rfl), hRaw]
    dsimp only [evalEffectsMmio, MemWidth.bytes, MemWidth.bits, v, raw]
    rw [p2_pc64_nxt, BitVec.signExtend_eq]
  have hRegsUnk : FRegsAgrees (fs.regs.set rd.toFin.val FUnk) st'.mach.data.regs := by
    intro r hlt
    rw [fr32_get_set _ rd.toFin.val r.toFin.val FUnk rd.toFin.isLt r.toFin.isLt] at hlt ⊢
    by_cases h0 : r.toFin.val = 0
    · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx
      simp only [h0, ↓reduceIte]; exact regFile_get_x0 _
    · simp only [h0, ↓reduceIte] at hlt ⊢
      by_cases hEq : r.toFin.val = rd.toFin.val
      · simp only [hEq, ↓reduceIte] at hlt; omega
      · simp only [hEq, ↓reduceIte] at hlt ⊢
        dsimp only [st']
        rw [regFile_get_set_ne _ rd r (fun h => hEq (congrArg (fun x : Reg => x.toFin.val) h.symm))]
        exact hM.2.2.2.1 r hlt
  refine ⟨st', v, ⟨.step hStep (.refl (cfg := bao1xCfg) _), fun j hj sj hSj => by
      cases j with
      | zero =>
        rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
        unfold pc32; rw [hPcEq, pc32_pc64]; exact hAv
      | succ _ => omega⟩,
    rfl, rfl, hInv, nonSramEq_refl _, boot0NoBioMmio_refl _,
    fun hRd => by dsimp only [st']; exact regFile_get_set_eq _ rd hRd v,
    ⟨Nat.mod_lt _ (by decide), rfl, by dsimp only [st']; rw [hM.2.2.1]; omega,
      hRegsUnk, hM.2.2.2.2.1, hM.2.2.2.2.2⟩,
    fun hv0 => ⟨Nat.mod_lt _ (by decide), rfl, by dsimp only [st']; rw [hM.2.2.1]; omega,
      fun r hlt => by
        rw [fr32_get_set _ rd.toFin.val r.toFin.val 0 rd.toFin.isLt r.toFin.isLt] at hlt ⊢
        by_cases h0 : r.toFin.val = 0
        · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx
          simp only [h0, ↓reduceIte]; exact regFile_get_x0 _
        · simp only [h0, ↓reduceIte] at hlt ⊢
          by_cases hEq : r.toFin.val = rd.toFin.val
          · have hrr : r = rd := Reg.toFin_inj.mp (Fin.ext hEq); subst hrr
            simp only [↓reduceIte]; dsimp only [st']
            rw [regFile_get_set_eq _ r (fun h => h0 (by subst h; rfl)) v, hv0]
          · simp only [hEq, ↓reduceIte] at hlt ⊢
            dsimp only [st']
            rw [regFile_get_set_ne _ rd r
              (fun h => hEq (congrArg (fun x : Reg => x.toFin.val) h.symm))]
            exact hM.2.2.2.1 r hlt,
      hM.2.2.2.2.1, hM.2.2.2.2.2⟩⟩

/-- **1-step MMIO `SW` (`32`-bit) to an M0 peripheral logging exact `.write addr val 32` (`<=
std3`):** -/
theorem p2_step_mmio_sw_log (env : MmioEnv 32) {t0 sz : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} (pc0 : BitVec 32) (rs2 rs1 : Reg) (imm : Int64)
    {fs : FState} {st : MmioState 32}
    (hDec : boot0FetchDecode pc0 = some (sz, ⟨.SW rs2 ⟨rs1, .int64 imm⟩⟩))
    (hAv : avoidP pc0)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0.toNat)
    (hBaseLt : fs.regs.get rs1.toFin.val < FUnk)
    (hValLt : fs.regs.get rs2.toFin.val < FUnk)
    (hAl : ((fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk) % 4 = 0)
    (hM0 : boot0Aperture (BitVec.ofNat 32 ((fs.regs.get rs1.toFin.val +
      (imm.toBitVec.setWidth 32).toNat) % FUnk)) = .m0) :
    let addr :=
      BitVec.ofNat 32 ((fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk)
    let val := BitVec.ofNat 32 (fs.regs.get rs2.toFin.val)
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      st'.mmioLog = .write addr val 32 :: st.mmioLog := by
  intro addr val
  have hPcEq : st.mach.pc = pc64 pc0 := by rw [hM.2.1, hPc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hBaseEq : st.mach.data.regs.get rs1 = BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) :=
    hM.2.2.2.1 rs1 hBaseLt
  have hValEq : st.mach.data.regs.get rs2 = val := hM.2.2.2.1 rs2 hValLt
  have hAddrBv : BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) + imm.toBitVec.setWidth 32 = addr := by
    apply BitVec.eq_of_toNat_eq; dsimp only [addr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hBaseLt, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hNone : Mem.loadInt st.mach.data.dmem addr 4 = none :=
    hInv.1.1 addr (Or.inl hM0) 4 (by decide)
  have hAlBv : isAligned .W32 addr = true := p2_isAligned_w32 (by
    dsimp only [addr]; rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]; exact hAl)
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk))⟩
      mmioLog := .write addr val 32 :: st.mmioLog
      tick := st.tick + 1 }
  have hStep : Boot0Step env st st' := by
    refine boot0Step_of_eval hPcEq hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.store
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st']
    rw [hBaseEq, hValEq, hAddrBv, hAlBv]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [p2_eval_req _ _ _ _ _ (Or.inr rfl), hNone]
    dsimp only [evalEffectsMmio, MemWidth.bytes, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
    rw [BitVec.setWidth_eq, Int.toBytes_length, BitVec.ofInt_ofBytes_toBytes 32 4 rfl,
      p2_pc64_nxt]
  exact ⟨st', ⟨.step hStep (.refl (cfg := bao1xCfg) _), fun j hj sj hSj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
    unfold pc32; rw [hPcEq, pc32_pc64]; exact hAv⟩, rfl⟩

/-- **1-step MMIO `SB` (`8`-bit, e.g. DUART TX `0x5001_f000`) to an M0 peripheral logging exact
`.write addr _ 8` (`<= std3`):** -/
theorem p2_step_mmio_sb_log (env : MmioEnv 32) {t0 sz : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} (pc0 : BitVec 32) (rs2 rs1 : Reg) (imm : Int64)
    {fs : FState} {st : MmioState 32}
    (hDec : boot0FetchDecode pc0 = some (sz, ⟨.SB rs2 ⟨rs1, .int64 imm⟩⟩))
    (hAv : avoidP pc0)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0.toNat)
    (hBaseLt : fs.regs.get rs1.toFin.val < FUnk)
    (hM0 : boot0Aperture (BitVec.ofNat 32 ((fs.regs.get rs1.toFin.val +
      (imm.toBitVec.setWidth 32).toNat) % FUnk)) = .m0) :
    ∃ st' ev, Boot0StepsAvoids env avoidP 1 st st' ∧ st'.mmioLog = ev :: st.mmioLog := by
  let addr :=
    BitVec.ofNat 32 ((fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk)
  have hPcEq : st.mach.pc = pc64 pc0 := by rw [hM.2.1, hPc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hBaseEq : st.mach.data.regs.get rs1 = BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) :=
    hM.2.2.2.1 rs1 hBaseLt
  have hAddrBv : BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) + imm.toBitVec.setWidth 32 = addr := by
    apply BitVec.eq_of_toNat_eq; dsimp only [addr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hBaseLt, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hNone : Mem.loadInt st.mach.data.dmem addr 1 = none :=
    hInv.1.1 addr (Or.inl hM0) 1 (by decide)
  let ev : MmioEvent 32 := .write addr (((st.mach.data.regs.get rs2).setWidth 8).zeroExtend 32) 8
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk))⟩
      mmioLog := ev :: st.mmioLog
      tick := st.tick + 1 }
  have hStep : Boot0Step env st st' := by
    refine boot0Step_of_eval hPcEq hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.store
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st', ev]
    rw [hBaseEq, hAddrBv, show isAligned .W8 addr = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [p2_eval_req _ _ _ _ _ (Or.inr rfl), hNone]
    dsimp only [evalEffectsMmio, MemWidth.bytes]
    have hB8 : ∀ b : BitVec 8, BitVec.ofBytes 32 (b.toBytes 1) = b.zeroExtend 32 := fun b => by
      unfold BitVec.ofBytes BitVec.toBytes BitVec.zeroExtend
      rw [ofBytes_toBytes]
      dsimp only [Int.take]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
      split <;> have := b.isLt <;> omega
    rw [Int.toBytes_length, hB8, p2_pc64_nxt]
  exact ⟨st', ev, ⟨.step hStep (.refl (cfg := bao1xCfg) _), fun j hj sj hSj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
    unfold pc32; rw [hPcEq, pc32_pc64]; exact hAv⟩, rfl⟩

/-- **2-step `0x6001_3eb4: LW a5, 0(a2)` + `0x6001_3eb6: SW a5, 0(t6)` byte-0 copy (`<= std3`):**
copies a mapped SRAM word from `0x611f_f6dc` (`a2`) to `0x611f_f894` (`t6`), transferring
`dmem.get? 0x611f_f6dc#32 = some 0` to `dmem'.get? 0x611f_f894#32 = some 0` while preserving
`[0x611f_f5c4, 0x611f_f684)` and `FStateMatches` (marking `a5` and `hi[3621]` as `FUnk`). -/
theorem p2_step_lw_sw_copy_byte0 (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {fs : FState} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = 0x6001_3eb4)
    (hA2 : fs.regs.get 12 = 0x611f_f6dc)
    (hT6 : fs.regs.get 31 = 0x611f_f894)
    (hB0 : st.mach.data.dmem.get? 0x611f_f6dc#32 = some 0) :
    ∃ st', Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 2 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      st'.mach.data.dmem.get? 0x611f_f894#32 = some 0 ∧
      (∀ a : BitVec 32, 0x611f_f5c4 ≤ a.toNat → a.toNat < 0x611f_f684 →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      FStateMatches t0
        { fs with
          pc := 0x6001_3eba, dt := fs.dt + 2,
          regs := fs.regs.set 15 FUnk, sramHi := fs.sramHi.set 6 3621 FUnk } st' := by
  have hDec1 : boot0FetchDecode 0x6001_3eb4#32 = some (2, ⟨.LW .a5 ⟨.a2, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDec2 : boot0FetchDecode 0x6001_3eb6#32 = some (4, ⟨.SW .a5 ⟨.t6, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hPcEq : st.mach.pc = pc64 0x6001_3eb4#32 := by rw [hM.2.1, hPc]
  have hA2Eq : st.mach.data.regs.get .a2 = 0x611f_f6dc#32 := by
    have h := hM.2.2.2.1 .a2 (by change fs.regs.get 12 < FUnk; rw [hA2]; decide)
    change st.mach.data.regs.get .a2 = BitVec.ofNat 32 (fs.regs.get 12) at h; rw [hA2] at h; exact h
  have hT6Eq : st.mach.data.regs.get .t6 = 0x611f_f894#32 := by
    have h := hM.2.2.2.1 .t6 (by change fs.regs.get 31 < FUnk; rw [hT6]; decide)
    change st.mach.data.regs.get .t6 = BitVec.ofNat 32 (fs.regs.get 31) at h; rw [hT6] at h; exact h
  obtain ⟨b0, b1, b2, b3, hb0, _, _, _, hLoadSrc0⟩ :=
    p2_loadInt4_of_sram (addr := 0x611f_f6dc#32) hInv.2.1 (by decide)
  have hb0z : b0 = 0 := Option.some.inj (hb0.symm.trans (by rw [BitVec.add_zero]; exact hB0))
  subst hb0z
  let raw : Int := ((0 + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int)
  have hLoadSrc : Mem.loadInt st.mach.data.dmem 0x611f_f6dc#32 4 = some raw := hLoadSrc0
  let w32 : BitVec 32 := BitVec.ofInt 32 raw
  have hW32Mod : w32.toNat % 256 = 0 := by
    dsimp only [w32, raw]; rw [BitVec.toNat_ofInt]
    have hb1' : b1.toNat < 256 := b1.toBitVec.isLt
    have hb2' : b2.toNat < 256 := b2.toBitVec.isLt
    have hb3' : b3.toNat < 256 := b3.toBitVec.isLt
    omega
  let st1 : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        regs := st.mach.data.regs.set .a5 w32
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 0x6001_3eb6#32⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  have hStep1 : Boot0Step env st st1 := by
    refine boot0Step_of_eval hPcEq hDec1 (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.load MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st1]
    rw [hA2Eq, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show isAligned .W32 0x611f_f6dc#32 = true by decide]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [p2_eval_req _ _ _ _ _ (Or.inl rfl), hLoadSrc]
    dsimp only [evalEffectsMmio, MemWidth.bytes, MemWidth.bits, w32]
    rw [p2_pc64_nxt,
      show BitVec.ofNat 32 (((0x6001_3eb4#32 : BitVec 32).toNat + 2) % FUnk) =
      0x6001_3eb6#32 by decide, BitVec.signExtend_eq]
  obtain ⟨d0, d1, d2, d3, _, _, _, _, hRawD⟩ :=
    p2_loadInt4_of_sram (addr := 0x611f_f894#32) hInv.2.1 (by decide)
  let dmem2 := Mem.storeInt st.mach.data.dmem 0x611f_f894#32 4 w32.toInt
  let st2 : MmioState 32 :=
    { mach := ⟨{ st1.mach.data with
        dmem := dmem2
        csrs := { st1.mach.data.csrs with mip := env.extMip st1.tick } },
        pc64 0x6001_3eba#32⟩
      mmioLog := st.mmioLog
      tick := st.tick + 2 }
  have hStep2 : Boot0Step env st1 st2 := by
    refine boot0Step_of_eval rfl hDec2 (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.store
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st2]
    have hT6_1 : st1.mach.data.regs.get .t6 = 0x611f_f894#32 := by
      dsimp only [st1]; rw [regFile_get_set_ne _ .a5 .t6 (by decide)]; exact hT6Eq
    have hA5_1 : st1.mach.data.regs.get .a5 = w32 := by
      dsimp only [st1]; exact regFile_get_set_eq _ .a5 (by decide) w32
    rw [hT6_1, hA5_1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show isAligned .W32 0x611f_f894#32 = true by decide]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [p2_eval_req _ _ _ _ _ (Or.inr rfl), show st1.mach.data.dmem = st.mach.data.dmem from rfl,
      hRawD]
    dsimp only [evalEffectsMmio, MemWidth.bytes, MemWidth.bits, dmem2, st1]
    rw [p2_pc64_nxt,
      show BitVec.ofNat 32 (((0x6001_3eb6#32 : BitVec 32).toNat + 4) % FUnk) =
      0x6001_3eba#32 by decide]
    simp [BitVec.setWidth_eq]
  have hSpanDst : InSramSpan 0x611f_f894#32 4 := ⟨by decide, by decide⟩
  have hInv2 : FiveCoreRealMemInv x dmem2 :=
    nonSramEq_preserves_realMemInv (nonSramEq_storeInt_sram hSpanDst w32.toInt)
      (sram_storeInt_preserves_layout hInv.1 hSpanDst w32.toInt)
      (sram_storeInt_preserves_sramMapped hInv.2.1 0x611f_f894#32 4 (by decide) w32.toInt) hInv
  have hLen4 : (Int.toBytes 4 w32.toInt).length = 4 := Int.toBytes_length 4 w32.toInt
  have hDstByte0 : dmem2.get? 0x611f_f894#32 = some 0 := by
    dsimp only [dmem2]; rw [LeanQbe.T.mem_storeInt_def]
    have hIn := storeBytes_get?_inside (m := st.mach.data.dmem) (a := 0x611f_f894#32)
      (bs := Int.toBytes 4 w32.toInt) (by omega) (i := 0) (by omega)
    rw [BitVec.add_zero] at hIn; rw [hIn]; congr 1
    have hB0Eq : (Int.toBytes 4 w32.toInt)[0]'(by omega) = UInt8.ofNat (w32.toInt % 256).toNat := by
      unfold Int.toBytes Int.take; simp [UInt8.ofNat]
    rw [hB0Eq]
    have hToInt := BitVec.toInt_eq_toNat_cond w32
    have hLt32 := w32.isLt
    have hZ : (w32.toInt % 256).toNat = 0 := by
      rw [hToInt]; by_cases hC : 2 * w32.toNat < 2 ^ 32
      · rw [ite_eq_left hC]; omega
      · rw [ite_eq_right hC]; omega
    rw [hZ]; rfl
  have hOut4 : ∀ a : BitVec 32, a.toNat < 0x611f_f894 ∨ 0x611f_f898 ≤ a.toNat →
      dmem2.get? a = st.mach.data.dmem.get? a := fun a ha => by
    dsimp only [dmem2]; rw [LeanQbe.T.mem_storeInt_def]
    exact storeBytes_get?_outside (by omega) fun j hj hEq => by
      have hN := congrArg BitVec.toNat hEq
      have hNW : (0x611f_f894#32 : BitVec 32).toNat + j < 2 ^ 32 := by
        have : (0x611f_f894#32 : BitVec 32).toNat = 0x611f_f894 := by decide
        omega
      rw [bv32_add_ofNat_toNat hNW,
        show (0x611f_f894#32 : BitVec 32).toNat = 0x611f_f894 by decide] at hN
      omega
  have hAv12 : Boot0StepsAvoids env (fun p => p2AvoidAll p = true) 2 st st2 := by
    refine ⟨.step hStep1 (.step hStep2 (.refl (cfg := bao1xCfg) _)), fun j hj sj hSj => ?_⟩
    cases j with
    | zero =>
      rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
      unfold pc32; rw [hPcEq, pc32_pc64]; decide
    | succ j' =>
      cases j' with
      | zero =>
        rw [MmioByteSteps.deterministic hSj (.step hStep1 (.refl (cfg := bao1xCfg) _))]
        unfold pc32; dsimp only [st1]; rw [pc32_pc64]; decide
      | succ _ => omega
  refine ⟨st2, hAv12, hInv2, nonSramEq_storeInt_sram hSpanDst w32.toInt, boot0NoBioMmio_refl _,
    hDstByte0, fun a ha1 ha2 => hOut4 a (Or.inl (by omega)),
    show 0x6001_3eba < FUnk by decide, rfl, by dsimp only [st2]; rw [hM.2.2.1]; omega, ?_, ?_, ?_⟩
  · intro r hlt
    rw [fr32_get_set _ 15 r.toFin.val FUnk (by decide) r.toFin.isLt] at hlt ⊢
    by_cases h0 : r.toFin.val = 0
    · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx
      simp only [h0, ↓reduceIte]; exact regFile_get_x0 _
    · simp only [h0, ↓reduceIte] at hlt ⊢
      by_cases h15 : r.toFin.val = 15
      · simp only [h15, ↓reduceIte] at hlt; omega
      · simp only [h15, ↓reduceIte] at hlt ⊢
        dsimp only [st2, st1]
        rw [regFile_get_set_ne _ .a5 r (fun h => h15 (by subst h; rfl))]
        exact hM.2.2.2.1 r hlt
  · intro i hi hlt
    dsimp only [st2]
    rw [p2_loadInt4_of_bytes_eq (d1 := st.mach.data.dmem) fun j hj => by
      apply hOut4; left
      have hB : RX_SRAM_LO_BASE.toNat = 0x6100_0000 := by decide
      have hI : i < 16384 := hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)]; omega]
    exact hM.2.2.2.2.1 i hi hlt
  · intro i hi hlt
    dsimp only [st2]
    by_cases hEq : 3621 = i
    · subst hEq; rw [Tree4.get_set_same] at hlt; omega
    · rw [Tree4.get_set_ne 6 _ 3621 i _ (by decide) hi hEq] at hlt ⊢
      rw [p2_loadInt4_of_bytes_eq (d1 := st.mach.data.dmem) fun j hj => by
        apply hOut4
        have hB : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
        have hI : i < 4096 := hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)]
        omega]
      exact hM.2.2.2.2.2 i hi hlt

/-- **No-revisit closure via any MMIO event (`<= std3`):** if `st0` emits an MMIO event in `n ≥ 1`
steps without revisiting `retPc` on `1..n`, then no later revisit `s2` at `retPc` can have
`s2.mmioLog = st0.mmioLog`. -/
theorem p2_noRev_of_mmio_hit {env : MmioEnv 32} {n : Nat} {retPc : BitVec 32}
    {st0 stHit : MmioState 32} (_hn : n ≥ 1)
    (hSteps : Boot0Steps env n st0 stHit)
    (hAv : ∀ j, 0 < j → j ≤ n → ∀ sj, Boot0Steps env j st0 sj → sj.mach.pc ≠ pc64 retPc)
    (hGrow : st0.mmioLog.length < stHit.mmioLog.length) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m st0 s2 → s2.mach.pc = pc64 retPc →
      s2.mmioLog ≠ st0.mmioLog := by
  intro m hm s2 hS2 hPc2 hLogEq
  by_cases hLe : m ≤ n
  · exact hAv m hm hLe s2 hS2 hPc2
  · obtain ⟨pTail, hPTail⟩ :=
      MmioByteSteps.log_extends (boot0Steps_suffix_of_le hSteps hS2 (by omega))
    have hLen := congrArg List.length (hLogEq.symm.trans hPTail)
    rw [List.length_append] at hLen; omega

/-- **No-revisit closure via a second `OPT2_IFSTART` write (`<= std3`):** if `st0` already has
`countOpt2Ifstart = 1` over `stBase` and writes `COMBOHASH_SFR_OPT2 := 4` in `n ≥ 1` steps without
revisiting `retPc`, then no later revisit `s2` can have `pfx = [] ∨ countOpt2Ifstart pfx = 1`. -/
theorem p2_noRev_of_opt2_hit {env : MmioEnv 32} {n d : Nat} {retPc : BitVec 32}
    {stBase st0 stHit : MmioState 32} {pfx0 : List (MmioEvent 32)}
    (_hn : n ≥ 1)
    (hLog0 : st0.mmioLog = pfx0 ++ stBase.mmioLog)
    (hOpt0 : countOpt2Ifstart pfx0 = 1)
    (hSteps : Boot0Steps env n st0 stHit)
    (hAv : ∀ j, 0 < j → j ≤ n → ∀ sj, Boot0Steps env j st0 sj → sj.mach.pc ≠ pc64 retPc)
    (hHit : ∃ pfxMid, stHit.mmioLog = .write 0x4002_b014#32 4#32 32 :: pfxMid ++ st0.mmioLog) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m st0 s2 → s2.mach.pc = pc64 retPc →
      ¬(∃ pfx, s2.mmioLog = pfx ++ stBase.mmioLog ∧
        (pfx = [] ∨ (countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = d))) := by
  intro m hm s2 hS2 hPc2 ⟨pfx, hLog2, hCase⟩
  by_cases hLe : m ≤ n
  · exact hAv m hm hLe s2 hS2 hPc2
  · obtain ⟨pTail, hPTail⟩ :=
      MmioByteSteps.log_extends (boot0Steps_suffix_of_le hSteps hS2 (by omega))
    rcases hHit with ⟨pfxMid, hHitLog⟩
    have hEq : pfx ++
      stBase.mmioLog = (pTail ++ [.write 0x4002_b014#32 4#32 32] ++ pfxMid ++ pfx0) ++
      stBase.mmioLog := by
      rw [← hLog2, hPTail, hHitLog, hLog0]; simp [List.append_assoc]
    have hPfxEq := List.append_cancel_right hEq
    have hEv1 : countOpt2Ifstart [.write 0x4002_b014#32 4#32 32] = 1 := by decide
    have hApp : ∀ a b, countOpt2Ifstart (a ++ b) = countOpt2Ifstart a + countOpt2Ifstart b :=
      fun a b => List.countP_append
    have hCnt : countOpt2Ifstart pfx ≥ 2 := by
      rw [hPfxEq, hApp, hApp, hApp, hEv1, hOpt0]; omega
    rcases hCase with rfl | ⟨h1, _⟩
    · simp [countOpt2Ifstart] at hCnt
    · omega

end -- public section

/-! ## 3. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fRunEraseSeq_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fRunEraseSeq_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fPostCryptoCheck_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fPostCryptoCheck_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.p2_memLoadPk32_of_fState'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p2_memLoadPk32_of_fState

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
