/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0VerifyRawTail
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0RxFrame
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Certified Avoidance for `Sha512::finalize`, `verify_raw`, `VERIFY_PH`, and `VERIFY_ST`
(`FiveCoreBoot0VerifyAvoid`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) proving `Boot0StepsAvoids isCryptoPcB` and
`Boot0NoBioMmio` for all four concrete crypto calls in the real `v0.10.0` `bao1x-boot0.img` trace:
1. `sha512_finalize_avoid` (`0x6000_6d02 → 0x6000_6cc8`, `861` steps),
2. `verify_raw_avoid` (`0x6001_2cfe → ret`, both `PH` and `ST`, composing Seg A +
   `verify_raw_tail_avoid`),
3. `fiveCore_verify_ph_avoid` (`0x6000_6c72 → 0x6000_b66a`, all 4 `validate_image` key slots),
4. `fiveCore_verify_st_avoid` (`0x6001_3816 → 0x6000_b5c4`, `boot0` FIDO2 self-check).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Shared `RxState` / `COMBOHASH` / Memory Helpers -/

@[expose] public section

/-- `COMBOHASH` SFR finish-register liveness: `COMBOHASH_SFR_FR` (`0x4002_b00c`) reads `1`. -/
def VaChReady (env : MmioEnv 32) : Prop :=
  ∀ t : Nat, env.mmioRead t 0x4002_b00c#32 32 = 1#32

/-- Pure MMIO oracle for `rxRunDirect` inside `COMBOHASH` SHA-512 operations. -/
def vaChMmio : Nat → BitVec 32 → Nat → Option (BitVec 32)
  | _, addr, 32 => if addr == 0x4002_b00c#32 then some 1#32 else none
  | _, _, _ => none

/-- `VaChReady` is preserved across any `EnvNonDigestEq` causal digest patch. -/
theorem vaChReady_of_nonDigestEq {e1 e2 : MmioEnv 32}
    (hEq : EnvNonDigestEq e1 e2) (hR : VaChReady e2) : VaChReady e1 := fun t => by
  rw [hEq.2 t 0x4002_b00c#32 32 (by decide)]; exact hR t

/-- The 7 concrete live header words (`j ∈ [0..6]`, bytes `0..27`) of a `Sha512` hasher after `924`
bytes (`7` full 128-byte blocks + `28`-byte tail; completely independent of Rust `#[repr(Rust)]`
padding bytes `28..31` and `161..167`!). -/
def vaSha512Hdr924 : List (Nat × BitVec 32) :=
  [(0, 0x4002_0600#32), (1, 0x10#32), (2, 0x7#32), (3, 0#32), (4, 0#32),
   (5, 0#32), (6, 0x4002_b000#32)]

end -- @[expose] public section

private def vaWordsHi (entries : List (Nat × BitVec 32)) : RxSram :=
  entries.foldl (fun (t : RxSram) (p : Nat × BitVec 32) => t.set 6 p.1 (some p.2)) (.leaf none)

private theorem va_chEnv_agrees {env : MmioEnv 32} (hR : VaChReady env) (t0 : Nat) :
    RxEnvAgrees t0 env vaChMmio := by
  intro dt addr w v h
  match w, h with
  | 32, h =>
    by_cases hA : addr = 0x4002_b00c#32
    · subst hA; simp only [vaChMmio, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hR (t0 + dt)
    · have hF : (addr == 0x4002_b00c#32) = false := beq_false_of_ne hA
      simp only [vaChMmio, hF, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h
  | 10, h | 11, h | 12, h | 13, h | 14, h | 15, h | 16, h | 17, h | 18, h | 19, h
  | 20, h | 21, h | 22, h | 23, h | 24, h | 25, h | 26, h | 27, h | 28, h | 29, h
  | 30, h | 31, h | n + 33, h => cases h

private theorem va_sram_empty (d : Nat) (base : BitVec 32) (dmem : Mem 32) :
    RxSramAgrees d base (.leaf none) dmem := by
  intro wIdx w _ h; rw [vc_tree4_get_leaf] at h; cases h

private theorem va_sram_set_agrees {d : Nat} {base : BitVec 32} {t : RxSram} {dmem : Mem 32}
    (hA : RxSramAgrees d base t dmem) (idx : Nat) (v : BitVec 32) (hIdx : idx < 4 ^ d)
    (hLoad : Mem.loadInt dmem (base + BitVec.ofNat 32 (4 * idx)) 4 = some (v.toNat : Int)) :
    RxSramAgrees d base (t.set d idx (some v)) dmem := by
  intro wIdx w hw hGet
  by_cases he : wIdx = idx
  · subst he; rw [Tree4.get_set_same] at hGet
    have hv := Option.some.inj hGet; subst hv; exact hLoad
  · rw [Tree4.get_set_ne d t idx wIdx (some v) hIdx hw (Ne.symm he)] at hGet
    exact hA wIdx w hw hGet

private theorem va_sramAgrees_of_entries (dmem : Mem 32) (entries : List (Nat × BitVec 32))
    (hAll : ∀ p ∈ entries, p.1 < 4096 ∧
      Mem.loadInt dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * p.1)) 4 = some (p.2.toNat : Int)) :
    RxSramAgrees 6 RX_SRAM_HI_BASE (vaWordsHi entries) dmem := by
  unfold vaWordsHi
  have hGo : ∀ (l : List (Nat × BitVec 32)) (acc : RxSram),
      RxSramAgrees 6 RX_SRAM_HI_BASE acc dmem →
      (∀ p ∈ l, p.1 < 4096 ∧
        Mem.loadInt dmem (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * p.1)) 4 =
          some (p.2.toNat : Int)) →
      RxSramAgrees 6 RX_SRAM_HI_BASE
        (l.foldl (fun (t : RxSram) (p : Nat × BitVec 32) => t.set 6 p.1 (some p.2)) acc) dmem := by
    intro l; induction l with
    | nil => intro acc hAcc _; exact hAcc
    | cons hd tl ih =>
      intro acc hAcc hL
      have hHd := hL hd (by simp)
      exact ih _ (va_sram_set_agrees hAcc hd.1 hd.2 hHd.1 hHd.2)
        (fun p hp => hL p (by simp [hp]))
  exact hGo entries (.leaf none) (va_sram_empty 6 _ dmem) hAll

public theorem va_loadWord_of_bytes {d1 d2 : Mem 32} {a1 a2 : BitVec 32}
    (hB : ∀ j < 4, d1.get? (a1 + BitVec.ofNat 32 j) = d2.get? (a2 + BitVec.ofNat 32 j)) :
    Mem.loadInt d1 a1 4 = Mem.loadInt d2 a2 4 := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 1; apply congrArg (List.mapM id); apply List.map_congr_left
  intro j hj; rw [List.mem_range] at hj; exact hB j hj

private theorem va_loadByte_of_get? {dmem : Mem 32} {a : BitVec 32} {b : UInt8}
    (h : dmem.get? a = some b) : Mem.loadInt dmem a 1 = some (b.toNat : Int) := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, h,
    List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.map_some]
  congr 1; unfold Int.ofBytes; simp

private theorem va_rx_frame_chain (env : MmioEnv 32) {x : BitVec 32}
    {lo hi pLo pHi : Nat} {untr : List Reg}
    {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {msg : List UInt8} {n : Nat} {s s' : RxState} {acc' : RxMmioSummary} {st : MmioState 32}
    (hLo : 0x6100_0000 ≤ lo) (hHi : hi < 2 ^ 32)
    (hEnv : RxEnvAgrees st.tick env mmioVal)
    (hDig : EnvDigestFrom st.tick env msg)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches st.tick s st)
    (hRun : rxRunDirectFrame x mmioVal isCryptoPcB lo hi pLo pHi untr n s ⟨0, 0, false, false⟩ =
      some (s', acc')) :
    ∃ st' pfx, Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧ RxStateMatches st.tick s' st' ∧
      (∀ a : BitVec 32, (a.toNat < lo ∨ hi ≤ a.toNat ∨ (pLo ≤ a.toNat ∧ a.toNat < pHi)) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      (∀ r ∈ untr, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧
      countOpt2Ifstart pfx = acc'.opt2Cnt ∧ countDigestReads pfx = acc'.digCnt ∧
      CombohashReadsMatch pfx msg ∧
      (acc'.sawDig0 = true →
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32)
          (CombohashDriver.bytesU32LEAt (sha512 msg) 0) 32 ∈ pfx) ∧
      (acc'.sawDig56 = true →
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
          (CombohashDriver.bytesU32LEAt (sha512 msg) 56) 32 ∈ pfx) := by
  obtain ⟨st', pfx, hB, hInv', hNs, hNoBio, _, hM', hMem, hReg, hLog, hO, hD, hMatch, h0, h56⟩ :=
    rxRunDirectFrame_sound env hLo hHi n hEnv hDig hInv hM hRun
  exact ⟨st', pfx, hB, hInv', hNs, hNoBio, hM', hMem, hReg, hLog,
    by simpa using hO.symm, by simpa using hD.symm, hMatch,
    fun h => by rcases h0 h with hF | hIn; cases hF; exact hIn,
    fun h => by rcases h56 h with hF | hIn; cases hF; exact hIn⟩

private theorem va_out_sub {a lo hi lo' hi' : Nat} (h : a < lo ∨ hi ≤ a)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : a < lo' ∨ hi' ≤ a :=
  h.imp (fun hlt => Nat.lt_of_lt_of_le hlt h1) (Nat.le_trans h2)

private theorem va_out_not_in {a lo hi : Nat} (h : ¬(lo ≤ a ∧ a ≤ hi)) : a < lo ∨ hi < a :=
  match Nat.lt_or_ge a lo with
  | Or.inl hlt => Or.inl hlt
  | Or.inr hge => Or.inr (Nat.lt_of_not_ge fun hle => h ⟨hge, hle⟩)

private theorem va_ne_of_out {a b lo hi : Nat} (hOut : a < lo ∨ hi < a)
    (h1 : lo ≤ b) (h2 : b ≤ hi) : b ≠ a := fun hEq => by
  subst hEq
  rcases hOut with h | h
  · exact Nat.not_lt.mpr h1 h
  · exact Nat.not_lt.mpr h2 h

private theorem va_ne_lt_or_gt {a b : Nat} (h : a ≠ b) : a < b ∨ b + 1 ≤ a :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => Or.inl hlt
  | Or.inr hge => Or.inr (Nat.lt_of_le_of_ne hge (Ne.symm h))

private theorem va_bv32_add2 {base : BitVec 32} {bVal o1 o2 : Nat}
    (hB : base.toNat = bVal) (hNw : bVal + o1 + o2 < 2 ^ 32) :
    (base + BitVec.ofNat 32 o1 + BitVec.ofNat 32 o2).toNat = bVal + o1 + o2 := by
  have h1 : (base + BitVec.ofNat 32 o1).toNat = bVal + o1 := by
    rw [vc_bv32_add_ofNat (hB ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ o2) hNw), hB]
  rw [vc_bv32_add_ofNat (h1 ▸ hNw), h1]

private theorem va_out_mid {a lo mid1 mid2 hi o1 o2 : Nat}
    (h : a < lo ∨ (mid1 ≤ a ∧ a < mid2) ∨ hi ≤ a)
    (h1 : lo ≤ o1) (h2 : o2 ≤ mid1 ∨ mid2 ≤ o1) (h3 : o2 ≤ hi) : a < o1 ∨ o2 ≤ a := by
  rcases h with h | ⟨hlo, hhi⟩ | h
  · exact Or.inl (Nat.lt_of_lt_of_le h h1)
  · rcases h2 with h2 | h2
    · exact Or.inr (Nat.le_trans h2 hlo)
    · exact Or.inl (Nat.lt_of_lt_of_le hhi h2)
  · exact Or.inr (Nat.le_trans h3 h)

private theorem va_enum_range (lo n x : Nat) (h1 : lo ≤ x) (h2 : x ≤ lo + n) :
    ∃ k ≤ n, x = lo + k :=
  ⟨x - lo, Nat.sub_le_of_le_add (Nat.add_comm _ _ ▸ h2), (Nat.add_sub_of_le h1).symm⟩

private noncomputable def vaAddrNoSeed (addr : BitVec 32) : Bool :=
  !(0x6002_0500 ≤ addr.toNat && addr.toNat < 0x6002_0504)

private noncomputable def vaReadNoSeed (addr : BitVec 32) : MemWidth → Bool
  | .W8 => vaAddrNoSeed addr
  | .W16 => vaAddrNoSeed addr && vaAddrNoSeed (addr + 1#32)
  | .W32 => vaAddrNoSeed addr && vaAddrNoSeed (addr + 1#32) &&
            vaAddrNoSeed (addr + 2#32) && vaAddrNoSeed (addr + 3#32)
  | .W64 => true

private noncomputable def vaOpNoSeed (s : RxState) : Operation → Bool
  | .LB _ ⟨b, .int64 imm⟩ | .LBU _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | some base => vaReadNoSeed (base + imm.toBitVec.setWidth 32) .W8
    | none => true
  | .LH _ ⟨b, .int64 imm⟩ | .LHU _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | some base => vaReadNoSeed (base + imm.toBitVec.setWidth 32) .W16
    | none => true
  | .LW _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | some base => vaReadNoSeed (base + imm.toBitVec.setWidth 32) .W32
    | none => true
  | _ => true

private noncomputable def vaStepNoSeed (s : RxState) : Bool :=
  match boot0FetchDecodeFast s.pc with
  | none => true
  | some (_, ⟨op⟩) => vaOpNoSeed s op

private noncomputable def vaRxRunFrameNoSeed
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (lo hi pLo pHi : Nat) (untr : List Reg) :
    Nat → RxState → RxMmioSummary → Option (RxState × RxMmioSummary)
  | 0, s, acc => some (s, acc)
  | n + 1, s, acc =>
    if !vaStepNoSeed s then none
    else match rxStepFrame lo hi pLo pHi untr s, rxStepDirect 0#32 mmioVal avoidB s with
      | some d, some s1 =>
        vaRxRunFrameNoSeed mmioVal avoidB lo hi pLo pHi untr n s1
          ⟨acc.opt2Cnt + d.opt2Cnt, acc.digCnt + d.digCnt,
           acc.sawDig0 || d.sawDig0, acc.sawDig56 || d.sawDig56⟩
      | _, _ => none

private theorem vaAddrNoSeed_eq (seed addr : BitVec 32) (h : vaAddrNoSeed addr = true) :
    rxReadRoByte seed addr = rxReadRoByte 0#32 addr := by
  unfold vaAddrNoSeed at h; simp only [Bool.not_eq_true'] at h
  unfold rxReadRoByte rxReadRoByteGen; dsimp only
  split
  · rfl
  · split
    · rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem vaReadNoSeed_eq (seed addr : BitVec 32) (mw : MemWidth)
    (h : vaReadNoSeed addr mw = true) : rxReadRo seed addr mw = rxReadRo 0#32 addr mw := by
  cases mw with
  | W8 => unfold rxReadRo; rw [vaAddrNoSeed_eq seed addr h]
  | W16 =>
    simp only [vaReadNoSeed, Bool.and_eq_true] at h
    unfold rxReadRo; rw [vaAddrNoSeed_eq seed addr h.1, vaAddrNoSeed_eq seed _ h.2]
  | W32 =>
    simp only [vaReadNoSeed, Bool.and_eq_true] at h
    unfold rxReadRo
    rw [vaAddrNoSeed_eq seed addr h.1.1.1, vaAddrNoSeed_eq seed _ h.1.1.2,
        vaAddrNoSeed_eq seed _ h.1.2, vaAddrNoSeed_eq seed _ h.2]
  | W64 => rfl

private theorem vaDoLoadNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (nextPc : BitVec 32) (s : RxState) (rd b : Reg) (imm : Int64) (mw : MemWidth) (sg : Bool)
    (h : (match s.regs.get b with
      | some base => vaReadNoSeed (base + imm.toBitVec.setWidth 32) mw
      | none => true) = true) :
    (match s.regs.get b with
      | none => none
      | some base =>
        let addr := base + imm.toBitVec.setWidth 32
        if !isAligned mw addr then none
        else if realUnmappedAddrB addr then
          if !isBioM0AddrB addr then
            let rv := (mmioVal s.dt addr mw.bits).map (fun v =>
              let mask := if mw == MemWidth.W8 then v &&& 0xFF#32
                          else if mw == MemWidth.W16 then v &&& 0xFFFF#32 else v
              rxSextVal mw sg mask)
            some { s with pc := nextPc, dt := s.dt + 1, regs := s.regs.set rd rv }
          else none
        else match rxReadRo seed addr mw with
          | some v =>
              some { s with pc := nextPc, dt := s.dt + 1,
                            regs := s.regs.set rd (some (rxSextVal mw sg v)) }
          | none =>
            match rxSramLoad s.sramLo s.sramHi addr mw with
            | some ov =>
                some { s with pc := nextPc, dt := s.dt + 1,
                              regs := s.regs.set rd (ov.map (rxSextVal mw sg)) }
            | none => none) =
    (match s.regs.get b with
      | none => none
      | some base =>
        let addr := base + imm.toBitVec.setWidth 32
        if !isAligned mw addr then none
        else if realUnmappedAddrB addr then
          if !isBioM0AddrB addr then
            let rv := (mmioVal s.dt addr mw.bits).map (fun v =>
              let mask := if mw == MemWidth.W8 then v &&& 0xFF#32
                          else if mw == MemWidth.W16 then v &&& 0xFFFF#32 else v
              rxSextVal mw sg mask)
            some { s with pc := nextPc, dt := s.dt + 1, regs := s.regs.set rd rv }
          else none
        else match rxReadRo 0#32 addr mw with
          | some v =>
              some { s with pc := nextPc, dt := s.dt + 1,
                            regs := s.regs.set rd (some (rxSextVal mw sg v)) }
          | none =>
            match rxSramLoad s.sramLo s.sramHi addr mw with
            | some ov =>
                some { s with pc := nextPc, dt := s.dt + 1,
                              regs := s.regs.set rd (ov.map (rxSextVal mw sg)) }
            | none => none) := by
  cases hR : s.regs.get b with
  | none => rfl
  | some base =>
    rw [hR] at h; dsimp only
    split
    · rfl
    · split
      · rfl
      · rw [vaReadNoSeed_eq seed _ mw h]

private theorem vaExecMemNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (nextPc : BitVec 32) (op : Operation) (s : RxState) (h : vaOpNoSeed s op = true) :
    rxExecMem seed mmioVal nextPc op s = rxExecMem 0#32 mmioVal nextPc op s := by
  unfold rxExecMem; dsimp only
  split
  · exact vaDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W8 true h
  · exact vaDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W16 true h
  · exact vaDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W32 false h
  · exact vaDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W8 false h
  · exact vaDoLoadNoSeed_eq seed mmioVal nextPc s _ _ _ .W16 false h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem vaFastExecMemNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (nextPc : BitVec 32) (op : Operation) (s : RxState) (h : vaOpNoSeed s op = true) :
    rxFastExecMem seed mmioVal nextPc op s = rxFastExecMem 0#32 mmioVal nextPc op s := by
  unfold rxFastExecMem; dsimp only
  split
  · cases s.regs.get _ with
    | none => rfl
    | some _ =>
      dsimp only; split
      · rfl
      · exact vaExecMemNoSeed_eq seed mmioVal nextPc _ s h
  · cases s.regs.get _ with
    | none => rfl
    | some _ =>
      dsimp only; split
      · rfl
      · exact vaExecMemNoSeed_eq seed mmioVal nextPc _ s h
  · exact vaExecMemNoSeed_eq seed mmioVal nextPc op s h

private theorem vaStepNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (s : RxState) (h : vaStepNoSeed s = true) :
    rxStepDirect seed mmioVal avoidB s = rxStepDirect 0#32 mmioVal avoidB s := by
  unfold rxStepDirect; dsimp only; split
  · rfl
  · cases hF : boot0FetchDecodeFast s.pc with
    | none => rfl
    | some p =>
      rcases p with ⟨sz, ⟨op⟩⟩
      dsimp only [vaStepNoSeed] at h; rw [hF] at h; dsimp only at h ⊢
      split
      · exact vaFastExecMemNoSeed_eq seed mmioVal _ _ s h
      · exact vaFastExecMemNoSeed_eq seed mmioVal _ _ s h
      · unfold rxExecOp; dsimp only
        cases rxExecAluI (s.pc + BitVec.ofNat 32 sz) op s with
        | some _ => rfl
        | none =>
          cases rxExecAluR (s.pc + BitVec.ofNat 32 sz) op s with
          | some _ => rfl
          | none =>
            cases rxExecCtrl (s.pc + BitVec.ofNat 32 sz) op s with
            | some _ => rfl
            | none => exact vaExecMemNoSeed_eq seed mmioVal _ op s h

private theorem vaRxRunFrameNoSeed_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (lo hi pLo pHi : Nat) (untr : List Reg) :
    ∀ n s acc res, vaRxRunFrameNoSeed mmioVal avoidB lo hi pLo pHi untr n s acc = some res →
      rxRunDirectFrame seed mmioVal avoidB lo hi pLo pHi untr n s acc = some res
  | 0, _, _, _, h => h
  | n + 1, s, acc, res, h => by
    unfold vaRxRunFrameNoSeed at h
    cases hNs : vaStepNoSeed s with
    | false => simp [hNs] at h
    | true =>
      simp only [hNs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      unfold rxRunDirectFrame; rw [vaStepNoSeed_eq seed mmioVal avoidB s hNs]
      cases hF : rxStepFrame lo hi pLo pHi untr s <;> rw [hF] at h
      · cases h
      · cases hS : rxStepDirect 0#32 mmioVal avoidB s <;> rw [hS] at h
        · cases h
        · exact vaRxRunFrameNoSeed_eq seed mmioVal avoidB lo hi pLo pHi untr n _ _ res h

private theorem vaRxRunFrameNoSeed_map (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (lo hi pLo pHi : Nat) (untr : List Reg)
    (n : Nat) (s : RxState) (acc : RxMmioSummary) (P : RxState × RxMmioSummary → Bool)
    (h : (vaRxRunFrameNoSeed mmioVal avoidB lo hi pLo pHi untr n s acc).map P = some true) :
    (rxRunDirectFrame seed mmioVal avoidB lo hi pLo pHi untr n s acc).map P = some true := by
  cases hr : vaRxRunFrameNoSeed mmioVal avoidB lo hi pLo pHi untr n s acc with
  | none => rw [hr] at h; cases h
  | some res => rw [vaRxRunFrameNoSeed_eq seed mmioVal avoidB lo hi pLo pHi untr n s acc res hr]
                rw [hr] at h; exact h

private def vaSha512Pfx924 : List UInt8 :=
  let u32LE (w : BitVec 32) : List UInt8 :=
    [ UInt8.ofBitVec (w.setWidth 8), UInt8.ofBitVec ((w >>> 8).setWidth 8),
      UInt8.ofBitVec ((w >>> 16).setWidth 8), UInt8.ofBitVec ((w >>> 24).setWidth 8) ]
  let u128LE (n : Nat) : List UInt8 :=
    (List.range 16).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)
  u32LE (HW_SEG_LKEY_MEM + 0x600#32) ++ u32LE 16#32 ++ u128LE 7 ++
  u32LE HW_COMBOHASH_BASE ++ List.replicate 4 0

private def vaSha512Sfx924 : List UInt8 := [UInt8.ofNat 28] ++ List.replicate 7 0

/-- Every `924`-byte `Sha512` hasher matching the `157` live bytes (`i < 28 ∨ (32 ≤ i ∧ i ≤ 160)`)
of `sha512HasherStateBytes msg` matches the 7 live header words `vaSha512Hdr924` at `base + 4*j`
(`j ∈ [0..6]`) AND `dmem.get? (base + 160#32) = some 28` (independent of Rust ABI padding bytes
`28..31` and `161..167`!). -/
public theorem va_sha512_hdr924_of_live_bytes {dmem : Mem 32} {base : BitVec 32}
    {msg : List UInt8} (hLen : msg.length = 924)
    (hMem : ∀ (i : Nat), i < 168 → (i < 28 ∨ (32 ≤ i ∧ i ≤ 160)) →
      dmem.get? (base + BitVec.ofNat 32 i) = some ((sha512HasherStateBytes msg).getD i 0)) :
    (∀ p ∈ vaSha512Hdr924,
      Mem.loadInt dmem (base + BitVec.ofNat 32 (4 * p.1)) 4 = some (p.2.toNat : Int)) ∧
    dmem.get? (base + 160#32) = some 28 := by
  have hPfxLen : vaSha512Pfx924.length = 32 := by decide
  have hSfxLen : vaSha512Sfx924.length = 8 := by decide
  have hDecomp : sha512HasherStateBytes msg =
      vaSha512Pfx924 ++ (msg.drop 896 ++ List.replicate 100 0) ++ vaSha512Sfx924 := by
    unfold sha512HasherStateBytes vaSha512Pfx924 vaSha512Sfx924
    simp only [hLen, List.append_assoc]
  have hMidLen : (msg.drop 896 ++ List.replicate 100 0).length = 128 := by
    rw [List.length_append, List.length_drop, hLen, List.length_replicate]
  have hTotLen : (sha512HasherStateBytes msg).length = 168 := by
    rw [hDecomp, List.length_append, List.length_append, hPfxLen, hMidLen, hSfxLen]
  have hByteAt : ∀ (k : Nat), k < 28 →
      dmem.get? (base + BitVec.ofNat 32 k) = some (vaSha512Pfx924.getD k 0) := by
    intro k hk
    have hK168 : k < 168 := Nat.lt_trans hk (by decide)
    have hGet := hMem k hK168 (Or.inl hk)
    have hK : k < (sha512HasherStateBytes msg).length := hTotLen.symm ▸ hK168
    have hGetOpt : (vaSha512Pfx924 ++ (msg.drop 896 ++ List.replicate 100 0) ++
      vaSha512Sfx924)[k]? =
        some ((sha512HasherStateBytes msg).getD k 0) := by
      rw [← hDecomp, List.getElem?_eq_getElem hK]; simp [List.getD, List.getElem?_eq_getElem hK]
    have hPfxK : k < vaSha512Pfx924.length := by rw [hPfxLen]; exact Nat.lt_trans hk (by decide)
    rw [List.getElem?_append_left (by rw [List.length_append, hPfxLen, hMidLen]
                                      exact Nat.lt_trans hk (by decide)),
        List.getElem?_append_left hPfxK] at hGetOpt
    have hP : vaSha512Pfx924[k]? = some (vaSha512Pfx924.getD k 0) := by
      simp [List.getD, List.getElem?_eq_getElem hPfxK]
    rw [hP] at hGetOpt; rw [hGet, ← Option.some.inj hGetOpt]
  have hByte160 : dmem.get? (base + 160#32) = some 28 := by
    have hGet := hMem 160 (by decide) (Or.inr ⟨by decide, by decide⟩)
    have hK : 160 < (sha512HasherStateBytes msg).length := hTotLen.symm ▸ (by decide)
    have hGetOpt : (vaSha512Pfx924 ++ (msg.drop 896 ++ List.replicate 100 0) ++
      vaSha512Sfx924)[160]? =
        some ((sha512HasherStateBytes msg).getD 160 0) := by
      rw [← hDecomp, List.getElem?_eq_getElem hK]; simp [List.getD, List.getElem?_eq_getElem hK]
    rw [List.getElem?_append_right (by rw [List.length_append, hPfxLen, hMidLen]; decide),
        List.length_append, hPfxLen, hMidLen] at hGetOpt
    have hS : vaSha512Sfx924[160 - (32 + 128)]? = some 28 := rfl
    rw [hS] at hGetOpt; rw [show (160#32 : BitVec 32) = BitVec.ofNat 32 160 from rfl,
      hGet, ← Option.some.inj hGetOpt]
  have hRefPfx : ∀ p ∈ vaSha512Hdr924,
      Int.ofBytes [vaSha512Pfx924.getD (4 * p.1) 0, vaSha512Pfx924.getD (4 * p.1 + 1) 0,
                   vaSha512Pfx924.getD (4 * p.1 + 2) 0, vaSha512Pfx924.getD (4 * p.1 + 3) 0] =
        (p.2.toNat : Int) := by decide +kernel
  refine ⟨fun p hp => ?_, hByte160⟩
  have hLo : p.1 < 7 := by
    simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hAdd : ∀ i : Nat, base + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 i =
      base + BitVec.ofNat 32 (4 * p.1 + i) := fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  have hb : ∀ i < 4, dmem.get? (base + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 i) =
      some (vaSha512Pfx924.getD (4 * p.1 + i) 0) := fun i hi => by
    rw [hAdd]
    exact hByteAt (4 * p.1 + i)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hLo)) 4))
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
    hb 3 (by decide), List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]
  congr 1; exact hRefPfx p hp

/-! ## 2. `Sha512::finalize` Avoidance (`0x6000_6d02 → 0x6000_6cc8`, `912` steps, 924B payload) -/

private def vaFinCfg : AvCfg :=
  { stkBytes := 240, argSize := fun _ => 0, argWritable := fun _ => false,
    argAlign4 := fun _ => false }

private def vaFinCalSlots : List (Nat × Reg) :=
  [(58, .s0), (57, .s1), (56, .s2), (55, .s3), (54, .s4),
   (53, .s5), (52, .s6), (51, .s7), (50, .s8), (49, .s9)]

private def vaFinProInit : AvState :=
  ⟨0x6000_6d02#32, false,
   avRegsInit 240 (.lit 0x611f_f334#32) (.lit 0x611f_f374#32) .unk, .leaf .unk⟩

private def vaFinEpiStk : AvStk :=
  vaFinCalSlots.foldl (fun (t : AvStk) (p : Nat × Reg) => t.set 6 p.1 (.symCal p.2))
    ((Tree4.leaf AvVal.unk).set 6 59 .symRa)

private def vaFinEpiInit : AvState :=
  let r0 := (avRegsInit 0 .unk .unk .unk).set .ra .unk
  let r1 := vaFinCalSlots.foldl (fun (r : AvRegs) (p : Nat × Reg) => r.set p.2 .unk) r0
  ⟨0x6000_6f5c#32, false, (r1.set .s10 (.symCal .s10)).set .s11 (.symCal .s11), vaFinEpiStk⟩

private def vaFinBody1Init : RxState :=
  let r := ((RxRegs.empty.set .sp (some 0x611f_f1fc#32))
    |>.set .a0 (some 0x611f_f334#32)) |>.set .a1 (some 0x611f_f374#32)
  ⟨0x6000_6d1a#32, 0, r, .leaf none, .leaf none⟩

private def vaFinBody2Words : List (Nat × BitVec 32) :=
  let baseIdx := (0x611f_f374 - 0x611f_c000) / 4
  vaSha512Hdr924.map fun (j, v) => (baseIdx + j, v)

private def vaFinBody2Init : RxState :=
  let r := ((((RxRegs.empty.set .sp (some 0x611f_f1fc#32))
    |>.set .s2 (some 0x611f_f334#32)) |>.set .s3 (some 0x611f_f394#32))
    |>.set .s5 (some 28#32)) |>.set .s8 (some 0x611f_f374#32)
  ⟨0x6000_6d36#32, 0, r, .leaf none, vaWordsHi vaFinBody2Words⟩

private theorem vaFinBody1_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 0x611f_f41c 0x611f_f2c0 0x611f_f41c
        [.s10, .s11] 74 vaFinBody1Init ⟨0, 0, false, false⟩).map (fun p =>
      (p.1.pc == 0x6000_6d32#32) && (p.1.regs.get .sp == some 0x611f_f1fc#32) &&
      (p.1.regs.get .s2 == some 0x611f_f334#32) && (p.1.regs.get .s3 == some 0x611f_f394#32) &&
      (p.1.regs.get .s8 == some 0x611f_f374#32) && (p.2 == ⟨0, 0, false, false⟩)) =
    some true :=
  vaRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem vaFinBody2_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 0x611f_f41c 0x611f_f2c0 0x611f_f2ec
        [.s10, .s11] 812 vaFinBody2Init ⟨0, 0, false, false⟩).map (fun p =>
      (p.1.pc == 0x6000_6f5c#32) && (p.1.regs.get .sp == some 0x611f_f1fc#32) &&
      (p.2 == ⟨0, 16, true, true⟩)) =
    some true :=
  vaRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem va_fin_stk_out {idx : Nat} (hLt : idx < 4096) (hOut : idx < 49 ∨ 59 < idx) :
    vaFinEpiStk.get 6 idx = .unk := by
  unfold vaFinEpiStk
  have hStep : ∀ (l : List (Nat × Reg)) (t : AvStk),
      (∀ p ∈ l, 49 ≤ p.1 ∧ p.1 ≤ 58) → t.get 6 idx = .unk →
      (l.foldl (fun t (p : Nat × Reg) => t.set 6 p.1 (.symCal p.2)) t).get 6 idx = .unk := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons hd tl ih =>
      intro t hB hT
      have hHd := hB hd (by simp)
      apply ih _ (fun p hp => hB p (by simp [hp]))
      rw [Tree4.get_set_ne 6 t hd.1 idx (.symCal hd.2)
          (Nat.lt_of_le_of_lt hHd.2 (by decide)) hLt
          (va_ne_of_out hOut hHd.1 (Nat.le_trans hHd.2 (by decide)))]
      exact hT
  apply hStep vaFinCalSlots _ (by decide)
  rw [Tree4.get_set_ne 6 (Tree4.leaf AvVal.unk) 59 idx .symRa (by decide) hLt
      (va_ne_of_out hOut (by decide) (Nat.le_refl 59))]
  exact vc_tree4_get_leaf AvVal.unk 6 idx

public theorem sha512_finalize_avoid (env : MmioEnv 32) {x : BitVec 32} (payload : List UInt8)
    (st : MmioState 32) (hCh : VaChReady env) (hDig : EnvDigestFrom st.tick env payload)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_6d02#32)
    (hSp : st.mach.data.regs.get .sp = 0x611f_f2ec#32)
    (hRa : st.mach.data.regs.get .ra = 0x6000_6cc8#32)
    (hA0 : st.mach.data.regs.get .a0 = 0x611f_f334#32)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f374#32)
    (hHdr : ∀ p ∈ vaSha512Hdr924,
      Mem.loadInt st.mach.data.dmem (0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int))
    (hPos : st.mach.data.dmem.get? (0x611f_f374#32 + 160#32) = some 28) :
    ∃ n st' pfx, Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      Boot0NoBioMmio st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6000_6cc8#32 ∧ st'.mach.data.regs.get .sp = 0x611f_f2ec#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f41c ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧
      countOpt2Ifstart pfx = 0 ∧ countDigestReads pfx = 16 ∧
      CombohashReadsMatch pfx payload ∧
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
        (CombohashDriver.bytesU32LEAt (sha512 payload) 56) 32 ∈ pfx := by
  let e : AvEnv :=
    { spBase := 0x611f_f1fc#32, stkBytes := 240, ra := 0x6000_6cc8#32, rf0 := st.mach.data.regs
    , argBase := fun _ => 0#32, argSize := fun _ => 0
    , argWritable := fun _ => false, argAlign4 := fun _ => false }
  have hE : AvEnvValid e :=
    ⟨by change (0x611f_f1fc#32 : BitVec 32).toNat % 4 = 0; decide,
     by change 240 % 4 = 0; decide, by change 240 ≤ 16384; decide,
     ⟨by change SRAM_BASE.toNat ≤ 0x611f_f1fc; decide,
      by change 0x611f_f1fc + 240 ≤ SRAM_TOP.toNat; decide⟩,
     by change (0x6000_6cc8#32 : BitVec 32).toNat % 2 = 0; decide,
     fun _ _ h => by simp [e] at h⟩
  have hM0 : AvStateMatches e vaFinProInit st := by
    have hG : ∀ r : Reg, vaFinProInit.regs.get r = match r with
      | .x0 => .lit 0#32 | .x1 => .symRa | .x2 => .spOff 240
      | .x8 => .symCal .s0 | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3
      | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7
      | .x24 => .symCal .s8 | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11
      | .x10 => .lit 0x611f_f334#32 | .x11 => .lit 0x611f_f374#32 | _ => .unk := by
      intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa
    | x2 => exact ⟨by change 240 ≤ 240; decide, hSp⟩
    | x10 => exact hA0 | x11 => exact hA1
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  -- 1. 12-step prologue (`0x6000_6d02 → 0x6000_6d1a`)
  have hProDec : (avRun vaFinCfg [] isCryptoPcB 12 vaFinProInit).map (fun s =>
      !s.done && (s.pc == 0x6000_6d1a#32) && (s.regs.get .sp == .spOff 0) &&
      (s.regs.get .a0 == .lit 0x611f_f334#32) && (s.regs.get .a1 == .lit 0x611f_f374#32) &&
      (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11) &&
      (s.stk.get 6 59 == .symRa) &&
      (vaFinCalSlots.all fun p => s.stk.get 6 p.1 == .symCal p.2)) = some true := by decide
  cases hPro : avRun vaFinCfg [] isCryptoPcB 12 vaFinProInit with
  | none => rw [hPro] at hProDec; cases hProDec
  | some sP =>
    rw [hPro] at hProDec
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, List.all_eq_true] at hProDec
    rcases hProDec with ⟨⟨⟨⟨⟨⟨⟨⟨hPD, hPPc⟩, hPSp⟩, hPA0⟩, hPA1⟩, hPS10⟩, hPS11⟩, hPRa⟩, hPCal⟩
    obtain ⟨nP, stP, hBP, hLP, hInvP, hNsP, hPresP, hMP⟩ :=
      avRun_sound env hE (fun _ h => by cases h) 12 hInv hM0 hPro
    have hPOut : ∀ a : BitVec 32, (a.toNat < 0x611f_f1fc ∨ 0x611f_f2ec ≤ a.toNat) →
        stP.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hOut =>
      hPresP a hOut (fun _ _ hw => by simp [e] at hw)
    -- 2a. 74-step Body1 (`0x6000_6d1a → 0x6000_6d32`, protecting `[0x611f_f2c0, 0x611f_f41c)`)
    have hMB10 : RxStateMatches stP.tick vaFinBody1Init stP := by
      refine ⟨by have h := hMP.1; rw [hPD, hPPc] at h; exact h, (Nat.add_zero _).symm, ?_,
        va_sram_empty 7 _ _, va_sram_empty 6 _ _⟩
      exact rxRegs_set_agrees_same .a1 _ (rxRegs_set_agrees_same .a0 _
        (rxRegs_set_agrees_same .sp _ (rxRegs_empty_agrees _)
          (by have h := hMP.2.1 .sp; rw [hPSp] at h; exact h.2))
        (by have h := hMP.2.1 .a0; rw [hPA0] at h; exact h))
        (by have h := hMP.2.1 .a1; rw [hPA1] at h; exact h)
    have hTickP : stP.tick = st.tick + nP := boot0Steps_tick_eq hBP.1
    have hDigP : EnvDigestFrom stP.tick env payload := fun t ht j hj =>
      hDig t (Nat.le_trans (Nat.le_add_right _ _) (hTickP ▸ ht)) j hj
    have hB1Dec := vaFinBody1_rfl x
    cases hRB1 : rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 0x611f_f41c
        0x611f_f2c0 0x611f_f41c [.s10, .s11] 74 vaFinBody1Init ⟨0, 0, false, false⟩ with
    | none => rw [hRB1] at hB1Dec; cases hB1Dec
    | some pB1 =>
      rcases pB1 with ⟨sB1, accB1⟩
      rw [hRB1] at hB1Dec
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hB1Dec
      rcases hB1Dec with ⟨⟨⟨⟨⟨hB1Pc, hB1Sp⟩, hB1S2⟩, hB1S3⟩, hB1S8⟩, hB1Acc⟩
      obtain ⟨stB1, pfx1, hBB1, hInvB1, hNsB1, hNbB1, hMB1, hMemB1, hRegB1, hLogB1, hOptB1, hDigB1,
          hMatchB1, _, _⟩ :=
        va_rx_frame_chain env (by decide) (by decide) (va_chEnv_agrees hCh stP.tick)
          hDigP hInvP hMB10 hRB1
      -- 2b. 1-step `0x6000_6d32`: `LBU s5, 160(s8)` (reads ONLY live byte 160, ignoring padding
      -- 161..167!)
      have hdLbu : boot0FetchDecode 0x6000_6d32#32 = some (4, ⟨.LBU .s5 ⟨.s8, .int64 160⟩⟩) :=
        boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
      have hPosB1 : stB1.mach.data.dmem.get? (0x611f_f374#32 + 160#32) = some 28 := by
        rw [hMemB1 _ (Or.inr (Or.inr ⟨by decide, by decide⟩)), hPOut _ (Or.inr (by decide)), hPos]
      have hLoadPos : Mem.loadInt stB1.mach.data.dmem (stB1.mach.data.regs.get .s8 + 160#32) 1 =
          some (28 : Int) := by
        rw [hMB1.2.2.1 .s8 _ hB1S8, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
        simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hPosB1,
          List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, Option.map_some]; rfl
      obtain ⟨stLbu, hStLbu, hLLbu, hPcLbu, hDLbu, hRLbu⟩ :=
        vc_step_lbu env (hB1Pc ▸ hMB1.1) hdLbu hLoadPos
      have hHdrLbu : ∀ p ∈ vaSha512Hdr924,
          Mem.loadInt stLbu.mach.data.dmem (0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
            some (p.2.toNat : Int) := fun p hp => by
        rw [hDLbu, ← hHdr p hp]; apply va_loadWord_of_bytes; intro j hj
        have hP : p.1 < 7 := by
          simp only [vaSha512Hdr924, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hB : (0x611f_f374#32 : BitVec 32).toNat = 0x611f_f374 := by decide
        have hP4 : 4 * p.1 + j < 28 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
            (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hP)) 4)
        have hTo : (0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat =
            0x611f_f374 + 4 * p.1 + j :=
          va_bv32_add2 hB (by
            rw [Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide))
        have hBnd1 : 0x611f_f2ec ≤
            (0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat := by
          rw [hTo]; exact Nat.le_trans (by decide)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have hBnd2 : (0x611f_f374#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat <
            0x611f_f41c := by
          rw [hTo, Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left hP4 _) (by decide)
        rw [hMemB1 _ (Or.inr (Or.inr ⟨Nat.le_trans (by decide) hBnd1, hBnd2⟩)),
            hPOut _ (Or.inr hBnd1)]
      -- 2c. 812-step Body2 (`0x6000_6d36 → 0x6000_6f5c`, protecting `[0x611f_f2c0, 0x611f_f2ec)`)
      have hMB20 : RxStateMatches stLbu.tick vaFinBody2Init stLbu := by
        refine ⟨hPcLbu, (Nat.add_zero _).symm, ?_, va_sram_empty 7 _ _, ?_⟩
        · exact rxRegs_set_agrees_same .s8 _ (rxRegs_set_agrees_same .s5 _
            (rxRegs_set_agrees_same .s3 _ (rxRegs_set_agrees_same .s2 _
              (rxRegs_set_agrees_same .sp _ (rxRegs_empty_agrees _)
                (by rw [hRLbu, regFile_get_set_of_ne _ (by decide)]; exact hMB1.2.2.1 .sp _ hB1Sp))
              (by rw [hRLbu, regFile_get_set_of_ne _ (by decide)]; exact hMB1.2.2.1 .s2 _ hB1S2))
              (by rw [hRLbu, regFile_get_set_of_ne _ (by decide)]; exact hMB1.2.2.1 .s3 _ hB1S3))
            (by rw [hRLbu, regFile_get_set_same _ (by decide)]; rfl))
            (by rw [hRLbu, regFile_get_set_of_ne _ (by decide)]; exact hMB1.2.2.1 .s8 _ hB1S8)
        · apply va_sramAgrees_of_entries; intro p hp
          simp only [vaFinBody2Words, vaSha512Hdr924, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact ⟨by decide,
              by simpa [RX_SRAM_HI_BASE] using hHdrLbu (0, 0x4002_0600#32) (by decide)⟩
          · exact ⟨by decide, by simpa [RX_SRAM_HI_BASE] using hHdrLbu (1, 0x10#32) (by decide)⟩
          · exact ⟨by decide, by simpa [RX_SRAM_HI_BASE] using hHdrLbu (2, 0x7#32) (by decide)⟩
          · exact ⟨by decide, by simpa [RX_SRAM_HI_BASE] using hHdrLbu (3, 0#32) (by decide)⟩
          · exact ⟨by decide, by simpa [RX_SRAM_HI_BASE] using hHdrLbu (4, 0#32) (by decide)⟩
          · exact ⟨by decide, by simpa [RX_SRAM_HI_BASE] using hHdrLbu (5, 0#32) (by decide)⟩
          · exact ⟨by decide,
              by simpa [RX_SRAM_HI_BASE] using hHdrLbu (6, 0x4002_b000#32) (by decide)⟩
      have hBLbuAll :=
        vc_b_tr (vc_b_tr hBP hBB1) (vc_boot0_step_avoids (hB1Pc ▸ hMB1.1) (by decide) hStLbu)
      have hTickLbu : stLbu.tick = st.tick + _ := boot0Steps_tick_eq hBLbuAll.1
      have hDigLbu : EnvDigestFrom stLbu.tick env payload := fun t ht j hj =>
        hDig t (Nat.le_trans (Nat.le_add_right _ _) (hTickLbu ▸ ht)) j hj
      have hB2Dec := vaFinBody2_rfl x
      cases hRB2 : rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 0x611f_f41c
          0x611f_f2c0 0x611f_f2ec [.s10, .s11] 812 vaFinBody2Init ⟨0, 0, false, false⟩ with
      | none => rw [hRB2] at hB2Dec; cases hB2Dec
      | some pB2 =>
        rcases pB2 with ⟨sB, accB⟩
        rw [hRB2] at hB2Dec
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hB2Dec
        rcases hB2Dec with ⟨⟨hBPc, hBSp⟩, hBAcc⟩
        obtain ⟨stB, pfx2, hBB2, hInvB, hNsB2, hNbB2, hMB, hMemB2, hRegB2, hLogB2, hOptB2, hDigB2,
            hMatchB2, _, hSaw56⟩ :=
          va_rx_frame_chain env (by decide) (by decide) (va_chEnv_agrees hCh stLbu.tick)
            hDigLbu (hDLbu.symm ▸ hInvB1) hMB20 hRB2
        have hMemB : ∀ a : BitVec 32,
            (a.toNat < 0x611f_c000 ∨ 0x611f_f41c ≤ a.toNat ∨
              (0x611f_f2c0 ≤ a.toNat ∧ a.toNat < 0x611f_f2ec)) →
            stB.mach.data.dmem.get? a = stP.mach.data.dmem.get? a := fun a hOut => by
          rw [hMemB2 a hOut, hDLbu]
          exact hMemB1 a (by rcases hOut with h | h | ⟨h1, h2⟩
                             · exact Or.inl h
                             · exact Or.inr (Or.inl h)
                             · exact Or.inr (Or.inr ⟨h1, Nat.lt_trans h2 (by decide)⟩))
        -- 3. 13-step epilogue (`0x6000_6f5c → 0x6000_6cc8`)
        have hLoadSaved : ∀ idx : Nat, 49 ≤ idx → idx ≤ 59 →
            Mem.loadInt stB.mach.data.dmem (0x611f_f1fc#32 + BitVec.ofNat 32 (4 * idx)) 4 =
            Mem.loadInt stP.mach.data.dmem (0x611f_f1fc#32 + BitVec.ofNat 32 (4 * idx)) 4 := by
          intro idx hLoI hHiI; apply va_loadWord_of_bytes; intro j hj
          have hB : (0x611f_f1fc#32 : BitVec 32).toNat = 0x611f_f1fc := by decide
          have hI4 : 4 * idx + j < 240 :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
              (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hHiI) 4)
          have hTo : (0x611f_f1fc#32 + BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 j).toNat =
              0x611f_f1fc + 4 * idx + j :=
            va_bv32_add2 hB (by
              rw [Nat.add_assoc]; exact Nat.lt_trans (Nat.add_lt_add_left hI4 _) (by decide))
          have hS1 : 0x611f_f2c0 ≤
              (0x611f_f1fc#32 + BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 j).toNat := by
            rw [hTo]
            exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hLoI) _)
              (Nat.le_add_right _ _)
          have hS2 : (0x611f_f1fc#32 + BitVec.ofNat 32 (4 * idx) + BitVec.ofNat 32 j).toNat <
              0x611f_f2ec := by
            rw [hTo, Nat.add_assoc]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hI4 _) (by decide)
          exact hMemB _ (Or.inr (Or.inr ⟨hS1, hS2⟩))
        have hME0 : AvStateMatches e vaFinEpiInit stB := by
          have hG : ∀ r : Reg, vaFinEpiInit.regs.get r = match r with
            | .x0 => .lit 0#32 | .x2 => .spOff 0
            | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
          refine ⟨by rw [hMB.1, hBPc]; rfl, fun r => ?_, fun idx hIdx hNe => ?_⟩
          · rw [hG r]; cases r with
            | x0 => exact regFile_get_x0 _
            | x2 => exact ⟨by change 0 ≤ 240; decide, hMB.2.2.1 .sp _ hBSp⟩
            | x26 =>
              have h2 := hRegB2 .s10 (by simp)
              have h1 := hRegB1 .s10 (by simp)
              have h0 := hMP.2.1 .s10; rw [hPS10] at h0
              change stB.mach.data.regs.get .s10 = e.rf0.get .s10
              rw [h2, hRLbu, regFile_get_set_of_ne _ (by decide), h1, h0]
            | x27 =>
              have h2 := hRegB2 .s11 (by simp)
              have h1 := hRegB1 .s11 (by simp)
              have h0 := hMP.2.1 .s11; rw [hPS11] at h0
              change stB.mach.data.regs.get .s11 = e.rf0.get .s11
              rw [h2, hRLbu, regFile_get_set_of_ne _ (by decide), h1, h0]
            | _ => trivial
          · dsimp only [e] at hIdx
            by_cases hIn : 49 ≤ idx ∧ idx ≤ 59
            · obtain ⟨k, hk, hEqI⟩ := va_enum_range 49 10 idx hIn.1 hIn.2
              have hS : ∀ (i : Nat) (v : AvVal), i ≤ 59 → 49 ≤ i → sP.stk.get 6 i = v →
                  v ≠ .unk → vaFinEpiInit.stk.get 6 i = v →
                  ∃ w : BitVec 32,
                    Mem.loadInt stB.mach.data.dmem (e.spBase + BitVec.ofNat 32 (4 * i)) 4 =
                    some (w.toNat : Int) ∧ (vaFinEpiInit.stk.get 6 i).Matches e w := by
                intro i v hI1 hI2 hSpV hNv hEv
                have hM := hMP.2.2 i
                  (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hI1) 4) (hSpV.symm ▸ hNv)
                rcases hM with ⟨w, hLw, hMw⟩
                exact ⟨w, (hLoadSaved i hI2 hI1).trans hLw, by rw [hEv, ← hSpV]; exact hMw⟩
              have hSC (i : Nat) (r : Reg) (h1 : i ≤ 59) (h2 : 49 ≤ i)
                  (hMem : (i, r) ∈ vaFinCalSlots) (hEv : vaFinEpiInit.stk.get 6 i = .symCal r) :=
                hS i (.symCal r) h1 h2 (hPCal (i, r) hMem) (fun h => by cases h) hEv
              subst hEqI
              match k, hk with
              | 10, _ => exact hS 59 .symRa (by decide) (by decide) hPRa (by decide) (by decide)
              | 9, _ =>
                exact hSC 58 .s0 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 8, _ =>
                exact hSC 57 .s1 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 7, _ =>
                exact hSC 56 .s2 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 6, _ =>
                exact hSC 55 .s3 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 5, _ =>
                exact hSC 54 .s4 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 4, _ =>
                exact hSC 53 .s5 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 3, _ =>
                exact hSC 52 .s6 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 2, _ =>
                exact hSC 51 .s7 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 1, _ =>
                exact hSC 50 .s8 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | 0, _ =>
                exact hSC 49 .s9 (by decide) (by decide) (by simp [vaFinCalSlots]) (by decide)
              | n + 11, h =>
                exact absurd h (Nat.not_le.mpr
                  (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 11 n)))
            · have hIdxLt : idx < 4096 :=
                Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left idx (by decide : 0 < 4))
                  (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4))
                    (Nat.le_trans hIdx (by decide)))
              exact absurd (va_fin_stk_out hIdxLt (va_out_not_in hIn)) hNe
        have hEpiDec : (avRun vaFinCfg [] isCryptoPcB 13 vaFinEpiInit).map (fun s =>
            s.done && (s.regs.get .sp == .spOff 240) &&
            (rvCalleeSaved.all fun r => s.regs.get r == .symCal r)) = some true := by
          decide +kernel
        cases hEpi : avRun vaFinCfg [] isCryptoPcB 13 vaFinEpiInit with
        | none => rw [hEpi] at hEpiDec; cases hEpiDec
        | some sE =>
          rw [hEpi] at hEpiDec
          simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
            List.all_eq_true] at hEpiDec
          obtain ⟨nE, stE, hBE, hLE, hInvE, hNsE, hPresE, hME⟩ :=
            avRun_sound env hE (fun _ h => by cases h) 13 hInvB hME0 hEpi
          have hEOut : ∀ a : BitVec 32, (a.toNat < 0x611f_f1fc ∨ 0x611f_f2ec ≤ a.toNat) →
              stE.mach.data.dmem.get? a = stB.mach.data.dmem.get? a := fun a hOut =>
            hPresE a hOut (fun _ _ hw => by simp [e] at hw)
          have hNb1 := boot0NoBioMmio_trans_steps hBP.1 hBB1.1 (boot0NoBioMmio_of_log_eq hLP) hNbB1
          have hNbLbu := boot0NoBioMmio_trans_steps (vc_b_tr hBP hBB1).1 (.step hStLbu (.refl _))
            hNb1 (boot0NoBioMmio_of_log_eq hLLbu)
          have hNb2 := boot0NoBioMmio_trans_steps hBLbuAll.1 hBB2.1 hNbLbu hNbB2
          have hNbAll := boot0NoBioMmio_trans_steps (vc_b_tr hBLbuAll hBB2).1 hBE.1 hNb2
            (boot0NoBioMmio_of_log_eq hLE)
          have hMatchAll : CombohashReadsMatch (pfx2 ++ pfx1) payload := fun j hj v hMem => by
            rcases List.mem_append.mp hMem with h2 | h1
            · exact hMatchB2 j hj v h2
            · exact hMatchB1 j hj v h1
          refine ⟨_, stE, pfx2 ++ pfx1, vc_b_tr (vc_b_tr hBLbuAll hBB2) hBE, hNbAll, hInvE,
            nonSramEq_trans hNsP (nonSramEq_trans hNsB1 (nonSramEq_trans (hDLbu ▸ hNsB2) hNsE)),
            by have h := hME.1; rw [hEpiDec.1.1] at h; exact h,
            by have h := hME.2.1 .sp; rw [hEpiDec.1.2] at h; exact h.2,
            fun r hr => by have h := hME.2.1 r; rw [hEpiDec.2 r hr] at h; exact h,
            fun a hOut => ?_,
            by rw [hLE, hLogB2, hLLbu, hLogB1, hLP, List.append_assoc],
            by rw [countOpt2Ifstart_append, hOptB2, hOptB1, hBAcc, hB1Acc]; rfl,
            by rw [countDigestReads_append, hDigB2, hDigB1, hBAcc, hB1Acc]; rfl,
            hMatchAll, List.mem_append_left pfx1 (hSaw56 (by rw [hBAcc]))⟩
          have hOut' : a.toNat < 0x611f_f1fc ∨ 0x611f_f2ec ≤ a.toNat :=
            va_out_sub hOut (by decide) (by decide)
          exact (hEOut a hOut').trans
            ((hMemB a (by rcases hOut with h | h; exact Or.inl h; exact Or.inr (Or.inl h))).trans
            (hPOut a hOut'))

/-! ## 3. `VerifyingKey::verify_raw` Avoidance (`0x6001_2cfe → ret`, `PH` & `ST`) -/

@[expose] public section

def vaVrSp (isPh : Bool) : BitVec 32 := if isPh then 0x611f_f2ec#32 else 0x611f_f28c#32
def vaVrSpF (isPh : Bool) : BitVec 32 := if isPh then 0x611f_e28c#32 else 0x611f_e22c#32
def vaVrSpBase (isPh : Bool) : BitVec 32 := if isPh then 0x611f_d54c#32 else 0x611f_d4ec#32
def vaVrRa (isPh : Bool) : BitVec 32 := if isPh then 0x6000_6cde#32 else 0x6001_38b6#32
def vaVrOut (isPh : Bool) : BitVec 32 := if isPh then 0x611f_f374#32 else 0x611f_f378#32
def vaVrSig (isPh : Bool) : BitVec 32 := if isPh then 0x611f_f2f4#32 else 0x611f_f298#32
def vaVrMsg (isPh : Bool) : BitVec 32 := if isPh then 0x611f_f334#32 else 0x6100_6028#32
def vaVrLen (isPh : Bool) : BitVec 32 := if isPh then 64#32 else 69#32
def vaVrOuterRa (isPh : Bool) : BitVec 32 := if isPh then 0x6000_b66a#32 else 0x6000_b5c4#32

end -- @[expose] public section

private def vaSeg1Hdr : List (Nat × BitVec 32) :=
  [(0, 0x4002_0600#32), (1, 0x10#32), (2, 0#32), (3, 0#32), (4, 0#32), (5, 0#32),
   (6, 0x4002_b000#32)]

private def vaSeg3Hdr : List (Nat × BitVec 32) :=
  [(0, 0x4002_0600#32), (1, 0x10#32), (2, 1#32), (3, 0#32), (4, 0#32), (5, 0#32),
   (6, 0x4002_b000#32)]

@[expose] public def vaVrRoCfg : AvCfg :=
  { stkBytes := 0, argSize := fun _ => 0, argWritable := fun _ => false,
    argAlign4 := fun _ => false }

public theorem va_run_ro_steps (env : MmioEnv 32) {x : BitVec 32} (n : Nat)
    (s0 sf : AvState) (st : MmioState 32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 s0.pc) (hNotD : s0.done = false) (hNotDF : sf.done = false)
    (hStk0 : ∀ idx, s0.stk.get 6 idx = .unk)
    (hRegs0 : ∀ r : Reg, (s0.regs.get r).Matches
      { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := st.mach.data.regs
      , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
      , argAlign4 := fun _ => false } (st.mach.data.regs.get r))
    (hRun : avRun vaVrRoCfg [] isCryptoPcB n s0 = some sf) :
    ∃ n' st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n' st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      (∀ a : BitVec 32, st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      st'.mach.pc = pc64 sf.pc ∧
      (∀ r : Reg, (sf.regs.get r).Matches
        { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := st.mach.data.regs
        , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
        , argAlign4 := fun _ => false } (st'.mach.data.regs.get r)) := by
  let e : AvEnv :=
    { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := st.mach.data.regs
    , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
    , argAlign4 := fun _ => false }
  have hE : AvEnvValid e :=
    ⟨by change (0x611f_c000#32 : BitVec 32).toNat % 4 = 0; decide,
     by change 0 % 4 = 0; decide, by change 0 ≤ 16384; decide,
     ⟨by change SRAM_BASE.toNat ≤ 0x611f_c000; decide,
      by change 0x611f_c000 + 0 ≤ SRAM_TOP.toNat; decide⟩,
     by change (0#32 : BitVec 32).toNat % 2 = 0; decide,
     fun _ _ h => by simp [e] at h⟩
  have hM0 : AvStateMatches e s0 st :=
    ⟨by rw [hNotD]; exact hPc, hRegs0, fun idx _ hNe => absurd (hStk0 idx) hNe⟩
  obtain ⟨n', st', hB, hL, hInv', hNs', hPres, hMF⟩ :=
    avRun_sound env hE (fun _ h => by cases h) n hInv hM0 hRun
  exact ⟨n', st', hB, hL, hInv', hNs',
    fun a => hPres a (Nat.lt_or_ge a.toNat (0x611f_c000#32 : BitVec 32).toNat)
      (fun _ _ hw => by simp [e] at hw),
    by have h := hMF.1; rw [hNotDF] at h; exact h, hMF.2.1⟩

private def vaMkRoInit (pc spF s5 s8 : BitVec 32) : AvState :=
  ⟨pc, false,
   ((((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.lit spF))
     |>.set .s5 (.lit s5)).set .s8 (.lit s8), .leaf .unk⟩

private theorem va_mkRoInit_matches (pc spF s5 s8 : BitVec 32) (st : MmioState 32)
    (hSp : st.mach.data.regs.get .sp = spF)
    (hS5 : st.mach.data.regs.get .s5 = s5)
    (hS8 : st.mach.data.regs.get .s8 = s8) :
    ∀ r : Reg, ((vaMkRoInit pc spF s5 s8).regs.get r).Matches
      { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := st.mach.data.regs
      , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
      , argAlign4 := fun _ => false } (st.mach.data.regs.get r) := by
  have hG : ∀ r : Reg, (vaMkRoInit pc spF s5 s8).regs.get r = match r with
    | .x0 => .lit 0#32 | .x2 => .lit spF | .x8 => .symCal .s0 | .x9 => .symCal .s1
    | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .lit s5
    | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .lit s8 | .x25 => .symCal .s9
    | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
  intro r; rw [hG r]; cases r with
  | x0 => exact regFile_get_x0 _
  | x2 => exact hSp | x21 => exact hS5 | x24 => exact hS8
  | x8 | x9 | x18 | x19 | x20 | x22 | x23 | x25 | x26 | x27 => rfl
  | _ => trivial

private def vaCheckCalPres (s : AvState) : Bool :=
  (s.regs.get .s0 == .symCal .s0) && (s.regs.get .s1 == .symCal .s1) &&
  (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3) &&
  (s.regs.get .s4 == .symCal .s4) && (s.regs.get .s6 == .symCal .s6) &&
  (s.regs.get .s7 == .symCal .s7) && (s.regs.get .s9 == .symCal .s9) &&
  (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11)

private theorem va_calPres_gen {s : AvState} {rf0 rf1 : RegFile 32} {vSp : BitVec 32}
    (hP : vaCheckCalPres s = true) (hSp : s.regs.get .sp = .lit vSp)
    (hS5 : rf1.get .s5 = rf0.get .s5) (hS8 : rf1.get .s8 = rf0.get .s8)
    (hM : ∀ r : Reg, (s.regs.get r).Matches
      { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := rf0
      , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
      , argAlign4 := fun _ => false } (rf1.get r)) :
    rf1.get .sp = vSp ∧ ∀ r ∈ rvCalleeSaved, rf1.get r = rf0.get r := by
  unfold vaCheckCalPres at hP; simp only [Bool.and_eq_true, beq_iff_eq] at hP
  rcases hP with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩, h9⟩, h10⟩, h11⟩
  refine ⟨by have h := hM .sp; rw [hSp] at h; exact h, fun r hr => ?_⟩
  simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := hM .s0; rwa [h0] at h
  · have h := hM .s1; rwa [h1] at h
  · have h := hM .s2; rwa [h2] at h
  · have h := hM .s3; rwa [h3] at h
  · have h := hM .s4; rwa [h4] at h
  · exact hS5
  · have h := hM .s6; rwa [h6] at h
  · have h := hM .s7; rwa [h7] at h
  · exact hS8
  · have h := hM .s9; rwa [h9] at h
  · have h := hM .s10; rwa [h10] at h
  · have h := hM .s11; rwa [h11] at h

private theorem va_calPres_of_ro {s : AvState} {rf0 rf1 : RegFile 32} {vSp vS5 vS8 : BitVec 32}
    (hP : vaCheckCalPres s = true) (hSp : s.regs.get .sp = .lit vSp)
    (hS5 : s.regs.get .s5 = .lit vS5) (hS8 : s.regs.get .s8 = .lit vS8)
    (hSp0 : rf0.get .sp = vSp) (hS50 : rf0.get .s5 = vS5) (hS80 : rf0.get .s8 = vS8)
    (hM : ∀ r : Reg, (s.regs.get r).Matches
      { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := rf0
      , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
      , argAlign4 := fun _ => false } (rf1.get r)) :
    rf1.get .sp = rf0.get .sp ∧ ∀ r ∈ rvCalleeSaved, rf1.get r = rf0.get r := by
  have ⟨h1, h2⟩ := va_calPres_gen hP hSp
    (by have h := hM .s5; rw [hS5] at h; exact h.trans hS50.symm)
    (by have h := hM .s8; rw [hS8] at h; exact h.trans hS80.symm) hM
  exact ⟨h1.trans hSp0.symm, h2⟩

/-- Segment 2 of `verify_raw` (`0x6001_2dcc → 0x6001_2e0a`): `SB` `buf_len` + `memcpy(168)`
exact + `memcpy(192)` + `memcpy(64)` + `LBU s0, 168(sp)`. -/
private theorem vr_seg2_avoid (env : MmioEnv 32) {x : BitVec 32} (isPh : Bool)
    (st : MmioState 32) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_2dcc#32)
    (hSp : st.mach.data.regs.get .sp = vaVrSpF isPh)
    (hA0 : st.mach.data.regs.get .a0 = if isPh then 0x62#32 else 0x40#32)
    (hS5 : st.mach.data.regs.get .s5 = vaVrSig isPh)
    (hS7 : st.mach.data.regs.get .s7 = vaVrSpF isPh + 2416#32)
    (hS8 : st.mach.data.regs.get .s8 = 0x611f_f5c4#32)
    (hHdr : ∀ p ∈ vaSeg1Hdr,
      Mem.loadInt st.mach.data.dmem (vaVrSpF isPh + 2416#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int)) :
    ∃ n st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6001_2e0a#32 ∧ st'.mach.data.regs.get .sp = vaVrSpF isPh ∧
      st'.mach.data.regs.get .s0 = (if isPh then 0x62#32 else 0x40#32) ∧
      (∀ r ∈ [Reg.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ p ∈ vaSeg1Hdr,
        Mem.loadInt st'.mach.data.dmem (vaVrSpF isPh + 8#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
          some (p.2.toNat : Int)) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ (vaVrSpF isPh + 4140#32).toNat ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spF := vaVrSpF isPh; let sig := vaVrSig isPh; let b1 : UInt8 := if isPh then 0x62 else 0x40
  have hdSb : boot0FetchDecode 0x6001_2dcc#32 = some (4, ⟨.SB .a0 ⟨.s7, .int64 160⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdLbu : boot0FetchDecode 0x6001_2e06#32 = some (4, ⟨.LBU .s0 ⟨.sp, .int64 168⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hSbSpan : InSramSpan (spF + 2416#32 + 160#32) 1 := by
    cases isPh <;> exact ⟨by decide, by decide⟩
  obtain ⟨rawSb, hRawSb⟩ := vc_loadInt_sram hInv.2.1 hSbSpan
  obtain ⟨st1, hSt1, hL1, hPc1, hR1, hD1⟩ := vc_step_sb env hPc hdSb
    (by rw [hS7]; exact hRawSb)
  have hD1' : st1.mach.data.dmem =
      Mem.storeInt st.mach.data.dmem (spF + 2416#32 + 160#32) 1
        (((if isPh then 0x62#32 else 0x40#32).setWidth 8).toInt) := by
    rw [hD1, hS7, hA0]; cases isPh <;> rfl
  obtain ⟨hInv1, hNs1⟩ := vc_storeInt_inv hInv hSbSpan
    (v := ((if isPh then 0x62#32 else 0x40#32).setWidth 8).toInt)
  rw [← hD1'] at hInv1 hNs1
  have hByte1 : st1.mach.data.dmem.get? (spF + 2416#32 + 160#32) = some b1 := by
    rw [hD1']
    have hEq := vc_storeInt_byte_eq (dmem := st.mach.data.dmem) (addr := spF + 2416#32 + 160#32)
      (w := if isPh then 0x62#32 else 0x40#32) (by cases isPh <;> decide)
    rw [hEq]; cases isPh <;> rfl
  have hOut1 : ∀ a : BitVec 32, a ≠ spF + 2416#32 + 160#32 →
      st1.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hNe => by
    rw [hD1']; apply vc_storeInt_get?_out (by cases isPh <;> decide)
    exact va_ne_lt_or_gt (fun h => hNe (BitVec.eq_of_toNat_eq h))
  -- 2a: 6 store-free steps `0x6001_2dd0 → 0x6001_3df4` + `vc_memcpy_aligned_exact env 168`
  have h2aDec
    : (avRun vaVrRoCfg [] isCryptoPcB 6 (vaMkRoInit 0x6001_2dd0#32 spF sig 0x611f_f5c4#32)).map
      (fun s => !s.done && (s.pc == 0x6001_3df4#32) && (s.regs.get .sp == .lit spF) &&
        (s.regs.get .ra == .lit 0x6001_2de6#32) && (s.regs.get .a0 == .lit (spF + 8#32)) &&
        (s.regs.get .a1 == .lit (spF + 2416#32)) && (s.regs.get .a2 == .lit 168#32) &&
        (s.regs.get .s5 == .lit sig) && (s.regs.get .s8 == .lit 0x611f_f5c4#32) &&
        vaCheckCalPres s) = some true := by cases isPh <;> decide
  cases h2a : avRun vaVrRoCfg [] isCryptoPcB 6
    (vaMkRoInit 0x6001_2dd0#32 spF sig 0x611f_f5c4#32) with
  | none => rw [h2a] at h2aDec; cases h2aDec
  | some s2a =>
    rw [h2a] at h2aDec
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at h2aDec
    rcases h2aDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2aD, h2aPc⟩, h2aSp⟩, h2aRa⟩, h2aA0⟩, h2aA1⟩, h2aA2⟩, h2aS5⟩,
      h2aS8⟩, h2aCal⟩
    obtain ⟨n2a, st2a, hB2a, hL2a, hInv2a, hNs2a, hD2a, hPc2a, hM2a⟩ :=
      va_run_ro_steps env 6 _ s2a st1 hInv1 hPc1 rfl h2aD (fun i => vc_tree4_get_leaf _ 6 i)
        (va_mkRoInit_matches _ _ _ _ st1 (by rw [hR1]; exact hSp) (by rw [hR1]; exact hS5)
          (by rw [hR1]; exact hS8)) h2a
    obtain ⟨hSp2a, hCal2a⟩ := va_calPres_of_ro h2aCal h2aSp h2aS5 h2aS8
      (by rw [hR1]; exact hSp) (by rw [hR1]; exact hS5) (by rw [hR1]; exact hS8) hM2a
    obtain ⟨nM1, stM1, hBM1, hLM1, hInvM1, hNsM1, hPcM1, hSpM1, hCalM1, hCpM1, hOutM1⟩ :=
      vc_memcpy_aligned_exact env 168 (Or.inl rfl) st2a (spF - 16#32) (spF + 8#32) (spF + 2416#32)
        0x6001_2de6#32 hInv2a (h2aPc ▸ hPc2a)
        (by rw [hSp2a, hR1, hSp]; cases isPh <;> decide)
        (by cases isPh <;> decide) (by cases isPh <;> exact ⟨by decide, by decide⟩)
        (by have h := hM2a .a0; rw [h2aA0] at h; exact h)
        (by have h := hM2a .a1; rw [h2aA1] at h; exact h)
        (by have h := hM2a .a2; rw [h2aA2] at h; exact h)
        (by have h := hM2a .ra; rw [h2aRa] at h; exact h) (by decide)
        (by cases isPh <;> decide) (by cases isPh <;> exact ⟨by decide, by decide⟩)
        (by cases isPh <;> exact Or.inr (by decide))
        (by cases isPh <;> exact Or.inl (by decide))
        (by cases isPh <;> exact Or.inr (by decide))
        (by cases isPh <;> decide) (by cases isPh <;> exact Or.inl ⟨by decide, by decide⟩)
    have hSpM1' : stM1.mach.data.regs.get .sp = spF := by rw [hSpM1]; cases isPh <;> decide
    -- 2b: 5 store-free steps `0x6001_2de6 → 0x6001_3df4` + `av_memcpy_aligned_sound(192)`
    have h2bDec
      : (avRun vaVrRoCfg [] isCryptoPcB 5 (vaMkRoInit 0x6001_2de6#32 spF sig 0x611f_f5c4#32)).map
        (fun s => !s.done && (s.pc == 0x6001_3df4#32) && (s.regs.get .sp == .lit spF) &&
          (s.regs.get .ra == .lit 0x6001_2df6#32) && (s.regs.get .a0 == .lit (spF + 176#32)) &&
          (s.regs.get .a1 == .lit 0x611f_f5c4#32) && (s.regs.get .a2 == .lit 192#32) &&
          (s.regs.get .s5 == .lit sig) && (s.regs.get .s8 == .lit 0x611f_f5c4#32) &&
          vaCheckCalPres s) = some true := by cases isPh <;> decide
    cases h2b : avRun vaVrRoCfg [] isCryptoPcB 5
      (vaMkRoInit 0x6001_2de6#32 spF sig 0x611f_f5c4#32) with
    | none => rw [h2b] at h2bDec; cases h2bDec
    | some s2b =>
      rw [h2b] at h2bDec
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq] at h2bDec
      rcases h2bDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2bD, h2bPc⟩, h2bSp⟩, h2bRa⟩, h2bA0⟩, h2bA1⟩, h2bA2⟩, h2bS5⟩,
        h2bS8⟩, h2bCal⟩
      have hS5M1 : stM1.mach.data.regs.get .s5 = sig := by
        rw [hCalM1 .s5 (by simp [rvCalleeSaved]), hCal2a .s5 (by simp [rvCalleeSaved]), hR1, hS5]
      have hS8M1 : stM1.mach.data.regs.get .s8 = 0x611f_f5c4#32 := by
        rw [hCalM1 .s8 (by simp [rvCalleeSaved]), hCal2a .s8 (by simp [rvCalleeSaved]), hR1, hS8]
      obtain ⟨n2b, st2b, hB2b, hL2b, hInv2b, hNs2b, hD2b, hPc2b, hM2b⟩ :=
        va_run_ro_steps env 5 _ s2b stM1 hInvM1 hPcM1 rfl h2bD (fun i => vc_tree4_get_leaf _ 6 i)
          (va_mkRoInit_matches _ _ _ _ stM1 hSpM1' hS5M1 hS8M1) h2b
      obtain ⟨hSp2b, hCal2b⟩ := va_calPres_of_ro h2bCal h2bSp h2bS5 h2bS8 hSpM1' hS5M1 hS8M1 hM2b
      obtain ⟨nM2, stM2, hBM2, hLM2, hInvM2, hNsM2, hPcM2, hSpM2, hCalM2, hOutM2⟩ :=
        av_memcpy_aligned_sound env st2b (spF - 16#32) 0x6001_2df6#32 (some (spF + 176#32,
          192)) hInv2b
          (by rw [hPc2b, h2bPc]; rfl) (by rw [hSp2b, hSpM1']; cases isPh <;> decide)
          (by cases isPh <;> decide) (by decide)
          (by cases isPh <;> exact ⟨by decide, by decide⟩)
          (by have h := hM2b .ra; rw [h2bRa] at h; exact h) (by decide)
          (by
            simp only [avMemcpyAlSummary, ↓reduceIte]
            have h0 : st2b.mach.data.regs.get .a0 = spF + 176#32 := by
              have h := hM2b .a0; rw [h2bA0] at h; exact h
            have h1 : st2b.mach.data.regs.get .a1 = 0x611f_f5c4#32 := by
              have h := hM2b .a1; rw [h2bA1] at h; exact h
            have h2 : st2b.mach.data.regs.get .a2 = 192#32 := by
              have h := hM2b .a2; rw [h2bA2] at h; exact h
            exact ⟨192, by decide, by decide, h2, by rw [h0], by rw [h0]; cases isPh <;> decide,
              by rw [h0]; cases isPh <;> exact ⟨by decide, by decide⟩,
              by rw [h0]; cases isPh <;> exact Or.inr (by decide),
              by rw [h1]; decide, by rw [h1]; exact Or.inl ⟨by decide, by decide⟩⟩)
      have hSpM2' : stM2.mach.data.regs.get .sp = spF := by
        change stM2.mach.data.regs.get .sp = spF - 16#32 + 16#32 at hSpM2
        rw [hSpM2]; cases isPh <;> decide
      -- 2c: 5 store-free steps `0x6001_2df6 → 0x6001_3df4` + `av_memcpy_aligned_sound(64)`
      have h2cDec
        : (avRun vaVrRoCfg [] isCryptoPcB 5 (vaMkRoInit 0x6001_2df6#32 spF sig 0x611f_f5c4#32)).map
          (fun s => !s.done && (s.pc == 0x6001_3df4#32) && (s.regs.get .sp == .lit spF) &&
            (s.regs.get .ra == .lit 0x6001_2e06#32) && (s.regs.get .a0 == .lit (spF + 368#32)) &&
            (s.regs.get .a1 == .lit sig) && (s.regs.get .a2 == .lit 64#32) &&
            (s.regs.get .s5 == .lit sig) && (s.regs.get .s8 == .lit 0x611f_f5c4#32) &&
            vaCheckCalPres s) = some true := by cases isPh <;> decide
      cases h2c : avRun vaVrRoCfg [] isCryptoPcB 5
        (vaMkRoInit 0x6001_2df6#32 spF sig 0x611f_f5c4#32) with
      | none => rw [h2c] at h2cDec; cases h2cDec
      | some s2c =>
        rw [h2c] at h2cDec
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true',
          beq_iff_eq] at h2cDec
        rcases h2cDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2cD, h2cPc⟩, h2cSp⟩, h2cRa⟩, h2cA0⟩, h2cA1⟩, h2cA2⟩, h2cS5⟩,
          h2cS8⟩, h2cCal⟩
        have hS5M2 : stM2.mach.data.regs.get .s5 = sig := by
          rw [hCalM2 .s5 (by simp [rvCalleeSaved]), hCal2b .s5 (by simp [rvCalleeSaved]), hS5M1]
        have hS8M2 : stM2.mach.data.regs.get .s8 = 0x611f_f5c4#32 := by
          rw [hCalM2 .s8 (by simp [rvCalleeSaved]), hCal2b .s8 (by simp [rvCalleeSaved]), hS8M1]
        obtain ⟨n2c, st2c, hB2c, hL2c, hInv2c, hNs2c, hD2c, hPc2c, hM2c⟩ :=
          va_run_ro_steps env 5 _ s2c stM2 hInvM2 hPcM2 rfl h2cD (fun i => vc_tree4_get_leaf _ 6 i)
            (va_mkRoInit_matches _ _ _ _ stM2 hSpM2' hS5M2 hS8M2) h2c
        obtain ⟨hSp2c, hCal2c⟩ := va_calPres_of_ro h2cCal h2cSp h2cS5 h2cS8 hSpM2' hS5M2 hS8M2 hM2c
        obtain ⟨nM3, stM3, hBM3, hLM3, hInvM3, hNsM3, hPcM3, hSpM3, hCalM3, hOutM3⟩ :=
          av_memcpy_aligned_sound env st2c (spF - 16#32) 0x6001_2e06#32 (some (spF + 368#32,
            64)) hInv2c
            (by rw [hPc2c, h2cPc]; rfl) (by rw [hSp2c, hSpM2']; cases isPh <;> decide)
            (by cases isPh <;> decide) (by decide)
            (by cases isPh <;> exact ⟨by decide, by decide⟩)
            (by have h := hM2c .ra; rw [h2cRa] at h; exact h) (by decide)
            (by
              simp only [avMemcpyAlSummary, ↓reduceIte]
              have h0 : st2c.mach.data.regs.get .a0 = spF + 368#32 := by
                have h := hM2c .a0; rw [h2cA0] at h; exact h
              have h1 : st2c.mach.data.regs.get .a1 = sig := by
                have h := hM2c .a1; rw [h2cA1] at h; exact h
              have h2 : st2c.mach.data.regs.get .a2 = 64#32 := by
                have h := hM2c .a2; rw [h2cA2] at h; exact h
              exact ⟨64, by decide, by decide, h2, by rw [h0], by rw [h0]; cases isPh <;> decide,
                by rw [h0]; cases isPh <;> exact ⟨by decide, by decide⟩,
                by rw [h0]; cases isPh <;> exact Or.inr (by decide),
                by rw [h1]; cases isPh <;> decide,
                by rw [h1]; cases isPh <;> exact Or.inl ⟨by decide, by decide⟩⟩)
        have hSpM3' : stM3.mach.data.regs.get .sp = spF := by
          change stM3.mach.data.regs.get .sp = spF - 16#32 + 16#32 at hSpM3
          rw [hSpM3]; cases isPh <;> decide
        have hKeepM3 : ∀ a : BitVec 32,
            (a.toNat < 0x611f_c000 ∨ (spF.toNat + 8 ≤ a.toNat ∧ a.toNat < spF.toNat + 176) ∨
             (spF + 4140#32).toNat ≤ a.toNat) →
            stM3.mach.data.dmem.get? a = stM1.mach.data.dmem.get? a := fun a hA => by
          have hSpLo : 0x611f_c000 ≤ (spF - 16#32).toNat := by cases isPh <;> decide
          have hSpMc : (spF - 16#32).toNat + 16 = spF.toNat := by cases isPh <;> decide
          have h368 : (spF + 368#32).toNat = spF.toNat + 368 := by cases isPh <;> decide
          have h176 : (spF + 176#32).toNat = spF.toNat + 176 := by cases isPh <;> decide
          have h4140 : (spF + 4140#32).toNat = spF.toNat + 4140 := by cases isPh <;> decide
          have hOutSp : a.toNat < (spF - 16#32).toNat ∨ (spF - 16#32).toNat + 16 ≤ a.toNat := by
            refine va_out_mid hA hSpLo (Or.inl ?_) ?_
            · rw [hSpMc]; exact Nat.le_add_right _ 8
            · rw [hSpMc, h4140]; exact Nat.le_add_right _ 4140
          have hOut368 : a.toNat < (spF + 368#32).toNat ∨ (spF + 368#32).toNat + 64 ≤ a.toNat := by
            refine va_out_mid hA ?_ (Or.inr ?_) ?_
            · rw [h368]; exact Nat.le_trans hSpLo
                (by rw [← hSpMc, Nat.add_assoc]; exact Nat.le_add_right _ _)
            · rw [h368]; exact Nat.add_le_add_left (by decide) _
            · rw [h368, h4140, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
          have hOut176 : a.toNat < (spF + 176#32).toNat ∨ (spF + 176#32).toNat + 192 ≤ a.toNat := by
            refine va_out_mid hA ?_ (Or.inr ?_) ?_
            · rw [h176]; exact Nat.le_trans hSpLo
                (by rw [← hSpMc, Nat.add_assoc]; exact Nat.le_add_right _ _)
            · rw [h176]; exact Nat.le_refl _
            · rw [h176, h4140, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
          have h3 := hOutM3 a hOutSp hOut368
          have h2 := hOutM2 a hOutSp hOut176
          exact h3.trans ((hD2c a).trans (h2.trans (hD2b a)))
        -- 2d: `LBU s0, 168(sp)` at `0x6001_2e06`
        have hByteM3 : stM3.mach.data.dmem.get? (spF + 168#32) = some b1 := by
          have hA : spF.toNat + 8 ≤ (spF + 168#32).toNat ∧ (spF + 168#32).toNat < spF.toNat + 176 :=
            by
            cases isPh <;> decide
          rw [hKeepM3 _ (Or.inr (Or.inl hA))]
          have h168 : spF + 168#32 = spF + 8#32 + BitVec.ofNat 32 160 := by cases isPh <;> decide
          rw [h168, hCpM1 160 (by decide), hD2a]; exact hByte1
        obtain ⟨stF, hStF, hLF, hPcF, hDF, hRF⟩ := vc_step_lbu env hPcM3 hdLbu
          (by rw [hSpM3']; exact va_loadByte_of_get? hByteM3)
        have hBAll := vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr
          (vc_boot0_step_avoids hPc (by decide) hSt1) hB2a) hBM1) hB2b) hBM2) hB2c)
          (vc_b_tr hBM3 (vc_boot0_step_avoids hPcM3 (by decide) hStF))
        have hNsAll : NonSramEq st.mach.data.dmem stF.mach.data.dmem :=
          nonSramEq_trans hNs1 (nonSramEq_trans hNs2a (nonSramEq_trans hNsM1
            (nonSramEq_trans hNs2b (nonSramEq_trans hNsM2 (nonSramEq_trans hNs2c
              (by rw [hDF]; exact hNsM3))))))
        refine ⟨_, stF, hBAll,
          by rw [hLF, hLM3, hL2c, hLM2, hL2b, hLM1, hL2a, hL1],
          hDF.symm ▸ hInvM3, hNsAll,
          hPcF, by rw [hRF, regFile_get_set_of_ne _ (by decide), hSpM3'],
          by rw [hRF, regFile_get_set_same _ (by decide)]; cases isPh <;> decide,
          ?_, ?_, ?_⟩
        · intro r hr
          have hIn : r ∈ rvCalleeSaved := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rvCalleeSaved]
          have hNe : r ≠ .s0 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hRF, regFile_get_set_of_ne _ hNe.symm, hCalM3 r hIn, hCal2c r hIn,
              hCalM2 r hIn, hCal2b r hIn, hCalM1 r hIn, hCal2a r hIn, hR1]
        · intro p hp
          have hPj : p.1 < 7 := by
            simp only [vaSeg1Hdr, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [← hHdr p hp, hDF]
          apply va_loadWord_of_bytes; intro j hj
          have hP4 : 4 * p.1 + j < 28 :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
              (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hPj)) 4)
          have hA : spF.toNat +
            8 ≤ (spF + 8#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat ∧
              (spF + 8#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat < spF.toNat +
                176 := by
            have h1 : (spF + 8#32).toNat = spF.toNat + 8 := by cases isPh <;> decide
            have hNw : spF.toNat + 176 < 2 ^ 32 := by cases isPh <;> decide
            have hTo := va_bv32_add2 h1 (by
              rw [Nat.add_assoc (spF.toNat + 8), Nat.add_assoc spF.toNat]
              exact Nat.lt_trans (Nat.add_lt_add_left (Nat.add_lt_add_left hP4 8) _)
                (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hNw))
            rw [hTo]
            exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
              by rw [Nat.add_assoc (spF.toNat + 8), Nat.add_assoc spF.toNat]
                 exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hP4 8) _)
                   (Nat.add_le_add_left (by decide) _)⟩
          rw [hKeepM3 _ (Or.inr (Or.inl hA))]
          have hEq1 : spF + 8#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j =
              spF + 8#32 + BitVec.ofNat 32 (4 * p.1 + j) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hEq2 : spF + 2416#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j =
              spF + 2416#32 + BitVec.ofNat 32 (4 * p.1 + j) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [hEq1, hEq2, hCpM1 (4 * p.1 + j) (Nat.lt_trans hP4 (by decide)), hD2a]
          apply hOut1; intro hC
          have hN := congrArg BitVec.toNat hC
          have h1 : (spF + 2416#32).toNat = spF.toNat + 2416 := by cases isPh <;> decide
          have h2 : (spF + 2416#32 + 160#32).toNat = spF.toNat + 2576 := by cases isPh <;> decide
          have hNw : spF.toNat + 2580 < 2 ^ 32 := by cases isPh <;> decide
          have hNw32 : (spF + 2416#32).toNat + (4 * p.1 + j) < 2 ^ 32 := by
            rw [h1, Nat.add_assoc]
            exact Nat.lt_trans (Nat.add_lt_add_left (Nat.add_lt_add_left hP4 2416) _)
              (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hNw)
          rw [vc_bv32_add_ofNat hNw32, h1, h2] at hN
          exact Nat.ne_of_lt (by
            rw [Nat.add_assoc]
            exact Nat.add_lt_add_left
              (Nat.lt_trans (Nat.add_lt_add_left hP4 2416) (by decide)) _) hN
        · intro a hOut
          change a.toNat < 0x611f_c000 ∨ (spF + 4140#32).toNat ≤ a.toNat at hOut
          have hSpLo : 0x611f_c000 ≤ (spF - 16#32).toNat := by cases isPh <;> decide
          have hSpMc : (spF - 16#32).toNat + 16 = spF.toNat := by cases isPh <;> decide
          have h8 : (spF + 8#32).toNat = spF.toNat + 8 := by cases isPh <;> decide
          have h4140 : (spF + 4140#32).toNat = spF.toNat + 4140 := by cases isPh <;> decide
          have hSb : (spF + 2416#32 + 160#32).toNat = spF.toNat + 2576 := by cases isPh <;> decide
          rw [hDF, hKeepM3 a (by rcases hOut with h | h; exact Or.inl h; exact Or.inr (Or.inr h))]
          have hOutSp : a.toNat < (spF - 16#32).toNat ∨ (spF - 16#32).toNat + 16 ≤ a.toNat := by
            refine va_out_sub hOut hSpLo ?_; rw [hSpMc, h4140]; exact Nat.le_add_right _ 4140
          have hOut8 : a.toNat < (spF + 8#32).toNat ∨ (spF + 8#32).toNat + 168 ≤ a.toNat := by
            refine va_out_sub hOut ?_ ?_
            · rw [h8]; exact Nat.le_trans hSpLo
                (by rw [← hSpMc, Nat.add_assoc]; exact Nat.le_add_right _ _)
            · rw [h8, h4140, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
          rw [hOutM1 a hOutSp hOut8, hD2a]
          apply hOut1; intro hEq; have hN := congrArg BitVec.toNat hEq; rw [hSb] at hN
          rcases hOut with h | h
          · exact Nat.not_lt.mpr (Nat.le_trans hSpLo
              (by rw [← hSpMc, Nat.add_assoc]; exact Nat.le_add_right _ _)) (hN ▸ h)
          · rw [h4140] at h; rw [hN] at h
            exact Nat.not_lt.mpr h (Nat.add_lt_add_left (by decide) _)

/-- Segment 4 of `verify_raw` (`0x6001_2ed4 → 0x6001_2f28`): `SB` `buf_len` + `memcpy(168)`
exact + `3× memset(64)` + `LBU s5, 160(s7)`. -/
private theorem vr_seg4_avoid (env : MmioEnv 32) {x : BitVec 32} (isPh : Bool)
    (st : MmioState 32) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_2ed4#32)
    (hSp : st.mach.data.regs.get .sp = vaVrSpF isPh)
    (hS0 : st.mach.data.regs.get .s0 = if isPh then 0x22#32 else 0x05#32)
    (hS7 : st.mach.data.regs.get .s7 = vaVrSpF isPh + 2416#32)
    (hHdr : ∀ p ∈ vaSeg3Hdr,
      Mem.loadInt st.mach.data.dmem (vaVrSpF isPh + 8#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
        some (p.2.toNat : Int)) :
    ∃ n st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6001_2f28#32 ∧ st'.mach.data.regs.get .sp = vaVrSpF isPh ∧
      st'.mach.data.regs.get .s5 = (if isPh then 0x22#32 else 0x05#32) ∧
      (∀ r ∈ [Reg.s0, .s1, .s2, .s3, .s4, .s6, .s7, .s8],
        st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ p ∈ vaSeg3Hdr,
        Mem.loadInt st'.mach.data.dmem (vaVrSpF isPh + 2416#32 + BitVec.ofNat 32 (4 * p.1)) 4 =
          some (p.2.toNat : Int)) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ (vaVrSpF isPh + 4140#32).toNat ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spF := vaVrSpF isPh; let b2 : UInt8 := if isPh then 0x22 else 0x05
  let mkR (pc : BitVec 32) : AvState :=
    ⟨pc, false, ((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.lit spF), .leaf .unk⟩
  have hMkM : ∀ (pc : BitVec 32) (s : MmioState 32), s.mach.data.regs.get .sp = spF →
      ∀ r : Reg, ((mkR pc).regs.get r).Matches
        { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := s.mach.data.regs
        , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
        , argAlign4 := fun _ => false } (s.mach.data.regs.get r) := fun pc s hSpS => by
    have hG : ∀ r : Reg, (mkR pc).regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .lit spF | .x8 => .symCal .s0 | .x9 => .symCal .s1
      | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x20 => .symCal .s4 | .x21 => .symCal .s5
      | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
      | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    intro r; rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _ | x2 => exact hSpS
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have hCalAll : ∀ (s : AvState) (rf0 rf1 : RegFile 32),
      vaCheckCalPres s = true → s.regs.get .s5 = .symCal .s5 → s.regs.get .s8 = .symCal .s8 →
      s.regs.get .sp = .lit spF → rf0.get .sp = spF →
      (∀ r : Reg, (s.regs.get r).Matches
        { spBase := 0x611f_c000#32, stkBytes := 0, ra := 0#32, rf0 := rf0
        , argBase := fun _ => 0#32, argSize := fun _ => 0, argWritable := fun _ => false
        , argAlign4 := fun _ => false } (rf1.get r)) →
      rf1.get .sp = spF ∧ ∀ r ∈ rvCalleeSaved, rf1.get r = rf0.get r :=
    fun s _ _ hP h5 h8 hSpS _ hM =>
      va_calPres_gen hP hSpS (by have h := hM .s5; rwa [h5] at h)
        (by have h := hM .s8; rwa [h8] at h) hM
  have hdSb : boot0FetchDecode 0x6001_2ed4#32 = some (4, ⟨.SB .s0 ⟨.sp, .int64 168⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hdLbu : boot0FetchDecode 0x6001_2f24#32 = some (4, ⟨.LBU .s5 ⟨.s7, .int64 160⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hSbSpan : InSramSpan (spF + 168#32) 1 := by cases isPh <;> exact ⟨by decide, by decide⟩
  obtain ⟨rawSb, hRawSb⟩ := vc_loadInt_sram hInv.2.1 hSbSpan
  obtain ⟨st1, hSt1, hL1, hPc1, hR1, hD1⟩ := vc_step_sb env hPc hdSb (by rw [hSp]; exact hRawSb)
  have hD1' : st1.mach.data.dmem =
      Mem.storeInt st.mach.data.dmem (spF + 168#32) 1
        (((if isPh then 0x22#32 else 0x05#32).setWidth 8).toInt) := by
    rw [hD1, hSp, hS0]; cases isPh <;> rfl
  obtain ⟨hInv1, hNs1⟩ := vc_storeInt_inv hInv hSbSpan
    (v := ((if isPh then 0x22#32 else 0x05#32).setWidth 8).toInt)
  rw [← hD1'] at hInv1 hNs1
  have hByte1 : st1.mach.data.dmem.get? (spF + 168#32) = some b2 := by
    rw [hD1']
    have hEq := vc_storeInt_byte_eq (dmem := st.mach.data.dmem) (addr := spF + 168#32)
      (w := if isPh then 0x22#32 else 0x05#32) (by cases isPh <;> decide)
    rw [hEq]; cases isPh <;> rfl
  have hOut1 : ∀ a : BitVec 32, a ≠ spF + 168#32 →
      st1.mach.data.dmem.get? a = st.mach.data.dmem.get? a := fun a hNe => by
    rw [hD1']; apply vc_storeInt_get?_out (by cases isPh <;> decide)
    exact va_ne_lt_or_gt (fun h => hNe (BitVec.eq_of_toNat_eq h))
  -- 4a: 6 steps `2ed8 → 3df4` + `vc_memcpy_aligned_exact env 168` (`spF+8 → spF+2416`)
  have h4aDec : (avRun vaVrRoCfg [] isCryptoPcB 6 (mkR 0x6001_2ed8#32)).map (fun s =>
    !s.done && (s.pc == 0x6001_3df4#32) && (s.regs.get .sp == .lit spF) &&
    (s.regs.get .ra == .lit 0x6001_2eee#32) && (s.regs.get .a0 == .lit (spF + 2416#32)) &&
    (s.regs.get .a1 == .lit (spF + 8#32)) && (s.regs.get .a2 == .lit 168#32) &&
    (s.regs.get .s5 == .symCal .s5) && (s.regs.get .s8 == .symCal .s8) && vaCheckCalPres s) =
    some true := by cases isPh <;> decide
  cases h4a : avRun vaVrRoCfg [] isCryptoPcB 6 (mkR 0x6001_2ed8#32) with
  | none => rw [h4a] at h4aDec; cases h4aDec
  | some s4a =>
    rw [h4a] at h4aDec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at h4aDec
    rcases h4aDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h4aD, h4aPc⟩, h4aSp⟩, h4aRa⟩, h4aA0⟩, h4aA1⟩, h4aA2⟩, h4aS5⟩,
      h4aS8⟩, h4aCal⟩
    obtain ⟨n4a, st4a, hB4a, hL4a, hInv4a, hNs4a, hD4a, hPc4a, hM4a⟩ :=
      va_run_ro_steps env 6 _ s4a st1 hInv1 hPc1 rfl h4aD (fun i => vc_tree4_get_leaf _ 6 i)
        (hMkM _ st1 (by rw [hR1]; exact hSp)) h4a
    obtain ⟨hSp4a, hCal4a⟩ := hCalAll s4a _ _ h4aCal h4aS5 h4aS8 h4aSp (by rw [hR1]; exact hSp) hM4a
    obtain ⟨nM1, stM1, hBM1, hLM1, hInvM1, hNsM1, hPcM1, hSpM1, hCalM1, hCpM1, hOutM1⟩ :=
      vc_memcpy_aligned_exact env 168 (Or.inl rfl) st4a (spF - 16#32) (spF + 2416#32) (spF + 8#32)
        0x6001_2eee#32 hInv4a (h4aPc ▸ hPc4a) (by rw [hSp4a]; cases isPh <;> decide)
        (by cases isPh <;> decide) (by cases isPh <;> exact ⟨by decide, by decide⟩)
        (by have h := hM4a .a0; rw [h4aA0] at h; exact h)
        (by have h := hM4a .a1; rw [h4aA1] at h; exact h)
        (by have h := hM4a .a2; rw [h4aA2] at h; exact h)
        (by have h := hM4a .ra; rw [h4aRa] at h; exact h) (by decide)
        (by cases isPh <;> decide) (by cases isPh <;> exact ⟨by decide, by decide⟩)
        (by cases isPh <;> exact Or.inr (by decide))
        (by cases isPh <;> exact Or.inr (by decide))
        (by cases isPh <;> exact Or.inr (by decide))
        (by cases isPh <;> decide) (by cases isPh <;> exact Or.inl ⟨by decide, by decide⟩)
    have hSpM1' : stM1.mach.data.regs.get .sp = spF := by rw [hSpM1]; cases isPh <;> decide
    -- 4b/4c/4d: 3× `memset_aligned(64)` at `spF+3976`, `spF+624`, `spF+880`
    have h4bDec : (avRun vaVrRoCfg [] isCryptoPcB 6 (mkR 0x6001_2eee#32)).map (fun s =>
      !s.done && (s.pc == 0x6001_3dfc#32) && (s.regs.get .sp == .lit spF) &&
      (s.regs.get .ra == .lit 0x6001_2f04#32) && (s.regs.get .a0 == .lit (spF + 3976#32)) &&
      (s.regs.get .a2 == .lit 64#32) && (s.regs.get .s5 == .symCal .s5) &&
      (s.regs.get .s8 == .symCal .s8) && vaCheckCalPres s) = some true := by cases isPh <;> decide
    have h4cDec : (avRun vaVrRoCfg [] isCryptoPcB 5 (mkR 0x6001_2f04#32)).map (fun s =>
      !s.done && (s.pc == 0x6001_3dfc#32) && (s.regs.get .sp == .lit spF) &&
      (s.regs.get .ra == .lit 0x6001_2f14#32) && (s.regs.get .a0 == .lit (spF + 624#32)) &&
      (s.regs.get .a2 == .lit 64#32) && (s.regs.get .s5 == .symCal .s5) &&
      (s.regs.get .s8 == .symCal .s8) && vaCheckCalPres s) = some true := by cases isPh <;> decide
    have h4dDec : (avRun vaVrRoCfg [] isCryptoPcB 5 (mkR 0x6001_2f14#32)).map (fun s =>
      !s.done && (s.pc == 0x6001_3dfc#32) && (s.regs.get .sp == .lit spF) &&
      (s.regs.get .ra == .lit 0x6001_2f24#32) && (s.regs.get .a0 == .lit (spF + 880#32)) &&
      (s.regs.get .a2 == .lit 64#32) && (s.regs.get .s5 == .symCal .s5) &&
      (s.regs.get .s8 == .symCal .s8) && vaCheckCalPres s) = some true := by cases isPh <;> decide
    have hMsStep : ∀ (n : Nat) (pc0 retPc dst : BitVec 32) (sA : AvState) (st0 : MmioState 32),
        FiveCoreRealMemInv x st0.mach.data.dmem → st0.mach.pc = pc64 pc0 →
        st0.mach.data.regs.get .sp = spF →
        avRun vaVrRoCfg [] isCryptoPcB n (mkR pc0) = some sA →
        (!sA.done && (sA.pc == 0x6001_3dfc#32) && (sA.regs.get .sp == .lit spF) &&
         (sA.regs.get .ra == .lit retPc) && (sA.regs.get .a0 == .lit dst) &&
         (sA.regs.get .a2 == .lit 64#32) && (sA.regs.get .s5 == .symCal .s5) &&
         (sA.regs.get .s8 == .symCal .s8) && vaCheckCalPres sA) = true →
        retPc.toNat % 2 = 0 → dst.toNat % 4 = 0 → InSramSpan dst 64 →
        SpansDisj dst 64 spF 0 →
        ∃ n' st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n' st0 st' ∧
          st'.mmioLog = st0.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
          NonSramEq st0.mach.data.dmem st'.mach.data.dmem ∧
          st'.mach.pc = pc64 retPc ∧ st'.mach.data.regs.get .sp = spF ∧
          (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st0.mach.data.regs.get r) ∧
          (∀ a : BitVec 32, (a.toNat < dst.toNat ∨ dst.toNat + 64 ≤ a.toNat) →
            st'.mach.data.dmem.get? a = st0.mach.data.dmem.get? a) := by
      intro n pc0 retPc dst sA st0 hI hP hS hRun hChk hRaA hDAl hDSr hDDj
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hChk
      rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨hAD, hAPc⟩, hASp⟩, hARa⟩, hAA0⟩, hAA2⟩, hAS5⟩, hAS8⟩, hACal⟩
      obtain ⟨na, sta, hBa, hLa, hIa, hNsa, hDa, hPa, hMa⟩ :=
        va_run_ro_steps env n _ sA st0 hI hP rfl hAD (fun i => vc_tree4_get_leaf _ 6 i)
          (hMkM _ st0 hS) hRun
      obtain ⟨hSpa, hCala⟩ := hCalAll sA _ _ hACal hAS5 hAS8 hASp hS hMa
      obtain ⟨nm, stm, hBm, hLm, hIm, hNsm, hPm, hSpm, hCalm, hOutm⟩ :=
        av_memset_aligned_sound env sta spF retPc (some (dst, 64)) hIa (by rw [hPa, hAPc]; rfl)
          (by rw [hSpa]; simp [avMemsetAlSummary]) (by cases isPh <;> decide) (by decide)
          (by cases isPh <;> exact ⟨by decide, by decide⟩)
          (by have h := hMa .ra; rw [hARa] at h; exact h) hRaA
          (by
            simp only [avMemsetAlSummary, Bool.false_eq_true, ↓reduceIte]
            have h0 : sta.mach.data.regs.get .a0 = dst := by
              have h := hMa .a0; rw [hAA0] at h; exact h
            have h2 : sta.mach.data.regs.get .a2 = 64#32 := by
              have h := hMa .a2; rw [hAA2] at h; exact h
            exact ⟨64, by decide, by decide, h2, by rw [h0], by rw [h0]; exact hDAl,
              by rw [h0]; exact hDSr, by rw [h0]; exact hDDj⟩)
      change stm.mach.data.regs.get .sp = spF + 0#32 at hSpm; rw [BitVec.add_zero] at hSpm
      exact ⟨_, stm, vc_b_tr hBa hBm, hLm.trans hLa, hIm, nonSramEq_trans hNsa hNsm, hPm, hSpm,
        fun r hr => (hCalm r hr).trans (hCala r hr),
        fun a hOut =>
          (hOutm a (Nat.lt_or_ge a.toNat spF.toNat) hOut).trans (hDa a)⟩
    cases h4b : avRun vaVrRoCfg [] isCryptoPcB 6 (mkR 0x6001_2eee#32) with
    | none => rw [h4b] at h4bDec; cases h4bDec
    | some s4b =>
      rw [h4b] at h4bDec; simp only [Option.map_some, Option.some.injEq] at h4bDec
      obtain ⟨n4b, st4b, hB4b, hL4b, hInv4b, hNs4b, hPc4b, hSp4b, hCal4b, hOut4b⟩ :=
        hMsStep 6 0x6001_2eee#32 0x6001_2f04#32 (spF +
          3976#32) s4b stM1 hInvM1 hPcM1 hSpM1' h4b h4bDec
          (by decide) (by cases isPh <;> decide) (by cases isPh <;> exact ⟨by decide, by decide⟩)
          (Or.inr (by cases isPh <;> decide))
      cases h4c : avRun vaVrRoCfg [] isCryptoPcB 5 (mkR 0x6001_2f04#32) with
      | none => rw [h4c] at h4cDec; cases h4cDec
      | some s4c =>
        rw [h4c] at h4cDec; simp only [Option.map_some, Option.some.injEq] at h4cDec
        obtain ⟨n4c, st4c, hB4c, hL4c, hInv4c, hNs4c, hPc4c, hSp4c, hCal4c, hOut4c⟩ :=
          hMsStep 5 0x6001_2f04#32 0x6001_2f14#32 (spF +
            624#32) s4c st4b hInv4b hPc4b hSp4b h4c h4cDec
            (by decide) (by cases isPh <;> decide) (by cases isPh <;> exact ⟨by decide, by decide⟩)
            (Or.inr (by cases isPh <;> decide))
        cases h4d : avRun vaVrRoCfg [] isCryptoPcB 5 (mkR 0x6001_2f14#32) with
        | none => rw [h4d] at h4dDec; cases h4dDec
        | some s4d =>
          rw [h4d] at h4dDec; simp only [Option.map_some, Option.some.injEq] at h4dDec
          obtain ⟨n4d, st4d, hB4d, hL4d, hInv4d, hNs4d, hPc4d, hSp4d, hCal4d, hOut4d⟩ :=
            hMsStep 5 0x6001_2f14#32 0x6001_2f24#32 (spF +
              880#32) s4d st4c hInv4c hPc4c hSp4c h4d h4dDec
              (by decide) (by cases isPh <;> decide) (by
                cases isPh <;> exact ⟨by decide,
                by decide⟩)
              (Or.inr (by cases isPh <;> decide))
          have hKeep4d : ∀ a : BitVec 32,
              (a.toNat < 0x611f_c000 ∨ (spF.toNat + 2416 ≤ a.toNat ∧ a.toNat < spF.toNat + 2584) ∨
               (spF + 4140#32).toNat ≤ a.toNat) →
              st4d.mach.data.dmem.get? a = stM1.mach.data.dmem.get? a := fun a hA => by
            have hSpLo : 0x611f_c000 ≤ spF.toNat := by cases isPh <;> decide
            have h3976 : (spF + 3976#32).toNat = spF.toNat + 3976 := by cases isPh <;> decide
            have h624 : (spF + 624#32).toNat = spF.toNat + 624 := by cases isPh <;> decide
            have h880 : (spF + 880#32).toNat = spF.toNat + 880 := by cases isPh <;> decide
            have h4140 : (spF + 4140#32).toNat = spF.toNat + 4140 := by cases isPh <;> decide
            have hO4d : a.toNat < (spF + 880#32).toNat ∨ (spF + 880#32).toNat + 64 ≤ a.toNat := by
              refine va_out_mid hA ?_ (Or.inl ?_) ?_
              · rw [h880]; exact Nat.le_trans hSpLo (Nat.le_add_right _ 880)
              · rw [h880, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
              · rw [h880, h4140, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
            have hO4c : a.toNat < (spF + 624#32).toNat ∨ (spF + 624#32).toNat + 64 ≤ a.toNat := by
              refine va_out_mid hA ?_ (Or.inl ?_) ?_
              · rw [h624]; exact Nat.le_trans hSpLo (Nat.le_add_right _ 624)
              · rw [h624, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
              · rw [h624, h4140, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
            have hO4b : a.toNat < (spF + 3976#32).toNat ∨ (spF + 3976#32).toNat + 64 ≤ a.toNat := by
              refine va_out_mid hA ?_ (Or.inr ?_) ?_
              · rw [h3976]; exact Nat.le_trans hSpLo (Nat.le_add_right _ 3976)
              · rw [h3976]; exact Nat.add_le_add_left (by decide) _
              · rw [h3976, h4140, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
            exact (hOut4d a hO4d).trans ((hOut4c a hO4c).trans (hOut4b a hO4b))
          have hS7_4d : st4d.mach.data.regs.get .s7 = spF + 2416#32 := by
            rw [hCal4d .s7 (by simp [rvCalleeSaved]), hCal4c .s7 (by simp [rvCalleeSaved]),
                hCal4b .s7 (by simp [rvCalleeSaved]), hCalM1 .s7 (by simp [rvCalleeSaved]),
                hCal4a .s7 (by simp [rvCalleeSaved]), hR1, hS7]
          have hByte4d : st4d.mach.data.dmem.get? (spF + 2416#32 + 160#32) = some b2 := by
            have hA : spF.toNat + 2416 ≤ (spF + 2416#32 + 160#32).toNat ∧
                (spF + 2416#32 + 160#32).toNat < spF.toNat + 2584 := by cases isPh <;> decide
            rw [hKeep4d _ (Or.inr (Or.inl hA)), hCpM1 160 (by decide), hD4a]
            have h168 : spF + 8#32 + BitVec.ofNat 32 160 = spF + 168#32 := by cases isPh <;> decide
            rw [h168]; exact hByte1
          obtain ⟨stF, hStF, hLF, hPcF, hDF, hRF⟩ := vc_step_lbu env hPc4d hdLbu
            (by rw [hS7_4d]; exact va_loadByte_of_get? hByte4d)
          have hBAll := vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr
            (vc_boot0_step_avoids hPc (by decide) hSt1) hB4a) hBM1) hB4b) hB4c)
            (vc_b_tr hB4d (vc_boot0_step_avoids hPc4d (by decide) hStF))
          have hNsAll : NonSramEq st.mach.data.dmem stF.mach.data.dmem :=
            nonSramEq_trans hNs1 (nonSramEq_trans hNs4a (nonSramEq_trans hNsM1
              (nonSramEq_trans hNs4b (nonSramEq_trans hNs4c (by rw [hDF]; exact hNs4d)))))
          refine ⟨_, stF, hBAll,
            by rw [hLF, hL4d, hL4c, hL4b, hLM1, hL4a, hL1],
            hDF.symm ▸ hInv4d, hNsAll,
            hPcF, by rw [hRF, regFile_get_set_of_ne _ (by decide), hSp4d],
            by rw [hRF, regFile_get_set_same _ (by decide)]; cases isPh <;> decide,
            ?_, ?_, ?_⟩
          · intro r hr
            have hIn : r ∈ rvCalleeSaved := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rvCalleeSaved]
            have hNe : r ≠ .s5 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            rw [hRF, regFile_get_set_of_ne _ hNe.symm, hCal4d r hIn, hCal4c r hIn,
                hCal4b r hIn, hCalM1 r hIn, hCal4a r hIn, hR1]
          · intro p hp
            have hPj : p.1 < 7 := by
              simp only [vaSeg3Hdr, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            rw [← hHdr p hp, hDF]
            apply va_loadWord_of_bytes; intro j hj
            have hP4 : 4 * p.1 + j < 28 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
                (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_sub_one_of_lt hPj)) 4)
            have hA : spF.toNat +
              2416 ≤ (spF + 2416#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat ∧
                (spF + 2416#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j).toNat < spF.toNat +
                  2584 := by
              have h1 : (spF + 2416#32).toNat = spF.toNat + 2416 := by cases isPh <;> decide
              have hNw : spF.toNat + 2584 < 2 ^ 32 := by cases isPh <;> decide
              have hTo := va_bv32_add2 h1 (by
                rw [Nat.add_assoc (spF.toNat + 2416), Nat.add_assoc spF.toNat]
                exact Nat.lt_trans (Nat.add_lt_add_left (Nat.add_lt_add_left hP4 2416) _)
                  (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hNw))
              rw [hTo]
              exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
                by rw [Nat.add_assoc (spF.toNat + 2416), Nat.add_assoc spF.toNat]
                   exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hP4 2416) _)
                     (Nat.add_le_add_left (by decide) _)⟩
            rw [hKeep4d _ (Or.inr (Or.inl hA))]
            have hEq1 : spF + 2416#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j =
                spF + 2416#32 + BitVec.ofNat 32 (4 * p.1 + j) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have hEq2 : spF + 8#32 + BitVec.ofNat 32 (4 * p.1) + BitVec.ofNat 32 j =
                spF + 8#32 + BitVec.ofNat 32 (4 * p.1 + j) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [hEq1, hEq2, hCpM1 (4 * p.1 + j) (Nat.lt_trans hP4 (by decide)), hD4a]
            apply hOut1; intro hC
            have hN := congrArg BitVec.toNat hC
            have h1 : (spF + 8#32).toNat = spF.toNat + 8 := by cases isPh <;> decide
            have h2 : (spF + 168#32).toNat = spF.toNat + 168 := by cases isPh <;> decide
            have hNw : spF.toNat + 176 < 2 ^ 32 := by cases isPh <;> decide
            have hNw32 : (spF + 8#32).toNat + (4 * p.1 + j) < 2 ^ 32 := by
              rw [h1, Nat.add_assoc]
              exact Nat.lt_trans (Nat.add_lt_add_left (Nat.add_lt_add_left hP4 8) _)
                (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hNw)
            rw [vc_bv32_add_ofNat hNw32, h1, h2] at hN
            exact Nat.ne_of_lt (by
              rw [Nat.add_assoc]
              exact Nat.add_lt_add_left (Nat.lt_trans (Nat.add_lt_add_left hP4 8) (by decide)) _) hN
          · intro a hOut
            change a.toNat < 0x611f_c000 ∨ (spF + 4140#32).toNat ≤ a.toNat at hOut
            have hSpLo : 0x611f_c000 ≤ (spF - 16#32).toNat := by cases isPh <;> decide
            have hSpMc : (spF - 16#32).toNat + 16 = spF.toNat := by cases isPh <;> decide
            have h2416 : (spF + 2416#32).toNat = spF.toNat + 2416 := by cases isPh <;> decide
            have h4140 : (spF + 4140#32).toNat = spF.toNat + 4140 := by cases isPh <;> decide
            have hSb : (spF + 168#32).toNat = spF.toNat + 168 := by cases isPh <;> decide
            rw [hDF, hKeep4d a (by rcases hOut with h | h; exact Or.inl h; exact Or.inr (Or.inr h))]
            have hOutSp : a.toNat < (spF - 16#32).toNat ∨ (spF - 16#32).toNat + 16 ≤ a.toNat := by
              refine va_out_sub hOut hSpLo ?_; rw [hSpMc, h4140]; exact Nat.le_add_right _ 4140
            have hOut2416 :
                a.toNat < (spF + 2416#32).toNat ∨ (spF + 2416#32).toNat + 168 ≤ a.toNat := by
              refine va_out_sub hOut ?_ ?_
              · rw [h2416]; exact Nat.le_trans hSpLo
                  (by rw [← hSpMc, Nat.add_assoc]; exact Nat.le_add_right _ _)
              · rw [h2416, h4140, Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _
            rw [hOutM1 a hOutSp hOut2416, hD4a]
            apply hOut1; intro hEq; have hN := congrArg BitVec.toNat hEq; rw [hSb] at hN
            rcases hOut with h | h
            · exact Nat.not_lt.mpr (Nat.le_trans hSpLo
                (by rw [← hSpMc, Nat.add_assoc]; exact Nat.le_add_right _ _)) (hN ▸ h)
            · rw [h4140] at h; rw [hN] at h
              exact Nat.not_lt.mpr h (Nat.add_lt_add_left (by decide) _)

private def vaVrProCfg : AvCfg :=
  { stkBytes := 256, argSize := fun _ => 0, argWritable := fun _ => false,
    argAlign4 := fun _ => false }

private def vaVrProInit (isPh : Bool) : AvState :=
  ⟨0x6001_2cfe#32, false,
   (((avRegsInit 256 (.lit (vaVrOut isPh)) (.lit 0x611f_f5c4#32) (.lit (vaVrSig isPh)))
     |>.set .a3 (.lit (if isPh then 1#32 else 0#32)))
     |>.set .a4 (.lit (vaVrMsg isPh)))
     |>.set .a5 (.lit (vaVrLen isPh)), .leaf .unk⟩

private def vaVrProSlots : List (Nat × Reg) :=
  vrSavedCalSlots.map fun (idx, r) => (idx - 1832, r)

private theorem vr_prologue_avoid (env : MmioEnv 32) {x : BitVec 32} (isPh : Bool)
    (st : MmioState 32) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_2cfe#32)
    (hSp : st.mach.data.regs.get .sp = vaVrSp isPh)
    (hRa : st.mach.data.regs.get .ra = vaVrRa isPh)
    (hA0 : st.mach.data.regs.get .a0 = vaVrOut isPh)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f5c4#32)
    (hA2 : st.mach.data.regs.get .a2 = vaVrSig isPh)
    (hA3 : st.mach.data.regs.get .a3 = if isPh then 1#32 else 0#32)
    (hA4 : st.mach.data.regs.get .a4 = vaVrMsg isPh)
    (hA5 : st.mach.data.regs.get .a5 = vaVrLen isPh) :
    ∃ n st', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 0x6001_2d1a#32 ∧ st'.mach.data.regs.get .sp = vaVrSp isPh - 256#32 ∧
      st'.mach.data.regs.get .a0 = vaVrOut isPh ∧ st'.mach.data.regs.get .a1 = 0x611f_f5c4#32 ∧
      st'.mach.data.regs.get .a2 = vaVrSig isPh ∧
      st'.mach.data.regs.get .a3 = (if isPh then 1#32 else 0#32) ∧
      st'.mach.data.regs.get .a4 = vaVrMsg isPh ∧ st'.mach.data.regs.get .a5 = vaVrLen isPh ∧
      Mem.loadInt st'.mach.data.dmem (vaVrSpBase isPh + 7580#32) 4 =
        some ((vaVrRa isPh).toNat : Int) ∧
      (∀ p ∈ vrSavedCalSlots,
        Mem.loadInt st'.mach.data.dmem (vaVrSpBase isPh + BitVec.ofNat 32 (4 * p.1)) 4 =
          some ((st.mach.data.regs.get p.2).toNat : Int)) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ (vaVrSp isPh).toNat ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spPro := vaVrSp isPh - 256#32
  let e : AvEnv :=
    { spBase := spPro, stkBytes := 256, ra := vaVrRa isPh, rf0 := st.mach.data.regs
    , argBase := fun _ => 0#32, argSize := fun _ => 0
    , argWritable := fun _ => false, argAlign4 := fun _ => false }
  have hE : AvEnvValid e :=
    ⟨by change spPro.toNat % 4 = 0; cases isPh <;> decide,
     by change 256 % 4 = 0; decide, by change 256 ≤ 16384; decide,
     ⟨by change SRAM_BASE.toNat ≤ spPro.toNat; cases isPh <;> decide,
      by change spPro.toNat + 256 ≤ SRAM_TOP.toNat; cases isPh <;> decide⟩,
     by change (vaVrRa isPh).toNat % 2 = 0; cases isPh <;> decide,
     fun _ _ h => by simp [e] at h⟩
  have hM0 : AvStateMatches e (vaVrProInit isPh) st := by
    have hG : ∀ r : Reg, (vaVrProInit isPh).regs.get r = match r with
      | .x0 => .lit 0#32 | .x1 => .symRa | .x2 => .spOff 256
      | .x8 => .symCal .s0 | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3
      | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7
      | .x24 => .symCal .s8 | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11
      | .x10 => .lit (vaVrOut isPh) | .x11 => .lit 0x611f_f5c4#32 | .x12 => .lit (vaVrSig isPh)
      | .x13 => .lit (if isPh then 1#32 else 0#32) | .x14 => .lit (vaVrMsg isPh)
      | .x15 => .lit (vaVrLen isPh) | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa
    | x2 => exact ⟨by change 256 ≤ 256; decide,
        by change st.mach.data.regs.get .sp = spPro + 256#32; rw [hSp]; cases isPh <;> decide⟩
    | x10 => exact hA0 | x11 => exact hA1 | x12 => exact hA2
    | x13 => exact hA3 | x14 => exact hA4 | x15 => exact hA5
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have hDec : (avRun vaVrProCfg [] isCryptoPcB 14 (vaVrProInit isPh)).map (fun s =>
      !s.done && (s.pc == 0x6001_2d1a#32) && (s.regs.get .sp == .spOff 0) &&
      (s.regs.get .a0 == .lit (vaVrOut isPh)) && (s.regs.get .a1 == .lit 0x611f_f5c4#32) &&
      (s.regs.get .a2 == .lit (vaVrSig isPh)) &&
      (s.regs.get .a3 == .lit (if isPh then 1#32 else 0#32)) &&
      (s.regs.get .a4 == .lit (vaVrMsg isPh)) && (s.regs.get .a5 == .lit (vaVrLen isPh)) &&
      (s.stk.get 6 63 == .symRa) &&
      (vaVrProSlots.all fun p => s.stk.get 6 p.1 == .symCal p.2)) = some true := by
    cases isPh <;> decide
  cases hR : avRun vaVrProCfg [] isCryptoPcB 14 (vaVrProInit isPh) with
  | none => rw [hR] at hDec; cases hDec
  | some sP =>
    rw [hR] at hDec
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, List.all_eq_true] at hDec
    rcases hDec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hPcP⟩, hSpP⟩, hA0P⟩, hA1P⟩, hA2P⟩, hA3P⟩, hA4P⟩, hA5P⟩, hRaS⟩,
      hCalS⟩
    obtain ⟨nP, stP, hBP, hLP, hInvP, hNsP, hPresP, hMP⟩ :=
      avRun_sound env hE (fun _ h => by cases h) 14 hInv hM0 hR
    refine ⟨nP, stP, hBP, hLP, hInvP, hNsP,
      by have h := hMP.1; rw [hD, hPcP] at h; exact h,
      by have h := hMP.2.1 .sp; rw [hSpP] at h; simpa [e] using h.2,
      by have h := hMP.2.1 .a0; rw [hA0P] at h; exact h,
      by have h := hMP.2.1 .a1; rw [hA1P] at h; exact h,
      by have h := hMP.2.1 .a2; rw [hA2P] at h; exact h,
      by have h := hMP.2.1 .a3; rw [hA3P] at h; exact h,
      by have h := hMP.2.1 .a4; rw [hA4P] at h; exact h,
      by have h := hMP.2.1 .a5; rw [hA5P] at h; exact h, ?_, ?_, ?_⟩
    · have h := hMP.2.2 63 (by change 4 * 63 + 4 ≤ 256; decide) (by rw [hRaS]; decide)
      rw [hRaS] at h; rcases h with ⟨v, hL, hV⟩; subst hV
      have hEq : spPro + BitVec.ofNat 32 (4 * 63) = vaVrSpBase isPh + 7580#32 := by
        cases isPh <;> decide
      rwa [← hEq]
    · intro p hp
      have hIn : (p.1 - 1832, p.2) ∈ vaVrProSlots := List.mem_map.mpr ⟨p, hp, rfl⟩
      have hSlot := hCalS (p.1 - 1832, p.2) hIn
      have hLt : 4 * (p.1 - 1832) + 4 ≤ 256 := by
        simp only [vrSavedCalSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h := hMP.2.2 (p.1 - 1832) hLt (by rw [hSlot]; intro h; cases h)
      rw [hSlot] at h; rcases h with ⟨v, hL, hV⟩; rw [hV] at hL
      have hEq : spPro + BitVec.ofNat 32 (4 * (p.1 - 1832)) =
          vaVrSpBase isPh + BitVec.ofNat 32 (4 * p.1) := by
        simp only [vrSavedCalSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases isPh <;> decide
      rwa [← hEq]
    · intro a hOut
      have hB1 : 0x611f_c000 ≤ spPro.toNat := by cases isPh <;> decide
      have hB2 : spPro.toNat + 256 = (vaVrSp isPh).toNat := by cases isPh <;> decide
      exact hPresP a (va_out_sub hOut hB1 (hB2 ▸ Nat.le_refl _))
        (fun _ _ hw => by simp [e] at hw)

private def vaSeg1Init (isPh : Bool) : RxState :=
  let r := ((((((RxRegs.empty.set .sp (some (vaVrSp isPh - 256#32)))
    |>.set .a0 (some (vaVrOut isPh)))
    |>.set .a1 (some 0x611f_f5c4#32)) |>.set .a2 (some (vaVrSig isPh)))
    |>.set .a3 (some (if isPh then 1#32 else 0#32)))
    |>.set .a4 (some (vaVrMsg isPh))) |>.set .a5 (some (vaVrLen isPh))
  ⟨0x6001_2d1a#32, 0, r, .leaf none, .leaf none⟩

private def vaSeg3Init (isPh : Bool) : RxState :=
  let spF := vaVrSpF isPh
  let r := (((((((((RxRegs.empty.set .sp (some spF))
    |>.set .s0 (some (if isPh then 0x62#32 else 0x40#32)))
    |>.set .s1 (some (if isPh then 0x22#32 else 0#32)))
    |>.set .s2 (some (vaVrOut isPh)))
    |>.set .s3 (some (if isPh then 0x611f_ec1c#32 else 0x611f_ebbc#32)))
    |>.set .s4 (some (vaVrMsg isPh))) |>.set .s5 (some (vaVrSig isPh)))
    |>.set .s6 (some (vaVrLen isPh))) |>.set .s7 (some (spF + 2416#32)))
    |>.set .s8 (some 0x611f_f5c4#32)
  let baseIdx := (spF.toNat + 8 - 0x611f_c000) / 4
  ⟨0x6001_2e0a#32, 0, r, .leaf none,
   vaWordsHi (vaSeg1Hdr.map fun (j, v) => (baseIdx + j, v))⟩

private def vaSeg5Init (isPh : Bool) : RxState :=
  let spF := vaVrSpF isPh
  let r := (((((((((RxRegs.empty.set .sp (some spF))
    |>.set .s0 (some (if isPh then 0x22#32 else 0x05#32)))
    |>.set .s1 (some (if isPh then 0x611f_f352#32 else 0x6100_6068#32)))
    |>.set .s2 (some (vaVrOut isPh)))
    |>.set .s3 (some (if isPh then 0x611f_ec1c#32 else 0x611f_ebbc#32)))
    |>.set .s4 (some (if isPh then 0x611f_f352#32 else 0x6100_6068#32)))
    |>.set .s5 (some (if isPh then 0x22#32 else 0x05#32)))
    |>.set .s6 (some (if isPh then 0x22#32 else 0x05#32)))
    |>.set .s7 (some (spF + 2416#32))) |>.set .s8 (some 0x611f_f5c4#32)
  let baseIdx := (spF.toNat + 2416 - 0x611f_c000) / 4
  ⟨0x6001_2f28#32, 0, r, .leaf none,
   vaWordsHi (vaSeg3Hdr.map fun (j, v) => (baseIdx + j, v))⟩

private def vaCheckSeg1 (isPh : Bool) (p : RxState × RxMmioSummary) : Bool :=
  let s := p.1; let spF := vaVrSpF isPh
  let baseIdx := (spF.toNat + 2416 - 0x611f_c000) / 4
  (s.pc == 0x6001_2dcc#32) && (s.regs.get .sp == some spF) &&
  (s.regs.get .a0 == some (if isPh then 0x62#32 else 0x40#32)) &&
  (s.regs.get .s1 == some (if isPh then 0x22#32 else 0#32)) &&
  (s.regs.get .s2 == some (vaVrOut isPh)) &&
  (s.regs.get .s3 == some (if isPh then 0x611f_ec1c#32 else 0x611f_ebbc#32)) &&
  (s.regs.get .s4 == some (vaVrMsg isPh)) &&
  (s.regs.get .s5 == some (vaVrSig isPh)) &&
  (s.regs.get .s6 == some (vaVrLen isPh)) &&
  (s.regs.get .s7 == some (spF + 2416#32)) &&
  (s.regs.get .s8 == some 0x611f_f5c4#32) &&
  (vaSeg1Hdr.all fun (j, v) => s.sramHi.get 6 (baseIdx + j) == some v) &&
  (p.2 == ⟨1, 0, false, false⟩)

private def vaCheckSeg3 (isPh : Bool) (p : RxState × RxMmioSummary) : Bool :=
  let s := p.1; let spF := vaVrSpF isPh
  let baseIdx := (spF.toNat + 8 - 0x611f_c000) / 4
  (s.pc == 0x6001_2ed4#32) && (s.regs.get .sp == some spF) &&
  (s.regs.get .s0 == some (if isPh then 0x22#32 else 0x05#32)) &&
  (s.regs.get .s1 == some (if isPh then 0x611f_f352#32 else 0x6100_6068#32)) &&
  (s.regs.get .s2 == some (vaVrOut isPh)) &&
  (s.regs.get .s3 == some (if isPh then 0x611f_ec1c#32 else 0x611f_ebbc#32)) &&
  (s.regs.get .s4 == some (if isPh then 0x611f_f352#32 else 0x6100_6068#32)) &&
  (s.regs.get .s6 == some (if isPh then 0x22#32 else 0x05#32)) &&
  (s.regs.get .s7 == some (spF + 2416#32)) &&
  (s.regs.get .s8 == some 0x611f_f5c4#32) &&
  (vaSeg3Hdr.all fun (j, v) => s.sramHi.get 6 (baseIdx + j) == some v) &&
  (p.2 == ⟨0, 0, false, false⟩)

private def vaCheckSeg5 (isPh : Bool) (p : RxState × RxMmioSummary) : Bool :=
  let s := p.1; let spF := vaVrSpF isPh
  (s.pc == 0x6001_311a#32) && (s.regs.get .sp == some spF) &&
  (s.regs.get .s1 == some (spF + 3976#32)) &&
  (s.regs.get .s2 == some (vaVrOut isPh)) &&
  (s.regs.get .s7 == some (spF + 2416#32)) &&
  (p.2 == ⟨0, 16, true, true⟩)

private theorem vaSeg1_ph_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 (vaVrSpF true + 4140#32).toNat 0 0 []
      569 (vaSeg1Init true) ⟨0, 0, false, false⟩).map (vaCheckSeg1 true) = some true :=
  vaRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem vaSeg1_st_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 (vaVrSpF false + 4140#32).toNat 0 0 []
      294 (vaSeg1Init false) ⟨0, 0, false, false⟩).map (vaCheckSeg1 false) = some true :=
  vaRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem vaSeg3_ph_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 (vaVrSpF true + 4140#32).toNat 0 0 []
      608 (vaSeg3Init true) ⟨0, 0, false, false⟩).map (vaCheckSeg3 true) = some true :=
  vaRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem vaSeg3_st_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 (vaVrSpF false + 4140#32).toNat 0 0 []
      438 (vaSeg3Init false) ⟨0, 0, false, false⟩).map (vaCheckSeg3 false) = some true :=
  vaRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem vaSeg5_ph_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 (vaVrSpF true + 4140#32).toNat 0 0 []
      758 (vaSeg5Init true) ⟨0, 0, false, false⟩).map (vaCheckSeg5 true) = some true :=
  vaRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem vaSeg5_st_rfl (x : BitVec 32) :
    (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 (vaVrSpF false + 4140#32).toNat 0 0 []
      783 (vaSeg5Init false) ⟨0, 0, false, false⟩).map (vaCheckSeg5 false) = some true :=
  vaRxRunFrameNoSeed_map x _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)

private theorem va_seg1_idx_2416 (isPh : Bool) (p : Nat × BitVec 32) (hp : p ∈ vaSeg1Hdr) :
    ((vaVrSpF isPh).toNat + 2416 - 0x611f_c000) / 4 + p.1 < 4096 ∧
    RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (((vaVrSpF isPh).toNat + 2416 - 0x611f_c000) / 4 + p.1))
      = vaVrSpF isPh + 2416#32 + BitVec.ofNat 32 (4 * p.1) := by
  simp only [vaSeg1Hdr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases isPh <;> exact ⟨by decide, by decide⟩

private theorem va_seg1_idx_8 (isPh : Bool) (p : Nat × BitVec 32) (hp : p ∈ vaSeg1Hdr) :
    ((vaVrSpF isPh).toNat + 8 - 0x611f_c000) / 4 + p.1 < 4096 ∧
    RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (((vaVrSpF isPh).toNat + 8 - 0x611f_c000) / 4 + p.1))
      = vaVrSpF isPh + 8#32 + BitVec.ofNat 32 (4 * p.1) := by
  simp only [vaSeg1Hdr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases isPh <;> exact ⟨by decide, by decide⟩

private theorem va_seg3_idx_8 (isPh : Bool) (p : Nat × BitVec 32) (hp : p ∈ vaSeg3Hdr) :
    ((vaVrSpF isPh).toNat + 8 - 0x611f_c000) / 4 + p.1 < 4096 ∧
    RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (((vaVrSpF isPh).toNat + 8 - 0x611f_c000) / 4 + p.1))
      = vaVrSpF isPh + 8#32 + BitVec.ofNat 32 (4 * p.1) := by
  simp only [vaSeg3Hdr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases isPh <;> exact ⟨by decide, by decide⟩

private theorem va_seg3_idx_2416 (isPh : Bool) (p : Nat × BitVec 32) (hp : p ∈ vaSeg3Hdr) :
    ((vaVrSpF isPh).toNat + 2416 - 0x611f_c000) / 4 + p.1 < 4096 ∧
    RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * (((vaVrSpF isPh).toNat + 2416 - 0x611f_c000) / 4 + p.1))
      = vaVrSpF isPh + 2416#32 + BitVec.ofNat 32 (4 * p.1) := by
  simp only [vaSeg3Hdr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases isPh <;> exact ⟨by decide, by decide⟩

private theorem va_vrSavedCalSlots_bounds (isPh : Bool) (p : Nat × Reg) (hp : p ∈ vrSavedCalSlots) :
    (vaVrSpF isPh + 4140#32).toNat ≤ (vaVrSpBase isPh + BitVec.ofNat 32 (4 * p.1)).toNat ∧
    (vaVrSpBase isPh + BitVec.ofNat 32 (4 * p.1)).toNat + 4 < 2 ^ 32 := by
  simp only [vrSavedCalSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases isPh <;> exact ⟨by decide, by decide⟩

public theorem verify_raw_avoid (env : MmioEnv 32) {x : BitVec 32} (isPh : Bool)
    (hMsg : List UInt8) (st : MmioState 32) (hCh : VaChReady env)
    (hDig : EnvDigestFrom st.tick env hMsg) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_2cfe#32)
    (hSp : st.mach.data.regs.get .sp = vaVrSp isPh)
    (hRa : st.mach.data.regs.get .ra = vaVrRa isPh)
    (hA0 : st.mach.data.regs.get .a0 = vaVrOut isPh)
    (hA1 : st.mach.data.regs.get .a1 = 0x611f_f5c4#32)
    (hA2 : st.mach.data.regs.get .a2 = vaVrSig isPh)
    (hA3 : st.mach.data.regs.get .a3 = if isPh then 1#32 else 0#32)
    (hA4 : st.mach.data.regs.get .a4 = vaVrMsg isPh)
    (hA5 : st.mach.data.regs.get .a5 = vaVrLen isPh) :
    ∃ n st' pfx, Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      Boot0NoBioMmio st st' ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 (vaVrRa isPh) ∧ st'.mach.data.regs.get .sp = vaVrSp isPh ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ 0x611f_f41c ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      st'.mmioLog = pfx ++ st.mmioLog ∧
      countOpt2Ifstart pfx = 1 ∧ countDigestReads pfx = 16 ∧
      CombohashReadsMatch pfx hMsg ∧
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32)
        (CombohashDriver.bytesU32LEAt (sha512 hMsg) 0) 32 ∈ pfx ∧
      MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
        (CombohashDriver.bytesU32LEAt (sha512 hMsg) 56) 32 ∈ pfx := by
  let spF := vaVrSpF isPh; let spBase := vaVrSpBase isPh; let hiB := (spF + 4140#32).toNat
  have hHiLt : hiB < 2 ^ 32 := by cases isPh <;> decide
  -- 0. 14-step prologue (`0x6001_2cfe → 0x6001_2d1a`)
  obtain ⟨nP, stP, hBP, hLP, hInvP, hNsP, hPcP, hSpP, hA0P, hA1P, hA2P, hA3P, hA4P, hA5P,
      hRaP, hCalP, hMemP⟩ :=
    vr_prologue_avoid env isPh st hInv hPc hSp hRa hA0 hA1 hA2 hA3 hA4 hA5
  -- 1. Seg 1 body (`569` / `294` steps)
  have hM1 : RxStateMatches stP.tick (vaSeg1Init isPh) stP :=
    ⟨hPcP, (Nat.add_zero _).symm,
     rxRegs_set_agrees_same .a5 _ (rxRegs_set_agrees_same .a4 _
       (rxRegs_set_agrees_same .a3 _ (rxRegs_set_agrees_same .a2 _
         (rxRegs_set_agrees_same .a1 _ (rxRegs_set_agrees_same .a0 _
           (rxRegs_set_agrees_same .sp _ (rxRegs_empty_agrees _) hSpP)
           hA0P) hA1P) hA2P) hA3P) hA4P) hA5P,
     va_sram_empty 7 _ _, va_sram_empty 6 _ _⟩
  have hTickP : stP.tick = st.tick + nP := boot0Steps_tick_eq hBP.1
  have hDigP : EnvDigestFrom stP.tick env hMsg := fun t ht j hj =>
    hDig t (Nat.le_trans (Nat.le_add_right _ _) (hTickP ▸ ht)) j hj
  have h1Dec : (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 hiB 0 0 []
      (if isPh then 569 else 294) (vaSeg1Init isPh) ⟨0, 0, false, false⟩).map
      (vaCheckSeg1 isPh) = some true := by
    cases isPh; exact vaSeg1_st_rfl x; exact vaSeg1_ph_rfl x
  cases hR1 : rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 hiB 0 0 []
      (if isPh then 569 else 294) (vaSeg1Init isPh) ⟨0, 0, false, false⟩ with
  | none => rw [hR1] at h1Dec; cases h1Dec
  | some p1 =>
    rcases p1 with ⟨s1, acc1⟩
    rw [hR1] at h1Dec; simp only [Option.map_some, Option.some.injEq] at h1Dec
    obtain ⟨st1, pfx1, hB1, hInv1, hNs1, hNb1, hMS1, hMem1, _, hLog1, hO1, hD1, hMatch1, _, _⟩ :=
      va_rx_frame_chain env (by decide) hHiLt (va_chEnv_agrees hCh stP.tick) hDigP hInvP hM1 hR1
    unfold vaCheckSeg1 at h1Dec
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1Dec
    rcases h1Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1Pc, h1Sp⟩, h1A0⟩, h1S1⟩, h1S2⟩, h1S3⟩, h1S4⟩, h1S5⟩,
      h1S6⟩, h1S7⟩, h1S8⟩, h1Hdr⟩, h1Acc⟩
    -- 2. Seg 2 (`vr_seg2_avoid`)
    obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hPc2, hSp2, hS02, hCal2, hHdr2, hMem2⟩ :=
      vr_seg2_avoid env isPh st1 hInv1 (h1Pc ▸ hMS1.1) (hMS1.2.2.1 .sp _ h1Sp)
        (hMS1.2.2.1 .a0 _ h1A0) (hMS1.2.2.1 .s5 _ h1S5) (hMS1.2.2.1 .s7 _ h1S7)
        (hMS1.2.2.1 .s8 _ h1S8)
        (by
          intro p hp; have hP := h1Hdr p hp
          have ⟨hIdx, hEq⟩ := va_seg1_idx_2416 isPh p hp
          rw [← hEq]; exact hMS1.2.2.2.2 _ p.2 hIdx hP)
    -- 3. Seg 3 (`608` / `438` steps)
    have hM3 : RxStateMatches st2.tick (vaSeg3Init isPh) st2 := by
      refine ⟨hPc2, (Nat.add_zero _).symm, ?_, va_sram_empty 7 _ _, ?_⟩
      · exact rxRegs_set_agrees_same .s8 _ (rxRegs_set_agrees_same .s7 _
          (rxRegs_set_agrees_same .s6 _ (rxRegs_set_agrees_same .s5 _
            (rxRegs_set_agrees_same .s4 _ (rxRegs_set_agrees_same .s3 _
              (rxRegs_set_agrees_same .s2 _ (rxRegs_set_agrees_same .s1 _
                (rxRegs_set_agrees_same .s0 _ (rxRegs_set_agrees_same .sp _
                  (rxRegs_empty_agrees _) hSp2) hS02)
                ((hCal2 .s1 (by simp)).trans (hMS1.2.2.1 .s1 _ h1S1)))
                ((hCal2 .s2 (by simp)).trans (hMS1.2.2.1 .s2 _ h1S2)))
                ((hCal2 .s3 (by simp)).trans (hMS1.2.2.1 .s3 _ h1S3)))
                ((hCal2 .s4 (by simp)).trans (hMS1.2.2.1 .s4 _ h1S4)))
                ((hCal2 .s5 (by simp)).trans (hMS1.2.2.1 .s5 _ h1S5)))
                ((hCal2 .s6 (by simp)).trans (hMS1.2.2.1 .s6 _ h1S6)))
                ((hCal2 .s7 (by simp)).trans (hMS1.2.2.1 .s7 _ h1S7)))
                ((hCal2 .s8 (by simp)).trans (hMS1.2.2.1 .s8 _ h1S8))
      · apply va_sramAgrees_of_entries; intro p hp
        simp only [List.mem_map] at hp; rcases hp with ⟨⟨j, v⟩, hjv, rfl⟩
        have ⟨hIdx, hE⟩ := va_seg1_idx_8 isPh (j, v) hjv
        exact ⟨hIdx, by rw [hE]; exact hHdr2 (j, v) hjv⟩
    have hTick2 : st2.tick = stP.tick + ((if isPh then 569 else 294) + n2) :=
      boot0Steps_tick_eq (vc_b_tr hB1 hB2).1
    have hDig2 : EnvDigestFrom st2.tick env hMsg := fun t ht j hj =>
      hDigP t (Nat.le_trans (Nat.le_add_right _ _) (hTick2 ▸ ht)) j hj
    have h3Dec : (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 hiB 0 0 []
        (if isPh then 608 else 438) (vaSeg3Init isPh) ⟨0, 0, false, false⟩).map
        (vaCheckSeg3 isPh) = some true := by
      cases isPh; exact vaSeg3_st_rfl x; exact vaSeg3_ph_rfl x
    cases hR3 : rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 hiB 0 0 []
        (if isPh then 608 else 438) (vaSeg3Init isPh) ⟨0, 0, false, false⟩ with
    | none => rw [hR3] at h3Dec; cases h3Dec
    | some p3 =>
      rcases p3 with ⟨s3, acc3⟩
      rw [hR3] at h3Dec; simp only [Option.map_some, Option.some.injEq] at h3Dec
      obtain ⟨st3, pfx3, hB3, hInv3, hNs3, hNb3, hMS3, hMem3, _, hLog3, hO3, hD3, hMatch3, _, _⟩ :=
        va_rx_frame_chain env (by decide) hHiLt (va_chEnv_agrees hCh st2.tick) hDig2 hInv2 hM3 hR3
      unfold vaCheckSeg3 at h3Dec
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h3Dec
      rcases h3Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h3Pc, h3Sp⟩, h3S0⟩, h3S1⟩, h3S2⟩, h3S3⟩, h3S4⟩, h3S6⟩,
        h3S7⟩, h3S8⟩, h3Hdr⟩, h3Acc⟩
      -- 4. Seg 4 (`vr_seg4_avoid`)
      obtain ⟨n4, st4, hB4, hL4, hInv4, hNs4, hPc4, hSp4, hS54, hCal4, hHdr4, hMem4⟩ :=
        vr_seg4_avoid env isPh st3 hInv3 (h3Pc ▸ hMS3.1) (hMS3.2.2.1 .sp _ h3Sp)
          (hMS3.2.2.1 .s0 _ h3S0) (hMS3.2.2.1 .s7 _ h3S7)
          (by
            intro p hp; have hP := h3Hdr p hp
            have ⟨hIdx, hEq⟩ := va_seg3_idx_8 isPh p hp
            rw [← hEq]; exact hMS3.2.2.2.2 _ p.2 hIdx hP)
      -- 5. Seg 5 (`758` / `783` steps) → `0x6001_311a`
      have hM5 : RxStateMatches st4.tick (vaSeg5Init isPh) st4 := by
        refine ⟨hPc4, (Nat.add_zero _).symm, ?_, va_sram_empty 7 _ _, ?_⟩
        · exact rxRegs_set_agrees_same .s8 _ (rxRegs_set_agrees_same .s7 _
            (rxRegs_set_agrees_same .s6 _ (rxRegs_set_agrees_same .s5 _
              (rxRegs_set_agrees_same .s4 _ (rxRegs_set_agrees_same .s3 _
                (rxRegs_set_agrees_same .s2 _ (rxRegs_set_agrees_same .s1 _
                  (rxRegs_set_agrees_same .s0 _ (rxRegs_set_agrees_same .sp _
                    (rxRegs_empty_agrees _) hSp4)
                    ((hCal4 .s0 (by simp)).trans (hMS3.2.2.1 .s0 _ h3S0)))
                    ((hCal4 .s1 (by simp)).trans (hMS3.2.2.1 .s1 _ h3S1)))
                    ((hCal4 .s2 (by simp)).trans (hMS3.2.2.1 .s2 _ h3S2)))
                    ((hCal4 .s3 (by simp)).trans (hMS3.2.2.1 .s3 _ h3S3)))
                    ((hCal4 .s4 (by simp)).trans (hMS3.2.2.1 .s4 _ h3S4)))
                    hS54)
                    ((hCal4 .s6 (by simp)).trans (hMS3.2.2.1 .s6 _ h3S6)))
                    ((hCal4 .s7 (by simp)).trans (hMS3.2.2.1 .s7 _ h3S7)))
                    ((hCal4 .s8 (by simp)).trans (hMS3.2.2.1 .s8 _ h3S8))
        · apply va_sramAgrees_of_entries; intro p hp
          simp only [List.mem_map] at hp; rcases hp with ⟨⟨j, v⟩, hjv, rfl⟩
          have ⟨hIdx, hE⟩ := va_seg3_idx_2416 isPh (j, v) hjv
          exact ⟨hIdx, by rw [hE]; exact hHdr4 (j, v) hjv⟩
      have hTick4 : st4.tick = st2.tick + ((if isPh then 608 else 438) + n4) :=
        boot0Steps_tick_eq (vc_b_tr hB3 hB4).1
      have hDig4 : EnvDigestFrom st4.tick env hMsg := fun t ht j hj =>
        hDig2 t (Nat.le_trans (Nat.le_add_right _ _) (hTick4 ▸ ht)) j hj
      have h5Dec : (rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 hiB 0 0 []
          (if isPh then 758 else 783) (vaSeg5Init isPh) ⟨0, 0, false, false⟩).map
          (vaCheckSeg5 isPh) = some true := by
        cases isPh; exact vaSeg5_st_rfl x; exact vaSeg5_ph_rfl x
      cases hR5 : rxRunDirectFrame x vaChMmio isCryptoPcB 0x611f_c000 hiB 0 0 []
          (if isPh then 758 else 783) (vaSeg5Init isPh) ⟨0, 0, false, false⟩ with
      | none => rw [hR5] at h5Dec; cases h5Dec
      | some p5 =>
        rcases p5 with ⟨s5, acc5⟩
        rw [hR5] at h5Dec; simp only [Option.map_some, Option.some.injEq] at h5Dec
        obtain ⟨st5, pfx5, hB5, hInv5, hNs5, hNb5, hMS5, hMem5, _, hLog5, hO5, hD5, hMatch5,
            hS05, hS565⟩ :=
          va_rx_frame_chain env (by decide) hHiLt (va_chEnv_agrees hCh st4.tick) hDig4 hInv4 hM5 hR5
        unfold vaCheckSeg5 at h5Dec
        simp only [Bool.and_eq_true, beq_iff_eq] at h5Dec
        rcases h5Dec with ⟨⟨⟨⟨⟨h5Pc, h5Sp⟩, h5S1⟩, h5S2⟩, h5S7⟩, h5Acc⟩
        have hMem15 : ∀ a : BitVec 32, (a.toNat < 0x611f_c000 ∨ hiB ≤ a.toNat) →
            st5.mach.data.dmem.get? a = stP.mach.data.dmem.get? a := fun a hOut => by
          have hOut3 : a.toNat < 0x611f_c000 ∨ hiB ≤ a.toNat ∨ (0 ≤ a.toNat ∧ a.toNat < 0) :=
            by rcases hOut with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
          exact (hMem5 a hOut3).trans ((hMem4 a hOut).trans ((hMem3 a hOut3).trans
            ((hMem2 a hOut).trans (hMem1 a hOut3))))
        have hLoad15 : ∀ (addr : BitVec 32), hiB ≤ addr.toNat → addr.toNat + 4 < 2 ^ 32 →
            Mem.loadInt st5.mach.data.dmem addr 4 = Mem.loadInt stP.mach.data.dmem addr 4 := by
          intro addr hLoA hNw; apply va_loadWord_of_bytes; intro j hj
          have hTo : (addr + BitVec.ofNat 32 j).toNat = addr.toNat + j :=
            vc_bv32_add_ofNat (Nat.lt_trans (Nat.add_lt_add_left hj _) hNw)
          exact hMem15 _ (Or.inr (hTo ▸ Nat.le_trans hLoA (Nat.le_add_right _ _)))
        -- 6. Tail (`verify_raw_tail_avoid`) with `rfSaved := st.mach.data.regs`
        obtain ⟨nT, stT, hBT, hLT, hInvT, hNsT, hPcT, hSpT, hCalT, hOutT⟩ :=
          verify_raw_tail_avoid env st5 spBase (vaVrOut isPh) (vaVrRa isPh) st.mach.data.regs hInv5
            (h5Pc ▸ hMS5.1)
            (by rw [hMS5.2.2.1 .sp _ h5Sp]; cases isPh <;> decide)
            (by cases isPh <;> decide) (by cases isPh <;> exact ⟨by decide, by decide⟩)
            (by cases isPh <;> decide)
            (by rw [hMS5.2.2.1 .s1 _ h5S1]; cases isPh <;> decide)
            (hMS5.2.2.1 .s2 _ h5S2)
            (by rw [hMS5.2.2.1 .s7 _ h5S7]; cases isPh <;> decide)
            (by cases isPh <;> decide) (by cases isPh <;> exact ⟨by decide, by decide⟩)
            (Or.inr (by cases isPh <;> decide))
            ((hLoad15 _ (by cases isPh <;> decide) (by cases isPh <;> decide)).trans hRaP)
            (fun p hp => (hLoad15 _
              (va_vrSavedCalSlots_bounds isPh p hp).1
              (va_vrSavedCalSlots_bounds isPh p hp).2).trans (hCalP p hp))
        have hNb01 := boot0NoBioMmio_trans_steps hBP.1 hB1.1 (boot0NoBioMmio_of_log_eq hLP) hNb1
        have hNb12 :=
          boot0NoBioMmio_trans_steps (vc_b_tr hBP hB1).1 hB2.1 hNb01 (boot0NoBioMmio_of_log_eq hL2)
        have hNb13 := boot0NoBioMmio_trans_steps (vc_b_tr (vc_b_tr hBP hB1) hB2).1 hB3.1 hNb12 hNb3
        have hNb14 :=
          boot0NoBioMmio_trans_steps (vc_b_tr (vc_b_tr (vc_b_tr hBP hB1) hB2) hB3).1 hB4.1 hNb13
          (boot0NoBioMmio_of_log_eq hL4)
        have hNb15 := boot0NoBioMmio_trans_steps
          (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr hBP hB1) hB2) hB3) hB4).1 hB5.1 hNb14 hNb5
        have hNbAll := boot0NoBioMmio_trans_steps
          (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr hBP hB1) hB2) hB3) hB4) hB5).1 hBT.1 hNb15
          (boot0NoBioMmio_of_log_eq hLT)
        refine ⟨_, stT, pfx5 ++ pfx3 ++ pfx1,
          vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr hBP hB1) hB2) hB3) hB4) hB5) hBT,
          hNbAll, hInvT,
          nonSramEq_trans hNsP (nonSramEq_trans hNs1 (nonSramEq_trans hNs2 (nonSramEq_trans hNs3
            (nonSramEq_trans hNs4 (nonSramEq_trans hNs5 hNsT))))),
          hPcT, by rw [hSpT]; cases isPh <;> decide, hCalT, ?_,
          by rw [hLT, hLog5, hL4, hLog3, hL2, hLog1, hLP, List.append_assoc, List.append_assoc],
          by rw [countOpt2Ifstart_append, countOpt2Ifstart_append, hO5, hO3, hO1, h5Acc, h3Acc,
            h1Acc]; rfl,
          by rw [countDigestReads_append, countDigestReads_append, hD5, hD3, hD1, h5Acc, h3Acc,
            h1Acc]; rfl,
          fun j hj v hv => by
            rw [List.mem_append, List.mem_append] at hv
            rcases hv with (h | h) | h
            · exact hMatch5 j hj v h
            · exact hMatch3 j hj v h
            · exact hMatch1 j hj v h,
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (hS05 (by rw [h5Acc]))))),
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (hS565 (by rw [h5Acc])))))⟩
        intro a hOut
        have hSpLo : 0x611f_c000 ≤ spBase.toNat := by cases isPh <;> decide
        have hSpHi : spBase.toNat + 7584 ≤ 0x611f_f41c := by cases isPh <;> decide
        have hOutLo : 0x611f_c000 ≤ (vaVrOut isPh).toNat := by cases isPh <;> decide
        have hOutHi : (vaVrOut isPh).toNat + 32 ≤ 0x611f_f41c := by cases isPh <;> decide
        have hHiLe : hiB ≤ 0x611f_f41c := by cases isPh <;> decide
        have hSpLe : (vaVrSp isPh).toNat ≤ 0x611f_f41c := by cases isPh <;> decide
        exact (hOutT a (va_out_sub hOut hSpLo hSpHi) (va_out_sub hOut hOutLo hOutHi)).trans
          ((hMem15 a (va_out_sub hOut (Nat.le_refl _) hHiLe)).trans
            (hMemP a (va_out_sub hOut (Nat.le_refl _) hSpLe)))

/-! ## 4. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.sha512_finalize_avoid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sha512_finalize_avoid

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.verify_raw_avoid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_raw_avoid

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
