/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Specs
import Kraken.RISCV.Regs

/-!
# Verified Machine-Code Symbolic Block Executor & CFG Non-Escape Toolkit over `Kraken.RISCV.MmioSem`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0VerifierCore`)

Strictly `<= std3`, zero-`sorry`, zero-`native_decide`, zero-custom-axiom proof automation core
operating **directly on `Kraken.RISCV.stepB Config.rv32imacM bao1xBoot0Bytes BOOT0_START`** (via
`Kraken.RISCV.MmioSem.MmioByteStep` — ZERO duplicated ISA semantics!):

1. **Fast O(5) Kernel Fetch-Decode Bridge (`boot0FetchDecode_eq_kraken`):**
   Proves that O(5) tree-backed `boot0FetchDecode` agrees identically with
   `Kraken.RISCV.fetchDecode bao1xCfg bao1xBoot0Bytes BOOT0_START` at every 32-bit PC!
2. **Self-Loop Trap Closure (`trappedInBoot0_of_selfLoop`, `trappedInBoot0_of_step`):**
   Any `JAL x0, 0` / `c.j .` inside `bao1x-boot0.img` permanently traps `MmioByteSteps` inside
   `InBoot0Rom` (`abort` `0x6000_0484` and every `die_no_std` 17-copy self-loop).
3. **MMIO Event-Log Combinators (`MmioLogExtends`, `hasOrderedMmio_of_extends`,
   `hasOrderedMmio_snoc_new`, `hasOrderedMmio_concat`, `hasOrderedMmio_subseq`).**
4. **Kernel-Checked Symbolic Straight-Line Block Executor (`SymBlockState`, `symExecStep`,
   `symExecSteps`, `symExecSteps_sound`):**
   Symbolically executes straight-line basic blocks directly on `bao1x-boot0.img`, proving genuine
   `Kraken.RISCV.MmioByteSteps bao1xCfg bao1xBoot0Bytes BOOT0_START` transitions, register/CSR
   postconditions, and exact chronological `HasOrderedMmio` bus write sequences in ~5 ms by
   `decide`!
5. **General Non-Escape Dichotomy (`cfgClosed_nonEscape`):**
   Any state invariant `Inv` preserved by all non-exit steps proves execution either stays inside
   `InBoot0Rom` or exits exclusively through `exitPc = PC_JUMP_TO_JR` (`0x6000_6a68`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

public section

/-! ## 1. O(5) Kernel Fetch-Decode Equivalence with `Kraken.RISCV.fetchDecode` -/

/-- Parameterized fast fetch-decode factored from `Boot0ImageData` so equivalence proofs never
unfold the 725-leaf ROM radix tree. -/
@[expose] def fetchDecodeFast (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (pc : BitVec 32) : Option (Nat × Kraken.RISCV.Instr) :=
  if BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat < BOOT0_START.toNat + bao1xBoot0Size ∧
    pc.toNat % 2 = 0 then
    if pc.toNat - BOOT0_START.toNat + 2 ≤ bao1xBoot0Size then
      if (r16 (pc.toNat - BOOT0_START.toNat)).extractLsb' 0 2 == 3#2 then
        if pc.toNat - BOOT0_START.toNat + 4 ≤ bao1xBoot0Size then
          (Kraken.RISCV.decode32 .RV32 (r32 (pc.toNat - BOOT0_START.toNat))).map (4, ·)
        else none
      else
        (Kraken.RISCV.decode16 .RV32 (r16 (pc.toNat - BOOT0_START.toNat))).map (2, ·)
    else none
  else none

/-- Fast O(5) kernel fetch-decode using `boot0U16At`/`boot0U32At` and `Kraken.RISCV.decode32`/
`decode16`. Proved identically equal to `Kraken.RISCV.fetchDecode bao1xCfg bao1xBoot0Bytes
BOOT0_START (pc64 pc)` below! -/
@[expose] def boot0FetchDecode (pc : BitVec 32) : Option (Nat × Kraken.RISCV.Instr) :=
  fetchDecodeFast boot0U16At boot0U32At pc

private theorem pc64_toUInt64_toNat (a : BitVec 32) : (pc64 a).toUInt64.toNat = a.toNat := by
  unfold pc64
  change ((Int64.ofBitVec (a.zeroExtend 64)).toBitVec).toNat = a.toNat
  rw [Int64.toBitVec_ofBitVec]
  change (a.setWidth 64).toNat = a.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

theorem pc32_pc64 (a : BitVec 32) : (pc64 a).toBitVec.setWidth 32 = a := by
  unfold pc64
  rw [Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((a.setWidth 64).setWidth 32).getLsbD i = a.getLsbD i
  simp [hi]

private theorem byteAt_bao1xBoot0Bytes (off : Nat) :
    Kraken.RISCV.byteAt bao1xBoot0Bytes off = boot0ByteAt off := by
  unfold Kraken.RISCV.byteAt
  by_cases h : off < bao1xBoot0Bytes.size
  · simp only [h, ↓reduceDIte]
    exact bao1xBoot0Bytes_get off h
  · simp only [h, ↓reduceDIte]
    have hge : ¬(off < bao1xBoot0Size) := by
      rw [bao1xBoot0Bytes_size] at h; unfold bao1xBoot0Size; exact h
    unfold boot0ByteAt
    simp [hge]

private theorem readU16LE_bao1xBoot0Bytes (off : Nat) :
    Kraken.RISCV.readU16LE bao1xBoot0Bytes off = boot0U16At off := by
  unfold Kraken.RISCV.readU16LE boot0U16At
  rw [byteAt_bao1xBoot0Bytes, byteAt_bao1xBoot0Bytes]

private theorem readU32LE_bao1xBoot0Bytes (off : Nat) :
    Kraken.RISCV.readU32LE bao1xBoot0Bytes off = boot0U32At off := by
  unfold Kraken.RISCV.readU32LE boot0U32At
  rw [byteAt_bao1xBoot0Bytes, byteAt_bao1xBoot0Bytes,
      byteAt_bao1xBoot0Bytes, byteAt_bao1xBoot0Bytes]

private theorem boot0FetchDecode_to_kraken_gen (img : ByteArray)
    (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (hImgSz : img.size = 93296)
    (hR16 : ∀ off, Kraken.RISCV.readU16LE img off = r16 off)
    (hR32 : ∀ off, Kraken.RISCV.readU32LE img off = r32 off)
    (pc : BitVec 32) (sz : Nat) (ins : Instr) :
    fetchDecodeFast r16 r32 pc = some (sz, ins) →
    Kraken.RISCV.fetchDecode bao1xCfg img BOOT0_START (pc64 pc) = some (sz, ins) := by
  intro h
  unfold fetchDecodeFast at h
  have hPcNat := pc64_toUInt64_toNat pc
  have hNoWrap : BOOT0_START.toNat + 93296 ≤ 2 ^ 32 := by decide
  have hSz : bao1xBoot0Size = 93296 := rfl
  rw [hSz] at h
  split at h
  · rename_i hCond
    have hIn : pcInImage BOOT0_START img.size (pc64 pc) := by
      unfold pcInImage; rw [hPcNat, hImgSz]; exact ⟨hNoWrap, hCond.1, hCond.2.1⟩
    have hAl : (pc64 pc).toUInt64.toNat % bao1xCfg.ialign = 0 := by rw [hPcNat]; exact hCond.2.2
    split at h
    · rename_i h2
      have h2' : (pc64 pc).toUInt64.toNat - BOOT0_START.toNat + 2 ≤ img.size := by
        rw [hPcNat, hImgSz]; exact h2
      split at h
      · rename_i h32
        split at h
        · rename_i h4
          have h4' : (pc64 pc).toUInt64.toNat - BOOT0_START.toNat + 4 ≤ img.size := by
            rw [hPcNat, hImgSz]; exact h4
          cases hd : Kraken.RISCV.decode32 .RV32 (r32 (pc.toNat - BOOT0_START.toNat)) with
          | none => rw [hd] at h; cases h
          | some i =>
            rw [hd] at h; injection h with hp; injection hp with hsz hi; subst hsz; subst hi
            have hd' : Kraken.RISCV.decode32 bao1xCfg.xlen
                (readU32LE img ((pc64 pc).toUInt64.toNat - BOOT0_START.toNat)) = some i := by
              rw [hPcNat, hR32]; exact hd
            exact fetchDecode_of_fetch32 hIn hAl h4' hd'
        · cases h
      · rename_i h16
        cases hd : Kraken.RISCV.decode16 .RV32 (r16 (pc.toNat - BOOT0_START.toNat)) with
        | none => rw [hd] at h; cases h
        | some i =>
          rw [hd] at h; injection h with hp; injection hp with hsz hi; subst hsz; subst hi
          have hd' : Kraken.RISCV.decode16 bao1xCfg.xlen
              (readU16LE img ((pc64 pc).toUInt64.toNat - BOOT0_START.toNat)) = some i := by
            rw [hPcNat, hR16]; exact hd
          exact fetchDecode_of_fetch16 (cfg := bao1xCfg) rfl hIn hAl h2' hd'
    · cases h
  · cases h

private theorem fetchDecode_elim (cfg : Config) (hNoExt : cfg.hasExt32 = false)
    {img : ByteArray} {base : BitVec cfg.bits} {pc : Int64} {sz : Nat} {ins : Instr}
    (h : Kraken.RISCV.fetchDecode cfg img base pc = some (sz, ins)) :
    pcInImage base img.size pc ∧
    pc.toUInt64.toNat % cfg.ialign = 0 ∧
    let off := pc.toUInt64.toNat - base.toNat
    off + 2 ≤ img.size ∧
    if (readU16LE img off).extractLsb' 0 2 == 3#2 then
      off + 4 ≤ img.size ∧ sz = 4 ∧ decode32 cfg.xlen (readU32LE img off) = some ins
    else
      cfg.hasC = true ∧ sz = 2 ∧ decode16 cfg.xlen (readU16LE img off) = some ins := by
  unfold Kraken.RISCV.fetchDecode at h
  rw [hNoExt] at h
  by_cases hIn : pcInImage base img.size pc
  · rw [ite_eq_left hIn] at h
    by_cases hAl : pc.toUInt64.toNat % cfg.ialign = 0
    · rw [ite_eq_left hAl] at h
      by_cases h2 : pc.toUInt64.toNat - base.toNat + 2 ≤ img.size
      · rw [ite_eq_left h2] at h
        refine ⟨hIn, hAl, h2, ?_⟩
        by_cases h32 : ((readU16LE img (pc.toUInt64.toNat - base.toNat)).extractLsb' 0 2 == 3#2) =
          true
        · rw [ite_eq_left h32] at h ⊢
          by_cases h4 : pc.toUInt64.toNat - base.toNat + 4 ≤ img.size
          · rw [ite_eq_left h4] at h
            cases hd : decode32 cfg.xlen (readU32LE img (pc.toUInt64.toNat - base.toNat)) with
            | none => rw [hd] at h; cases h
            | some i =>
              rw [hd] at h; injection h with hp; injection hp with hsz hi; subst hsz; subst hi;
                exact ⟨h4, rfl, rfl⟩
          · rw [ite_eq_right h4] at h; cases h
        · rw [ite_eq_right h32] at h ⊢
          by_cases hC : cfg.hasC = true
          · rw [ite_eq_left hC] at h
            cases hd : decode16 cfg.xlen (readU16LE img (pc.toUInt64.toNat - base.toNat)) with
            | none => rw [hd] at h; cases h
            | some i =>
              rw [hd] at h; injection h with hp; injection hp with hsz hi; subst hsz; subst hi;
                exact ⟨hC, rfl, rfl⟩
          · rw [ite_eq_right hC] at h; cases h
      · rw [ite_eq_right h2] at h; cases h
    · rw [ite_eq_right hAl] at h; cases h
  · rw [ite_eq_right hIn] at h; cases h

private theorem kraken_to_boot0FetchDecode_gen (img : ByteArray)
    (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (hImgSz : img.size = 93296)
    (hR16 : ∀ off, Kraken.RISCV.readU16LE img off = r16 off)
    (hR32 : ∀ off, Kraken.RISCV.readU32LE img off = r32 off)
    (pc : BitVec 32) (sz : Nat) (ins : Instr)
    (h : Kraken.RISCV.fetchDecode bao1xCfg img BOOT0_START (pc64 pc) = some (sz, ins)) :
    fetchDecodeFast r16 r32 pc = some (sz, ins) := by
  unfold fetchDecodeFast
  have hSz : bao1xBoot0Size = 93296 := rfl
  rw [hSz]
  have hPcNat := pc64_toUInt64_toNat pc
  obtain ⟨hIn, hAl, h2, hBody⟩ := fetchDecode_elim bao1xCfg rfl h
  unfold pcInImage at hIn
  rw [hPcNat, hImgSz] at hIn h2
  rw [hPcNat] at hAl
  have hCond : BOOT0_START.toNat ≤ pc.toNat ∧ pc.toNat < BOOT0_START.toNat + 93296 ∧
    pc.toNat % 2 = 0 :=
    ⟨hIn.2.1, hIn.2.2, hAl⟩
  rw [ite_eq_left hCond, ite_eq_left h2]
  dsimp only at hBody
  rw [hPcNat, hImgSz, hR16, hR32] at hBody
  by_cases h32 : ((r16 (pc.toNat - BOOT0_START.toNat)).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32] at hBody ⊢
    obtain ⟨h4, rfl, hd⟩ := hBody
    rw [ite_eq_left h4, hd]; rfl
  · rw [ite_eq_right h32] at hBody ⊢
    obtain ⟨_, rfl, hd⟩ := hBody
    rw [hd]; rfl

private theorem fetchDecodeFast_eq_kraken_gen (img : ByteArray)
    (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (hImgSz : img.size = 93296)
    (hR16 : ∀ off, Kraken.RISCV.readU16LE img off = r16 off)
    (hR32 : ∀ off, Kraken.RISCV.readU32LE img off = r32 off)
    (pc : BitVec 32) :
    fetchDecodeFast r16 r32 pc = Kraken.RISCV.fetchDecode bao1xCfg img BOOT0_START (pc64 pc) := by
  cases h1 : fetchDecodeFast r16 r32 pc with
  | some p => exact (boot0FetchDecode_to_kraken_gen img r16 r32 hImgSz hR16 hR32 pc p.1 p.2 h1).symm
  | none =>
    cases h2 : Kraken.RISCV.fetchDecode bao1xCfg img BOOT0_START (pc64 pc) with
    | none => rfl
    | some p =>
      have h1' := kraken_to_boot0FetchDecode_gen img r16 r32 hImgSz hR16 hR32 pc p.1 p.2 h2
      rw [h1] at h1'; cases h1'

/-- **Exact Fetch-Decode Equivalence (`boot0FetchDecode_eq_kraken`):**
O(5) `boot0FetchDecode pc` equals `Kraken.RISCV.fetchDecode bao1xCfg bao1xBoot0Bytes BOOT0_START
(pc64 pc)` for EVERY 32-bit PC `pc`! -/
theorem boot0FetchDecode_eq_kraken (pc : BitVec 32) :
    boot0FetchDecode pc =
      Kraken.RISCV.fetchDecode bao1xCfg bao1xBoot0Bytes BOOT0_START (pc64 pc) :=
  fetchDecodeFast_eq_kraken_gen bao1xBoot0Bytes boot0U16At boot0U32At
    bao1xBoot0Bytes_size readU16LE_bao1xBoot0Bytes readU32LE_bao1xBoot0Bytes pc

/-- Generic reduction of `Kraken.RISCV.stepB` from `fetchDecode` (independent of concrete image
bytes — avoids unfolding `bao1xBoot0Bytes` inside the kernel!). -/
private theorem stepB_of_fetchDecode (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    {st : MachineState cfg.bits} {sz : Nat} {ins : Kraken.RISCV.Instr}
    (hDec : Kraken.RISCV.fetchDecode cfg img baseAddr st.pc = some (sz, ins)) :
    Kraken.RISCV.stepB cfg img baseAddr st .done =
      Kraken.RISCV.execDecoded cfg st sz ins .done := by
  unfold Kraken.RISCV.fetchDecode at hDec
  unfold Kraken.RISCV.stepB
  dsimp only at hDec ⊢
  split at hDec
  · rename_i hIn
    simp only [hIn, ↓reduceIte]
    split at hDec
    · rename_i hAl
      simp only [hAl, ↓reduceIte]
      split at hDec
      · rename_i h2
        simp only [h2, ↓reduceIte]
        split at hDec
        · rename_i h32
          simp only [h32, ↓reduceIte]
          split at hDec
          · rename_i h4
            simp only [h4, ↓reduceIte]
            cases hExt : cfg.hasExt32 <;> simp only [hExt] at hDec ⊢
            · cases hd : decode32 cfg.xlen
                (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
              | none => rw [hd] at hDec; cases hDec
              | some i =>
                rw [hd] at hDec; injection hDec with hp; injection hp with hsz hi
                subst hsz; subst hi; rfl
            · cases hd : decode32With cfg
                (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
              | none => rw [hd] at hDec; cases hDec
              | some i =>
                rw [hd] at hDec; injection hDec with hp; injection hp with hsz hi
                subst hsz; subst hi; rfl
          · cases hDec
        · rename_i h16
          simp only [h16]
          split at hDec
          · rename_i hC
            simp only [hC, ↓reduceIte]
            cases hd : decode16 cfg.xlen
              (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hd] at hDec; cases hDec
            | some i =>
              rw [hd] at hDec; injection hDec with hp; injection hp with hsz hi; subst hsz
              subst hi; rfl
          · cases hDec
      · cases hDec
    · cases hDec
  · cases hDec

/-- Direct reduction of `Kraken.RISCV.stepB bao1xCfg bao1xBoot0Bytes BOOT0_START` from
`boot0FetchDecode pc = some (sz, ins)`. -/
theorem stepB_of_boot0FetchDecode {pc : BitVec 32} {sz : Nat} {ins : Kraken.RISCV.Instr}
    (hDec : boot0FetchDecode pc = some (sz, ins)) (d : MachineData 32) :
    Kraken.RISCV.stepB bao1xCfg bao1xBoot0Bytes BOOT0_START ⟨d, pc64 pc⟩ .done =
      Kraken.RISCV.execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ins .done :=
  stepB_of_fetchDecode bao1xCfg bao1xBoot0Bytes BOOT0_START
    ((boot0FetchDecode_eq_kraken pc).symm.trans hDec)

/-! ## 2. MMIO Event-Log Monotonicity & Ordered-Event Combinators -/

/-- `log1` is a suffix of `log2` (newest events at head). -/
@[expose] def MmioLogExtends (log1 log2 : List (MmioEvent 32)) : Prop :=
  ∃ pfx, log2 = pfx ++ log1

theorem MmioLogExtends.refl (log : List (MmioEvent 32)) : MmioLogExtends log log := ⟨[], rfl⟩

theorem MmioLogExtends.trans {l1 l2 l3 : List (MmioEvent 32)}
    (h12 : MmioLogExtends l1 l2) (h23 : MmioLogExtends l2 l3) : MmioLogExtends l1 l3 := by
  rcases h12 with ⟨p1, rfl⟩; rcases h23 with ⟨p2, rfl⟩
  exact ⟨p2 ++ p1, by simp [List.append_assoc]⟩

theorem hasMmioEvent_of_extends {l1 l2 : List (MmioEvent 32)} {ev : MmioEvent 32}
    (hExt : MmioLogExtends l1 l2) (h : HasMmioEvent l1 ev) : HasMmioEvent l2 ev := by
  rcases hExt with ⟨pfx, rfl⟩; exact List.mem_append_right pfx h

theorem hasOrderedMmio_of_extends {l1 l2 : List (MmioEvent 32)} {evs : List (MmioEvent 32)}
    (hExt : MmioLogExtends l1 l2) (h : HasOrderedMmio l1 evs) : HasOrderedMmio l2 evs := by
  rcases hExt with ⟨pfx, rfl⟩
  cases evs with
  | nil => trivial
  | cons e rest =>
    cases rest with
    | nil => exact List.mem_append_right pfx h
    | cons e2 es =>
      rcases h with ⟨p, s, hl1, hRest⟩
      refine ⟨pfx ++ p, s, by rw [hl1]; simp [List.append_assoc],
              hasOrderedMmio_of_extends ⟨pfx, rfl⟩ hRest⟩

theorem hasOrderedMmio_cons_head (ev : MmioEvent 32) {log evs : List (MmioEvent 32)}
    (h : HasOrderedMmio log evs) : HasOrderedMmio (ev :: log) evs :=
  hasOrderedMmio_of_extends ⟨[ev], rfl⟩ h

theorem hasOrderedMmio_snoc_new {log1 log2 evs : List (MmioEvent 32)}
    (ev : MmioEvent 32) (h1 : HasOrderedMmio log1 evs) (hExt : MmioLogExtends log1 log2) :
    HasOrderedMmio (ev :: log2) (evs ++ [ev]) := by
  induction evs generalizing log1 log2 with
  | nil => exact List.mem_cons_self ..
  | cons e rest ih =>
    cases rest with
    | nil =>
      rcases hExt with ⟨pfx, rfl⟩
      rcases List.append_of_mem h1 with ⟨p, s, rfl⟩
      exact ⟨ev :: (pfx ++ p), s, by simp [List.append_assoc], List.mem_cons_self ..⟩
    | cons e2 es =>
      rcases hExt with ⟨pfx, rfl⟩
      rcases h1 with ⟨p, s, rfl, hRest⟩
      exact ⟨ev :: (pfx ++ p), s, by simp [List.append_assoc], ih hRest ⟨pfx, rfl⟩⟩

private theorem hasOrderedMmio_append_sfx {a b xs : List (MmioEvent 32)}
    (hx : HasOrderedMmio a xs) : HasOrderedMmio (a ++ b) xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x rs _ =>
    cases rs with
    | nil => exact List.mem_append_left b hx
    | cons y ys =>
      rcases hx with ⟨p', s', rfl, hr⟩
      exact ⟨p', s' ++ b, by simp [List.append_assoc], hr⟩

theorem hasOrderedMmio_concat {l1 pfx evs1 evs2 : List (MmioEvent 32)}
    (h1 : HasOrderedMmio l1 evs1) (h2 : HasOrderedMmio pfx evs2) :
    HasOrderedMmio (pfx ++ l1) (evs1 ++ evs2) := by
  induction evs1 generalizing l1 pfx with
  | nil => exact hasOrderedMmio_append_sfx h2
  | cons e rest ih =>
    cases rest with
    | nil =>
      cases evs2 with
      | nil => exact List.mem_append_right pfx h1
      | cons e2 es2 =>
        rcases List.append_of_mem h1 with ⟨p, s, rfl⟩
        exact ⟨pfx ++ p, s, by simp [List.append_assoc], hasOrderedMmio_append_sfx h2⟩
    | cons e2 es =>
      rcases h1 with ⟨p, s, rfl, hRest⟩
      exact ⟨pfx ++ p, s, by simp [List.append_assoc], ih hRest h2⟩

theorem hasMmioEvent_of_hasOrderedMmio {log evs : List (MmioEvent 32)} {ev : MmioEvent 32}
    (h : HasOrderedMmio log evs) (hMem : ev ∈ evs) : HasMmioEvent log ev := by
  induction evs generalizing log with
  | nil => cases hMem
  | cons a rest ih =>
    cases rest with
    | nil =>
      have heq : ev = a := List.mem_singleton.mp hMem
      subst heq; exact h
    | cons b bs =>
      rcases h with ⟨p, s, rfl, hRest⟩
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact List.mem_append_right p (List.mem_cons_self ..)
      · exact List.mem_append_left (a :: s) (ih hRest hTail)

theorem hasOrderedMmio_subseq {log xs ys : List (MmioEvent 32)}
    (hSub : List.Sublist xs ys) (hOrd : HasOrderedMmio log ys) :
    HasOrderedMmio log xs := by
  induction hSub generalizing log with
  | slnil => trivial
  | @cons l1 l2 a hS ih =>
    cases l2 with
    | nil => cases hS; trivial
    | cons b bs =>
      rcases hOrd with ⟨p, s, rfl, hRest⟩
      exact hasOrderedMmio_append_sfx (ih hRest)
  | @cons_cons l1 l2 a hS ih =>
    cases l1 with
    | nil =>
      cases l2 with
      | nil => exact hOrd
      | cons b bs =>
        rcases hOrd with ⟨p, s, rfl, _⟩
        exact List.mem_append_right p (List.mem_cons_self ..)
    | cons x xs' =>
      cases l2 with
      | nil => cases hS
      | cons b bs =>
        rcases hOrd with ⟨p, s, rfl, hRest⟩
        exact ⟨p, s, rfl, ih hRest⟩

/-! ## 3. Self-Loop Trap Closure (`TrappedInBoot0`) Directly on `Kraken.RISCV.MmioByteStep` -/

/-- Any instruction inside `boot0` ROM decoding to `JAL x0, 0` (e.g., `abort` `0x6000_0484`
and every `die_no_std` 17-copy self-loop) permanently traps `Kraken.RISCV.MmioByteSteps` inside
`boot0` ROM! -/
private theorem trappedInBoot0_of_selfLoop_gen (img : ByteArray) {env : MmioEnv 32}
    {pc : BitVec 32} {sz : Nat}
    (hIn : InBoot0Rom pc)
    (hAl : pc.toNat % 2 = 0)
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨.JAL .x0 (.int64 0)⟩ .done) :
    ∀ (m : Nat) (a c : MmioState 32),
      a.mach.pc = pc64 pc →
      MmioByteSteps bao1xCfg img BOOT0_START env m a c →
      InBoot0Rom (pc32 c)
  | 0, a, _, hPc, .refl _ => by unfold pc32; rw [hPc, pc32_pc64]; exact hIn
  | m + 1, a, c, hPc, @MmioByteSteps.step _ _ _ _ _ _ b _ hStep hRest => by
    rcases hStep with ⟨_, hEval⟩
    dsimp only at hEval
    rw [hPc] at hEval
    rw [hStepB] at hEval
    have hTgt : (pc64 pc + (0 : Int64)).toBitVec.setWidth 32 = pc := by
      simp [Int64.add_zero, pc32_pc64]
    have hExec : ∀ uCause : Nat, evalEffectsMmio bao1xCfg.priv env
        ⟨{ a.mach.data with csrs := { a.mach.data.csrs with mip := env.extMip a.tick } },
          pc64 pc⟩
        a.tick a.mmioLog
        (execDecoded bao1xCfg
          ⟨{ a.mach.data with csrs := { a.mach.data.csrs with mip := env.extMip a.tick } },
            pc64 pc⟩
          sz ⟨.JAL .x0 (.int64 0)⟩ .done) uCause =
        some (⟨{ a.mach.data with csrs := { a.mach.data.csrs with mip := env.extMip a.tick } },
               pc64 pc⟩, a.mmioLog) := by
      intro uCause
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
        MachineData.setReg
      dsimp only [evalEffectsMmio, RegFile.set, Config.bits, Config.ialign, bao1xCfg]
      rw [hTgt]
      simp only [hAl, ↓reduceIte, pc64]
      rfl
    rw [hExec] at hEval
    subst hEval
    exact trappedInBoot0_of_selfLoop_gen img hIn hAl hStepB m _ c rfl hRest

theorem trappedInBoot0_of_selfLoop {env : MmioEnv 32} {st : MmioState 32} {pc : BitVec 32}
  {sz : Nat}
    (hPc : st.mach.pc = pc64 pc)
    (hIn : InBoot0Rom pc)
    (hAl : pc.toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JAL .x0 (.int64 0)⟩)) :
    TrappedInBoot0 env st :=
  ⟨by unfold pc32; rw [hPc, pc32_pc64]; exact hIn,
   fun m st' hSteps =>
     trappedInBoot0_of_selfLoop_gen bao1xBoot0Bytes hIn hAl
       (stepB_of_boot0FetchDecode hDec) m st st' hPc hSteps⟩

private theorem trappedInBoot0_of_step_aux {env : MmioEnv 32} {s s' : MmioState 32}
    (hIn : InBoot0Rom (pc32 s))
    (hStep : Boot0Step env s s')
    (hTrap : TrappedInBoot0 env s') :
    ∀ (m : Nat) (stEnd : MmioState 32), Boot0Steps env m s stEnd → InBoot0Rom (pc32 stEnd)
  | 0, _, .refl _ => hIn
  | _ + 1, _, @MmioByteSteps.step _ _ _ _ _ _ s1 _ h1 hRest => by
    have hEq := MmioByteStep.deterministic hStep h1
    subst hEq
    exact hTrap.2 _ _ hRest

/-- Backward closure of `TrappedInBoot0` across a single deterministic `Boot0Step`. -/
theorem trappedInBoot0_of_step {env : MmioEnv 32} {s s' : MmioState 32}
    (hIn : InBoot0Rom (pc32 s))
    (hStep : Boot0Step env s s')
    (hTrap : TrappedInBoot0 env s') :
    TrappedInBoot0 env s :=
  ⟨hIn, trappedInBoot0_of_step_aux hIn hStep hTrap⟩

/-- Backward closure of `TrappedInBoot0` across a multi-step prefix inside `boot0` ROM. -/
private theorem trappedInBoot0_of_steps {env : MmioEnv 32} :
    ∀ {n : Nat} {s s' : MmioState 32},
      (∀ k ≤ n, ∀ sk, Boot0Steps env k s sk → InBoot0Rom (pc32 sk)) →
      Boot0Steps env n s s' →
      TrappedInBoot0 env s' →
      TrappedInBoot0 env s
  | 0, _, _, _, .refl _, hTrap => hTrap
  | n + 1, s, s', hAllIn, @MmioByteSteps.step _ _ _ _ _ _ s1 _ h1 hRest, hTrap => by
    have hIn0 : InBoot0Rom (pc32 s) := hAllIn 0 (Nat.zero_le _) s (.refl (cfg := bao1xCfg) s)
    have hSubIn : ∀ k ≤ n, ∀ sk, Boot0Steps env k s1 sk → InBoot0Rom (pc32 sk) := by
      intro k hk sk hsk
      exact hAllIn (k + 1) (Nat.succ_le_succ hk) sk (.step h1 hsk)
    exact trappedInBoot0_of_step hIn0 h1 (trappedInBoot0_of_steps hSubIn hRest hTrap)

/-! ## 4. Kernel-Checked Symbolic Block Executor Sound w.r.t. `Kraken.RISCV.MmioByteSteps` -/

/-- Pure functional concrete-or-unknown register map (`x0` always `some 0#32`). -/
abbrev SymRegs := Reg → Option (BitVec 32)

@[expose] def SymRegs.empty : SymRegs :=
  fun r => if r = .x0 then some 0#32 else none

@[expose] def SymRegs.get (sr : SymRegs) (r : Reg) : Option (BitVec 32) :=
  if r = .x0 then some 0#32 else sr r

@[expose] def SymRegs.set (sr : SymRegs) (r : Reg) (v : Option (BitVec 32)) : SymRegs :=
  if r = .x0 then sr else fun r' => if r' = r then v else sr r'

@[expose] def SymRegs.agrees (sr : SymRegs) (rf : RegFile 32) : Prop :=
  ∀ (r : Reg) (v : BitVec 32), sr.get r = some v → rf.get r = v

theorem SymRegs.empty_agrees (rf : RegFile 32) : SymRegs.empty.agrees rf := by
  intro r v h
  unfold SymRegs.get SymRegs.empty at h
  by_cases h0 : r = .x0
  · subst h0; simp only [↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h0, ↓reduceIte] at h; cases h

theorem SymRegs.set_agrees {sr : SymRegs} {rf : RegFile 32}
    (hA : sr.agrees rf) (r : Reg) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ x, sv = some x → x = v) :
    (sr.set r sv).agrees (rf.set r v) := by
  intro r' x hget
  by_cases h0 : r' = .x0
  · subst h0
    unfold SymRegs.get at hget
    simp only [↓reduceIte, Option.some.injEq] at hget
    subst hget
    exact RegFile.get_x0 (rf.set r v)
  · by_cases heq : r' = r
    · subst heq
      unfold SymRegs.get SymRegs.set at hget
      simp only [h0, ↓reduceIte] at hget
      rw [hv x hget]
      exact RegFile.get_set_same rf h0 v
    · have hOldS : (sr.set r sv).get r' = sr.get r' := by
        unfold SymRegs.get SymRegs.set
        by_cases hr0 : r = .x0
        · simp [hr0, h0]
        · simp [hr0, h0, heq]
      rw [hOldS] at hget
      rw [RegFile.get_set_of_ne rf (Ne.symm heq) v]
      exact hA r' x hget

/-- Symbolic state for straight-line basic-block verification directly on `bao1x-boot0.img`
under `Kraken.RISCV.MmioByteStep .rv32imacM`. -/
structure SymBlockState where
  pc      : BitVec 32
  regs    : SymRegs
  /-- Concrete M0/M1 `MmioEvent`s accumulated in chronological order (oldest first). -/
  emitted : List (MmioEvent 32) := []
  /-- Exact known writable CSR values `(csr, val)` (excluding volatile `mip = 0xfc0`). -/
  csrs    : List (BitVec 12 × BitVec 32) := []

/-- Concrete `Kraken.RISCV.MmioState 32` matches symbolic state `sym`. -/
@[expose] def SymBlockState.matches (sym : SymBlockState) (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 sym.pc ∧
  sym.regs.agrees st.mach.data.regs ∧
  (∀ p ∈ sym.csrs, st.mach.data.csrs.read p.1 = p.2)

@[expose] def optBin (f : BitVec 32 → BitVec 32 → BitVec 32) :
    Option (BitVec 32) → Option (BitVec 32) → Option (BitVec 32)
  | some a, some b => some (f a b)
  | _, _           => none

@[expose] def symCsrSet (cs : List (BitVec 12 × BitVec 32)) (csr : BitVec 12)
    (v : Option (BitVec 32)) : List (BitVec 12 × BitVec 32) :=
  let filtered := cs.filter (fun p => p.1 != csr)
  match v with
  | some x => (csr, x) :: filtered
  | none   => filtered

@[expose] def symCsrGet (cs : List (BitVec 12 × BitVec 32)) (csr : BitVec 12) :
    Option (BitVec 32) :=
  (cs.find? (fun p => p.1 == csr)).map Prod.snd

@[expose] def isTrackedCsr (csr : BitVec 12) : Bool :=
  csr == 0x300#12 || csr == 0x304#12 || csr == 0x305#12 || csr == 0x340#12 ||
  csr == 0x341#12 || csr == 0x342#12 || csr == 0x343#12 || csr == 0xbc0#12

/-- Pure register/jump/ordering symbolic step (independent of memory and ROM bytes). -/
@[expose] def symExecAlu (sz : Nat) (op : Operation) (sym : SymBlockState) :
    Option SymBlockState :=
  let nextPc := sym.pc + BitVec.ofNat 32 sz
  let r := sym.regs
  match op with
  | .LUI rd (.int64 imm) =>
    some { sym with pc := nextPc, regs := r.set rd (some ((imm.toBitVec.setWidth 32) <<< 12)) }
  | .AUIPC rd (.int64 imm) =>
    some { sym with
      pc := nextPc,
      regs := r.set rd (some (sym.pc + ((imm.toBitVec.setWidth 32) <<< 12))) }
  | .JAL rd (.int64 imm) =>
    let dst := sym.pc + imm.toBitVec.setWidth 32
    if dst.toNat % 2 = 0 then some { sym with pc := dst, regs := r.set rd (some nextPc) } else none
  | .JALR rd rs1 (.int64 imm) =>
    match r.get rs1 with
    | some base =>
      let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
      if dst.toNat % 2 = 0 then
        some { sym with
          pc := dst,
          regs := r.set rd (some nextPc) }
      else none
    | none => none
  | .ADDI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc,
      regs := r.set rd ((r.get rs1).map (fun x : BitVec 32 => x + imm.toBitVec.setWidth 32)) }
  | .SLTI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc,
      regs :=
        r.set rd
          ((r.get rs1).map
            (fun x : BitVec 32 => if x.slt (imm.toBitVec.setWidth 32) then 1#32 else 0#32)) }
  | .SLTIU rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc,
      regs :=
        r.set rd
          ((r.get rs1).map
            (fun x : BitVec 32 => if x.ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32)) }
  | .XORI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc,
      regs := r.set rd ((r.get rs1).map (fun x : BitVec 32 => x ^^^ imm.toBitVec.setWidth 32)) }
  | .ORI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc,
      regs := r.set rd ((r.get rs1).map (fun x : BitVec 32 => x ||| imm.toBitVec.setWidth 32)) }
  | .ANDI rd rs1 (.int64 imm) =>
    some { sym with
      pc := nextPc,
      regs := r.set rd ((r.get rs1).map (fun x : BitVec 32 => x &&& imm.toBitVec.setWidth 32)) }
  | .SLLI rd rs1 sh =>
    if sh < 32 then
      some { sym with
        pc := nextPc,
        regs := r.set rd ((r.get rs1).map (fun x : BitVec 32 => x <<< sh)) }
    else none
  | .SRLI rd rs1 sh =>
    if sh < 32 then
      some { sym with
        pc := nextPc,
        regs := r.set rd ((r.get rs1).map (fun x : BitVec 32 => x.ushiftRight sh)) }
    else none
  | .SRAI rd rs1 sh =>
    if sh < 32 then
      some { sym with
        pc := nextPc,
        regs := r.set rd ((r.get rs1).map (fun x : BitVec 32 => x.sshiftRight sh)) }
    else none
  | .ADD rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin (· + ·) (r.get rs1) (r.get rs2)) }
  | .SUB rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin (· - ·) (r.get rs1) (r.get rs2)) }
  | .SLL rd rs1 rs2 =>
    some { sym with
      pc := nextPc,
      regs := r.set rd (optBin (fun a b => a <<< (b.toNat % 32)) (r.get rs1) (r.get rs2)) }
  | .SLT rd rs1 rs2 =>
    some { sym with
      pc := nextPc,
      regs := r.set rd (optBin (fun a b => if a.slt b then 1#32 else 0#32)
        (r.get rs1) (r.get rs2)) }
  | .SLTU rd rs1 rs2 =>
    some { sym with
      pc := nextPc,
      regs := r.set rd (optBin (fun a b => if a.ult b then 1#32 else 0#32)
        (r.get rs1) (r.get rs2)) }
  | .XOR rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin (· ^^^ ·) (r.get rs1) (r.get rs2)) }
  | .SRL rd rs1 rs2 =>
    some { sym with
      pc := nextPc,
      regs := r.set rd (optBin (fun a b => a.ushiftRight (b.toNat % 32)) (r.get rs1) (r.get rs2)) }
  | .SRA rd rs1 rs2 =>
    some { sym with
      pc := nextPc,
      regs := r.set rd (optBin (fun a b => a.sshiftRight (b.toNat % 32)) (r.get rs1) (r.get rs2)) }
  | .OR rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin (· ||| ·) (r.get rs1) (r.get rs2)) }
  | .AND rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin (· &&& ·) (r.get rs1) (r.get rs2)) }
  | .MUL rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin (· * ·) (r.get rs1) (r.get rs2)) }
  | .MULH rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin rvMulh (r.get rs1) (r.get rs2)) }
  | .MULHSU rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin rvMulhsu (r.get rs1) (r.get rs2)) }
  | .MULHU rd rs1 rs2 =>
    some { sym with pc := nextPc, regs := r.set rd (optBin rvMulhu (r.get rs1) (r.get rs2)) }
  | .FENCE _ _ | .FENCE_I | .CFLUSH_D_L1 | .WFI => some { sym with pc := nextPc }
  | _ => none

/-- Parameterized MMIO/ROM load-store symbolic step (avoids unfolding `Boot0ImageData` in proofs).
-/
@[expose] def symExecMem (r8 : Nat → UInt8) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (sz : Nat) (op : Operation) (sym : SymBlockState) : Option SymBlockState :=
  let nextPc := sym.pc + BitVec.ofNat 32 sz
  let r := sym.regs
  match op with
  | .SW rs2 { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if isAligned .W32 addr && (boot0Aperture addr == .m0 || boot0Aperture addr == .m1) then
        let em' := match r.get rs2 with
          | some v => sym.emitted ++ [.write addr v 32]
          | none   => sym.emitted
        some { sym with pc := nextPc, emitted := em' }
      else none
    | none => none
  | .SH rs2 { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if isAligned .W16 addr && (boot0Aperture addr == .m0 || boot0Aperture addr == .m1) then
        let em' := match r.get rs2 with
          | some v => sym.emitted ++ [.write addr ((v.setWidth 16).zeroExtend 32) 16]
          | none   => sym.emitted
        some { sym with pc := nextPc, emitted := em' }
      else none
    | none => none
  | .SB rs2 { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if boot0Aperture addr == .m0 || boot0Aperture addr == .m1 then
        let em' := match r.get rs2 with
          | some v => sym.emitted ++ [.write addr ((v.setWidth 8).zeroExtend 32) 8]
          | none   => sym.emitted
        some { sym with pc := nextPc, emitted := em' }
      else none
    | none => none
  | .LW rd { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if isAligned .W32 addr then
        if boot0Aperture addr == .m0 || boot0Aperture addr == .m1 then
          some { sym with pc := nextPc, regs := r.set rd none }
        else if BOOT0_START.toNat ≤ addr.toNat ∧
          addr.toNat + 4 ≤ BOOT0_START.toNat + bao1xBoot0Size then
          some { sym with
            pc := nextPc,
            regs := r.set rd (some (r32 (addr.toNat - BOOT0_START.toNat))) }
        else none
      else none
    | none => none
  | .LHU rd { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if isAligned .W16 addr then
        if boot0Aperture addr == .m0 || boot0Aperture addr == .m1 then
          some { sym with pc := nextPc, regs := r.set rd none }
        else if BOOT0_START.toNat ≤ addr.toNat ∧
          addr.toNat + 2 ≤ BOOT0_START.toNat + bao1xBoot0Size then
          some { sym with
            pc := nextPc,
            regs := r.set rd (some ((r16 (addr.toNat - BOOT0_START.toNat)).zeroExtend 32)) }
        else none
      else none
    | none => none
  | .LBU rd { base := breg, offset := .int64 imm } =>
    match r.get breg with
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if boot0Aperture addr == .m0 || boot0Aperture addr == .m1 then
        some { sym with pc := nextPc, regs := r.set rd none }
      else if BOOT0_START.toNat ≤ addr.toNat ∧ addr.toNat < BOOT0_START.toNat + bao1xBoot0Size then
        some { sym with
          pc := nextPc,
          regs := r.set rd (some ((r8 (addr.toNat - BOOT0_START.toNat)).toBitVec.zeroExtend 32)) }
      else none
    | none => none
  | _ => none

/-- Pure M-mode Zicsr symbolic step (independent of memory and ROM bytes). -/
@[expose] def symExecCsr (sz : Nat) (op : Operation) (sym : SymBlockState) :
    Option SymBlockState :=
  let nextPc := sym.pc + BitVec.ofNat 32 sz
  let r := sym.regs
  match op with
  | .CSRRW rd rs1 csr =>
    if !isTrackedCsr csr then none
    else
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr),
        csrs := symCsrSet sym.csrs csr (r.get rs1) }
  | .CSRRS rd rs1 csr =>
    if !isTrackedCsr csr then none
    else if rs1 == .x0 then
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr) }
    else
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr),
        csrs := symCsrSet sym.csrs csr (optBin (· ||| ·) (symCsrGet sym.csrs csr) (r.get rs1)) }
  | .CSRRC rd rs1 csr =>
    if !isTrackedCsr csr then none
    else if rs1 == .x0 then
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr) }
    else
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr),
        csrs :=
          symCsrSet sym.csrs csr
            (optBin (fun a b => a &&& ~~~b) (symCsrGet sym.csrs csr) (r.get rs1)) }
  | .CSRRWI rd uimm csr =>
    if !isTrackedCsr csr then none
    else
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr),
        csrs := symCsrSet sym.csrs csr (some (BitVec.ofNat 32 (uimm % 32))) }
  | .CSRRSI rd uimm csr =>
    if !isTrackedCsr csr then none
    else if uimm % 32 == 0 then
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr) }
    else
      let mask := BitVec.ofNat 32 (uimm % 32)
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr),
        csrs := symCsrSet sym.csrs csr ((symCsrGet sym.csrs csr).map (· ||| mask)) }
  | .CSRRCI rd uimm csr =>
    if !isTrackedCsr csr then none
    else if uimm % 32 == 0 then
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr) }
    else
      let mask := BitVec.ofNat 32 (uimm % 32)
      some { sym with
        pc := nextPc,
        regs := r.set rd (symCsrGet sym.csrs csr),
        csrs := symCsrSet sym.csrs csr ((symCsrGet sym.csrs csr).map (fun a => a &&& ~~~mask)) }
  | _ => none

/-- Combined single-op symbolic step (`Alu <|> Mem <|> Csr`). -/
@[expose] def symExecOp (r8 : Nat → UInt8) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (sz : Nat) (op : Operation) (sym : SymBlockState) : Option SymBlockState :=
  match symExecAlu sz op sym with
  | some s => some s
  | none =>
    match symExecMem r8 r16 r32 sz op sym with
    | some s => some s
    | none => symExecCsr sz op sym

/-- Single symbolic step on `bao1x-boot0.img` at `sym.pc` matching `Kraken.RISCV.stepB .rv32imacM`.
-/
@[expose] def symExecStep (sym : SymBlockState) : Option SymBlockState :=
  match boot0FetchDecode sym.pc with
  | none => none
  | some (sz, ⟨op⟩) => symExecOp boot0ByteAt boot0U16At boot0U32At sz op sym

/-- Predicate that the single symbolic step at `sym.pc` executes a non-CSR instruction
(ALU/M/jump/MMIO/ROM). -/
@[expose] def symStepIsNonCsr (sym : SymBlockState) : Bool :=
  match boot0FetchDecode sym.pc with
  | none => false
  | some (sz, ⟨op⟩) =>
    (symExecAlu sz op sym).isSome || (symExecMem boot0ByteAt boot0U16At boot0U32At sz op sym).isSome

/-- Predicate that all `n` steps of `symExecSteps n sym` execute only non-CSR instructions. -/
private def symStepsAreNonCsr : Nat → SymBlockState → Bool
  | 0, _ => true
  | n + 1, sym =>
    symStepIsNonCsr sym &&
    match symExecStep sym with
    | none => false
    | some sym' => symStepsAreNonCsr n sym'

/-- Execute `n` consecutive symbolic steps directly on `bao1x-boot0.img`. -/
@[expose] def symExecSteps : Nat → SymBlockState → Option SymBlockState
  | 0, sym     => some sym
  | n + 1, sym =>
    match symExecStep sym with
    | none      => none
    | some sym' => symExecSteps n sym'

private theorem isTrackedCsr_spec {csr : BitVec 12} (h : isTrackedCsr csr = true) :
    csr = 0x300#12 ∨ csr = 0x304#12 ∨ csr = 0x305#12 ∨ csr = 0x340#12 ∨
    csr = 0x341#12 ∨ csr = 0x342#12 ∨ csr = 0x343#12 ∨ csr = 0xbc0#12 := by
  unfold isTrackedCsr at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> simp [h]

theorem csrAccessible_of_isTrackedCsr {csr : BitVec 12}
    (h : isTrackedCsr csr = true) (isWrite : Bool) :
    csrAccessible .M csr isWrite = true := by
  rcases isTrackedCsr_spec h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases isWrite <;> decide

private theorem csrFile_read_mip_irrel (c : CsrFile 32) (m : BitVec 32)
    {csr : BitVec 12} (hTr : isTrackedCsr csr = true) :
    ({ c with mip := m }).read csr = c.read csr := by
  rcases isTrackedCsr_spec hTr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem csrFile_read_write_eq (c : CsrFile 32) (v : BitVec 32)
    {csr : BitVec 12} (hTr : isTrackedCsr csr = true) :
    (c.write csr v).read csr = v := by
  rcases isTrackedCsr_spec hTr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem csrFile_read_write_ne (c : CsrFile 32) (v : BitVec 32)
    {c1 c2 : BitVec 12} (hTr : isTrackedCsr c1 = true) (hne : c1 ≠ c2) :
    (c.write c1 v).read c2 = c.read c2 := by
  rcases isTrackedCsr_spec hTr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold CsrFile.write CsrFile.read; simp [beq_false_of_ne hne.symm]

private theorem symCsrGet_sound {cs : List (BitVec 12 × BitVec 32)} {c : CsrFile 32}
    (hCsrs : ∀ p ∈ cs, c.read p.1 = p.2) {csr : BitVec 12} {x : BitVec 32}
    (h : symCsrGet cs csr = some x) : x = c.read csr := by
  unfold symCsrGet at h
  cases hf : cs.find? (fun p => p.1 == csr) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    injection h with hpx
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hp1 : p.1 = csr := beq_iff_eq.mp hpred
    rw [← hpx, ← hp1]
    exact (hCsrs p hmem).symm

private theorem symCsrSet_tracked {cs : List (BitVec 12 × BitVec 32)}
    (hTr : ∀ p ∈ cs, isTrackedCsr p.1 = true) {csr : BitVec 12} (hcTr : isTrackedCsr csr = true)
    (v : Option (BitVec 32)) :
    ∀ p ∈ symCsrSet cs csr v, isTrackedCsr p.1 = true := by
  intro p hp
  unfold symCsrSet at hp
  cases v with
  | none =>
    exact hTr p (List.mem_filter.mp hp).1
  | some x =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hcTr
    · exact hTr p (List.mem_filter.mp hp').1

private theorem symCsrSet_sound {cs : List (BitVec 12 × BitVec 32)} {c : CsrFile 32}
    (hCsrs : ∀ p ∈ cs, c.read p.1 = p.2) {csr : BitVec 12} (hcTr : isTrackedCsr csr = true)
    (v : BitVec 32) (sv : Option (BitVec 32)) (hv : ∀ x, sv = some x → x = v) :
    ∀ p ∈ symCsrSet cs csr sv, (c.write csr v).read p.1 = p.2 := by
  intro p hp
  unfold symCsrSet at hp
  cases sv with
  | none =>
    have hf := List.mem_filter.mp hp
    have hne : csr ≠ p.1 := fun heq => by simp [heq] at hf
    rw [csrFile_read_write_ne c v hcTr hne]
    exact hCsrs p hf.1
  | some x =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hxv := hv x rfl
      subst hxv
      exact csrFile_read_write_eq c x hcTr
    · have hf := List.mem_filter.mp hp'
      have hne : csr ≠ p.1 := fun heq => by simp [heq] at hf
      rw [csrFile_read_write_ne c v hcTr hne]
      exact hCsrs p hf.1

theorem optMap_sound (f : BitVec 32 → BitVec 32) {oa : Option (BitVec 32)} {a : BitVec 32}
    (ha : ∀ x, oa = some x → x = a) :
    ∀ y, oa.map f = some y → y = f a := by
  intro y hy
  cases oa with
  | none => cases hy
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at hy
    rw [← hy, ha x rfl]

private theorem optBin_sound (f : BitVec 32 → BitVec 32 → BitVec 32)
    {oa ob : Option (BitVec 32)} {a b : BitVec 32}
    (ha : ∀ x, oa = some x → x = a) (hb : ∀ x, ob = some x → x = b) :
    ∀ y, optBin f oa ob = some y → y = f a b := by
  intro y hy
  cases oa with
  | none => cases hy
  | some x1 =>
    cases ob with
    | none => cases hy
    | some x2 =>
      simp only [optBin, Option.some.injEq] at hy
      rw [← hy, ha x1 rfl, hb x2 rfl]

theorem pc64_add_nat (a : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (((pc64 a).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      pc64 (a + BitVec.ofNat 32 sz) := by
  rw [pc32_pc64]; rfl

theorem pc64_add_int64_setWidth32 (a : BitVec 32) (imm : Int64) :
    (pc64 a + imm).toBitVec.setWidth 32 = a + imm.toBitVec.setWidth 32 := by
  unfold pc64
  apply BitVec.eq_of_toNat_eq
  change ((a.setWidth 64 + imm.toBitVec).setWidth 32).toNat = (a + imm.toBitVec.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 := a.isLt
  have h2 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  rw [h2, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  rw [Nat.add_mod, Nat.mod_eq_of_lt h1]

private theorem pcInImage_of_fetchDecodeFast {r16 : Nat → BitVec 16} {r32 : Nat → BitVec 32}
    {pc : BitVec 32} {p : Nat × Kraken.RISCV.Instr}
    (hDec : fetchDecodeFast r16 r32 pc = some p) :
    pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 pc) := by
  unfold fetchDecodeFast at hDec
  split at hDec
  · rename_i hCond
    unfold pcInImage
    rw [pc64_toUInt64_toNat, bao1xBoot0Bytes_size]
    have hSz : bao1xBoot0Size = 93296 := rfl
    rw [hSz] at hCond
    exact ⟨by decide, hCond.1, hCond.2.1⟩
  · cases hDec

theorem pcInImage_of_boot0FetchDecode {pc : BitVec 32} {p : Nat × Kraken.RISCV.Instr}
    (hDec : boot0FetchDecode pc = some p) :
    pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 pc) :=
  pcInImage_of_fetchDecodeFast hDec

theorem require_access_evalMmio {w : Nat} (priv : PrivMode) (env : MmioEnv w)
    (orig : MachineState w) (tick : Nat) (log : List (MmioEvent w))
    (access : Std.Rco (Kraken.AddressBound w) → (Unit → Effects w) → Effects w)
    {uCause : Nat}
    (hAcc : ∀ span ok,
      evalEffectsMmio priv env orig tick log (access span ok) uCause =
        evalEffectsMmio priv env orig tick log (ok ()) uCause)
    (addr bytes : BitVec w) (ok : Unit → Effects w) :
    evalEffectsMmio priv env orig tick log
        (Kraken.require_access access addr bytes ok) uCause =
      evalEffectsMmio priv env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact hAcc _ _
  · rw [hAcc, hAcc]

theorem evalEffectsMmio_load_elim {env : MmioEnv 32} {stIn : MachineState 32} {tick : Nat}
    {log : List (MmioEvent 32)} {d : MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {ret : mw.type → MachineData 32 → Effects 32}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)} {uCause : Nat}
    (h : evalEffectsMmio .M env stIn tick log (d.load addr mw ret) uCause = some (mach', log')) :
    (mach'.pc = pc64 (stIn.data.csrs.mtvec &&& ~~~3#32) ∧
      mach'.data.csrs.mtvec = stIn.data.csrs.mtvec) ∨
    (∃ val d' log1, d'.csrs.mtvec = d.csrs.mtvec ∧
      evalEffectsMmio .M env stIn tick log1 (ret val d') uCause = some (mach', log')) := by
  unfold MachineData.load at h; split at h
  · dsimp only [evalEffectsMmio, mModeTrap] at h
    injection h with hp; injection hp with hm _; subst hm; exact Or.inl ⟨rfl, rfl⟩
  · rw [require_access_evalMmio .M env stIn tick log .require_read_access (fun _ _ => rfl)] at h
    cases hm : Mem.loadInt d.dmem addr mw.bytes with
    | some _ => rw [hm] at h; exact Or.inr ⟨_, d, log, rfl, h⟩
    | none => rw [hm] at h; dsimp only [evalEffectsMmio] at h; exact Or.inr ⟨_, _, _, rfl, h⟩

theorem evalEffectsMmio_store_elim {env : MmioEnv 32} {stIn : MachineState 32} {tick : Nat}
    {log : List (MmioEvent 32)} {d : MachineData 32} {addr : BitVec 32} {mw : MemWidth}
    {v : mw.type} {ret : MachineData 32 → Effects 32}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)} {uCause : Nat}
    (h : evalEffectsMmio .M env stIn tick log (d.store addr v ret) uCause = some (mach', log')) :
    (mach'.pc = pc64 (stIn.data.csrs.mtvec &&& ~~~3#32) ∧
      mach'.data.csrs.mtvec = stIn.data.csrs.mtvec) ∨
    (∃ d' log1, d'.csrs.mtvec = d.csrs.mtvec ∧
      evalEffectsMmio .M env stIn tick log1 (ret d') uCause = some (mach', log')) := by
  unfold MachineData.store at h; split at h
  · dsimp only [evalEffectsMmio, mModeTrap] at h
    injection h with hp; injection hp with hm _; subst hm; exact Or.inl ⟨rfl, rfl⟩
  · rw [require_access_evalMmio .M env stIn tick log .require_write_access (fun _ _ => rfl)] at h
    cases hm : Mem.loadInt d.dmem addr mw.bytes with
    | some _ =>
      rw [hm] at h; dsimp only at h
      exact Or.inr ⟨{ d with dmem := Mem.storeInt d.dmem addr mw.bytes v.toInt }, log, rfl, h⟩
    | none => rw [hm] at h; dsimp only [evalEffectsMmio] at h; exact Or.inr ⟨_, _, rfl, h⟩

theorem evalEffectsMmio_jmp_elim {env : MmioEnv 32} {stIn : MachineState 32} {tick : Nat}
    {log : List (MmioEvent 32)} {d' : MachineData 32} {tgt : Int64}
    {mach' : MachineState 32} {log' : List (MmioEvent 32)} {uCause : Nat}
    (h : evalEffectsMmio .M env stIn tick log
      (let tgtWord : BitVec 32 := tgt.toBitVec.setWidth 32
       if tgtWord.toNat % 2 = 0 then .done ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
       else .gp_unaligned tgtWord 2) uCause = some (mach', log')) :
    (mach'.pc = pc64 (stIn.data.csrs.mtvec &&& ~~~3#32) ∧
      mach'.data.csrs.mtvec = stIn.data.csrs.mtvec) ∨
    (mach'.pc = pc64 (tgt.toBitVec.setWidth 32) ∧ mach'.data = d') := by
  dsimp only at h; split at h
  · dsimp only [evalEffectsMmio] at h
    injection h with hp; injection hp with hm _; subst hm; exact Or.inr ⟨rfl, rfl⟩
  · dsimp only [evalEffectsMmio, mModeTrap] at h
    injection h with hp; injection hp with hm _; subst hm; exact Or.inl ⟨rfl, rfl⟩

private theorem isTrackedCsr_of_not_neg {csr : BitVec 12} (h : (!isTrackedCsr csr) ≠ true) :
    isTrackedCsr csr = true := by
  cases hc : isTrackedCsr csr with
  | true => rfl
  | false => exfalso; exact h (by simp [hc])

theorem bv32_ofInt_natCast (x : BitVec 32) : BitVec.ofInt 32 (x.toNat : Int) = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
  have hlt := x.isLt; omega

private theorem bv16_ofInt_natCast (x : BitVec 16) : BitVec.ofInt 16 (x.toNat : Int) = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
  have hlt := x.isLt; omega

private theorem bv8_ofInt_natCast (b : UInt8) : BitVec.ofInt 8 (b.toNat : Int) = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
  have hlt : b.toBitVec.toNat < 2 ^ 8 := b.toBitVec.isLt
  change ((b.toBitVec.toNat : Int) % (2 ^ 8 : Nat)).toNat = b.toBitVec.toNat
  omega

private theorem boot0_rom_addr_eq (addr : BitVec 32) (hLo : BOOT0_START.toNat ≤ addr.toNat) :
    BOOT0_START + BitVec.ofNat 32 (addr.toNat - BOOT0_START.toNat) = addr := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt := addr.isLt
  have hsub : (addr.toNat - BOOT0_START.toNat) % 2 ^ 32 = addr.toNat - BOOT0_START.toNat :=
    Nat.mod_eq_of_lt (by omega)
  rw [hsub, Nat.add_sub_of_le hLo, Nat.mod_eq_of_lt hlt]

theorem bv32_signExtend_self (x : BitVec 32) : x.signExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bv32_zeroExtend_self (x : BitVec 32) : x.zeroExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bv32_setWidth_self (x : BitVec 32) : x.setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- Parameterized memory-layout predicate (abstracting over ROM read functions for fast
elaboration). -/
private def GenMmioMemLayout (r8 : Nat → UInt8) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (dmem : Mem 32) : Prop :=
  (∀ addr : BitVec 32, (boot0Aperture addr = .m0 ∨ boot0Aperture addr = .m1) →
    ∀ wBytes, wBytes > 0 → Mem.loadInt dmem addr wBytes = none) ∧
  (∀ off < bao1xBoot0Size,
    Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) 1 = some ((r8 off).toNat : Int)) ∧
  (∀ off, off + 2 ≤ bao1xBoot0Size →
    Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) 2 = some ((r16 off).toNat : Int)) ∧
  (∀ off, off + 4 ≤ bao1xBoot0Size →
    Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) 4 = some ((r32 off).toNat : Int))

/-- Core single-step evaluation postcondition independent of concrete `bao1xBoot0Bytes`. -/
private def SymEvalPost (env : MmioEnv 32) (sz : Nat) (op : Operation)
    (_sym sym' : SymBlockState) (stIn : MachineState 32) (tick : Nat)
    (log : List (MmioEvent 32)) (csrsUnchanged : Bool) : Prop :=
  (∀ p ∈ sym'.csrs, isTrackedCsr p.1 = true) ∧
  ∃ mach' log',
    (∀ uCause : Nat,
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log')) ∧
    mach'.data.dmem = stIn.data.dmem ∧
    (csrsUnchanged = true → mach'.data.csrs = stIn.data.csrs) ∧
    sym'.matches { mach := mach', mmioLog := log', tick := tick + 1 } ∧
    MmioLogExtends log log' ∧
    HasOrderedMmio log' sym'.emitted

private theorem symExecAlu_sound (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hPc : stIn.pc = pc64 sym.pc)
    (hRegs : sym.regs.agrees stIn.data.regs)
    (hCsrs : ∀ p ∈ sym.csrs, stIn.data.csrs.read p.1 = p.2)
    (hOrd : HasOrderedMmio log sym.emitted)
    (hStep : symExecAlu sz op sym = some sym') :
    SymEvalPost env sz op sym sym' stIn tick log true := by
  have hReg : ∀ (rd : Reg) (v : BitVec 32) (sv : Option (BitVec 32)),
      (∀ x, sv = some x → x = v) →
      sym' = { sym with pc := sym.pc + BitVec.ofNat 32 sz, regs := sym.regs.set rd sv } →
      (∀ uCause : Nat,
        evalEffectsMmio bao1xCfg.priv env stIn tick log
          (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause =
          some (⟨{ stIn.data with regs := stIn.data.regs.set rd v },
                 pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log)) →
      SymEvalPost env sz op sym sym' stIn tick log true := by
    intro rd v sv hv hEq hEv; subst hEq
    exact ⟨hTr, _, log, hEv, rfl, fun _ => rfl,
      ⟨rfl, SymRegs.set_agrees hRegs rd v sv hv, hCsrs⟩, MmioLogExtends.refl _, hOrd⟩
  have hNop :
      sym' = { sym with pc := sym.pc + BitVec.ofNat 32 sz } →
      (∀ uCause : Nat,
        evalEffectsMmio bao1xCfg.priv env stIn tick log
          (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause =
          some (⟨stIn.data, pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log)) →
      SymEvalPost env sz op sym sym' stIn tick log true := by
    intro hEq hEv; subst hEq
    exact ⟨hTr, _, log, hEv, rfl, fun _ => rfl, ⟨rfl, hRegs, hCsrs⟩, MmioLogExtends.refl _, hOrd⟩
  unfold symExecAlu at hStep
  cases op with
  | LUI rd imm =>
    cases imm with
    | int64 i =>
      injection hStep with hEq
      refine hReg rd ((i.toBitVec.setWidth 32) <<< 12) (some ((i.toBitVec.setWidth 32) <<< 12))
        (fun _ h => (Option.some.inj h).symm) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [bv32_signExtend_self, hPc, pc64_add_nat]
    | _ => cases hStep
  | AUIPC rd imm =>
    cases imm with
    | int64 i =>
      injection hStep with hEq
      refine hReg rd (sym.pc + ((i.toBitVec.setWidth 32) <<< 12))
        (some (sym.pc + ((i.toBitVec.setWidth 32) <<< 12)))
        (fun _ h => (Option.some.inj h).symm) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat, pc32_pc64, bv32_signExtend_self]
    | _ => cases hStep
  | JAL rd target =>
    cases target with
    | int64 imm =>
      dsimp only at hStep; split at hStep
      · rename_i hAl; injection hStep with hEq; subst hEq
        refine ⟨hTr,
          ⟨{ stIn.data with regs := stIn.data.regs.set rd (sym.pc + BitVec.ofNat 32 sz) },
          pc64 (sym.pc + imm.toBitVec.setWidth 32)⟩, log, ?_, rfl, fun _ => rfl,
          ⟨rfl, SymRegs.set_agrees hRegs rd _ _ (fun _ h => (Option.some.inj h).symm), hCsrs⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
        rw [hPc, pc64_add_nat, pc32_pc64, pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte]
        rfl
      · cases hStep
    | _ => cases hStep
  | JALR rd rs1 off =>
    cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hBase : sym.regs.get rs1 with
      | none => rw [hBase] at hStep; cases hStep
      | some base =>
        rw [hBase] at hStep; dsimp only at hStep; split at hStep
        · rename_i hAl; injection hStep with hEq; subst hEq
          have hRs1 : stIn.data.regs.get rs1 = base := hRegs rs1 base hBase
          refine ⟨hTr,
            ⟨{ stIn.data with regs := stIn.data.regs.set rd (sym.pc + BitVec.ofNat 32 sz) },
            pc64 ((base + imm.toBitVec.setWidth 32) &&& ~~~1#32)⟩, log, ?_, rfl, fun _ => rfl,
            ⟨rfl, SymRegs.set_agrees hRegs rd _ _ (fun _ h => (Option.some.inj h).symm), hCsrs⟩,
            MmioLogExtends.refl _, hOrd⟩
          intro uCause
          unfold execDecoded Instr.interp Operation.interp MachineData.setReg
          have hTgtEq :
            (Int64.ofBitVec
              (((base + imm.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
                =
              (base + imm.toBitVec.setWidth 32) &&& ~~~1#32 :=
            pc32_pc64 ((base + imm.toBitVec.setWidth 32) &&& ~~~1#32)
          have hLinkEq :
            (Int64.ofBitVec ((sym.pc + BitVec.ofNat 32 sz).zeroExtend 64)).toBitVec.setWidth 32 =
              sym.pc + BitVec.ofNat 32 sz :=
            pc32_pc64 (sym.pc + BitVec.ofNat 32 sz)
          simp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
            bao1xCfg, hPc, hRs1, pc32_pc64, hTgtEq, hLinkEq, hAl, ↓reduceIte]
          rfl
        · cases hStep
    | _ => cases hStep
  | ADDI rd rs1 imm =>
    cases imm with
    | int64 i =>
      injection hStep with hEq
      refine hReg rd (stIn.data.regs.get rs1 + i.toBitVec.setWidth 32) _
        (optMap_sound (fun x => x + i.toBitVec.setWidth 32) (fun x hx => (hRegs rs1 x hx).symm))
          hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat]
    | _ => cases hStep
  | SLTI rd rs1 imm =>
    cases imm with
    | int64 i =>
      injection hStep with hEq
      refine hReg rd
        (if (stIn.data.regs.get rs1).slt (i.toBitVec.setWidth 32) then 1#32 else 0#32) _
        (optMap_sound (fun x => if x.slt (i.toBitVec.setWidth 32) then 1#32 else 0#32)
          (fun x hx => (hRegs rs1 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat]
      by_cases hlt : (stIn.data.regs.get rs1).slt (i.toBitVec.setWidth 32) = true <;> simp [hlt]
    | _ => cases hStep
  | SLTIU rd rs1 imm =>
    cases imm with
    | int64 i =>
      injection hStep with hEq
      refine hReg rd
        (if (stIn.data.regs.get rs1).ult (i.toBitVec.setWidth 32) then 1#32 else 0#32) _
        (optMap_sound (fun x => if x.ult (i.toBitVec.setWidth 32) then 1#32 else 0#32)
          (fun x hx => (hRegs rs1 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat]
      by_cases hlt : (stIn.data.regs.get rs1).ult (i.toBitVec.setWidth 32) = true <;> simp [hlt]
    | _ => cases hStep
  | XORI rd rs1 imm =>
    cases imm with
    | int64 i =>
      injection hStep with hEq
      refine hReg rd (stIn.data.regs.get rs1 ^^^ i.toBitVec.setWidth 32) _
        (optMap_sound (fun x => x ^^^ i.toBitVec.setWidth 32) (fun x hx => (hRegs rs1 x hx).symm))
          hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat]
    | _ => cases hStep
  | ORI rd rs1 imm =>
    cases imm with
    | int64 i =>
      injection hStep with hEq
      refine hReg rd (stIn.data.regs.get rs1 ||| i.toBitVec.setWidth 32) _
        (optMap_sound (fun x => x ||| i.toBitVec.setWidth 32) (fun x hx => (hRegs rs1 x hx).symm))
          hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat]
    | _ => cases hStep
  | ANDI rd rs1 imm =>
    cases imm with
    | int64 i =>
      injection hStep with hEq
      refine hReg rd (stIn.data.regs.get rs1 &&& i.toBitVec.setWidth 32) _
        (optMap_sound (fun x => x &&& i.toBitVec.setWidth 32) (fun x hx => (hRegs rs1 x hx).symm))
          hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat]
    | _ => cases hStep
  | SLLI rd rs1 sh =>
    dsimp only at hStep; split at hStep
    · rename_i hSh; injection hStep with hEq
      refine hReg rd (stIn.data.regs.get rs1 <<< sh) _
        (optMap_sound (fun x => x <<< sh) (fun x hx => (hRegs rs1 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
      rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
    · cases hStep
  | SRLI rd rs1 sh =>
    dsimp only at hStep; split at hStep
    · rename_i hSh; injection hStep with hEq
      refine hReg rd ((stIn.data.regs.get rs1).ushiftRight sh) _
        (optMap_sound (fun x => x.ushiftRight sh) (fun x hx => (hRegs rs1 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
      rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
    · cases hStep
  | SRAI rd rs1 sh =>
    dsimp only at hStep; split at hStep
    · rename_i hSh; injection hStep with hEq
      refine hReg rd ((stIn.data.regs.get rs1).sshiftRight sh) _
        (optMap_sound (fun x => x.sshiftRight sh) (fun x hx => (hRegs rs1 x hx).symm)) hEq.symm ?_
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
      rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
    · cases hStep
  | ADD rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (stIn.data.regs.get rs1 + stIn.data.regs.get rs2) _
      (optBin_sound (· + ·) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | SUB rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (stIn.data.regs.get rs1 - stIn.data.regs.get rs2) _
      (optBin_sound (· - ·) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | SLL rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (stIn.data.regs.get rs1 <<< ((stIn.data.regs.get rs2).toNat % 32)) _
      (optBin_sound (fun a b => a <<< (b.toNat % 32)) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | SLT rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (if (stIn.data.regs.get rs1).slt (stIn.data.regs.get rs2) then 1#32 else 0#32) _
      (optBin_sound (fun a b => if a.slt b then 1#32 else 0#32) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | SLTU rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (if (stIn.data.regs.get rs1).ult (stIn.data.regs.get rs2) then 1#32 else 0#32) _
      (optBin_sound (fun a b => if a.ult b then 1#32 else 0#32) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | XOR rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (stIn.data.regs.get rs1 ^^^ stIn.data.regs.get rs2) _
      (optBin_sound (· ^^^ ·) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | SRL rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd ((stIn.data.regs.get rs1).ushiftRight ((stIn.data.regs.get rs2).toNat % 32)) _
      (optBin_sound (fun a b => a.ushiftRight (b.toNat % 32)) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | SRA rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd ((stIn.data.regs.get rs1).sshiftRight ((stIn.data.regs.get rs2).toNat % 32)) _
      (optBin_sound (fun a b => a.sshiftRight (b.toNat % 32)) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | OR rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (stIn.data.regs.get rs1 ||| stIn.data.regs.get rs2) _
      (optBin_sound (· ||| ·) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | AND rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (stIn.data.regs.get rs1 &&& stIn.data.regs.get rs2) _
      (optBin_sound (· &&& ·) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | MUL rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (stIn.data.regs.get rs1 * stIn.data.regs.get rs2) _
      (optBin_sound (· * ·) (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | MULH rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (rvMulh (stIn.data.regs.get rs1) (stIn.data.regs.get rs2)) _
      (optBin_sound rvMulh (fun x hx => (hRegs rs1 x hx).symm) (fun x hx => (hRegs rs2 x hx).symm))
        hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | MULHSU rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (rvMulhsu (stIn.data.regs.get rs1) (stIn.data.regs.get rs2)) _
      (optBin_sound rvMulhsu (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | MULHU rd rs1 rs2 =>
    injection hStep with hEq
    refine hReg rd (rvMulhu (stIn.data.regs.get rs1) (stIn.data.regs.get rs2)) _
      (optBin_sound rvMulhu (fun x hx => (hRegs rs1 x hx).symm)
        (fun x hx => (hRegs rs2 x hx).symm)) hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | FENCE _ _ =>
    injection hStep with hEq
    refine hNop hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | FENCE_I =>
    injection hStep with hEq
    refine hNop hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | CFLUSH_D_L1 =>
    injection hStep with hEq
    refine hNop hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | WFI =>
    injection hStep with hEq
    refine hNop hEq.symm ?_
    intro uCause
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]; rw [hPc, pc64_add_nat]
  | _ => cases hStep

private theorem symExecMem_sound (r8 : Nat → UInt8) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    (hLayout : GenMmioMemLayout r8 r16 r32 stIn.data.dmem)
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hPc : stIn.pc = pc64 sym.pc)
    (hRegs : sym.regs.agrees stIn.data.regs)
    (hCsrs : ∀ p ∈ sym.csrs, stIn.data.csrs.read p.1 = p.2)
    (hOrd : HasOrderedMmio log sym.emitted)
    (hStep : symExecMem r8 r16 r32 sz op sym = some sym') :
    SymEvalPost env sz op sym sym' stIn tick log true := by
  unfold symExecMem at hStep
  cases op with
  | SW rs2 dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hBase : sym.regs.get breg with
      | none => rw [hBase] at hStep; cases hStep
      | some base =>
        rw [hBase] at hStep; dsimp only at hStep; split at hStep
        · rename_i hCond; injection hStep with hEq; subst hEq
          have hAl : isAligned .W32 (base + imm.toBitVec.setWidth 32) = true :=
            (Bool.and_eq_true _ _).mp hCond |>.1
          have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
                     boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
            rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCond).2 with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          have hNone := hLayout.1 _ hAp 4 (by decide)
          have hB := hRegs breg base hBase
          let ev : MmioEvent 32 :=
            .write (base + imm.toBitVec.setWidth 32) (stIn.data.regs.get rs2) 32
          refine ⟨hTr, ⟨stIn.data, pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, ev :: log, ?_, rfl,
            fun _ => rfl, ⟨rfl, hRegs, hCsrs⟩, ⟨[ev], rfl⟩, ?_⟩
          · intro uCause
            unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
              MemWidth.bytes]
            rw [hB]; simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl)]
            rw [hNone]
            dsimp only [evalEffectsMmio, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
            rw [hPc, pc64_add_nat, bv32_setWidth_self, Int.toBytes_length,
              BitVec.ofInt_ofBytes_toBytes 32 4 rfl]
          · cases hRs2 : sym.regs.get rs2 with
            | none => exact hasOrderedMmio_cons_head ev hOrd
            | some v =>
              have hEvEq : ev = .write (base + imm.toBitVec.setWidth 32) v 32 := by
                simp [ev, hRegs rs2 v hRs2]
              rw [hEvEq]; exact hasOrderedMmio_snoc_new _ hOrd (MmioLogExtends.refl _)
        · cases hStep
    | _ => cases hStep
  | SH rs2 dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hBase : sym.regs.get breg with
      | none => rw [hBase] at hStep; cases hStep
      | some base =>
        rw [hBase] at hStep; dsimp only at hStep; split at hStep
        · rename_i hCond; injection hStep with hEq; subst hEq
          have hAl : isAligned .W16 (base + imm.toBitVec.setWidth 32) = true :=
            (Bool.and_eq_true _ _).mp hCond |>.1
          have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
                     boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
            rcases (Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCond).2 with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          have hNone := hLayout.1 _ hAp 2 (by decide)
          have hB := hRegs breg base hBase
          let ev : MmioEvent 32 :=
            .write (base + imm.toBitVec.setWidth 32)
              (((stIn.data.regs.get rs2).setWidth 16).zeroExtend 32) 16
          refine ⟨hTr, ⟨stIn.data, pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, ev :: log, ?_, rfl,
            fun _ => rfl, ⟨rfl, hRegs, hCsrs⟩, ⟨[ev], rfl⟩, ?_⟩
          · intro uCause
            unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
              MemWidth.bytes]
            rw [hB]; simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl)]
            rw [hNone]; dsimp only [evalEffectsMmio]
            have hB16 : ∀ b : BitVec 16, BitVec.ofBytes 32 (b.toBytes 2) = b.zeroExtend 32 :=
              fun b => by
                unfold BitVec.ofBytes BitVec.toBytes BitVec.zeroExtend
                rw [ofBytes_toBytes]
                dsimp only [Int.take]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
                split <;> have := b.isLt <;> omega
            rw [Int.toBytes_length, hB16, hPc, pc64_add_nat]
          · cases hRs2 : sym.regs.get rs2 with
            | none => exact hasOrderedMmio_cons_head ev hOrd
            | some v =>
              have hEvEq : ev =
                .write (base + imm.toBitVec.setWidth 32) ((v.setWidth 16).zeroExtend 32) 16 :=
                  by simp [ev, hRegs rs2 v hRs2]
              rw [hEvEq]; exact hasOrderedMmio_snoc_new _ hOrd (MmioLogExtends.refl _)
        · cases hStep
    | _ => cases hStep
  | SB rs2 dst =>
    rcases dst with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hBase : sym.regs.get breg with
      | none => rw [hBase] at hStep; cases hStep
      | some base =>
        rw [hBase] at hStep; dsimp only at hStep; split at hStep
        · rename_i hApB; injection hStep with hEq; subst hEq
          have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
                     boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
            rcases (Bool.or_eq_true _ _).mp hApB with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          have hNone := hLayout.1 _ hAp 1 (by decide)
          have hB := hRegs breg base hBase
          let ev : MmioEvent 32 :=
            .write (base + imm.toBitVec.setWidth 32)
              (((stIn.data.regs.get rs2).setWidth 8).zeroExtend 32) 8
          refine ⟨hTr, ⟨stIn.data, pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, ev :: log, ?_, rfl,
            fun _ => rfl, ⟨rfl, hRegs, hCsrs⟩, ⟨[ev], rfl⟩, ?_⟩
          · intro uCause
            unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
              MemWidth.bytes, isAligned]
            rw [hB]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl)]
            rw [hNone]; dsimp only [evalEffectsMmio]
            have hB8 : ∀ b : BitVec 8, BitVec.ofBytes 32 (b.toBytes 1) = b.zeroExtend 32 :=
              fun b => by
                unfold BitVec.ofBytes BitVec.toBytes BitVec.zeroExtend
                rw [ofBytes_toBytes]
                dsimp only [Int.take]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
                split <;> have := b.isLt <;> omega
            rw [Int.toBytes_length, hB8, hPc, pc64_add_nat]
          · cases hRs2 : sym.regs.get rs2 with
            | none => exact hasOrderedMmio_cons_head ev hOrd
            | some v =>
              have hEvEq : ev =
                .write (base + imm.toBitVec.setWidth 32) ((v.setWidth 8).zeroExtend 32) 8 :=
                  by simp [ev, hRegs rs2 v hRs2]
              rw [hEvEq]; exact hasOrderedMmio_snoc_new _ hOrd (MmioLogExtends.refl _)
        · cases hStep
    | _ => cases hStep
  | LW rd src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hBase : sym.regs.get breg with
      | none => rw [hBase] at hStep; cases hStep
      | some base =>
        rw [hBase] at hStep; dsimp only at hStep; split at hStep
        · rename_i hAl
          have hB := hRegs breg base hBase
          split at hStep
          · rename_i hApB; injection hStep with hEq; subst hEq
            have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
                       boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
              rcases (Bool.or_eq_true _ _).mp hApB with h0 | h1
              · exact Or.inl (beq_iff_eq.mp h0)
              · exact Or.inr (beq_iff_eq.mp h1)
            have hNone := hLayout.1 _ hAp 4 (by decide)
            let rv := env.mmioRead tick (base + imm.toBitVec.setWidth 32) 32
            let ev : MmioEvent 32 := .read (base + imm.toBitVec.setWidth 32) rv 32
            refine ⟨hTr, ⟨{ stIn.data with regs := stIn.data.regs.set rd rv },
              pc64 (sym.pc + BitVec.ofNat 32 sz)⟩,
              ev :: log, ?_, rfl, fun _ => rfl,
                ⟨rfl, SymRegs.set_agrees hRegs rd rv none (fun _ h => by cases h), hCsrs⟩,
              ⟨[ev], rfl⟩, hasOrderedMmio_cons_head ev hOrd⟩
            intro uCause
            unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
              MemExpr.eval
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
              MemWidth.bytes]
            rw [hB]; simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
            rw [hNone]
            dsimp only [evalEffectsMmio, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
            rw [hPc, pc64_add_nat, BitVec.ofInt_ofBytes_toBytes 32 4 rfl,
              bv32_signExtend_self, bv32_zeroExtend_self]
          · split at hStep
            · rename_i hRom; injection hStep with hEq; subst hEq
              let addr := base + imm.toBitVec.setWidth 32
              let offN := addr.toNat - BOOT0_START.toNat
              have hOff : offN + 4 ≤ bao1xBoot0Size := by
                dsimp only [offN, addr]; have h1 := hRom.1; have h2 := hRom.2; omega
              have hLoad : Mem.loadInt stIn.data.dmem addr 4 = some ((r32 offN).toNat : Int) := by
                rw [← boot0_rom_addr_eq addr hRom.1]; exact hLayout.2.2.2 offN hOff
              refine ⟨hTr, ⟨{ stIn.data with regs := stIn.data.regs.set rd (r32 offN) },
                pc64 (sym.pc + BitVec.ofNat 32 sz)⟩,
                log, ?_, rfl, fun _ => rfl,
                  ⟨rfl,
                    SymRegs.set_agrees hRegs rd _ (some (r32 offN))
                      (fun _ h => (Option.some.inj h).symm), hCsrs⟩,
                MmioLogExtends.refl _, hOrd⟩
              intro uCause
              unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
                MemExpr.eval
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
                MemWidth.bytes]
              rw [hB]; simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
              change evalEffectsMmio bao1xCfg.priv env stIn tick log
                (match Mem.loadInt stIn.data.dmem addr 4 with | _ => _) uCause = _
              rw [hLoad]; dsimp only [evalEffectsMmio, MemWidth.bits]
              rw [bv32_ofInt_natCast, bv32_signExtend_self, hPc, pc64_add_nat]
            · cases hStep
        · cases hStep
    | _ => cases hStep
  | LHU rd src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hBase : sym.regs.get breg with
      | none => rw [hBase] at hStep; cases hStep
      | some base =>
        rw [hBase] at hStep; dsimp only at hStep; split at hStep
        · rename_i hAl
          have hB := hRegs breg base hBase
          split at hStep
          · rename_i hApB; injection hStep with hEq; subst hEq
            have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
                       boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
              rcases (Bool.or_eq_true _ _).mp hApB with h0 | h1
              · exact Or.inl (beq_iff_eq.mp h0)
              · exact Or.inr (beq_iff_eq.mp h1)
            have hNone := hLayout.1 _ hAp 2 (by decide)
            let rv := env.mmioRead tick (base + imm.toBitVec.setWidth 32) 16
            let ev : MmioEvent 32 := .read (base + imm.toBitVec.setWidth 32) (rv.zeroExtend 32) 16
            refine ⟨hTr, ⟨{ stIn.data with regs := stIn.data.regs.set rd (rv.zeroExtend 32) },
              pc64 (sym.pc + BitVec.ofNat 32 sz)⟩,
              ev :: log, ?_, rfl, fun _ => rfl,
                ⟨rfl, SymRegs.set_agrees hRegs rd _ none (fun _ h => by cases h), hCsrs⟩,
              ⟨[ev], rfl⟩, hasOrderedMmio_cons_head ev hOrd⟩
            intro uCause
            unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
              MemExpr.eval
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
              MemWidth.bytes]
            rw [hB]; simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
            rw [hNone]
            dsimp only [evalEffectsMmio, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
            rw [BitVec.ofInt_ofBytes_toBytes 16 2 rfl, hPc, pc64_add_nat]
          · split at hStep
            · rename_i hRom; injection hStep with hEq; subst hEq
              let addr := base + imm.toBitVec.setWidth 32
              let offN := addr.toNat - BOOT0_START.toNat
              have hOff : offN + 2 ≤ bao1xBoot0Size := by
                dsimp only [offN, addr]; have h1 := hRom.1; have h2 := hRom.2; omega
              have hLoad : Mem.loadInt stIn.data.dmem addr 2 = some ((r16 offN).toNat : Int) := by
                rw [← boot0_rom_addr_eq addr hRom.1]; exact hLayout.2.2.1 offN hOff
              refine ⟨hTr,
                ⟨{ stIn.data with regs := stIn.data.regs.set rd ((r16 offN).zeroExtend 32) },
                  pc64 (sym.pc + BitVec.ofNat 32 sz)⟩,
                log, ?_, rfl, fun _ => rfl,
                  ⟨rfl,
                    SymRegs.set_agrees hRegs rd _ (some ((r16 offN).zeroExtend 32))
                      (fun _ h => (Option.some.inj h).symm), hCsrs⟩,
                MmioLogExtends.refl _, hOrd⟩
              intro uCause
              unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
                MemExpr.eval
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
                MemWidth.bytes]
              rw [hB]; simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
              change evalEffectsMmio bao1xCfg.priv env stIn tick log
                (match Mem.loadInt stIn.data.dmem addr 2 with | _ => _) uCause = _
              rw [hLoad]; dsimp only [evalEffectsMmio, MemWidth.bits]
              rw [bv16_ofInt_natCast, hPc, pc64_add_nat]
            · cases hStep
        · cases hStep
    | _ => cases hStep
  | LBU rd src =>
    rcases src with ⟨breg, off⟩; cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hBase : sym.regs.get breg with
      | none => rw [hBase] at hStep; cases hStep
      | some base =>
        rw [hBase] at hStep; dsimp only at hStep
        have hB := hRegs breg base hBase
        split at hStep
        · rename_i hApB; injection hStep with hEq; subst hEq
          have hAp : boot0Aperture (base + imm.toBitVec.setWidth 32) = .m0 ∨
                     boot0Aperture (base + imm.toBitVec.setWidth 32) = .m1 := by
            rcases (Bool.or_eq_true _ _).mp hApB with h0 | h1
            · exact Or.inl (beq_iff_eq.mp h0)
            · exact Or.inr (beq_iff_eq.mp h1)
          have hNone := hLayout.1 _ hAp 1 (by decide)
          let rv := env.mmioRead tick (base + imm.toBitVec.setWidth 32) 8
          let ev : MmioEvent 32 := .read (base + imm.toBitVec.setWidth 32) (rv.zeroExtend 32) 8
          refine ⟨hTr, ⟨{ stIn.data with regs := stIn.data.regs.set rd (rv.zeroExtend 32) },
            pc64 (sym.pc + BitVec.ofNat 32 sz)⟩,
            ev :: log, ?_, rfl, fun _ => rfl,
              ⟨rfl, SymRegs.set_agrees hRegs rd _ none (fun _ h => by cases h), hCsrs⟩,
            ⟨[ev], rfl⟩, hasOrderedMmio_cons_head ev hOrd⟩
          intro uCause
          unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
            MemExpr.eval
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
            MemWidth.bytes, isAligned]
          rw [hB]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
          rw [hNone]
          dsimp only [evalEffectsMmio, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
          rw [BitVec.ofInt_ofBytes_toBytes 8 1 rfl, hPc, pc64_add_nat]
        · split at hStep
          · rename_i hRom; injection hStep with hEq; subst hEq
            let addr := base + imm.toBitVec.setWidth 32
            let offN := addr.toNat - BOOT0_START.toNat
            have hOff : offN < bao1xBoot0Size := by
              dsimp only [offN, addr]; have h1 := hRom.1; have h2 := hRom.2; omega
            have hLoad : Mem.loadInt stIn.data.dmem addr 1 = some ((r8 offN).toNat : Int) := by
              rw [← boot0_rom_addr_eq addr hRom.1]; exact hLayout.2.1 offN hOff
            refine ⟨hTr,
              ⟨{ stIn.data with regs := stIn.data.regs.set rd ((r8 offN).toBitVec.zeroExtend 32) },
                pc64 (sym.pc + BitVec.ofNat 32 sz)⟩,
              log, ?_, rfl, fun _ => rfl,
                ⟨rfl,
                  SymRegs.set_agrees hRegs rd _ (some ((r8 offN).toBitVec.zeroExtend 32))
                    (fun _ h => (Option.some.inj h).symm), hCsrs⟩,
              MmioLogExtends.refl _, hOrd⟩
            intro uCause
            unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
              MemExpr.eval
            dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
              MemWidth.bytes, isAligned]
            rw [hB]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl)]
            change evalEffectsMmio bao1xCfg.priv env stIn tick log
              (match Mem.loadInt stIn.data.dmem addr 1 with | _ => _) uCause = _
            rw [hLoad]; dsimp only [evalEffectsMmio, MemWidth.bits]
            rw [bv8_ofInt_natCast, hPc, pc64_add_nat]
          · cases hStep
    | _ => cases hStep
  | _ => cases hStep

private theorem symExecCsr_sound (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hPc : stIn.pc = pc64 sym.pc)
    (hRegs : sym.regs.agrees stIn.data.regs)
    (hCsrs : ∀ p ∈ sym.csrs, stIn.data.csrs.read p.1 = p.2)
    (hOrd : HasOrderedMmio log sym.emitted)
    (hStep : symExecCsr sz op sym = some sym') :
    SymEvalPost env sz op sym sym' stIn tick log false := by
  unfold symExecCsr at hStep
  cases op with
  | CSRRW rd rs1 csr =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · rename_i hTrNot; have hTrC := isTrackedCsr_of_not_neg hTrNot
      injection hStep with hEq; subst hEq
      let oldVal := stIn.data.csrs.read csr; let newVal := stIn.data.regs.get rs1
      refine ⟨symCsrSet_tracked hTr hTrC (sym.regs.get rs1),
        ⟨{ stIn.data with
            regs := stIn.data.regs.set rd oldVal,
            csrs := stIn.data.csrs.write csr newVal },
         pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
        ⟨rfl, SymRegs.set_agrees hRegs rd oldVal _ (fun x hx => symCsrGet_sound hCsrs hx),
         symCsrSet_sound hCsrs hTrC newVal _ (fun x hx => (hRegs rs1 x hx).symm)⟩,
        MmioLogExtends.refl _, hOrd⟩
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
      rw [csrAccessible_of_isTrackedCsr hTrC]
      dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
  | CSRRS rd rs1 csr =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · rename_i hTrNot; have hTrC := isTrackedCsr_of_not_neg hTrNot
      split at hStep
      · rename_i hX0; injection hStep with hEq; subst hEq
        refine ⟨hTr, ⟨{ stIn.data with regs := stIn.data.regs.set rd (stIn.data.csrs.read csr) },
          pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
          ⟨rfl, SymRegs.set_agrees hRegs rd _ _ (fun x hx => symCsrGet_sound hCsrs hx), hCsrs⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
        rw [csrAccessible_of_isTrackedCsr hTrC]; dsimp only
        rw [hX0]; simp only [↓reduceIte]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
      · rename_i hNeX0; injection hStep with hEq; subst hEq
        have hX0F : (rs1 == .x0) = false := Bool.eq_false_iff.mpr hNeX0
        let oldVal := stIn.data.csrs.read csr; let newVal := oldVal ||| stIn.data.regs.get rs1
        refine ⟨symCsrSet_tracked hTr hTrC _,
          ⟨{ stIn.data with
              regs := stIn.data.regs.set rd oldVal,
              csrs := stIn.data.csrs.write csr newVal },
           pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
          ⟨rfl, SymRegs.set_agrees hRegs rd oldVal _ (fun x hx => symCsrGet_sound hCsrs hx),
           symCsrSet_sound hCsrs hTrC newVal _
             (optBin_sound (· ||| ·) (fun x hx => symCsrGet_sound hCsrs hx)
               (fun x hx => (hRegs rs1 x hx).symm))⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
        rw [csrAccessible_of_isTrackedCsr hTrC]; dsimp only
        rw [hX0F]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [evalEffectsMmio]
        rw [hPc, pc64_add_nat]
  | CSRRC rd rs1 csr =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · rename_i hTrNot; have hTrC := isTrackedCsr_of_not_neg hTrNot
      split at hStep
      · rename_i hX0; injection hStep with hEq; subst hEq
        refine ⟨hTr, ⟨{ stIn.data with regs := stIn.data.regs.set rd (stIn.data.csrs.read csr) },
          pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
          ⟨rfl, SymRegs.set_agrees hRegs rd _ _ (fun x hx => symCsrGet_sound hCsrs hx), hCsrs⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
        rw [csrAccessible_of_isTrackedCsr hTrC]; dsimp only
        rw [hX0]; simp only [↓reduceIte]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
      · rename_i hNeX0; injection hStep with hEq; subst hEq
        have hX0F : (rs1 == .x0) = false := Bool.eq_false_iff.mpr hNeX0
        let oldVal := stIn.data.csrs.read csr; let newVal := oldVal &&& ~~~(stIn.data.regs.get rs1)
        refine ⟨symCsrSet_tracked hTr hTrC _,
          ⟨{ stIn.data with
              regs := stIn.data.regs.set rd oldVal,
              csrs := stIn.data.csrs.write csr newVal },
           pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
          ⟨rfl, SymRegs.set_agrees hRegs rd oldVal _ (fun x hx => symCsrGet_sound hCsrs hx),
           symCsrSet_sound hCsrs hTrC newVal _
             (optBin_sound (fun a b => a &&& ~~~b) (fun x hx => symCsrGet_sound hCsrs hx)
               (fun x hx => (hRegs rs1 x hx).symm))⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
        rw [csrAccessible_of_isTrackedCsr hTrC]; dsimp only
        rw [hX0F]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [evalEffectsMmio]
        rw [hPc, pc64_add_nat]
  | CSRRWI rd uimm csr =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · rename_i hTrNot; have hTrC := isTrackedCsr_of_not_neg hTrNot
      injection hStep with hEq; subst hEq
      let oldVal := stIn.data.csrs.read csr; let newVal : BitVec 32 := BitVec.ofNat 32 (uimm % 32)
      refine ⟨symCsrSet_tracked hTr hTrC (some newVal),
        ⟨{ stIn.data with
            regs := stIn.data.regs.set rd oldVal,
            csrs := stIn.data.csrs.write csr newVal },
         pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
        ⟨rfl, SymRegs.set_agrees hRegs rd oldVal _ (fun x hx => symCsrGet_sound hCsrs hx),
         symCsrSet_sound hCsrs hTrC newVal _ (fun _ h => (Option.some.inj h).symm)⟩,
        MmioLogExtends.refl _, hOrd⟩
      intro uCause
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
      rw [csrAccessible_of_isTrackedCsr hTrC]
      dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
  | CSRRSI rd uimm csr =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · rename_i hTrNot; have hTrC := isTrackedCsr_of_not_neg hTrNot
      split at hStep
      · rename_i hZ0; injection hStep with hEq; subst hEq
        refine ⟨hTr, ⟨{ stIn.data with regs := stIn.data.regs.set rd (stIn.data.csrs.read csr) },
          pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
          ⟨rfl, SymRegs.set_agrees hRegs rd _ _ (fun x hx => symCsrGet_sound hCsrs hx), hCsrs⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
        rw [csrAccessible_of_isTrackedCsr hTrC]; dsimp only
        rw [hZ0]; simp only [↓reduceIte]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
      · rename_i hNeZ0; injection hStep with hEq; subst hEq
        have hZ0F : (uimm % 32 == 0) = false := Bool.eq_false_iff.mpr hNeZ0
        let oldVal := stIn.data.csrs.read csr; let newVal := oldVal ||| BitVec.ofNat 32 (uimm % 32)
        refine ⟨symCsrSet_tracked hTr hTrC _,
          ⟨{ stIn.data with
              regs := stIn.data.regs.set rd oldVal,
              csrs := stIn.data.csrs.write csr newVal },
           pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
          ⟨rfl, SymRegs.set_agrees hRegs rd oldVal _ (fun x hx => symCsrGet_sound hCsrs hx),
           symCsrSet_sound hCsrs hTrC newVal _
             (optMap_sound (· ||| BitVec.ofNat 32 (uimm % 32))
               (fun x hx => symCsrGet_sound hCsrs hx))⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
        rw [csrAccessible_of_isTrackedCsr hTrC]; dsimp only
        rw [hZ0F]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [evalEffectsMmio]
        rw [hPc, pc64_add_nat]
  | CSRRCI rd uimm csr =>
    dsimp only at hStep; split at hStep
    · cases hStep
    · rename_i hTrNot; have hTrC := isTrackedCsr_of_not_neg hTrNot
      split at hStep
      · rename_i hZ0; injection hStep with hEq; subst hEq
        refine ⟨hTr, ⟨{ stIn.data with regs := stIn.data.regs.set rd (stIn.data.csrs.read csr) },
          pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
          ⟨rfl, SymRegs.set_agrees hRegs rd _ _ (fun x hx => symCsrGet_sound hCsrs hx), hCsrs⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
        rw [csrAccessible_of_isTrackedCsr hTrC]; dsimp only
        rw [hZ0]; simp only [↓reduceIte]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat]
      · rename_i hNeZ0; injection hStep with hEq; subst hEq
        have hZ0F : (uimm % 32 == 0) = false := Bool.eq_false_iff.mpr hNeZ0
        let oldVal := stIn.data.csrs.read csr
        let newVal := oldVal &&& ~~~(BitVec.ofNat 32 (uimm % 32))
        refine ⟨symCsrSet_tracked hTr hTrC _,
          ⟨{ stIn.data with
              regs := stIn.data.regs.set rd oldVal,
              csrs := stIn.data.csrs.write csr newVal },
           pc64 (sym.pc + BitVec.ofNat 32 sz)⟩, log, ?_, rfl, (fun h => Bool.noConfusion h),
          ⟨rfl, SymRegs.set_agrees hRegs rd oldVal _ (fun x hx => symCsrGet_sound hCsrs hx),
           symCsrSet_sound hCsrs hTrC newVal _
             (optMap_sound (fun a => a &&& ~~~(BitVec.ofNat 32 (uimm % 32)))
               (fun x hx => symCsrGet_sound hCsrs hx))⟩,
          MmioLogExtends.refl _, hOrd⟩
        intro uCause
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [Config.bits, Xlen.bits, bao1xCfg, Config.rv32imacM]
        rw [csrAccessible_of_isTrackedCsr hTrC]; dsimp only
        rw [hZ0F]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [evalEffectsMmio]
        rw [hPc, pc64_add_nat]
  | _ => cases hStep

private theorem symExecOp_sound (r8 : Nat → UInt8) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    (hLayout : GenMmioMemLayout r8 r16 r32 stIn.data.dmem)
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hPc : stIn.pc = pc64 sym.pc)
    (hRegs : sym.regs.agrees stIn.data.regs)
    (hCsrs : ∀ p ∈ sym.csrs, stIn.data.csrs.read p.1 = p.2)
    (hOrd : HasOrderedMmio log sym.emitted)
    (hStep : symExecOp r8 r16 r32 sz op sym = some sym') :
    SymEvalPost env sz op sym sym' stIn tick log
      ((symExecAlu sz op sym).isSome || (symExecMem r8 r16 r32 sz op sym).isSome) := by
  unfold symExecOp at hStep
  cases hA : symExecAlu sz op sym with
  | some s =>
    rw [hA] at hStep; injection hStep with hEq; subst hEq
    dsimp only [Option.isSome, Bool.true_or]
    exact symExecAlu_sound env hTr hPc hRegs hCsrs hOrd hA
  | none =>
    rw [hA] at hStep
    cases hM : symExecMem r8 r16 r32 sz op sym with
    | some s =>
      rw [hM] at hStep; injection hStep with hEq; subst hEq
      dsimp only [Option.isSome, Bool.false_or]
      exact symExecMem_sound r8 r16 r32 env hLayout hTr hPc hRegs hCsrs hOrd hM
    | none =>
      rw [hM] at hStep
      dsimp only [Option.isSome, Bool.false_or]
      exact symExecCsr_sound env hTr hPc hRegs hCsrs hOrd hStep

private theorem symExecStep_sound_gen (img : ByteArray)
    (r8 : Nat → UInt8) (r16 : Nat → BitVec 16) (r32 : Nat → BitVec 32)
    (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {sym sym' : SymBlockState} {st : MmioState 32}
    (hLayout : GenMmioMemLayout r8 r16 r32 st.mach.data.dmem)
    (hTracked : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hMatch : sym.matches st)
    (hOrd : HasOrderedMmio st.mmioLog sym.emitted)
    (hInImg : pcInImage BOOT0_START img.size (pc64 sym.pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 sym.pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 sym.pc⟩ sz ⟨op⟩ .done)
    (hStep : symExecOp r8 r16 r32 sz op sym = some sym') :
    (∀ p ∈ sym'.csrs, isTrackedCsr p.1 = true) ∧
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧
      GenMmioMemLayout r8 r16 r32 st'.mach.data.dmem ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      (((symExecAlu sz op sym).isSome || (symExecMem r8 r16 r32 sz op sym).isSome) = true →
        st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick }) ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted := by
  rcases hMatch with ⟨hPc, hRegs, hCsrs⟩
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  have hCsrsIn : ∀ p ∈ sym.csrs, stIn.data.csrs.read p.1 = p.2 :=
    fun p hp => (csrFile_read_mip_irrel _ _ (hTracked p hp)).trans (hCsrs p hp)
  obtain ⟨hTr', mach', log', hEv, hDmemEq, hCsrEq, hMatch', hExt, hOrd'⟩ :=
    symExecOp_sound r8 r16 r32 env (stIn := stIn) (tick := st.tick) (log := st.mmioLog)
      hLayout hTracked hPc hRegs hCsrsIn hOrd hStep
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨op⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  refine ⟨hTr', { mach := mach', mmioLog := log', tick := st.tick + 1 },
    ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩,
    hDmemEq.symm ▸ hLayout, hDmemEq, hCsrEq, hMatch', hExt, hOrd'⟩

/-- Full single-step symbolic soundness exposing `dmem` preservation and non-CSR `csrs`
preservation directly from `symExecOp_sound` (`<= std3`). -/
theorem symExecStep_sound_full (env : MmioEnv 32) {sym sym' : SymBlockState} {st : MmioState 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hTracked : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hMatch : sym.matches st)
    (hOrd : HasOrderedMmio st.mmioLog sym.emitted)
    (hStep : symExecStep sym = some sym') :
    (∀ p ∈ sym'.csrs, isTrackedCsr p.1 = true) ∧
    ∃ st', Boot0Step env st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      (symStepIsNonCsr sym = true →
        st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick }) ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted := by
  unfold symExecStep at hStep
  cases hd : boot0FetchDecode sym.pc with
  | none => rw [hd] at hStep; cases hStep
  | some pair =>
    rcases pair with ⟨sz, ins⟩
    rcases ins with ⟨op⟩
    rw [hd] at hStep
    unfold symStepIsNonCsr; rw [hd]; dsimp only
    exact symExecStep_sound_gen bao1xBoot0Bytes boot0ByteAt boot0U16At boot0U32At env
      hLayout hTracked hMatch hOrd (pcInImage_of_boot0FetchDecode hd)
        (stepB_of_boot0FetchDecode hd) hStep

/-- **Single-Step Symbolic Soundness directly on `Kraken.RISCV.MmioByteStep .rv32imacM` (`<=
std3`):** -/
private theorem symExecStep_sound (env : MmioEnv 32) {sym sym' : SymBlockState}
    {st : MmioState 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hTracked : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hMatch : sym.matches st)
    (hOrd : HasOrderedMmio st.mmioLog sym.emitted)
    (hStep : symExecStep sym = some sym') :
    (∀ p ∈ sym'.csrs, isTrackedCsr p.1 = true) ∧
    ∃ st', Boot0Step env st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted := by
  obtain ⟨hTr', st', hS, hL', _, _, hM', hExt, hOrd'⟩ :=
    symExecStep_sound_full env hLayout hTracked hMatch hOrd hStep
  exact ⟨hTr', st', hS, hL', hM', hExt, hOrd'⟩

/-- Full multi-step symbolic soundness exposing `dmem` preservation and non-CSR IRQ-CSR
preservation (`mstatus`, `mie`, `mim`) directly from `symExecStep_sound_full` (`<= std3`). -/
private theorem symExecSteps_sound_full (env : MmioEnv 32) :
    ∀ (n : Nat) {sym sym' : SymBlockState} {st : MmioState 32},
      Bao1xMmioMemLayout st.mach.data.dmem →
      (∀ p ∈ sym.csrs, isTrackedCsr p.1 = true) →
      sym.matches st →
      HasOrderedMmio st.mmioLog sym.emitted →
      symExecSteps n sym = some sym' →
      (∀ p ∈ sym'.csrs, isTrackedCsr p.1 = true) ∧
      ∃ st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        (symStepsAreNonCsr n sym = true →
          st'.mach.data.csrs.mstatus = st.mach.data.csrs.mstatus ∧
          st'.mach.data.csrs.mie = st.mach.data.csrs.mie ∧
          st'.mach.data.csrs.mim = st.mach.data.csrs.mim) ∧
        sym'.matches st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        HasOrderedMmio st'.mmioLog sym'.emitted
  | 0, _, _, st, hLayout, hTr, hMatch, hOrd, hSteps => by
    injection hSteps with hEq; subst hEq
    exact ⟨hTr, st, .refl (cfg := bao1xCfg) st, hLayout, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
      hMatch, MmioLogExtends.refl _, hOrd⟩
  | n + 1, sym, sym', st, hLayout, hTr, hMatch, hOrd, hSteps => by
    unfold symExecSteps at hSteps
    cases h1 : symExecStep sym with
    | none => rw [h1] at hSteps; cases hSteps
    | some sym1 =>
      rw [h1] at hSteps
      obtain ⟨hTr1, st1, hStep1, hLayout1, hD1, hCsr1, hMatch1, hExt1, hOrd1⟩ :=
        symExecStep_sound_full env hLayout hTr hMatch hOrd h1
      obtain ⟨hTr2, st2, hSteps2, hLayout2, hD2, hCsr2, hMatch2, hExt2, hOrd2⟩ :=
        symExecSteps_sound_full env n hLayout1 hTr1 hMatch1 hOrd1 hSteps
      refine ⟨hTr2, st2, .step hStep1 hSteps2, hLayout2, hD2.trans hD1, fun hNC => ?_,
        hMatch2, hExt1.trans hExt2, hOrd2⟩
      unfold symStepsAreNonCsr at hNC
      have hAnd := (Bool.and_eq_true _ _).mp hNC
      have hRestNC : symStepsAreNonCsr n sym1 = true := by
        have h2 := hAnd.2; rw [h1] at h2; exact h2
      have hC1 := hCsr1 hAnd.1
      have hC2 := hCsr2 hRestNC
      exact ⟨hC2.1.trans (by rw [hC1]), hC2.2.1.trans (by rw [hC1]),
        hC2.2.2.trans (by rw [hC1])⟩

/-- **Multi-Step Symbolic Soundness directly on `Kraken.RISCV.MmioByteSteps .rv32imacM` (`<=
std3`):** -/
theorem symExecSteps_sound (env : MmioEnv 32)
    (n : Nat) {sym sym' : SymBlockState} {st : MmioState 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hTr : ∀ p ∈ sym.csrs, isTrackedCsr p.1 = true)
    (hMatch : sym.matches st)
    (hOrd : HasOrderedMmio st.mmioLog sym.emitted)
    (hSteps : symExecSteps n sym = some sym') :
    (∀ p ∈ sym'.csrs, isTrackedCsr p.1 = true) ∧
    ∃ st', Boot0Steps env n st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted := by
  obtain ⟨hTr', st', hS, hL', _, _, hM', hExt, hOrd'⟩ :=
    symExecSteps_sound_full env n hLayout hTr hMatch hOrd hSteps
  exact ⟨hTr', st', hS, hL', hM', hExt, hOrd'⟩

/-- Convenience wrapper starting from a fresh empty symbolic state at `startPc`. -/
theorem symExecSteps_from_empty (env : MmioEnv 32) (n : Nat) (startPc : BitVec 32)
    {sym' : SymBlockState} {st : MmioState 32}
    (hPc : st.mach.pc = pc64 startPc)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSteps : symExecSteps n { pc := startPc, regs := SymRegs.empty } = some sym') :
    ∃ st', Boot0Steps env n st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      sym'.matches st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      HasOrderedMmio st'.mmioLog sym'.emitted :=
  (symExecSteps_sound env n (sym := { pc := startPc, regs := SymRegs.empty })
    hLayout (fun _ hp => by cases hp)
    ⟨hPc, SymRegs.empty_agrees _, fun _ hp => by cases hp⟩ trivial hSteps).2

/-! ## 5. General CFG Non-Escape Dichotomy (`cfgClosed_nonEscape`) -/

/-- **General CFG Non-Escape Dichotomy (`cfgClosed_nonEscape`, `<= std3`):**
If `Inv` is an invariant on `MmioState 32` such that:
1. every `Inv`-state has `InBoot0Rom (pc32 st)`, and
2. every `Boot0Step env st st'` from an `Inv`-state with `pc32 st ≠ exitPc` preserves `Inv st'`,
then along EVERY `n`-step `Boot0Steps env n st0 stEnd` starting from `Inv st0`:
- EITHER `stEnd` is STILL in `Inv` (hence still inside `InBoot0Rom`),
- OR there exists a prefix `k < n` reaching an `Inv`-state `stExit` at `pc32 stExit = exitPc`
  that takes the exit step to `stAfter` (followed by `n - (k + 1)` steps to `stEnd`)! -/
theorem cfgClosed_nonEscape {env : MmioEnv 32} {Inv : MmioState 32 → Prop} {exitPc : BitVec 32}
    (hInvRom : ∀ s, Inv s → InBoot0Rom (pc32 s))
    (hStepClosed : ∀ s s', Inv s → pc32 s ≠ exitPc → Boot0Step env s s' → Inv s') :
    ∀ {n : Nat} {st0 stEnd : MmioState 32},
      Inv st0 →
      Boot0Steps env n st0 stEnd →
      (Inv stEnd ∧ InBoot0Rom (pc32 stEnd)) ∨
      (∃ k stExit stAfter,
        k < n ∧
        Boot0Steps env k st0 stExit ∧
        Inv stExit ∧
        pc32 stExit = exitPc ∧
        Boot0Step env stExit stAfter ∧
        Boot0Steps env (n - (k + 1)) stAfter stEnd)
  | 0, st0, _, hInv0, .refl _ => Or.inl ⟨hInv0, hInvRom st0 hInv0⟩
  | n + 1, st0, stEnd, hInv0, @MmioByteSteps.step _ _ _ _ _ _ st1 _ hStep0 hRest => by
    by_cases hEx : pc32 st0 = exitPc
    · exact Or.inr ⟨0, st0, st1, Nat.zero_lt_succ n, .refl (cfg := bao1xCfg) st0, hInv0, hEx,
        hStep0, hRest⟩
    · have hInv1 : Inv st1 := hStepClosed st0 st1 hInv0 hEx hStep0
      rcases cfgClosed_nonEscape hInvRom hStepClosed hInv1 hRest with hStay |
        ⟨k, sE, sA, hlt, hPre, hIE, hPcE, hSE, hPost⟩
      · exact Or.inl hStay
      · refine Or.inr ⟨k + 1, sE, sA, Nat.succ_lt_succ hlt, .step hStep0 hPre, hIE, hPcE, hSE, ?_⟩
        simpa [Nat.succ_sub_succ] using hPost

/-! ## 6. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0FetchDecode_eq_kraken' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boot0FetchDecode_eq_kraken

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.trappedInBoot0_of_selfLoop' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trappedInBoot0_of_selfLoop

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.symExecSteps_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms symExecSteps_sound

/-- info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.cfgClosed_nonEscape' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cfgClosed_nonEscape

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
