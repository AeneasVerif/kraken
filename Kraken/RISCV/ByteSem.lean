module

public import Kraken.RISCV.Decode
public import Kraken.RISCV.Monotonicity
public import Kraken.RISCV.Semantics
public import Kraken.OmniSemantics
public import Kraken.Separation
public import Kraken.SeparationMem
import Kraken.Mem

@[expose] public section

namespace Kraken.RISCV

open Std
open Std.ExtHashMap

/-!
# Host-Free RISC-V Byte-Fetching Semantics (`stepB`, `byteStep1`, `byteStepRel`, `ByteSteps`)

Pure Harvard byte-fetching execution semantics over a raw instruction image `img : ByteArray`
mapped at `baseAddr : BitVec cfg.bits`:
- Fetches 16-bit halfwords (`readU16LE`) and 32-bit little-endian words (`readU32LE`).
- Enforces `IALIGN` (`2` when `cfg.hasC = true`, `4` otherwise) on both instruction fetch and
  taken branch/jump targets (RISC-V Unprivileged Spec §2.5).
- Dispatches 32-bit instructions (`lo16[1:0] == 0b11`) through `decode32` and 16-bit compressed
  instructions through `decode16` (when `cfg.hasC = true`).
- Exports dual operational reachability (`effectsReach`, `byteStepRel`, `ByteSteps`),
  omnisemantic soundness/totality (`byte_eventually_sound_at_ra`, `byte_eventually_exists_steps`),
  disjoint-memory framing (`byteStep1_frame_mem`), and configuration monotonicity
  (`byteStep1_mono_config`), all strictly `<= std3`.
-/

/-! ## 1. Little-Endian Fetch Helpers & Image Bounds -/

/-- Total byte lookup into a `ByteArray` (returns `0` out of bounds). -/
def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

/-- Read a 16-bit little-endian halfword at byte offset `off`. -/
def readU16LE (b : ByteArray) (off : Nat) : BitVec 16 :=
  (byteAt b (off + 1)).toBitVec ++ (byteAt b off).toBitVec

/-- Read a 32-bit little-endian word at byte offset `off`. -/
def readU32LE (b : ByteArray) (off : Nat) : BitVec 32 :=
  (byteAt b (off + 3)).toBitVec ++
    ((byteAt b (off + 2)).toBitVec ++
      ((byteAt b (off + 1)).toBitVec ++ (byteAt b off).toBitVec))

/-- Predicate asserting `pc` lies inside the non-wrapping code image `[baseAddr, baseAddr + sz)`
within the `w`-bit address space. -/
def pcInImage {w : Nat} (baseAddr : BitVec w) (sz : Nat) (pc : Int64) : Prop :=
  let pcNat := pc.toUInt64.toNat
  baseAddr.toNat + sz ≤ 2 ^ w ∧ baseAddr.toNat ≤ pcNat ∧ pcNat < baseAddr.toNat + sz

instance {w : Nat} (baseAddr : BitVec w) (sz : Nat) (pc : Int64) :
    Decidable (pcInImage baseAddr sz pc) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Boolean decision procedure equivalent to `pcInImage`. -/
def pcInImageBool {w : Nat} (baseAddr : BitVec w) (sz : Nat) (pc : Int64) : Bool :=
  decide (pcInImage baseAddr sz pc)

theorem pcInImageBool_iff {w : Nat} (baseAddr : BitVec w) (sz : Nat) (pc : Int64) :
    pcInImageBool baseAddr sz pc = true ↔ pcInImage baseAddr sz pc :=
  decide_eq_true_iff

/-! ## 2. Harvard Byte-Fetching Single Step `stepB` -/

/-- Execute a decoded instruction of byte length `sz` (`2` or `4`) under `cfg`, wrapping both
sequential fallthrough and taken branch/jump targets modulo `2 ^ cfg.bits` and enforcing
`cfg.ialign` alignment on taken targets (RISC-V Unprivileged Spec §2.5). -/
def execDecoded (cfg : Config) (st : MachineState cfg.bits) (sz : Nat) (ins : Instr)
    (ret : MachineState cfg.bits → Effects cfg.bits) : Effects cfg.bits :=
  letI : Kraken.Labels := ⟨fun _ => none⟩
  let nextPc : Int64 :=
    Int64.ofBitVec (((st.pc.toBitVec.setWidth cfg.bits) + BitVec.ofNat cfg.bits sz).zeroExtend 64)
  let p : Std.Rco Int64 := ⟨st.pc, nextPc⟩
  ins.interp cfg st.data p
    (fun d' => ret ⟨d', nextPc⟩)
    (fun tgt d' =>
      let tgtWord : BitVec cfg.bits := tgt.toBitVec.setWidth cfg.bits
      if tgtWord.toNat % cfg.ialign = 0 then
        ret ⟨d', Int64.ofBitVec (tgtWord.zeroExtend 64)⟩
      else
        .gp_unaligned tgtWord cfg.ialign)

/-- Single-step Harvard byte-fetching RISC-V semantics.
When `st.pc` lies in `[baseAddr, baseAddr + img.size)`, checks `IALIGN`, fetches a 16-bit halfword
or 32-bit word from `img`, decodes via `decode32`/`decode16`, and executes via `Instr.interp`.
When `st.pc` lies outside `[baseAddr, baseAddr + img.size)`, the machine stutters (`ret st`). -/
def stepB (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (st : MachineState cfg.bits) (ret : MachineState cfg.bits → Effects cfg.bits) :
    Effects cfg.bits :=
  if pcInImage baseAddr img.size st.pc then
    let pcNat := st.pc.toUInt64.toNat
    if pcNat % cfg.ialign = 0 then
      let off := pcNat - baseAddr.toNat
      if off + 2 ≤ img.size then
        let lo16 := readU16LE img off
        if lo16.extractLsb' 0 2 == 3#2 then
          if off + 4 ≤ img.size then
            let word := readU32LE img off
            match (match cfg.hasExt32 with
              | false => decode32 cfg.xlen word
              | true  => decode32With cfg word) with
            | none     => .unimplemented s!"stepB: illegal 32-bit word {word.toNat} at offset {off}"
            | some ins => execDecoded cfg st 4 ins ret
          else
            .unimplemented s!"stepB: truncated 32-bit instruction at offset {off}"
        else if cfg.hasC then
          match decode16 cfg.xlen lo16 with
          | none     => .unimplemented s!"stepB: illegal 16-bit halfword {lo16.toNat} at offset {off}"
          | some ins => execDecoded cfg st 2 ins ret
        else
          .unimplemented "compressed instruction with C disabled"
      else
        .unimplemented s!"stepB: truncated 16-bit halfword at offset {off}"
    else
      .gp_unaligned (st.pc.toBitVec.setWidth cfg.bits) cfg.ialign
  else
    ret st

/-- Omnisemantic weakest-precondition single step dual to `stepB`. -/
def byteStep1 (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (st : MachineState cfg.bits) (post : MachineState cfg.bits → Prop) : Prop :=
  (stepB cfg img baseAddr st .done).All post

/-- Pure instruction fetch and decode at `pc` inside code image `(img, baseAddr)` under `cfg`.
Returns `some (sz, ins)` (`sz ∈ {2, 4}`) on a valid in-image aligned fetch/decode, or `none`
when `pc` is outside the image, misaligned, truncated, or illegal. -/
def fetchDecode (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (pc : Int64) : Option (Nat × Instr) :=
  if pcInImage baseAddr img.size pc then
    let pcNat := pc.toUInt64.toNat
    if pcNat % cfg.ialign = 0 then
      let off := pcNat - baseAddr.toNat
      if off + 2 ≤ img.size then
        let lo16 := readU16LE img off
        if lo16.extractLsb' 0 2 == 3#2 then
          if off + 4 ≤ img.size then
            match (match cfg.hasExt32 with
              | false => decode32 cfg.xlen (readU32LE img off)
              | true  => decode32With cfg (readU32LE img off)) with
            | none => none
            | some ins => some (4, ins)
          else none
        else if cfg.hasC then
          match decode16 cfg.xlen lo16 with
          | none => none
          | some ins => some (2, ins)
        else none
      else none
    else none
  else none

theorem readU16LE_extractLsb'_0_2_eq_readU32LE (img : ByteArray) (off : Nat) :
    (readU16LE img off).extractLsb' 0 2 = (readU32LE img off).extractLsb' 0 2 := by
  unfold readU16LE readU32LE
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add,
    hi, show i < 16 by omega, show i < 24 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem extractLsb'_0_2_eq_rvOpcode (w : BitVec 32) :
    w.extractLsb' 0 2 = (rvOpcode w).extractLsb' 0 2 := by
  unfold rvOpcode
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, show i < 7 by omega,
    decide_true, Bool.true_and]

theorem beq_false_of_extractLsb'_ne {a b : BitVec 7}
    (h : a.extractLsb' 0 2 ≠ b.extractLsb' 0 2) : (a == b) = false := by
  cases heq : (a == b) with
  | false => rfl
  | true => exact absurd (congrArg (·.extractLsb' 0 2) (beq_iff_eq.mp heq)) h

theorem extractLsb'_0_2_of_decode32_some {x : Xlen} {w : BitVec 32} {ins : Instr}
    (h : decode32 x w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  by_cases h3 : w.extractLsb' 0 2 = 3#2
  · exact h3
  · exfalso
    rw [extractLsb'_0_2_eq_rvOpcode] at h3
    have hfalse : ∀ op : BitVec 7, op.extractLsb' 0 2 = 3#2 → (rvOpcode w == op) = false :=
      fun op hop => beq_false_of_extractLsb'_ne (hop ▸ h3)
    unfold decode32 at h
    simp only [
      hfalse opLui rfl, hfalse opAuipc rfl, hfalse opJal rfl, hfalse opJalr rfl,
      hfalse opBranch rfl, hfalse opLoad rfl, hfalse opStore rfl, hfalse opImm rfl,
      hfalse opImm32 rfl, hfalse opReg rfl, hfalse opReg32 rfl, hfalse opMiscMem rfl,
      hfalse opAmo rfl, hfalse opSystem rfl, Bool.false_eq_true, ↓reduceIte] at h
    cases h

private theorem extractLsb'_0_2_of_decode32Zbb_some {x : Xlen} {w : BitVec 32} {ins : Instr}
    (h : decode32Zbb x w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  by_cases h3 : w.extractLsb' 0 2 = 3#2
  · exact h3
  · exfalso
    rw [extractLsb'_0_2_eq_rvOpcode] at h3
    have hfalse : ∀ op : BitVec 7, op.extractLsb' 0 2 = 3#2 → (rvOpcode w == op) = false :=
      fun op hop => beq_false_of_extractLsb'_ne (hop ▸ h3)
    unfold decode32Zbb at h
    simp only [
      hfalse opReg rfl, hfalse opReg32 rfl, hfalse opImm rfl, Bool.false_eq_true, ↓reduceIte] at h
    cases h

private theorem extractLsb'_0_2_of_decode32Zba_some {w : BitVec 32} {ins : Instr}
    (h : decode32Zba w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  by_cases h3 : w.extractLsb' 0 2 = 3#2
  · exact h3
  · exfalso
    rw [extractLsb'_0_2_eq_rvOpcode] at h3
    have hfalse : (rvOpcode w == opReg) = false := beq_false_of_extractLsb'_ne h3
    unfold decode32Zba at h; simp [hfalse] at h

private theorem extractLsb'_0_2_of_decode32Zbs_some {x : Xlen} {w : BitVec 32} {ins : Instr}
    (h : decode32Zbs x w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  by_cases h3 : w.extractLsb' 0 2 = 3#2
  · exact h3
  · exfalso
    rw [extractLsb'_0_2_eq_rvOpcode] at h3
    have h1 : (rvOpcode w == opReg) = false := beq_false_of_extractLsb'_ne h3
    have h2 : (rvOpcode w == opImm) = false := beq_false_of_extractLsb'_ne h3
    unfold decode32Zbs at h; simp [h1, h2] at h

private theorem extractLsb'_0_2_of_decode32Zbkb_some {x : Xlen} {w : BitVec 32} {ins : Instr}
    (h : decode32Zbkb x w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  by_cases h3 : w.extractLsb' 0 2 = 3#2
  · exact h3
  · exfalso
    rw [extractLsb'_0_2_eq_rvOpcode] at h3
    have h1 : (rvOpcode w == opReg) = false := beq_false_of_extractLsb'_ne h3
    have h2 : (rvOpcode w == opImm) = false := beq_false_of_extractLsb'_ne h3
    unfold decode32Zbkb at h; simp [h1, h2] at h

private theorem extractLsb'_0_2_of_decode32Zbkc_some {w : BitVec 32} {ins : Instr}
    (h : decode32Zbkc w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  by_cases h3 : w.extractLsb' 0 2 = 3#2
  · exact h3
  · exfalso
    rw [extractLsb'_0_2_eq_rvOpcode] at h3
    have h1 : (rvOpcode w == opReg) = false := beq_false_of_extractLsb'_ne h3
    unfold decode32Zbkc at h; simp [h1] at h

private theorem extractLsb'_0_2_of_decode32Zicond_some {w : BitVec 32} {ins : Instr}
    (h : decode32Zicond w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  by_cases h3 : w.extractLsb' 0 2 = 3#2
  · exact h3
  · exfalso
    rw [extractLsb'_0_2_eq_rvOpcode] at h3
    have h1 : (rvOpcode w == opReg) = false := beq_false_of_extractLsb'_ne h3
    unfold decode32Zicond at h; simp [h1] at h

private theorem orElse_eq_some_iff {α : Type} {a b : Option α} {v : α} :
    (a <|> b) = some v ↔ a = some v ∨ (a = none ∧ b = some v) := by
  cases a <;> simp

private theorem extractLsb'_0_2_of_decode32With_some {cfg : Config} {w : BitVec 32} {ins : Instr}
    (h : decode32With cfg w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  unfold decode32With at h
  simp only [orElse_eq_some_iff] at h
  rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩⟩
  · exact extractLsb'_0_2_of_decode32_some h
  · split at h; · exact extractLsb'_0_2_of_decode32Zbb_some h
    · cases h
  · split at h; · exact extractLsb'_0_2_of_decode32Zba_some h
    · cases h
  · split at h; · exact extractLsb'_0_2_of_decode32Zbs_some h
    · cases h
  · split at h; · exact extractLsb'_0_2_of_decode32Zbkb_some h
    · cases h
  · split at h; · exact extractLsb'_0_2_of_decode32Zbkc_some h
    · cases h
  · split at h; · exact extractLsb'_0_2_of_decode32Zicond_some h
    · cases h

private theorem decode32_ext_agree {x : Xlen} {w : BitVec 32} {ins₁ ins₂ : Instr}
    (h1 : decode32Zbb x w = some ins₁ ∨ decode32Zba w = some ins₁ ∨ decode32Zbs x w = some ins₁ ∨
          decode32Zbkb x w = some ins₁ ∨ decode32Zbkc w = some ins₁ ∨ decode32Zicond w = some ins₁)
    (h2 : decode32Zbb x w = some ins₂ ∨ decode32Zba w = some ins₂ ∨ decode32Zbs x w = some ins₂ ∨
          decode32Zbkb x w = some ins₂ ∨ decode32Zbkc w = some ins₂ ∨ decode32Zicond w = some ins₂) :
    ins₁ = ins₂ := by
  -- Every pair of decoders either checks disjoint (op, f7, f3, imm12) or agrees on ZEXT_H!
  have hDisj : ∀ {a b : Option Instr},
      (∀ i₁ i₂, a = some i₁ → b = some i₂ → i₁ = i₂) →
      (a = some ins₁ → b = some ins₂ → ins₁ = ins₂) := fun f ha hb => f ins₁ ins₂ ha hb
  have hRefl : ∀ {a : Option Instr}, a = some ins₁ → a = some ins₂ → ins₁ = ins₂ := by
    intro a h1' h2'; rw [h1'] at h2'; exact Option.some.inj h2'
  -- Helper: check disjointness by opcode/funct7/funct3/imm12
  have hhi7 : (w.extractLsb' 20 12).extractLsb' 5 7 = rvFunct7 w := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [rvFunct7, hk, show 5 + k < 12 by omega, show 20 + (5 + k) = 25 + k by omega]
  have hhi6 : (w.extractLsb' 20 12).extractLsb' 6 6 = w.extractLsb' 26 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 6 + k < 12 by omega, show 20 + (6 + k) = 26 + k by omega]
  have hbb_ba : ∀ i₁ i₂, decode32Zbb x w = some i₁ → decode32Zba w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zba at hb; dsimp only at hb
    split at hb
    · rename_i hba; simp only [Bool.and_eq_true, beq_iff_eq] at hba
      unfold decode32Zbb at ha; simp [hba.1, hba.2] at ha
    · cases hb
  have hbb_bs : ∀ i₁ i₂, decode32Zbb x w = some i₁ → decode32Zbs x w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zbs at hb
    by_cases hop : (rvOpcode w == opReg) = true
    · simp only [hop, ↓reduceIte] at hb
      unfold decode32Zbb at ha; simp only [hop, ↓reduceIte] at ha
      by_cases hf1 : (rvFunct3 w == 1#3) = true
      · simp only [hf1, ↓reduceIte] at hb
        split at hb
        · rename_i hf; simp [beq_iff_eq.mp hf] at ha
        · split at hb
          · rename_i _ hf; simp [beq_iff_eq.mp hf] at ha
          · split at hb
            · rename_i _ _ hf; simp [beq_iff_eq.mp hf] at ha
            · cases hb
      · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hb
        split at hb
        · rename_i hf; simp only [Bool.and_eq_true, beq_iff_eq] at hf
          simp [hf.1, hf.2] at ha
        · cases hb
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases hopI : (rvOpcode w == opImm) = true
      · simp only [hopI, ↓reduceIte] at hb
        have hNR : (rvOpcode w == opReg32) = false := by rw [beq_iff_eq.mp hopI]; rfl
        unfold decode32Zbb at ha; simp only [hop, hNR, hopI, Bool.false_eq_true, ↓reduceIte] at ha
        cases x
        · dsimp only at hb ha
          by_cases hf1 : (rvFunct3 w == 1#3) = true
          · simp only [hf1, ↓reduceIte] at hb ha
            have hne : ∀ c : BitVec 12, c.extractLsb' 5 7 = 0x30#7 →
                rvFunct7 w ≠ 0x30#7 → (w.extractLsb' 20 12 == c) = false := by
              intro c hc hne; cases heq : (w.extractLsb' 20 12 == c)
              · rfl
              · exfalso; apply hne; rw [← hhi7, beq_iff_eq.mp heq, hc]
            split at hb
            · rename_i hf
              have hne30 : rvFunct7 w ≠ 0x30#7 := by rw [beq_iff_eq.mp hf]; decide
              simp [hne 0x600#12 rfl hne30, hne 0x601#12 rfl hne30, hne 0x602#12 rfl hne30,
                hne 0x604#12 rfl hne30, hne 0x605#12 rfl hne30] at ha
            · split at hb
              · rename_i _ hf
                have hne30 : rvFunct7 w ≠ 0x30#7 := by rw [beq_iff_eq.mp hf]; decide
                simp [hne 0x600#12 rfl hne30, hne 0x601#12 rfl hne30, hne 0x602#12 rfl hne30,
                  hne 0x604#12 rfl hne30, hne 0x605#12 rfl hne30] at ha
              · split at hb
                · rename_i _ _ hf
                  have hne30 : rvFunct7 w ≠ 0x30#7 := by rw [beq_iff_eq.mp hf]; decide
                  simp [hne 0x600#12 rfl hne30, hne 0x601#12 rfl hne30, hne 0x602#12 rfl hne30,
                    hne 0x604#12 rfl hne30, hne 0x605#12 rfl hne30] at ha
                · cases hb
          · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hb ha
            split at hb
            · rename_i hf; simp only [Bool.and_eq_true, beq_iff_eq] at hf
              have h287 : (w.extractLsb' 20 12 == 0x287#12) = false := by
                cases heq : (w.extractLsb' 20 12 == 0x287#12); · rfl
                have := congrArg (·.extractLsb' 5 7) (beq_iff_eq.mp heq); rw [hhi7, hf.2] at this; cases this
              have h698 : (w.extractLsb' 20 12 == 0x698#12) = false := by
                cases heq : (w.extractLsb' 20 12 == 0x698#12); · rfl
                have := congrArg (·.extractLsb' 5 7) (beq_iff_eq.mp heq); rw [hhi7, hf.2] at this; cases this
              simp [hf.1, hf.2, h287, h698] at ha
            · cases hb
        · dsimp only at hb ha
          by_cases hf1 : (rvFunct3 w == 1#3) = true
          · simp only [hf1, ↓reduceIte] at hb ha
            have hne : ∀ c : BitVec 12, c.extractLsb' 6 6 = 0b011000#6 →
                w.extractLsb' 26 6 ≠ 0b011000#6 → (w.extractLsb' 20 12 == c) = false := by
              intro c hc hne; cases heq : (w.extractLsb' 20 12 == c)
              · rfl
              · exfalso; apply hne; rw [← hhi6, beq_iff_eq.mp heq, hc]
            split at hb
            · rename_i hf
              have hne30 : w.extractLsb' 26 6 ≠ 0b011000#6 := by rw [beq_iff_eq.mp hf]; decide
              simp [hne 0x600#12 rfl hne30, hne 0x601#12 rfl hne30, hne 0x602#12 rfl hne30,
                hne 0x604#12 rfl hne30, hne 0x605#12 rfl hne30] at ha
            · split at hb
              · rename_i _ hf
                have hne30 : w.extractLsb' 26 6 ≠ 0b011000#6 := by rw [beq_iff_eq.mp hf]; decide
                simp [hne 0x600#12 rfl hne30, hne 0x601#12 rfl hne30, hne 0x602#12 rfl hne30,
                  hne 0x604#12 rfl hne30, hne 0x605#12 rfl hne30] at ha
              · split at hb
                · rename_i _ _ hf
                  have hne30 : w.extractLsb' 26 6 ≠ 0b011000#6 := by rw [beq_iff_eq.mp hf]; decide
                  simp [hne 0x600#12 rfl hne30, hne 0x601#12 rfl hne30, hne 0x602#12 rfl hne30,
                    hne 0x604#12 rfl hne30, hne 0x605#12 rfl hne30] at ha
                · cases hb
          · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hb ha
            split at hb
            · rename_i hf; simp only [Bool.and_eq_true, beq_iff_eq] at hf
              have h287 : (w.extractLsb' 20 12 == 0x287#12) = false := by
                cases heq : (w.extractLsb' 20 12 == 0x287#12); · rfl
                have := congrArg (·.extractLsb' 6 6) (beq_iff_eq.mp heq); rw [hhi6, hf.2] at this; cases this
              have h6B8 : (w.extractLsb' 20 12 == 0x6B8#12) = false := by
                cases heq : (w.extractLsb' 20 12 == 0x6B8#12); · rfl
                have := congrArg (·.extractLsb' 6 6) (beq_iff_eq.mp heq); rw [hhi6, hf.2] at this; cases this
              simp [hf.1, hf.2, h287, h6B8] at ha
            · cases hb
      · simp [hopI] at hb
  have hbb_bkb : ∀ i₁ i₂, decode32Zbb x w = some i₁ → decode32Zbkb x w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zbkb at hb; unfold decode32Zbb at ha
    by_cases hop : (rvOpcode w == opReg && rvFunct7 w == 0b0000100#7) = true
    · simp only [hop, ↓reduceIte] at hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hop
      simp only [hop.1, hop.2, beq_self_eq_true, show (0b0000100#7 == 0b0100000#7) = false from rfl,
        show (0b0000100#7 == 0b0000101#7) = false from rfl,
        show (0b0000100#7 == 0b0110000#7) = false from rfl,
        Bool.false_eq_true, Bool.true_and, ↓reduceIte] at ha
      split at hb
      · rename_i hf4; simp only [hf4, Bool.true_and] at ha
        cases x
        · dsimp only at hb ha
          split at hb
          · rename_i hr2; simp only [hr2, ↓reduceIte] at ha
            rw [ha] at hb; exact Option.some.inj hb
          · rename_i hr2; simp only [hr2] at ha; simp at ha
        · dsimp only at hb ha; simp at ha
      · split at hb
        · rename_i hf4 hf7; have : (rvFunct3 w == 4#3) = false := by rw [beq_iff_eq.mp hf7]; rfl
          simp [this] at ha
        · cases hb
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases hopI : (rvOpcode w == opImm) = true
      · simp only [hopI, ↓reduceIte] at hb
        have hNR : (rvOpcode w == opReg) = false := by rw [beq_iff_eq.mp hopI]; rfl
        have hNR32 : (rvOpcode w == opReg32) = false := by rw [beq_iff_eq.mp hopI]; rfl
        simp only [hNR, hNR32, hopI, Bool.false_eq_true, ↓reduceIte] at ha
        split at hb
        · rename_i hbr; simp only [Bool.and_eq_true, beq_iff_eq] at hbr
          have hf7 : rvFunct7 w = 0x34#7 := by rw [← hhi7, hbr.2]; rfl
          have hf6 : w.extractLsb' 26 6 = 0b011010#6 := by rw [← hhi6, hbr.2]; rfl
          cases x <;> simp [hbr.1, hbr.2, hf7, hf6] at ha
        · cases x
          · dsimp only at hb ha
            split at hb
            · rename_i _ hz; simp only [Bool.and_eq_true, beq_iff_eq] at hz
              simp [hz.1, hz.2] at ha
            · split at hb
              · rename_i _ _ hu; simp only [Bool.and_eq_true, beq_iff_eq] at hu
                have hf7 : rvFunct7 w = 0x04#7 := by rw [← hhi7, hu.2]; rfl
                simp [hu.1, hu.2, hf7] at ha
              · cases hb
          · dsimp only at hb; cases hb
      · simp [hopI] at hb
  have hbb_bkc : ∀ i₁ i₂, decode32Zbb x w = some i₁ → decode32Zbkc w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zbkc at hb; dsimp only at hb
    split at hb
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbb at ha; simp only [hc.1, hc.2, beq_self_eq_true,
        show (0b0000101#7 == 0b0100000#7) = false from rfl, Bool.false_eq_true, ↓reduceIte] at ha
      split at hb
      · rename_i hf; simp [beq_iff_eq.mp hf] at ha
      · split at hb
        · rename_i _ hf; simp [beq_iff_eq.mp hf] at ha
        · cases hb
    · cases hb
  have hbb_ic : ∀ i₁ i₂, decode32Zbb x w = some i₁ → decode32Zicond w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zicond at hb; dsimp only at hb
    split at hb
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbb at ha; simp [hc.1, hc.2] at ha
    · cases hb
  have hba_bs : ∀ i₁ i₂, decode32Zba w = some i₁ → decode32Zbs x w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zba at ha; dsimp only at ha
    split at ha
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbs at hb; simp [hc.1, hc.2] at hb
    · cases ha
  have hba_bkb : ∀ i₁ i₂, decode32Zba w = some i₁ → decode32Zbkb x w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zba at ha; dsimp only at ha
    split at ha
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbkb at hb; simp [hc.1, hc.2, opReg, opImm] at hb
    · cases ha
  have hba_bkc : ∀ i₁ i₂, decode32Zba w = some i₁ → decode32Zbkc w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zba at ha; dsimp only at ha
    split at ha
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbkc at hb; simp [hc.1, hc.2] at hb
    · cases ha
  have hba_ic : ∀ i₁ i₂, decode32Zba w = some i₁ → decode32Zicond w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zba at ha; dsimp only at ha
    split at ha
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zicond at hb; simp [hc.1, hc.2] at hb
    · cases ha
  have hbs_bkb : ∀ i₁ i₂, decode32Zbs x w = some i₁ → decode32Zbkb x w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zbkb at hb; unfold decode32Zbs at ha
    by_cases hop : (rvOpcode w == opReg && rvFunct7 w == 0b0000100#7) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hop; simp [hop.1, hop.2] at ha
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases hopI : (rvOpcode w == opImm) = true
      · simp only [hopI, ↓reduceIte] at hb
        have hNR : (rvOpcode w == opReg) = false := by rw [beq_iff_eq.mp hopI]; rfl
        simp only [hNR, hopI, Bool.false_eq_true, ↓reduceIte] at ha
        split at hb
        · rename_i hbr; simp only [Bool.and_eq_true, beq_iff_eq] at hbr
          have hf7 : rvFunct7 w = 0x34#7 := by rw [← hhi7, hbr.2]; rfl
          have hf6 : w.extractLsb' 26 6 = 0b011010#6 := by rw [← hhi6, hbr.2]; rfl
          cases x <;> simp [hbr.1, hf7, hf6] at ha
        · cases x
          · dsimp only at hb ha
            split at hb
            · rename_i _ hz; simp only [Bool.and_eq_true, beq_iff_eq] at hz
              have hf7 : rvFunct7 w = 0x04#7 := by rw [← hhi7, hz.2]; rfl
              simp [hz.1, hf7] at ha
            · split at hb
              · rename_i _ _ hu; simp only [Bool.and_eq_true, beq_iff_eq] at hu
                have hf7 : rvFunct7 w = 0x04#7 := by rw [← hhi7, hu.2]; rfl
                simp [hu.1, hf7] at ha
              · cases hb
          · dsimp only at hb; cases hb
      · simp [hopI] at hb
  have hbs_bkc : ∀ i₁ i₂, decode32Zbs x w = some i₁ → decode32Zbkc w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zbkc at hb; dsimp only at hb
    split at hb
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbs at ha; simp [hc.1, hc.2] at ha
    · cases hb
  have hbs_ic : ∀ i₁ i₂, decode32Zbs x w = some i₁ → decode32Zicond w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zicond at hb; dsimp only at hb
    split at hb
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbs at ha; simp [hc.1, hc.2] at ha
    · cases hb
  have hbkb_bkc : ∀ i₁ i₂, decode32Zbkb x w = some i₁ → decode32Zbkc w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zbkc at hb; dsimp only at hb
    split at hb
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbkb at ha; simp [hc.1, hc.2, opReg, opImm] at ha
    · cases hb
  have hbkb_ic : ∀ i₁ i₂, decode32Zbkb x w = some i₁ → decode32Zicond w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zicond at hb; dsimp only at hb
    split at hb
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbkb at ha; simp [hc.1, hc.2, opReg, opImm] at ha
    · cases hb
  have hbkc_ic : ∀ i₁ i₂, decode32Zbkc w = some i₁ → decode32Zicond w = some i₂ → i₁ = i₂ := by
    intro i₁ i₂ ha hb
    unfold decode32Zicond at hb; dsimp only at hb
    split at hb
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      unfold decode32Zbkc at ha; simp [hc.1, hc.2] at ha
    · cases hb
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2
  · exact hRefl h1 h2
  · exact hbb_ba _ _ h1 h2
  · exact hbb_bs _ _ h1 h2
  · exact hbb_bkb _ _ h1 h2
  · exact hbb_bkc _ _ h1 h2
  · exact hbb_ic _ _ h1 h2
  · exact (hbb_ba _ _ h2 h1).symm
  · exact hRefl h1 h2
  · exact hba_bs _ _ h1 h2
  · exact hba_bkb _ _ h1 h2
  · exact hba_bkc _ _ h1 h2
  · exact hba_ic _ _ h1 h2
  · exact (hbb_bs _ _ h2 h1).symm
  · exact (hba_bs _ _ h2 h1).symm
  · exact hRefl h1 h2
  · exact hbs_bkb _ _ h1 h2
  · exact hbs_bkc _ _ h1 h2
  · exact hbs_ic _ _ h1 h2
  · exact (hbb_bkb _ _ h2 h1).symm
  · exact (hba_bkb _ _ h2 h1).symm
  · exact (hbs_bkb _ _ h2 h1).symm
  · exact hRefl h1 h2
  · exact hbkb_bkc _ _ h1 h2
  · exact hbkb_ic _ _ h1 h2
  · exact (hbb_bkc _ _ h2 h1).symm
  · exact (hba_bkc _ _ h2 h1).symm
  · exact (hbs_bkc _ _ h2 h1).symm
  · exact (hbkb_bkc _ _ h2 h1).symm
  · exact hRefl h1 h2
  · exact hbkc_ic _ _ h1 h2
  · exact (hbb_ic _ _ h2 h1).symm
  · exact (hba_ic _ _ h2 h1).symm
  · exact (hbs_ic _ _ h2 h1).symm
  · exact (hbkb_ic _ _ h2 h1).symm
  · exact (hbkc_ic _ _ h2 h1).symm
  · exact hRefl h1 h2

private theorem decode32With_mono {cfg₁ cfg₂ : Config} (hsub : cfg₁.SubConfig cfg₂)
    {w : BitVec 32} {ins : Instr}
    (h : decode32With cfg₁ w = some ins) :
    decode32With cfg₂ w = some ins := by
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  obtain ⟨hx, _, _, _, _, _, _, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩ := hsub
  dsimp only at hx hzbb hzba hzbs hzbkb hzbkc hzic
  cases hx
  unfold decode32With at h ⊢
  cases hd : decode32 x₁ w with
  | some ins' => rw [hd] at h; exact h
  | none =>
    rw [hd] at h
    change ((if zbb₁ then decode32Zbb x₁ w else none) <|>
            (if zba₁ then decode32Zba w else none) <|>
            (if zbs₁ then decode32Zbs x₁ w else none) <|>
            (if zbkb₁ then decode32Zbkb x₁ w else none) <|>
            (if zbkc₁ then decode32Zbkc w else none) <|>
            (if zic₁ then decode32Zicond w else none)) = some ins at h
    change ((if zbb₂ then decode32Zbb x₁ w else none) <|>
            (if zba₂ then decode32Zba w else none) <|>
            (if zbs₂ then decode32Zbs x₁ w else none) <|>
            (if zbkb₂ then decode32Zbkb x₁ w else none) <|>
            (if zbkc₂ then decode32Zbkc w else none) <|>
            (if zic₂ then decode32Zicond w else none)) = some ins
    have h1 : decode32Zbb x₁ w = some ins ∨ decode32Zba w = some ins ∨ decode32Zbs x₁ w = some ins ∨
        decode32Zbkb x₁ w = some ins ∨ decode32Zbkc w = some ins ∨ decode32Zicond w = some ins := by
      simp only [orElse_eq_some_iff] at h
      rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩
      · split at h; · exact Or.inl h
        · cases h
      · split at h; · exact Or.inr (Or.inl h)
        · cases h
      · split at h; · exact Or.inr (Or.inr (Or.inl h))
        · cases h
      · split at h; · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · cases h
      · split at h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · cases h
      · split at h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · cases h
    have hNonNone :
        ((if zbb₂ then decode32Zbb x₁ w else none) <|>
         (if zba₂ then decode32Zba w else none) <|>
         (if zbs₂ then decode32Zbs x₁ w else none) <|>
         (if zbkb₂ then decode32Zbkb x₁ w else none) <|>
         (if zbkc₂ then decode32Zbkc w else none) <|>
         (if zic₂ then decode32Zicond w else none)).isSome = true := by
      simp only [orElse_eq_some_iff] at h
      rcases h with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩
      · split at h; · rename_i hf; simp [hzbb hf, h]
        · cases h
      · split at h; · rename_i hf; simp [hzba hf, h]
        · cases h
      · split at h; · rename_i hf; simp [hzbs hf, h]
        · cases h
      · split at h; · rename_i hf; simp [hzbkb hf, h]
        · cases h
      · split at h; · rename_i hf; simp [hzbkc hf, h]
        · cases h
      · split at h; · rename_i hf; simp [hzic hf, h]
        · cases h
    cases hres : ((if zbb₂ then decode32Zbb x₁ w else none) <|>
         (if zba₂ then decode32Zba w else none) <|>
         (if zbs₂ then decode32Zbs x₁ w else none) <|>
         (if zbkb₂ then decode32Zbkb x₁ w else none) <|>
         (if zbkc₂ then decode32Zbkc w else none) <|>
         (if zic₂ then decode32Zicond w else none)) with
    | none => rw [hres] at hNonNone; cases hNonNone
    | some ins₂ =>
      have h2 : decode32Zbb x₁ w = some ins₂ ∨ decode32Zba w = some ins₂ ∨ decode32Zbs x₁ w = some ins₂ ∨
          decode32Zbkb x₁ w = some ins₂ ∨ decode32Zbkc w = some ins₂ ∨ decode32Zicond w = some ins₂ := by
        simp only [orElse_eq_some_iff] at hres
        rcases hres with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩
        · split at h; · exact Or.inl h
          · cases h
        · split at h; · exact Or.inr (Or.inl h)
          · cases h
        · split at h; · exact Or.inr (Or.inr (Or.inl h))
          · cases h
        · split at h; · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · cases h
        · split at h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · cases h
        · split at h; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · cases h
      rw [decode32_ext_agree h1 h2]

theorem extractLsb'_0_2_ne_three_of_decode16_some {x : Xlen} {c : BitVec 16} {ins : Instr}
    (h : decode16 x c = some ins) : (c.extractLsb' 0 2 == 3#2) = false := by
  unfold decode16 expandRvc at h
  cases x with
  | RV64 => cases h
  | RV32 =>
    dsimp only at h
    cases hleg : rvcLegal c with
    | false => simp [hleg] at h
    | true =>
      unfold rvcLegal at hleg
      cases h3 : (c.extractLsb' 0 2 == 3#2) with
      | false => rfl
      | true =>
        have hval : c.extractLsb' 0 2 = 3#2 := beq_iff_eq.mp h3
        simp [hval] at hleg

theorem fetchDecode_of_outside {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {pc : Int64} (hout : ¬ pcInImage baseAddr img.size pc) :
    fetchDecode cfg img baseAddr pc = none := by
  unfold fetchDecode
  simp only [hout, ↓reduceIte]

theorem fetchDecode_of_fetch32With {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {pc : Int64} {ins : Instr}
    (hin : pcInImage baseAddr img.size pc)
    (hal : pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32With cfg (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat)) = some ins) :
    fetchDecode cfg img baseAddr pc = some (4, ins) := by
  unfold fetchDecode
  have h2 : pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size := by omega
  have hlo : (readU16LE img (pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 = 3#2 := by
    rw [readU16LE_extractLsb'_0_2_eq_readU32LE]
    exact extractLsb'_0_2_of_decode32With_some hdec
  have hdec' : (match cfg.hasExt32 with
      | false => decode32 cfg.xlen (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat))
      | true  => decode32With cfg (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat))) = some ins := by
    cases hz : cfg.hasExt32 with
    | true => exact hdec
    | false => rwa [decode32With_eq_decode32_of_false hz] at hdec
  simp only [hin, hal, h2, h4, hlo, beq_self_eq_true, ↓reduceIte, hdec']

theorem fetchDecode_of_fetch32 {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {pc : Int64} {ins : Instr}
    (hin : pcInImage baseAddr img.size pc)
    (hal : pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32 cfg.xlen (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat)) = some ins) :
    fetchDecode cfg img baseAddr pc = some (4, ins) :=
  fetchDecode_of_fetch32With hin hal h4 (decode32With_of_decode32 cfg _ _ hdec)

theorem fetchDecode_of_fetch16 {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {pc : Int64} {ins : Instr}
    (hC : cfg.hasC = true)
    (hin : pcInImage baseAddr img.size pc)
    (hal : pc.toUInt64.toNat % cfg.ialign = 0)
    (h2 : pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size)
    (hdec : decode16 cfg.xlen (readU16LE img (pc.toUInt64.toNat - baseAddr.toNat)) = some ins) :
    fetchDecode cfg img baseAddr pc = some (2, ins) := by
  unfold fetchDecode
  have hlo : ((readU16LE img (pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = false :=
    extractLsb'_0_2_ne_three_of_decode16_some hdec
  simp only [hin, hal, h2, hlo, Bool.false_eq_true, hC, ↓reduceIte, hdec]

/-- Symbolic 1-step fetch lemma for 32-bit instructions (including `Zbb` when `cfg.hasZbb = true`):
reduces `byteStep1` directly to `execDecoded` without manually unfolding `stepB`. -/
theorem byteStep1_of_fetch32With {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st : MachineState cfg.bits} {ins : Instr} {Q : MachineState cfg.bits → Prop}
    (hin : pcInImage baseAddr img.size st.pc)
    (hal : st.pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : st.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32With cfg (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hexec : (execDecoded cfg st 4 ins .done).All Q) :
    byteStep1 cfg img baseAddr st Q := by
  unfold byteStep1 stepB
  have h2 : st.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size := by omega
  have hlo : (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 = 3#2 := by
    rw [readU16LE_extractLsb'_0_2_eq_readU32LE]
    exact extractLsb'_0_2_of_decode32With_some hdec
  have hdec' : (match cfg.hasExt32 with
      | false => decode32 cfg.xlen (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat))
      | true  => decode32With cfg (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat))) = some ins := by
    cases hz : cfg.hasExt32 with
    | true => exact hdec
    | false => rwa [decode32With_eq_decode32_of_false hz] at hdec
  simp only [hin, hal, h2, h4, hlo, beq_self_eq_true, ↓reduceIte, hdec']
  exact hexec

/-- Symbolic 1-step fetch lemma for 32-bit instructions: reduces `byteStep1` directly to
`execDecoded` without manually unfolding `stepB`. -/
theorem byteStep1_of_fetch32 {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st : MachineState cfg.bits} {ins : Instr} {Q : MachineState cfg.bits → Prop}
    (hin : pcInImage baseAddr img.size st.pc)
    (hal : st.pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : st.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32 cfg.xlen (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hexec : (execDecoded cfg st 4 ins .done).All Q) :
    byteStep1 cfg img baseAddr st Q :=
  byteStep1_of_fetch32With hin hal h4 (decode32With_of_decode32 cfg _ _ hdec) hexec

/-- Symbolic 1-step fetch lemma for 16-bit compressed instructions: reduces `byteStep1` directly
to `execDecoded` without manually unfolding `stepB`. -/
theorem byteStep1_of_fetch16 {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st : MachineState cfg.bits} {ins : Instr} {Q : MachineState cfg.bits → Prop}
    (hC : cfg.hasC = true)
    (hin : pcInImage baseAddr img.size st.pc)
    (hal : st.pc.toUInt64.toNat % cfg.ialign = 0)
    (h2 : st.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size)
    (hdec : decode16 cfg.xlen (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hexec : (execDecoded cfg st 2 ins .done).All Q) :
    byteStep1 cfg img baseAddr st Q := by
  unfold byteStep1 stepB
  have hlo : ((readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = false :=
    extractLsb'_0_2_ne_three_of_decode16_some hdec
  simp only [hin, hal, h2, hlo, Bool.false_eq_true, hC, ↓reduceIte, hdec]
  exact hexec

/-! ## 3. Dual Operational Reachability & Multi-Step Trace Relations -/

/-- Operational single-step reachability of a `Kraken.Effects` tree. -/
def effectsReach {w : Nat} (st' : MachineState w) : Effects w → Prop
  | .done a => st' = a
  | .unimplemented _ | .gp_unaligned .. | .divide_error | .unaligned_sp _
  | .nonmem_load .. | .nonmem_store .. | .nonmem_rmw .. => False
  | @Kraken.Effects.undefined _ _ α _ cont => ∃ v : α, effectsReach st' (cont v)
  | .require_read_access _ ok | .require_write_access _ ok
  | .require_exec_access _ ok => effectsReach st' (ok ())

theorem effectsReach_sound {w : Nat} (eff : Effects w) {P : MachineState w → Prop}
    {st' : MachineState w} (hall : eff.All P) (hr : effectsReach st' eff) : P st' := by
  induction eff with
  | done _ => cases hr; exact hall
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact hr.elim
  | undefined _ ih => rcases hr with ⟨v, hv⟩; exact ih v (hall v) hv
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall hr

theorem effectsReach_exists {w : Nat} (eff : Effects w) {P : MachineState w → Prop}
    (hall : eff.All P) : ∃ st', effectsReach st' eff ∧ P st' := by
  induction eff with
  | done a => exact ⟨a, rfl, hall⟩
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact hall.elim
  | @undefined α inst _ ih =>
    let v : α := inst.from_hash 0
    obtain ⟨st', hr, hp⟩ := ih v (hall v)
    exact ⟨st', ⟨v, hr⟩, hp⟩
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall

/-- Operational single-step transition relation dual to `byteStep1`. -/
def byteStepRel (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (st st' : MachineState cfg.bits) : Prop :=
  effectsReach st' (stepB cfg img baseAddr st .done)

theorem byteStepRel_sound {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st st' : MachineState cfg.bits} {P : MachineState cfg.bits → Prop}
    (hstep : byteStep1 cfg img baseAddr st P)
    (hr : byteStepRel cfg img baseAddr st st') : P st' :=
  effectsReach_sound (stepB cfg img baseAddr st .done) hstep hr

theorem byteStepRel_exists {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st : MachineState cfg.bits} {P : MachineState cfg.bits → Prop}
    (hstep : byteStep1 cfg img baseAddr st P) :
    ∃ st', byteStepRel cfg img baseAddr st st' ∧ P st' :=
  effectsReach_exists (stepB cfg img baseAddr st .done) hstep

theorem fetchDecode_some_of_byteStepRel_inImage {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st st' : MachineState cfg.bits}
    (hin : pcInImage baseAddr img.size st.pc)
    (hr : byteStepRel cfg img baseAddr st st') :
    ∃ sz ins, fetchDecode cfg img baseAddr st.pc = some (sz, ins) ∧ (sz = 2 ∨ sz = 4) ∧
      effectsReach st' (execDecoded cfg st sz ins .done) := by
  unfold byteStepRel stepB at hr
  unfold fetchDecode
  simp only [hin, ↓reduceIte] at hr ⊢
  by_cases hal : st.pc.toUInt64.toNat % cfg.ialign = 0
  · simp only [hal, ↓reduceIte] at hr ⊢
    by_cases h2 : st.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
    · simp only [h2, ↓reduceIte] at hr ⊢
      by_cases h32 :
          ((readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hr ⊢
        by_cases h4 : st.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
        · simp only [h4, ↓reduceIte] at hr ⊢
          cases hdec : (match cfg.hasExt32 with
              | false => decode32 cfg.xlen (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat))
              | true  => decode32With cfg (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat))) with
          | none => rw [hdec] at hr; exact hr.elim
          | some ins =>
            rw [hdec] at hr
            exact ⟨4, ins, rfl, Or.inr rfl, hr⟩
        · simp only [h4, ↓reduceIte] at hr; exact hr.elim
      · rw [ite_eq_right h32] at hr ⊢
        by_cases hC : cfg.hasC = true
        · rw [ite_eq_left hC] at hr ⊢
          cases hdec : decode16 cfg.xlen
              (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
          | none => rw [hdec] at hr; exact hr.elim
          | some ins =>
            rw [hdec] at hr
            exact ⟨2, ins, rfl, Or.inl rfl, hr⟩
        · rw [ite_eq_right hC] at hr; exact hr.elim
    · simp only [h2, ↓reduceIte] at hr; exact hr.elim
  · simp only [hal, ↓reduceIte] at hr; exact hr.elim

/-- Multi-step operational trace closure (`byteStepRel*`) under `stepB`. -/
inductive ByteSteps (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits) :
    MachineState cfg.bits → MachineState cfg.bits → Prop where
  | refl (st : MachineState cfg.bits) : ByteSteps cfg img baseAddr st st
  | step {st st₁ st₂ : MachineState cfg.bits} :
      byteStepRel cfg img baseAddr st st₁ →
      ByteSteps cfg img baseAddr st₁ st₂ →
      ByteSteps cfg img baseAddr st st₂

theorem byte_eventually_exists_steps {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {P : MachineState cfg.bits → Prop}
    {st₀ : MachineState cfg.bits}
    (hev : Eventually (byteStep1 cfg img baseAddr) P st₀) :
    ∃ st', ByteSteps cfg img baseAddr st₀ st' ∧ P st' := by
  induction hev with
  | done s hp => exact ⟨s, .refl s, hp⟩
  | step s _ hs _ ih =>
    obtain ⟨m, hr, hmid⟩ := byteStepRel_exists hs
    obtain ⟨st', hsteps, hp⟩ := ih m hmid
    exact ⟨st', .step hr hsteps, hp⟩

private theorem stepB_done_of_outside {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineState cfg.bits}
    (hout : ¬ pcInImage baseAddr img.size st.pc) :
    stepB cfg img baseAddr st .done = .done st := by
  unfold stepB
  simp only [hout, ↓reduceIte]

theorem byteStepRel_stutter_of_outside {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64}
    (hout : ¬ pcInImage baseAddr img.size ra) :
    ∀ st st', st.pc = ra → (byteStepRel cfg img baseAddr st st' ↔ st' = st) := by
  intro st st' hpc
  unfold byteStepRel
  rw [stepB_done_of_outside (hpc ▸ hout)]
  rfl

private theorem byteSteps_stutter_of_pc_eq {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64}
    (hout : ¬ pcInImage baseAddr img.size ra)
    {st st' : MachineState cfg.bits}
    (hsteps : ByteSteps cfg img baseAddr st st') (hpc : st.pc = ra) : st' = st := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih =>
    obtain rfl := (byteStepRel_stutter_of_outside hout _ _ hpc).mp hs
    exact ih hpc

/-- Operational soundness of `Eventually (byteStep1 cfg img baseAddr)` against `ByteSteps`:
every operational trace ending at `pc = ra` (outside the code image) satisfies every proved
postcondition `P`. -/
theorem byte_eventually_sound_at_ra {cfg : Config} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64}
    (hout : ¬ pcInImage baseAddr img.size ra)
    {P : MachineState cfg.bits → Prop} {st₀ st' : MachineState cfg.bits}
    (hev : Eventually (byteStep1 cfg img baseAddr) (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : ByteSteps cfg img baseAddr st₀ st') (hpc : st'.pc = ra) : P st' := by
  induction hev with
  | done s hp =>
    rw [byteSteps_stutter_of_pc_eq hout hsteps hp.1]
    exact hp.2
  | step _ _ hs _ ih =>
    cases hsteps with
    | refl =>
      have hstut : byteStepRel cfg img baseAddr st' st' :=
        (byteStepRel_stutter_of_outside hout st' st' hpc).mpr rfl
      exact ih st' (byteStepRel_sound hs hstut) (.refl st')
    | step hsr hrest =>
      exact ih _ (byteStepRel_sound hs hsr) hrest

/-! ## 4. Disjoint-Memory One-Step Locality (`byteStep1_frame_mem`) -/

private abbrev FramePost {w : Nat} (h : Mem w) (Q : MachineState w → Prop)
    (st' : MachineState w) : Prop :=
  ∃ d', st'.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧ Q ⟨{ st'.data with dmem := d' }, st'.pc⟩

private theorem load_frame_mem {w : Nat} {s : MachineData w} {addr : BitVec w} {mw : MemWidth}
    {h : Mem w} {Q : MachineState w → Prop}
    {ret₁ ret₂ : mw.type → MachineData w → Effects w}
    (hdisj : s.dmem.inter h = ∅)
    (hret : ∀ v, (ret₁ v s).All Q →
      (ret₂ v { s with dmem := s.dmem.union h }).All (FramePost h Q))
    (hload : (s.load addr mw ret₁).All Q) :
    ({ s with dmem := s.dmem.union h }.load addr mw ret₂).All (FramePost h Q) := by
  unfold MachineData.load at hload ⊢
  by_cases hal : isAligned mw addr = true
  · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_read_access] at hload ⊢
    cases hl : Mem.loadInt s.dmem addr mw.bytes with
    | none =>
      rw [hl] at hload
      exact hload.elim
    | some i =>
      rw [hl] at hload
      rw [Mem.loadInt_union_of_some hdisj hl]
      exact hret (.ofInt mw.bits i) hload
  · have hfal : isAligned mw addr = false := Bool.eq_false_iff.mpr hal
    simp only [hfal, Bool.not_false, ↓reduceIte] at hload
    exact hload.elim

private theorem store_frame_mem {w : Nat} {s : MachineData w} {addr : BitVec w} {mw : MemWidth}
    {v : mw.type} {h : Mem w} {Q : MachineState w → Prop}
    {ret₁ ret₂ : MachineData w → Effects w}
    (hdisj : s.dmem.inter h = ∅)
    (hret : ∀ d', d'.inter h = ∅ → (ret₁ { s with dmem := d' }).All Q →
      (ret₂ { s with dmem := d'.union h }).All (FramePost h Q))
    (hstore : (s.store addr v ret₁).All Q) :
    ({ s with dmem := s.dmem.union h }.store addr v ret₂).All (FramePost h Q) := by
  unfold MachineData.store at hstore ⊢
  by_cases hal : isAligned mw addr = true
  · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_write_access] at hstore ⊢
    cases hl : Mem.loadInt s.dmem addr mw.bytes with
    | none =>
      rw [hl] at hstore
      exact hstore.elim
    | some i =>
      rw [hl] at hstore
      rw [Mem.loadInt_union_of_some hdisj hl]
      obtain ⟨hstoreEq, hdisj'⟩ := Mem.storeInt_frame_disjoint v.toInt hdisj hl
      dsimp only
      rw [hstoreEq]
      exact hret (Mem.storeInt s.dmem addr mw.bytes v.toInt) hdisj' hstore
  · have hfal : isAligned mw addr = false := Bool.eq_false_iff.mpr hal
    simp only [hfal, Bool.not_false, ↓reduceIte] at hstore
    exact hstore.elim

private theorem operation_interp_frame_mem [Kraken.Labels] {cfg : Config} (op : Operation)
    {p : Std.Rco Int64} {s : MachineData cfg.bits} {h : Mem cfg.bits}
    {Q : MachineState cfg.bits → Prop}
    {next₁ next₂ : MachineData cfg.bits → Effects cfg.bits}
    {jmp₁ jmp₂ : Int64 → MachineData cfg.bits → Effects cfg.bits}
    (hdisj : s.dmem.inter h = ∅)
    (hnext : ∀ r d' cs, d'.inter h = ∅ → (next₁ ⟨r, d', cs⟩).All Q →
      (next₂ ⟨r, d'.union h, cs⟩).All (FramePost h Q))
    (hjmp : ∀ tgt r d' cs, d'.inter h = ∅ → (jmp₁ tgt ⟨r, d', cs⟩).All Q →
      (jmp₂ tgt ⟨r, d'.union h, cs⟩).All (FramePost h Q))
    (hop : (Operation.interp cfg op p s next₁ jmp₁).All Q) :
    (Operation.interp cfg op p { s with dmem := s.dmem.union h } next₂ jmp₂).All
      (FramePost h Q) := by
  rcases cfg with ⟨xlen, hasM, hasC, hasA, hasZicsr, priv, hasCflush,
    hasZbb, hasZba, hasZbs, hasZbkb, hasZbkc, hasZicond⟩
  rcases s with ⟨regs, dmem, csrs⟩
  cases op with
  | LUI rd imm | AUIPC rd imm
  | ADDI rd rs1 imm | SLTI rd rs1 imm | SLTIU rd rs1 imm
  | XORI rd rs1 imm | ORI rd rs1 imm | ANDI rd rs1 imm
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLT rd rs1 rs2 | SLTU rd rs1 rs2
  | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2
  | FENCE _ _ | FENCE_I =>
    exact hnext _ dmem csrs hdisj hop
  | JAL rd target =>
    exact hjmp _ _ dmem csrs hdisj hop
  | JALR rd rs1 offset =>
    cases hasC with
    | true => exact hjmp _ _ dmem csrs hdisj hop
    | false =>
      dsimp only [Operation.interp] at hop ⊢
      split at hop
      · exact hop.elim
      · next hnot => rw [ite_eq_right hnot]; exact hjmp _ _ dmem csrs hdisj hop
  | BEQ rs1 rs2 target | BNE rs1 rs2 target | BLT rs1 rs2 target
  | BGE rs1 rs2 target | BLTU rs1 rs2 target | BGEU rs1 rs2 target =>
    dsimp only [Operation.interp] at hop ⊢
    split at hop
    · next hcond => rw [ite_eq_left hcond]; exact hjmp _ regs dmem csrs hdisj hop
    · next hcond => rw [ite_eq_right hcond]; exact hnext regs dmem csrs hdisj hop
  | LB rd src | LH rd src | LW rd src | LBU rd src | LHU rd src =>
    dsimp only [Operation.interp] at hop ⊢
    exact load_frame_mem hdisj (fun _ hv => hnext _ dmem csrs hdisj hv) hop
  | LD rd src | LWU rd src =>
    dsimp only [Operation.interp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 =>
      dsimp only at hop ⊢
      exact load_frame_mem hdisj (fun _ hv => hnext _ dmem csrs hdisj hv) hop
  | SB rs2 dst | SH rs2 dst | SW rs2 dst =>
    dsimp only [Operation.interp] at hop ⊢
    exact store_frame_mem hdisj (fun d' hd' hv => hnext regs d' csrs hd' hv) hop
  | SD rs2 dst =>
    dsimp only [Operation.interp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 =>
      dsimp only at hop ⊢
      exact store_frame_mem hdisj (fun d' hd' hv => hnext regs d' csrs hd' hv) hop
  | SLLI rd rs1 shamt | SRLI rd rs1 shamt | SRAI rd rs1 shamt =>
    dsimp only [Operation.interp] at hop ⊢
    generalize decide (shamt < xlen.bits) = ok at hop ⊢
    cases ok with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | ADDIW rd rs1 imm =>
    dsimp only [Operation.interp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 =>
      dsimp only at hop ⊢
      exact hnext _ dmem csrs hdisj hop
  | SLLIW rd rs1 shamt | SRLIW rd rs1 shamt | SRAIW rd rs1 shamt =>
    dsimp only [Operation.interp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 =>
      dsimp only at hop ⊢
      generalize decide (shamt < 32) = ok at hop ⊢
      cases ok with
      | false => exact hop.elim
      | true => exact hnext _ dmem csrs hdisj hop
  | ADDW rd rs1 rs2 | SUBW rd rs1 rs2 | SLLW rd rs1 rs2 | SRLW rd rs1 rs2 | SRAW rd rs1 rs2 =>
    dsimp only [Operation.interp, evalWordOp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 => dsimp only at hop ⊢; exact hnext _ dmem csrs hdisj hop
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2
  | DIV rd rs1 rs2 | DIVU rd rs1 rs2 | REM rd rs1 rs2 | REMU rd rs1 rs2 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasM with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | MULW rd rs1 rs2 | DIVW rd rs1 rs2 | DIVUW rd rs1 rs2 | REMW rd rs1 rs2 | REMUW rd rs1 rs2 =>
    dsimp only [Operation.interp, evalWordOp] at hop ⊢
    cases hasM with
    | false => exact hop.elim
    | true =>
      cases xlen with
      | RV32 => exact hop.elim
      | RV64 => dsimp only at hop ⊢; exact hnext _ dmem csrs hdisj hop
  | ANDN rd rs1 rs2 | ORN rd rs1 rs2 | XNOR rd rs1 rs2
  | CLZ rd rs1 | CTZ rd rs1 | CPOP rd rs1
  | MAX rd rs1 rs2 | MAXU rd rs1 rs2 | MIN rd rs1 rs2 | MINU rd rs1 rs2
  | SEXT_B rd rs1 | SEXT_H rd rs1
  | ROL rd rs1 rs2 | ROR rd rs1 rs2 | ORC_B rd rs1 | REV8 rd rs1 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZbb with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | ZEXT_H rd rs1 =>
    dsimp only [Operation.interp] at hop ⊢
    generalize (hasZbb || hasZbkb) = ok at hop ⊢
    cases ok with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | RORI rd rs1 shamt =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZbb with
    | false => exact hop.elim
    | true =>
      generalize decide (shamt < xlen.bits) = ok at hop ⊢
      cases ok with
      | false => exact hop.elim
      | true => exact hnext _ dmem csrs hdisj hop
  | SH1ADD rd rs1 rs2 | SH2ADD rd rs1 rs2 | SH3ADD rd rs1 rs2 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZba with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | BCLR rd rs1 rs2 | BEXT rd rs1 rs2 | BINV rd rs1 rs2 | BSET rd rs1 rs2 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZbs with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | BCLRI rd rs1 shamt | BEXTI rd rs1 shamt | BINVI rd rs1 shamt | BSETI rd rs1 shamt =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZbs with
    | false => exact hop.elim
    | true =>
      generalize decide (shamt < xlen.bits) = ok at hop ⊢
      cases ok with
      | false => exact hop.elim
      | true => exact hnext _ dmem csrs hdisj hop
  | BREV8 rd rs1 | PACK rd rs1 rs2 | PACKH rd rs1 rs2 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZbkb with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | ZIP rd rs1 | UNZIP rd rs1 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZbkb with
    | false => exact hop.elim
    | true =>
      cases xlen with
      | RV32 => exact hnext _ dmem csrs hdisj hop
      | RV64 => exact hop.elim
  | CLMUL rd rs1 rs2 | CLMULH rd rs1 rs2 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZbkc with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | CZERO_EQZ rd rs1 rs2 | CZERO_NEZ rd rs1 rs2 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasZicond with
    | false => exact hop.elim
    | true => exact hnext _ dmem csrs hdisj hop
  | ECALL | EBREAK =>
    exact hop.elim
  | LR_W rd rs1 =>
    dsimp only [Operation.interp, MachineData.setReg] at hop ⊢
    cases hasA with
    | false => exact hop.elim
    | true =>
      dsimp only at hop ⊢
      exact load_frame_mem (s := ⟨regs, dmem, csrs⟩) hdisj
        (fun val hv => hnext (regs.set rd (val.signExtend xlen.bits)) dmem { csrs with lrRes := true } hdisj hv) hop
  | SC_W rd rs1 rs2 =>
    dsimp only [Operation.interp, MachineData.setReg] at hop ⊢
    cases hasA with
    | false => exact hop.elim
    | true =>
      dsimp only at hop ⊢
      cases hal : (!isAligned .W32 (regs.get rs1)) with
      | true => simp only [hal, ↓reduceIte] at hop; exact hop.elim
      | false =>
        simp only [hal, Bool.false_eq_true, ↓reduceIte] at hop ⊢
        cases hlr : csrs.lrRes with
        | true =>
          simp only [hlr, ↓reduceIte] at hop ⊢
          exact store_frame_mem (s := ⟨regs, dmem, csrs⟩) hdisj
            (fun d' hd' hv => hnext (regs.set rd 0#xlen.bits) d' { csrs with lrRes := false } hd' hv) hop
        | false =>
          simp only [hlr, Bool.false_eq_true, ↓reduceIte] at hop ⊢
          exact hnext (regs.set rd 1#xlen.bits) dmem { csrs with lrRes := false } hdisj hop
  | AMO_W amo rd rs1 rs2 =>
    dsimp only [Operation.interp, MachineData.setReg] at hop ⊢
    cases hasA with
    | false => exact hop.elim
    | true =>
      dsimp only at hop ⊢
      exact load_frame_mem (s := ⟨regs, dmem, csrs⟩) hdisj
        (fun oldVal hv =>
          store_frame_mem (s := ⟨regs, dmem, csrs⟩) hdisj
            (fun d' hd' hv' => hnext (regs.set rd (oldVal.signExtend xlen.bits)) d' csrs hd' hv') hv) hop
  | CSRRW rd rs1 csr | CSRRWI rd uimm csr =>
    dsimp only [Operation.interp, MachineData.setReg] at hop ⊢
    cases hasZicsr with
    | false => exact hop.elim
    | true =>
      dsimp only at hop ⊢
      cases hacc : csrAccessible priv csr with
      | false => simp only [hacc] at hop; exact hop.elim
      | true =>
        simp only [hacc] at hop ⊢
        exact hnext (regs.set rd (csrs.read csr)) dmem _ hdisj hop
  | CSRRS rd rs1 csr | CSRRC rd rs1 csr =>
    dsimp only [Operation.interp, MachineData.setReg] at hop ⊢
    cases hasZicsr with
    | false => exact hop.elim
    | true =>
      dsimp only at hop ⊢
      cases hacc : csrAccessible priv csr (rs1 != .x0) with
      | false => simp only [hacc] at hop; exact hop.elim
      | true =>
        simp only [hacc] at hop ⊢
        cases h0 : (rs1 == .x0) <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] at hop ⊢
        · exact hnext (regs.set rd (csrs.read csr)) dmem _ hdisj hop
        · exact hnext (regs.set rd (csrs.read csr)) dmem csrs hdisj hop
  | CSRRSI rd uimm csr | CSRRCI rd uimm csr =>
    dsimp only [Operation.interp, MachineData.setReg] at hop ⊢
    cases hasZicsr with
    | false => exact hop.elim
    | true =>
      dsimp only at hop ⊢
      cases hacc : csrAccessible priv csr (uimm % 32 != 0) with
      | false => simp only [hacc] at hop; exact hop.elim
      | true =>
        simp only [hacc] at hop ⊢
        cases h0 : (uimm % 32 == 0) <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] at hop ⊢
        · exact hnext (regs.set rd (csrs.read csr)) dmem _ hdisj hop
        · exact hnext (regs.set rd (csrs.read csr)) dmem csrs hdisj hop
  | MRET =>
    dsimp only [Operation.interp] at hop ⊢
    cases priv with
    | U => exact hop.elim
    | M =>
      dsimp only at hop ⊢
      split at hop
      · exact hop.elim
      · next h => simp only [h]; exact hjmp _ regs dmem _ hdisj hop
  | WFI =>
    dsimp only [Operation.interp] at hop ⊢
    cases priv with
    | U => exact hop.elim
    | M => exact hnext regs dmem csrs hdisj hop
  | CFLUSH_D_L1 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasCflush with
    | false => exact hop.elim
    | true => exact hnext regs dmem csrs hdisj hop

private theorem execDecoded_frame_mem {cfg : Config} {st : MachineState cfg.bits} {sz : Nat}
    {ins : Instr} {h : Mem cfg.bits} {Q : MachineState cfg.bits → Prop}
    (hdisj : st.data.dmem.inter h = ∅)
    (hexec : (execDecoded cfg st sz ins .done).All Q) :
    (execDecoded cfg ⟨{ st.data with dmem := st.data.dmem.union h }, st.pc⟩ sz ins .done).All
      (FramePost h Q) := by
  unfold execDecoded Instr.interp at hexec ⊢
  dsimp only [Kraken.Effects.All] at hexec ⊢
  letI : Kraken.Labels := ⟨fun _ => none⟩
  refine operation_interp_frame_mem ins.op hdisj ?_ ?_ hexec
  · intro r d' cs hd' hq
    exact ⟨d', rfl, hd', hq⟩
  · intro tgt r d' cs hd' hj
    by_cases hal : (tgt.toBitVec.setWidth cfg.bits).toNat % cfg.ialign = 0
    · simp only [hal, ↓reduceIte] at hj ⊢
      exact ⟨d', rfl, hd', hj⟩
    · simp only [hal, ↓reduceIte] at hj
      exact hj.elim

/-- **One-Step Disjoint-Memory Locality (`byteStep1_frame_mem`, `<= std3`):**
any safe `byteStep1` execution on data memory `st.data.dmem` remains safe when framed with any
disjoint heap `h` (`st.data.dmem.inter h = ∅`), preserving `h` unmodified and disjoint from the
post-step memory `d'`. -/
theorem byteStep1_frame_mem {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st : MachineState cfg.bits} {h : Mem cfg.bits} {Q : MachineState cfg.bits → Prop}
    (hdisj : st.data.dmem.inter h = ∅)
    (hstep : byteStep1 cfg img baseAddr st Q) :
    byteStep1 cfg img baseAddr ⟨{ st.data with dmem := st.data.dmem.union h }, st.pc⟩
      (fun st' => ∃ d', st'.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
        Q ⟨{ st'.data with dmem := d' }, st'.pc⟩) := by
  unfold byteStep1 stepB at hstep ⊢
  dsimp only at hstep ⊢
  by_cases hin : pcInImage baseAddr img.size st.pc
  · simp only [hin, ↓reduceIte] at hstep ⊢
    by_cases hal : st.pc.toUInt64.toNat % cfg.ialign = 0
    · simp only [hal, ↓reduceIte] at hstep ⊢
      by_cases h2 : st.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte] at hstep ⊢
        by_cases h32 : ((readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
        · rw [ite_eq_left h32] at hstep ⊢
          by_cases h4 : st.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte] at hstep ⊢
            cases hdec : (match cfg.hasExt32 with
                | false => decode32 cfg.xlen (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat))
                | true  => decode32With cfg (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat))) with
            | none => rw [hdec] at hstep; exact hstep.elim
            | some ins =>
              rw [hdec] at hstep
              dsimp only at hstep ⊢
              exact execDecoded_frame_mem hdisj hstep
          · simp only [h4, ↓reduceIte] at hstep; exact hstep.elim
        · rw [ite_eq_right h32] at hstep ⊢
          by_cases hC : cfg.hasC = true
          · rw [ite_eq_left hC] at hstep ⊢
            cases hdec : decode16 cfg.xlen (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hdec] at hstep; exact hstep.elim
            | some ins =>
              rw [hdec] at hstep
              dsimp only at hstep ⊢
              exact execDecoded_frame_mem hdisj hstep
          · rw [ite_eq_right hC] at hstep; exact hstep.elim
      · simp only [h2, ↓reduceIte] at hstep; exact hstep.elim
    · simp only [hal, ↓reduceIte] at hstep; exact hstep.elim
  · simp only [hin, ↓reduceIte] at hstep ⊢
    exact ⟨st.data.dmem, rfl, hdisj, hstep⟩

/-! ## 5. Configuration Monotonicity (`byteStep1_mono_config`) -/

theorem ialign_mono {c₁ c₂ : Bool} (hC : c₁ = true → c₂ = true) (n : Nat)
    (h : n % (if c₁ then 2 else 4) = 0) : n % (if c₂ then 2 else 4) = 0 := by
  cases c₁ <;> cases c₂
  · exact h
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp only [↓reduceIte]
    omega
  · exact absurd (hC rfl) Bool.false_ne_true
  · exact h

theorem fetchDecode_subConfig_of_byteStep1 {cfg₁ cfg₂ : Config}
    (hsub : cfg₁.SubConfig cfg₂)
    (img : ByteArray) (baseAddr : BitVec cfg₁.bits)
    (st : MachineState cfg₁.bits) {P : MachineState cfg₁.bits → Prop}
    (hsafe : byteStep1 cfg₁ img baseAddr st P) :
    fetchDecode cfg₁ img baseAddr st.pc =
      fetchDecode cfg₂ img (hsub.bits_eq ▸ baseAddr) st.pc := by
  have hsubCopy := hsub
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hsub with ⟨hx, _, hC, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx hC
  cases hx
  dsimp only [Config.SubConfig.bits_eq] at hsubCopy ⊢
  let cfg₁ : Config :=
    ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  let cfg₂ : Config :=
    ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  unfold byteStep1 stepB at hsafe
  unfold fetchDecode
  dsimp only [Config.bits, Config.ialign] at hsafe ⊢
  by_cases hin : pcInImage baseAddr img.size st.pc
  · simp only [hin, ↓reduceIte] at hsafe ⊢
    by_cases hal : st.pc.toUInt64.toNat % (if c₁ = true then 2 else 4) = 0
    · have hal₂ := ialign_mono hC st.pc.toUInt64.toNat hal
      simp only [hal, hal₂, ↓reduceIte] at hsafe ⊢
      by_cases h2 : st.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte] at hsafe ⊢
        by_cases h32 :
            ((readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
        · simp only [h32, ↓reduceIte] at hsafe ⊢
          by_cases h4 : st.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte] at hsafe ⊢
            have hDecEq : ∀ (c : Config) (w : BitVec 32),
                (match c.hasExt32 with
                  | false => decode32 c.xlen w
                  | true  => decode32With c w) = decode32With c w := by
              intro c w; cases he : c.hasExt32
              · exact (decode32With_eq_decode32_of_false he w).symm
              · rfl
            rw [hDecEq cfg₁] at hsafe ⊢
            rw [hDecEq cfg₂]
            cases hdec : decode32With cfg₁ (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hdec] at hsafe; exact hsafe.elim
            | some ins => rw [decode32With_mono hsubCopy hdec]
          · simp only [h4, ↓reduceIte] at hsafe; exact hsafe.elim
        · have h32f :
              ((readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
                false := Bool.eq_false_iff.mpr h32
          simp only [h32f, Bool.false_eq_true, ↓reduceIte] at hsafe ⊢
          cases c₁ with
          | false => exact hsafe.elim
          | true =>
            have hc₂ : c₂ = true := hC rfl
            subst hc₂
            simp only [↓reduceIte]
      · simp only [h2, ↓reduceIte] at hsafe; exact hsafe.elim
    · simp only [hal, ↓reduceIte] at hsafe; exact hsafe.elim
  · simp only [hin, ↓reduceIte]

private theorem execDecoded_mono_config {cfg₁ cfg₂ : Config} (hsub : cfg₁.SubConfig cfg₂)
    {st : MachineState cfg₁.bits} {sz : Nat} {ins : Instr} {Q : MachineState cfg₁.bits → Prop}
    (hexec : (execDecoded cfg₁ st sz ins .done).All Q) :
    (execDecoded cfg₂ (hsub.bits_eq ▸ st) sz ins .done).All (hsub.bits_eq ▸ Q) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  obtain ⟨hx, hM, hC, hA, hZ, hP, hCf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩ := hsub
  dsimp only at hx hM hC hA hZ hP hCf hzbb hzba hzbs hzbkb hzbkc hzic
  cases hx
  dsimp only [Config.SubConfig.bits_eq]
  unfold execDecoded Instr.interp at hexec ⊢
  dsimp only [Kraken.Effects.All] at hexec ⊢
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hcfg : Config.SubConfig
      ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
      ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩ :=
    ⟨rfl, hM, hC, hA, hZ, hP, hCf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩
  have h1 := Operation.interp_mono_config hcfg ins.op _ st.data _ _ Q hexec
  refine Operation.interp_all_mono
    ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
    ins.op _ st.data (fun _ => id) ?_ h1
  intro tgt d' hj
  dsimp only [Config.bits, Config.ialign] at hj ⊢
  by_cases hal : (tgt.toBitVec.setWidth x₁.bits).toNat % (if c₁ = true then 2 else 4) = 0
  · simp only [hal, ↓reduceIte] at hj
    have hal₂ := ialign_mono hC (tgt.toBitVec.setWidth x₁.bits).toNat hal
    simp only [hal₂, ↓reduceIte]
    exact hj
  · simp only [hal, ↓reduceIte] at hj
    exact hj.elim

/-- **Configuration Monotonicity (`byteStep1_mono_config`, `<= std3`):**
enabling additional extensions (`M`, `C`, `A`, `Zicsr`, `M`-mode, `Cflush`, `Zbb`, `Zba`, `Zbs`,
`Zbkb`, `Zbkc`, `Zicond`) at the same `XLEN` preserves every safe `byteStep1` transition. -/
theorem byteStep1_mono_config {cfg₁ cfg₂ : Config}
    (hsub : cfg₁.SubConfig cfg₂)
    {img : ByteArray} {baseAddr : BitVec cfg₁.bits}
    {st : MachineState cfg₁.bits} {Q : MachineState cfg₁.bits → Prop}
    (hstep : byteStep1 cfg₁ img baseAddr st Q) :
    byteStep1 cfg₂ img (hsub.bits_eq ▸ baseAddr) (hsub.bits_eq ▸ st) (hsub.bits_eq ▸ Q) := by
  have hsubCopy := hsub
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hsub with ⟨hx, hM, hC, hA, hZ, hP, hCf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩
  dsimp only at hx hM hC hA hZ hP hCf hzbb hzba hzbs hzbkb hzbkc hzic
  cases hx
  dsimp only [Config.SubConfig.bits_eq] at hsubCopy ⊢
  let cfg₁ : Config :=
    ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  let cfg₂ : Config :=
    ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  unfold byteStep1 stepB at hstep ⊢
  dsimp only [Config.bits, Config.ialign] at hstep ⊢
  by_cases hin : pcInImage baseAddr img.size st.pc
  · simp only [hin, ↓reduceIte] at hstep ⊢
    by_cases hal : st.pc.toUInt64.toNat % (if c₁ = true then 2 else 4) = 0
    · simp only [hal, ↓reduceIte] at hstep
      have hal₂ := ialign_mono hC st.pc.toUInt64.toNat hal
      simp only [hal₂, ↓reduceIte]
      by_cases h2 : st.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte] at hstep ⊢
        by_cases h32 : ((readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
        · rw [ite_eq_left h32] at hstep ⊢
          by_cases h4 : st.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte] at hstep ⊢
            have hDecEq : ∀ (c : Config) (w : BitVec 32),
                (match c.hasExt32 with
                  | false => decode32 c.xlen w
                  | true  => decode32With c w) = decode32With c w := by
              intro c w; cases he : c.hasExt32
              · exact (decode32With_eq_decode32_of_false he w).symm
              · rfl
            rw [hDecEq cfg₁] at hstep
            rw [hDecEq cfg₂]
            cases hdec : decode32With cfg₁ (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hdec] at hstep; exact hstep.elim
            | some ins =>
              rw [hdec] at hstep
              rw [decode32With_mono hsubCopy hdec]
              exact execDecoded_mono_config hsubCopy hstep
          · simp only [h4, ↓reduceIte] at hstep; exact hstep.elim
        · rw [ite_eq_right h32] at hstep ⊢
          cases c₁ with
          | false => exact hstep.elim
          | true =>
            have hc₂ : c₂ = true := hC rfl
            subst hc₂
            simp only [↓reduceIte] at hstep ⊢
            cases hdec : decode16 x₁ (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hdec] at hstep; exact hstep.elim
            | some ins =>
              rw [hdec] at hstep
              exact execDecoded_mono_config hsubCopy hstep
      · simp only [h2, ↓reduceIte] at hstep; exact hstep.elim
    · simp only [hal, ↓reduceIte] at hstep; exact hstep.elim
  · simp only [hin, ↓reduceIte] at hstep ⊢
    exact hstep

/-! ## 6. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Kraken.RISCV.byteStep1_of_fetch32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.byteStep1_of_fetch32

/-- info: 'Kraken.RISCV.byteStep1_of_fetch16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.byteStep1_of_fetch16

/-- info: 'Kraken.RISCV.byteStep1_frame_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.byteStep1_frame_mem

/-- info: 'Kraken.RISCV.byteStep1_mono_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.byteStep1_mono_config

/-- info: 'Kraken.RISCV.byte_eventually_sound_at_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kraken.RISCV.byte_eventually_sound_at_ra

end Kraken.RISCV
