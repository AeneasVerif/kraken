module

public import Kraken.RISCV.Decode
public import Kraken.RISCV.Monotonicity
public import Kraken.RISCV.Semantics
public import Kraken.OmniSemantics
public import Kraken.Separation
public import Kraken.SeparationMem
import all Kraken.Mem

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
            match decode32 cfg.xlen word with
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
            match decode32 cfg.xlen (readU32LE img off) with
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
      hfalse opSystem rfl, Bool.false_eq_true, ↓reduceIte] at h
    cases h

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

theorem fetchDecode_of_fetch32 {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {pc : Int64} {ins : Instr}
    (hin : pcInImage baseAddr img.size pc)
    (hal : pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32 cfg.xlen (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat)) = some ins) :
    fetchDecode cfg img baseAddr pc = some (4, ins) := by
  unfold fetchDecode
  have h2 : pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size := by omega
  have hlo : (readU16LE img (pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 = 3#2 := by
    rw [readU16LE_extractLsb'_0_2_eq_readU32LE]
    exact extractLsb'_0_2_of_decode32_some hdec
  simp only [hin, hal, h2, h4, hlo, beq_self_eq_true, ↓reduceIte, hdec]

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

/-- Symbolic 1-step fetch lemma for 32-bit instructions: reduces `byteStep1` directly to
`execDecoded` without manually unfolding `stepB`. -/
theorem byteStep1_of_fetch32 {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st : MachineState cfg.bits} {ins : Instr} {Q : MachineState cfg.bits → Prop}
    (hin : pcInImage baseAddr img.size st.pc)
    (hal : st.pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : st.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32 cfg.xlen (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hexec : (execDecoded cfg st 4 ins .done).All Q) :
    byteStep1 cfg img baseAddr st Q := by
  unfold byteStep1 stepB
  have h2 : st.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size := by omega
  have hlo : (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 = 3#2 := by
    rw [readU16LE_extractLsb'_0_2_eq_readU32LE]
    exact extractLsb'_0_2_of_decode32_some hdec
  simp only [hin, hal, h2, h4, hlo, beq_self_eq_true, ↓reduceIte, hdec]
  exact hexec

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
  | .nonmem_load .. | .nonmem_store .. => False
  | @Kraken.Effects.undefined _ _ α _ cont => ∃ v : α, effectsReach st' (cont v)
  | .require_read_access _ ok | .require_write_access _ ok
  | .require_exec_access _ ok => effectsReach st' (ok ())

theorem effectsReach_sound {w : Nat} (eff : Effects w) {P : MachineState w → Prop}
    {st' : MachineState w} (hall : eff.All P) (hr : effectsReach st' eff) : P st' := by
  induction eff with
  | done _ => cases hr; exact hall
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact hr.elim
  | undefined _ ih => rcases hr with ⟨v, hv⟩; exact ih v (hall v) hv
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () hall hr

theorem effectsReach_exists {w : Nat} (eff : Effects w) {P : MachineState w → Prop}
    (hall : eff.All P) : ∃ st', effectsReach st' eff ∧ P st' := by
  induction eff with
  | done a => exact ⟨a, rfl, hall⟩
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact hall.elim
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
          cases hdec : decode32 cfg.xlen
              (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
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

private theorem mapM_id_congr {α : Type} {f g : Nat → Option α} :
    ∀ {xs : List Nat} {ys : List α},
      (xs.map f).mapM id = some ys →
      (∀ x ∈ xs, ∀ v, f x = some v → g x = some v) →
      (xs.map g).mapM id = some ys
  | [], _, hf, _ => hf
  | x :: xs, _, hf, hfg => by
    simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hf ⊢
    cases hfx : f x with
    | none => rw [hfx] at hf; cases hf
    | some v =>
      rw [hfx] at hf
      rw [hfg x List.mem_cons_self v hfx]
      simp only [Option.bind_some] at hf ⊢
      cases hrest : (xs.map f).mapM id with
      | none => rw [hrest] at hf; cases hf
      | some vs =>
        rw [hrest] at hf
        rw [mapM_id_congr hrest (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
        exact hf

private theorem mem_of_mapM_id_some {α : Type} {f : Nat → Option α} :
    ∀ {xs : List Nat} {ys : List α},
      (xs.map f).mapM id = some ys → ∀ {x : Nat}, x ∈ xs → ∃ v, f x = some v
  | [], _, _, _, hx => nomatch hx
  | y :: ys, _, hf, x, hx => by
    simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hf
    cases hfy : f y with
    | none => rw [hfy] at hf; cases hf
    | some v =>
      rw [hfy] at hf
      simp only [Option.bind_some] at hf
      cases hrest : (ys.map f).mapM id with
      | none => rw [hrest] at hf; cases hf
      | some vs =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨v, hfy⟩
        · exact mem_of_mapM_id_some hrest hx'

private theorem loadBytes_union_of_some {w : Nat} {d h : Mem w} {addr : BitVec w} {n : Nat}
    {bs : List UInt8} (hdisj : d.inter h = ∅) (hload : Mem.loadBytes d addr n = some bs) :
    Mem.loadBytes (d.union h) addr n = some bs := by
  unfold Mem.loadBytes at hload ⊢
  exact mapM_id_congr hload (fun _ _ _ hg => get_union_l_disjoint d h _ _ hdisj hg)

private theorem loadInt_union_of_some {w : Nat} {d h : Mem w} {addr : BitVec w} {n : Nat}
    {i : Int} (hdisj : d.inter h = ∅) (hload : Mem.loadInt d addr n = some i) :
    Mem.loadInt (d.union h) addr n = some i := by
  unfold Mem.loadInt at hload ⊢
  cases hbs : Mem.loadBytes d addr n with
  | none => rw [hbs] at hload; cases hload
  | some bs =>
    rw [hbs] at hload
    rw [loadBytes_union_of_some hdisj hbs]
    exact hload

private theorem storeInt_frame_disjoint {w : Nat} {d h : Mem w} {addr : BitVec w} {n : Nat}
    {i : Int} (v : Int) (hdisj : d.inter h = ∅) (hload : Mem.loadInt d addr n = some i) :
    Mem.storeInt (d.union h) addr n v = (Mem.storeInt d addr n v).union h ∧
    (Mem.storeInt d addr n v).inter h = ∅ := by
  unfold Mem.loadInt at hload
  cases hbs : Mem.loadBytes d addr n with
  | none => rw [hbs] at hload; cases hload
  | some bs =>
    unfold Mem.storeInt Mem.storeBytes
    let m : Mem w := (Int.toBytes n v).At addr
    have hsub : ∀ k, k ∈ m → k ∈ d := by
      intro k hk
      rw [mem_At_iff, Int.toBytes_length] at hk
      rcases hk with ⟨j, hj, rfl⟩
      have hrange : j ∈ List.range n := List.mem_range.mpr hj
      unfold Mem.loadBytes at hbs
      obtain ⟨b, hb⟩ := mem_of_mapM_id_some hbs hrange
      rw [get?_eq_getElem?] at hb
      exact mem_iff_isSome_getElem?.mpr (by rw [hb]; rfl)
    have hdisj_mh : m.inter h = ∅ := by
      rw [eq_empty_iff_forall_not_mem]
      intro k hk
      rw [inter_eq, mem_inter_iff] at hk
      have hd := eq_empty_iff_forall_not_mem.mp hdisj k
      rw [inter_eq, mem_inter_iff] at hd
      exact hd ⟨hsub k hk.1, hk.2⟩
    have hdisj_dmh : (d.union m).inter h = ∅ := by
      rw [eq_empty_iff_forall_not_mem]
      intro k hk
      rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
      have hd := eq_empty_iff_forall_not_mem.mp hdisj k
      rw [inter_eq, mem_inter_iff] at hd
      rcases hk.1 with hkd | hkm
      · exact hd ⟨hkd, hk.2⟩
      · exact hd ⟨hsub k hkm, hk.2⟩
    refine ⟨?_, hdisj_dmh⟩
    apply ExtHashMap.ext_getElem?
    intro k
    simp only [union_eq, getElem?_union]
    cases hm : m[k]? with
    | none =>
      cases hh : h[k]? <;> rfl
    | some x =>
      cases hh : h[k]? with
      | none => rfl
      | some y =>
        exfalso
        have hkm : k ∈ m := mem_iff_isSome_getElem?.mpr (by rw [hm]; rfl)
        have hkh : k ∈ h := mem_iff_isSome_getElem?.mpr (by rw [hh]; rfl)
        have hno := eq_empty_iff_forall_not_mem.mp hdisj_mh k
        rw [inter_eq, mem_inter_iff] at hno
        exact hno ⟨hkm, hkh⟩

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
      rw [loadInt_union_of_some hdisj hl]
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
      rw [loadInt_union_of_some hdisj hl]
      obtain ⟨hstoreEq, hdisj'⟩ := storeInt_frame_disjoint v.toInt hdisj hl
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
    (hnext : ∀ r d', d'.inter h = ∅ → (next₁ ⟨r, d'⟩).All Q →
      (next₂ ⟨r, d'.union h⟩).All (FramePost h Q))
    (hjmp : ∀ tgt r d', d'.inter h = ∅ → (jmp₁ tgt ⟨r, d'⟩).All Q →
      (jmp₂ tgt ⟨r, d'.union h⟩).All (FramePost h Q))
    (hop : (Operation.interp cfg op p s next₁ jmp₁).All Q) :
    (Operation.interp cfg op p { s with dmem := s.dmem.union h } next₂ jmp₂).All
      (FramePost h Q) := by
  rcases cfg with ⟨xlen, hasM, hasC⟩
  rcases s with ⟨regs, dmem⟩
  cases op with
  | LUI rd imm | AUIPC rd imm
  | ADDI rd rs1 imm | SLTI rd rs1 imm | SLTIU rd rs1 imm
  | XORI rd rs1 imm | ORI rd rs1 imm | ANDI rd rs1 imm
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLT rd rs1 rs2 | SLTU rd rs1 rs2
  | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2
  | FENCE _ _ | FENCE_I =>
    exact hnext _ dmem hdisj hop
  | JAL rd target =>
    exact hjmp _ _ dmem hdisj hop
  | JALR rd rs1 offset =>
    cases hasC with
    | true => exact hjmp _ _ dmem hdisj hop
    | false =>
      dsimp only [Operation.interp] at hop ⊢
      split at hop
      · exact hop.elim
      · next hnot => rw [ite_eq_right hnot]; exact hjmp _ _ dmem hdisj hop
  | BEQ rs1 rs2 target | BNE rs1 rs2 target | BLT rs1 rs2 target
  | BGE rs1 rs2 target | BLTU rs1 rs2 target | BGEU rs1 rs2 target =>
    dsimp only [Operation.interp] at hop ⊢
    split at hop
    · next hcond => rw [ite_eq_left hcond]; exact hjmp _ regs dmem hdisj hop
    · next hcond => rw [ite_eq_right hcond]; exact hnext regs dmem hdisj hop
  | LB rd src | LH rd src | LW rd src | LBU rd src | LHU rd src =>
    dsimp only [Operation.interp] at hop ⊢
    exact load_frame_mem hdisj (fun _ hv => hnext _ dmem hdisj hv) hop
  | LD rd src | LWU rd src =>
    dsimp only [Operation.interp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 =>
      dsimp only at hop ⊢
      exact load_frame_mem hdisj (fun _ hv => hnext _ dmem hdisj hv) hop
  | SB rs2 dst | SH rs2 dst | SW rs2 dst =>
    dsimp only [Operation.interp] at hop ⊢
    exact store_frame_mem hdisj (fun d' hd' hv => hnext regs d' hd' hv) hop
  | SD rs2 dst =>
    dsimp only [Operation.interp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 =>
      dsimp only at hop ⊢
      exact store_frame_mem hdisj (fun d' hd' hv => hnext regs d' hd' hv) hop
  | SLLI rd rs1 shamt | SRLI rd rs1 shamt | SRAI rd rs1 shamt =>
    dsimp only [Operation.interp] at hop ⊢
    generalize decide (shamt < xlen.bits) = ok at hop ⊢
    cases ok with
    | false => exact hop.elim
    | true => exact hnext _ dmem hdisj hop
  | ADDIW rd rs1 imm =>
    dsimp only [Operation.interp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 =>
      dsimp only at hop ⊢
      exact hnext _ dmem hdisj hop
  | SLLIW rd rs1 shamt | SRLIW rd rs1 shamt | SRAIW rd rs1 shamt =>
    dsimp only [Operation.interp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 =>
      dsimp only at hop ⊢
      generalize decide (shamt < 32) = ok at hop ⊢
      cases ok with
      | false => exact hop.elim
      | true => exact hnext _ dmem hdisj hop
  | ADDW rd rs1 rs2 | SUBW rd rs1 rs2 | SLLW rd rs1 rs2 | SRLW rd rs1 rs2 | SRAW rd rs1 rs2 =>
    dsimp only [Operation.interp, evalWordOp] at hop ⊢
    cases xlen with
    | RV32 => exact hop.elim
    | RV64 => dsimp only at hop ⊢; exact hnext _ dmem hdisj hop
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2
  | DIV rd rs1 rs2 | DIVU rd rs1 rs2 | REM rd rs1 rs2 | REMU rd rs1 rs2 =>
    dsimp only [Operation.interp] at hop ⊢
    cases hasM with
    | false => exact hop.elim
    | true => exact hnext _ dmem hdisj hop
  | MULW rd rs1 rs2 | DIVW rd rs1 rs2 | DIVUW rd rs1 rs2 | REMW rd rs1 rs2 | REMUW rd rs1 rs2 =>
    dsimp only [Operation.interp, evalWordOp] at hop ⊢
    cases hasM with
    | false => exact hop.elim
    | true =>
      cases xlen with
      | RV32 => exact hop.elim
      | RV64 => dsimp only at hop ⊢; exact hnext _ dmem hdisj hop
  | ECALL | EBREAK =>
    exact hop.elim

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
  · intro r d' hd' hq
    exact ⟨d', rfl, hd', hq⟩
  · intro tgt r d' hd' hj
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
            cases hdec : decode32 cfg.xlen (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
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

theorem fetchDecode_subConfig_of_byteStep1 {x : Xlen} {m₁ m₂ c₁ c₂ : Bool}
    (hC : c₁ = true → c₂ = true) (img : ByteArray) (baseAddr : BitVec x.bits)
    (st : MachineState x.bits) {P : MachineState x.bits → Prop}
    (hsafe : byteStep1 { xlen := x, hasM := m₁, hasC := c₁ } img baseAddr st P) :
    fetchDecode { xlen := x, hasM := m₁, hasC := c₁ } img baseAddr st.pc =
      fetchDecode { xlen := x, hasM := m₂, hasC := c₂ } img baseAddr st.pc := by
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
        · simp only [h32, ↓reduceIte]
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

private theorem execDecoded_mono_config {x : Xlen} {m₁ m₂ c₁ c₂ : Bool}
    (hM : m₁ = true → m₂ = true) (hC : c₁ = true → c₂ = true)
    {st : MachineState x.bits} {sz : Nat} {ins : Instr} {Q : MachineState x.bits → Prop}
    (hexec : (execDecoded { xlen := x, hasM := m₁, hasC := c₁ } st sz ins .done).All Q) :
    (execDecoded { xlen := x, hasM := m₂, hasC := c₂ } st sz ins .done).All Q := by
  unfold execDecoded Instr.interp at hexec ⊢
  dsimp only [Kraken.Effects.All] at hexec ⊢
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hcfg : Config.SubConfig { xlen := x, hasM := m₁, hasC := c₁ }
      { xlen := x, hasM := m₂, hasC := c₂ } := ⟨rfl, hM, hC⟩
  have h1 := Operation.interp_mono_config hcfg ins.op _ st.data _ _ Q hexec
  refine Operation.interp_all_mono { xlen := x, hasM := m₂, hasC := c₂ } ins.op _ st.data
    (fun _ => id) ?_ h1
  intro tgt d' hj
  dsimp only [Config.bits, Config.ialign] at hj ⊢
  by_cases hal : (tgt.toBitVec.setWidth x.bits).toNat % (if c₁ = true then 2 else 4) = 0
  · simp only [hal, ↓reduceIte] at hj
    have hal₂ := ialign_mono hC (tgt.toBitVec.setWidth x.bits).toNat hal
    simp only [hal₂, ↓reduceIte]
    exact hj
  · simp only [hal, ↓reduceIte] at hj
    exact hj.elim

/-- **Configuration Monotonicity (`byteStep1_mono_config`, `<= std3`):**
enabling additional extensions (`M`, `C`) at the same `XLEN` preserves every safe `byteStep1`
transition and postcondition. -/
theorem byteStep1_mono_config {cfg₁ cfg₂ : Config}
    (hsub : cfg₁.SubConfig cfg₂)
    {img : ByteArray} {baseAddr : BitVec cfg₁.bits}
    {st : MachineState cfg₁.bits} {Q : MachineState cfg₁.bits → Prop}
    (hstep : byteStep1 cfg₁ img baseAddr st Q) :
    byteStep1 cfg₂ img (hsub.bits_eq ▸ baseAddr) (hsub.bits_eq ▸ st) (hsub.bits_eq ▸ Q) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  rcases hsub with ⟨hx, hM, hC⟩
  dsimp only at hx hM hC
  cases hx
  dsimp only [Config.SubConfig.bits_eq]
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
            cases hdec : decode32 x₁ (readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hdec] at hstep; exact hstep.elim
            | some ins =>
              rw [hdec] at hstep
              dsimp only at hstep ⊢
              exact execDecoded_mono_config hM hC hstep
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
              dsimp only at hstep ⊢
              exact execDecoded_mono_config hM hC hstep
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
