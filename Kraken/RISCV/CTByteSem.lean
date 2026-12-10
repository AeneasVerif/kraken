module

public import Kraken.RISCV.CT
public import Kraken.RISCV.ByteSem

/-!
# Harvard Byte-Level Constant-Time Semantics for RISC-V (`Kraken.RISCV.CTByteSem`)

Constant-time instrumentation of the host-free Harvard byte-fetching RISC-V semantics
(`Kraken.RISCV.ByteSem`) aligned with official RISC-V `Zkt` and Conoly, Erbsen, Chlipala
(PLDI 2025, `ct.pdf`, arXiv:2504.15550):
- Reuses `Decode.decode16`, `Decode.decode32`, and `ByteSem.execDecoded` with zero duplication.
- Emits `.fetch pcWord 2` (RV32C compressed) or `.fetch pcWord 4` (32-bit standard) followed by
  `Operation.leakEvents cfg prof ins.op p st.ms.data` on every non-faulting instruction fetch.
- Out-of-image PCs stutter with zero new leakage (matching `stepB`).
- Exports exact trace-erasure equivalence (`byteStepCT_erasure_iff`,
  `eventually_byteStepCT_erasure_iff`), trace-prefix shift invariance (`byteStepCT_shift_trace`,
  `eventually_byteStepCT_shift_trace`), disjoint-memory framing (`byteStepCT_frame_mem`),
  symbolic 1-step fetch rules (`byteStepCT_of_fetch32`, `byteStepCT_of_fetch16`), profile and
  configuration monotonicity (`byteStepCT_mono_profile`, `byteStepCT_mono_config`), operational
  reachability (`byteStepRelCT`, `ByteStepsCT`, `byte_eventually_ct_sound_at_ra`), and single-copy
  constant-time noninterference (`ByteIsConstantTime`, `ByteIsConstantTime.noninterference`,
  `ByteIsConstantTime.noninterference_operational`), all strictly `<= std3` and firewall-clean.
-/

set_option autoImplicit false

@[expose] public section

namespace Kraken.RISCV

/-! ## 1. Byte-Level Single-Step Leakage & `stepBCT` / `byteStepCT` -/

/-- Execute a decoded instruction of byte length `sz` (`2` or `4`) under `cfg` and timing profile
`prof`, emitting `.fetch pcWord sz` followed by `Operation.leakEvents`. -/
def execDecodedCT (cfg : Config) (prof : CtProfile) (st : MachineStateCT cfg.bits)
    (sz : Nat) (ins : Instr) (ret : MachineStateCT cfg.bits → Prop) : Prop :=
  letI : Kraken.Labels := ⟨fun _ => none⟩
  let pcWord : BitVec cfg.bits := st.ms.pc.toBitVec.setWidth cfg.bits
  let nextPc : Int64 :=
    Int64.ofBitVec ((pcWord + BitVec.ofNat cfg.bits sz).zeroExtend 64)
  let p : Std.Rco Int64 := ⟨st.ms.pc, nextPc⟩
  let Δ : LeakTrace cfg.bits :=
    .fetch pcWord sz :: ins.op.leakEvents cfg prof p st.ms.data
  (execDecoded cfg st.ms sz ins .done).All (fun ms' => ret ⟨ms', st.leak ++ Δ⟩)

/-- Single-step Harvard byte-fetching constant-time RISC-V semantics.
When `st.ms.pc` lies in `[baseAddr, baseAddr + img.size)`, checks `IALIGN`, fetches a 16-bit
halfword or 32-bit word from `img`, decodes via `decode32`/`decode16`, and executes via
`execDecodedCT`. Outside `[baseAddr, baseAddr + img.size)`, stutters (`ret st`) with zero new
leakage. -/
def stepBCT (cfg : Config) (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (st : MachineStateCT cfg.bits) (ret : MachineStateCT cfg.bits → Prop) : Prop :=
  if pcInImage baseAddr img.size st.ms.pc then
    let pcNat := st.ms.pc.toUInt64.toNat
    if pcNat % cfg.ialign = 0 then
      let off := pcNat - baseAddr.toNat
      if off + 2 ≤ img.size then
        let lo16 := readU16LE img off
        if lo16.extractLsb' 0 2 == 3#2 then
          if off + 4 ≤ img.size then
            let word := readU32LE img off
            match decode32 cfg.xlen word with
            | none => False
            | some ins => execDecodedCT cfg prof st 4 ins ret
          else
            False
        else if cfg.hasC then
          match decode16 cfg.xlen lo16 with
          | none => False
          | some ins => execDecodedCT cfg prof st 2 ins ret
        else
          False
      else
        False
    else
      False
  else
    ret st

/-- Omnisemantic weakest-precondition byte-level constant-time step relation. -/
def byteStepCT (cfg : Config) (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (st : MachineStateCT cfg.bits) (post : MachineStateCT cfg.bits → Prop) : Prop :=
  stepBCT cfg prof img baseAddr st post

/-- Pure leakage delta emitted by a single byte-level fetch/decode/execute step at `ms`.
Returns `[]` outside `img` or on fetch/decode failure (where `byteStep1` is `False`). -/
def byteStepDelta (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) : LeakTrace cfg.bits :=
  if pcInImage baseAddr img.size ms.pc then
    let pcNat := ms.pc.toUInt64.toNat
    if pcNat % cfg.ialign = 0 then
      let off := pcNat - baseAddr.toNat
      if off + 2 ≤ img.size then
        let lo16 := readU16LE img off
        let pcWord : BitVec cfg.bits := ms.pc.toBitVec.setWidth cfg.bits
        letI : Kraken.Labels := ⟨fun _ => none⟩
        if lo16.extractLsb' 0 2 == 3#2 then
          if off + 4 ≤ img.size then
            match decode32 cfg.xlen (readU32LE img off) with
            | none => []
            | some ins =>
              let nextPc : Int64 :=
                Int64.ofBitVec ((pcWord + BitVec.ofNat cfg.bits 4).zeroExtend 64)
              .fetch pcWord 4 :: ins.op.leakEvents cfg prof ⟨ms.pc, nextPc⟩ ms.data
          else []
        else if cfg.hasC then
          match decode16 cfg.xlen lo16 with
          | none => []
          | some ins =>
            let nextPc : Int64 :=
              Int64.ofBitVec ((pcWord + BitVec.ofNat cfg.bits 2).zeroExtend 64)
            .fetch pcWord 2 :: ins.op.leakEvents cfg prof ⟨ms.pc, nextPc⟩ ms.data
        else []
      else []
    else []
  else []

/-- Exact factorization of `byteStepCT` into `byteStep1` plus deterministic `byteStepDelta`. -/
theorem byteStepCT_iff_byteStep1_delta (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (st : MachineStateCT cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    byteStepCT cfg prof img baseAddr st Q ↔
      byteStep1 cfg img baseAddr st.ms
        (fun ms' => Q ⟨ms', st.leak ++ byteStepDelta cfg prof img baseAddr st.ms⟩) := by
  unfold byteStepCT stepBCT byteStep1 stepB byteStepDelta execDecodedCT
  dsimp only
  by_cases hin : pcInImage baseAddr img.size st.ms.pc
  · simp only [hin, ↓reduceIte]
    by_cases hal : st.ms.pc.toUInt64.toNat % cfg.ialign = 0
    · simp only [hal, ↓reduceIte]
      by_cases h2 : st.ms.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte]
        by_cases h32 :
            ((readU16LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
              true
        · rw [ite_eq_left h32, ite_eq_left h32, ite_eq_left h32]
          by_cases h4 : st.ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte]
            cases hdec : decode32 cfg.xlen
                (readU32LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => simp [Kraken.Effects.All]
            | some ins => exact Iff.rfl
          · simp only [h4, ↓reduceIte, Kraken.Effects.All]
        · rw [ite_eq_right h32, ite_eq_right h32, ite_eq_right h32]
          by_cases hC : cfg.hasC = true
          · rw [ite_eq_left hC, ite_eq_left hC, ite_eq_left hC]
            cases hdec : decode16 cfg.xlen
                (readU16LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => simp [Kraken.Effects.All]
            | some ins => exact Iff.rfl
          · rw [ite_eq_right hC, ite_eq_right hC, ite_eq_right hC]
            simp [Kraken.Effects.All]
      · simp only [h2, ↓reduceIte, Kraken.Effects.All]
    · simp only [hal, ↓reduceIte, Kraken.Effects.All]
  · simp only [hin, ↓reduceIte, List.append_nil, Kraken.Effects.All]

private theorem effects_all_mono {w : Nat} {P Q : MachineState w → Prop}
    (hPQ : ∀ st, P st → Q st) : ∀ (eff : Effects w), eff.All P → eff.All Q
  | .done _, h => hPQ _ h
  | .unimplemented _, h | .gp_unaligned .., h | .divide_error, h | .unaligned_sp _, h
  | .nonmem_load .., h | .nonmem_store .., h => h.elim
  | @Kraken.Effects.undefined _ _ _ _ cont, h => fun v => effects_all_mono hPQ (cont v) (h v)
  | .require_read_access _ ok, h | .require_write_access _ ok, h
  | .require_exec_access _ ok, h => effects_all_mono hPQ (ok ()) h

theorem byteStepCT_mono {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits}
    {P Q : MachineStateCT cfg.bits → Prop}
    (hPQ : ∀ st', P st' → Q st') (h : byteStepCT cfg prof img baseAddr st P) :
    byteStepCT cfg prof img baseAddr st Q := by
  rw [byteStepCT_iff_byteStep1_delta] at h ⊢
  exact effects_all_mono (fun ms' hp => hPQ _ hp) _ h

/-! ## 2. Trace Erasure & Prefix Shift Invariance -/

/-- **One-Step Byte-Level Trace Erasure (`byteStepCT_erasure_iff`, `<= std3`):**
erasing the leakage trace from `byteStepCT` is logically equivalent to `Kraken.RISCV.byteStep1`. -/
theorem byteStepCT_erasure_iff (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    byteStepCT cfg prof img baseAddr ⟨ms, k⟩ (fun st' => P st'.ms) ↔
      byteStep1 cfg img baseAddr ms P := by
  rw [byteStepCT_iff_byteStep1_delta]

/-- **Multi-Step Byte-Level Trace Erasure (`eventually_byteStepCT_erasure_iff`, `<= std3`).** -/
theorem eventually_byteStepCT_erasure_iff (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    Eventually (byteStepCT cfg prof img baseAddr) (fun st' => P st'.ms) ⟨ms, k⟩ ↔
      Eventually (byteStep1 cfg img baseAddr) P ms := by
  constructor
  · intro hev
    generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hp =>
      cases hst
      exact .done ms hp
    | step st mid_p hstep _ ih =>
      cases hst
      refine .step ms (fun ms' => ∃ k', mid_p ⟨ms', k'⟩) ?_ ?_
      · rw [← byteStepCT_erasure_iff cfg prof img baseAddr ms k]
        exact byteStepCT_mono (fun st' hm => ⟨st'.leak, hm⟩) hstep
      · rintro ms' ⟨k', hm⟩
        exact ih ⟨ms', k'⟩ hm ms' k' rfl
  · intro hev
    induction hev generalizing k with
    | done ms hp => exact Eventually.done (⟨ms, k⟩ : MachineStateCT cfg.bits) hp
    | step ms mid_p hstep _ ih =>
      refine Eventually.step (⟨ms, k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => mid_p st'.ms) ?_ ?_
      · exact (byteStepCT_erasure_iff cfg prof img baseAddr ms k mid_p).mpr hstep
      · intro st' hmid
        exact ih st'.ms hmid st'.leak

/-- **One-Step Byte-Level Trace-Prefix Shift Invariance (`byteStepCT_shift_trace`, `<= std3`).** -/
theorem byteStepCT_shift_trace (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) (k₀ k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    byteStepCT cfg prof img baseAddr ⟨ms, k₀ ++ k⟩ Q ↔
      byteStepCT cfg prof img baseAddr ⟨ms, k⟩ (fun st' => Q ⟨st'.ms, k₀ ++ st'.leak⟩) := by
  rw [byteStepCT_iff_byteStep1_delta, byteStepCT_iff_byteStep1_delta]
  simp only [List.append_assoc]

/-- **Multi-Step Byte-Level Trace-Prefix Shift Invariance
(`eventually_byteStepCT_shift_trace`, `<= std3`).** -/
theorem eventually_byteStepCT_shift_trace (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) (k₀ k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    Eventually (byteStepCT cfg prof img baseAddr) Q ⟨ms, k₀ ++ k⟩ ↔
      Eventually (byteStepCT cfg prof img baseAddr)
        (fun st' => Q ⟨st'.ms, k₀ ++ st'.leak⟩) ⟨ms, k⟩ := by
  constructor
  · intro hev
    generalize hst : (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hq =>
      cases hst
      exact Eventually.done (⟨ms, k⟩ : MachineStateCT cfg.bits) hq
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step (⟨ms, k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => mid_p ⟨st'.ms, k₀ ++ st'.leak⟩) ?_ ?_
      · exact (byteStepCT_shift_trace cfg prof img baseAddr ms k₀ k mid_p).mp hstep
      · intro st' hmid
        exact ih ⟨st'.ms, k₀ ++ st'.leak⟩ hmid st'.ms st'.leak rfl
  · intro hev
    generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hq =>
      cases hst
      exact Eventually.done (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits) hq
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => ∃ k', st'.leak = k₀ ++ k' ∧ mid_p ⟨st'.ms, k'⟩) ?_ ?_
      · rw [byteStepCT_shift_trace cfg prof img baseAddr ms k₀ k]
        exact byteStepCT_mono (fun st' hm => ⟨st'.leak, rfl, hm⟩) hstep
      · rintro st' ⟨k', hk', hm⟩
        rcases st' with ⟨ms', leak'⟩
        dsimp only at hk'
        subst hk'
        exact ih ⟨ms', k'⟩ hm ms' k' rfl

/-! ## 3. Symbolic 1-Step Fetch Lemmas (`byteStepCT_of_fetch32`, `byteStepCT_of_fetch16`) -/

private theorem readU16LE_lo2_eq_readU32LE (img : ByteArray) (off : Nat) :
    (readU16LE img off).extractLsb' 0 2 = (readU32LE img off).extractLsb' 0 2 := by
  unfold readU16LE readU32LE
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add,
    hi, show i < 16 by omega, show i < 24 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem lo2_eq_rvOpcode_lo2 (w : BitVec 32) :
    w.extractLsb' 0 2 = (rvOpcode w).extractLsb' 0 2 := by
  unfold rvOpcode
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, show i < 7 by omega,
    decide_true, Bool.true_and]

private theorem beq_false_of_lo2_ne {a b : BitVec 7}
    (h : a.extractLsb' 0 2 ≠ b.extractLsb' 0 2) : (a == b) = false := by
  cases heq : (a == b) with
  | false => rfl
  | true => exact absurd (congrArg (·.extractLsb' 0 2) (beq_iff_eq.mp heq)) h

private theorem lo2_eq_three_of_decode32 {x : Xlen} {w : BitVec 32} {ins : Instr}
    (h : decode32 x w = some ins) : w.extractLsb' 0 2 = 3#2 := by
  by_cases h3 : w.extractLsb' 0 2 = 3#2
  · exact h3
  · exfalso
    rw [lo2_eq_rvOpcode_lo2] at h3
    have hfalse : ∀ op : BitVec 7, op.extractLsb' 0 2 = 3#2 → (rvOpcode w == op) = false :=
      fun op hop => beq_false_of_lo2_ne (hop ▸ h3)
    unfold decode32 at h
    simp only [
      hfalse opLui rfl, hfalse opAuipc rfl, hfalse opJal rfl, hfalse opJalr rfl,
      hfalse opBranch rfl, hfalse opLoad rfl, hfalse opStore rfl, hfalse opImm rfl,
      hfalse opImm32 rfl, hfalse opReg rfl, hfalse opReg32 rfl, hfalse opMiscMem rfl,
      hfalse opSystem rfl, Bool.false_eq_true, ↓reduceIte] at h
    cases h

private theorem lo2_ne_three_of_decode16 {x : Xlen} {c : BitVec 16} {ins : Instr}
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

/-- Symbolic 1-step fetch/decode/leakage lemma for 32-bit instructions: reduces `byteStepCT`
directly to `execDecodedCT` (emitting `.fetch pcWord 4 :: ins.op.leakEvents ...`). -/
theorem byteStepCT_of_fetch32 {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits} {ins : Instr}
    {Q : MachineStateCT cfg.bits → Prop}
    (hin : pcInImage baseAddr img.size st.ms.pc)
    (hal : st.ms.pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : st.ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32 cfg.xlen (readU32LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hexec : execDecodedCT cfg prof st 4 ins Q) :
    byteStepCT cfg prof img baseAddr st Q := by
  unfold byteStepCT stepBCT
  have h2 : st.ms.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size := by omega
  have hlo : (readU16LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 = 3#2 := by
    rw [readU16LE_lo2_eq_readU32LE]
    exact lo2_eq_three_of_decode32 hdec
  simp only [hin, hal, h2, h4, hlo, beq_self_eq_true, ↓reduceIte, hdec]
  exact hexec

/-- Symbolic 1-step fetch/decode/leakage lemma for 16-bit compressed instructions: reduces
`byteStepCT` directly to `execDecodedCT` (emitting `.fetch pcWord 2 :: ins.op.leakEvents ...`). -/
theorem byteStepCT_of_fetch16 {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits} {ins : Instr}
    {Q : MachineStateCT cfg.bits → Prop}
    (hC : cfg.hasC = true)
    (hin : pcInImage baseAddr img.size st.ms.pc)
    (hal : st.ms.pc.toUInt64.toNat % cfg.ialign = 0)
    (h2 : st.ms.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size)
    (hdec : decode16 cfg.xlen (readU16LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hexec : execDecodedCT cfg prof st 2 ins Q) :
    byteStepCT cfg prof img baseAddr st Q := by
  unfold byteStepCT stepBCT
  have hlo :
      ((readU16LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = false :=
    lo2_ne_three_of_decode16 hdec
  simp only [hin, hal, h2, hlo, Bool.false_eq_true, hC, ↓reduceIte, hdec]
  exact hexec

/-! ## 4. Disjoint-Memory Locality, Profile Projection, and Config Monotonicity -/

/-- `byteStepDelta` is completely independent of data memory contents (`dmem`), because
instruction fetch reads `img` and `Operation.leakEvents` reads only `regs`. -/
theorem byteStepDelta_dmem_indep (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (regs : RegFile cfg.bits) (m₁ m₂ : Mem cfg.bits) (pc : Int64) :
    byteStepDelta cfg prof img baseAddr ⟨⟨regs, m₁⟩, pc⟩ =
      byteStepDelta cfg prof img baseAddr ⟨⟨regs, m₂⟩, pc⟩ := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold byteStepDelta
  dsimp only
  split
  · split
    · split
      · split
        · split
          · cases decode32 cfg.xlen (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rfl
            | some ins =>
              exact congrArg _ (Operation.leakEvents_dmem_indep cfg prof ins.op _ regs m₁ m₂)
          · rfl
        · split
          · cases decode16 cfg.xlen (readU16LE img (pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rfl
            | some ins =>
              exact congrArg _ (Operation.leakEvents_dmem_indep cfg prof ins.op _ regs m₁ m₂)
          · rfl
      · rfl
    · rfl
  · rfl

/-- **One-Step Disjoint-Memory Locality & Leakage Invariance (`byteStepCT_frame_mem`, `<= std3`):**
any safe `byteStepCT` execution on data memory `st.ms.data.dmem` remains safe when framed with any
disjoint heap `h` (`st.ms.data.dmem.inter h = ∅`), leaving `h` untouched and emitting the **exact
same** leakage trace! -/
theorem byteStepCT_frame_mem {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits} {h : Mem cfg.bits}
    {Q : MachineStateCT cfg.bits → Prop}
    (hdisj : st.ms.data.dmem.inter h = ∅)
    (hstep : byteStepCT cfg prof img baseAddr st Q) :
    byteStepCT cfg prof img baseAddr
      ⟨⟨{ st.ms.data with dmem := st.ms.data.dmem.union h }, st.ms.pc⟩, st.leak⟩
      (fun st' => ∃ d', st'.ms.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
        Q ⟨⟨{ st'.ms.data with dmem := d' }, st'.ms.pc⟩, st'.leak⟩) := by
  rw [byteStepCT_iff_byteStep1_delta] at hstep ⊢
  have hdelta :
      byteStepDelta cfg prof img baseAddr
          ⟨{ st.ms.data with dmem := st.ms.data.dmem.union h }, st.ms.pc⟩ =
        byteStepDelta cfg prof img baseAddr st.ms :=
    byteStepDelta_dmem_indep cfg prof img baseAddr st.ms.data.regs
      (st.ms.data.dmem.union h) st.ms.data.dmem st.ms.pc
  rw [hdelta]
  exact byteStep1_frame_mem hdisj hstep

theorem byteStepDelta_projectToZkt (cfg : Config) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) :
    LeakTrace.projectToZkt (byteStepDelta cfg .noZkt img baseAddr ms) =
      byteStepDelta cfg .zkt img baseAddr ms := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold byteStepDelta
  dsimp only
  split
  · split
    · split
      · split
        · split
          · cases decode32 cfg.xlen (readU32LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rfl
            | some ins =>
              unfold LeakTrace.projectToZkt
              simp only [List.filter_cons, LeakEvent.emittedUnderZkt, ↓reduceIte]
              exact congrArg _ (Operation.leakEvents_projectToZkt cfg ins.op _ ms.data)
          · rfl
        · split
          · cases decode16 cfg.xlen (readU16LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rfl
            | some ins =>
              unfold LeakTrace.projectToZkt
              simp only [List.filter_cons, LeakEvent.emittedUnderZkt, ↓reduceIte]
              exact congrArg _ (Operation.leakEvents_projectToZkt cfg ins.op _ ms.data)
          · rfl
      · rfl
    · rfl
  · rfl

/-- **One-Step Byte-Level Profile Projection (`byteStepCT_mono_profile`, `<= std3`):**
any `.noZkt` byte-level step projects onto a `.zkt` byte-level step via `LeakTrace.projectToZkt`. -/
theorem byteStepCT_mono_profile (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : byteStepCT cfg .noZkt img baseAddr ⟨ms, k⟩ Q) :
    byteStepCT cfg .zkt img baseAddr ⟨ms, LeakTrace.projectToZkt k⟩
      (fun st' => ∃ kNo, LeakTrace.projectToZkt kNo = st'.leak ∧ Q ⟨st'.ms, kNo⟩) := by
  rw [byteStepCT_iff_byteStep1_delta] at h ⊢
  refine effects_all_mono (fun ms' hq => ?_) _ h
  refine ⟨k ++ byteStepDelta cfg .noZkt img baseAddr ms, ?_, hq⟩
  rw [LeakTrace.projectToZkt_append, byteStepDelta_projectToZkt]

/-- **Multi-Step Byte-Level Profile Projection
(`eventually_byteStepCT_mono_profile`, `<= std3`).** -/
theorem eventually_byteStepCT_mono_profile (cfg : Config) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : Eventually (byteStepCT cfg .noZkt img baseAddr) Q ⟨ms, k⟩) :
    Eventually (byteStepCT cfg .zkt img baseAddr)
      (fun st' => ∃ kNo, LeakTrace.projectToZkt kNo = st'.leak ∧ Q ⟨st'.ms, kNo⟩)
      ⟨ms, LeakTrace.projectToZkt k⟩ := by
  generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at h
  induction h generalizing ms k with
  | done st hq =>
    cases hst
    exact Eventually.done (⟨ms, LeakTrace.projectToZkt k⟩ : MachineStateCT cfg.bits) ⟨k, rfl, hq⟩
  | step st mid_p hstep _ ih =>
    cases hst
    refine Eventually.step (⟨ms, LeakTrace.projectToZkt k⟩ : MachineStateCT cfg.bits)
      (fun st' : MachineStateCT cfg.bits =>
        ∃ kNo, LeakTrace.projectToZkt kNo = st'.leak ∧ mid_p ⟨st'.ms, kNo⟩)
      (byteStepCT_mono_profile cfg img baseAddr ms k mid_p hstep) ?_
    rintro st' ⟨kNo, hproj, hmid⟩
    rcases st' with ⟨ms', leak'⟩
    dsimp only at hproj
    subst hproj
    exact ih ⟨ms', kNo⟩ hmid ms' kNo rfl

private theorem ialign_mono_ct {c₁ c₂ : Bool} (hC : c₁ = true → c₂ = true) (n : Nat)
    (h : n % (if c₁ then 2 else 4) = 0) : n % (if c₂ then 2 else 4) = 0 := by
  cases c₁ <;> cases c₂
  · exact h
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp only [↓reduceIte]
    omega
  · exact absurd (hC rfl) Bool.false_ne_true
  · exact h

private theorem byteStepDelta_eq_of_subConfig_safe {x : Xlen} {m₁ m₂ c₁ c₂ : Bool}
    (hM : m₁ = true → m₂ = true) (hC : c₁ = true → c₂ = true)
    (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec x.bits)
    (ms : MachineState x.bits) {P : MachineState x.bits → Prop}
    (hsafe : byteStep1 { xlen := x, hasM := m₁, hasC := c₁ } img baseAddr ms P) :
    byteStepDelta { xlen := x, hasM := m₁, hasC := c₁ } prof img baseAddr ms =
      byteStepDelta { xlen := x, hasM := m₂, hasC := c₂ } prof img baseAddr ms := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold byteStep1 stepB at hsafe
  unfold byteStepDelta
  dsimp only [Config.bits, Config.ialign] at hsafe ⊢
  by_cases hin : pcInImage baseAddr img.size ms.pc
  · simp only [hin, ↓reduceIte] at hsafe ⊢
    by_cases hal : ms.pc.toUInt64.toNat % (if c₁ = true then 2 else 4) = 0
    · have hal₂ := ialign_mono_ct hC ms.pc.toUInt64.toNat hal
      simp only [hal, hal₂, ↓reduceIte] at hsafe ⊢
      by_cases h2 : ms.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte] at hsafe ⊢
        by_cases h32 :
            ((readU16LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
              true
        · simp only [h32, ↓reduceIte] at hsafe ⊢
          by_cases h4 : ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte] at hsafe ⊢
            cases decode32 x (readU32LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rfl
            | some ins =>
              exact congrArg _ (Operation.leakEvents_mono_config
                (cfg₁ := ⟨x, m₁, c₁⟩) (cfg₂ := ⟨x, m₂, c₂⟩) ⟨rfl, hM, hC⟩ prof ins.op _ ms.data)
          · simp only [h4, ↓reduceIte] at hsafe; exact hsafe.elim
        · have h32f :
              ((readU16LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
                false := Bool.eq_false_iff.mpr h32
          simp only [h32f, Bool.false_eq_true, ↓reduceIte] at hsafe ⊢
          cases c₁ with
          | false => exact hsafe.elim
          | true =>
            have hc₂ : c₂ = true := hC rfl
            subst hc₂
            simp only [↓reduceIte] at hsafe ⊢
            cases decode16 x (readU16LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rfl
            | some ins =>
              exact congrArg _ (Operation.leakEvents_mono_config
                (cfg₁ := ⟨x, m₁, true⟩) (cfg₂ := ⟨x, m₂, true⟩) ⟨rfl, hM, fun _ => rfl⟩
                prof ins.op _ ms.data)
      · simp only [h2, ↓reduceIte] at hsafe; exact hsafe.elim
    · simp only [hal, ↓reduceIte] at hsafe; exact hsafe.elim
  · simp only [hin, ↓reduceIte]

/-- **One-Step Byte-Level Config Monotonicity (`byteStepCT_mono_config`, `<= std3`).** -/
theorem byteStepCT_mono_config {cfg₁ cfg₂ : Config} (hsub : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg₁.bits)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (hstep : byteStepCT cfg₁ prof img baseAddr st Q) :
    byteStepCT cfg₂ prof img (hsub.bits_eq ▸ baseAddr) (hsub.bits_eq ▸ st) (hsub.bits_eq ▸ Q) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  obtain ⟨hx, hM, hC⟩ := hsub
  dsimp only at hx hM hC
  cases hx
  rw [byteStepCT_iff_byteStep1_delta] at hstep ⊢
  have hdelta := byteStepDelta_eq_of_subConfig_safe hM hC prof img baseAddr st.ms hstep
  rw [← hdelta]
  exact byteStep1_mono_config (cfg₁ := ⟨x₁, m₁, c₁⟩) (cfg₂ := ⟨x₁, m₂, c₂⟩)
    ⟨rfl, hM, hC⟩ hstep

/-- **Multi-Step Byte-Level Config Monotonicity
(`eventually_byteStepCT_mono_config`, `<= std3`).** -/
theorem eventually_byteStepCT_mono_config {cfg₁ cfg₂ : Config} (hsub : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg₁.bits)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (h : Eventually (byteStepCT cfg₁ prof img baseAddr) Q st) :
    Eventually (byteStepCT cfg₂ prof img (hsub.bits_eq ▸ baseAddr))
      (hsub.bits_eq ▸ Q) (hsub.bits_eq ▸ st) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  obtain ⟨hx, hM, hC⟩ := hsub
  dsimp only at hx hM hC
  cases hx
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    refine .step s mid_p ?_ ih
    exact byteStepCT_mono_config (cfg₁ := ⟨x₁, m₁, c₁⟩) (cfg₂ := ⟨x₁, m₂, c₂⟩)
      ⟨rfl, hM, hC⟩ prof img baseAddr s mid_p hstep

/-! ## 5. Dual Operational Reachability & Soundness (`byteStepRelCT`, `ByteStepsCT`) -/

/-- Operational single-step constant-time transition relation dual to `byteStepCT`. -/
def byteStepRelCT (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (st st' : MachineStateCT cfg.bits) : Prop :=
  byteStepRel cfg img baseAddr st.ms st'.ms ∧
    st'.leak = st.leak ++ byteStepDelta cfg prof img baseAddr st.ms

theorem byteStepRelCT_sound {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st st' : MachineStateCT cfg.bits}
    {P : MachineStateCT cfg.bits → Prop}
    (hstep : byteStepCT cfg prof img baseAddr st P)
    (hr : byteStepRelCT cfg prof img baseAddr st st') : P st' := by
  rw [byteStepCT_iff_byteStep1_delta] at hstep
  rcases hr with ⟨hr1, hr2⟩
  have h1 := byteStepRel_sound hstep hr1
  rcases st' with ⟨ms', leak'⟩
  dsimp only at hr2
  rw [hr2]
  exact h1

theorem byteStepRelCT_exists {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits}
    {P : MachineStateCT cfg.bits → Prop}
    (hstep : byteStepCT cfg prof img baseAddr st P) :
    ∃ st', byteStepRelCT cfg prof img baseAddr st st' ∧ P st' := by
  rw [byteStepCT_iff_byteStep1_delta] at hstep
  obtain ⟨ms', hr, hp⟩ := byteStepRel_exists hstep
  exact ⟨⟨ms', st.leak ++ byteStepDelta cfg prof img baseAddr st.ms⟩, ⟨hr, rfl⟩, hp⟩

/-- Multi-step operational constant-time trace closure (`byteStepRelCT*`). -/
inductive ByteStepsCT (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) :
    MachineStateCT cfg.bits → MachineStateCT cfg.bits → Prop where
  | refl (st : MachineStateCT cfg.bits) : ByteStepsCT cfg prof img baseAddr st st
  | step {st st₁ st₂ : MachineStateCT cfg.bits} :
      byteStepRelCT cfg prof img baseAddr st st₁ →
      ByteStepsCT cfg prof img baseAddr st₁ st₂ →
      ByteStepsCT cfg prof img baseAddr st st₂

theorem byte_eventually_ct_exists_steps {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {P : MachineStateCT cfg.bits → Prop}
    {st₀ : MachineStateCT cfg.bits}
    (hev : Eventually (byteStepCT cfg prof img baseAddr) P st₀) :
    ∃ st', ByteStepsCT cfg prof img baseAddr st₀ st' ∧ P st' := by
  induction hev with
  | done s hp => exact ⟨s, .refl s, hp⟩
  | step s _ hs _ ih =>
    obtain ⟨m, hr, hmid⟩ := byteStepRelCT_exists hs
    obtain ⟨st', hsteps, hp⟩ := ih m hmid
    exact ⟨st', .step hr hsteps, hp⟩

private theorem byteStepDelta_of_outside {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ms : MachineState cfg.bits}
    (hout : ¬ pcInImage baseAddr img.size ms.pc) :
    byteStepDelta cfg prof img baseAddr ms = [] := by
  unfold byteStepDelta
  simp only [hout, ↓reduceIte]

theorem byteStepRelCT_stutter_of_outside {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64}
    (hout : ¬ pcInImage baseAddr img.size ra) :
    ∀ st st', st.ms.pc = ra → (byteStepRelCT cfg prof img baseAddr st st' ↔ st' = st) := by
  intro st st' hpc
  unfold byteStepRelCT
  rw [byteStepRel_stutter_of_outside hout st.ms st'.ms hpc,
    byteStepDelta_of_outside (hpc ▸ hout), List.append_nil]
  cases st; cases st'; simp

private theorem byteStepsCT_stutter_of_pc_eq {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64}
    (hout : ¬ pcInImage baseAddr img.size ra)
    {st st' : MachineStateCT cfg.bits}
    (hsteps : ByteStepsCT cfg prof img baseAddr st st') (hpc : st.ms.pc = ra) : st' = st := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih =>
    obtain rfl := (byteStepRelCT_stutter_of_outside hout _ _ hpc).mp hs
    exact ih hpc

/-- **Operational Constant-Time Soundness at Return Address (`byte_eventually_ct_sound_at_ra`,
`<= std3`):**
every concrete operational `ByteStepsCT` execution reaching out-of-image return address `ra`
satisfies every proved omnisemantic constant-time postcondition `P` (including exact leakage trace
equality). -/
theorem byte_eventually_ct_sound_at_ra {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ra : Int64}
    (hout : ¬ pcInImage baseAddr img.size ra)
    {P : MachineStateCT cfg.bits → Prop} {st₀ st' : MachineStateCT cfg.bits}
    (hev : Eventually (byteStepCT cfg prof img baseAddr) (fun st => st.ms.pc = ra ∧ P st) st₀)
    (hsteps : ByteStepsCT cfg prof img baseAddr st₀ st') (hpc : st'.ms.pc = ra) : P st' := by
  induction hev with
  | done s hp =>
    rw [byteStepsCT_stutter_of_pc_eq hout hsteps hp.1]
    exact hp.2
  | step _ _ hs _ ih =>
    cases hsteps with
    | refl =>
      have hstut : byteStepRelCT cfg prof img baseAddr st' st' :=
        (byteStepRelCT_stutter_of_outside hout st' st' hpc).mpr rfl
      exact ih st' (byteStepRelCT_sound hs hstut) (.refl st')
    | step hsr hrest =>
      exact ih _ (byteStepRelCT_sound hs hsr) hrest

/-! ## 6. Byte-Level Single-Copy Constant Time & Operational Noninterference -/

/-- Explicit-predictor byte-level constant-time contract (`ct.pdf` §§1.2, 3.1). -/
def ByteHasPubLeak {Pub Sec : Type} (cfg : Config) (prof : CtProfile)
    (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop)
    (pubLeak : Pub → LeakTrace cfg.bits) : Prop :=
  ∀ (pub : Pub) (sec : Sec) (k₀ : LeakTrace cfg.bits), valid pub sec →
    Eventually (byteStepCT cfg prof img baseAddr)
      (fun st' => funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)
      ⟨mkInit pub sec, k₀⟩

/-- Existential byte-level single-copy constant-time contract. -/
def ByteIsConstantTime {Pub Sec : Type} (cfg : Config) (prof : CtProfile)
    (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop) : Prop :=
  ∃ pubLeak : Pub → LeakTrace cfg.bits,
    ByteHasPubLeak cfg prof img baseAddr mkInit valid funcPost pubLeak

theorem ByteHasPubLeak.of_nil {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    {pubLeak : Pub → LeakTrace cfg.bits}
    (h : ∀ pub sec, valid pub sec →
      Eventually (byteStepCT cfg prof img baseAddr)
        (fun st' => funcPost pub sec st'.ms ∧ st'.leak = pubLeak pub)
        ⟨mkInit pub sec, []⟩) :
    ByteHasPubLeak cfg prof img baseAddr mkInit valid funcPost pubLeak := by
  intro pub sec k₀ hv
  have hshift := (eventually_byteStepCT_shift_trace cfg prof img baseAddr (mkInit pub sec) k₀ []
    (fun st' => funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)).mpr
  rw [List.append_nil] at hshift
  refine hshift (eventually_weaken _ _ _ _ ?_ (h pub sec hv))
  intro st' ⟨hf, hl⟩
  exact ⟨hf, congrArg (k₀ ++ ·) hl⟩

/-- **Byte-Level Two-Run Noninterference (`ByteIsConstantTime.noninterference`, `<= std3`).** -/
theorem ByteIsConstantTime.noninterference {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTime cfg prof img baseAddr mkInit valid funcPost)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (k₀ : LeakTrace cfg.bits := []) :
    ∃ L : LeakTrace cfg.bits,
      Eventually (byteStepCT cfg prof img baseAddr)
        (fun st' => funcPost pub sec₁ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₁, k₀⟩ ∧
      Eventually (byteStepCT cfg prof img baseAddr)
        (fun st' => funcPost pub sec₂ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₂, k₀⟩ := by
  obtain ⟨pubLeak, hpub⟩ := hct
  exact ⟨pubLeak pub, hpub pub sec₁ k₀ hv₁, hpub pub sec₂ k₀ hv₂⟩

/-- **Operational Two-Trace Noninterference at Return Address
(`ByteIsConstantTime.noninterference_operational`, `<= std3`):**
for any two concrete operational `ByteStepsCT` executions reaching out-of-image `ra` from secrets
`sec₁, sec₂` under the same `pub`, both executions satisfy their functional postconditions AND
emit the **exact same final leakage trace** (`st₁'.leak = st₂'.leak`). -/
theorem ByteIsConstantTime.noninterference_operational {Pub Sec : Type} {cfg : Config}
    {prof : CtProfile} {img : ByteArray} {baseAddr : BitVec cfg.bits} {ra : Int64}
    (hout : ¬ pcInImage baseAddr img.size ra)
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTime cfg prof img baseAddr mkInit valid
      (fun pub sec ms => ms.pc = ra ∧ funcPost pub sec ms))
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    {k₀ : LeakTrace cfg.bits} {st₁' st₂' : MachineStateCT cfg.bits}
    (hsteps₁ : ByteStepsCT cfg prof img baseAddr ⟨mkInit pub sec₁, k₀⟩ st₁')
    (hsteps₂ : ByteStepsCT cfg prof img baseAddr ⟨mkInit pub sec₂, k₀⟩ st₂')
    (hpc₁ : st₁'.ms.pc = ra) (hpc₂ : st₂'.ms.pc = ra) :
    st₁'.leak = st₂'.leak ∧ funcPost pub sec₁ st₁'.ms ∧ funcPost pub sec₂ st₂'.ms := by
  obtain ⟨L, hev₁, hev₂⟩ := hct.noninterference hv₁ hv₂ k₀
  have h1 := byte_eventually_ct_sound_at_ra
    (P := fun st => funcPost pub sec₁ st.ms ∧ st.leak = k₀ ++ L) hout
    (eventually_weaken _ _ _ _ (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) hev₁) hsteps₁ hpc₁
  have h2 := byte_eventually_ct_sound_at_ra
    (P := fun st => funcPost pub sec₂ st.ms ∧ st.leak = k₀ ++ L) hout
    (eventually_weaken _ _ _ _ (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) hev₂) hsteps₂ hpc₂
  exact ⟨h1.2.trans h2.2.symm, h1.1, h2.1⟩

theorem ByteIsConstantTime.to_functional {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTime cfg prof img baseAddr mkInit valid funcPost)
    {pub : Pub} {sec : Sec} (hv : valid pub sec) :
    Eventually (byteStep1 cfg img baseAddr) (funcPost pub sec) (mkInit pub sec) := by
  obtain ⟨pubLeak, hpub⟩ := hct
  rw [← eventually_byteStepCT_erasure_iff cfg prof img baseAddr (mkInit pub sec) []]
  exact eventually_weaken _ _ _ _ (fun _ h => h.1) (hpub pub sec [] hv)

theorem ByteIsConstantTime.of_noZkt {Pub Sec : Type} {cfg : Config}
    {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTime cfg .noZkt img baseAddr mkInit valid funcPost) :
    ByteIsConstantTime cfg .zkt img baseAddr mkInit valid funcPost := by
  obtain ⟨pubLeak, hpub⟩ := hct
  refine ⟨fun pub => LeakTrace.projectToZkt (pubLeak pub),
    ByteHasPubLeak.of_nil fun pub sec hv => ?_⟩
  have hproj := eventually_byteStepCT_mono_profile cfg img baseAddr
    (mkInit pub sec) [] _ (hpub pub sec [] hv)
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨kNo, hkproj, hfp, hkNo⟩
  rw [List.nil_append] at hkNo
  exact ⟨hfp, hkproj.symm.trans (congrArg LeakTrace.projectToZkt hkNo)⟩

theorem ByteIsConstantTime.mono_config {Pub Sec : Type} {cfg₁ cfg₂ : Config}
    (hsub : cfg₁.SubConfig cfg₂) {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg₁.bits}
    {mkInit : Pub → Sec → MachineState cfg₁.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg₁.bits → Prop}
    (hct : ByteIsConstantTime cfg₁ prof img baseAddr mkInit valid funcPost) :
    ByteIsConstantTime cfg₂ prof img (hsub.bits_eq ▸ baseAddr)
      (hsub.bits_eq ▸ mkInit) valid (hsub.bits_eq ▸ funcPost) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂⟩
  obtain ⟨hx, hm, hc⟩ := hsub
  dsimp only at hx hm hc
  cases hx
  obtain ⟨pubLeak, hpub⟩ := hct
  exact ⟨pubLeak, fun pub sec k₀ hv =>
    eventually_byteStepCT_mono_config (cfg₁ := ⟨x₁, m₁, c₁⟩) (cfg₂ := ⟨x₁, m₂, c₂⟩)
      ⟨rfl, hm, hc⟩ prof img baseAddr _ _ (hpub pub sec k₀ hv)⟩

/-- For any fetched `Zkt` data-independent instruction (`ins.op.isZktDataIndep = true`),
`execDecodedCT` under `.zkt` appends ONLY the instruction-fetch event `[.fetch pcWord sz]` —
zero operand, address, or control-flow data! -/
theorem execDecodedCT_zkt_of_isZktDataIndep {cfg : Config} {st : MachineStateCT cfg.bits}
    {sz : Nat} {ins : Instr} {ret : MachineStateCT cfg.bits → Prop}
    (hzkt : ins.op.isZktDataIndep = true) :
    execDecodedCT cfg .zkt st sz ins ret ↔
      (execDecoded cfg st.ms sz ins .done).All
        (fun ms' => ret ⟨ms', st.leak ++ [.fetch (st.ms.pc.toBitVec.setWidth cfg.bits) sz]⟩) := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hnil : ∀ p s, ins.op.leakEvents cfg .zkt p s = [] :=
    fun p s => ((Operation.isZktDataIndep_iff cfg ins.op p).mp hzkt).2 s
  unfold execDecodedCT
  dsimp only
  rw [hnil]

/-- Byte-level `AdmitsLeakTransform` (`ct.pdf` Def. 6.2) for profile weakening `.noZkt → .zkt`. -/
theorem byte_profile_noZkt_to_zkt_admitsLeakTransform (cfg : Config)
    (img : ByteArray) (baseAddr : BitVec cfg.bits) :
    AdmitsLeakTransform
      (fun ms Q => Eventually (byteStepCT cfg .noZkt img baseAddr)
        (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (fun ms Q => Eventually (byteStepCT cfg .zkt img baseAddr)
        (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (Eq : MachineState cfg.bits → MachineState cfg.bits → Prop) := by
  refine ⟨LeakTrace.projectToZkt, fun ms t Q hEq h => ?_⟩
  subst hEq
  have hproj := eventually_byteStepCT_mono_profile cfg img baseAddr ms []
    (fun st => Q st.ms st.leak) h
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨kNo, hkproj, hq⟩
  exact ⟨st'.ms, kNo, rfl, hq, hkproj.symm⟩

/-! ## 7. Concrete Byte-Level Evaluator for Testing -/

/-- Concrete single-step byte-level constant-time runner (for `#guard` tests). -/
def stepBCTRun (cfg : Config) (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (st : MachineStateCT cfg.bits) : Except String (MachineStateCT cfg.bits) :=
  ((stepB cfg img baseAddr st.ms .done).run 0).map (fun ms' =>
    ⟨ms', st.leak ++ byteStepDelta cfg prof img baseAddr st.ms⟩)

/-- Concrete multi-step byte-level constant-time evaluator (bounded by `fuel`). -/
def evalBCT (cfg : Config) (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (fuel : Nat) (st : MachineStateCT cfg.bits) (done : MachineStateCT cfg.bits → Bool) :
    Except String (MachineStateCT cfg.bits) :=
  match fuel with
  | 0 => if done st then .ok st else .error "evalBCT: out of fuel"
  | fuel + 1 =>
    if done st then .ok st
    else do
      let st' ← stepBCTRun cfg prof img baseAddr st
      evalBCT cfg prof img baseAddr fuel st' done

/-! ## 8. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Kraken.RISCV.byteStepCT_erasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.byteStepCT_erasure_iff

/-- info: 'Kraken.RISCV.eventually_byteStepCT_erasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.eventually_byteStepCT_erasure_iff

/-- info: 'Kraken.RISCV.byteStepCT_shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.byteStepCT_shift_trace

/-- info: 'Kraken.RISCV.eventually_byteStepCT_shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.eventually_byteStepCT_shift_trace

/-- info: 'Kraken.RISCV.byteStepCT_frame_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.byteStepCT_frame_mem

/-- info: 'Kraken.RISCV.byteStepCT_of_fetch32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.byteStepCT_of_fetch32

/-- info: 'Kraken.RISCV.byteStepCT_of_fetch16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.byteStepCT_of_fetch16

/-- info: 'Kraken.RISCV.byteStepCT_mono_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.byteStepCT_mono_profile

/-- info: 'Kraken.RISCV.byteStepCT_mono_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.byteStepCT_mono_config

/-- info: 'Kraken.RISCV.byte_eventually_ct_sound_at_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.byte_eventually_ct_sound_at_ra

/-- info: 'Kraken.RISCV.ByteIsConstantTime.noninterference_operational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.ByteIsConstantTime.noninterference_operational

end Kraken.RISCV
