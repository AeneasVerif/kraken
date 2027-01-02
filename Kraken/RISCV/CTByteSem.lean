module

public import Kraken.RISCV.CT
public import Kraken.RISCV.ByteSem

/-!
# Harvard Byte-Level Constant-Time Semantics for RISC-V (`Kraken.RISCV.CTByteSem`)

Constant-time instrumentation of the host-free Harvard byte-fetching RISC-V semantics
(`Kraken.RISCV.ByteSem`) inside `namespace Kraken.RISCV.CT`, aligned with official RISC-V `Zkt`
and Conoly, Erbsen, Chlipala (PLDI 2025, `ct.pdf`, arXiv:2504.15550):
- Single source of truth: reuses `ByteSem.fetchDecode`, `ByteSem.byteStep1`,
  `ByteSem.byteStep1_of_fetch32`/`16`, `ByteSem.fetchDecode_of_fetch32`/`16`,
  `ByteSem.fetchDecode_subConfig_of_byteStep1`, and `CT.effects_all_mono` with zero duplication.
- Defines `byteStepCT` directly via `byteStep1` and deterministic `byteStepDelta`.
- Supports the full 3-bit hardware capability lattice `CtProfile` (`CtProfile.Refines`,
  `byteStepCT_project_profile`, `ByteIsConstantTimeAt.of_refines`,
  `byte_profile_refines_admitsLeakTransform`, covering `serialShiftEarlyOutMul → zkt → bao1x`).
- Exports exact trace-erasure equivalence (`byteStepCT_erasure_iff`,
  `eventually_byteStepCT_erasure_iff`), trace-prefix shift invariance (`byteStepCT_shift_trace`,
  `eventually_byteStepCT_shift_trace`), 1-step & multi-step disjoint-memory framing
  (`byteStepCT_frame_mem`, `eventually_byteStepCT_frame_mem`, `ByteIsConstantTimeAt.frame_mem`),
  symbolic 1-step fetch rules (`byteStepCT_of_fetch32`, `byteStepCT_of_fetch16`), configuration
  monotonicity (`byteStepCT_mono_config`, `eventually_byteStepCT_mono_config`), operational
  determinism & reachability (`byteStepRel_det`, `byteStepRelCT_det`, `ByteStepsCT`,
  `byte_eventually_ct_sound_at_ra`), stepwise lockstep trace splitting (`byteStepDelta_split_inj`,
  `ByteStepsCTN`, `byteStepsCTN_lockstep_deltas`, `byteStepsCT_lockstep_deltas`), absorbing-exit
  single-copy constant time (`ByteHasPubLeakAt`, `ByteIsConstantTimeAt`,
  `ByteIsConstantTimeAt.noninterference_operational_total`), and sound concrete evaluation
  (`stepBCTRun`, `stepBCTRun_sound`, `evalBCT`), all strictly `<= std3`.
-/

set_option autoImplicit false

public section

namespace Kraken.RISCV.CT

/-! ## 1. Byte-Level Single-Step Leakage & `byteStepCT` -/

/-- Execute a decoded instruction of byte length `sz` (`2` or `4`) under `cfg` and timing profile
`prof`, emitting `.fetch pcWord sz` followed by `Operation.leakEvents`. -/
@[expose] def execDecodedCT (cfg : Config) (prof : CtProfile) (st : MachineStateCT cfg.bits)
    (sz : Nat) (ins : Instr) (ret : MachineStateCT cfg.bits → Prop) : Prop :=
  letI : Kraken.Labels := ⟨fun _ => none⟩
  let pcWord : BitVec cfg.bits := st.ms.pc.toBitVec.setWidth cfg.bits
  let nextPc : Int64 :=
    Int64.ofBitVec ((pcWord + BitVec.ofNat cfg.bits sz).zeroExtend 64)
  let p : Std.Rco Int64 := ⟨st.ms.pc, nextPc⟩
  let Δ : LeakTrace cfg.bits :=
    .fetch pcWord sz :: ins.op.leakEvents cfg prof p st.ms.data
  (execDecoded cfg st.ms sz ins .done).All (fun ms' => ret ⟨ms', st.leak ++ Δ⟩)

/-- Pure deterministic leakage delta emitted by a single byte-level fetch/decode/execute step at
`ms`, defined via `ByteSem.fetchDecode`.
- Outside `img` (where `byteStep1` stutters) or on fetch/decode failure (`fetchDecode = none`,
  where `byteStep1` is `False`), returns `[]`.
- **Post-decode trapping steps:** if `fetchDecode` succeeds (`some (sz, ins)`) but execution of
  `ins` traps (e.g., `ECALL`/`EBREAK`, disabled extension, out-of-range shift, misaligned/unmapped
  memory access, or misaligned branch/jump target), `byteStepDelta` still computes
  `.fetch pcWord sz :: ins.op.leakEvents ...`; this delta is never committed to any valid
  execution because `byteStep1`, `byteStepCT`, and `byteStepRelCT` are all `False` on any trapping
  step. -/
@[expose] def byteStepDelta (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) : LeakTrace cfg.bits :=
  match fetchDecode cfg img baseAddr ms.pc with
  | none => []
  | some (sz, ins) =>
    letI : Kraken.Labels := ⟨fun _ => none⟩
    let pcWord : BitVec cfg.bits := ms.pc.toBitVec.setWidth cfg.bits
    let nextPc : Int64 :=
      Int64.ofBitVec ((pcWord + BitVec.ofNat cfg.bits sz).zeroExtend 64)
    .fetch pcWord sz :: ins.op.leakEvents cfg prof ⟨ms.pc, nextPc⟩ ms.data

/-- Omnisemantic weakest-precondition byte-level constant-time step relation, defined cleanly via
`byteStep1` and `byteStepDelta` (single source of truth matching `stepCT`). -/
@[expose] def byteStepCT (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (st : MachineStateCT cfg.bits)
    (post : MachineStateCT cfg.bits → Prop) : Prop :=
  byteStep1 cfg img baseAddr st.ms
    (fun ms' => post ⟨ms', st.leak ++ byteStepDelta cfg prof img baseAddr st.ms⟩)

/-- Exact factorization of `byteStepCT` into `byteStep1` plus deterministic `byteStepDelta`. -/
theorem byteStepCT_iff_byteStep1_delta (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (st : MachineStateCT cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    byteStepCT cfg prof img baseAddr st Q ↔
      byteStep1 cfg img baseAddr st.ms
        (fun ms' => Q ⟨ms', st.leak ++ byteStepDelta cfg prof img baseAddr st.ms⟩) :=
  Iff.rfl

theorem byteStepCT_mono {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits}
    {P Q : MachineStateCT cfg.bits → Prop}
    (hPQ : ∀ st', P st' → Q st') (h : byteStepCT cfg prof img baseAddr st P) :
    byteStepCT cfg prof img baseAddr st Q :=
  effects_all_mono (fun _ hp => hPQ _ hp) _ h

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

/-! ## 2. Trace Erasure & Prefix Shift Invariance -/

/-- **One-Step Byte-Level Trace Erasure (`byteStepCT_erasure_iff`, `<= std3`):**
erasing the leakage trace from `byteStepCT` is logically equivalent to `Kraken.RISCV.byteStep1`. -/
theorem byteStepCT_erasure_iff (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    byteStepCT cfg prof img baseAddr ⟨ms, k⟩ (fun st' => P st'.ms) ↔
      byteStep1 cfg img baseAddr ms P :=
  Iff.rfl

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
        (fun st' : MachineStateCT cfg.bits => mid_p st'.ms) hstep ?_
      intro st' hmid
      exact ih st'.ms hmid st'.leak

/-- **One-Step Byte-Level Trace-Prefix Shift Invariance (`byteStepCT_shift_trace`, `<= std3`).** -/
theorem byteStepCT_shift_trace (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) (k₀ k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    byteStepCT cfg prof img baseAddr ⟨ms, k₀ ++ k⟩ Q ↔
      byteStepCT cfg prof img baseAddr ⟨ms, k⟩ (fun st' => Q ⟨st'.ms, k₀ ++ st'.leak⟩) := by
  unfold byteStepCT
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
        (fun st' : MachineStateCT cfg.bits => mid_p ⟨st'.ms, k₀ ++ st'.leak⟩)
        ((byteStepCT_shift_trace cfg prof img baseAddr ms k₀ k mid_p).mp hstep) ?_
      intro st' hmid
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

/-- Symbolic 1-step fetch/decode/leakage lemma for 32-bit instructions: reduces `byteStepCT`
directly to `execDecodedCT` (emitting `.fetch pcWord 4 :: ins.op.leakEvents ...`), reusing
`ByteSem.fetchDecode_of_fetch32` and `ByteSem.byteStep1_of_fetch32`. -/
theorem byteStepCT_of_fetch32 {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits} {ins : Instr}
    {Q : MachineStateCT cfg.bits → Prop}
    (hin : pcInImage baseAddr img.size st.ms.pc)
    (hal : st.ms.pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : st.ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32 cfg.xlen (readU32LE img (st.ms.pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hexec : execDecodedCT cfg prof st 4 ins Q) :
    byteStepCT cfg prof img baseAddr st Q := by
  unfold byteStepCT byteStepDelta
  rw [fetchDecode_of_fetch32 hin hal h4 hdec]
  exact byteStep1_of_fetch32 hin hal h4 hdec hexec

/-- Symbolic 1-step fetch/decode/leakage lemma for 16-bit compressed instructions: reduces
`byteStepCT` directly to `execDecodedCT` (emitting `.fetch pcWord 2 :: ins.op.leakEvents ...`),
reusing `ByteSem.fetchDecode_of_fetch16` and `ByteSem.byteStep1_of_fetch16`. -/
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
  unfold byteStepCT byteStepDelta
  rw [fetchDecode_of_fetch16 hC hin hal h2 hdec]
  exact byteStep1_of_fetch16 hC hin hal h2 hdec hexec

/-- Multi-step symbolic 32-bit fetch/decode/leakage stepping helper for
`Eventually (byteStepCT ...)`. -/
theorem byteStepCT_fetch32_step {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {d : MachineData cfg.bits} {pc : Int64}
    {tr : LeakTrace cfg.bits} {ins : Instr} {post : MachineStateCT cfg.bits → Prop}
    (hin : pcInImage baseAddr img.size pc)
    (hal : pc.toUInt64.toNat % cfg.ialign = 0)
    (h4 : pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size)
    (hdec : decode32 cfg.xlen (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hcont : execDecodedCT cfg prof ⟨⟨d, pc⟩, tr⟩ 4 ins
      (Eventually (byteStepCT cfg prof img baseAddr) post)) :
    Eventually (byteStepCT cfg prof img baseAddr) post ⟨⟨d, pc⟩, tr⟩ :=
  Eventually.step _ _ (byteStepCT_of_fetch32 hin hal h4 hdec hcont) (fun _ h => h)

/-- Multi-step symbolic 16-bit compressed fetch/decode/leakage stepping helper for
`Eventually (byteStepCT ...)`. -/
theorem byteStepCT_fetch16_step {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {d : MachineData cfg.bits} {pc : Int64}
    {tr : LeakTrace cfg.bits} {ins : Instr} {post : MachineStateCT cfg.bits → Prop}
    (hC : cfg.hasC = true)
    (hin : pcInImage baseAddr img.size pc)
    (hal : pc.toUInt64.toNat % cfg.ialign = 0)
    (h2 : pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size)
    (hdec : decode16 cfg.xlen (readU16LE img (pc.toUInt64.toNat - baseAddr.toNat)) = some ins)
    (hcont : execDecodedCT cfg prof ⟨⟨d, pc⟩, tr⟩ 2 ins
      (Eventually (byteStepCT cfg prof img baseAddr) post)) :
    Eventually (byteStepCT cfg prof img baseAddr) post ⟨⟨d, pc⟩, tr⟩ :=
  Eventually.step _ _ (byteStepCT_of_fetch16 hC hin hal h2 hdec hcont) (fun _ h => h)

/-! ## 4. Disjoint-Memory Framing, Profile Projection (`CtProfile.Refines`), and Config Monotonicity -/

/-- `byteStepDelta` is completely independent of data memory contents (`dmem`), because
instruction fetch reads `img` and `Operation.leakEvents` reads only `regs`. -/
theorem byteStepDelta_dmem_indep (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (regs : RegFile cfg.bits) (m₁ m₂ : Mem cfg.bits)
    (csrs : CsrFile cfg.bits) (pc : Int64) :
    byteStepDelta cfg prof img baseAddr ⟨⟨regs, m₁, csrs⟩, pc⟩ =
      byteStepDelta cfg prof img baseAddr ⟨⟨regs, m₂, csrs⟩, pc⟩ := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold byteStepDelta
  cases fetchDecode cfg img baseAddr pc with
  | none => rfl
  | some p => exact congrArg _ (Operation.leakEvents_dmem_indep cfg prof p.2.op _ regs m₁ m₂ csrs)

/-- **One-Step Disjoint-Memory Locality & Leakage Invariance (`byteStepCT_frame_mem`, `<= std3`):**
any safe `byteStepCT` execution on data memory `st.ms.data.dmem` remains safe when framed with any
disjoint heap `h` (`st.ms.data.dmem.inter h = ∅`), leaving `h` untouched and emitting the **exact
same** leakage trace. -/
theorem byteStepCT_frame_mem {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits} {h : Mem cfg.bits}
    {Q : MachineStateCT cfg.bits → Prop}
    (hdisj : st.ms.data.dmem.inter h = ∅)
    (hstep : byteStepCT cfg prof img baseAddr st Q) :
    byteStepCT cfg prof img baseAddr
      ⟨⟨{ st.ms.data with dmem := st.ms.data.dmem.union h }, st.ms.pc⟩, st.leak⟩
      (fun st' => ∃ d', st'.ms.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
        Q ⟨⟨{ st'.ms.data with dmem := d' }, st'.ms.pc⟩, st'.leak⟩) := by
  unfold byteStepCT at hstep ⊢
  rw [byteStepDelta_dmem_indep cfg prof img baseAddr st.ms.data.regs
    (st.ms.data.dmem.union h) st.ms.data.dmem st.ms.data.csrs st.ms.pc]
  exact byteStep1_frame_mem hdisj hstep

/-- **Multi-Step Disjoint-Memory Framing (`eventually_byteStepCT_frame_mem`, `<= std3`):**
lifts 1-step `byteStepCT_frame_mem` across an entire `Eventually` derivation, preserving the
disjoint framed heap `h` unmodified and emitting the **exact same** leakage trace. -/
theorem eventually_byteStepCT_frame_mem {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits} {h : Mem cfg.bits}
    {Q : MachineStateCT cfg.bits → Prop}
    (hdisj : st.ms.data.dmem.inter h = ∅)
    (hev : Eventually (byteStepCT cfg prof img baseAddr) Q st) :
    Eventually (byteStepCT cfg prof img baseAddr)
      (fun st' => ∃ d', st'.ms.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
        Q ⟨⟨{ st'.ms.data with dmem := d' }, st'.ms.pc⟩, st'.leak⟩)
      ⟨⟨{ st.ms.data with dmem := st.ms.data.dmem.union h }, st.ms.pc⟩, st.leak⟩ := by
  induction hev with
  | done s hq =>
    exact Eventually.done _ ⟨s.ms.data.dmem, rfl, hdisj, hq⟩
  | step s mid_p hstep _ ih =>
    refine Eventually.step _
      (fun st' => ∃ d', st'.ms.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
        mid_p ⟨⟨{ st'.ms.data with dmem := d' }, st'.ms.pc⟩, st'.leak⟩)
      (byteStepCT_frame_mem hdisj hstep) ?_
    rintro st' ⟨d', hdmem', hdisj', hmid⟩
    rcases st' with ⟨⟨⟨regs', dm', csrs'⟩, pc'⟩, leak'⟩
    dsimp only at hdmem' hmid ⊢
    subst hdmem'
    exact ih ⟨⟨⟨regs', d', csrs'⟩, pc'⟩, leak'⟩ hmid hdisj'

/-- General byte-level leakage-delta projection across ANY capability refinement `p₁.Refines p₂`
(e.g., `serialShiftEarlyOutMul → zkt` and `zkt → bao1x`). -/
theorem byteStepDelta_project (cfg : Config) {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (img : ByteArray) (baseAddr : BitVec cfg.bits) (ms : MachineState cfg.bits) :
    LeakTrace.project p₂ (byteStepDelta cfg p₁ img baseAddr ms) =
      byteStepDelta cfg p₂ img baseAddr ms := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold byteStepDelta
  cases fetchDecode cfg img baseAddr ms.pc with
  | none => rfl
  | some p =>
    rcases p with ⟨sz, ins⟩
    unfold LeakTrace.project
    have he : (LeakEvent.fetch (ms.pc.toBitVec.setWidth cfg.bits) sz :
        LeakEvent cfg.bits).emittedUnder p₂ = true := rfl
    dsimp only
    rw [List.filter_cons, he]
    simp only [↓reduceIte]
    exact congrArg _ (Operation.leakEvents_project cfg href ins.op _ ms.data)

/-- **One-Step Byte-Level Profile Projection (`byteStepCT_project_profile`, `<= std3`):**
for ANY profile refinement `p₁.Refines p₂` (including `serialShiftEarlyOutMul → zkt` and
`zkt → bao1x`), every `p₁` byte-level step projects onto a `p₂` step via `LeakTrace.project p₂`. -/
theorem byteStepCT_project_profile (cfg : Config) {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : byteStepCT cfg p₁ img baseAddr ⟨ms, k⟩ Q) :
    byteStepCT cfg p₂ img baseAddr ⟨ms, LeakTrace.project p₂ k⟩
      (fun st' => ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ Q ⟨st'.ms, k₁⟩) := by
  refine effects_all_mono (fun _ hq => ?_) _ h
  refine ⟨k ++ byteStepDelta cfg p₁ img baseAddr ms, ?_, hq⟩
  rw [LeakTrace.project_append, byteStepDelta_project cfg href]

/-- **Multi-Step Byte-Level Profile Projection
(`eventually_byteStepCT_project_profile`, `<= std3`).** -/
theorem eventually_byteStepCT_project_profile (cfg : Config) {p₁ p₂ : CtProfile}
    (href : p₁.Refines p₂) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : Eventually (byteStepCT cfg p₁ img baseAddr) Q ⟨ms, k⟩) :
    Eventually (byteStepCT cfg p₂ img baseAddr)
      (fun st' => ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ Q ⟨st'.ms, k₁⟩)
      ⟨ms, LeakTrace.project p₂ k⟩ := by
  generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at h
  induction h generalizing ms k with
  | done st hq =>
    cases hst
    exact Eventually.done (⟨ms, LeakTrace.project p₂ k⟩ : MachineStateCT cfg.bits) ⟨k, rfl, hq⟩
  | step st mid_p hstep _ ih =>
    cases hst
    refine Eventually.step (⟨ms, LeakTrace.project p₂ k⟩ : MachineStateCT cfg.bits)
      (fun st' : MachineStateCT cfg.bits =>
        ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ mid_p ⟨st'.ms, k₁⟩)
      (byteStepCT_project_profile cfg href img baseAddr ms k mid_p hstep) ?_
    rintro st' ⟨k₁, hproj, hmid⟩
    rcases st' with ⟨ms', leak'⟩
    dsimp only at hproj
    subst hproj
    exact ih ⟨ms', k₁⟩ hmid ms' k₁ rfl

private theorem byteStepDelta_eq_of_subConfig_safe {cfg₁ cfg₂ : Config}
    (hsub : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg₁.bits)
    (ms : MachineState cfg₁.bits) {P : MachineState cfg₁.bits → Prop}
    (hsafe : byteStep1 cfg₁ img baseAddr ms P) :
    hsub.bits_eq ▸ byteStepDelta cfg₁ prof img baseAddr ms =
      byteStepDelta cfg₂ prof img (hsub.bits_eq ▸ baseAddr) (hsub.bits_eq ▸ ms) := by
  have hsubCopy := hsub
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hsub with ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx; cases hx
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold byteStepDelta
  dsimp only [Config.SubConfig.bits_eq] at hsubCopy ⊢
  let cfg₁ : Config := ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  let cfg₂ : Config := ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  change cfg₁.SubConfig cfg₂ at hsubCopy
  change byteStep1 cfg₁ img baseAddr ms P at hsafe
  cases hfd₁ : fetchDecode cfg₁ img baseAddr ms.pc with
  | none =>
    rw [← fetchDecode_subConfig_of_byteStep1 hsubCopy img baseAddr ms hsafe, hfd₁]
  | some p =>
    rcases p with ⟨sz, ins⟩
    rw [← fetchDecode_subConfig_of_byteStep1 hsubCopy img baseAddr ms hsafe, hfd₁]
    have hmret : ins.op = .MRET → cfg₁.priv = .M := fun hmr => by
      have hin : pcInImage baseAddr img.size ms.pc := by
        by_cases h : pcInImage baseAddr img.size ms.pc
        · exact h
        · rw [fetchDecode_of_outside h] at hfd₁; cases hfd₁
      obtain ⟨st', hr, _⟩ := byteStepRel_exists hsafe
      obtain ⟨_, ins', hfd', _, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
      rw [hfd₁] at hfd'; injection hfd' with hp; injection hp with _ hins; subst hins
      rcases ins with ⟨op⟩; dsimp only at hmr; subst hmr
      unfold execDecoded Instr.interp Operation.interp at hexec
      cases hpriv : cfg₁.priv
      · rw [hpriv] at hexec; exact hexec.elim
      · rfl
    exact congrArg _ (Operation.leakEvents_mono_config hsubCopy prof ins.op _ ms.data hmret)

/-- **One-Step Byte-Level Config Monotonicity (`byteStepCT_mono_config`, `<= std3`).** -/
theorem byteStepCT_mono_config {cfg₁ cfg₂ : Config} (hsub : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg₁.bits)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (hstep : byteStepCT cfg₁ prof img baseAddr st Q) :
    byteStepCT cfg₂ prof img (hsub.bits_eq ▸ baseAddr) (hsub.bits_eq ▸ st) (hsub.bits_eq ▸ Q) := by
  have hsubCopy := hsub
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hsub with ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx; cases hx
  unfold byteStepCT at hstep ⊢
  dsimp only [Config.SubConfig.bits_eq] at hsubCopy ⊢
  have hdel := byteStepDelta_eq_of_subConfig_safe hsubCopy prof img baseAddr st.ms hstep
  dsimp only [Config.SubConfig.bits_eq] at hdel
  rw [← hdel]
  exact byteStep1_mono_config hsubCopy hstep

/-- **Multi-Step Byte-Level Config Monotonicity
(`eventually_byteStepCT_mono_config`, `<= std3`).** -/
theorem eventually_byteStepCT_mono_config {cfg₁ cfg₂ : Config} (hsub : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (img : ByteArray) (baseAddr : BitVec cfg₁.bits)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (h : Eventually (byteStepCT cfg₁ prof img baseAddr) Q st) :
    Eventually (byteStepCT cfg₂ prof img (hsub.bits_eq ▸ baseAddr))
      (hsub.bits_eq ▸ Q) (hsub.bits_eq ▸ st) := by
  have hsubCopy := hsub
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hsub with ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx; cases hx
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    refine .step s mid_p ?_ ih
    exact byteStepCT_mono_config hsubCopy prof img baseAddr s mid_p hstep

/-! ## 5. Operational Determinism, Reachability, Soundness & Lockstep Trace Splitting -/

/-- For any deterministic `Effects` tree, operational reachability `effectsReach` coincides
exactly with pure `effectsEval?` (zero `Std.Format.be` partial dependency). -/
theorem effectsReach_iff_eval_of_deterministic {w : Nat} (eff : Effects w)
    (hdet : eff.deterministic = true) (st' : MachineState w) :
    effectsReach st' eff ↔ effectsEval? eff = some st' := by
  induction eff with
  | done a =>
    constructor
    · intro heq; subst heq; rfl
    · intro hr; injection hr with ha; exact ha.symm
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ =>
    exact ⟨fun hf => hf.elim, fun hr => nomatch hr⟩
  | undefined _ _ => cases hdet
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hdet

/-- For any deterministic `Effects` tree, operational reachability `effectsReach` coincides
exactly with `Effects.run`. -/
theorem effectsReach_iff_run_of_deterministic {w : Nat} (eff : Effects w)
    (hdet : eff.deterministic = true) (h : UInt64) (st' : MachineState w) :
    effectsReach st' eff ↔ eff.run h = .ok st' :=
  (effectsReach_iff_eval_of_deterministic eff hdet st').trans
    (effectsEval?_iff_run_of_deterministic eff hdet h st')

private theorem execDecoded_deterministic (cfg : Config) (st : MachineState cfg.bits)
    (sz : Nat) (ins : Instr) :
    (execDecoded cfg st sz ins .done).deterministic = true := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  unfold execDecoded
  refine Instr.interp_deterministic cfg ins st.data _ (fun _ => rfl) (fun tgt _ => ?_)
  dsimp only
  split <;> rfl

/-- Every byte-fetching RISC-V step `stepB` is 100% deterministic (never uses `Effects.undefined`). -/
theorem stepB_deterministic (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (st : MachineState cfg.bits) :
    (stepB cfg img baseAddr st .done).deterministic = true := by
  unfold stepB
  dsimp only
  split
  · split
    · split
      · split
        · split
          · split
            · rfl
            · exact execDecoded_deterministic cfg st 4 _
          · rfl
        · split
          · cases decode16 cfg.xlen
                (readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rfl
            | some ins => exact execDecoded_deterministic cfg st 2 ins
          · rfl
      · rfl
    · rfl
  · rfl

/-- **Determinism of `byteStepRel` (`byteStepRel_det`, `<= std3`).** -/
theorem byteStepRel_det {cfg : Config} {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st st₁ st₂ : MachineState cfg.bits}
    (h₁ : byteStepRel cfg img baseAddr st st₁)
    (h₂ : byteStepRel cfg img baseAddr st st₂) :
    st₁ = st₂ := by
  have hdet := stepB_deterministic cfg img baseAddr st
  rw [byteStepRel, effectsReach_iff_eval_of_deterministic _ hdet] at h₁ h₂
  rw [h₁] at h₂
  injection h₂

/-- Operational single-step constant-time transition relation dual to `byteStepCT`. -/
@[expose] def byteStepRelCT (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (st st' : MachineStateCT cfg.bits) : Prop :=
  byteStepRel cfg img baseAddr st.ms st'.ms ∧
    st'.leak = st.leak ++ byteStepDelta cfg prof img baseAddr st.ms

/-- **Determinism of `byteStepRelCT` (`byteStepRelCT_det`, `<= std3`).** -/
theorem byteStepRelCT_det {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st st₁ st₂ : MachineStateCT cfg.bits}
    (h₁ : byteStepRelCT cfg prof img baseAddr st st₁)
    (h₂ : byteStepRelCT cfg prof img baseAddr st st₂) :
    st₁ = st₂ := by
  rcases st₁ with ⟨ms₁, k₁⟩; rcases st₂ with ⟨ms₂, k₂⟩
  rcases h₁ with ⟨hr₁, hk₁⟩; rcases h₂ with ⟨hr₂, hk₂⟩
  dsimp only at hr₁ hr₂ hk₁ hk₂
  have hms := byteStepRel_det hr₁ hr₂
  rw [hms, hk₁, hk₂]

theorem byteStepRelCT_sound {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st st' : MachineStateCT cfg.bits}
    {P : MachineStateCT cfg.bits → Prop}
    (hstep : byteStepCT cfg prof img baseAddr st P)
    (hr : byteStepRelCT cfg prof img baseAddr st st') : P st' := by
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
  rw [fetchDecode_of_outside hout]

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

/-! ### 5.1 Stepwise Lockstep Splitting Lemmas (for CT-2 RTL-ISA Trace Alignment) -/

/-- Every valid in-image byte-level transition emits a single `.fetch pcWord sz` marker
(`sz ∈ {2, 4}`) followed solely by non-fetch execution events (`e.isFetch = false`). -/
theorem byteStepDelta_shape_of_inImage {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ms ms' : MachineState cfg.bits}
    (hin : pcInImage baseAddr img.size ms.pc)
    (hr : byteStepRel cfg img baseAddr ms ms') :
    ∃ sz tail, (sz = 2 ∨ sz = 4) ∧
      byteStepDelta cfg prof img baseAddr ms =
        .fetch (ms.pc.toBitVec.setWidth cfg.bits) sz :: tail ∧
      ∀ e ∈ tail, e.isFetch = false := by
  obtain ⟨sz, ins, hfd, hsz, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  letI : Kraken.Labels := ⟨fun _ => none⟩
  let pcWord : BitVec cfg.bits := ms.pc.toBitVec.setWidth cfg.bits
  let nextPc : Int64 :=
    Int64.ofBitVec ((pcWord + BitVec.ofNat cfg.bits sz).zeroExtend 64)
  refine ⟨sz, ins.op.leakEvents cfg prof ⟨ms.pc, nextPc⟩ ms.data, hsz, ?_,
    Operation.leakEvents_no_fetch cfg prof ins.op ⟨ms.pc, nextPc⟩ ms.data⟩
  unfold byteStepDelta
  rw [hfd]

private theorem no_fetch_append_inj {w : Nat} :
    ∀ {t₁ t₂ rem₁ rem₂ : LeakTrace w},
      (∀ e ∈ t₁, e.isFetch = false) →
      (∀ e ∈ t₂, e.isFetch = false) →
      (rem₁ = [] ∨ ∃ e r, rem₁ = e :: r ∧ e.isFetch = true) →
      (rem₂ = [] ∨ ∃ e r, rem₂ = e :: r ∧ e.isFetch = true) →
      t₁ ++ rem₁ = t₂ ++ rem₂ →
      t₁ = t₂ ∧ rem₁ = rem₂
  | [], [], _, _, _, _, _, _, heq => ⟨rfl, heq⟩
  | [], e₂ :: _, _, _, _, ht₂, hrem₁, _, heq => by
    dsimp only [List.nil_append, List.cons_append] at heq
    rcases hrem₁ with rfl | ⟨e, r, rfl, hf⟩
    · cases heq
    · injection heq with he _
      subst he
      have hfalse := ht₂ e List.mem_cons_self
      rw [hf] at hfalse; cases hfalse
  | e₁ :: _, [], _, _, ht₁, _, _, hrem₂, heq => by
    dsimp only [List.nil_append, List.cons_append] at heq
    rcases hrem₂ with rfl | ⟨e, r, rfl, hf⟩
    · cases heq
    · injection heq with he _
      subst he
      have hfalse := ht₁ e₁ List.mem_cons_self
      rw [hf] at hfalse; cases hfalse
  | e₁ :: t₁', e₂ :: t₂', rem₁, rem₂, ht₁, ht₂, hrem₁, hrem₂, heq => by
    dsimp only [List.cons_append] at heq
    injection heq with hhd htl
    subst hhd
    obtain ⟨ht, hr⟩ := no_fetch_append_inj
      (fun e he => ht₁ e (List.mem_cons_of_mem _ he))
      (fun e he => ht₂ e (List.mem_cons_of_mem _ he))
      hrem₁ hrem₂ htl
    exact ⟨congrArg (e₁ :: ·) ht, hr⟩

/-- **Single-Step Delta Split Injectivity (`byteStepDelta_split_inj`, `<= std3`):**
because every in-image `byteStepDelta` has a unique `.fetch` marker at its head and zero `.fetch`
markers in its tail (`Operation.leakEvents_no_fetch`), concatenating `byteStepDelta` with any
empty or `.fetch`-headed remainder trace is uniquely decomposable. -/
theorem byteStepDelta_split_inj {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits}
    {ms₁ ms₁' ms₂ ms₂' : MachineState cfg.bits} {rem₁ rem₂ : LeakTrace cfg.bits}
    (hin₁ : pcInImage baseAddr img.size ms₁.pc)
    (hr₁ : byteStepRel cfg img baseAddr ms₁ ms₁')
    (hin₂ : pcInImage baseAddr img.size ms₂.pc)
    (hr₂ : byteStepRel cfg img baseAddr ms₂ ms₂')
    (hrem₁ : rem₁ = [] ∨ ∃ e r, rem₁ = e :: r ∧ e.isFetch = true)
    (hrem₂ : rem₂ = [] ∨ ∃ e r, rem₂ = e :: r ∧ e.isFetch = true)
    (heq : byteStepDelta cfg prof img baseAddr ms₁ ++ rem₁ =
      byteStepDelta cfg prof img baseAddr ms₂ ++ rem₂) :
    byteStepDelta cfg prof img baseAddr ms₁ = byteStepDelta cfg prof img baseAddr ms₂ ∧
      rem₁ = rem₂ := by
  obtain ⟨sz₁, t₁, _, hΔ₁, ht₁⟩ := byteStepDelta_shape_of_inImage (prof := prof) hin₁ hr₁
  obtain ⟨sz₂, t₂, _, hΔ₂, ht₂⟩ := byteStepDelta_shape_of_inImage (prof := prof) hin₂ hr₂
  rw [hΔ₁, hΔ₂] at heq ⊢
  dsimp only [List.cons_append] at heq
  injection heq with hhd htl
  obtain ⟨ht, hr⟩ := no_fetch_append_inj ht₁ ht₂ hrem₁ hrem₂ htl
  exact ⟨by rw [hhd, ht], hr⟩

/-- Equal in-image `byteStepDelta`s imply equal full `Int64` PCs (since `pcInImage` bounds
`pc.toUInt64.toNat < 2 ^ cfg.bits`). -/
theorem pc_eq_of_byteStepDelta_eq {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {ms₁ ms₁' ms₂ ms₂' : MachineState cfg.bits}
    (hin₁ : pcInImage baseAddr img.size ms₁.pc)
    (hr₁ : byteStepRel cfg img baseAddr ms₁ ms₁')
    (hin₂ : pcInImage baseAddr img.size ms₂.pc)
    (hr₂ : byteStepRel cfg img baseAddr ms₂ ms₂')
    (hdelta : byteStepDelta cfg prof img baseAddr ms₁ =
      byteStepDelta cfg prof img baseAddr ms₂) :
    ms₁.pc = ms₂.pc := by
  obtain ⟨sz₁, t₁, _, hΔ₁, _⟩ := byteStepDelta_shape_of_inImage (prof := prof) hin₁ hr₁
  obtain ⟨sz₂, t₂, _, hΔ₂, _⟩ := byteStepDelta_shape_of_inImage (prof := prof) hin₂ hr₂
  rw [hΔ₁, hΔ₂] at hdelta
  injection hdelta with hhd _
  injection hhd with hpcWord _
  have hlt₁ : ms₁.pc.toUInt64.toNat < 2 ^ cfg.bits := by
    obtain ⟨h1, _, h3⟩ := hin₁; omega
  have hlt₂ : ms₂.pc.toUInt64.toNat < 2 ^ cfg.bits := by
    obtain ⟨h1, _, h3⟩ := hin₂; omega
  have hnat := congrArg BitVec.toNat hpcWord
  have hbv : ∀ x : Int64, x.toBitVec.toNat = x.toUInt64.toNat := fun _ => rfl
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hbv, hbv,
    Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hnat
  cases hpc₁ : ms₁.pc with
  | ofUInt64 u₁ =>
    cases hpc₂ : ms₂.pc with
    | ofUInt64 u₂ =>
      cases u₁ with
      | ofBitVec b₁ =>
        cases u₂ with
        | ofBitVec b₂ =>
          rw [hpc₁, hpc₂] at hnat
          exact congrArg (Int64.ofUInt64 ∘ UInt64.ofBitVec) (BitVec.eq_of_toNat_eq hnat)

/-- Exact active (in-image, non-stuttering) `n`-step operational execution under `byteStepRelCT`.
Every step `0 ≤ i < n` executes an in-image instruction and appends a non-empty `.fetch`-headed
`byteStepDelta`. -/
inductive ByteStepsCTN (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) :
    Nat → MachineStateCT cfg.bits → MachineStateCT cfg.bits → Prop where
  | zero (st : MachineStateCT cfg.bits) : ByteStepsCTN cfg prof img baseAddr 0 st st
  | succ {n : Nat} {st st₁ st₂ : MachineStateCT cfg.bits} :
      pcInImage baseAddr img.size st.ms.pc →
      byteStepRelCT cfg prof img baseAddr st st₁ →
      ByteStepsCTN cfg prof img baseAddr n st₁ st₂ →
      ByteStepsCTN cfg prof img baseAddr (n + 1) st st₂

/-- Exact equivalence between `ByteStepsCT` (allowing trailing out-of-image stutters) and
active in-image `ByteStepsCTN` runs. -/
theorem byteStepsCT_iff_exists_ByteStepsCTN {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits} {st₀ st' : MachineStateCT cfg.bits} :
    ByteStepsCT cfg prof img baseAddr st₀ st' ↔
      ∃ n, ByteStepsCTN cfg prof img baseAddr n st₀ st' := by
  constructor
  · intro h
    induction h with
    | refl s => exact ⟨0, .zero s⟩
    | @step s s₁ s₂ hr _ ih =>
      obtain ⟨n, hn⟩ := ih
      by_cases hin : pcInImage baseAddr img.size s.ms.pc
      · exact ⟨n + 1, .succ hin hr hn⟩
      · have hEq : s₁ = s := (byteStepRelCT_stutter_of_outside hin s s₁ rfl).mp hr
        subst hEq
        exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero s => exact .refl s
    | succ _ hr _ ih => exact .step hr ih

/-- Determinism of `ByteStepsCTN` at any fixed step count `n`. -/
theorem byteStepsCTN_det {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {n : Nat} {st₀ st₁ st₂ : MachineStateCT cfg.bits}
    (h₁ : ByteStepsCTN cfg prof img baseAddr n st₀ st₁)
    (h₂ : ByteStepsCTN cfg prof img baseAddr n st₀ st₂) :
    st₁ = st₂ := by
  induction h₁ with
  | zero s => cases h₂; rfl
  | succ _ hr₁ _ ih =>
    cases h₂ with
    | succ _ hr₂ hrest₂ =>
      obtain rfl := byteStepRelCT_det hr₁ hr₂
      exact ih hrest₂

private theorem byteStepsCTN_leak_shape {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {n : Nat} {st₀ st' : MachineStateCT cfg.bits}
    (h : ByteStepsCTN cfg prof img baseAddr n st₀ st') :
    ∃ suf, st'.leak = st₀.leak ++ suf ∧
      (suf = [] ∨ ∃ e r, suf = e :: r ∧ e.isFetch = true) ∧
      (n = 0 ↔ suf = []) := by
  induction h with
  | zero s => exact ⟨[], by simp, Or.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  | @succ m s s₁ s₂ hin hr _ ih =>
    obtain ⟨suf', hleak', _, _⟩ := ih
    obtain ⟨sz, tail, _, hΔ, _⟩ := byteStepDelta_shape_of_inImage (prof := prof) hin hr.1
    refine ⟨byteStepDelta cfg prof img baseAddr s.ms ++ suf', ?_, ?_, ?_⟩
    · rw [hleak', hr.2, List.append_assoc]
    · rw [hΔ]
      exact Or.inr ⟨.fetch (s.ms.pc.toBitVec.setWidth cfg.bits) sz, tail ++ suf', rfl, rfl⟩
    · rw [hΔ]
      exact ⟨fun h0 => Nat.noConfusion h0, fun hnil => by cases hnil⟩

/-- **Stepwise Lockstep Splitting over `ByteStepsCTN` (`byteStepsCTN_lockstep_deltas`, `<= std3`):**
equal starting and final leakage traces across two active `ByteStepsCTN` executions imply
**equal step count `n₁ = n₂`** and, at every instruction index `0 ≤ i < n₁`, identical PCs,
identical accumulated traces, and **identical per-step `byteStepDelta`**! -/
theorem byteStepsCTN_lockstep_deltas {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {n₁ n₂ : Nat} {st₁₀ st₁' st₂₀ st₂' : MachineStateCT cfg.bits}
    (h₁ : ByteStepsCTN cfg prof img baseAddr n₁ st₁₀ st₁')
    (h₂ : ByteStepsCTN cfg prof img baseAddr n₂ st₂₀ st₂')
    (hleak₀ : st₁₀.leak = st₂₀.leak)
    (hleak' : st₁'.leak = st₂'.leak) :
    n₁ = n₂ ∧
    ∀ i, i < n₁ →
      ∃ s₁ s₂,
        ByteStepsCTN cfg prof img baseAddr i st₁₀ s₁ ∧
        ByteStepsCTN cfg prof img baseAddr (n₁ - i) s₁ st₁' ∧
        ByteStepsCTN cfg prof img baseAddr i st₂₀ s₂ ∧
        ByteStepsCTN cfg prof img baseAddr (n₂ - i) s₂ st₂' ∧
        pcInImage baseAddr img.size s₁.ms.pc ∧
        pcInImage baseAddr img.size s₂.ms.pc ∧
        s₁.ms.pc = s₂.ms.pc ∧
        s₁.leak = s₂.leak ∧
        byteStepDelta cfg prof img baseAddr s₁.ms =
          byteStepDelta cfg prof img baseAddr s₂.ms := by
  induction h₁ generalizing n₂ st₂₀ with
  | zero s₁ =>
    cases h₂ with
    | zero => exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ hin₂ hr₂ hrest₂ =>
      obtain ⟨suf₂, hsf₂, _, hzero₂⟩ := byteStepsCTN_leak_shape (.succ hin₂ hr₂ hrest₂)
      have heq : st₂₀.leak ++ [] = st₂₀.leak ++ suf₂ :=
        calc st₂₀.leak ++ [] = s₁.leak := by rw [List.append_nil, hleak₀]
        _ = st₂'.leak := hleak'
        _ = st₂₀.leak ++ suf₂ := hsf₂
      have hnil : suf₂ = [] := (List.append_cancel_left heq).symm
      exact absurd (hzero₂.mpr hnil) (Nat.succ_ne_zero _)
  | @succ m₁ s₁ s₁₁ s₁' hin₁ hr₁ hrest₁ ih =>
    cases h₂ with
    | zero =>
      obtain ⟨suf₁, hsf₁, _, hzero₁⟩ := byteStepsCTN_leak_shape (.succ hin₁ hr₁ hrest₁)
      have heq : s₁.leak ++ suf₁ = s₁.leak ++ [] := by
        rw [List.append_nil, ← hsf₁, hleak', hleak₀]
      have hnil : suf₁ = [] := List.append_cancel_left heq
      exact absurd (hzero₁.mpr hnil) (Nat.succ_ne_zero m₁)
    | @succ m₂ _ s₂₁ _ hin₂ hr₂ hrest₂ =>
      obtain ⟨suf₁, hsf₁, hrem₁, _⟩ := byteStepsCTN_leak_shape hrest₁
      obtain ⟨suf₂, hsf₂, hrem₂, _⟩ := byteStepsCTN_leak_shape hrest₂
      have hcat : byteStepDelta cfg prof img baseAddr s₁.ms ++ suf₁ =
          byteStepDelta cfg prof img baseAddr st₂₀.ms ++ suf₂ := by
        have hfull : s₁.leak ++ (byteStepDelta cfg prof img baseAddr s₁.ms ++ suf₁) =
            s₁.leak ++ (byteStepDelta cfg prof img baseAddr st₂₀.ms ++ suf₂) := by
          rw [← List.append_assoc, ← hr₁.2, ← hsf₁, hleak', hsf₂, hr₂.2, List.append_assoc, hleak₀]
        exact List.append_cancel_left hfull
      obtain ⟨hΔ, _⟩ := byteStepDelta_split_inj hin₁ hr₁.1 hin₂ hr₂.1 hrem₁ hrem₂ hcat
      have hpc₀ := pc_eq_of_byteStepDelta_eq hin₁ hr₁.1 hin₂ hr₂.1 hΔ
      have hleak₁ : s₁₁.leak = s₂₁.leak := by rw [hr₁.2, hr₂.2, hleak₀, hΔ]
      obtain ⟨hm, hsteps⟩ := ih hrest₂ hleak₁ hleak'
      subst hm
      refine ⟨rfl, fun i hi => ?_⟩
      cases i with
      | zero =>
        exact ⟨s₁, st₂₀, .zero s₁, .succ hin₁ hr₁ hrest₁, .zero st₂₀, .succ hin₂ hr₂ hrest₂,
          hin₁, hin₂, hpc₀, hleak₀, hΔ⟩
      | succ j =>
        obtain ⟨t₁, t₂, ht₁a, ht₁b, ht₂a, ht₂b, hti₁, hti₂, htpc, htlk, htΔ⟩ :=
          hsteps j (Nat.lt_of_succ_lt_succ hi)
        simp only [Nat.succ_sub_succ]
        exact ⟨t₁, t₂, .succ hin₁ hr₁ ht₁a, ht₁b, .succ hin₂ hr₂ ht₂a, ht₂b,
          hti₁, hti₂, htpc, htlk, htΔ⟩

/-- **Stepwise Lockstep Splitting over `ByteStepsCT` (`byteStepsCT_lockstep_deltas`, `<= std3`):**
equal starting and final leakage traces over arbitrary `ByteStepsCT` executions yield an exact
common active instruction count `n` and lockstep per-instruction `byteStepDelta` & PC equality at
every step `0 ≤ i < n`. -/
theorem byteStepsCT_lockstep_deltas {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits}
    {st₁₀ st₁' st₂₀ st₂' : MachineStateCT cfg.bits}
    (h₁ : ByteStepsCT cfg prof img baseAddr st₁₀ st₁')
    (h₂ : ByteStepsCT cfg prof img baseAddr st₂₀ st₂')
    (hleak₀ : st₁₀.leak = st₂₀.leak)
    (hleak' : st₁'.leak = st₂'.leak) :
    ∃ n : Nat,
      ByteStepsCTN cfg prof img baseAddr n st₁₀ st₁' ∧
      ByteStepsCTN cfg prof img baseAddr n st₂₀ st₂' ∧
      ∀ i, i < n →
        ∃ s₁ s₂,
          ByteStepsCTN cfg prof img baseAddr i st₁₀ s₁ ∧
          ByteStepsCTN cfg prof img baseAddr (n - i) s₁ st₁' ∧
          ByteStepsCTN cfg prof img baseAddr i st₂₀ s₂ ∧
          ByteStepsCTN cfg prof img baseAddr (n - i) s₂ st₂' ∧
          pcInImage baseAddr img.size s₁.ms.pc ∧
          pcInImage baseAddr img.size s₂.ms.pc ∧
          s₁.ms.pc = s₂.ms.pc ∧
          s₁.leak = s₂.leak ∧
          byteStepDelta cfg prof img baseAddr s₁.ms =
            byteStepDelta cfg prof img baseAddr s₂.ms := by
  obtain ⟨n₁, hn₁⟩ := byteStepsCT_iff_exists_ByteStepsCTN.mp h₁
  obtain ⟨n₂, hn₂⟩ := byteStepsCT_iff_exists_ByteStepsCTN.mp h₂
  obtain ⟨hEq, hall⟩ := byteStepsCTN_lockstep_deltas hn₁ hn₂ hleak₀ hleak'
  subst hEq
  exact ⟨n₁, hn₁, hn₂, hall⟩

/-! ## 6. Byte-Level Absorbing-Exit Constant Time (`ByteIsConstantTimeAt`) & Operational Noninterference -/

/-- Explicit-predictor byte-level constant-time contract with built-in absorbing terminal return
address `ra : Pub → Int64` (`∀ pub, ¬ pcInImage baseAddr img.size (ra pub)`), ruling out
early-`Eventually.done` vacuity by construction (matching `HasPubLeakAt` in `CT.lean`). -/
@[expose] def ByteHasPubLeakAt {Pub Sec : Type} (cfg : Config) (prof : CtProfile)
    (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (ra : Pub → Int64)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop)
    (pubLeak : Pub → LeakTrace cfg.bits) : Prop :=
  (∀ pub, ¬ pcInImage baseAddr img.size (ra pub)) ∧
  ∀ (pub : Pub) (sec : Sec) (k₀ : LeakTrace cfg.bits), valid pub sec →
    Eventually (byteStepCT cfg prof img baseAddr)
      (fun st' => st'.ms.pc = ra pub ∧ funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)
      ⟨mkInit pub sec, k₀⟩

/-- Existential byte-level single-copy constant-time contract with built-in absorbing terminal
return address `ra : Pub → Int64` (matching `IsConstantTimeAt` in `CT.lean`). -/
@[expose] def ByteIsConstantTimeAt {Pub Sec : Type} (cfg : Config) (prof : CtProfile)
    (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (ra : Pub → Int64)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop) : Prop :=
  ∃ pubLeak : Pub → LeakTrace cfg.bits,
    ByteHasPubLeakAt cfg prof img baseAddr ra mkInit valid funcPost pubLeak

theorem ByteHasPubLeakAt.of_nil {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    {pubLeak : Pub → LeakTrace cfg.bits}
    (hra : ∀ pub, ¬ pcInImage baseAddr img.size (ra pub))
    (h : ∀ pub sec, valid pub sec →
      Eventually (byteStepCT cfg prof img baseAddr)
        (fun st' => st'.ms.pc = ra pub ∧ funcPost pub sec st'.ms ∧ st'.leak = pubLeak pub)
        ⟨mkInit pub sec, []⟩) :
    ByteHasPubLeakAt cfg prof img baseAddr ra mkInit valid funcPost pubLeak := by
  refine ⟨hra, fun pub sec k₀ hv => ?_⟩
  have hshift := (eventually_byteStepCT_shift_trace cfg prof img baseAddr (mkInit pub sec) k₀ []
    (fun st' => st'.ms.pc = ra pub ∧ funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)).mpr
  rw [List.append_nil] at hshift
  refine hshift (eventually_weaken _ _ _ _ ?_ (h pub sec hv))
  intro st' ⟨hpc, hf, hl⟩
  exact ⟨hpc, hf, congrArg (k₀ ++ ·) hl⟩

/-- **Byte-Level Two-Run Noninterference (`ByteIsConstantTimeAt.noninterference`, `<= std3`).** -/
theorem ByteIsConstantTimeAt.noninterference {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTimeAt cfg prof img baseAddr ra mkInit valid funcPost)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (k₀ : LeakTrace cfg.bits := []) :
    ∃ L : LeakTrace cfg.bits,
      Eventually (byteStepCT cfg prof img baseAddr)
        (fun st' => st'.ms.pc = ra pub ∧ funcPost pub sec₁ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₁, k₀⟩ ∧
      Eventually (byteStepCT cfg prof img baseAddr)
        (fun st' => st'.ms.pc = ra pub ∧ funcPost pub sec₂ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₂, k₀⟩ := by
  obtain ⟨pubLeak, _, hpub⟩ := hct
  exact ⟨pubLeak pub, hpub pub sec₁ k₀ hv₁, hpub pub sec₂ k₀ hv₂⟩

/-- **Total Operational Two-Trace Noninterference at Return Address
(`ByteIsConstantTimeAt.noninterference_operational_total`, `<= std3`):**
packages BOTH existence of terminating `ByteStepsCT` executions reaching out-of-image `ra pub`
AND exact final leakage trace equality (`st₁'.leak = st₂'.leak`) + functional correctness across
ANY two concrete operational `ByteStepsCT` executions from secrets `sec₁, sec₂`. -/
theorem ByteIsConstantTimeAt.noninterference_operational_total
    {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTimeAt cfg prof img baseAddr ra mkInit valid funcPost)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (k₀ : LeakTrace cfg.bits := []) :
    (∃ st₁', ByteStepsCT cfg prof img baseAddr ⟨mkInit pub sec₁, k₀⟩ st₁' ∧ st₁'.ms.pc = ra pub) ∧
    (∃ st₂', ByteStepsCT cfg prof img baseAddr ⟨mkInit pub sec₂, k₀⟩ st₂' ∧ st₂'.ms.pc = ra pub) ∧
    (∀ st₁' st₂',
      ByteStepsCT cfg prof img baseAddr ⟨mkInit pub sec₁, k₀⟩ st₁' → st₁'.ms.pc = ra pub →
      ByteStepsCT cfg prof img baseAddr ⟨mkInit pub sec₂, k₀⟩ st₂' → st₂'.ms.pc = ra pub →
      st₁'.leak = st₂'.leak ∧ funcPost pub sec₁ st₁'.ms ∧ funcPost pub sec₂ st₂'.ms) := by
  obtain ⟨pubLeak, hra, hpub⟩ := hct
  have hev₁ := hpub pub sec₁ k₀ hv₁
  have hev₂ := hpub pub sec₂ k₀ hv₂
  obtain ⟨st₁, hs₁, hpc₁, _, _⟩ := byte_eventually_ct_exists_steps hev₁
  obtain ⟨st₂, hs₂, hpc₂, _, _⟩ := byte_eventually_ct_exists_steps hev₂
  refine ⟨⟨st₁, hs₁, hpc₁⟩, ⟨st₂, hs₂, hpc₂⟩, fun r₁ r₂ hr₁ hrpc₁ hr₂ hrpc₂ => ?_⟩
  have h1 := byte_eventually_ct_sound_at_ra
    (P := fun st => funcPost pub sec₁ st.ms ∧ st.leak = k₀ ++ pubLeak pub) (hra pub) hev₁ hr₁ hrpc₁
  have h2 := byte_eventually_ct_sound_at_ra
    (P := fun st => funcPost pub sec₂ st.ms ∧ st.leak = k₀ ++ pubLeak pub) (hra pub) hev₂ hr₂ hrpc₂
  exact ⟨h1.2.trans h2.2.symm, h1.1, h2.1⟩

/-- Project `ByteIsConstantTimeAt` directly to standard functional correctness under `byteStep1`. -/
theorem ByteIsConstantTimeAt.to_functional {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTimeAt cfg prof img baseAddr ra mkInit valid funcPost)
    {pub : Pub} {sec : Sec} (hv : valid pub sec) :
    Eventually (byteStep1 cfg img baseAddr) (fun ms' => ms'.pc = ra pub ∧ funcPost pub sec ms')
      (mkInit pub sec) := by
  obtain ⟨pubLeak, _, hpub⟩ := hct
  rw [← eventually_byteStepCT_erasure_iff cfg prof img baseAddr (mkInit pub sec) []]
  exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) (hpub pub sec [] hv)

/-- Any byte-level program constant-time under `p₁` is automatically constant-time under any
refined profile `p₂` (`p₁.Refines p₂`, e.g., `serialShiftEarlyOutMul → zkt` and `zkt → bao1x`). -/
theorem ByteIsConstantTimeAt.of_refines {Pub Sec : Type} {cfg : Config} {p₁ p₂ : CtProfile}
    (href : p₁.Refines p₂) {img : ByteArray} {baseAddr : BitVec cfg.bits} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTimeAt cfg p₁ img baseAddr ra mkInit valid funcPost) :
    ByteIsConstantTimeAt cfg p₂ img baseAddr ra mkInit valid funcPost := by
  obtain ⟨pubLeak, hra, hpub⟩ := hct
  refine ⟨fun pub => LeakTrace.project p₂ (pubLeak pub),
    ByteHasPubLeakAt.of_nil hra fun pub sec hv => ?_⟩
  have hproj := eventually_byteStepCT_project_profile cfg href img baseAddr
    (mkInit pub sec) [] _ (hpub pub sec [] hv)
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨k₁, hkproj, hpc, hfp, hk₁⟩
  rw [List.nil_append] at hk₁
  exact ⟨hpc, hfp, hkproj.symm.trans (congrArg (LeakTrace.project p₂) hk₁)⟩

/-- `Config.SubConfig` monotonicity preserves `ByteIsConstantTimeAt`. -/
theorem ByteIsConstantTimeAt.mono_config {Pub Sec : Type} {cfg₁ cfg₂ : Config}
    (hsub : cfg₁.SubConfig cfg₂) {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg₁.bits} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg₁.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg₁.bits → Prop}
    (hct : ByteIsConstantTimeAt cfg₁ prof img baseAddr ra mkInit valid funcPost) :
    ByteIsConstantTimeAt cfg₂ prof img (hsub.bits_eq ▸ baseAddr) ra
      (hsub.bits_eq ▸ mkInit) valid (hsub.bits_eq ▸ funcPost) := by
  have hsubCopy := hsub
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  rcases hsub with ⟨hx, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at hx; cases hx
  obtain ⟨pubLeak, hra, hpub⟩ := hct
  exact ⟨pubLeak, hra, fun pub sec k₀ hv =>
    eventually_byteStepCT_mono_config hsubCopy prof img baseAddr _ _ (hpub pub sec k₀ hv)⟩

/-- **Multi-Step Constant-Time Memory Framing (`ByteIsConstantTimeAt.frame_mem`, `<= std3`):**
frames any `ByteIsConstantTimeAt` proof with an arbitrary disjoint secret ambient heap
`h : Mem cfg.bits` (quantified inside `Sec := Sec × Mem cfg.bits`), preserving the exact same
public leakage predictor `pubLeak` and proving noninterference across distinct ambient heaps! -/
theorem ByteIsConstantTimeAt.frame_mem {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {img : ByteArray} {baseAddr : BitVec cfg.bits} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : ByteIsConstantTimeAt cfg prof img baseAddr ra mkInit valid funcPost) :
    ByteIsConstantTimeAt (Pub := Pub) (Sec := Sec × Mem cfg.bits) cfg prof img baseAddr ra
      (fun pub (sec, h) =>
        let ms := mkInit pub sec
        ⟨{ ms.data with dmem := ms.data.dmem.union h }, ms.pc⟩)
      (fun pub (sec, h) => valid pub sec ∧ (mkInit pub sec).data.dmem.inter h = ∅)
      (fun pub (sec, h) ms' =>
        ∃ d', ms'.data.dmem = d'.union h ∧ d'.inter h = ∅ ∧
          funcPost pub sec ⟨{ ms'.data with dmem := d' }, ms'.pc⟩) := by
  obtain ⟨pubLeak, hra, hpub⟩ := hct
  refine ⟨pubLeak, hra, fun pub ⟨sec, h⟩ k₀ ⟨hv, hdisj⟩ => ?_⟩
  have hfr := eventually_byteStepCT_frame_mem hdisj (hpub pub sec k₀ hv)
  refine eventually_weaken _ _ _ _ ?_ hfr
  rintro st' ⟨d', hdmem', hdisj', hpc, hfp, hleak⟩
  exact ⟨hpc, ⟨d', hdmem', hdisj', hfp⟩, hleak⟩

/-- Byte-level instantiation of generalized `AdmitsLeakTransformRel` (`ct.pdf` Def. 6.2) for ANY
capability refinement `p₁.Refines p₂` (e.g., `serialShiftEarlyOutMul → zkt` and `zkt → bao1x`). -/
theorem byte_profile_refines_admitsLeakTransform {Pub : Type} (cfg : Config)
    {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (img : ByteArray) (baseAddr : BitVec cfg.bits) :
    AdmitsLeakTransformRel (Pub := Pub)
      (fun ms Q => Eventually (byteStepCT cfg p₁ img baseAddr)
        (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (fun ms Q => Eventually (byteStepCT cfg p₂ img baseAddr)
        (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (fun _ => Eq) (fun _ => Eq) := by
  refine ⟨fun _ => LeakTrace.project p₂, fun _ ms t Q hEq h => ?_⟩
  subst hEq
  have hproj := eventually_byteStepCT_project_profile cfg href img baseAddr ms []
    (fun st => Q st.ms st.leak) h
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨k₁, hkproj, hq⟩
  exact ⟨st'.ms, k₁, rfl, hq, hkproj.symm⟩

/-! ## 7. Concrete Byte-Level Evaluator & Soundness (`stepBCTRun`, `stepBCTRun_sound`, `evalBCT`) -/

/-- Concrete deterministic single-step byte-level constant-time runner (linked directly to
`byteStepRelCT` and `byteStepCT` via `stepBCTRun_iff_byteStepRelCT` and `stepBCTRun_sound`). -/
@[expose] def stepBCTRun (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (st : MachineStateCT cfg.bits) :
    Except String (MachineStateCT cfg.bits) :=
  ((stepB cfg img baseAddr st.ms .done).run 0).map (fun ms' =>
    ⟨ms', st.leak ++ byteStepDelta cfg prof img baseAddr st.ms⟩)

/-- Exact equivalence between concrete `stepBCTRun` and operational `byteStepRelCT`. -/
theorem stepBCTRun_iff_byteStepRelCT {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st st' : MachineStateCT cfg.bits} :
    stepBCTRun cfg prof img baseAddr st = .ok st' ↔
      byteStepRelCT cfg prof img baseAddr st st' := by
  have hdet := stepB_deterministic cfg img baseAddr st.ms
  unfold stepBCTRun byteStepRelCT byteStepRel
  rw [effectsReach_iff_run_of_deterministic _ hdet 0]
  cases hrun : (stepB cfg img baseAddr st.ms .done).run 0 with
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨hr, _⟩; cases hr
  | ok ms' =>
    dsimp only [Except.map]
    constructor
    · intro h; injection h with heq; subst heq; exact ⟨rfl, rfl⟩
    · rintro ⟨hr, hk⟩
      injection hr with hms
      rcases st' with ⟨ms₂, k₂⟩
      dsimp only at hms hk
      rw [← hms, hk]

/-- **Soundness of `stepBCTRun` into `byteStepCT` (`stepBCTRun_sound`, `<= std3`):**
any successful concrete evaluation `stepBCTRun ... st = .ok st'` with `Q st'` certifies the
omnisemantic step `byteStepCT ... st Q`. -/
theorem stepBCTRun_sound {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st st' : MachineStateCT cfg.bits}
    {Q : MachineStateCT cfg.bits → Prop}
    (hrun : stepBCTRun cfg prof img baseAddr st = .ok st') (hq : Q st') :
    byteStepCT cfg prof img baseAddr st Q := by
  have hdet := stepB_deterministic cfg img baseAddr st.ms
  obtain ⟨hr, hk⟩ := stepBCTRun_iff_byteStepRelCT.mp hrun
  rw [byteStepRel, effectsReach_iff_run_of_deterministic _ hdet 0] at hr
  unfold byteStepCT byteStep1
  rw [effects_all_iff_run_of_deterministic _ hdet 0]
  refine ⟨st'.ms, hr, ?_⟩
  rcases st' with ⟨ms', leak'⟩
  dsimp only at hk ⊢
  rw [← hk]
  exact hq

/-- Concrete multi-step byte-level constant-time evaluator (bounded by `fuel`). -/
@[expose] def evalBCT (cfg : Config) (prof : CtProfile) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) (fuel : Nat) (st : MachineStateCT cfg.bits)
    (done : MachineStateCT cfg.bits → Bool) : Except String (MachineStateCT cfg.bits) :=
  match fuel with
  | 0 => if done st then .ok st else .error "evalBCT: out of fuel"
  | fuel + 1 =>
    if done st then .ok st
    else do
      let st' ← stepBCTRun cfg prof img baseAddr st
      evalBCT cfg prof img baseAddr fuel st' done

/-! ## 8. Axiom Hygiene Audit (`<= std3`) -/

/-- info: 'Kraken.RISCV.CT.byteStepCT_erasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepCT_erasure_iff

/-- info: 'Kraken.RISCV.CT.eventually_byteStepCT_erasure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_byteStepCT_erasure_iff

/-- info: 'Kraken.RISCV.CT.byteStepCT_shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepCT_shift_trace

/-- info: 'Kraken.RISCV.CT.eventually_byteStepCT_shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_byteStepCT_shift_trace

/-- info: 'Kraken.RISCV.CT.byteStepCT_frame_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepCT_frame_mem

/-- info: 'Kraken.RISCV.CT.eventually_byteStepCT_frame_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.eventually_byteStepCT_frame_mem

/-- info: 'Kraken.RISCV.CT.ByteIsConstantTimeAt.frame_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.ByteIsConstantTimeAt.frame_mem

/-- info: 'Kraken.RISCV.CT.byteStepCT_of_fetch32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepCT_of_fetch32

/-- info: 'Kraken.RISCV.CT.byteStepCT_of_fetch16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepCT_of_fetch16

/-- info: 'Kraken.RISCV.CT.byteStepCT_project_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepCT_project_profile

/-- info: 'Kraken.RISCV.CT.byteStepCT_mono_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepCT_mono_config

/-- info: 'Kraken.RISCV.CT.byteStepRel_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepRel_det

/-- info: 'Kraken.RISCV.CT.byteStepRelCT_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepRelCT_det

/-- info: 'Kraken.RISCV.CT.byte_eventually_ct_sound_at_ra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byte_eventually_ct_sound_at_ra

/-- info: 'Kraken.RISCV.CT.byteStepDelta_split_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepDelta_split_inj

/-- info: 'Kraken.RISCV.CT.byteStepsCT_lockstep_deltas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.byteStepsCT_lockstep_deltas

/--
info: 'Kraken.RISCV.CT.ByteIsConstantTimeAt.noninterference_operational_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Kraken.RISCV.CT.ByteIsConstantTimeAt.noninterference_operational_total

/-- info: 'Kraken.RISCV.CT.stepBCTRun_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kraken.RISCV.CT.stepBCTRun_sound

end Kraken.RISCV.CT
