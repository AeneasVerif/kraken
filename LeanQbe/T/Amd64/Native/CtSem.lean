module

public import LeanQbe.T.Native.CtTrace
public import LeanQbe.T.Native.CtMem
public import LeanQbe.T.Amd64.Native.ByteSem
public import LeanQbe.T.Amd64.Native.AbiClean
meta import LeanQbe.T.Native.Std3Guard

/-!
# x86-64 Constant-Time Leakage Semantics on `byteSem` (`Amd64.Native.CtSem`)

Instruments Kraken x86-64 `Effects` (`require_exec_access`, `require_read_access`,
`require_write_access`, `done`) directly into an exact hardware leakage trace `LeakTrace`
with zero modifications to `Kraken.X64.Semantics` or `Amd64.Native.ByteSem`:

- `LeakEvent` / `LeakTrace`: exact PC fetch interval (`exec`), memory read `(addrLo, byteLen)`,
  memory write `(addrLo, byteLen)`, and terminal step PC (`next`).
- `x64EffectsTrace`: operational step relation recording the exact `LeakTrace` emitted by an
  `Effects` tree, proved sound against `Effects.All` and compatible with `x64EffectsReach`.
- `byteStepCT` / `ByteStepsCT`: single-step and stopping-at-`ra` multi-step leakage-instrumented
  execution over `stepB`, compatible with `ByteSteps`, `Eventually (byteStep1 ...)`, and `byteSem`.
- `stepB_eq_instr_interp_of_loaded`: equates `stepB` at any loaded instruction index `k` with
  Kraken `Instr.interp` (reusing `decodeToKraken_of_decodeRel`).
- `accessEvents` + `x64EffectsTrace_require_*`: compositional trace equations for memory accesses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open Kraken (Labels require_access)
open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Native

/-! ## 1. Hardware Leakage Trace Semantics over `Effects` -/

/-- Leakage-instrumented single-step operational semantics of a Kraken x86-64 `Effects` tree.
Rejects fault/unimplemented/MMIO branches (`False`), existentially quantifies `Effects.undefined`
nondeterminism, and records every `require_exec_access`, `require_read_access`,
`require_write_access`, and terminal `done` PC in exact execution order. -/
@[expose] public def x64EffectsTrace (tr : LeakTrace) (st' : MachineState) : Effects → Prop
  | .done a => tr = [.next a.pc] ∧ st' = a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .unaligned_sp _ => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | @Kraken.Effects.undefined _ _ α _ cont => ∃ v : α, x64EffectsTrace tr st' (cont v)
  | .require_exec_access p cont =>
      ∃ tr', tr = .exec p.lower p.upper :: tr' ∧ x64EffectsTrace tr' st' (cont ())
  | .require_read_access span cont =>
      ∃ tr', tr = .read span.lower.val (span.upper.val - span.lower.val) :: tr' ∧
        x64EffectsTrace tr' st' (cont ())
  | .require_write_access span cont =>
      ∃ tr', tr = .write span.lower.val (span.upper.val - span.lower.val) :: tr' ∧
        x64EffectsTrace tr' st' (cont ())

/-- Forgetful projection from `x64EffectsTrace` to `x64EffectsReach`. -/
public theorem x64EffectsTrace_to_reach (eff : Effects) {tr : LeakTrace} {st' : MachineState}
    (htr : x64EffectsTrace tr st' eff) : x64EffectsReach st' eff := by
  induction eff generalizing tr with
  | done a => exact htr.2
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact htr.elim
  | undefined _ ih => rcases htr with ⟨v, hv⟩; exact ⟨v, ih v hv⟩
  | require_exec_access _ _ ih | require_read_access _ _ ih
  | require_write_access _ _ ih =>
    rcases htr with ⟨tr', _, hrest⟩
    exact ih () hrest
#assert_std3 x64EffectsTrace_to_reach

/-- Soundness of `x64EffectsTrace` against omnisemantic `Effects.All`. -/
public theorem x64EffectsTrace_sound (eff : Effects) {P : MachineState → Prop}
    {tr : LeakTrace} {st' : MachineState}
    (hall : eff.All P) (htr : x64EffectsTrace tr st' eff) : P st' :=
  x64EffectsReach_sound eff hall (x64EffectsTrace_to_reach eff htr)
#assert_std3 x64EffectsTrace_sound

/-- Every `Effects.All`-safe `Effects` tree admits at least one concrete leakage trace. -/
public theorem x64EffectsTrace_exists (eff : Effects) {P : MachineState → Prop}
    (hall : eff.All P) : ∃ tr st', x64EffectsTrace tr st' eff ∧ P st' := by
  induction eff with
  | done a => exact ⟨[.next a.pc], a, ⟨rfl, rfl⟩, hall⟩
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact hall.elim
  | @undefined α inst _ ih =>
    let v : α := inst.from_hash 0
    obtain ⟨tr, st', htr, hp⟩ := ih v (hall v)
    exact ⟨tr, st', ⟨v, htr⟩, hp⟩
  | require_exec_access p _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.exec p.lower p.upper :: tr', st', ⟨tr', rfl, htr⟩, hp⟩
  | require_read_access span _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.read span.lower.val (span.upper.val - span.lower.val) :: tr', st',
      ⟨tr', rfl, htr⟩, hp⟩
  | require_write_access span _ ih =>
    obtain ⟨tr', st', htr, hp⟩ := ih () hall
    exact ⟨.write span.lower.val (span.upper.val - span.lower.val) :: tr', st',
      ⟨tr', rfl, htr⟩, hp⟩
#assert_std3 x64EffectsTrace_exists

/-! ## 2. Compositional Access-Event Helpers -/

/-- Exact list of `LeakEvent`s emitted by `Kraken.X64.require_access` for a read (`isWrite = false`)
or write (`isWrite = true`) at `(addr, bytes)`, including wrap-split spans. -/
@[expose] public def accessEvents (isWrite : Bool) (addr : BitVec 64) (bytes : BitVec 64) :
    LeakTrace :=
  let mk (lo len : Nat) :=
    if isWrite then LeakEvent.write lo len else LeakEvent.read lo len
  let start := addr.toFin.val
  let stop := start + bytes.toNat
  if stop ≤ 2 ^ 64 then
    [mk start (stop - start)]
  else
    [mk start (2 ^ 64 - start), mk 0 (stop - 2 ^ 64)]

private theorem x64EffectsTrace_read {r : Std.Rco (Fin (2 ^ 64 + 1))} {k : Unit → Effects}
    {tr : LeakTrace} {st' : MachineState} :
    x64EffectsTrace tr st' (.require_read_access r k) ↔
      ∃ tr', tr = .read r.lower.val (r.upper.val - r.lower.val) :: tr' ∧
        x64EffectsTrace tr' st' (k ()) := Iff.rfl

private theorem x64EffectsTrace_write {r : Std.Rco (Fin (2 ^ 64 + 1))} {k : Unit → Effects}
    {tr : LeakTrace} {st' : MachineState} :
    x64EffectsTrace tr st' (.require_write_access r k) ↔
      ∃ tr', tr = .write r.lower.val (r.upper.val - r.lower.val) :: tr' ∧
        x64EffectsTrace tr' st' (k ()) := Iff.rfl

private theorem x64EffectsTrace_require_access {isWrite : Bool} {addr : BitVec 64}
    {bytes : BitVec 64} {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState} :
    x64EffectsTrace tr st'
      (require_access (if isWrite then require_write_access else require_read_access)
        addr bytes ok) ↔
      ∃ tr', tr = accessEvents isWrite addr bytes ++ tr' ∧ x64EffectsTrace tr' st' (ok ()) := by
  cases isWrite <;> by_cases h : addr.toNat + bytes.toNat ≤ 2 ^ 64 <;>
    simp only [require_access, accessEvents, x64EffectsTrace_read, x64EffectsTrace_write, h,
      ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, BitVec.val_toFin, Fin.val_castSucc,
      Fin.val_last, Fin.val_zero, Nat.sub_zero, List.cons_append, List.nil_append]
  all_goals first
    | rfl
    | exact ⟨fun ⟨_, h1, tr', h2, hok⟩ => ⟨tr', by rw [h1, h2], hok⟩,
             fun ⟨tr', h1, hok⟩ => ⟨_, h1, tr', rfl, hok⟩⟩

public theorem x64EffectsTrace_require_read_access {addr : BitVec 64} {bytes : BitVec 64}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState} :
    x64EffectsTrace tr st' (require_access require_read_access addr bytes ok) ↔
      ∃ tr', tr = accessEvents false addr bytes ++ tr' ∧ x64EffectsTrace tr' st' (ok ()) :=
  x64EffectsTrace_require_access (isWrite := false)
#assert_std3 x64EffectsTrace_require_read_access

public theorem x64EffectsTrace_require_write_access {addr : BitVec 64} {bytes : BitVec 64}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState} :
    x64EffectsTrace tr st' (require_access require_write_access addr bytes ok) ↔
      ∃ tr', tr = accessEvents true addr bytes ++ tr' ∧ x64EffectsTrace tr' st' (ok ()) :=
  x64EffectsTrace_require_access (isWrite := true)
#assert_std3 x64EffectsTrace_require_write_access

/-! ## 3. Leakage-Instrumented `byteSem` Step Relations (`byteStepCT` & `ByteStepsCT`) -/

/-- Single-step leakage-instrumented transition under host-free x86-64 `stepB`. -/
@[expose] public def byteStepCT (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (tr : LeakTrace) (st' : MachineState) : Prop :=
  x64EffectsTrace tr st' (stepB img baseAddr st .done)

/-- Multi-step leakage-instrumented execution under `stepB`, stopping at the first arrival at
return address `ra` (`st.pc ≠ ra` on every taken step, eliminating post-return stutter). -/
public abbrev ByteStepsCT (img : CodeImage) (baseAddr ra : Int64) :
    MachineState → LeakTrace → MachineState → Prop :=
  StepsCT Kraken.MachineState.pc (byteStepCT img baseAddr) ra

public theorem byteStepCT_to_byteStepRel {img : CodeImage} {baseAddr : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : byteStepCT img baseAddr st tr st') : byteStepRel img baseAddr st st' :=
  x64EffectsTrace_to_reach (stepB img baseAddr st .done) h
#assert_std3 byteStepCT_to_byteStepRel

public theorem byteStepCT_sound {img : CodeImage} {baseAddr : Int64}
    {st st' : MachineState} {tr : LeakTrace} {P : MachineState → Prop}
    (hstep : byteStep1 img baseAddr st P)
    (hct : byteStepCT img baseAddr st tr st') : P st' :=
  byteStepRel_sound hstep (byteStepCT_to_byteStepRel hct)
#assert_std3 byteStepCT_sound

public theorem byteStepCT_exists {img : CodeImage} {baseAddr : Int64}
    {st : MachineState} {P : MachineState → Prop}
    (hstep : byteStep1 img baseAddr st P) :
    ∃ tr st', byteStepCT img baseAddr st tr st' ∧ P st' :=
  x64EffectsTrace_exists (stepB img baseAddr st .done) hstep
#assert_std3 byteStepCT_exists

public theorem ByteStepsCT.pc_eq_ra {img : CodeImage} {baseAddr ra : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : ByteStepsCT img baseAddr ra st tr st') : st'.pc = ra :=
  StepsCT.pc_eq_ra h
#assert_std3 ByteStepsCT.pc_eq_ra

/-- Forgetful projection from `ByteStepsCT` to standard `byteSem` `ByteSteps`. -/
public theorem ByteStepsCT.toByteSteps {img : CodeImage} {baseAddr ra : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : ByteStepsCT img baseAddr ra st tr st') : ByteSteps img baseAddr st st' :=
  StepsCT.toSteps (fun {_ _ _} hs => byteStepCT_to_byteStepRel hs) h
#assert_std3 ByteStepsCT.toByteSteps

/-- Compatibility with `Eventually (byteStep1 ...)`: every terminating `byteSem` derivation
ending at `ra` (outside the image) admits a concrete `ByteStepsCT` trace satisfying `P`. -/
public theorem byteStepsCT_exists_of_eventually {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st) st₀) :
    ∃ tr st', ByteStepsCT img baseAddr ra st₀ tr st' ∧ P st' :=
  stepsCT_exists_of_eventually byteStepCT_exists
    (fun h hpc => byte_eventually_sound_at_ra hra h (.refl _) hpc) hev
#assert_std3 byteStepsCT_exists_of_eventually

/-- Non-vacuity / totality bridge from any `img.Spec byteSem` to `ByteStepsCT`: every
domain-valid conforming call has a concrete `ByteStepsCT` trace returning to `ra`. -/
public theorem byteStepsCT_exists_of_spec {img : CodeImage} {dom : NativeDom}
    {entry : String} {abi : NativeAbi} {post : NativePost}
    (hspec : img.Spec byteSem dom entry abi post)
    {baseAddr : Int64} (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} (hent : img.entry? entry = some off) (hoff : off < img.text.size)
    {ins : NativeInputs} (hdom : dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : MachineData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R) :
    ∃ tr st', ByteStepsCT img baseAddr ra ⟨s, baseAddr + Int64.ofNat off⟩ tr st' ∧
      ∃ outs : NativeOutputs,
        ArenaReadsOuts st'.data.dmem scrBufs abi.outs outs ∧
        post ins ⟨st'.data.regs.get64 .rax, outs⟩ := by
  rcases hspec.2.2 with ⟨_, bound, hle, hM, _, hwp⟩
  exact stepsCT_exists_of_returnPost (M := x64Machine) (step1 := byteStep1) (stepCT := byteStepCT)
    hle hM hconf byteStepCT_exists
    (fun h hpc => byte_eventually_sound_at_ra hconf.ra_outside h (.refl _) hpc) (fun _ => Iff.rfl)
    (fun R' hconfB => hwp baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB)
#assert_std3 byteStepsCT_exists_of_spec

/-! ## 4. Direct `stepB` = `Instr.interp` Bridge at Loaded Instruction Indices -/

/-- At any instruction index `k` of a loaded `X64V2CodeLoaded` host (`h.prog[k]? = some (.instr
ins)`), host-free `stepB img baseAddr st .done` equals Kraken `Instr.interp` on `ins` directly —
requiring no `Eventually` derivation. -/
public theorem stepB_eq_instr_interp_of_loaded
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : X64V2CodeLoaded XedKrakenDecodeRel img baseAddr h)
    (hno : noBareRelLabelProg h.prog = true)
    {k : Nat} {ins : _root_.Instr}
    (hpk : h.prog[k]? = some (.instr ins))
    {st : MachineState} (hpc : st.pc = @Host.addrOf h k) :
    let sz := h.layout.size k
    stepB img baseAddr st .done =
      @_root_.Instr.interp (Kraken.Executable.labels (@Host.exe h)) ins st.data
        ⟨st.pc, st.pc + Int64.ofNat sz⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat sz⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) :=
  stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc
#assert_std3 stepB_eq_instr_interp_of_loaded

/-! ## 5. Single-Access Trace Lockstep Helpers -/

public theorem load_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : Width}
    {ret₁ ret₂ : w.type → MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (d₁.load addr w ret₁))
    (htr₂ : x64EffectsTrace tr₂ st₂' (d₂.load addr w ret₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents false addr (BitVec.ofNat 64 w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents false addr (BitVec.ofNat 64 w.bytes) ++ tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      x64EffectsTrace tr₁' st₁' (ret₁ (.ofInt _ i₁) d₁) ∧
      x64EffectsTrace tr₂' st₂' (ret₂ (.ofInt _ i₂) d₂) := by
  unfold MachineData.load at htr₁ htr₂; rw [x64EffectsTrace_require_read_access] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩; rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  obtain ⟨i₁, i₂, hl1, hl2, h1, h2⟩ := loadInt_option_lockstep hk₁ hk₂ id id
  exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, h1, h2⟩

public theorem store_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : Width} {v₁ v₂ : w.type}
    {ret₁ ret₂ : MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (d₁.store addr v₁ ret₁))
    (htr₂ : x64EffectsTrace tr₂ st₂' (d₂.store addr v₂ ret₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents true addr (BitVec.ofNat 64 w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents true addr (BitVec.ofNat 64 w.bytes) ++ tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      x64EffectsTrace tr₁' st₁'
        (ret₁ { d₁ with dmem := Mem.storeInt d₁.dmem addr w.bytes v₁.toInt }) ∧
      x64EffectsTrace tr₂' st₂'
        (ret₂ { d₂ with dmem := Mem.storeInt d₂.dmem addr w.bytes v₂.toInt }) := by
  unfold MachineData.store at htr₁ htr₂; rw [x64EffectsTrace_require_write_access] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩; rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  obtain ⟨i₁, i₂, hl1, hl2, h1, h2⟩ := loadInt_option_lockstep hk₁ hk₂ id id
  exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, h1, h2⟩

public theorem loadAvx_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : AvxWidth} {ca : Bool}
    {ret₁ ret₂ : w.type → MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (d₁.loadAvx addr w ret₁ ca))
    (htr₂ : x64EffectsTrace tr₂ st₂' (d₂.loadAvx addr w ret₂ ca)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents false addr (BitVec.ofNat 64 w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents false addr (BitVec.ofNat 64 w.bytes) ++ tr₂' ∧
      x64EffectsTrace tr₁' st₁' (ret₁ (.ofInt _ i₁) d₁) ∧
      x64EffectsTrace tr₂' st₂' (ret₂ (.ofInt _ i₂) d₂) := by
  unfold MachineData.loadAvx at htr₁ htr₂
  split at htr₁; · cases htr₁
  next hal =>
    simp only [hal, Bool.false_eq_true, ↓reduceIte] at htr₂
    rw [x64EffectsTrace_require_read_access] at htr₁ htr₂
    rcases htr₁ with ⟨tr₁', rfl, hk₁⟩; rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
    obtain ⟨i₁, i₂, _, _, h1, h2⟩ := loadInt_option_lockstep hk₁ hk₂ id id
    exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, h1, h2⟩

public theorem storeAvx_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : AvxWidth} {v₁ v₂ : w.type} {ca : Bool}
    {ret₁ ret₂ : MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (d₁.storeAvx addr v₁ ret₁ ca))
    (htr₂ : x64EffectsTrace tr₂ st₂' (d₂.storeAvx addr v₂ ret₂ ca)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents true addr (BitVec.ofNat 64 w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents true addr (BitVec.ofNat 64 w.bytes) ++ tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      x64EffectsTrace tr₁' st₁'
        (ret₁ { d₁ with dmem := Mem.storeInt d₁.dmem addr w.bytes v₁.toInt }) ∧
      x64EffectsTrace tr₂' st₂'
        (ret₂ { d₂ with dmem := Mem.storeInt d₂.dmem addr w.bytes v₂.toInt }) := by
  unfold MachineData.storeAvx at htr₁ htr₂
  split at htr₁; · cases htr₁
  next hal =>
    simp only [hal, Bool.false_eq_true, ↓reduceIte] at htr₂
    rw [x64EffectsTrace_require_write_access] at htr₁ htr₂
    rcases htr₁ with ⟨tr₁', rfl, hk₁⟩; rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
    obtain ⟨i₁, i₂, hl1, hl2, h1, h2⟩ := loadInt_option_lockstep hk₁ hk₂ id id
    exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, h1, h2⟩

/-! ## 6. Machine Flags, BitVec, Register & Stack-Preservation Helpers -/

/-- Exact agreement on all architecturally read x86-64 status flags (`cf, pf, zf, sf, of`),
deliberately ignoring unread `af`. -/
@[expose] public def FlagsLowEq (f₁ f₂ : StatusFlags) : Prop :=
  f₁.cf = f₂.cf ∧ f₁.pf = f₂.pf ∧ f₁.zf = f₂.zf ∧ f₁.sf = f₂.sf ∧ f₁.of = f₂.of

public theorem condCode_interp_eq_of_flagsLowEq {f₁ f₂ : StatusFlags}
    (h : FlagsLowEq f₁ f₂) (cc : CondCode) : cc.interp f₁ = cc.interp f₂ := by
  rcases f₁ with ⟨cf₁, pf₁, af₁, zf₁, sf₁, of₁⟩
  rcases f₂ with ⟨cf₂, pf₂, af₂, zf₂, sf₂, of₂⟩
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases cc <;> rfl

public theorem flagsLowEq_from_result {w : Width} {v₁ v₂ : w.type}
    {r₁ r₂ : StatusFlags.from_result.Remaining}
    (hv : v₁ = v₂) (hcf : r₁.cf = r₂.cf) (hof : r₁.of = r₂.of) :
    FlagsLowEq (StatusFlags.from_result v₁ r₁) (StatusFlags.from_result v₂ r₂) := by
  subst hv; exact ⟨hcf, rfl, rfl, rfl, hof⟩

/-- Every byte in every scratch buffer is disjoint from `[spTop - maxNativeStack, spTop + 8)`. -/
public abbrev StackScrDisjoint := LeanQbe.T.Native.StackScrDisjoint 8

/-- Preservation of all caller stack bytes at `[depthOff, 8)` relative to `spTop`. -/
public abbrev CallerStackPres := LeanQbe.T.Native.CallerStackPres 8

public theorem CallerStackPres.refl (spTop : BitVec 64) (depthOff : Int) (m₁ m₂ : DataMem) :
    CallerStackPres spTop depthOff m₁ m₂ m₁ m₂ :=
  LeanQbe.T.Native.CallerStackPres.refl 8 spTop depthOff m₁ m₂

public theorem reg64s_get64_set64 (regs : Reg64s) (r r' : Reg64) (v : BitVec 64) :
    (regs.set64 r v).get64 r' = if r' == r then v else regs.get64 r' := by
  cases r <;> cases r' <;> rfl

public theorem reg64s_get_low64 (regs : Reg64s) (r : Reg64) :
    regs.get (.low r .W64) = regs.get64 r := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take, Width.bits]

public theorem regZmms_get512_set512 (zmms : RegZmms) (m m' : RegMm) (v : BitVec 512) :
    (zmms.set512 m v).get512 m' = if m' == m then v else zmms.get512 m' := by
  cases m <;> cases m' <;> rfl

public theorem callerStackPres_of_inFrame_store {spTop sp₀ : BitVec 64} {depthOff : Int}
    {frameBound byteLen : Nat} {off : Int64} (m₁ m₂ : DataMem) (v₁ v₂ : Int)
    (hspEq : sp₀ = spTop + BitVec.ofInt 64 depthOff)
    (hdepth : -(maxNativeStack : Int) + (frameBound : Int) ≤ depthOff ∧ depthOff ≤ 0)
    (hoff : -(frameBound : Int) ≤ off.toInt ∧ off.toInt + (byteLen : Int) ≤ 0) :
    CallerStackPres spTop depthOff m₁ m₂
      (Mem.storeInt m₁ (sp₀ + off.toBitVec) byteLen v₁)
      (Mem.storeInt m₂ (sp₀ + off.toBitVec) byteLen v₂) :=
  LeanQbe.T.Native.callerStackPres_of_inFrame_store ⟨by decide, by decide⟩
    m₁ m₂ v₁ v₂ hspEq hdepth hoff

/-- Extract the direct target label from `.sub (.label l) .after_current_instruction`. -/
@[expose] public def relTargetLabel : ConstExpr → Option Kraken.Label
  | .sub (.label l) .after_current_instruction => some l
  | _ => none

public theorem relTargetLabel_interp [Labels] {c : ConstExpr} {l : Kraken.Label}
    {p : Std.Rco Int64} (h : relTargetLabel c = some l) :
    p.upper + c.interp! p = Labels.label! l := by
  cases c with
  | sub a b =>
    cases a <;> cases b <;> simp only [relTargetLabel, Option.some.injEq, reduceCtorEq] at h
    subst h; simp only [ConstExpr.interp!]
    apply Int64.toBitVec_inj.mp
    simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  | _ => simp [relTargetLabel] at h

/-- Enumeration of all 16 x86-64 GPRs for decidable environment subsumption. -/
@[expose] public def allReg64s : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- Enumeration of all 32 ZMM registers for decidable environment subsumption. -/
@[expose] public def allRegMms : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7,
   .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15,
   .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23,
   .mm24, .mm25, .mm26, .mm27, .mm28, .mm29, .mm30, .mm31]

public theorem mem_allReg64s (r : Reg64) : r ∈ allReg64s := by cases r <;> simp [allReg64s]
public theorem mem_allRegMms (m : RegMm) : m ∈ allRegMms := by cases m <;> simp [allRegMms]

end LeanQbe.T.Amd64.Native
