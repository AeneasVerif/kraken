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

open Std Std.ExtHashMap Kraken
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
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | @Effects.undefined α _ cont => ∃ v : α, x64EffectsTrace tr st' (cont v)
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
  | unimplemented _ | gp_unaligned _ _ | divide_error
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
  | unimplemented _ | gp_unaligned _ _ | divide_error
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
@[expose] public def accessEvents (isWrite : Bool) (addr : BitVec 64) (bytes : UInt64) :
    LeakTrace :=
  let mk (lo len : Nat) :=
    if isWrite then LeakEvent.write lo len else LeakEvent.read lo len
  let start := addr.toFin.val
  let stop := start + bytes.toNat
  if stop ≤ UInt64.size then
    [mk start (stop - start)]
  else
    [mk start (UInt64.size - start), mk 0 (stop - UInt64.size)]

public theorem x64EffectsTrace_require_read_access {addr : BitVec 64} {bytes : UInt64}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState} :
    x64EffectsTrace tr st' (require_access require_read_access addr bytes ok) ↔
      ∃ tr', tr = accessEvents false addr bytes ++ tr' ∧ x64EffectsTrace tr' st' (ok ()) := by
  by_cases h : addr.toNat + bytes.toNat ≤ UInt64.size
  · simp [require_access, accessEvents, x64EffectsTrace, h]
  · simp only [require_access, accessEvents, x64EffectsTrace, h, ↓reduceDIte, ↓reduceIte,
      Bool.false_eq_true, BitVec.val_toFin, Fin.val_castSucc, Fin.val_last, Fin.val_zero,
      Nat.sub_zero, List.cons_append, List.nil_append]
    constructor
    · rintro ⟨_, rfl, tr', rfl, hok⟩; exact ⟨tr', rfl, hok⟩
    · rintro ⟨tr', rfl, hok⟩; exact ⟨_, rfl, tr', rfl, hok⟩
#assert_std3 x64EffectsTrace_require_read_access

public theorem x64EffectsTrace_require_write_access {addr : BitVec 64} {bytes : UInt64}
    {ok : Unit → Effects} {tr : LeakTrace} {st' : MachineState} :
    x64EffectsTrace tr st' (require_access require_write_access addr bytes ok) ↔
      ∃ tr', tr = accessEvents true addr bytes ++ tr' ∧ x64EffectsTrace tr' st' (ok ()) := by
  by_cases h : addr.toNat + bytes.toNat ≤ UInt64.size
  · simp [require_access, accessEvents, x64EffectsTrace, h]
  · simp only [require_access, accessEvents, x64EffectsTrace, h, ↓reduceDIte, ↓reduceIte,
      BitVec.val_toFin, Fin.val_castSucc, Fin.val_last, Fin.val_zero,
      Nat.sub_zero, List.cons_append, List.nil_append]
    constructor
    · rintro ⟨_, rfl, tr', rfl, hok⟩; exact ⟨tr', rfl, hok⟩
    · rintro ⟨tr', rfl, hok⟩; exact ⟨_, rfl, tr', rfl, hok⟩
#assert_std3 x64EffectsTrace_require_write_access

/-! ## 3. Leakage-Instrumented `byteSem` Step Relations (`byteStepCT` & `ByteStepsCT`) -/

/-- Single-step leakage-instrumented transition under host-free x86-64 `stepB`. -/
@[expose] public def byteStepCT (img : CodeImage) (baseAddr : Int64) (st : MachineState)
    (tr : LeakTrace) (st' : MachineState) : Prop :=
  x64EffectsTrace tr st' (stepB img baseAddr st .done)

/-- Multi-step leakage-instrumented execution under `stepB`, stopping at the first arrival at
return address `ra` (`st.pc ≠ ra` on every taken step, eliminating post-return stutter). -/
public inductive ByteStepsCT (img : CodeImage) (baseAddr ra : Int64) :
    MachineState → LeakTrace → MachineState → Prop where
  | refl {st : MachineState} (hpc : st.pc = ra) :
      ByteStepsCT img baseAddr ra st [] st
  | step {st st₁ st₂ : MachineState} {tr₁ tr₂ : LeakTrace}
      (hne : st.pc ≠ ra)
      (hstep : byteStepCT img baseAddr st tr₁ st₁)
      (hrest : ByteStepsCT img baseAddr ra st₁ tr₂ st₂) :
      ByteStepsCT img baseAddr ra st (tr₁ ++ tr₂) st₂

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
    (h : ByteStepsCT img baseAddr ra st tr st') : st'.pc = ra := by
  induction h with
  | refl hpc => exact hpc
  | step _ _ _ ih => exact ih
#assert_std3 ByteStepsCT.pc_eq_ra

/-- Forgetful projection from `ByteStepsCT` to standard `byteSem` `ByteSteps`. -/
public theorem ByteStepsCT.toByteSteps {img : CodeImage} {baseAddr ra : Int64}
    {st st' : MachineState} {tr : LeakTrace}
    (h : ByteStepsCT img baseAddr ra st tr st') : ByteSteps img baseAddr st st' := by
  induction h with
  | refl _ => exact .refl _
  | step _ hstep _ ih => exact .step (byteStepCT_to_byteStepRel hstep) ih
#assert_std3 ByteStepsCT.toByteSteps

/-- Compatibility with `Eventually (byteStep1 ...)`: every terminating `byteSem` derivation
ending at `ra` (outside the image) admits a concrete `ByteStepsCT` trace satisfying `P`. -/
public theorem byteStepsCT_exists_of_eventually {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra)
    {P : MachineState → Prop} {st₀ : MachineState}
    (hev : Eventually (byteStep1 img baseAddr) (fun st => st.pc = ra ∧ P st) st₀) :
    ∃ tr st', ByteStepsCT img baseAddr ra st₀ tr st' ∧ P st' := by
  induction hev with
  | done st hp => exact ⟨[], st, .refl hp.1, hp.2⟩
  | step st Q hs hcont ih =>
    by_cases hpc : st.pc = ra
    · exact ⟨[], st, .refl hpc,
        byte_eventually_sound_at_ra hra (.step st Q hs hcont) (.refl st) hpc⟩
    · obtain ⟨tr₁, st₁, hct₁, hq⟩ := byteStepCT_exists hs
      obtain ⟨tr₂, st', hct₂, hp⟩ := ih st₁ hq
      exact ⟨tr₁ ++ tr₂, st', .step hpc hct₁ hct₂, hp⟩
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
  obtain ⟨R', hconfB⟩ := hconf.shrink_bound hle hM
  have hev : Eventually (byteStep1 img baseAddr)
      (fun st => st.pc = ra ∧
        ∃ outs : NativeOutputs,
          ArenaReadsOuts st.data.dmem scrBufs abi.outs outs ∧
          post ins ⟨st.data.regs.get64 .rax, outs⟩)
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
      (hwp baseAddr hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB)
  exact byteStepsCT_exists_of_eventually hconf.ra_outside hev
#assert_std3 byteStepsCT_exists_of_spec

/-! ## 4. Direct `stepB` = `Instr.interp` Bridge at Loaded Instruction Indices -/

private theorem byteArray_extract_append_ct (b : ByteArray) {a m c : Nat}
    (ham : a ≤ m) (hmc : m ≤ c) (hc : c ≤ b.size) :
    ByteArray.mk (((b.extract a m).data.toList ++ (b.extract m c).data.toList).toArray) =
      b.extract a c := by
  have hs1 : (b.extract a m).size = m - a := by rw [ByteArray.size_extract]; omega
  have hs2 : (b.extract m c).size = c - m := by rw [ByteArray.size_extract]; omega
  have hs3 : (b.extract a c).size = c - a := by rw [ByteArray.size_extract]; omega
  apply ByteArray.ext
  apply Array.ext
  · change ((b.extract a m).data.toList ++ (b.extract m c).data.toList).length =
      (b.extract a c).size
    rw [List.length_append]
    change (b.extract a m).size + (b.extract m c).size = _
    omega
  · intro i hiL hiR
    have hiR' : i < (b.extract a c).size := hiR
    rw [List.getElem_toArray, List.getElem_append]
    have h2 : (b.extract a c).data[i] = b[a + i]'(by omega) := by
      change (b.extract a c)[i] = b[a + i]'(by omega)
      exact ByteArray.getElem_extract hiR'
    rw [h2]
    split
    · next hlt =>
      have hlt' : i < (b.extract a m).size := by
        change i < (b.extract a m).data.toList.length at hlt
        rwa [Array.length_toList] at hlt
      change (b.extract a m).data.toList[i] = b[a + i]'(by omega)
      rw [Array.getElem_toList]
      exact ByteArray.getElem_extract hlt'
    · next hge =>
      have hge' : (b.extract a m).size ≤ i := by
        change ¬(i < (b.extract a m).data.toList.length) at hge
        rw [Array.length_toList] at hge
        exact Nat.le_of_not_lt hge
      have hl1 : (b.extract a m).data.toList.length = m - a := by
        rw [Array.length_toList]; exact hs1
      have hsub : i - (b.extract a m).data.toList.length < (b.extract m c).size := by omega
      change (b.extract m c).data.toList[i - (b.extract a m).data.toList.length] =
        b[a + i]'(by omega)
      rw [Array.getElem_toList]
      have h1 : (b.extract m c)[i - (b.extract a m).data.toList.length] =
          b[m + (i - (b.extract a m).data.toList.length)]'(by omega) :=
        ByteArray.getElem_extract hsub
      change (b.extract m c)[i - (b.extract a m).data.toList.length] = b[a + i]'(by omega)
      rw [h1]
      have hidx : m + (i - (b.extract a m).data.toList.length) = a + i := by omega
      simp only [hidx]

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
      @_root_.Instr.interp (_root_.Executable.labels (@Host.exe h)) ins st.data
        ⟨st.pc, st.pc + Int64.ofNat sz⟩
        (fun data' => .done ⟨data', st.pc + Int64.ofNat sz⟩)
        (fun tgt data' => .done ⟨data', tgt⟩) := by
  let exe := @Host.exe h
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hpk).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hpk).2
  rcases hload.refines_prog with ⟨htotText, _, href⟩
  have hprogLen : (Kraken.Executable.program exe).length = h.prog.length := by
    simp [exe, Host.exe, Kraken.Layout.apply]
  have htotSize : Kraken.Executable.sizeBefore exe h.prog.length = img.text.size :=
    htotText.symm
  have hrefK := href k hklt
  simp only [hdk] at hrefK
  have hszEq : h.layout.size k = h.layout.toSpec.size (.instr ins) k := by
    unfold Kraken.Layout.size Kraken.LayoutSpec.size; rw [hpk]
  rw [← hszEq] at hrefK
  rcases hrefK with ⟨hsz1, hsz15, htailFn⟩
  let sz := h.layout.size k
  have hcProg : (Kraken.Executable.program exe)[k]? =
      some { directive := .instr ins, size := sz } := by
    have hhk := @Host.exe_getElem? h k
    rw [hpk] at hhk
    exact hhk
  have hnoff : Kraken.Executable.sizeBefore exe (k + 1) =
      Kraken.Executable.sizeBefore exe k + sz :=
    Kraken.Executable.sizeBefore_succ exe hcProg
  have hleTot : Kraken.Executable.sizeBefore exe (k + 1) ≤ img.text.size := by
    rw [← htotSize, ← hprogLen]; exact Kraken.Executable.sizeBefore_le_total exe (k + 1)
  let off := Kraken.Executable.sizeBefore exe k
  have hoffSz : off + sz ≤ img.text.size := by omega
  have hoffLt : off < img.text.size := by omega
  have haddrEq : @Host.addrOf h k = baseAddr + Int64.ofNat off := by
    change Kraken.Executable.startAddr exe + Int64.ofNat off = _
    have hs : Kraken.Executable.startAddr exe = baseAddr := hload.layout_start
    rw [hs]
  have hpcBase : st.pc = baseAddr + Int64.ofNat off := hpc.trans haddrEq
  have hfit := hload.fits_addr
  have hpcNat : st.pc.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by
    rw [hpcBase]
    have h1 : (baseAddr + Int64.ofNat off).toBitVec.toNat =
        (baseAddr.toBitVec.toNat + (Int64.ofNat off).toBitVec.toNat) % 2 ^ 64 := by
      simp [Int64.toBitVec_add, BitVec.toNat_add]
    have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
    change (baseAddr + Int64.ofNat off).toBitVec.toNat = baseAddr.toBitVec.toNat + off
    rw [h1, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega
  have hinRange : baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size := by omega
  have hoffDiff : st.pc.toUInt64.toNat - baseAddr.toUInt64.toNat = off := by omega
  have hnoIns : noBareRelLabelInstr ins = true := noBareRelLabelInstr_of_getElem? hno hpk
  let stop := min (off + 15) img.text.size
  have hstop : off + sz ≤ stop := Nat.le_min.mpr ⟨by omega, hoffSz⟩
  have hstopLe : stop ≤ img.text.size := Nat.min_le_right _ _
  have hsliceEq :
      ByteArray.mk (((img.text.extract off (off + sz)).data.toList ++
        (img.text.extract (off + sz) stop).data.toList).toArray) =
        img.text.extract off stop :=
    byteArray_extract_append_ct img.text (Nat.le_add_right off sz) hstop hstopLe
  have htail := htailFn (img.text.extract (off + sz) stop).data.toList
  have haddrEq' : (h.layout.toSpec.apply h.prog).addrOf k =
      baseAddr + Int64.ofNat off := haddrEq
  rw [haddrEq'] at htail
  dsimp only [CodeBlob.mkChecked] at htail
  change XedKrakenDecodeRel
    ((img.text.extract off (off + sz)).data.toList ++
      (img.text.extract (off + sz) stop).data.toList)
    sz ins (baseAddr + Int64.ofNat off) (x64LabelsOf exe) at htail
  obtain ⟨x, dec, hdecX, hdecK, hlenDec, hinterp⟩ :=
    decodeToKraken_of_decodeRel (_root_.Executable.labels exe) hnoIns htail
  rw [hsliceEq] at hdecX
  have hsliceLen : 1 ≤ dec.len ∧ dec.len ≤ (img.text.extract off stop).size := by
    rw [ByteArray.size_extract]; omega
  have hinterp' := hinterp st.data
    (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
    (fun tgt data' => Effects.done ⟨data', tgt⟩)
  rw [← hpcBase] at hinterp'
  have hright :
      stepB img baseAddr st .done =
        (@_root_.Instr.interp (decLabels dec st.pc) dec.instr st.data
          ⟨st.pc, st.pc + Int64.ofNat sz⟩
          (fun data' => Effects.done ⟨data', st.pc + Int64.ofNat sz⟩)
          (fun tgt data' => Effects.done ⟨data', tgt⟩)) := by
    unfold stepB
    dsimp only
    split
    · rw [hoffDiff]
      change (match decodeXed? (img.text.extract off stop) with
        | none => _
        | some x => match decodeToKraken x with
          | none => _
          | some dec => _) = _
      rw [hdecX]
      dsimp only
      rw [hdecK]
      dsimp only
      split
      · simp only [dirClean_of_decodeToKraken hdecK, ↓reduceIte, hlenDec]
      · rename_i hr; exact absurd hsliceLen hr
    · rename_i hr; exact absurd hinRange hr
  exact hright.trans hinterp'
#assert_std3 stepB_eq_instr_interp_of_loaded

/-! ## 5. Single-Access Trace Lockstep Helpers -/

public theorem load_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : Width}
    {ret₁ ret₂ : w.type → MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (d₁.load addr w ret₁))
    (htr₂ : x64EffectsTrace tr₂ st₂' (d₂.load addr w ret₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents false addr (UInt64.ofNat w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents false addr (UInt64.ofNat w.bytes) ++ tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      x64EffectsTrace tr₁' st₁' (ret₁ (.ofInt _ i₁) d₁) ∧
      x64EffectsTrace tr₂' st₂' (ret₂ (.ofInt _ i₂) d₂) := by
  unfold MachineData.load at htr₁ htr₂
  rw [x64EffectsTrace_require_read_access] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩
  rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  cases hl₁ : Mem.loadInt d₁.dmem addr w.bytes with
  | none => rw [hl₁] at hk₁; cases hk₁
  | some i₁ =>
    rw [hl₁] at hk₁
    cases hl₂ : Mem.loadInt d₂.dmem addr w.bytes with
    | none => rw [hl₂] at hk₂; cases hk₂
    | some i₂ =>
      rw [hl₂] at hk₂
      exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, rfl, rfl, hk₁, hk₂⟩

public theorem store_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : Width} {v₁ v₂ : w.type}
    {ret₁ ret₂ : MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (d₁.store addr v₁ ret₁))
    (htr₂ : x64EffectsTrace tr₂ st₂' (d₂.store addr v₂ ret₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents true addr (UInt64.ofNat w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents true addr (UInt64.ofNat w.bytes) ++ tr₂' ∧
      Mem.loadInt d₁.dmem addr w.bytes = some i₁ ∧
      Mem.loadInt d₂.dmem addr w.bytes = some i₂ ∧
      x64EffectsTrace tr₁' st₁'
        (ret₁ { d₁ with dmem := Mem.storeInt d₁.dmem addr w.bytes v₁.toInt }) ∧
      x64EffectsTrace tr₂' st₂'
        (ret₂ { d₂ with dmem := Mem.storeInt d₂.dmem addr w.bytes v₂.toInt }) := by
  unfold MachineData.store at htr₁ htr₂
  rw [x64EffectsTrace_require_write_access] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩
  rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  cases hl₁ : Mem.loadInt d₁.dmem addr w.bytes with
  | none => rw [hl₁] at hk₁; cases hk₁
  | some i₁ =>
    rw [hl₁] at hk₁
    cases hl₂ : Mem.loadInt d₂.dmem addr w.bytes with
    | none => rw [hl₂] at hk₂; cases hk₂
    | some i₂ =>
      rw [hl₂] at hk₂
      exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, rfl, rfl, hk₁, hk₂⟩

public theorem loadAvx_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : AvxWidth} {ca : Bool}
    {ret₁ ret₂ : w.type → MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (d₁.loadAvx addr w ret₁ ca))
    (htr₂ : x64EffectsTrace tr₂ st₂' (d₂.loadAvx addr w ret₂ ca)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents false addr (UInt64.ofNat w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents false addr (UInt64.ofNat w.bytes) ++ tr₂' ∧
      x64EffectsTrace tr₁' st₁' (ret₁ (.ofInt _ i₁) d₁) ∧
      x64EffectsTrace tr₂' st₂' (ret₂ (.ofInt _ i₂) d₂) := by
  unfold MachineData.loadAvx at htr₁ htr₂
  split at htr₁; · cases htr₁
  next hal =>
    simp only [hal, Bool.false_eq_true, ↓reduceIte] at htr₂
    rw [x64EffectsTrace_require_read_access] at htr₁ htr₂
    rcases htr₁ with ⟨tr₁', rfl, hk₁⟩
    rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
    cases hl₁ : Mem.loadInt d₁.dmem addr w.bytes with
    | none => rw [hl₁] at hk₁; cases hk₁
    | some i₁ =>
      rw [hl₁] at hk₁
      cases hl₂ : Mem.loadInt d₂.dmem addr w.bytes with
      | none => rw [hl₂] at hk₂; cases hk₂
      | some i₂ =>
        rw [hl₂] at hk₂
        exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hk₁, hk₂⟩

public theorem storeAvx_trace_lockstep {d₁ d₂ : MachineData}
    {addr : BitVec 64} {w : AvxWidth} {v₁ v₂ : w.type} {ca : Bool}
    {ret₁ ret₂ : MachineData → Effects} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState}
    (htr₁ : x64EffectsTrace tr₁ st₁' (d₁.storeAvx addr v₁ ret₁ ca))
    (htr₂ : x64EffectsTrace tr₂ st₂' (d₂.storeAvx addr v₂ ret₂ ca)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents true addr (UInt64.ofNat w.bytes) ++ tr₁' ∧
      tr₂ = accessEvents true addr (UInt64.ofNat w.bytes) ++ tr₂' ∧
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
    rcases htr₁ with ⟨tr₁', rfl, hk₁⟩
    rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
    cases hl₁ : Mem.loadInt d₁.dmem addr w.bytes with
    | none => rw [hl₁] at hk₁; cases hk₁
    | some i₁ =>
      rw [hl₁] at hk₁
      cases hl₂ : Mem.loadInt d₂.dmem addr w.bytes with
      | none => rw [hl₂] at hk₂; cases hk₂
      | some i₂ =>
        rw [hl₂] at hk₂
        exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, rfl, rfl, hk₁, hk₂⟩

/-! ## 6. Machine Flags, BitVec, Register & Stack-Preservation Helpers -/

/-- Exact agreement on all architecturally read x86-64 status flags (`cf, pf, zf, sf, of`),
deliberately ignoring unread `af`. -/
@[expose] public def FlagsLowEq (f₁ f₂ : StatusFlags) : Prop :=
  f₁.cf = f₂.cf ∧ f₁.pf = f₂.pf ∧ f₁.zf = f₂.zf ∧ f₁.sf = f₂.sf ∧ f₁.of = f₂.of

public theorem condCode_interp_eq_of_flagsLowEq {f₁ f₂ : StatusFlags}
    (h : FlagsLowEq f₁ f₂) (cc : CondCode) : cc.interp f₁ = cc.interp f₂ := by
  rcases h with ⟨hcf, hpf, hzf, hsf, hof⟩
  cases cc <;> simp [CondCode.interp, hcf, hpf, hzf, hsf, hof]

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
    p.upper + c.interp! p = Labels.label l := by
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
