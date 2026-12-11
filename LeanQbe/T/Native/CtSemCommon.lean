module

public import LeanQbe.T.Native.CtTrace
public import LeanQbe.T.Native.CtMem
public import LeanQbe.T.Native.EffectsSem
public import LeanQbe.T.Native.ByteSemCommon
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Constant-Time `byteSem` Trace & Checker Helpers (`LeanQbe.T.Native.CtSemCommon`)

Shared architecture-independent (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.X64`/`Kraken.AArch64`
imports, `<= std3`) leakage-instrumented `byteSem` combinators (`byteStepCTCore`,
`byteStepsCT_exists_of_spec_base`), `require_access` + `Mem.loadInt`/`Mem.storeInt` lockstep
lemmas, slot-environment join, and `CtCheck` whole-program / conforming-call composition
theorems shared by `{Amd64,Arm64}.Native.{CtSem,CtCheck}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open Kraken (Effects MachineState require_access)
open LeanQbe.T

/-! ## 1. Arch-Free Leakage-Instrumented `byteSem` Step Combinators -/

/-- Generic single-step leakage-instrumented transition over `stepBDone`. -/
@[expose] public def byteStepCTCore {Data : Type} {addrW : Nat}
    (stepBDone : CodeImage → Int64 → MachineState Data → Effects Data addrW)
    (img : CodeImage) (baseAddr : Int64) (st : MachineState Data)
    (tr : LeakTrace) (st' : MachineState Data) : Prop :=
  effectsTrace tr st' (stepBDone img baseAddr st)

public theorem byteStepCTCore_to_reach {Data : Type} {addrW : Nat}
    {stepBDone : CodeImage → Int64 → MachineState Data → Effects Data addrW}
    {img : CodeImage} {baseAddr : Int64} {st st' : MachineState Data} {tr : LeakTrace}
    (h : byteStepCTCore stepBDone img baseAddr st tr st') :
    effectsReach st' (stepBDone img baseAddr st) :=
  effectsTrace_to_reach (stepBDone img baseAddr st) h
#assert_std3 byteStepCTCore_to_reach

public theorem byteStepCTCore_sound {Data : Type} {addrW : Nat}
    (stepBDone : CodeImage → Int64 → MachineState Data → Effects Data addrW)
    {img : CodeImage} {baseAddr : Int64} {st st' : MachineState Data}
    {tr : LeakTrace} {P : MachineState Data → Prop}
    (hstep : (stepBDone img baseAddr st).All P)
    (hct : byteStepCTCore stepBDone img baseAddr st tr st') : P st' :=
  effectsTrace_sound (stepBDone img baseAddr st) hstep hct
#assert_std3 byteStepCTCore_sound

public theorem byteStepCTCore_exists {Data : Type} {addrW : Nat}
    (stepBDone : CodeImage → Int64 → MachineState Data → Effects Data addrW)
    {img : CodeImage} {baseAddr : Int64} {st : MachineState Data}
    {P : MachineState Data → Prop}
    (hstep : (stepBDone img baseAddr st).All P) :
    ∃ tr st', byteStepCTCore stepBDone img baseAddr st tr st' ∧ P st' :=
  effectsTrace_exists (stepBDone img baseAddr st) hstep
#assert_std3 byteStepCTCore_exists

/-- Generic totality bridge from `ByteSemWpCoreBase` (`img.Spec byteSem`) to `StepsCT`. -/
public theorem byteStepsCT_exists_of_spec_base {M : NativeMachine} {BaseOk : Int64 → Prop}
    {step1 : CodeImage → Int64 → M.abi.T.mach.State → (M.abi.T.mach.State → Prop) → Prop}
    {stepCT : CodeImage → Int64 → M.abi.T.mach.State → LeakTrace → M.abi.T.mach.State → Prop}
    (hstepEx : ∀ {img baseAddr st Q},
      step1 img baseAddr st Q → ∃ tr st', stepCT img baseAddr st tr st' ∧ Q st')
    (hsoundAtRa : ∀ {img baseAddr ra}, RaOutsideImage baseAddr img.text.size ra →
      ∀ {st} {P : M.abi.T.mach.State → Prop},
        Eventually (step1 img baseAddr) (fun s' => (M.addrEq ▸ M.abi.T.mach.pc s') = ra ∧ P s') st →
        (M.addrEq ▸ M.abi.T.mach.pc st) = ra → P st)
    (hPcEq : ∀ st ra, M.abi.T.mach.pc st = M.toAddr ra ↔ (M.addrEq ▸ M.abi.T.mach.pc st) = ra)
    {img : CodeImage} {dom : NativeDom} {entry : String} {abi : NativeAbi} {post : NativePost}
    (hwpCore : ByteSemWpCoreBase M BaseOk step1 img entry abi dom post)
    {baseAddr : Int64} (hbase : BaseOk baseAddr)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} (hent : img.entry? entry = some off) (hoff : off < img.text.size)
    {ins : NativeInputs} (hdom : dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : M.abi.T.mach.MData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R) :
    ∃ tr st',
      StepsCT (fun st => M.addrEq ▸ M.abi.T.mach.pc st) (stepCT img baseAddr) ra
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) tr st' ∧
      ∃ outs : NativeOutputs,
        ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs outs ∧
        post ins ⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩ := by
  rcases hwpCore with ⟨_, bound, hle, hM, _, hwp⟩
  exact stepsCT_exists_of_returnPost (M := M) (step1 := step1) (stepCT := stepCT)
    hle hM hconf hstepEx (hsoundAtRa hconf.ra_outside) (fun st => hPcEq st ra)
    (fun R' hconfB => hwp baseAddr hbase hfit off hent hoff ins hdom inBufs scrBufs s ra R' hconfB)
#assert_std3 byteStepsCT_exists_of_spec_base

/-! ## 2. Shared `require_access` + `Mem.loadInt` / `Mem.storeInt` Trace Lockstep Lemmas -/

/-- Lockstep unpacker for any read `Effects` tree gated by `require_access .require_read_access`
followed by `Mem.loadInt`. -/
public theorem read_loadInt_trace_lockstep {Data : Type} {m₁ m₂ : Mem 64}
    {addr : BitVec 64} {byteLen : Nat} {fail₁ fail₂ : Effects Data 64}
    {k₁ k₂ : Int → Effects Data 64} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState Data}
    (hf₁ : ∀ {tr s}, ¬ effectsTrace tr s fail₁)
    (hf₂ : ∀ {tr s}, ¬ effectsTrace tr s fail₂)
    (htr₁ : effectsTrace tr₁ st₁'
      (require_access .require_read_access addr (BitVec.ofNat 64 byteLen) fun () =>
        match Mem.loadInt m₁ addr byteLen with | some i => k₁ i | none => fail₁))
    (htr₂ : effectsTrace tr₂ st₂'
      (require_access .require_read_access addr (BitVec.ofNat 64 byteLen) fun () =>
        match Mem.loadInt m₂ addr byteLen with | some i => k₂ i | none => fail₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents false addr (BitVec.ofNat 64 byteLen) ++ tr₁' ∧
      tr₂ = accessEvents false addr (BitVec.ofNat 64 byteLen) ++ tr₂' ∧
      Mem.loadInt m₁ addr byteLen = some i₁ ∧
      Mem.loadInt m₂ addr byteLen = some i₂ ∧
      effectsTrace tr₁' st₁' (k₁ i₁) ∧
      effectsTrace tr₂' st₂' (k₂ i₂) := by
  rw [effectsTrace_require_read_access] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩; rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  obtain ⟨i₁, i₂, hl1, hl2, h1, h2⟩ := loadInt_option_lockstep hk₁ hk₂ hf₁ hf₂
  exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, h1, h2⟩
#assert_std3 read_loadInt_trace_lockstep

/-- Lockstep unpacker for any write `Effects` tree gated by `require_access .require_write_access`
followed by `Mem.loadInt`. -/
public theorem write_loadInt_trace_lockstep {Data : Type} {m₁ m₂ : Mem 64}
    {addr : BitVec 64} {byteLen : Nat} {fail₁ fail₂ : Effects Data 64}
    {k₁ k₂ : Int → Effects Data 64} {tr₁ tr₂ : LeakTrace} {st₁' st₂' : MachineState Data}
    (hf₁ : ∀ {tr s}, ¬ effectsTrace tr s fail₁)
    (hf₂ : ∀ {tr s}, ¬ effectsTrace tr s fail₂)
    (htr₁ : effectsTrace tr₁ st₁'
      (require_access .require_write_access addr (BitVec.ofNat 64 byteLen) fun () =>
        match Mem.loadInt m₁ addr byteLen with | some i => k₁ i | none => fail₁))
    (htr₂ : effectsTrace tr₂ st₂'
      (require_access .require_write_access addr (BitVec.ofNat 64 byteLen) fun () =>
        match Mem.loadInt m₂ addr byteLen with | some i => k₂ i | none => fail₂)) :
    ∃ (tr₁' tr₂' : LeakTrace) (i₁ i₂ : Int),
      tr₁ = accessEvents true addr (BitVec.ofNat 64 byteLen) ++ tr₁' ∧
      tr₂ = accessEvents true addr (BitVec.ofNat 64 byteLen) ++ tr₂' ∧
      Mem.loadInt m₁ addr byteLen = some i₁ ∧
      Mem.loadInt m₂ addr byteLen = some i₂ ∧
      effectsTrace tr₁' st₁' (k₁ i₁) ∧
      effectsTrace tr₂' st₂' (k₂ i₂) := by
  rw [effectsTrace_require_write_access] at htr₁ htr₂
  rcases htr₁ with ⟨tr₁', rfl, hk₁⟩; rcases htr₂ with ⟨tr₂', rfl, hk₂⟩
  obtain ⟨i₁, i₂, hl1, hl2, h1, h2⟩ := loadInt_option_lockstep hk₁ hk₂ hf₁ hf₂
  exact ⟨tr₁', tr₂', i₁, i₂, rfl, rfl, hl1, hl2, h1, h2⟩
#assert_std3 write_loadInt_trace_lockstep

/-! ## 3. Shared `CtCheck` Helpers & Conforming-Call Constant-Time Composition -/

/-- Least upper bound of two stack-slot taint association lists (retaining only public slots). -/
@[expose] public def joinSlots (slotsA slotsB : List (Int64 × Taint)) : List (Int64 × Taint) :=
  slotsA.filterMap fun (off, tA) =>
    let t := Taint.join tA (lookupSlots slotsB off)
    if t.isPub then some (off, t) else none

/-- Construct a standard `CtCheckOps` over `Kraken.MachineState Data`. -/
@[expose, reducible] public def mkKrakenCtCheckOps {Instr Const Env Data Host : Type}
    (dmem : Data → Mem 64)
    (stepCT : CodeImage → Int64 → MachineState Data → LeakTrace → MachineState Data → Prop)
    (LowEq : BitVec 64 → List (BitVec 64) → Int64 → Env → Data → Data → Prop)
    (RetPost : BitVec 64 → List (BitVec 64) → Int64 → Env → Data → Data → Prop)
    (CodeLoaded : CodeImage → Int64 → Host → Prop)
    (ProgClean : CodeImage → Host → Prop)
    (progOf : Host → List (Kraken.Directive Instr Const))
    (addrOf : Host → Nat → Int64)
    (labelOf : Host → Kraken.Label → Int64) :
    CtCheckOps Instr Const Env (MachineState Data) Data Host where
  pc := Kraken.MachineState.pc
  data := Kraken.MachineState.data
  dmem := dmem
  mkState := Kraken.MachineState.mk
  stepCT := stepCT
  LowEq := LowEq
  RetPost := RetPost
  CodeLoaded := CodeLoaded
  ProgClean := ProgClean
  progOf := progOf
  addrOf := addrOf
  labelOf := labelOf

/-- End-to-end `HostsImage` + `ConformingCall` constant-time composition theorem on `byteSem`
over any `CtCheckSound` instance. -/
public theorem conforming_constantTime_of_ctCheck_gen
    {Instr Const Env State : Type} {M : NativeMachine} {topHi : Int}
    {cfg : CtCheckCfg Instr Const Env}
    {O : CtCheckOps Instr Const Env State M.abi.T.mach.MData M.abi.T.mach.Host}
    (A : CtCheckSound topHi cfg O)
    {img : CodeImage} {code : List (Kraken.Directive Instr Const)}
    {hostOf : Int64 → M.abi.T.mach.Host} {abi : NativeAbi}
    {fns : List (CtFnSpecGen Env)} {fn : CtFnSpecGen Env} {ofNativeAbi : NativeAbi → Env}
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      code <+: O.progOf (hostOf base) ∧ O.CodeLoaded img base (hostOf base))
    (hclean : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      O.ProgClean img (hostOf base))
    (hct : ctCheckProgGen cfg abi.scratch.toList fns code = true)
    (hfnMem : fn ∈ fns)
    (henv : fn.entryEnv = ofNativeAbi abi)
    {baseAddr ra : Int64} (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {off : Nat} (hent : img.entry? fn.name = some off)
    {ins₁ : NativeInputs} {inBufs₁ scrBufs : List (BitVec 64 × List UInt8)}
    {s₁ s₂ : M.abi.T.mach.MData} {R₁ : Mem 64 → Prop} {sp₀ : BitVec 64}
    (hconf₁ : ConformingCall M img baseAddr abi ins₁ inBufs₁ scrBufs s₁ ra maxNativeStack R₁)
    (hdisj : StackScrDisjoint topHi sp₀ scrBufs)
    (hlowAbi : O.LowEq sp₀ (scrBufs.map Prod.fst) ra (ofNativeAbi abi) s₁ s₂)
    {tr₁ tr₂ : LeakTrace} {st₁' st₂' : State}
    (hsteps₁ : StepsCT O.pc (O.stepCT img baseAddr) ra
      (O.mkState s₁ (baseAddr + Int64.ofNat off)) tr₁ st₁')
    (hsteps₂ : StepsCT O.pc (O.stepCT img baseAddr) ra
      (O.mkState s₂ (baseAddr + Int64.ofNat off)) tr₂ st₂') :
    tr₁ = tr₂ := by
  obtain ⟨hpref, hload⟩ := hhost baseAddr hfit
  have hct' : ctCheckProgGen cfg (scrBufs.map (fun b => b.2.length)) fns code = true := by
    rwa [scrSizes_eq_of_matchesScratch_gen hconf₁.matches_scratch]
  have hlow : O.LowEq sp₀ (scrBufs.map Prod.fst) ra fn.entryEnv s₁ s₂ := henv ▸ hlowAbi
  exact byteSem_constantTime_of_ctCheck_prefix_gen A hpref hload (hclean baseAddr hfit)
    hconf₁.ra_outside hdisj hct' hfnMem hent hlow hsteps₁ hsteps₂
#assert_std3 conforming_constantTime_of_ctCheck_gen

end LeanQbe.T.Native
