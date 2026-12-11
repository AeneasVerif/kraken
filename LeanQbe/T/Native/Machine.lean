module

public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.Image
public import LeanQbe.T.Native.CertBridge
public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.CodeLayout
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.MainCertInlineProof

/-!
# Arch-Free Generic Machine Bridge (`LeanQbe.T.Native.Machine`)

Pure, ISA-independent (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.X64`/`Kraken.AArch64` imports, `0`
`@[extern]`/`unsafe`, `<= std3`) machine-semantics bridge shared by both
`LeanQbe.T.Amd64.AsmV2.NativeBridge` / `Amd64.Native.Realize` and
`LeanQbe.T.Arm64.AsmV2.NativeBridge` / `Arm64.Native.Realize`:

- `Steps`, `eventually_exists_steps`, `directivesAtAddress_eq_nil_of_ra_outside`, and
  `eventually_sound_at_ra`: generic multi-step operational trace closure and `Eventually` soundness.
- `ImageOk`: shared loader-level image validity (`size_lt`, `entry_ok`, `of_checkValid`,
  `of_checkValidNat`).
- `NativeMachine`, `LoadedOk`, `ConformingCall`, `ReturnPost`: small arch-free machine interface
  over `BenchAbi`.
- `NativeMachine.hostNativeSem` & `NativeMachine.universalNativeSem`: THE single audited host and
  universal `NativeSem` constructions (with `wp_mono`, `wp_sound`, `wp_total`, supporting output
  buffers via `ArenaReadsOuts` and `NativeObs`).
- `NativeMachine.hostSpec_of_fnSpec`, `linkedCert_native_spec`, `linkedCertScc_native_spec`,
  `spec_of_nativeFnSpec`, `realize`, `realizeLinked`: generic compiler-certificate lifting and
  `Realization` constructors for arity `≤ 6` all-`i64` ABIs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.BenchmarkCertKit

/-! ## 1. Generic Operational Trace Relations & `Eventually` Soundness -/

/-- Multi-step operational trace relation (`stepRel*`) over an arbitrary step relation. -/
public inductive Steps {E S : Type} (stepRel : E → S → S → Prop) (e : E) : S → S → Prop where
  | refl (st : S) : Steps stepRel e st st
  | step {st st₁ st₂ : S} :
      stepRel e st st₁ → Steps stepRel e st₁ st₂ → Steps stepRel e st st₂

/-- Per-input operational totality: every `Eventually (step1 e) P st₀` proof yields at least one
concrete `Steps` trace ending in a state satisfying `P`. -/
public theorem eventually_exists_steps {E S : Type}
    {step1 : E → S → (S → Prop) → Prop} {stepRel : E → S → S → Prop}
    (hexists : ∀ {e s P}, step1 e s P → ∃ st', stepRel e s st' ∧ P st')
    {e : E} {P : S → Prop} {st₀ : S} (hev : Eventually (step1 e) P st₀) :
    ∃ st', Steps stepRel e st₀ st' ∧ P st' := by
  induction hev with
  | done s hp => exact ⟨s, .refl s, hp⟩
  | step s _ hs _ ih =>
    obtain ⟨m, hr, hmid⟩ := hexists hs
    obtain ⟨st', hsteps, hp⟩ := ih m hmid
    exact ⟨st', .step hr hsteps, hp⟩

private theorem dropWhile_eq_nil_of_forall {α : Type _} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true) → xs.dropWhile p = []
  | [], _ => rfl
  | x :: xs, hall => by
    have hx : p x = true := hall x List.mem_cons_self
    simp only [List.dropWhile_cons, hx, ↓reduceIte]
    exact dropWhile_eq_nil_of_forall p xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))

/-- If `exe` starts at `baseAddr` with total byte size `sz` fitting in `2^64` and `ra` lies
strictly outside `[baseAddr, baseAddr + sz]`, then `exe.directivesAtAddress ra = []`. -/
public theorem directivesAtAddress_eq_nil_of_ra_outside {Instr Const : Type}
    (exe : Kraken.Executable Instr Const) (baseAddr : Int64) (sz : Nat)
    (hstart : exe.startAddr = baseAddr)
    (htot : exe.sizeBefore exe.program.length = sz)
    (hfit : baseAddr.toUInt64.toNat + sz < 2 ^ 64)
    {ra : Int64} (hra : RaOutsideImage baseAddr sz ra) :
    exe.directivesAtAddress ra = [] := by
  have hall : ∀ x ∈ exe.withAddresses, decide (x.addr ≠ ra) = true := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
    have hget := Kraken.Executable.getElem?_withAddresses_mk exe.program exe.startAddr k
    have hget' : exe.withAddresses[k]? = some x := by
      rw [List.getElem?_eq_getElem hk, hxk]
    rw [hget'] at hget
    cases hp : exe.program[k]? with
    | none => rw [hp] at hget; cases hget
    | some c =>
      rw [hp] at hget; simp only [Option.map_some, Option.some.injEq] at hget
      have haddr : x.addr = baseAddr + Int64.ofNat (exe.sizeBefore k) := by
        rw [hget]
        change exe.startAddr + Int64.ofNat (exe.sizeBefore k) = _
        rw [hstart]
      have hle : exe.sizeBefore k ≤ sz := by
        rw [← htot]; exact exe.sizeBefore_le_total k
      have hnat : x.addr.toUInt64.toNat = baseAddr.toUInt64.toNat + exe.sizeBefore k := by
        rw [haddr]
        have haddNat :
            (baseAddr + Int64.ofNat (exe.sizeBefore k)).toBitVec.toNat =
            (baseAddr.toBitVec.toNat + (Int64.ofNat (exe.sizeBefore k)).toBitVec.toNat) % 2 ^ 64 :=
          by simp [Int64.toBitVec_add, BitVec.toNat_add]
        change (baseAddr + Int64.ofNat (exe.sizeBefore k)).toBitVec.toNat = _
        rw [haddNat, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
        have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
        omega
      refine decide_eq_true fun heq => ?_
      have hn := congrArg (fun v => v.toUInt64.toNat) heq
      rw [hnat] at hn; rcases hra with hlt | hgt <;> omega
  change ((exe.withAddresses.dropWhile (·.addr ≠ ra)).takeWhile (·.addr = ra)).map (·.toSized) =
    []
  rw [dropWhile_eq_nil_of_forall _ _ hall]; rfl

private theorem steps_stutter_of_pc_eq {E S Addr : Type}
    {stepRel : E → S → S → Prop} {pc : S → Addr} {e : E} {ra : Addr}
    (hstutter : ∀ st st', pc st = ra → (stepRel e st st' ↔ st' = st))
    {st st' : S} (hsteps : Steps stepRel e st st') (hpc : pc st = ra) : st' = st := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih => obtain rfl := (hstutter _ _ hpc).mp hs; exact ih hpc

/-- Fundamental operational soundness of `Eventually (step1 e)` against `Steps`: every
operational trace reaching `pc st' = ra` (where `stepRel` stutters at `ra`) satisfies every
`Eventually`-proved postcondition `P`. -/
public theorem eventually_sound_at_ra {E S Addr : Type}
    {step1 : E → S → (S → Prop) → Prop} {stepRel : E → S → S → Prop} {pc : S → Addr}
    (hsound : ∀ {e s st' P}, step1 e s P → stepRel e s st' → P st')
    {e : E} {ra : Addr}
    (hstutter : ∀ st st', pc st = ra → (stepRel e st st' ↔ st' = st))
    {P : S → Prop} {st₀ st' : S}
    (hev : Eventually (step1 e) (fun st => pc st = ra ∧ P st) st₀)
    (hsteps : Steps stepRel e st₀ st') (hpc : pc st' = ra) : P st' := by
  induction hev with
  | done s hp => rw [steps_stutter_of_pc_eq hstutter hsteps hp.1]; exact hp.2
  | step _ _ hs _ ih =>
    cases hsteps with
    | refl => exact ih st' (hsound hs ((hstutter st' st' hpc).mpr rfl)) (.refl st')
    | step hsr hrest => exact ih _ (hsound hs hsr) hrest

public theorem int64_add_ofNat_zero (x : Int64) : x + Int64.ofNat 0 = x := by
  apply Int64.toBitVec_inj.mp
  simp

public theorem mem_takeWhile_pred {α : Type _} (p : α → Bool) {xs : List α} {x : α}
    (hx : x ∈ xs.takeWhile p) : p x = true ∧ x ∈ xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.takeWhile_cons] at hx
    cases hp : p y <;> rw [hp] at hx
    · simp at hx
    · simp only [↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hp, List.mem_cons_self⟩
      · obtain ⟨hpx, hmem⟩ := ih hx
        exact ⟨hpx, List.mem_cons_of_mem _ hmem⟩

public theorem mem_dropWhile_mem {α : Type _} (p : α → Bool) {xs : List α} {x : α}
    (hx : x ∈ xs.dropWhile p) : x ∈ xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.dropWhile_cons] at hx
    cases hp : p y <;> rw [hp] at hx
    · exact hx
    · exact List.mem_cons_of_mem _ (ih hx)

public theorem eventually_pc_eq_of_step_done {S Addr : Type}
    {step1 : S → (S → Prop) → Prop} {pc : S → Addr} {ra : Addr} {P : S → Prop}
    (hP : ∀ st, P st → pc st = ra) :
    ∀ {st : S}, Eventually step1 P st → (∀ {Q}, step1 st Q → Q st) → pc st = ra
  | _, .done _ hp, _ => hP _ hp
  | st, .step _ _ hs hcont, hdone =>
    eventually_pc_eq_of_step_done hP (hcont st (hdone hs)) hdone

public theorem eventually_of_step_sim {S : Type}
    {stepA stepB : S → (S → Prop) → Prop} {P : S → Prop}
    (hsim : ∀ s Q, Eventually stepA P s → stepA s Q → stepB s Q)
    {st₀ : S} (hev : Eventually stepA P st₀) : Eventually stepB P st₀ := by
  induction hev with
  | done s hp => exact .done s hp
  | step s Q hs hcont ih => exact .step s Q (hsim s Q (.step s Q hs hcont) hs) ih

public theorem custom_eventually_exists_steps {S : Type}
    {step1 : S → (S → Prop) → Prop} {stepRel BSteps : S → S → Prop}
    (brefl : ∀ s, BSteps s s)
    (bstep : ∀ {s s₁ s₂}, stepRel s s₁ → BSteps s₁ s₂ → BSteps s s₂)
    (hexists : ∀ {s P}, step1 s P → ∃ st', stepRel s st' ∧ P st')
    {P : S → Prop} {st₀ : S} (hev : Eventually step1 P st₀) :
    ∃ st', BSteps st₀ st' ∧ P st' := by
  have h : ∃ st', Steps (fun (_ : Unit) => stepRel) () st₀ st' ∧ P st' :=
    eventually_exists_steps (step1 := fun _ => step1) (stepRel := fun _ => stepRel)
      (fun hs => hexists hs) hev
  rcases h with ⟨st', hsteps, hp⟩
  refine ⟨st', ?_, hp⟩
  clear hev hp
  induction hsteps with
  | refl s => exact brefl s
  | step hr _ ih => exact bstep hr ih

public theorem custom_eventually_sound_at_ra {S Addr : Type}
    {step1 : S → (S → Prop) → Prop} {stepRel BSteps : S → S → Prop} {pc : S → Addr}
    (toSteps : ∀ {s s'}, BSteps s s' → Steps (fun (_ : Unit) => stepRel) () s s')
    (hsound : ∀ {s st' P}, step1 s P → stepRel s st' → P st')
    {ra : Addr} (hstut : ∀ st st', pc st = ra → (stepRel st st' ↔ st' = st))
    {P : S → Prop} {st₀ st' : S}
    (hev : Eventually step1 (fun st => pc st = ra ∧ P st) st₀)
    (hb : BSteps st₀ st') (hpc : pc st' = ra) : P st' :=
  eventually_sound_at_ra (step1 := fun _ => step1) (stepRel := fun _ => stepRel)
    (fun hs hr => hsound hs hr) hstut hev (toSteps hb) hpc

public theorem steps_transfer_of_eventually {S Addr : Type}
    {step1A : S → (S → Prop) → Prop} {relA rel1 rel2 BSteps1 BSteps2 : S → S → Prop}
    {pc : S → Addr} {ra : Addr} {P : S → Prop}
    (toSteps1 : ∀ {s s'}, BSteps1 s s' → Steps (fun (_ : Unit) => rel1) () s s')
    (b2refl : ∀ s, BSteps2 s s)
    (b2step : ∀ {s s₁ s₂}, rel2 s s₁ → BSteps2 s₁ s₂ → BSteps2 s s₂)
    (hP : ∀ st, P st → pc st = ra)
    (hsoundA : ∀ {s st' Q}, step1A s Q → relA s st' → Q st')
    (hstut1 : ∀ st st', pc st = ra → (rel1 st st' ↔ st' = st))
    (h12 : ∀ {s st'}, Eventually step1A P s → rel1 s st' → rel2 s st')
    (h1A : ∀ {s st'}, Eventually step1A P s → rel1 s st' → relA s st')
    {st₀ st' : S} (hb : BSteps1 st₀ st') (hev : Eventually step1A P st₀) :
    BSteps2 st₀ st' := by
  have hst := toSteps1 hb
  clear hb
  induction hst with
  | refl s => exact b2refl s
  | @step s st₁ st₂ h1 _ ih =>
    have h2 : rel2 s st₁ := h12 hev h1
    have hev₁ : Eventually step1A P st₁ := by
      cases hev with
      | done _ hp =>
        have hstut := (hstut1 _ _ (hP _ hp)).mp h1
        subst hstut; exact .done _ hp
      | step _ Q hs hcont =>
        exact hcont st₁ (hsoundA hs (h1A (.step _ Q hs hcont) h1))
    exact b2step h2 (ih hev₁)

/-! ## 2. Shared Loader-Level `ImageOk` -/

/-- Loader-level validity of `img` for the entry points `exports`: the text is smaller than
`2^63` bytes and every export resolves to an in-bounds entry offset. -/
public structure ImageOk (img : CodeImage) (exports : List Sym) : Prop where
  size_lt : img.text.size < 2 ^ 63
  entry_ok : ∀ g ∈ exports, ∃ off, img.entry? g = some off ∧ off < img.text.size

/-- `ImageOk` from the structural validator `CodeImage.checkValid`. -/
public theorem ImageOk.ofCheckValid {img : CodeImage} {exports : List Sym}
    (hsz : img.text.size < 2 ^ 63) (h : img.checkValid exports = .ok img) :
    ImageOk img exports :=
  ⟨hsz, (CodeImage.checkValid_spec _ _ _ h).2.2.2.2.2⟩

/-- `ImageOk` of a `Nat`-literal image from the kernel-fast validator `checkValidNat`. -/
public theorem ImageOk.ofCheckValidNat {arch : NativeArch} {n len : Nat}
    {entries : List (String × Nat)} {exports : List Sym}
    (h : CodeImage.checkValidNat n len entries exports = true) :
    ImageOk (CodeImage.ofNat arch n entries) exports := by
  obtain ⟨hsz, _, hmax, _⟩ := CodeImage.checkValidNat_spec (arch := arch) h
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hsz]; unfold maxCodeImageBytes at hmax; omega
  · obtain ⟨off, hoff, hlt⟩ := CodeImage.checkValidNat_entry (arch := arch) h hg
    exact ⟨off, hoff, hsz ▸ hlt⟩

/-! ## 3. Arch-Free `NativeMachine` Interface, `ConformingCall`, & `ReturnPost` -/

/-- Minimal arch-free machine interface parameterizing the shared `NativeSem` and realization
proofs over a `BenchAbi`. -/
public structure NativeMachine where
  arch : NativeArch
  abi : BenchAbi
  addrEq : abi.T.mach.Addr = Int64
  stepRel : abi.T.mach.Host → abi.T.mach.State → abi.T.mach.State → Prop
  stepRel_sound : ∀ {h s st' P},
    abi.T.mach.step h s P → stepRel h s st' → P st'
  stepRel_exists : ∀ {h s P},
    abi.T.mach.step h s P → ∃ st', stepRel h s st' ∧ P st'
  argsIn_0 : ∀ {s}, abi.T.ArgsIn (as := []) () s
  argsIn_4 : ∀ {s a0 a1 a2 a3},
    abi.argAt 0 s = a0 → abi.argAt 1 s = a1 →
    abi.argAt 2 s = a2 → abi.argAt 3 s = a3 →
    abi.T.ArgsIn (as := [i64, i64, i64, i64]) (a0, a1, a2, a3, ()) s
  shrink_entryFrame : ∀ (s : abi.T.mach.MData) (ra : abi.T.mach.Addr)
    (bound maxStack : Nat), bound ≤ maxStack → maxStack < 2 ^ 64 →
    ∀ m, abi.entryFrame s ra maxStack m → ∃ P_lo, (P_lo ⋆ abi.entryFrame s ra bound) m
  arenaBase : BitVec 64
  arenaBase_fit :
    maxNativeStack ≤ arenaBase.toNat ∧ arenaBase.toNat + maxNativeArenaBytes < 2 ^ 64
  conforming_init : ∀ (img : CodeImage), img.text.size < 2 ^ 63 →
    ∀ (payload : List UInt8), payload.length ≤ maxNativeArenaBytes →
    ∀ (a0 a1 a2 a3 a4 a5 : BitVec 64),
    ∃ (baseAddr : Int64) (s : abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      RaOutsideImage baseAddr img.text.size ra ∧
      abi.stackPre s (addrEq.symm ▸ ra) ∧
      (abi.argAt 0 s = a0 ∧ abi.argAt 1 s = a1 ∧ abi.argAt 2 s = a2 ∧
       abi.argAt 3 s = a3 ∧ abi.argAt 4 s = a4 ∧ abi.argAt 5 s = a5) ∧
      (abi.T.mach.mem s =⋆ Eq (payload.At arenaBase) ⋆
        abi.entryFrame s (addrEq.symm ▸ ra) maxNativeStack ⋆ R)

/-- Cast `a : Int64` to `M.abi.T.mach.Addr` (reduces definitionally when `addrEq = rfl`). -/
@[expose] public def NativeMachine.toAddr (M : NativeMachine) (a : Int64) : M.abi.T.mach.Addr :=
  M.addrEq.symm ▸ a

/-- Minimal properties required of an architecture's `CodeLoaded` predicate. -/
public structure LoadedOk (M : NativeMachine)
    (CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop) : Prop where
  arch_eq : ∀ {img baseAddr h}, CodeLoaded img baseAddr h → img.arch = M.arch
  labels_unique : ∀ {img baseAddr h}, CodeLoaded img baseAddr h → M.abi.T.LabelsUnique h
  entry_label_eq : ∀ {img baseAddr h entry off},
    CodeLoaded img baseAddr h → img.entry? entry = some off →
    M.abi.T.mach.labelAddr h entry = M.toAddr (baseAddr + Int64.ofNat off) ∧
      M.abi.T.Defined h entry
  stutter_of_ra_outside : ∀ {img baseAddr h ra},
    CodeLoaded img baseAddr h → RaOutsideImage baseAddr img.text.size ra →
    ∀ st st', M.abi.T.mach.pc st = M.toAddr ra → (M.stepRel h st st' ↔ st' = st)

/-- Register argument agreement for `abi` over `(inBufs, scrBufs)` on `A : BenchAbi`. -/
@[expose] public def AbiArgsIn (A : BenchAbi) (abi : NativeAbi)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : A.T.mach.MData) : Prop :=
  ∀ (i : Nat) (hi : i < abi.args.size) (h6 : i < 6),
    A.argAt ⟨i, h6⟩ s = evalNativeArg inBufs scrBufs abi.args[i]

/-- Conforming call state matching `LeanQbe.Native.Code.call`, separating read-only `inBufs`
from zero-initialized mutable scratch buffers `scrBufs`. -/
public structure ConformingCall (M : NativeMachine) (img : CodeImage) (baseAddr : Int64)
    (abi : NativeAbi) (ins : NativeInputs) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : M.abi.T.mach.MData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop where
  matches_inputs : ArenaMatchesInputs inBufs ins
  matches_scratch : ArenaMatchesScratch scrBufs abi.scratch
  no_wrap_in : ArenaNoWrap inBufs
  no_wrap_scr : ArenaNoWrap scrBufs
  abi_wf : abi.wellFormed ins.size = true
  ra_outside : RaOutsideImage baseAddr img.text.size ra
  args_in : AbiArgsIn M.abi abi inBufs scrBufs s
  stack_pre : M.abi.stackPre s (M.toAddr ra)
  mem_sep : M.abi.T.mach.mem s =⋆ (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
    M.abi.entryFrame s (M.toAddr ra) bound ⋆ R

/-- Return-state postcondition induced by `Q : NativeObs → Prop`: returns to `ra`, preserves
callee-saved registers and caller frame `R`, restores the stack pointer, reads final scratch
outputs `outs` (`ArenaReadsOuts`), and satisfies `Q ⟨retGpr, outs⟩`. -/
@[expose] public def ReturnPost (M : NativeMachine) (s : M.abi.T.mach.MData) (ra : Int64)
    (bound : Nat) (R : Mem 64 → Prop) (scrBufs : List (BitVec 64 × List UInt8))
    (outsSpec : Array (Nat × Nat)) (Q : NativeObs → Prop) (st : M.abi.T.mach.State) : Prop :=
  M.abi.T.mach.pc st = M.toAddr ra ∧
  M.abi.calleeSavedOk s (M.abi.T.mach.data st) ∧
  M.abi.spRestored s (M.abi.T.mach.data st) ∧
  (∃ outs : NativeOutputs,
    ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs outsSpec outs ∧
    Q ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩) ∧
  ∃ m', M.abi.T.mach.mem (M.abi.T.mach.data st) =⋆ Eq m' ⋆ M.abi.exitFrame s bound ⋆ R

/-- Shrink a conforming call's reserved stack region from `maxStack` down to any `bound ≤ maxStack`
by moving the unused low stack prefix into the caller frame `R`. -/
public theorem ConformingCall.shrink_bound {M : NativeMachine}
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : M.abi.T.mach.MData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R' := by
  let P_arena := arenaMem inBufs ⋆ arenaMem scrBufs
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hconf.mem_sep
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  obtain ⟨P_lo, hsplit⟩ := M.shrink_entryFrame s (M.toAddr ra) bound maxStack hble hM ms hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (P_arena ⋆ (P_lo ⋆ M.abi.entryFrame s (M.toAddr ra) bound)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have hrearr1 : (P_arena ⋆ (P_lo ⋆ M.abi.entryFrame s (M.toAddr ra) bound)) =
      (P_arena ⋆ M.abi.entryFrame s (M.toAddr ra) bound ⋆ P_lo) := by
    rw [sep_comm P_lo (M.abi.entryFrame s (M.toAddr ra) bound), ← sep_assoc]
  have h2 : (P_arena ⋆ M.abi.entryFrame s (M.toAddr ra) bound ⋆ P_lo ⋆ R)
      (M.abi.T.mach.mem s) :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_cast h1 hrearr1, hmR⟩
  have hrearr2 :
      (P_arena ⋆ M.abi.entryFrame s (M.toAddr ra) bound ⋆ P_lo ⋆ R) =
      (P_arena ⋆ M.abi.entryFrame s (M.toAddr ra) bound ⋆ (P_lo ⋆ R)) :=
    sep_assoc (P_arena ⋆ M.abi.entryFrame s (M.toAddr ra) bound) P_lo R
  exact ⟨P_lo ⋆ R, {
    matches_inputs := hconf.matches_inputs
    matches_scratch := hconf.matches_scratch
    no_wrap_in := hconf.no_wrap_in
    no_wrap_scr := hconf.no_wrap_scr
    abi_wf := hconf.abi_wf
    ra_outside := hconf.ra_outside
    args_in := hconf.args_in
    stack_pre := hconf.stack_pre
    mem_sep := sep_cast h2 hrearr2 }⟩

/-- Universal conforming-call builder for any `M : NativeMachine`, any `img` (`text.size < 2^63`
with valid `entry`), any `abi`, and any `ins` with `nativeArenaDom abi maxBytes ins = true`
(`maxBytes ≤ 2^40`). -/
public theorem conformingCall_of_dom (M : NativeMachine)
    {img : CodeImage} {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.text.size)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    {ins : NativeInputs} (hdom : nativeArenaDom abi maxBytes ins = true) :
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R := by
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom; simpa using hx
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs M.arenaBase inList
  let scrPtr0 : BitVec 64 := M.arenaBase + BitVec.ofNat 64 inList.flatten.length
  let scrBufs := layoutBufs scrPtr0 scrList
  let payload : List UInt8 := (inList ++ scrList).flatten
  have hscrFlat : scrList.flatten.length = abi.scratch.toList.sum := by
    rw [list_flatten_length_eq_sum]; simp [scrList, List.map_map, Function.comp_def]
  have hinFlat : inList.flatten.length = (ins.toList.map List.length).sum :=
    list_flatten_length_eq_sum inList
  have hpayLen : payload.length ≤ maxNativeArenaBytes := by
    have hfl : payload.length = inList.flatten.length + scrList.flatten.length := by
      simp [payload, List.flatten_append, List.length_append]
    omega
  let argVal (i : Nat) : BitVec 64 :=
    if h : i < abi.args.size then evalNativeArg inBufs scrBufs abi.args[i] else 0#64
  obtain ⟨baseAddr, s, ra, R, hfit, houtside, hsp, hargs, hmemInit⟩ :=
    M.conforming_init img hsz63 payload hpayLen
      (argVal 0) (argVal 1) (argVal 2) (argVal 3) (argVal 4) (argVal 5)
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At M.arenaBase) := by
    have h1 := layoutBufs_arenaMem M.arenaBase (inList ++ scrList)
      (by change payload.length ≤ 2 ^ 64; unfold maxNativeArenaBytes at hpayLen; omega)
    rwa [layoutBufs_append, arenaMem_append] at h1
  have hmemInit' : M.abi.T.mach.mem s =⋆ Eq (payload.At M.arenaBase) ⋆
      M.abi.entryFrame s (M.toAddr ra) maxNativeStack ⋆ R := hmemInit
  have hmemA : M.abi.T.mach.mem s =⋆ (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      M.abi.entryFrame s (M.toAddr ra) maxNativeStack ⋆ R :=
    sep_mono (fun _ hL => sep_mono (fun _ heq => heq ▸ hpayMem) hL) hmemInit'
  have hscrPtr0 : scrPtr0.toNat = M.arenaBase.toNat + inList.flatten.length := by
    change (M.arenaBase + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfitA := M.arenaBase_fit.2
    unfold maxNativeArenaBytes at hmax hfitA; omega
  refine ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hoffEq, hoffLt, {
    matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
      have h := layoutBufs_getElem_snd M.arenaBase inList i (by simpa [inList] using hi)
      simpa [inBufs, inList] using h⟩
    matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
      have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
      simpa [scrBufs, scrList] using h⟩
    no_wrap_in := layoutBufs_noWrap M.arenaBase inList (by
      have hfitA := M.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
      rw [hscrPtr0]
      have hfitA := M.arenaBase_fit.2
      unfold maxNativeArenaBytes at hmax hfitA; omega)
    abi_wf := habiWf
    ra_outside := houtside
    args_in := fun i hi h6 => by
      match i, h6 with
      | 0, _ => exact hargs.1.trans (dite_eq_left hi)
      | 1, _ => exact hargs.2.1.trans (dite_eq_left hi)
      | 2, _ => exact hargs.2.2.1.trans (dite_eq_left hi)
      | 3, _ => exact hargs.2.2.2.1.trans (dite_eq_left hi)
      | 4, _ => exact hargs.2.2.2.2.1.trans (dite_eq_left hi)
      | 5, _ => exact hargs.2.2.2.2.2.trans (dite_eq_left hi)
    stack_pre := hsp
    mem_sep := hmemA }⟩

/-! ## 4. Shared Operational `NativeSem` & Lifting (`hostNativeSem`, `universalNativeSem`) -/

/-- Host-pinned conforming call-site existence predicate. -/
@[expose] public def HostConfEx (M : NativeMachine) (img : CodeImage) (entry : String)
    (abi : NativeAbi) (domOk : NativeDom) (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxStack R

/-- **Single shared host-pinned operational `NativeSem`** for any `NativeMachine` and
`CodeLoaded` predicate. Supports both return-word and scratch-buffer output observations. -/
@[expose] public def NativeMachine.hostNativeSem (M : NativeMachine)
    (CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop)
    (hLoaded : LoadedOk M CodeLoaded)
    (hostOf : Int64 → M.abi.T.mach.Host) (maxStack : Nat := maxNativeStack) : NativeSem where
  arch := M.arch
  mayReturn := fun img entry abi ins obs =>
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop) (st' : M.abi.T.mach.State),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      CodeLoaded img baseAddr (hostOf baseAddr) ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
      Steps M.stepRel (hostOf baseAddr)
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' ∧
      M.abi.T.mach.pc st' = M.toAddr ra ∧
      M.abi.retGpr (M.abi.T.mach.data st') = obs.rc ∧
      ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs
  wp := fun img entry abi domOk Q =>
    ∃ bound, bound ≤ maxStack ∧ maxStack < 2 ^ 64 ∧
      HostConfEx M img entry abi domOk maxStack ∧
      (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        CodeLoaded img baseAddr (hostOf baseAddr) ∧
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
            Eventually (M.abi.T.mach.step (hostOf baseAddr))
              (ReturnPost M s ra bound R scrBufs abi.outs (Q ins))
              (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨bound, hle, hM, hconfEx, hwp⟩
    refine ⟨bound, hle, hM, hconfEx, fun baseAddr hfit => ?_⟩
    obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
    refine ⟨hload, fun off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
        ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
      (hcall off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins obs ⟨bound, hle, hM, _, hwp⟩ hdom hmay
    rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houtsObs⟩
    obtain ⟨_, hcall⟩ := hwp baseAddr hfit
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    have hev : Eventually (M.abi.T.mach.step (hostOf baseAddr))
        (fun st => M.abi.T.mach.pc st = M.toAddr ra ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs outs ∧
            Q ins ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩)
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    have hstutter := hLoaded.stutter_of_ra_outside hload hconfMax.ra_outside
    obtain ⟨outs', houts', hq⟩ :=
      eventually_sound_at_ra (step1 := M.abi.T.mach.step) M.stepRel_sound hstutter hev hsteps hpc
    have houtsEq : outs' = obs.outs := houts'.unique houtsObs
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houtsEq
    rw [hrc, houtsEq] at hq
    exact hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨bound, hle, hM, hconfEx, hwp⟩ hdom
    obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    obtain ⟨st', hsteps, hpost⟩ := eventually_exists_steps (step1 := M.abi.T.mach.step)
      M.stepRel_exists (hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
    exact ⟨⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩,
      baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

/-- Host-independent conforming call-site existence predicate over `CodeLoaded`. -/
@[expose] public def UniversalConfEx (M : NativeMachine)
    (CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop)
    (img : CodeImage) (entry : String) (abi : NativeAbi)
    (domOk : NativeDom) (maxStack : Nat) : Prop :=
  ∀ ins, domOk ins = true →
    ∃ (baseAddr : Int64) (h : M.abi.T.mach.Host) (off : Nat)
      (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      CodeLoaded img baseAddr h ∧ img.entry? entry = some off ∧ off < img.text.size ∧
      ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxStack R

/-- **Single shared host-independent operational `NativeSem`** universal over all `CodeLoaded`
hosts. -/
@[expose] public def NativeMachine.universalNativeSem (M : NativeMachine)
    (CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop)
    (hLoaded : LoadedOk M CodeLoaded) (maxStack : Nat := maxNativeStack) : NativeSem where
  arch := M.arch
  mayReturn := fun img entry abi ins obs =>
    ∃ (baseAddr : Int64) (h : M.abi.T.mach.Host) (off : Nat)
      (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : M.abi.T.mach.MData) (ra : Int64) (R : Mem 64 → Prop) (st' : M.abi.T.mach.State),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      CodeLoaded img baseAddr h ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      ConformingCall M img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
      Steps M.stepRel h (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) st' ∧
      M.abi.T.mach.pc st' = M.toAddr ra ∧
      M.abi.retGpr (M.abi.T.mach.data st') = obs.rc ∧
      ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st')) scrBufs abi.outs obs.outs
  wp := fun img entry abi domOk Q =>
    ∃ bound, bound ≤ maxStack ∧ maxStack < 2 ^ 64 ∧
      UniversalConfEx M CodeLoaded img entry abi domOk maxStack ∧
      (∀ (baseAddr : Int64) (h : M.abi.T.mach.Host),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        CodeLoaded img baseAddr h →
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
            ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
            Eventually (M.abi.T.mach.step h)
              (ReturnPost M s ra bound R scrBufs abi.outs (Q ins))
              (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))))
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨bound, hle, hM, hconfEx, hwp⟩
    refine ⟨bound, hle, hM, hconfEx, fun baseAddr h hfit hload off hent hoff ins hdom
        inBufs scrBufs s ra R hconf => ?_⟩
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨outs, houts, hp⟩, hmem⟩ =>
        ⟨hpc, hcal, hsp, ⟨outs, houts, himpl ins _ hdom hp⟩, hmem⟩)
      (hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins obs ⟨bound, hle, hM, _, hwp⟩ hdom hmay
    rcases hmay with ⟨baseAddr, h, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrc, houtsObs⟩
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    have hev : Eventually (M.abi.T.mach.step h)
        (fun st => M.abi.T.mach.pc st = M.toAddr ra ∧
          ∃ outs : NativeOutputs,
            ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs outs ∧
            Q ins ⟨M.abi.retGpr (M.abi.T.mach.data st), outs⟩)
        (M.abi.T.mach.mkState s (M.toAddr (baseAddr + Int64.ofNat off))) :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    have hstutter := hLoaded.stutter_of_ra_outside hload hconfMax.ra_outside
    obtain ⟨outs', houts', hq⟩ :=
      eventually_sound_at_ra (step1 := M.abi.T.mach.step) M.stepRel_sound hstutter hev hsteps hpc
    have houtsEq : outs' = obs.outs := houts'.unique houtsObs
    rcases obs with ⟨rc, outs⟩
    dsimp only at hrc houtsEq
    rw [hrc, houtsEq] at hq
    exact hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨bound, hle, hM, hconfEx, hwp⟩ hdom
    obtain ⟨baseAddr, h, off, inBufs, scrBufs, s, ra, R, hfit, hload, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    obtain ⟨st', hsteps, hpost⟩ :=
      eventually_exists_steps (step1 := M.abi.T.mach.step) M.stepRel_exists
        (hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    obtain ⟨hpc, _, _, ⟨outs, houts, _⟩, _⟩ := hpost
    exact ⟨⟨M.abi.retGpr (M.abi.T.mach.data st'), outs⟩,
      baseAddr, h, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpc, rfl, houts⟩

/-- Any operational `Returns` witness on a pinned `hostOf` lifts into `universalNativeSem`. -/
public theorem NativeMachine.hostNativeSem_returns_to_universal {M : NativeMachine}
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} {hostOf : Int64 → M.abi.T.mach.Host}
    {maxStack : Nat} {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (hret : img.Returns (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) entry abi ins obs) :
    img.Returns (M.universalNativeSem CodeLoaded hLoaded maxStack) entry abi ins obs := by
  dsimp only [CodeImage.Returns, NativeMachine.hostNativeSem,
    NativeMachine.universalNativeSem] at hret ⊢
  rcases hret with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st', hfit, hload, hent, hoff, hconf,
    hsteps, hpc, hrc, houts⟩
  exact ⟨baseAddr, hostOf baseAddr, off, inBufs, scrBufs, s, ra, R, st',
    hfit, hload, hent, hoff, hconf, hsteps, hpc, hrc, houts⟩

/-- Any `universalNativeSem` specification refines any `CodeLoaded` `hostOf`. -/
public theorem NativeMachine.universalNativeSem_refines_host {M : NativeMachine}
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} {hostOf : Int64 → M.abi.T.mach.Host}
    {maxStack : Nat} {img : CodeImage} {domOk : NativeDom} {entry : String}
    {abi : NativeAbi} {Q : NativePost}
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      CodeLoaded img baseAddr (hostOf baseAddr))
    (hspec : img.Spec (M.universalNativeSem CodeLoaded hLoaded maxStack) domOk entry abi Q) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) domOk entry abi Q := by
  refine CodeImage.Spec.mono_sem
    (sem₁ := M.universalNativeSem CodeLoaded hLoaded maxStack)
    (sem₂ := M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) rfl ?_ hspec
  intro P ⟨bound, hle, hM, hconfEx, hwp⟩
  refine ⟨bound, hle, hM, fun ins hdom => ?_, fun baseAddr hfit =>
      ⟨hloadAll baseAddr hfit, hwp baseAddr (hostOf baseAddr) hfit (hloadAll baseAddr hfit)⟩⟩
  obtain ⟨baseAddr, _, off, inBufs, scrBufs, s, ra, R, hfit, _, hent, hoff, hconf⟩ :=
    hconfEx ins hdom
  exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconf⟩

/-- Monotonicity of `hostNativeSem` along any strengthening `CodeLoaded₁ → CodeLoaded₂`. -/
public theorem NativeMachine.hostNativeSem_mono_loaded {M : NativeMachine}
    {CL₁ CL₂ : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hL₁ : LoadedOk M CL₁} {hL₂ : LoadedOk M CL₂}
    (himpl : ∀ img baseAddr h, CL₁ img baseAddr h → CL₂ img baseAddr h)
    {hostOf : Int64 → M.abi.T.mach.Host} {maxStack : Nat} {img : CodeImage}
    {domOk : NativeDom} {entry : String} {abi : NativeAbi} {Q : NativePost}
    (hspec : img.Spec (M.hostNativeSem CL₁ hL₁ hostOf maxStack) domOk entry abi Q) :
    img.Spec (M.hostNativeSem CL₂ hL₂ hostOf maxStack) domOk entry abi Q := by
  refine CodeImage.Spec.mono_sem
    (sem₁ := M.hostNativeSem CL₁ hL₁ hostOf maxStack)
    (sem₂ := M.hostNativeSem CL₂ hL₂ hostOf maxStack) rfl ?_ hspec
  intro P ⟨bound, hle, hM, hconfEx, hwp⟩
  exact ⟨bound, hle, hM, hconfEx, fun baseAddr hfit =>
    let ⟨hl, hc⟩ := hwp baseAddr hfit; ⟨himpl img baseAddr (hostOf baseAddr) hl, hc⟩⟩

/-- Generic `FnSpec` -> domain-gated `CodeImage.Spec` lifting theorem for any `NativeMachine`. -/
public theorem NativeMachine.hostSpec_of_fnSpec {M : NativeMachine}
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} {hostOf : Int64 → M.abi.T.mach.Host}
    {maxStack : Nat} {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {as : List Ty} {spec : Spec as [i64]} {bound nX : Nat} {Q : NativePost}
    (hwf : img.WellFormed (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) entry abi)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hbound : bound ≤ maxStack) (hM : maxStack < 2 ^ 64)
    (hconfEx : HostConfEx M img entry abi domOk maxStack)
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      CodeLoaded img baseAddr (hostOf baseAddr) ∧
      M.abi.T.FnSpec (hostOf baseAddr) entry spec bound nX)
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val as, M.abi.T.ArgsIn args s ∧
          spec args m (fun rets m' => ∃ rc outs, rets = (rc, ()) ∧
            ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rc, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) domOk entry abi Q := by
  refine ⟨hwf, hdomAbi, bound, hbound, hM, hconfEx, fun baseAddr hfit => ?_⟩
  obtain ⟨hload, hfn⟩ := hloadAll baseAddr hfit
  refine ⟨hload, fun off hent _ ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  obtain ⟨hlbl, _⟩ := hLoaded.entry_label_eq hload hent
  obtain ⟨m, hm, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  obtain ⟨args, hargs, hspec⟩ := hpre baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
  rw [← hlbl]
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns M.abi (hostOf baseAddr) hfn hspec s (M.toAddr ra) R hargs hconf.stack_pre
      hmEq)
  rintro st ⟨hpc, hcal, hsp, ⟨r, ⟨⟩⟩, m', ⟨rc, outs, heqr, houts, hq⟩, hrets, hmem'⟩
  have hrc : M.abi.retGpr (M.abi.T.mach.data st) = rc := by
    have hr := M.abi.retGpr_eq_of_retsIn hrets
    have heq : r = rc := congrArg Prod.fst heqr
    exact hr.trans heq
  have houtsBig : ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs outs :=
    houts.mono_sep (sep_cast hmem' (sep_assoc (Eq m') (M.abi.exitFrame s bound) R))
  exact ⟨hpc, hcal, hsp, ⟨outs, houtsBig, hrc ▸ hq⟩, m', hmem'⟩

/-- Operational observation constructor for `hostNativeSem`. -/
public theorem NativeMachine.returns_of_eventually {M : NativeMachine}
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} {hostOf : Int64 → M.abi.T.mach.Host}
    {maxStack : Nat} {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {obs : NativeObs}
    (baseAddr₀ : Int64) (hfit₀ : baseAddr₀.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hload : CodeLoaded img baseAddr₀ (hostOf baseAddr₀))
    (off : Nat) (hent : img.entry? entry = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : M.abi.T.mach.MData) (ra : Int64)
    (R : Mem 64 → Prop)
    (hconf : ConformingCall M img baseAddr₀ abi ins inBufs scrBufs s ra maxStack R)
    (hev : Eventually (M.abi.T.mach.step (hostOf baseAddr₀))
      (fun st => M.abi.T.mach.pc st = M.toAddr ra ∧
        M.abi.retGpr (M.abi.T.mach.data st) = obs.rc ∧
        ArenaReadsOuts (M.abi.T.mach.mem (M.abi.T.mach.data st)) scrBufs abi.outs obs.outs)
      (M.abi.T.mach.mkState s (M.toAddr (baseAddr₀ + Int64.ofNat off)))) :
    img.Returns (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) entry abi ins obs := by
  obtain ⟨st', hsteps, hpc, hrc, houts⟩ :=
    eventually_exists_steps (step1 := M.abi.T.mach.step) M.stepRel_exists hev
  exact ⟨baseAddr₀, off, inBufs, scrBufs, s, ra, R, st',
    hfit₀, hload, hent, hoff, hconf, hsteps, hpc, hrc, houts⟩

/-! ## 5. Generic Certificate Lifting & `Realization` Builders -/

private theorem fnSpec_cast_rs {T : Target} {h : T.mach.Host} {nm : Sym} {as rs : List Ty}
    {bound nX : Nat} {S : Spec as rs} (heq : rs = [i64])
    (hs : T.FnSpec h nm S bound nX) : T.FnSpec h nm (heq ▸ S) bound nX := by
  subst heq; exact hs

private theorem spec_cast_rs {as rs : List Ty} {S : Spec as rs}
    (heq : rs = [i64]) {args : Tup Val as} {m : Mem 64}
    {scrBufs : List (BitVec 64 × List UInt8)} {outsSpec : Array (Nat × Nat)} {Q : NativeObs → Prop}
    (hs : S args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
        rets = (heq ▸ (rv, ()) : Tup Val rs) ∧
        ArenaReadsOuts m' scrBufs outsSpec outs ∧ Q ⟨rv, outs⟩)
      (fun _ _ _ _ => False)) :
    (heq ▸ S) args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
        rets = (rv, ()) ∧ ArenaReadsOuts m' scrBufs outsSpec outs ∧ Q ⟨rv, outs⟩)
      (fun _ _ _ _ => False) := by
  subst heq; exact hs

/-- Generic composition lifting a closed `LinkedCert` onto `CodeImage.Spec`. -/
public theorem NativeMachine.linkedCert_native_spec {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} {hostOf : Int64 → M.abi.T.mach.Host}
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert M.abi.T M.abi.L M.abi.lt M.abi.hcl mod [] [] nX maxBound)
    {img : CodeImage}
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      CodeLoaded img baseAddr (hostOf baseAddr) ∧
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf baseAddr)) 0)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns)
    {maxStack : Nat} (hbound : cert.bound f.name ≤ maxStack) (hM : maxStack < 2 ^ 64)
    {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    (hwf : img.WellFormed (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) f.name abi)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hconfEx : HostConfEx M img f.name abi domOk maxStack)
    (hleg : M.abi.lt.legalSig f.rs = [i64])
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      ConformingCall M img baseAddr abi ins inBufs scrBufs s ra (cert.bound f.name) R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val (M.abi.lt.legalSig f.as), M.abi.T.ArgsIn args s ∧
          legalEnv M.abi.lt (Env.ofModule mod Γ) f.name
            (M.abi.lt.legalSig f.as) (M.abi.lt.legalSig f.rs)
            args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
              rets = (hleg ▸ (rv, ()) : Tup Val (M.abi.lt.legalSig f.rs)) ∧
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rv, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) domOk f.name abi Q := by
  let specOrig : Spec (M.abi.lt.legalSig f.as) (M.abi.lt.legalSig f.rs) :=
    legalEnv M.abi.lt (Env.ofModule mod Γ) f.name
      (M.abi.lt.legalSig f.as) (M.abi.lt.legalSig f.rs)
  refine M.hostSpec_of_fnSpec (as := M.abi.lt.legalSig f.as) (spec := hleg ▸ specOrig)
    (nX := nX) hwf hdomAbi hbound hM hconfEx ?_ ?_
  · intro baseAddr hfit
    obtain ⟨hload, hc⟩ := hloadAll baseAddr hfit
    exact ⟨hload, fnSpec_cast_rs hleg (cert.fnSpec _ Γ 0 hc (hLoaded.labels_unique hload)
      hacyc hwfFns hwp (fun _ hx => nomatch hx)
      ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩ (fun _ hx => nomatch hx) hf).2⟩
  · intro baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
    obtain ⟨args, hargs, hsp⟩ := hpre baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
    exact ⟨args, hargs, spec_cast_rs hleg hsp⟩

private theorem mem_chunk_of_mem_scc {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {f : Fn} :
    ∀ {chunks : List (Chunk T lt exits nX)},
      f ∈ sccChunksFns chunks → ∃ c ∈ chunks, f ∈ c.fns
  | [], h => by simp [sccChunksFns] at h
  | c₀ :: cs, h => by
    dsimp only [sccChunksFns] at h
    rcases List.mem_append.mp h with h0 | hcs
    · exact ⟨c₀, List.mem_cons_self, h0⟩
    · obtain ⟨c', hc', hfc'⟩ := mem_chunk_of_mem_scc hcs
      exact ⟨c', List.mem_cons_of_mem _ hc', hfc'⟩

/-- Generic composition lifting a closed `LinkedCertScc` onto `CodeImage.Spec`. -/
public theorem NativeMachine.linkedCertScc_native_spec {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} {hostOf : Int64 → M.abi.T.mach.Host}
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc M.abi.T M.abi.L M.abi.lt M.abi.hcl mod [] [] nX maxBound [])
    {img : CodeImage}
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      CodeLoaded img baseAddr (hostOf baseAddr) ∧
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf baseAddr)) 0)
    (hwfFns : ∀ f ∈ mod.fns, f.Wf)
    {f : Fn} (hf : f ∈ mod.fns)
    {maxStack : Nat} (hbound : cert.bound f.name ≤ maxStack) (hM : maxStack < 2 ^ 64)
    {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    (hwf : img.WellFormed (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) f.name abi)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hconfEx : HostConfEx M img f.name abi domOk maxStack)
    (hleg : M.abi.lt.legalSig f.rs = [i64])
    (hpre : ∀ baseAddr ins, domOk ins = true → ∀ inBufs scrBufs s ra R,
      ConformingCall M img baseAddr abi ins inBufs scrBufs s ra (cert.bound f.name) R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val (M.abi.lt.legalSig f.as), M.abi.T.ArgsIn args s ∧
          legalEnv M.abi.lt (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False))) f.name
            (M.abi.lt.legalSig f.as) (M.abi.lt.legalSig f.rs)
            args m (fun rets m' => ∃ (rv : BitVec 64) (outs : NativeOutputs),
              rets = (hleg ▸ (rv, ()) : Tup Val (M.abi.lt.legalSig f.rs)) ∧
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ Q ins ⟨rv, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxStack) domOk f.name abi Q := by
  let specOrig : Spec (M.abi.lt.legalSig f.as) (M.abi.lt.legalSig f.rs) :=
    legalEnv M.abi.lt (Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False))) f.name
      (M.abi.lt.legalSig f.as) (M.abi.lt.legalSig f.rs)
  refine M.hostSpec_of_fnSpec (as := M.abi.lt.legalSig f.as) (spec := hleg ▸ specOrig)
    (nX := nX) hwf hdomAbi hbound hM hconfEx ?_ ?_
  · intro baseAddr hfit
    obtain ⟨hload, hc⟩ := hloadAll baseAddr hfit
    refine ⟨hload, ?_⟩
    have hp := checkLinkSccList_parts cert.linkCheck
    have hnd :
        ((sccChunksFns cert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
      simpa using (List.nodup_append.mp hp.2.2.2.2.1).1
    obtain ⟨c, hcin, hfcin⟩ := mem_chunk_of_mem_scc (cert.fns_eq ▸ hf)
    have hfn := (linkChunks_fnSpec (hostOf baseAddr) [] [] (fun _ _ _ _ _ _ _ => False)
      cert.chunks 0 hc (hLoaded.labels_unique hload) hp.1 cert.callsCheck hnd
      (fun g hg => hwfFns g (cert.fns_eq ▸ hg)) (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hp.2.1
      (fun _ hx => nomatch hx) c hcin f hfcin).2
    rw [← cert.bound_eq_chunk hcin (List.mem_map_of_mem hfcin)] at hfn
    exact fnSpec_cast_rs hleg hfn
  · intro baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
    obtain ⟨args, hargs, hsp⟩ := hpre baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
    exact ⟨args, hargs, spec_cast_rs hleg hsp⟩

/-- If `M.abi.argAt` holds `evalNativeArg inBufs scrBufs l[i]` for `l.length ≤ 6`, then
`M.abi.T.ArgsIn (as := nativeSig l) (nativeArgs inBufs scrBufs l) s`. -/
public theorem NativeMachine.argsIn_nativeArgs (M : NativeMachine)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : M.abi.T.mach.MData} :
    ∀ (l : List NativeArg), l.length ≤ 6 →
      (∀ (i : Nat) (hi : i < l.length) (h6 : i < 6),
        M.abi.argAt ⟨i, h6⟩ s = evalNativeArg inBufs scrBufs l[i]) →
      M.abi.T.ArgsIn (as := nativeSig l) (nativeArgs inBufs scrBufs l) s
  | [], _, _ => M.argsIn_0
  | [_], _, h => M.abi.argsIn_1 (h 0 (by simp) (by decide))
  | [_, _], _, h => M.abi.argsIn_2 (h 0 (by simp) (by decide)) (h 1 (by simp) (by decide))
  | [_, _, _], _, h => M.abi.argsIn_3 (h 0 (by simp) (by decide))
      (h 1 (by simp) (by decide)) (h 2 (by simp) (by decide))
  | [_, _, _, _], _, h => M.argsIn_4 (h 0 (by simp) (by decide))
      (h 1 (by simp) (by decide)) (h 2 (by simp) (by decide)) (h 3 (by simp) (by decide))
  | [_, _, _, _, _], _, h => M.abi.argsIn_5 (h 0 (by simp) (by decide))
      (h 1 (by simp) (by decide)) (h 2 (by simp) (by decide)) (h 3 (by simp) (by decide))
      (h 4 (by simp) (by decide))
  | [_, _, _, _, _, _], _, h => M.abi.argsIn_6 (h 0 (by simp) (by decide))
      (h 1 (by simp) (by decide)) (h 2 (by simp) (by decide)) (h 3 (by simp) (by decide))
      (h 4 (by simp) (by decide)) (h 5 (by simp) (by decide))
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, hlen, _ => absurd hlen (by simp)

/-- A conforming call passes `nativeArgs inBufs scrBufs abi.args.toList` in the argument registers
for every ABI with at most six arguments. -/
public theorem ConformingCall.argsIn_nativeArgs {M : NativeMachine}
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    {s : M.abi.T.mach.MData} {ra : Int64} {bound : Nat} {R : Mem 64 → Prop}
    (hconf : ConformingCall M img baseAddr abi ins inBufs scrBufs s ra bound R)
    (hscr : abi.scratchWellFormed = true) :
    M.abi.T.ArgsIn (as := nativeSig abi.args.toList)
      (nativeArgs inBufs scrBufs abi.args.toList) s := by
  have hlen : abi.args.toList.length ≤ 6 := by
    have hs := NativeAbi.scratchWellFormed_size_le hscr
    simpa using hs
  refine M.argsIn_nativeArgs abi.args.toList hlen fun i hi h6 => ?_
  have hi' : i < abi.args.size := by simpa using hi
  exact hconf.args_in i hi' h6

/-- Generic `spec_of_nativeFnSpec`: lifts a machine-level `FnSpec` of `U.nativeSpec` on every
loaded host and a `QbeCallSpec` to `CodeImage.Spec` under `M.hostNativeSem`. -/
public theorem NativeMachine.spec_of_nativeFnSpec {M : NativeMachine}
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} {U : QbeUnit} {img : CodeImage} {exports : List Sym}
    (himg : ImageOk img exports) {hostOf : Int64 → M.abi.T.mach.Host} {bound nX : Nat}
    (hbound : bound ≤ maxNativeStack)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post)
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      CodeLoaded img base (hostOf base) ∧
      M.abi.T.FnSpec (hostOf base) fn (U.nativeSpec fn abi.args.toList) bound nX) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) dom fn abi post := by
  have hent := himg.entry_ok fn hfn
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    have hsz := himg.size_lt
    change 0x400000 + img.text.size < 2 ^ 64; omega
  have hwf : img.WellFormed (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) fn abi :=
    ⟨hLoaded.arch_eq (hhost _ hfit0).1, hent, h.scratchWellFormed⟩
  refine M.hostSpec_of_fnSpec (as := nativeSig abi.args.toList)
    (spec := U.nativeSpec fn abi.args.toList) (nX := nX) hwf
    (fun _ hdom => h.abi_wellFormed_of_dom hdom) hbound (by unfold maxNativeStack; omega)
    (fun _ hdom => conformingCall_of_dom M himg.size_lt hent (Nat.le_refl _)
      (h.arenaDom_of_dom hdom)) hhost ?_
  intro baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
  exact ⟨nativeArgs inBufs scrBufs abi.args.toList,
    hconf.argsIn_nativeArgs h.scratchWellFormed,
    h.nativeSpec hdom hconf.matches_inputs hconf.matches_scratch hconf.no_wrap_in
      hconf.no_wrap_scr hm _⟩

/-- Generic `spec_of_linkedCertScc`. -/
public theorem NativeMachine.spec_of_linkedCertScc {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc M.abi.T M.abi.L M.abi.lt M.abi.hcl U.mod [] [] nX maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → M.abi.T.mach.Host}
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf base)) 0 ∧
      CodeLoaded img base (hostOf base))
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) dom fn abi post := by
  obtain ⟨body, hmem, _⟩ := id h
  refine M.spec_of_nativeFnSpec himg (nX := nX) (Nat.le_trans (cert.bound_le_max fn) hmax) hfn h
    fun base hfit => ?_
  obtain ⟨hc, hload⟩ := hhost base hfit
  exact ⟨hload, fnSpec_native_of_linkedCertScc U cert hacyc M.abi.legalSig_i64 (hostOf base) hc
    (hLoaded.labels_unique hload) hmem⟩

/-- Generic `spec_of_linkedCert`. -/
public theorem NativeMachine.spec_of_linkedCert {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert M.abi.T M.abi.L M.abi.lt M.abi.hcl U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → M.abi.T.mach.Host}
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf base)) 0 ∧
      CodeLoaded img base (hostOf base))
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) dom fn abi post := by
  obtain ⟨body, hmem, _⟩ := id h
  refine M.spec_of_nativeFnSpec himg (nX := nX) (Nat.le_trans (cert.bound_le_max fn) hmax) hfn h
    fun base hfit => ?_
  obtain ⟨hc, hload⟩ := hhost base hfit
  exact ⟨hload, fnSpec_native_of_linkedCert U cert (moduleOk_parts U.modOk).1
    M.abi.legalSig_i64 (hostOf base) hc (hLoaded.labels_unique hload) hmem⟩

/-- Generic `Realization` builder from an all-acyclic `LinkedCertScc`. -/
@[expose] public def NativeMachine.realize {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc M.abi.T M.abi.L M.abi.lt M.abi.hcl U.mod [] [] nX maxBound [])
    (hacyc : cert.AllAcyc) (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → M.abi.T.mach.Host)
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf base)) 0 ∧
      CodeLoaded img base (hostOf base)) :
    Realization (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) U where
  image := img
  exports := exports
  lift := fun hfn h => M.spec_of_linkedCertScc U cert hacyc hmax himg hhost hfn h

/-- Generic `Realization` builder from an acyclic `LinkedCert`. -/
@[expose] public def NativeMachine.realizeLinked {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert M.abi.T M.abi.L M.abi.lt M.abi.hcl U.mod [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → M.abi.T.mach.Host)
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf base)) 0 ∧
      CodeLoaded img base (hostOf base)) :
    Realization (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) U where
  image := img
  exports := exports
  lift := fun hfn h => M.spec_of_linkedCert U cert hmax himg hhost hfn h

/-- Generic `spec_of_linkedCert` over a plan-inlined module `U.mod.inlinePlan plan`. -/
public theorem NativeMachine.spec_of_linkedCert_inlinePlan {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} (U : QbeUnit) (plan : InlPlan) {nX maxBound : Nat}
    (cert : LinkedCert M.abi.T M.abi.L M.abi.lt M.abi.hcl (U.mod.inlinePlan plan) [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    {img : CodeImage} {exports : List Sym} (himg : ImageOk img exports)
    {hostOf : Int64 → M.abi.T.mach.Host}
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf base)) 0 ∧
      CodeLoaded img base (hostOf base))
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (h : QbeCallSpec U fn abi dom post) :
    img.Spec (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) dom fn abi post := by
  obtain ⟨body, hmem, _⟩ := id h
  refine M.spec_of_nativeFnSpec himg (nX := nX) (Nat.le_trans (cert.bound_le_max fn) hmax) hfn h
    fun base hfit => ?_
  obtain ⟨hc, hload⟩ := hhost base hfit
  exact ⟨hload, fnSpec_native_of_linkedCert_inlinePlan U plan cert
    M.abi.legalSig_i64 (hostOf base) hc (hLoaded.labels_unique hload) hmem⟩

/-- Generic `Realization` builder from an acyclic `LinkedCert` over `U.mod.inlinePlan plan`. -/
@[expose] public def NativeMachine.realizeLinked_inlinePlan {M : NativeMachine} [PostPairOk M.abi.T]
    {CodeLoaded : CodeImage → Int64 → M.abi.T.mach.Host → Prop}
    {hLoaded : LoadedOk M CodeLoaded} (U : QbeUnit) (plan : InlPlan) {nX maxBound : Nat}
    (cert : LinkedCert M.abi.T M.abi.L M.abi.lt M.abi.hcl (U.mod.inlinePlan plan) [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (img : CodeImage) (exports : List Sym) (himg : ImageOk img exports)
    (hostOf : Int64 → M.abi.T.mach.Host)
    (hhost : ∀ base : Int64, base.toUInt64.toNat + img.text.size < 2 ^ 64 →
      cert.code.IsInfixAt (M.abi.T.mach.prog (hostOf base)) 0 ∧
      CodeLoaded img base (hostOf base)) :
    Realization (M.hostNativeSem CodeLoaded hLoaded hostOf maxNativeStack) U where
  image := img
  exports := exports
  lift := fun hfn h => M.spec_of_linkedCert_inlinePlan U plan cert hmax himg hhost hfn h

end LeanQbe.T.Native
