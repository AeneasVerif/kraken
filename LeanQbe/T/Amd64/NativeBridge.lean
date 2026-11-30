module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.VerifiedImage
public import LeanQbe.T.Amd64.Asm.JitBridge
public import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.Logic.MemLemmas

/-!
# SysV x86-64 Native Execution Proof Bridge (`LeanQbe.T.Amd64.NativeBridge`)

Pure, arch-isolated (`0` Arm64 imports, `0` `@[extern]`, `0` `unsafe`, `0` custom axioms,
`<= std3`) bridge connecting the domain-gated operational `LeanQbe.T.Native.Spec` API
(`CodeImage`, `NativeAbi`, `ScratchSpec`, `NativeDom`, `NativeSem.{mayReturn,wp,wp_sound,wp_total}`,
`CodeImage.Spec`, `CodeImage.Returns`, `VerifiedProc`) directly to `LeanQbe.T.Amd64.Asm.JitBridge`
(`JitCodeLoaded`, `JitExecSpec`) and Kraken x86-64 machine semantics (`Kraken.X64.step1`,
`Eventually`):

1. **`CodeImage ↔ JitImage` Conversions & Non-ELF Builders:** `codeImageToJitImage`,
   `jitImageToCodeImage`, `ofLoweredAmd64CodeImage`, and `ofAmd64ValidatedCodeImage`.
2. **Conforming SysV x86-64 Call Semantics (O1–O6) with Separate Scratch Buffers:**
   `X64ConformingCall`, `X64ConformingCall.shrink_bound`, and universal conforming-call
   construction `x64_conformingCall_of_dom` (supporting arenas up to `2^40` B).
3. **Operational Kraken x86-64 Trace Semantics (`x64EffectsReach`, `x64StepRel`, `X64Steps`):**
   Dual operational trace relation matching `Effects.All` / `Eventually (step1 exe)`:
   `x64_eventually_exists_steps` (per-input totality) and `x64_eventually_sound_at_ra`
   (operational soundness at return address `ra` outside the code image, compatible with
   nondeterminism).
4. **Sound `NativeSem` Instantiations & Generic Lifting:** `x64HostNativeSem` (pinned to a
   verified `Host` family) and `x64NativeSem` (universal over all `JitCodeLoaded` hosts),
   both satisfying `wp_mono`, `wp_sound`, and `wp_total`, plus decoder monotonicity,
   `x64_hostSpec_of_fnSpec`, `x64_returns_of_eventually`, `x64HostOfValidated`, and
   `x64HostOfLowered`.
5. **Verified LeanQbe Workload (`LratBytes`):** Zero-reproof `lratAbi`, `lratDom`, `lratBuildX64`,
   `lratX64Proc`, operational `X64Steps` `Returns` witnesses for accepting (`rc = 1#64`) and
   rejecting (`rc = 0#64`) inputs, and `lratX64Proc_nonVacuous` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.NativeBridge

open Std Std.ExtHashMap Std.Sat
open Kraken Kraken.X64
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.Asm
open LeanQbe.T.Native
open LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.BenchmarkCertKit
open LeanQbe.T.Examples.LratBytes

/-! ## 1. `CodeImage ↔ JitImage` Conversions & Non-ELF Builders -/

/-- Convert OS-neutral `NativeArch` to legacy `JitArch`. -/
@[expose] public def nativeArchToJitArch : NativeArch → JitArch
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

/-- Convert legacy `JitArch` to OS-neutral `NativeArch`. -/
@[expose] public def jitArchToNativeArch : JitArch → NativeArch
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

/-- Lift a digest-free `CodeImage` to a checked `JitImage` for `JitBridge` theorems. -/
@[expose] public def codeImageToJitImage (img : CodeImage) : JitImage :=
  JitImage.mkChecked (nativeArchToJitArch img.arch) img.text
    (img.entries.map fun e => { name := e.1, offset := e.2 })

/-- Project a `JitImage` to a digest-free `CodeImage`. -/
@[expose] public def jitImageToCodeImage (jimg : JitImage) : CodeImage :=
  { arch := jitArchToNativeArch jimg.arch
    text := jimg.text
    entries := jimg.entries.map fun e => (e.name, e.offset) }

public theorem jitArchToNativeArch_nativeArchToJitArch (a : NativeArch) :
    jitArchToNativeArch (nativeArchToJitArch a) = a := by
  cases a <;> rfl

public theorem nativeArchToJitArch_jitArchToNativeArch (a : JitArch) :
    nativeArchToJitArch (jitArchToNativeArch a) = a := by
  cases a <;> rfl

public theorem jitImageToCodeImage_codeImageToJitImage (img : CodeImage) :
    jitImageToCodeImage (codeImageToJitImage img) = img := by
  cases img with
  | mk arch text entries =>
    simp only [jitImageToCodeImage, codeImageToJitImage, JitImage.mkChecked,
      jitArchToNativeArch_nativeArchToJitArch, List.map_map]
    congr 1
    induction entries with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, Function.comp_apply]
      exact congrArg (List.cons e) ih

public theorem codeImageToJitImage_jitImageToCodeImage {jimg : JitImage}
    (hdig : jimg.verifyDigest = true) :
    codeImageToJitImage (jitImageToCodeImage jimg) = jimg := by
  apply jitImage_eq_of_parts (JitImage.verifyDigest_mkChecked _ _ _) hdig
  · exact nativeArchToJitArch_jitArchToNativeArch jimg.arch
  · rfl
  · simp only [jitImageToCodeImage, JitImage.mkChecked, List.map_map]
    induction jimg.entries with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, Function.comp_apply]
      exact congrArg (List.cons e) ih

private theorem find?_map_toJitEntry (entries : List (String × Nat)) (name : String) :
    ((entries.map fun e => ({ name := e.1, offset := e.2 } : JitEntry)).find?
        (·.name == name)).map (·.offset) =
      (entries.find? (·.1 == name)).map (·.2) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.find?]
    cases h : (e.1 == name) with
    | true => simp
    | false => simpa using ih

public theorem entry?_codeImageToJitImage (img : CodeImage) (name : String) :
    (codeImageToJitImage img).entry? name = img.entry? name :=
  find?_map_toJitEntry img.entries name

private theorem find?_map_ofJitEntry (entries : List JitEntry) (name : String) :
    ((entries.map fun e => (e.name, e.offset)).find? (·.1 == name)).map (·.2) =
      (entries.find? (·.name == name)).map (·.offset) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.find?]
    cases h : (e.name == name) with
    | true => simp
    | false => simpa using ih

public theorem entry?_jitImageToCodeImage (jimg : JitImage) (name : String) :
    (jitImageToCodeImage jimg).entry? name = jimg.entry? name :=
  find?_map_ofJitEntry jimg.entries name

/-- Build a validated, relocation-free x86-64 `CodeImage` directly from a `LoweredModule`
(no ELF parsing). Checks non-empty code, `< 2^63` byte size, and strict in-bounds entries. -/
@[expose] public def ofLoweredAmd64CodeImage (lm : LoweredModule) : Except String CodeImage := do
  let jimg ← ofLoweredAmd64 lm
  if !(jimg.text.size < 2 ^ 63) then
    throw "ofLoweredAmd64CodeImage: code image exceeds 2^63 bytes"
  (jitImageToCodeImage jimg).checkValid lm.globals

/-- Build a validated, relocation-free x86-64 `CodeImage` from `prog` via `ofAmd64Validated`
(no ELF parsing). -/
@[expose] public def ofAmd64ValidatedCodeImage (globals : List String) (prog : _root_.Program) :
    Except String CodeImage := do
  let (_, jimg) ← ofAmd64Validated globals prog
  if !(jimg.text.size < 2 ^ 63) then
    throw "ofAmd64ValidatedCodeImage: code image exceeds 2^63 bytes"
  (jitImageToCodeImage jimg).checkValid globals

public theorem ofLoweredAmd64CodeImage_spec (lm : LoweredModule) (img : CodeImage)
    (h : ofLoweredAmd64CodeImage lm = .ok img) :
    ∃ jimg,
      ofLoweredAmd64 lm = .ok jimg ∧
      img = jitImageToCodeImage jimg ∧
      codeImageToJitImage img = jimg ∧
      img.arch = .x86_64 ∧
      0 < img.text.size ∧
      img.text.size < 2 ^ 63 ∧
      ∀ g ∈ lm.globals, ∃ off, img.entry? g = some off ∧ off < img.text.size := by
  unfold ofLoweredAmd64CodeImage at h
  simp only [bind, Except.bind] at h
  cases hj : ofLoweredAmd64 lm with
  | error _ => rw [hj] at h; cases h
  | ok jimg =>
    rw [hj] at h; dsimp only at h
    split at h
    · cases h
    · next hlt =>
      have hsz : jimg.text.size < 2 ^ 63 := by simpa using hlt
      obtain ⟨heq, hpos, _, _, _, hcov⟩ := CodeImage.checkValid_spec _ _ _ h
      have hspec := ofLoweredAmd64_spec lm jimg hj
      refine ⟨jimg, rfl, heq, ?_, ?_, ?_, ?_, ?_⟩
      · rw [heq]; exact codeImageToJitImage_jitImageToCodeImage hspec.2.2.2.2.2.2.1
      · rw [heq]; simp [jitImageToCodeImage, hspec.2.1, jitArchToNativeArch]
      · rwa [heq]
      · rwa [heq]
      · intro g hg; rw [heq]; exact hcov g hg

public theorem ofAmd64ValidatedCodeImage_spec (globals : List String) (prog : _root_.Program)
    (img : CodeImage) (h : ofAmd64ValidatedCodeImage globals prog = .ok img) :
    ∃ lm jimg,
      lowerDirectives globals prog false = .ok lm ∧
      checkProgLowered prog lm = true ∧
      ofAmd64 globals prog false = .ok jimg ∧
      img = jitImageToCodeImage jimg ∧
      codeImageToJitImage img = jimg ∧
      img.arch = .x86_64 ∧
      0 < img.text.size ∧
      img.text.size < 2 ^ 63 ∧
      ∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off < img.text.size := by
  unfold ofAmd64ValidatedCodeImage at h
  simp only [bind, Except.bind] at h
  cases hv : ofAmd64Validated globals prog with
  | error _ => rw [hv] at h; cases h
  | ok p =>
    rcases p with ⟨lm, jimg⟩
    rw [hv] at h; dsimp only at h
    split at h
    · cases h
    · next hlt =>
      have hsz : jimg.text.size < 2 ^ 63 := by simpa using hlt
      obtain ⟨heq, hpos, _, _, _, hcov⟩ := CodeImage.checkValid_spec _ _ _ h
      unfold ofAmd64Validated at hv
      simp only [bind, Except.bind] at hv
      cases hlow : lowerDirectives globals prog false with
      | error _ => rw [hlow] at hv; cases hv
      | ok lm0 =>
        rw [hlow] at hv; dsimp only at hv
        cases himg0 : ofLoweredAmd64 lm0 with
        | error _ => rw [himg0] at hv; cases hv
        | ok jimg0 =>
          rw [himg0] at hv; dsimp only at hv
          cases hchk : checkProgLowered prog lm0 with
          | false => rw [hchk] at hv; simp at hv
          | true =>
            rw [hchk] at hv
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hv
            rcases hv with ⟨rfl, rfl⟩
            have himgA : ofAmd64 globals prog false = .ok jimg0 := by
              unfold ofAmd64; rw [hlow]; exact himg0
            have hspec := ofLoweredAmd64_spec lm0 jimg0 himg0
            refine ⟨lm0, jimg0, rfl, hchk, himgA, heq, ?_, ?_, ?_, ?_, ?_⟩
            · rw [heq]; exact codeImageToJitImage_jitImageToCodeImage hspec.2.2.2.2.2.2.1
            · rw [heq]; simp [jitImageToCodeImage, hspec.2.1, jitArchToNativeArch]
            · rwa [heq]
            · rwa [heq]
            · intro g hg; rw [heq]; exact hcov g hg

/-! ## 2. SysV x86-64 Conforming Call & Return Frame Predicates (O1–O6) -/

/-- SysV x86-64 integer argument register `i ∈ {0..5}` (`rdi, rsi, rdx, rcx, r8, r9`). -/
@[expose] public def x64AbiReg : Fin 6 → Reg64
  | ⟨0, _⟩ => .rdi
  | ⟨1, _⟩ => .rsi
  | ⟨2, _⟩ => .rdx
  | ⟨3, _⟩ => .rcx
  | ⟨4, _⟩ => .r8
  | ⟨5, _⟩ => .r9

/-- O4 SysV x86-64 register agreement for `abi` over `(inBufs, scrBufs)`. -/
@[expose] public def X64AbiArgsIn (abi : NativeAbi)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : MachineData) : Prop :=
  ∀ (i : Nat) (hi : i < abi.args.size) (h6 : i < 6),
    s.regs.get64 (x64AbiReg ⟨i, h6⟩) = evalNativeArg inBufs scrBufs abi.args[i]

/-- O3–O5 conforming SysV x86-64 call state matching `LeanQbe.Native.Code.call`, separating
read-only inputs (`inBufs`) from zero-initialized mutable scratch buffers (`scrBufs`). -/
public structure X64ConformingCall (img : CodeImage) (baseAddr : Int64) (abi : NativeAbi)
    (ins : NativeInputs) (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (s : MachineData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop) : Prop where
  matches_inputs : ArenaMatchesInputs inBufs ins
  matches_scratch : ArenaMatchesScratch scrBufs abi.scratch
  no_wrap_in : ArenaNoWrap inBufs
  no_wrap_scr : ArenaNoWrap scrBufs
  abi_wf : abi.wellFormed ins.size = true
  ra_outside : RaOutsideImage baseAddr img.text.size ra
  args_in : X64AbiArgsIn abi inBufs scrBufs s
  sp_align : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0
  mem_sep : s.dmem =⋆ (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
    (region (s.regs.get64 .rsp - BitVec.ofNat 64 bound) bound ⋆
      cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R

/-- SysV x86-64 return-state postcondition induced by `Q : BitVec 64 → Prop`: returns to `ra`,
preserves callee-saved registers and caller frame `R`, restores `rsp`, and satisfies `Q rax`. -/
@[expose] public def X64ReturnPost (s : MachineData) (ra : Int64) (bound : Nat)
    (R : Mem 64 → Prop) (Q : BitVec 64 → Prop) (st : MachineState) : Prop :=
  st.pc = ra ∧
  (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
  st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
  Q (st.data.regs.get64 .rax) ∧
  ∃ m', st.data.dmem =⋆ Eq m' ⋆
    region (s.regs.get64 .rsp - BitVec.ofNat 64 bound) (bound + 8) ⋆ R

/-- Shrink a conforming call's reserved stack region from `maxStack` down to any `bound ≤ maxStack`
by moving the unused low stack prefix into the caller frame `R`. -/
public theorem X64ConformingCall.shrink_bound
    {img : CodeImage} {baseAddr : Int64} {abi : NativeAbi} {ins : NativeInputs}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {s : MachineData} {ra : Int64}
    {maxStack bound : Nat} {R : Mem 64 → Prop}
    (hconf : X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hble : bound ≤ maxStack) (hM : maxStack < 2 ^ 64) :
    ∃ R', X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R' := by
  let rsp := s.regs.get64 .rsp
  let P_arena := arenaMem inBufs ⋆ arenaMem scrBufs
  let P_lo := region (rsp - BitVec.ofNat 64 maxStack) (maxStack - bound)
  let P_hi := region (rsp - BitVec.ofNat 64 bound) bound
  let P_ra := cell64 rsp ra.toBitVec
  have hstep : (P_arena ⋆ ((P_lo ⋆ P_hi) ⋆ P_ra) ⋆ R) s.dmem :=
    sep_mono (fun _ hL => sep_mono_r
      (fun _ hS => sep_mono (fun _ hr => region_split_bound rsp hble hM hr) hS) hL)
      hconf.mem_sep
  have hrearr : (P_arena ⋆ ((P_lo ⋆ P_hi) ⋆ P_ra) ⋆ R) =
      (P_arena ⋆ (P_hi ⋆ P_ra) ⋆ (P_lo ⋆ R)) := by
    calc (P_arena ⋆ ((P_lo ⋆ P_hi) ⋆ P_ra) ⋆ R)
      _ = (P_arena ⋆ (P_lo ⋆ (P_hi ⋆ P_ra)) ⋆ R) := by rw [sep_assoc P_lo P_hi P_ra]
      _ = ((P_arena ⋆ (P_hi ⋆ P_ra) ⋆ P_lo) ⋆ R) := by
            rw [sep_comm P_lo (P_hi ⋆ P_ra), sep_assoc P_arena (P_hi ⋆ P_ra) P_lo]
      _ = (P_arena ⋆ (P_hi ⋆ P_ra) ⋆ (P_lo ⋆ R)) := by rw [sep_assoc]
  refine ⟨P_lo ⋆ R, {
    matches_inputs := hconf.matches_inputs
    matches_scratch := hconf.matches_scratch
    no_wrap_in := hconf.no_wrap_in
    no_wrap_scr := hconf.no_wrap_scr
    abi_wf := hconf.abi_wf
    ra_outside := hconf.ra_outside
    args_in := hconf.args_in
    sp_align := hconf.sp_align
    mem_sep := sep_cast hstep hrearr
  }⟩

/-! ## 3. Operational Kraken x86-64 Trace Semantics (`X64Steps`) & Soundness/Totality -/

/-- Dual angelic/operational reachability of a single Kraken x86-64 `Effects` tree. -/
@[expose] public def x64EffectsReach (st' : MachineState) : Effects → Prop
  | .done a => st' = a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | @Effects.undefined α _ cont => ∃ v : α, x64EffectsReach st' (cont v)
  | .require_read_access _ cont => x64EffectsReach st' (cont ())
  | .require_write_access _ cont => x64EffectsReach st' (cont ())
  | .require_exec_access _ cont => x64EffectsReach st' (cont ())

public theorem x64EffectsReach_sound (eff : Effects) {P : MachineState → Prop}
    {st' : MachineState} (hall : eff.All P) (hr : x64EffectsReach st' eff) : P st' := by
  induction eff with
  | done a => cases hr; exact hall
  | unimplemented _ => exact hr.elim
  | gp_unaligned _ _ => exact hr.elim
  | divide_error => exact hr.elim
  | nonmem_load _ _ _ _ => exact hr.elim
  | nonmem_store _ _ _ _ => exact hr.elim
  | undefined _ ih => rcases hr with ⟨v, hv⟩; exact ih v (hall v) hv
  | require_read_access _ _ ih => exact ih () hall hr
  | require_write_access _ _ ih => exact ih () hall hr
  | require_exec_access _ _ ih => exact ih () hall hr

public theorem x64EffectsReach_exists (eff : Effects) {P : MachineState → Prop}
    (hall : eff.All P) : ∃ st', x64EffectsReach st' eff ∧ P st' := by
  induction eff with
  | done a => exact ⟨a, rfl, hall⟩
  | unimplemented _ => exact hall.elim
  | gp_unaligned _ _ => exact hall.elim
  | divide_error => exact hall.elim
  | nonmem_load _ _ _ _ => exact hall.elim
  | nonmem_store _ _ _ _ => exact hall.elim
  | @undefined α inst _ ih =>
    let v : α := inst.from_hash 0
    obtain ⟨st', hr, hp⟩ := ih v (hall v)
    exact ⟨st', ⟨v, hr⟩, hp⟩
  | require_read_access _ _ ih => exact ih () hall
  | require_write_access _ _ ih => exact ih () hall
  | require_exec_access _ _ ih => exact ih () hall

/-- Operational single-step transition relation dual to `Kraken.X64.step1`. -/
@[expose] public def x64StepRel [Layout] (e : Executable) (s st' : MachineState) : Prop :=
  x64EffectsReach st' (Executable.step e s .done)

public theorem x64StepRel_sound [Layout] {e : Executable} {s st' : MachineState}
    {P : MachineState → Prop} (hstep : step1 e s P) (hr : x64StepRel e s st') : P st' :=
  x64EffectsReach_sound (Executable.step e s .done) hstep hr

public theorem x64StepRel_exists [Layout] {e : Executable} {s : MachineState}
    {P : MachineState → Prop} (hstep : step1 e s P) :
    ∃ st', x64StepRel e s st' ∧ P st' :=
  x64EffectsReach_exists (Executable.step e s .done) hstep

/-- Multi-step operational trace relation (`x64StepRel*`) on Kraken x86-64. -/
public inductive X64Steps [Layout] (e : Executable) : MachineState → MachineState → Prop where
  | refl (st : MachineState) : X64Steps e st st
  | step {st st₁ st₂ : MachineState} :
      x64StepRel e st st₁ → X64Steps e st₁ st₂ → X64Steps e st st₂

/-- Per-input operational totality: every `Eventually (step1 e) P st₀` proof produces at least one
concrete `X64Steps` trace ending in a state satisfying `P`. -/
public theorem x64_eventually_exists_steps [Layout] {e : Executable} {P : MachineState → Prop}
    {st₀ : MachineState} (hev : Eventually (step1 e) P st₀) :
    ∃ st', X64Steps e st₀ st' ∧ P st' := by
  induction hev with
  | done s hp => exact ⟨s, .refl s, hp⟩
  | step s _ hs _ ih =>
    obtain ⟨m, hr, hmid⟩ := x64StepRel_exists hs
    obtain ⟨st', hsteps, hp⟩ := ih m hmid
    exact ⟨st', .step hr hsteps, hp⟩

private theorem dropWhile_eq_nil_of_forall {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = true) → xs.dropWhile p = []
  | [], _ => rfl
  | x :: xs, hall => by
    simp only [List.dropWhile_cons, hall x (List.mem_cons_self ..), ↓reduceIte]
    exact dropWhile_eq_nil_of_forall p xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem x64_directivesAtAddress_eq_nil_of_ra_outside {DecodeRel : DecodeRelType}
    {img : JitImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel img baseAddr h)
    {ra : Int64} (hra : RaOutsideImage baseAddr img.text.size ra) :
    Kraken.Executable.directivesAtAddress (@Host.exe h) ra = [] := by
  let exe : Kraken.Executable _root_.Instr ConstExpr := @Host.exe h
  have hstart : Kraken.Executable.startAddr exe = baseAddr := hload.layout_start
  have htot : Kraken.Executable.sizeBefore exe (Kraken.Executable.program exe).length =
      img.text.size := by
    have hs := hload.refines_host.1
    have hlen : (Kraken.Executable.program exe).length = h.prog.length := by
      simp [exe, Host.exe, Kraken.Layout.apply]
    rw [hlen]
    exact hs.symm
  have hfit := hload.fits_addr
  have hall : ∀ x ∈ Kraken.Executable.withAddresses exe, decide (x.addr ≠ ra) = true := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
    have hget := Kraken.Executable.getElem?_withAddresses_mk
      (Kraken.Executable.program exe) (Kraken.Executable.startAddr exe) k
    have hget' : (Kraken.Executable.withAddresses exe)[k]? = some x := by
      rw [List.getElem?_eq_getElem hk, hxk]
    rw [hget'] at hget
    cases hp : (Kraken.Executable.program exe)[k]? with
    | none => rw [hp] at hget; cases hget
    | some c =>
      rw [hp] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      have haddr : x.addr = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k) := by
        have hxEq : x = { toSized := c, addr :=
            Kraken.Executable.addrOf { startAddr := exe.startAddr, program := exe.program } k } :=
          hget
        rw [hxEq]
        change Kraken.Executable.startAddr exe +
          Int64.ofNat (Kraken.Executable.sizeBefore exe k) = _
        rw [hstart]
      have hle : Kraken.Executable.sizeBefore exe k ≤ img.text.size := by
        rw [← htot]; exact Kraken.Executable.sizeBefore_le_total exe k
      have hnat : x.addr.toUInt64.toNat =
          baseAddr.toUInt64.toNat + Kraken.Executable.sizeBefore exe k := by
        rw [haddr]
        have haddNat :
            (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat =
            (baseAddr.toBitVec.toNat +
              (Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat) % 2 ^ 64 := by
          simp [Int64.toBitVec_add, BitVec.toNat_add]
        change (baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k)).toBitVec.toNat =
          baseAddr.toBitVec.toNat + Kraken.Executable.sizeBefore exe k
        rw [haddNat, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
        have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
        omega
      have hne : x.addr ≠ ra := by
        intro heq
        have hn := congrArg (fun v => v.toUInt64.toNat) heq
        rw [hnat] at hn
        rcases hra with hlt | hgt <;> omega
      exact decide_eq_true hne
  change (((Kraken.Executable.withAddresses exe).dropWhile (·.addr ≠ ra)).takeWhile
    (·.addr = ra)).map (·.toSized) = []
  rw [dropWhile_eq_nil_of_forall _ _ hall]
  rfl

/-- When `ra` lies strictly outside `[baseAddr, baseAddr + img.text.size]` of a `JitCodeLoaded`
image, `x64StepRel` stutters at `pc = ra` (`x64StepRel e st st' ↔ st' = st`). -/
public theorem x64_stepRel_stutter_of_ra_outside {DecodeRel : DecodeRelType}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host} {ra : Int64}
    (hload : JitCodeLoaded DecodeRel (codeImageToJitImage img) baseAddr h)
    (hra : RaOutsideImage baseAddr img.text.size ra) :
    letI := h
    ∀ st st', st.pc = ra → (x64StepRel (@Host.exe h) st st' ↔ st' = st) := by
  letI : _root_.Host := h
  intro st st' hpc
  cases st with
  | mk data pc =>
    dsimp only at hpc
    subst hpc
    unfold x64StepRel Executable.step
    rw [x64_directivesAtAddress_eq_nil_of_ra_outside hload hra]
    simp [Directives.interp, x64EffectsReach]

private theorem x64Steps_stutter_of_pc_eq [Layout] {e : Executable} {ra : Int64}
    (hstutter : ∀ st st', st.pc = ra → (x64StepRel e st st' ↔ st' = st))
    {st st' : MachineState} (hsteps : X64Steps e st st') (hpc : st.pc = ra) :
    st' = st := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih =>
    have heq : _ = _ := (hstutter _ _ hpc).mp hs
    subst heq
    exact ih hpc

/-- Fundamental operational soundness of `Eventually (step1 e)` against `X64Steps`: every
operational trace reaching `st'.pc = ra` (where `x64StepRel` stutters outside the code image)
satisfies every `Eventually`-proved postcondition `P`. -/
public theorem x64_eventually_sound_at_ra [Layout] {e : Executable} {ra : Int64}
    (hstutter : ∀ st st', st.pc = ra → (x64StepRel e st st' ↔ st' = st))
    {P : MachineState → Prop} {st₀ st' : MachineState}
    (hev : Eventually (step1 e) (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : X64Steps e st₀ st') (hpc : st'.pc = ra) : P st' := by
  induction hev with
  | done s hp =>
    have heq := x64Steps_stutter_of_pc_eq hstutter hsteps hp.1
    rw [heq]
    exact hp.2
  | step _ _ hs _ ih =>
    cases hsteps with
    | refl =>
      have hsr : x64StepRel e st' st' := (hstutter st' st' hpc).mpr rfl
      exact ih st' (x64StepRel_sound hs hsr) (.refl st')
    | step hsr hrest =>
      exact ih _ (x64StepRel_sound hs hsr) hrest

/-- Split the `2048`-byte stack reservation of `x64InitMem 2048 ra bs` for ANY `b ≤ 2048` and ANY
payload `bs.length ≤ maxNativeArenaBytes` (`2^40` B). -/
public theorem x64_initMem_split_bound (ra : Int64) (bs : List UInt8) (b : Nat)
    (hb : b ≤ maxNativeStack) (hbs : bs.length ≤ maxNativeArenaBytes) :
    x64InitMem maxNativeStack ra bs =⋆
      Eq (bs.At 0x1000#64) ⋆
      (region (0x0ff8#64 - BitVec.ofNat 64 b) b ⋆ cell64 0x0ff8#64 ra.toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) := by
  let stkRem := (stackZeros maxNativeStack).take (maxNativeStack - b)
  let stkTop := (stackZeros maxNativeStack).drop (maxNativeStack - b)
  have hzs : (stackZeros maxNativeStack).length = maxNativeStack := stackZeros_length _
  have hcat : stackZeros maxNativeStack = stkRem ++ stkTop :=
    (List.take_append_drop (maxNativeStack - b) (stackZeros maxNativeStack)).symm
  have hremLen : stkRem.length = maxNativeStack - b := by
    simp only [stkRem, List.length_take, hzs]; omega
  have htopLen : stkTop.length = b := by
    simp only [stkTop, List.length_drop, hzs]; omega
  have hlenS : stkRem.length + stkTop.length ≤ 2 ^ 64 := by
    rw [hremLen, htopLen]; unfold maxNativeStack at *; omega
  have haddr : (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack) +
      BitVec.ofNat 64 (maxNativeStack - b) = 0x0ff8#64 - BitVec.ofNat 64 b :=
    bv64_sub_add_sub 0x0ff8#64 hb
  have hsplit : Eq ((stackZeros maxNativeStack).At (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) =
      (Eq (stkRem.At (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) ⋆
       Eq (stkTop.At (0x0ff8#64 - BitVec.ofNat 64 b))) := by
    rw [hcat]
    have e := Mem.At_append_sep stkRem stkTop
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack) hlenS
    rwa [hremLen, haddr] at e
  let raBytes : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
  have hraLen : raBytes.length = 8 := Int.toBytes_length 8 _
  have hsp : (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack) + BitVec.ofNat 64 maxNativeStack =
      0x0ff8#64 := BitVec.sub_add_cancel _ _
  have h1000 : (0x0ff8#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x1000#64 := by decide
  have hlen1 : (stackZeros maxNativeStack).length + (raBytes ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hraLen]
    unfold maxNativeStack maxNativeArenaBytes at *; omega
  have hlen2 : raBytes.length + bs.length ≤ 2 ^ 64 := by
    rw [hraLen]; unfold maxNativeArenaBytes at *; omega
  have h1 : Eq ((stackZeros maxNativeStack ++ (raBytes ++ bs)).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) =
      (Eq ((stackZeros maxNativeStack).At (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) ⋆
       Eq ((raBytes ++ bs).At 0x0ff8#64)) := by
    have e := Mem.At_append_sep (stackZeros maxNativeStack) (raBytes ++ bs)
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack) hlen1
    rwa [hzs, hsp] at e
  have h2 : Eq ((raBytes ++ bs).At 0x0ff8#64) =
      (Eq (raBytes.At 0x0ff8#64) ⋆ Eq (bs.At 0x1000#64)) := by
    have e := Mem.At_append_sep raBytes bs 0x0ff8#64 hlen2
    rwa [hraLen, h1000] at e
  let P_rem := Eq (stkRem.At (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack))
  let P_stk := Eq (stkTop.At (0x0ff8#64 - BitVec.ofNat 64 b))
  let P_ra := cell64 0x0ff8#64 ra.toBitVec
  let P_bs := Eq (bs.At 0x1000#64)
  have hrearr : ((P_rem ⋆ P_stk) ⋆ (P_ra ⋆ P_bs)) = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by
    calc ((P_rem ⋆ P_stk) ⋆ (P_ra ⋆ P_bs))
      _ = (P_rem ⋆ (P_stk ⋆ (P_ra ⋆ P_bs))) := by rw [sep_assoc]
      _ = (P_rem ⋆ ((P_stk ⋆ P_ra) ⋆ P_bs)) := by rw [sep_assoc]
      _ = (((P_stk ⋆ P_ra) ⋆ P_bs) ⋆ P_rem) := by rw [sep_comm]
      _ = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by rw [sep_comm (P_stk ⋆ P_ra) P_bs]
  have hEq : Eq (x64InitMem maxNativeStack ra bs) = ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) := by
    change Eq (((stackZeros maxNativeStack ++ raBytes) ++ bs).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) = _
    rw [List.append_assoc, h1, h2, hsplit]
    exact hrearr
  have hbase : ((P_bs ⋆ (P_stk ⋆ P_ra)) ⋆ P_rem) (x64InitMem maxNativeStack ra bs) := by
    rw [← hEq]
  exact sep_mono (fun _ hL => sep_mono_r
    (fun _ hM => sep_mono (fun m hm => ⟨stkTop, htopLen, hm.symm⟩) hM) hL) hbase

/-- Universal SysV x86-64 conforming-call builder: for ANY `img` (`text.size < 2^63` with valid
`entry`), ANY `abi`, and ANY `ins` satisfying `nativeArenaDom abi maxBytes ins = true`
(`maxBytes ≤ 2^40`), there exists a concrete conforming SysV x86-64 call state at `baseAddr =
0x400000`, `ra = 0x1234`, and full `maxNativeStack` stack budget. -/
public theorem x64_conformingCall_of_dom
    {img : CodeImage} {entry : String} {abi : NativeAbi} {maxBytes : Nat}
    (hsz63 : img.text.size < 2 ^ 63)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.text.size)
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    {ins : NativeInputs} (hdom : nativeArenaDom abi maxBytes ins = true) :
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxNativeStack R := by
  obtain ⟨off, hoffEq, hoffLt⟩ := hent
  have habiWf : abi.wellFormed ins.size = true := NativeAbi.wellFormed_of_guardDom hdom
  have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes := by
    have hx := NativeAbi.extra_of_guardDom hdom
    simpa using hx
  let inList : List (List UInt8) := ins.toList
  let scrList : List (List UInt8) := abi.scratch.toList.map fun n => List.replicate n 0
  let inBufs := layoutBufs 0x1000#64 inList
  let scrPtr0 : BitVec 64 := 0x1000#64 + BitVec.ofNat 64 inList.flatten.length
  let scrBufs := layoutBufs scrPtr0 scrList
  let payload : List UInt8 := (inList ++ scrList).flatten
  have hscrFlat : scrList.flatten.length = abi.scratch.toList.sum := by
    rw [list_flatten_length_eq_sum]
    simp [scrList, List.map_map, Function.comp_def]
  have hinFlat : inList.flatten.length = (ins.toList.map List.length).sum :=
    list_flatten_length_eq_sum inList
  have hpayLen : payload.length ≤ maxNativeArenaBytes := by
    have hfl : payload.length = inList.flatten.length + scrList.flatten.length := by
      simp [payload, List.flatten_append, List.length_append]
    omega
  let argVal (i : Nat) : BitVec 64 :=
    if h : i < abi.args.size then evalNativeArg inBufs scrBufs abi.args[i] else 0#64
  let s := x64InitState (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack payload
    (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
  have hspEq : s.regs.get64 .rsp = 0x0ff8#64 :=
    x64Init.get_sp (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack payload
      (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ())
  have hsplit := x64_initMem_split_bound 0x1234 payload maxNativeStack (Nat.le_refl _) hpayLen
  have hpayMem : (arenaMem inBufs ⋆ arenaMem scrBufs) (payload.At 0x1000#64) := by
    have h1 := layoutBufs_arenaMem 0x1000#64 (inList ++ scrList) (by
      change payload.length ≤ 2 ^ 64
      unfold maxNativeArenaBytes at hpayLen; omega)
    rw [layoutBufs_append, arenaMem_append] at h1
    exact h1
  have hmemA : s.dmem =⋆ (arenaMem inBufs ⋆ arenaMem scrBufs) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
        cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) := by
    rw [hspEq]
    exact sep_mono (fun _ hL => sep_mono (fun _ heq => heq ▸ hpayMem) hL) hsplit
  have hargsIn := x64Init.argsIn (as := [i64, i64, i64, i64, i64, i64]) maxNativeStack payload
    (argVal 0, argVal 1, argVal 2, argVal 3, argVal 4, argVal 5, ()) (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : x64Target.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm
  subst hlocsEq
  rcases htrel with _ | ⟨hrdi, _ | ⟨hrsi, _ | ⟨hrdx, _ | ⟨hrcx, _ | ⟨hr8, _ | ⟨hr9, _⟩⟩⟩⟩⟩⟩
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    change 0x400000 + img.text.size < 2 ^ 64; omega
  have hscrPtr0 : scrPtr0.toNat = 0x1000 + inList.flatten.length := by
    change (0x1000#64 + BitVec.ofNat 64 inList.flatten.length).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold maxNativeArenaBytes at hmax; omega
  refine ⟨0x400000, off, inBufs, scrBufs, s, 0x1234,
    Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)),
    hfit0, hoffEq, hoffLt, {
      matches_inputs := ⟨by simp [inBufs, inList, layoutBufs_length], fun i hi => by
        have h := layoutBufs_getElem_snd 0x1000#64 inList i (by simpa [inList] using hi)
        simpa [inBufs, inList] using h⟩
      matches_scratch := ⟨by simp [scrBufs, scrList, layoutBufs_length], fun j hj => by
        have h := layoutBufs_getElem_snd scrPtr0 scrList j (by simpa [scrList] using hj)
        simpa [scrBufs, scrList] using h⟩
      no_wrap_in := layoutBufs_noWrap 0x1000#64 inList (by
        change 0x1000 + inList.flatten.length < 2 ^ 64
        unfold maxNativeArenaBytes at hmax; omega)
      no_wrap_scr := layoutBufs_noWrap scrPtr0 scrList (by
        rw [hscrPtr0]; unfold maxNativeArenaBytes at hmax; omega)
      abi_wf := habiWf
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, h6 with
        | 0, _ => exact hrdi.2.trans (dite_eq_left hi)
        | 1, _ => exact hrsi.2.trans (dite_eq_left hi)
        | 2, _ => exact hrdx.2.trans (dite_eq_left hi)
        | 3, _ => exact hrcx.2.trans (dite_eq_left hi)
        | 4, _ => exact hr8.2.trans (dite_eq_left hi)
        | 5, _ => exact hr9.2.trans (dite_eq_left hi)
      sp_align := by rw [hspEq]; decide
      mem_sep := hmemA
    }⟩

/-! ## 4. Sound Operational `NativeSem` Instantiations & Generic `JitExecSpec` Bridge -/

/-- Host-pinned operational SysV x86-64 `NativeSem` parameterized by `DecodeRel` and a verified
`Host` family `hostOf : Int64 → Kraken.X64.Host`.

- `mayReturn` is defined purely operationally via multi-step Kraken traces (`X64Steps`).
- `wp` establishes `JitCodeLoaded`, per-input conforming-call existence on `domOk`, and
  `Eventually (step1 (hostOf baseAddr).exe) (X64ReturnPost ...)`.
- Satisfies `wp_mono`, `wp_sound`, and `wp_total` (`<= std3`), closing per-input
  `False`-equivalence while remaining fully compatible with nondeterministic executions. -/
@[expose] public def x64HostNativeSem (DecodeRel : DecodeRelType)
    (hostOf : Int64 → _root_.Host) (maxStack : Nat := maxNativeStack) : NativeSem where
  arch := .x86_64
  mayReturn := fun img entry abi ins rc =>
    ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
      (letI := hostOf baseAddr
       X64Steps (@Host.exe (hostOf baseAddr)) ⟨s, baseAddr + Int64.ofNat off⟩ st') ∧
      st'.pc = ra ∧
      st'.data.regs.get64 .rax = rc
  wp := fun img entry abi domOk Q =>
    ∃ bound, bound ≤ maxStack ∧ maxStack < 2 ^ 64 ∧
      (∀ ins, domOk ins = true →
        ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
          img.entry? entry = some off ∧ off < img.text.size ∧
          X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R) ∧
      (∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        JitCodeLoaded DecodeRel (codeImageToJitImage img) baseAddr (hostOf baseAddr) ∧
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true →
            ∀ inBufs scrBufs s ra R,
              X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
              letI := hostOf baseAddr
              Eventually (step1 (@Host.exe (hostOf baseAddr)))
                (X64ReturnPost s ra bound R (Q ins))
                ⟨s, baseAddr + Int64.ofNat off⟩)
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨bound, hle, hM, hconfEx, hwp⟩
    refine ⟨bound, hle, hM, hconfEx, fun baseAddr hfit => ?_⟩
    obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
    refine ⟨hload, fun off hent hoff ins hdom inBufs scrBufs s ra R hconf => ?_⟩
    letI := hostOf baseAddr
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hrsp, hp, hmem⟩ =>
        ⟨hpc, hcal, hrsp, himpl ins _ hdom hp, hmem⟩)
      (hcall off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins rc ⟨bound, hle, hM, _, hwp⟩ hdom hmay
    rcases hmay with ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hent, hoff, hconfMax, hsteps, hpc, hrax⟩
    obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    letI := hostOf baseAddr
    have hev : Eventually (step1 (@Host.exe (hostOf baseAddr)))
        (fun st => st.pc = ra ∧ Q ins (st.data.regs.get64 .rax))
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2.1⟩)
        (hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    have hstutter := x64_stepRel_stutter_of_ra_outside hload hconfMax.ra_outside
    have hq := x64_eventually_sound_at_ra hstutter hev hsteps hpc
    rwa [hrax] at hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨bound, hle, hM, hconfEx, hwp⟩ hdom
    obtain ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨_, hcall⟩ := hwp baseAddr hfit
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    letI := hostOf baseAddr
    have hev := hcall off hent hoff ins hdom inBufs scrBufs s ra R' hconf
    obtain ⟨st', hsteps, hpost⟩ := x64_eventually_exists_steps hev
    exact ⟨st'.data.regs.get64 .rax, baseAddr, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hent, hoff, hconfMax, hsteps, hpost.1, rfl⟩

/-- Host-independent operational SysV x86-64 `NativeSem` universal over all `Kraken.X64.Host`
instances witnessing `JitCodeLoaded DecodeRel`. -/
@[expose] public def x64NativeSem (DecodeRel : DecodeRelType)
    (maxStack : Nat := maxNativeStack) : NativeSem where
  arch := .x86_64
  mayReturn := fun img entry abi ins rc =>
    ∃ (baseAddr : Int64) (h : _root_.Host) (off : Nat)
      (inBufs scrBufs : List (BitVec 64 × List UInt8))
      (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (st' : MachineState),
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
      JitCodeLoaded DecodeRel (codeImageToJitImage img) baseAddr h ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R ∧
      (letI := h; X64Steps (@Host.exe h) ⟨s, baseAddr + Int64.ofNat off⟩ st') ∧
      st'.pc = ra ∧
      st'.data.regs.get64 .rax = rc
  wp := fun img entry abi domOk Q =>
    ∃ bound, bound ≤ maxStack ∧ maxStack < 2 ^ 64 ∧
      (∀ ins, domOk ins = true →
        ∃ (baseAddr : Int64) (h : _root_.Host) (off : Nat)
          (inBufs scrBufs : List (BitVec 64 × List UInt8))
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
          JitCodeLoaded DecodeRel (codeImageToJitImage img) baseAddr h ∧
          img.entry? entry = some off ∧ off < img.text.size ∧
          X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R) ∧
      (∀ (baseAddr : Int64) (h : _root_.Host),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
        JitCodeLoaded DecodeRel (codeImageToJitImage img) baseAddr h →
        ∀ off, img.entry? entry = some off → off < img.text.size →
          ∀ ins, domOk ins = true →
            ∀ inBufs scrBufs s ra R,
              X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
              letI := h
              Eventually (step1 (@Host.exe h))
                (X64ReturnPost s ra bound R (Q ins))
                ⟨s, baseAddr + Int64.ofNat off⟩)
  wp_mono := by
    intro img entry abi domOk P Q himpl ⟨bound, hle, hM, hconfEx, hwp⟩
    refine ⟨bound, hle, hM, hconfEx, fun baseAddr h hfit hload off hent hoff ins hdom
        inBufs scrBufs s ra R hconf => ?_⟩
    letI := h
    exact eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hrsp, hp, hmem⟩ =>
        ⟨hpc, hcal, hrsp, himpl ins _ hdom hp, hmem⟩)
      (hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R hconf)
  wp_sound := by
    intro img entry abi domOk Q ins rc ⟨bound, hle, hM, _, hwp⟩ hdom hmay
    rcases hmay with ⟨baseAddr, h, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpc, hrax⟩
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    letI := h
    have hev : Eventually (step1 (@Host.exe h))
        (fun st => st.pc = ra ∧ Q ins (st.data.regs.get64 .rax))
        ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun st hr => ⟨hr.1, hr.2.2.2.1⟩)
        (hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R' hconf)
    have hstutter := x64_stepRel_stutter_of_ra_outside hload hconfMax.ra_outside
    have hq := x64_eventually_sound_at_ra hstutter hev hsteps hpc
    rwa [hrax] at hq
  wp_total := by
    intro img entry abi domOk Q ins ⟨bound, hle, hM, hconfEx, hwp⟩ hdom
    obtain ⟨baseAddr, h, off, inBufs, scrBufs, s, ra, R, hfit, hload, hent, hoff, hconfMax⟩ :=
      hconfEx ins hdom
    obtain ⟨R', hconf⟩ := hconfMax.shrink_bound hle hM
    letI := h
    have hev := hwp baseAddr h hfit hload off hent hoff ins hdom inBufs scrBufs s ra R' hconf
    obtain ⟨st', hsteps, hpost⟩ := x64_eventually_exists_steps hev
    exact ⟨st'.data.regs.get64 .rax, baseAddr, h, off, inBufs, scrBufs, s, ra, R, st',
      hfit, hload, hent, hoff, hconfMax, hsteps, hpost.1, rfl⟩

/-- Any operational `Returns` witness on a verified `hostOf` lifts into host-free `x64NativeSem`
via `CodeImage.Returns.mono_sem`. -/
public theorem x64HostNativeSem_returns_to_x64NativeSem
    {DecodeRel : DecodeRelType} {hostOf : Int64 → _root_.Host} {maxStack : Nat}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {ins : NativeInputs} {rc : BitVec 64}
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      JitCodeLoaded DecodeRel (codeImageToJitImage img) baseAddr (hostOf baseAddr))
    (hret : img.Returns (x64HostNativeSem DecodeRel hostOf maxStack) entry abi ins rc) :
    img.Returns (x64NativeSem DecodeRel maxStack) entry abi ins rc :=
  CodeImage.Returns.mono_sem
    (sem₁ := x64NativeSem DecodeRel maxStack)
    (sem₂ := x64HostNativeSem DecodeRel hostOf maxStack)
    (fun ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, st',
        hfit, hent, hoff, hconf, hsteps, hpc, hrax⟩ =>
      ⟨baseAddr, hostOf baseAddr, off, inBufs, scrBufs, s, ra, R, st',
        hfit, hloadAll baseAddr hfit, hent, hoff, hconf, hsteps, hpc, hrax⟩)
    hret

/-- Any universal `x64NativeSem` specification refines any `JitCodeLoaded` `hostOf`. -/
public theorem x64NativeSem_refines_x64HostNativeSem
    {DecodeRel : DecodeRelType} {hostOf : Int64 → _root_.Host} {maxStack : Nat}
    {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi} {Q : NativePost}
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      JitCodeLoaded DecodeRel (codeImageToJitImage img) baseAddr (hostOf baseAddr))
    (hspec : img.Spec (x64NativeSem DecodeRel maxStack) domOk entry abi Q) :
    img.Spec (x64HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q := by
  refine CodeImage.Spec.mono_sem
    (sem₁ := x64NativeSem DecodeRel maxStack)
    (sem₂ := x64HostNativeSem DecodeRel hostOf maxStack) rfl ?_ hspec
  intro P ⟨bound, hle, hM, hconfEx, hwp⟩
  refine ⟨bound, hle, hM, fun ins hdom => ?_, fun baseAddr hfit => ?_⟩
  · obtain ⟨baseAddr, _, off, inBufs, scrBufs, s, ra, R, hfit, _, hent, hoff, hconf⟩ :=
      hconfEx ins hdom
    exact ⟨baseAddr, off, inBufs, scrBufs, s, ra, R, hfit, hent, hoff, hconf⟩
  · exact ⟨hloadAll baseAddr hfit, hwp baseAddr (hostOf baseAddr) hfit (hloadAll baseAddr hfit)⟩

/-- Decoder-narrowing monotonicity for `x64HostNativeSem` (`M0DecodeRel → DecodeRel₂`). -/
public theorem x64HostNativeSem_mono_decode
    {DecodeRel₁ DecodeRel₂ : DecodeRelType}
    (himpl : ∀ bs sz inst pc labels,
      DecodeRel₁ bs sz inst pc labels → DecodeRel₂ bs sz inst pc labels)
    {hostOf : Int64 → _root_.Host} {maxStack : Nat}
    {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi} {Q : NativePost}
    (hspec : img.Spec (x64HostNativeSem DecodeRel₁ hostOf maxStack) domOk entry abi Q) :
    img.Spec (x64HostNativeSem DecodeRel₂ hostOf maxStack) domOk entry abi Q := by
  refine CodeImage.Spec.mono_sem
    (sem₁ := x64HostNativeSem DecodeRel₁ hostOf maxStack)
    (sem₂ := x64HostNativeSem DecodeRel₂ hostOf maxStack) rfl ?_ hspec
  intro P ⟨bound, hle, hM, hconfEx, hwp⟩
  refine ⟨bound, hle, hM, hconfEx, fun baseAddr hfit => ?_⟩
  obtain ⟨hload, hcall⟩ := hwp baseAddr hfit
  exact ⟨hload.mono himpl, hcall⟩

/-- Operational `Returns` transport across decoder relations on `x64HostNativeSem` (same host). -/
public theorem x64HostNativeSem_returns_mono_decode
    {DecodeRel₁ DecodeRel₂ : DecodeRelType}
    {hostOf : Int64 → _root_.Host} {maxStack : Nat}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {ins : NativeInputs} {rc : BitVec 64}
    (hret : img.Returns (x64HostNativeSem DecodeRel₁ hostOf maxStack) entry abi ins rc) :
    img.Returns (x64HostNativeSem DecodeRel₂ hostOf maxStack) entry abi ins rc :=
  CodeImage.Returns.mono_sem (fun h => h) hret

/-- Operational `Returns` transport along decoder widening on host-free `x64NativeSem`. -/
public theorem x64NativeSem_returns_mono_decode
    {DecodeRel₁ DecodeRel₂ : DecodeRelType}
    (himpl : ∀ bs sz inst pc labels,
      DecodeRel₁ bs sz inst pc labels → DecodeRel₂ bs sz inst pc labels)
    {maxStack : Nat}
    {img : CodeImage} {entry : String} {abi : NativeAbi} {ins : NativeInputs} {rc : BitVec 64}
    (hret : img.Returns (x64NativeSem DecodeRel₁ maxStack) entry abi ins rc) :
    img.Returns (x64NativeSem DecodeRel₂ maxStack) entry abi ins rc :=
  CodeImage.Returns.mono_sem
    (sem₁ := x64NativeSem DecodeRel₂ maxStack)
    (sem₂ := x64NativeSem DecodeRel₁ maxStack)
    (fun ⟨baseAddr, h, off, inBufs, scrBufs, s, ra, R, st',
        hfit, hload, hent, hoff, hconf, hsteps, hpc, hrax⟩ =>
      ⟨baseAddr, h, off, inBufs, scrBufs, s, ra, R, st',
        hfit, hload.mono himpl, hent, hoff, hconf, hsteps, hpc, hrax⟩)
    hret

/-- Generic `JitExecSpec` / `FnSpec` -> domain-gated `CodeImage.Spec` lifting theorem for a pinned
`Host` family `hostOf`. -/
public theorem x64_hostSpec_of_fnSpec
    {DecodeRel : DecodeRelType} {hostOf : Int64 → _root_.Host} {maxStack : Nat}
    {img : CodeImage} {domOk : NativeDom} {entry : String} {abi : NativeAbi}
    {as : List Ty} {spec : Spec as [i64]} {bound nX : Nat} {Q : NativePost}
    (hwf : img.WellFormed (x64HostNativeSem DecodeRel hostOf maxStack) entry abi)
    (hdomAbi : ∀ ins, domOk ins = true → abi.wellFormed ins.size = true)
    (hbound : bound ≤ maxStack) (hM : maxStack < 2 ^ 64)
    (hconfEx : ∀ ins, domOk ins = true →
      ∃ (baseAddr : Int64) (off : Nat) (inBufs scrBufs : List (BitVec 64 × List UInt8))
        (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧
        img.entry? entry = some off ∧ off < img.text.size ∧
        X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra maxStack R)
    (hloadAll : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      JitCodeLoaded DecodeRel (codeImageToJitImage img) baseAddr (hostOf baseAddr) ∧
      x64Target.FnSpec (hostOf baseAddr) entry spec bound nX)
    (hpre : ∀ baseAddr ins, domOk ins = true →
      ∀ inBufs scrBufs s ra R,
      X64ConformingCall img baseAddr abi ins inBufs scrBufs s ra bound R →
      ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m →
        ∃ args : Tup Val as,
          x64Target.ArgsIn args s ∧
          spec args m (fun rets _ => ∃ rc, rets = (rc, ()) ∧ Q ins rc) (fun _ _ _ _ => False)) :
    img.Spec (x64HostNativeSem DecodeRel hostOf maxStack) domOk entry abi Q := by
  refine ⟨hwf, hdomAbi, bound, hbound, hM, hconfEx, fun baseAddr hfit => ?_⟩
  obtain ⟨hload, hfn⟩ := hloadAll baseAddr hfit
  refine ⟨hload, fun off hent _ ins hdom inBufs scrBufs s ra R hconf => ?_⟩
  have hentJ : (codeImageToJitImage img).entry? entry = some off := by
    rwa [entry?_codeImageToJitImage]
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hentJ
  obtain ⟨m, hm, hmEq⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  obtain ⟨args, hargs, hspec⟩ := hpre baseAddr ins hdom inBufs scrBufs s ra R hconf m hm
  letI : _root_.Host := hostOf baseAddr
  rw [← hlbl]
  refine eventually_weaken _ _ _ _ ?_
    (x64_of_returns (hh := hostOf baseAddr) hfn hspec s ra R hargs hconf.sp_align hmEq)
  rintro st ⟨hpc, hcal, hrsp, rets, m', ⟨rc, rfl, hq⟩, hrets, hmem'⟩
  have hrax : st.data.regs.get64 .rax = rc := x64Init.retsIn_singleton rc st.data hrets
  exact ⟨hpc, hcal, hrsp, hrax ▸ hq, m', hmem'⟩

/-- Operational observation constructor for `x64HostNativeSem`: any concrete Kraken x86-64
`Eventually` derivation from a conforming call state at `baseAddr₀` yields a direct operational
`X64Steps` witness of `CodeImage.Returns`. -/
public theorem x64_returns_of_eventually
    {DecodeRel : DecodeRelType} {hostOf : Int64 → _root_.Host} {maxStack : Nat}
    {img : CodeImage} {entry : String} {abi : NativeAbi}
    {ins : NativeInputs} {rc : BitVec 64}
    (baseAddr₀ : Int64)
    (hfit₀ : baseAddr₀.toUInt64.toNat + img.text.size < 2 ^ 64)
    (off : Nat) (hent : img.entry? entry = some off) (hoff : off < img.text.size)
    (inBufs scrBufs : List (BitVec 64 × List UInt8)) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop)
    (hconf : X64ConformingCall img baseAddr₀ abi ins inBufs scrBufs s ra maxStack R)
    (hev : letI := hostOf baseAddr₀
      Eventually (step1 (@Host.exe (hostOf baseAddr₀)))
        (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = rc)
        ⟨s, baseAddr₀ + Int64.ofNat off⟩) :
    img.Returns (x64HostNativeSem DecodeRel hostOf maxStack) entry abi ins rc := by
  letI := hostOf baseAddr₀
  obtain ⟨st', hsteps, hpc, hrax⟩ := x64_eventually_exists_steps hev
  exact ⟨baseAddr₀, off, inBufs, scrBufs, s, ra, R, st', hfit₀, hent, hoff, hconf, hsteps,
    hpc, hrax⟩

/-! ## 5. Verified Kraken x86-64 `Host` Families (Validated & Literal-Lowered) -/

private theorem x64_host_ext {h₁ h₂ : _root_.Host}
    (hp : h₁.prog = h₂.prog) (hl : h₁.layout = h₂.layout) : h₁ = h₂ := by
  cases h₁; cases h₂; cases hp; cases hl; rfl

private theorem x64_toLayout_sizeBefore_indep (prog : _root_.Program) (lm : LoweredModule)
    (hwf : LoweredModuleWf lm) (b1 b2 : Int64) :
    (Kraken.Layout.apply (lm.toLayout hwf prog b1) prog).sizeBefore prog.length =
    (Kraken.Layout.apply (lm.toLayout hwf prog b2) prog).sizeBefore prog.length := rfl

/-- Construct a verified Kraken x86-64 `Host` family from any `ofAmd64ValidatedCodeImage` build. -/
@[instance_reducible] public noncomputable def x64HostOfValidated (globals : List String)
    (prog : _root_.Program) (img : CodeImage)
    (hbuild : ofAmd64ValidatedCodeImage globals prog = .ok img)
    (baseAddr : Int64) : _root_.Host :=
  let hex := ofAmd64ValidatedCodeImage_spec globals prog img hbuild
  let lm := hex.choose
  let hrest := hex.choose_spec
  let jimg := hrest.choose
  let hdata := hrest.choose_spec
  let hlow := hdata.1
  let hchk := hdata.2.1
  let himgA := hdata.2.2.1
  let hwf := lowerDirectives_wf globals prog false lm hlow
  have hsz : jimg.text.size < 2 ^ 63 := by
    have heq := hdata.2.2.2.1
    have hlt := hdata.2.2.2.2.2.2.2.1
    rw [heq] at hlt
    exact hlt
  have hfit0 : (0 : Int64).toUInt64.toNat + jimg.text.size < 2 ^ 64 := by
    change 0 + jimg.text.size < 2 ^ 64; omega
  have hsmall :
      (Kraken.Layout.apply (lm.toLayout hwf prog baseAddr) prog).sizeBefore prog.length <
        2 ^ 64 := by
    obtain ⟨h0, hprog0, hlay0, hload0⟩ :=
      jitImage_ofAmd64_refines_host hlow hchk himgA 0 hfit0
    have hsb := hload0.refines_host.2.1
    rw [x64_toLayout_sizeBefore_indep prog lm hwf baseAddr 0, ← hlay0, ← hprog0]
    exact hsb
  mkX64Host prog (lm.toLayout hwf prog baseAddr) hsmall

public theorem x64HostOfValidated_loaded (globals : List String) (prog : _root_.Program)
    (img : CodeImage) (hbuild : ofAmd64ValidatedCodeImage globals prog = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    (x64HostOfValidated globals prog img hbuild baseAddr).prog = prog ∧
    JitCodeLoaded M0DecodeRel (codeImageToJitImage img) baseAddr
      (x64HostOfValidated globals prog img hbuild baseAddr) := by
  let hex := ofAmd64ValidatedCodeImage_spec globals prog img hbuild
  let lm := hex.choose
  let hrest := hex.choose_spec
  let jimg := hrest.choose
  let hdata := hrest.choose_spec
  have hfitJ : baseAddr.toUInt64.toNat + jimg.text.size < 2 ^ 64 := by
    have heq := hdata.2.2.2.1
    rw [heq] at hfit
    exact hfit
  obtain ⟨h, hprog, hlay, hload⟩ :=
    jitImage_ofAmd64_refines_host hdata.1 hdata.2.1 hdata.2.2.1 baseAddr hfitJ
  have hEqHost : h = x64HostOfValidated globals prog img hbuild baseAddr :=
    x64_host_ext hprog hlay
  refine ⟨rfl, ?_⟩
  rw [hdata.2.2.2.2.1, ← hEqHost]
  exact hload

/-- Construct a verified Kraken x86-64 `Host` family from a kernel-checked literal `LoweredModule`
(`checkLoweredLit`, `checkLabelsMatchProg`, `ofLoweredAmd64CodeImage`), supporting unconditional
`verified_image_proven` procedures. -/
@[instance_reducible] public noncomputable def x64HostOfLowered (prog : _root_.Program)
    (lm : LoweredModule) (img : CodeImage)
    (hlit : checkLoweredLit prog lm = true)
    (hlbls : checkLabelsMatchProg prog lm = true)
    (hbuild : ofLoweredAmd64CodeImage lm = .ok img)
    (baseAddr : Int64) : _root_.Host :=
  let hex := ofLoweredAmd64CodeImage_spec lm img hbuild
  let jimg := hex.choose
  let hdata := hex.choose_spec
  let hwf := checkLoweredLit_wf prog lm hlit
  have hsz : jimg.text.size < 2 ^ 63 := by
    have heq := hdata.2.1
    have hlt := hdata.2.2.2.2.2.1
    rw [heq] at hlt
    exact hlt
  have hfit0 : (0 : Int64).toUInt64.toNat + jimg.text.size < 2 ^ 64 := by
    change 0 + jimg.text.size < 2 ^ 64; omega
  have hsmall :
      (Kraken.Layout.apply (lm.toLayout hwf prog baseAddr) prog).sizeBefore prog.length <
        2 ^ 64 := by
    obtain ⟨h0, hprog0, hlay0, hload0⟩ :=
      jitImage_ofLit_refines_host hlit hlbls hdata.1 0 hfit0
    have hsb := hload0.refines_host.2.1
    rw [x64_toLayout_sizeBefore_indep prog lm hwf baseAddr 0, ← hlay0, ← hprog0]
    exact hsb
  mkX64Host prog (lm.toLayout hwf prog baseAddr) hsmall

public theorem x64HostOfLowered_loaded (prog : _root_.Program) (lm : LoweredModule)
    (img : CodeImage) (hlit : checkLoweredLit prog lm = true)
    (hlbls : checkLabelsMatchProg prog lm = true)
    (hbuild : ofLoweredAmd64CodeImage lm = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    (x64HostOfLowered prog lm img hlit hlbls hbuild baseAddr).prog = prog ∧
    JitCodeLoaded M0DecodeRel (codeImageToJitImage img) baseAddr
      (x64HostOfLowered prog lm img hlit hlbls hbuild baseAddr) := by
  let hex := ofLoweredAmd64CodeImage_spec lm img hbuild
  let jimg := hex.choose
  let hdata := hex.choose_spec
  have hfitJ : baseAddr.toUInt64.toNat + jimg.text.size < 2 ^ 64 := by
    have heq := hdata.2.1
    rw [heq] at hfit
    exact hfit
  obtain ⟨h, hprog, hlay, hload⟩ :=
    jitImage_ofLit_refines_host hlit hlbls hdata.1 baseAddr hfitJ
  have hEqHost : h = x64HostOfLowered prog lm img hlit hlbls hbuild baseAddr :=
    x64_host_ext hprog hlay
  refine ⟨rfl, ?_⟩
  rw [hdata.2.2.1, ← hEqHost]
  exact hload

/-! ## 6. Real Verified LeanQbe Workload: `LratBytes` (`lrat_check_bytes`) on x86-64 -/

/-- Exact 6-register SysV x86-64 C ABI for `lrat_check_bytes(cnf, cnf_len, prf, prf_len, work,
work_len)` with zero-filled mutable scratch `#[workLen]` excluded from `NativeInputs`. -/
@[expose] public def lratAbi (workLen : Nat := 512) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[workLen]

/-- Decidable input domain for `lrat_check_bytes`: at least 2 read-only input slices (`cnf`, `prf`)
with combined input + scratch size `≤ 2^40` B. -/
@[expose] public def lratDom (workLen : Nat := 512) : NativeDom :=
  nativeArenaDom (lratAbi workLen) maxNativeArenaBytes

/-- Soundness postcondition for `lrat_check_bytes`: returns `0` or `1`, and `1` implies the input
DIMACS byte buffer `ins[0]` parses to an unsatisfiable CNF. -/
@[expose] public def lratPost : NativePost :=
  fun ins rc =>
    (rc = 0#64 ∨ rc = 1#64) ∧
    (rc = 1#64 → (h : 0 < ins.size) →
      ∃ cnf, parseDimacs ins[0] = some cnf ∧ cnf.Unsat)

/-- Pure, non-ELF validated x86-64 `CodeImage` builder for `LeanQbe.T.Amd64.LratBytes.lratCert`. -/
@[expose] public noncomputable def lratBuildX64 : Except String CodeImage :=
  ofAmd64ValidatedCodeImage ["lrat_check_bytes"] LeanQbe.T.Amd64.LratBytes.lratCert.code

/-- Verified Kraken x86-64 `Host` family induced by `lratBuildX64 = .ok img`. -/
@[instance_reducible] public noncomputable def lratX64HostOf (img : CodeImage)
    (hbuild : lratBuildX64 = .ok img) (baseAddr : Int64) : _root_.Host :=
  x64HostOfValidated ["lrat_check_bytes"] LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild
    baseAddr

/-- `JitCodeLoaded` witness for `lratX64HostOf` at every non-wrapping `baseAddr`. -/
public theorem lratX64HostOf_loaded (img : CodeImage) (hbuild : lratBuildX64 = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    JitCodeLoaded M0DecodeRel (codeImageToJitImage img) baseAddr
      (lratX64HostOf img hbuild baseAddr) :=
  (x64HostOfValidated_loaded ["lrat_check_bytes"]
    LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild baseAddr hfit).2

private theorem lratX64_bound_le :
    LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes" ≤ maxNativeStack :=
  LeanQbe.T.Amd64.LratBytes.compiled.bound_le "lrat_check_bytes"

/-- Zero-reproof domain-gated machine-level `CodeImage.Spec` for `lrat_check_bytes` on x86-64. -/
public theorem lratBuildX64_sound (img : CodeImage) (hbuild : lratBuildX64 = .ok img)
    (workLen : Nat := 512) :
    img.Spec (x64HostNativeSem M0DecodeRel (lratX64HostOf img hbuild))
      (lratDom workLen) "lrat_check_bytes" (lratAbi workLen) lratPost := by
  obtain ⟨_, _, _, _, _, _, _, harch, _, hsz63, hcov⟩ :=
    ofAmd64ValidatedCodeImage_spec ["lrat_check_bytes"]
      LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild
  have hent := hcov "lrat_check_bytes" (by simp)
  have hwf : img.WellFormed (x64HostNativeSem M0DecodeRel (lratX64HostOf img hbuild))
      "lrat_check_bytes" (lratAbi workLen) :=
    ⟨harch, hent, by simp [NativeAbi.scratchWellFormed, lratAbi, NativeAbi.ofArgs]⟩
  apply x64_hostSpec_of_fnSpec (as := [i64, i64, i64, i64, i64, i64])
    hwf (fun _ hdom => NativeAbi.wellFormed_of_guardDom hdom)
    lratX64_bound_le (by decide)
    (fun ins hdom => x64_conformingCall_of_dom hsz63 hent (Nat.le_refl _) hdom)
  · intro baseAddr hfit
    obtain ⟨hprog, hload⟩ := x64HostOfValidated_loaded ["lrat_check_bytes"]
      LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild baseAddr hfit
    refine ⟨hload, ?_⟩
    have hc : LeanQbe.T.Amd64.LratBytes.compiled.code.IsInfixAt
        (lratX64HostOf img hbuild baseAddr).prog 0 := by
      dsimp only [lratX64HostOf]; rw [hprog]; exact List.prefix_refl _
    have hfn := (LeanQbe.T.Amd64.LratBytes.lrat_bytes_module_fnspec
      (hh := lratX64HostOf img hbuild baseAddr) 0 hc hload.labels_unique
      (f := ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩)
      (by simp [lratBytesModule, lratBytesFns])).2
    simpa [lratBytesEnv, mkLratBytesEnv] using hfn
  · intro baseAddr ins _ inBufs scrBufs s ra R hconf m hm
    have hwfAbi := hconf.abi_wf
    have hinsLen : 2 ≤ ins.size := by
      simp [NativeAbi.wellFormed, lratAbi, NativeAbi.ofArgs] at hwfAbi
      omega
    rcases hconf.matches_inputs with ⟨hinLen, hinEq⟩
    rcases hconf.matches_scratch with ⟨hscrLen, _⟩
    have hinLen2 : 2 ≤ inBufs.length := by omega
    have hscrLen1 : scrBufs.length = 1 := by simpa [lratAbi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
    · simp at hinLen2
    · simp at hinLen2
    · rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
      · simp at hscrLen1
      · rcases scrRest with _ | ⟨_, _⟩
        · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hconf.no_wrap_in (p0, b0) (by simp)
          have hnw1 : p1.toNat + b1.length < 2 ^ 64 := hconf.no_wrap_in (p1, b1) (by simp)
          have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hconf.no_wrap_scr (p2, b2) (by simp)
          have h0 : s.regs.get64 .rdi = p0 := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 0 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h1 : s.regs.get64 .rsi = BitVec.ofNat 64 b0.length := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 1 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h2 : s.regs.get64 .rdx = p1 := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 2 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h3 : s.regs.get64 .rcx = BitVec.ofNat 64 b1.length := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 3 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h4 : s.regs.get64 .r8 = p2 := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 4 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have h5 : s.regs.get64 .r9 = BitVec.ofNat 64 b2.length := by
            simpa [x64AbiReg, evalNativeArg, lratAbi, NativeAbi.ofArgs] using
              hconf.args_in 5 (by simp [lratAbi, NativeAbi.ofArgs]) (by decide)
          have hm' : ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆
              arenaMem inRest) m := by
            dsimp only [arenaMem] at hm
            rw [Std.ExtHashMap.sep_emp] at hm
            have hreg : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
                region p2 b2.length) m :=
              sep_mono_r (fun _ hf => ⟨b2, rfl, hf.symm⟩) hm
            have hassoc : ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆
                region p2 b2.length) =
                ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆ arenaMem inRest) := by
              calc ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆ region p2 b2.length)
                _ = (Eq (b0.At p0) ⋆
                      ((Eq (b1.At p1) ⋆ arenaMem inRest) ⋆ region p2 b2.length)) := by
                      rw [sep_assoc]
                _ = (Eq (b0.At p0) ⋆
                      (Eq (b1.At p1) ⋆ (arenaMem inRest ⋆ region p2 b2.length))) := by
                      rw [sep_assoc]
                _ = (Eq (b0.At p0) ⋆
                      (Eq (b1.At p1) ⋆ (region p2 b2.length ⋆ arenaMem inRest))) := by
                      rw [sep_comm (arenaMem inRest) (region p2 b2.length)]
                _ = ((Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ region p2 b2.length) ⋆ arenaMem inRest) := by
                      simp only [sep_assoc]
            exact sep_cast hreg hassoc
          have hargs : x64Target.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
              (p0, BitVec.ofNat 64 b0.length, p1, BitVec.ofNat 64 b1.length,
               p2, BitVec.ofNat 64 b2.length, ()) s :=
            x64BenchAbi.argsIn_6 h0 h1 h2 h3 h4 h5
          refine ⟨(p0, BitVec.ofNat 64 b0.length, p1, BitVec.ofNat 64 b1.length,
              p2, BitVec.ofNat 64 b2.length, ()), hargs, ?_⟩
          refine ⟨p0, p1, p2, b0, b1, b2.length, arenaMem inRest, rfl, hnw0, hnw1, hnw2, hm',
            fun r m' hr01 hunsat _ => ⟨r, rfl, hr01, fun h1' hpos => ?_⟩⟩
          have hb0 : b0 = ins[0] := hinEq 0 hpos
          rw [← hb0]
          exact hunsat h1'
        · simp at hscrLen1

/-- Concrete `VerifiedProc` descriptor for x86-64 `lrat_check_bytes`. -/
@[expose] public noncomputable def lratX64Proc (img : CodeImage) (hbuild : lratBuildX64 = .ok img)
    (workLen : Nat := 512) : VerifiedProc where
  sem := x64HostNativeSem M0DecodeRel (lratX64HostOf img hbuild)
  image := img
  domOk := lratDom workLen
  entry := "lrat_check_bytes"
  abi := lratAbi workLen
  post := lratPost
  sound := lratBuildX64_sound img hbuild workLen

private def lratNvInBufs (cnfBytes prfBytes : List UInt8) : List (BitVec 64 × List UInt8) :=
  [(nvCnfPtr, cnfBytes), (nvPrfPtr cnfBytes, prfBytes)]

private def lratNvScrBufs (cnfBytes prfBytes : List UInt8) : List (BitVec 64 × List UInt8) :=
  [(nvWorkPtr cnfBytes prfBytes, List.replicate 512 0)]

private theorem lratNvBufs_arenaMem (cnfBytes prfBytes : List UInt8)
    (hcb : cnfBytes.length ≤ 3000) (hpb : prfBytes.length ≤ 3000) :
    (arenaMem (lratNvInBufs cnfBytes prfBytes) ⋆ arenaMem (lratNvScrBufs cnfBytes prfBytes))
      ((lratBytesPayload cnfBytes prfBytes).At 0x1000#64) := by
  have h512 : (List.replicate 512 (0 : UInt8)).length = 512 := List.length_replicate
  have h1 := Mem.At_append_sep (cnfBytes ++ prfBytes) (List.replicate 512 0) nvCnfPtr
    (by simp only [List.length_append, h512]; omega)
  rw [show nvCnfPtr + BitVec.ofNat 64 (cnfBytes ++ prfBytes).length =
      nvWorkPtr cnfBytes prfBytes by grind] at h1
  have h2 := Mem.At_append_sep cnfBytes prfBytes nvCnfPtr (by omega)
  have h0 : Eq (((cnfBytes ++ prfBytes) ++ List.replicate 512 0).At nvCnfPtr)
      ((lratBytesPayload cnfBytes prfBytes).At 0x1000#64) := rfl
  rw [h1, h2] at h0
  dsimp only [lratNvInBufs, lratNvScrBufs, arenaMem]
  rw [Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_emp]
  exact h0

private theorem lratNv_conforming (img : CodeImage) (cnfBytes prfBytes : List UInt8)
    (hcb : cnfBytes.length ≤ 3000) (hpb : prfBytes.length ≤ 3000) :
    ∃ R, X64ConformingCall img 0x400000 (lratAbi 512) #[cnfBytes, prfBytes]
      (lratNvInBufs cnfBytes prfBytes) (lratNvScrBufs cnfBytes prfBytes)
      (x64InitState maxNativeStack (lratBytesPayload cnfBytes prfBytes)
        (lratBytesArgs cnfBytes prfBytes))
      0x1234 maxNativeStack R := by
  let s := x64InitState maxNativeStack (lratBytesPayload cnfBytes prfBytes)
    (lratBytesArgs cnfBytes prfBytes)
  have hspEq : s.regs.get64 .rsp = 0x0ff8#64 :=
    x64Init.get_sp maxNativeStack (lratBytesPayload cnfBytes prfBytes)
      (lratBytesArgs cnfBytes prfBytes)
  have hpayLen : (lratBytesPayload cnfBytes prfBytes).length ≤ maxNativeArenaBytes := by
    rw [lratBytesPayload_length]; unfold maxNativeArenaBytes; omega
  have hsplit := x64_initMem_split_bound 0x1234 (lratBytesPayload cnfBytes prfBytes)
    maxNativeStack (Nat.le_refl _) hpayLen
  have hmemA : s.dmem =⋆
      (arenaMem (lratNvInBufs cnfBytes prfBytes) ⋆ arenaMem (lratNvScrBufs cnfBytes prfBytes)) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
        cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) := by
    rw [hspEq]
    exact sep_mono (fun _ hL =>
      sep_mono (fun _ heq => heq ▸ lratNvBufs_arenaMem cnfBytes prfBytes hcb hpb) hL) hsplit
  have hargsIn := x64Init.argsIn maxNativeStack (lratBytesPayload cnfBytes prfBytes)
    (lratBytesArgs cnfBytes prfBytes) (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : x64Target.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm
  subst hlocsEq
  rcases htrel with _ | ⟨hrdi, _ | ⟨hrsi, _ | ⟨hrdx, _ | ⟨hrcx, _ | ⟨hr8, _ | ⟨hr9, _⟩⟩⟩⟩⟩⟩
  have hptr : nvCnfPtr.toNat = 4096 := rfl
  refine ⟨Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)),
    { matches_inputs := ⟨rfl, fun i hi => by
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by
        match j, hj with
        | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb
        simp only [lratNvInBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · change nvCnfPtr.toNat + cnfBytes.length < 2 ^ 64; omega
        · change (nvPrfPtr cnfBytes).toNat + prfBytes.length < 2 ^ 64
          simp only [nvPrfPtr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      no_wrap_scr := by
        intro b hb
        simp only [lratNvScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        change (nvWorkPtr cnfBytes prfBytes).toNat + (List.replicate 512 (0 : UInt8)).length <
          2 ^ 64
        simp only [nvWorkPtr, nvPrfPtr, List.length_replicate,
          BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      abi_wf := by simp [NativeAbi.wellFormed, lratAbi, NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => exact hrdi.2
        | 1, _, _ => exact hrsi.2
        | 2, _, _ => exact hrdx.2
        | 3, _, _ => exact hrcx.2
        | 4, _, _ => exact hr8.2
        | 5, _, _ =>
          change s.regs.get64 .r9 = BitVec.ofNat 64 (List.replicate 512 (0 : UInt8)).length
          rw [List.length_replicate]
          exact hr9.2
      sp_align := by rw [hspEq]; decide
      mem_sep := hmemA }⟩

private theorem lratX64_nv_run_spec (img : CodeImage) (hbuild : lratBuildX64 = .ok img)
    (mainSpec : Spec [i64, i64, i64, i64, i64, i64] [i64])
    (hsound : ∀ f ∈ lratBytesFns, ∀ args m Q X,
      mkLratBytesEnv mainSpec f.name f.as f.rs args m Q X →
      Func.spec (mkLratBytesEnv mainSpec) f.body args m Q X)
    (hnoex : ∀ args m Q X X', mainSpec args m Q X → mainSpec args m Q X')
    (cnfBytes prfBytes : List UInt8) (rc : BitVec 64)
    (hcb : cnfBytes.length ≤ 3000) (hpb : prfBytes.length ≤ 3000)
    (hspec : mainSpec (lratBytesArgs cnfBytes prfBytes)
      ((lratBytesPayload cnfBytes prfBytes).At 0x1000#64)
      (fun rs _ => rs = (rc, ())) (fun _ _ _ _ => False)) :
    (lratX64Proc img hbuild).image.Returns (lratX64Proc img hbuild).sem
      "lrat_check_bytes" (lratAbi 512) #[cnfBytes, prfBytes] rc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsz63, hcov⟩ :=
    ofAmd64ValidatedCodeImage_spec ["lrat_check_bytes"]
      LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild
  obtain ⟨off, hent, hoff⟩ := hcov "lrat_check_bytes" (by simp)
  have hfit0 : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    change 0x400000 + img.text.size < 2 ^ 64; omega
  obtain ⟨hprog, hload⟩ := x64HostOfValidated_loaded ["lrat_check_bytes"]
    LeanQbe.T.Amd64.LratBytes.lratCert.code img hbuild 0x400000 hfit0
  have hentJ : (codeImageToJitImage img).entry? "lrat_check_bytes" = some off := by
    rwa [entry?_codeImageToJitImage]
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hentJ
  let h := lratX64HostOf img hbuild 0x400000
  have hc : LeanQbe.T.Amd64.LratBytes.compiled.code.IsInfixAt h.prog 0 := by
    dsimp only [h, lratX64HostOf]; rw [hprog]; exact List.prefix_refl _
  have hfn : x64Target.FnSpec h "lrat_check_bytes" mainSpec
      (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes") 0 := by
    simpa [mkLratBytesEnv] using
      (lrat_mk_module_fnspec_abi x64BenchAbi h LeanQbe.T.Amd64.LratBytes.compiled
        LeanQbe.T.Amd64.LratBytes.lratBytesFns_supportsSource mainSpec hsound hnoex
        0 hc hload.labels_unique
        (f := ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩)
        (by simp [lratBytesModule, lratBytesFns])).2
  let s := x64InitState maxNativeStack (lratBytesPayload cnfBytes prfBytes)
    (lratBytesArgs cnfBytes prfBytes)
  have hspEq : s.regs.get64 .rsp = 0x0ff8#64 :=
    x64Init.get_sp maxNativeStack (lratBytesPayload cnfBytes prfBytes)
      (lratBytesArgs cnfBytes prfBytes)
  have hpayLen : (lratBytesPayload cnfBytes prfBytes).length ≤ maxNativeArenaBytes := by
    rw [lratBytesPayload_length]; unfold maxNativeArenaBytes; omega
  have hsplit := x64_initMem_split_bound 0x1234 (lratBytesPayload cnfBytes prfBytes)
    (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes") lratX64_bound_le hpayLen
  have hmem : s.dmem =⋆ Eq ((lratBytesPayload cnfBytes prfBytes).At 0x1000#64) ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes"))
          (LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack -
          LeanQbe.T.Amd64.LratBytes.compiled.bound "lrat_check_bytes")).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) := by
    rw [hspEq]; exact hsplit
  have hargs : x64Target.ArgsIn (lratBytesArgs cnfBytes prfBytes) s :=
    x64Init.argsIn maxNativeStack (lratBytesPayload cnfBytes prfBytes)
      (lratBytesArgs cnfBytes prfBytes) (by decide)
  have hev : letI := lratX64HostOf img hbuild 0x400000
      Eventually (step1 (@Host.exe (lratX64HostOf img hbuild 0x400000)))
        (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = rc)
        ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ := by
    letI : _root_.Host := h
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ ?_
      (x64_of_returns (hh := h) hfn hspec s 0x1234 _ hargs (by rw [hspEq]; decide) hmem)
    rintro st ⟨hpc, _, _, _, _, rfl, hrets, _⟩
    exact ⟨hpc, x64Init.retsIn_singleton rc st.data hrets⟩
  obtain ⟨R, hconf⟩ := lratNv_conforming img cnfBytes prfBytes hcb hpb
  exact x64_returns_of_eventually (hostOf := lratX64HostOf img hbuild) 0x400000 hfit0 off hent hoff
    (lratNvInBufs cnfBytes prfBytes) (lratNvScrBufs cnfBytes prfBytes) s 0x1234 R hconf hev

/-- Operational Kraken x86-64 `X64Steps` `Returns` witness for accepting LRAT proof (`rc = 1`). -/
public theorem lratX64_returns_accept (img : CodeImage) (hbuild : lratBuildX64 = .ok img) :
    (lratX64Proc img hbuild).image.Returns (lratX64Proc img hbuild).sem
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratAcceptBytes] 1#64 :=
  lratX64_nv_run_spec img hbuild lratCheckBytesAcceptSpec lratBytesAcceptEnv_sound
    (fun _ _ _ _ _ h => h) nvDimacsBytes nvLratAcceptBytes 1#64 (by simp) (by simp)
    ⟨nvCnfPtr, nvPrfPtr nvDimacsBytes, nvWorkPtr nvDimacsBytes nvLratAcceptBytes, emp,
      rfl, by simp [nvCnfPtr], by simp [nvPrfPtr, nvCnfPtr],
      by simp [nvWorkPtr, nvPrfPtr, nvCnfPtr],
      by rw [sep_emp]; exact lratBytesPayload_sep _ _ (by simp) (by simp),
      fun _ _ _ => rfl⟩

/-- Operational Kraken x86-64 `X64Steps` `Returns` witness for rejecting LRAT proof (`rc = 0`). -/
public theorem lratX64_returns_reject (img : CodeImage) (hbuild : lratBuildX64 = .ok img) :
    (lratX64Proc img hbuild).image.Returns (lratX64Proc img hbuild).sem
      "lrat_check_bytes" (lratAbi 512) #[nvDimacsBytes, nvLratRejectBytes] 0#64 :=
  lratX64_nv_run_spec img hbuild lratCheckBytesRejectSpec lratBytesRejectEnv_sound
    (fun _ _ _ _ _ h => h) nvDimacsBytes nvLratRejectBytes 0#64 (by simp) (by simp)
    ⟨nvCnfPtr, nvPrfPtr nvDimacsBytes, nvWorkPtr nvDimacsBytes nvLratRejectBytes, emp,
      rfl, by simp [nvCnfPtr], by simp [nvPrfPtr, nvCnfPtr],
      by simp [nvWorkPtr, nvPrfPtr, nvCnfPtr],
      by rw [sep_emp]; exact lratBytesPayload_sep _ _ (by simp) (by simp),
      fun _ _ => rfl⟩

private theorem lratDom_of_len_le {w : Nat} {a b : List UInt8}
    (ha : a.length ≤ 3000) (hb : b.length ≤ 3000) (hw : w ≤ 1000000) :
    lratDom w #[a, b] = true := by
  simp only [lratDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [NativeAbi.wellFormed, lratAbi, NativeAbi.ofArgs]
  · simp only [lratAbi, NativeAbi.ofArgs, maxNativeArenaBytes, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- Domain validity of the concrete non-vacuity LRAT input pair. -/
public theorem lratDom_nvAccept :
    lratDom 512 #[nvDimacsBytes, nvLratAcceptBytes] = true :=
  lratDom_of_len_le (by simp) (by simp) (by decide)

/-- Domain validity of the concrete rejecting LRAT input pair. -/
public theorem lratDom_nvReject :
    lratDom 512 #[nvDimacsBytes, nvLratRejectBytes] = true :=
  lratDom_of_len_le (by simp) (by simp) (by decide)

/-- Machine-level `NonVacuous` theorem for `lratX64Proc` (`<= std3`, `0` custom axioms). -/
public theorem lratX64Proc_nonVacuous (img : CodeImage) (hbuild : lratBuildX64 = .ok img) :
    (lratX64Proc img hbuild).NonVacuous :=
  ⟨#[nvDimacsBytes, nvLratAcceptBytes], 1#64, lratDom_nvAccept, lratX64_returns_accept img hbuild⟩

end LeanQbe.T.Amd64.NativeBridge
