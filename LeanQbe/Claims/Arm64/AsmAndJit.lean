module
public import LeanQbe.T.Arm64.Asm.LayoutBridge
public import LeanQbe.T.Arm64.Asm.JitBridge
/-!
# AArch64 Assembled Layout, ELF `.o` Roundtrip & JIT Spec (`LeanQbe/Claims/Arm64/AsmAndJit.lean`)

**Assurance Level:** **L2 (Kraken assembly-level `step1` over directives)** paired with **static
L3 byte-image correspondence predicates** (`CodeImageRefinesHost Arm64DecodeRel`, `JitCodeLoaded`).

## Plain-English Claim
1. **Assembled layout bridge (`linkedCert_assembled_sound`, `linkedCert_assembled_sound_src`)**:
   Lifts any closed AArch64 `LinkedCert` lowered under `lowerDirectives ... false` (`loopAlign =
   false`) to `loweredHost` with `armTarget.FnSpec`, 4B slots (`loweredInsnSize_eq_four`),
   8B-aligned literal pool, and `CodeImageRefinesHost Arm64DecodeRel`.
2. **JIT & ELF `.o` bridge (`jitImage_linkedCert_sound*`, `jitImage_ofObj_linkedCert_sound_src`)**:
   Lifts relocation-free `ofArm64 ... false = .ok img` (and `JitImage.ofObj` `.o` readback) to
   `JitCodeLoaded Arm64DecodeRel` + `JitExecSpec` at `baseAddr + Int64.ofNat off`.

## Trusted Definitions (TCB) & Explicit Non-Claims / Known Gaps
* `Arm64DecodeRel`, `loweredInsnSize`, `lowerDirectives`, `emitText`, `loweredHost`, `ofArm64`,
  `JitImage.ofObj`, `Target.FnSpec`, `Mem 64`.
* **No byte-fetching step relation (`stepB`)**: `Eventually (step1 h.exe)` runs over Kraken
  directives; `CodeImageRefinesHost` and `JitCodeLoaded` are static predicates.
* `Arm64DecodeRel` uses handwritten decoder (`InsnRefinesLm`), `loopAlign = false`, and readable
  literal pool in `.text` (not XOM); provenance, `PROT_READ|EXEC` + icache + `memcmp`, no-wrap,
  AAPCS64 C ABI, disjoint memory, and hardware fetch remain external FFI obligations.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/
set_option autoImplicit false
namespace LeanQbe.Claims.Arm64.AsmAndJit
open Kraken Kraken.AArch64 LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Asm LeanQbe.T.Arm64.Asm
public section
section KeyDefinitions
/-- AArch64 decoder relation linking 32-bit `.text` machine words to `ResolvedInstr`. -/
public theorem arm64DecodeRel_def (word : BitVec 32) (ri : ResolvedInstr) :
    Arm64DecodeRel word ri ↔ decode word = some ri := Iff.rfl

/-- `CodeImageRefinesHost`: byte/literal-pool sizing, unique labels, bidirectional 4B-stride
`DecodeRel` + `InsnRefinesLm`, and 8B-aligned literal-pool word equality. -/
public theorem codeImageRefinesHost_def (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (bytes : ByteArray) (baseAddr : Int64) (lm : LoweredModule) (h : _root_.Host) :
    CodeImageRefinesHost DecodeRel bytes baseAddr lm h ↔
      (Kraken.Executable.sizeBefore h.exe h.prog.length = bytes.size ∧ lm.codeEnd ≤ bytes.size ∧
       lm.poolStart + 8 * lm.poolEntries.length = bytes.size) ∧ (@_root_.Host.LabelsUnique h ∧
       ∀ lb ∈ lm.labels, ∃ k : Nat, h.prog[k]? = some (.label lb.name) ∧
       Kraken.Executable.sizeBefore h.exe k = lb.offset ∧ (letI := h; Labels.label lb.name =
       h.addrOf k) ∧ h.addrOf k = baseAddr + .ofNat lb.offset) ∧ (∀ (k : Nat)
       (ins : _root_.Instr), h.prog[k]? = some (.instr ins) → ∃ i : Nat,
        ∃ (_hi : i < lm.insns.length), lm.insns[i].offset = 4 * i ∧
        Kraken.Executable.sizeBefore h.exe k = lm.insns[i].offset ∧
        h.addrOf k = baseAddr + .ofNat lm.insns[i].offset ∧
        DecodeRel (Arm64.Asm.readU32LE bytes lm.insns[i].offset) lm.insns[i].resolved ∧
        InsnRefinesLm lm ins lm.insns[i]) ∧ (∀ (i : Nat) (_hi : i < lm.insns.length), ∃ (k : Nat)
        (ins : _root_.Instr), h.prog[k]? = some (.instr ins) ∧ lm.insns[i].offset = 4 * i ∧
        Kraken.Executable.sizeBefore h.exe k = lm.insns[i].offset ∧
        h.addrOf k = baseAddr + .ofNat lm.insns[i].offset ∧
        DecodeRel (Arm64.Asm.readU32LE bytes lm.insns[i].offset) lm.insns[i].resolved ∧
        InsnRefinesLm lm ins lm.insns[i]) ∧ (∀ (i : Nat) (_hi : i < lm.insns.length) (slot : Nat),
        lm.insns[i].poolSlot? = some slot → ∃ (imm19 : BitVec 19)
        (hsl : slot < lm.poolEntries.length), ((∃ w rt, lm.insns[i].resolved = .ldr w rt (.lit
        imm19)) ∨ (∃ rt, lm.insns[i].resolved = .ldrsw rt (.lit imm19))) ∧ lm.poolStart % 8 = 0 ∧
        (lm.insns[i].offset : Int) + (imm19.signExtend 64).toInt * 4 =
          (lm.poolStart + 8 * slot : Int) ∧
        Arm64.Asm.readU64LE bytes (lm.poolStart + 8 * slot) = lm.poolEntries[slot]) := Iff.rfl

/-- `JitCodeLoaded`: valid `.aarch64` digest, `0` relocs, no wrap, `emitText lm`, refinement. -/
public theorem jitCodeLoaded_def (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (img : JitImage) (baseAddr : Int64) (lm : LoweredModule) (h : _root_.Host) :
    JitCodeLoaded DecodeRel img baseAddr lm h ↔ img.arch = .aarch64 ∧ img.verifyDigest = true ∧
      lm.relocs = [] ∧ baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 ∧ img.text = emitText lm ∧
      img.text.size = lm.poolStart + 8 * lm.poolEntries.length ∧ @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost DecodeRel img.text baseAddr lm h ∧ (∀ e ∈ img.entries, ∃ k : Nat,
        h.prog[k]? = some (.label e.name) ∧ Kraken.Executable.sizeBefore h.exe k = e.offset ∧
        (letI := h; Labels.label e.name = baseAddr + Int64.ofNat e.offset)) :=
  ⟨fun p => ⟨p.1, p.2, p.3, p.4, p.5, p.6, p.7, p.8, p.9⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
/-- `JitExecSpec`: witnesses `lm`, `h`, and offset `off ≤ img.text.size` with `JitCodeLoaded`,
entry PC `baseAddr + .ofNat off`, `armTarget.Defined`, and `armTarget.FnSpec`. -/
public theorem jitExecSpec_def (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (img : JitImage) (baseAddr : Int64) (entry : String) {as rs : List Ty} (spec : Spec as rs)
    (bound nX : Nat) : JitExecSpec DecodeRel img baseAddr entry spec bound nX ↔
      ∃ (lm : LoweredModule) (h : _root_.Host) (off : Nat),
        JitCodeLoaded DecodeRel img baseAddr lm h ∧ img.entry? entry = some off ∧
        off ≤ img.text.size ∧ (letI := h; Labels.label entry = baseAddr + Int64.ofNat off) ∧
        armTarget.Defined h entry ∧ armTarget.FnSpec h entry spec bound nX := Iff.rfl
end KeyDefinitions
/-- Every lowered AArch64 instruction slot under `LoweredModuleWf` occupies `4` bytes. -/
theorem loweredInsnSize_eq_four (lm : LoweredModule) (hwf : LoweredModuleWf lm) (j : Nat) :
    loweredInsnSize lm j = 4 := T.Arm64.Asm.loweredInsnSize_eq_four lm hwf j
/-- Closed AArch64 `LinkedCert` lifted to assembled bytes, literal pool, and `Host`. -/
theorem linkedCert_assembled_sound {L : TargetLayout armTarget} {lt : LegalTarget}
    {hcl : Rega.LabelClean armTarget.toIsa} {mod : Module} {ext₀ : List (SigEntry × Nat)}
    {exits : List Sym} {nX maxBound : Nat} (cert : LinkedCert armTarget L lt hcl mod ext₀ exits nX
    maxBound) (baseAddr : Int64) (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) (Γ : Env) (hacyc : mod.checkAcyclic = true)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ ext₀, armTarget.FnSpec (loweredHost baseAddr globals (cert.code ++
      exits.map armTarget.frame.label) false lm hlow hsz) p.1.1 (legalEnv lt (Env.ofModule mod Γ)
      p.1.1 p.1.2.1 p.1.2.2) p.2 nX) (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 →
      p.2 = q.2) ∧ (∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name)) {f : Fn} (hf : f ∈ mod.fns) :
    let h := loweredHost baseAddr globals (cert.code ++ exits.map armTarget.frame.label) false lm
      hlow hsz
    armTarget.Defined h f.name ∧ armTarget.FnSpec h f.name (legalEnv lt (Env.ofModule mod Γ) f.name
      (lt.legalSig f.as) (lt.legalSig f.rs)) (cert.bound f.name) nX ∧ CodeImageRefinesHost
      Arm64DecodeRel (emitText lm) baseAddr lm h ∧ @_root_.Host.LabelsUnique h :=
  T.Arm64.Asm.linkedCert_assembled_sound cert baseAddr globals lm hlow hsz Γ hacyc hwf hwp hext
    hext_uniq hf

/-- Source-level (`ext₀ = []`, no `legalEnv`) assembled AArch64 `LinkedCert` composition. -/
theorem linkedCert_assembled_sound_src {L : TargetLayout armTarget} {lt : LegalTarget}
    {hcl : Rega.LabelClean armTarget.toIsa} {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound) (baseAddr : Int64)
    (globals : List String) (lm : LoweredModule)
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
    (hsz : (emitText lm).size < 2 ^ 64) (Γ : Env) (hacyc : mod.checkAcyclic = true)
    (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns) (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    let h := loweredHost baseAddr globals (cert.code ++ exits.map armTarget.frame.label) false lm
      hlow hsz
    armTarget.Defined h f.name ∧ armTarget.FnSpec h f.name (Γ f.name f.as f.rs)
      (cert.bound f.name) nX ∧ CodeImageRefinesHost Arm64DecodeRel (emitText lm) baseAddr lm h ∧
    @_root_.Host.LabelsUnique h :=
  T.Arm64.Asm.linkedCert_assembled_sound_src cert baseAddr globals lm hlow hsz Γ hacyc hwf hwp hf
    has hrs hnoex

/-- Zero-reproof `ofArm64` JIT bridge upgrading any closed AArch64 `LinkedCert`. -/
theorem jitImage_linkedCert_sound {L : TargetLayout armTarget} {lt : LegalTarget}
    {hcl : Rega.LabelClean armTarget.toIsa} {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound) {globals : List String}
    {img : JitImage} (himg : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false
      = .ok img) (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ (lm : LoweredModule) (hlow : lowerDirectives globals (cert.code ++
      exits.map armTarget.frame.label) false = .ok lm) (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals (cert.code ++ exits.map armTarget.frame.label) false lm
        hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧ (∀ f ∈ mod.fns, armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as)
          (lt.legalSig f.rs)) (cert.bound f.name) nX) ∧ (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name (legalEnv lt (Env.ofModule mod Γ) f.name
          (lt.legalSig f.as) (lt.legalSig f.rs)) (cert.bound f.name) nX) :=
  T.Arm64.Asm.jitImage_linkedCert_sound cert himg baseAddr hfit Γ hacyc hwf hwp
/-- Source-level non-exiting `LinkedCert` AArch64 JIT composition (`Γ f.name f.as f.rs`). -/
theorem jitImage_linkedCert_sound_src {L : TargetLayout armTarget} {lt : LegalTarget}
    {hcl : Rega.LabelClean armTarget.toIsa} {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound) {globals : List String}
    {img : JitImage} (himg : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false
      = .ok img) (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hleg : LegalSigAll lt mod.fns) (hnoex : ∀ f ∈ mod.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    ∃ (lm : LoweredModule) (hlow : lowerDirectives globals (cert.code ++
      exits.map armTarget.frame.label) false = .ok lm) (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals (cert.code ++ exits.map armTarget.frame.label) false lm
        hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧ (∀ f ∈ mod.fns, armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX) ∧ (∀ f ∈ mod.fns,
        f.name ∈ globals → JitExecSpec Arm64DecodeRel img baseAddr f.name (Γ f.name f.as f.rs)
          (cert.bound f.name) nX) :=
  T.Arm64.Asm.jitImage_linkedCert_sound_src cert himg baseAddr hfit Γ hacyc hwf hwp hleg hnoex
/-- ELF64 `.o` roundtrip JIT composition (`JitImage.ofObj`) for AArch64 `LinkedCert`. -/
theorem jitImage_ofObj_linkedCert_sound_src {L : TargetLayout armTarget} {lt : LegalTarget}
    {hcl : Rega.LabelClean armTarget.toIsa} {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound) {globals : List String}
    {img₀ img : JitImage} {objBytes : ByteArray} (himg₀ : ofArm64 globals (cert.code ++
      exits.map armTarget.frame.label) false = .ok img₀) (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) (Γ : Env)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hleg : LegalSigAll lt mod.fns) (hnoex : ∀ f ∈ mod.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    img = img₀ ∧ (∃ obj, readObj objBytes = .ok obj ∧ obj.mach = .aarch64 ∧ obj.relocCount = 0 ∧
      obj.undefSyms = [] ∧ obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧ (∃ (lm :
      LoweredModule) (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label)
      false = .ok lm) (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals (cert.code ++ exits.map armTarget.frame.label)
        false lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧ (∀ f ∈ mod.fns, armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX) ∧ (∀ f ∈ mod.fns,
        f.name ∈ globals → JitExecSpec Arm64DecodeRel img baseAddr f.name (Γ f.name f.as f.rs)
          (cert.bound f.name) nX)) :=
  T.Arm64.Asm.jitImage_ofObj_linkedCert_sound_src cert himg₀ hobj hmatch baseAddr hfit Γ hacyc hwf
    hwp hleg hnoex
end

/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.arm64DecodeRel_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.arm64DecodeRel_def
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.codeImageRefinesHost_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.codeImageRefinesHost_def
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.jitCodeLoaded_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.jitCodeLoaded_def
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.jitExecSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.jitExecSpec_def
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.loweredInsnSize_eq_four'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.loweredInsnSize_eq_four
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.linkedCert_assembled_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.linkedCert_assembled_sound
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.linkedCert_assembled_sound_src'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.linkedCert_assembled_sound_src
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.jitImage_linkedCert_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.jitImage_linkedCert_sound
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.jitImage_linkedCert_sound_src'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.jitImage_linkedCert_sound_src
/-- info: 'LeanQbe.Claims.Arm64.AsmAndJit.jitImage_ofObj_linkedCert_sound_src'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AsmAndJit.jitImage_ofObj_linkedCert_sound_src
end LeanQbe.Claims.Arm64.AsmAndJit
