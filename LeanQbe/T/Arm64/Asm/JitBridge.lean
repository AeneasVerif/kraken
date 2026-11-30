module

public import LeanQbe.T.Asm.JitImage
public import LeanQbe.T.Arm64.Asm.JitImage
public import LeanQbe.T.Arm64.Asm.LayoutBridge

/-!
# AAPCS64 AArch64 Verified JIT Proof Bridge (`Arm64.Asm.JitBridge`)

Pure (zero FFI externs, `<= std3`) composition bridge connecting `LeanQbe.T.Arm64.Asm.JitImage`
(`J0`), `LeanQbe.T.Asm.Elf64Read`, and `LeanQbe.T.Arm64.Asm.LayoutBridge` (`CodeImageRefinesHost`,
`Host.ofLayout`, `LinkedCert`, `LinkedCertScc`) into end-to-end machine-level execution theorems
for the exact bytes in `img.text` (instructions + optional alignment pad + 8-byte aligned inline
literal pool) and digest `img.digest` at ANY 64-bit mapping address `baseAddr`.

## JIT Trust Boundary & FFI Obligations (O1–O6 + AArch64 I-Cache & Pool Readability)

Steps 1–4 of the JIT pipeline are proved in Lean (`<= std3`); the runtime loader (`bv_decide_qbe`
Phase `J1`/`J3`) discharges the remaining host-side FFI obligations:

- **O1 (Image provenance & integrity):** `img` is the verified `JitImage` produced from `ofArm64`
  (or round-tripped through a relocation-free `.o` via `JitImage.ofObj` matching `img.digest` /
  `img.text` / `img.entries`).
- **O2 (RX mapping, literal-pool readability, & readback):** The host maps `img.text` at `baseAddr`
  with `PROT_READ | PROT_EXEC` (never execute-only: PC-relative `LDR`/`LDRSW` literal-pool loads
  read inline 64-bit constants from `[lm.poolStart, img.text.size)`), flushes the instruction cache
  via `__builtin___clear_cache(base, base + n)` after `memcpy`, and confirms byte identity via
  `memcmp` readback.
- **O3 (No address wraparound):** `baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64` (checked by
  the runtime before calling `baseAddr + entry.offset`).
- **O4 (AAPCS64 ABI call frame):** Arguments reside in `X0..X7`, return value in `X0`, link
  register `X30 = ra`, callee-saved `X19..X29` and `SP` expected preserved, and `SP % 16 = 0`.
- **O5 (Heap / stack / frame disjointness):** Input buffers, exclusive work arena (`ByteArray`),
  stack reservation `b`, and caller frame `R` satisfy the separation-logic precondition.
- **O6 (Hardware semantics & icache coherence):** After `__builtin___clear_cache`, the AArch64 CPU
  fetches and executes the decoded 32-bit instruction words and reads literal-pool words as modeled
  by `Kraken.AArch64.step1` (parametric over `DecodeRel`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Asm

open Kraken Kraken.AArch64
open LeanQbe.T
open LeanQbe.T.LinkRec
open LeanQbe.T.Arm64
open LeanQbe.T.Asm

/-! ## 1. `JitImage` Equality, `CodeImageRefinesHost.mono`, `JitCodeLoaded`, & `JitExecSpec` -/

/-- Two `JitImage`s with verified digests and identical `(arch, text, entries)` are equal
(including `digest`). -/
public theorem jitImage_eq_of_parts {img₁ img₂ : JitImage}
    (hdig₁ : img₁.verifyDigest = true) (hdig₂ : img₂.verifyDigest = true)
    (harch : img₁.arch = img₂.arch) (htext : img₁.text = img₂.text)
    (hent : img₁.entries = img₂.entries) : img₁ = img₂ := by
  cases img₁
  cases img₂
  simp only [JitImage.verifyDigest_eq_true_iff] at hdig₁ hdig₂
  dsimp only at harch htext hent
  subst harch; subst htext; subst hent
  congr
  exact hdig₁.trans hdig₂.symm

/-- Monotonicity of AArch64 `CodeImageRefinesHost` along any decoder refinement
`DecodeRel₁ → DecodeRel₂`. -/
public theorem codeImageRefinesHost_mono
    {DecodeRel₁ DecodeRel₂ : BitVec 32 → ResolvedInstr → Prop}
    (himpl : ∀ w ri, DecodeRel₁ w ri → DecodeRel₂ w ri)
    {bytes : ByteArray} {baseAddr : Int64} {lm : LoweredModule} {h : _root_.Host}
    (href : CodeImageRefinesHost DecodeRel₁ bytes baseAddr lm h) :
    CodeImageRefinesHost DecodeRel₂ bytes baseAddr lm h := by
  rcases href with ⟨hsz, hlbl, hfwd, hbwd, hpool⟩
  refine ⟨hsz, hlbl, ?_, ?_, hpool⟩
  · intro k ins hk
    obtain ⟨i, hi, hoff, hsb, haddr, hdec, hin⟩ := hfwd k ins hk
    exact ⟨i, hi, hoff, hsb, haddr, himpl _ _ hdec, hin⟩
  · intro i hi
    obtain ⟨k, ins, hk, hoff, hsb, haddr, hdec, hin⟩ := hbwd i hi
    exact ⟨k, ins, hk, hoff, hsb, haddr, himpl _ _ hdec, hin⟩

/-- Minimal host-loading predicate stating that an AArch64 `JitImage` `img` is mapped read-execute
at `baseAddr` (`baseAddr + img.text.size < 2^64`) with verified FNV-1a digest, `0` relocations,
inline literal-pool integrity, unique labels, byte-level `CodeImageRefinesHost DecodeRel` against
`h : Kraken.AArch64.Host`, and exact entry address agreement
`Labels.label e.name = baseAddr + Int64.ofNat e.offset`. -/
public structure JitCodeLoaded
    (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (img : JitImage) (baseAddr : Int64) (lm : LoweredModule) (h : _root_.Host) : Prop where
  arch_eq : img.arch = .aarch64
  digest_ok : img.verifyDigest = true
  relocs_empty : lm.relocs = []
  fits_addr : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  text_eq : img.text = emitText lm
  pool_size : img.text.size = lm.poolStart + 8 * lm.poolEntries.length
  labels_unique : @_root_.Host.LabelsUnique h
  refines_host : CodeImageRefinesHost DecodeRel img.text baseAddr lm h
  entry_addr : ∀ e ∈ img.entries,
    ∃ k : Nat, h.prog[k]? = some (.label e.name) ∧
      Kraken.Executable.sizeBefore h.exe k = e.offset ∧
      (letI := h; Labels.label e.name = baseAddr + Int64.ofNat e.offset)

/-- Monotonicity of `JitCodeLoaded` along any decoder refinement `DecodeRel₁ → DecodeRel₂`. -/
public theorem JitCodeLoaded.mono
    {DecodeRel₁ DecodeRel₂ : BitVec 32 → ResolvedInstr → Prop}
    (himpl : ∀ w ri, DecodeRel₁ w ri → DecodeRel₂ w ri)
    {img : JitImage} {baseAddr : Int64} {lm : LoweredModule} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel₁ img baseAddr lm h) :
    JitCodeLoaded DecodeRel₂ img baseAddr lm h where
  arch_eq := hload.arch_eq
  digest_ok := hload.digest_ok
  relocs_empty := hload.relocs_empty
  fits_addr := hload.fits_addr
  text_eq := hload.text_eq
  pool_size := hload.pool_size
  labels_unique := hload.labels_unique
  refines_host := codeImageRefinesHost_mono himpl hload.refines_host
  entry_addr := hload.entry_addr

/-- Every exported entry lookup `img.entry? entry = some off` resolves to exact address
`baseAddr + Int64.ofNat off` and is `armTarget.Defined` in `h`. -/
public theorem JitCodeLoaded.entry_label_eq
    {DecodeRel : BitVec 32 → ResolvedInstr → Prop}
    {img : JitImage} {baseAddr : Int64} {lm : LoweredModule} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel img baseAddr lm h)
    {entry : String} {off : Nat} (hent : img.entry? entry = some off) :
    (letI := h; Labels.label entry = baseAddr + Int64.ofNat off) ∧
    armTarget.Defined h entry := by
  have hmem := JitImage.entry?_mem img entry off hent
  obtain ⟨k, hk, _, hlbl⟩ := hload.entry_addr ⟨entry, off⟩ hmem
  exact ⟨hlbl, k, hk⟩

/-- `JitCodeLoaded` implies the canonical FNV-1a digest equality for `img`. -/
public theorem JitCodeLoaded.digest_eq
    {DecodeRel : BitVec 32 → ResolvedInstr → Prop}
    {img : JitImage} {baseAddr : Int64} {lm : LoweredModule} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel img baseAddr lm h) :
    img.digest = JitImage.computeDigest .aarch64 img.text img.entries := by
  rw [← hload.arch_eq]
  exact (JitImage.verifyDigest_eq_true_iff img).mp hload.digest_ok

/-- Direct literal-pool integrity projection from `JitCodeLoaded`: every PC-relative literal load
targets an 8-byte aligned pool slot inside `img.text` holding `lm.poolEntries[slot]`. -/
public theorem JitCodeLoaded.pool_sound
    {DecodeRel : BitVec 32 → ResolvedInstr → Prop}
    {img : JitImage} {baseAddr : Int64} {lm : LoweredModule} {h : _root_.Host}
    (hload : JitCodeLoaded DecodeRel img baseAddr lm h)
    (i : Nat) (hi : i < lm.insns.length) (slot : Nat)
    (hslot : lm.insns[i].poolSlot? = some slot) :
    ∃ (imm19 : BitVec 19) (_ : slot < lm.poolEntries.length),
      ((∃ w rt, lm.insns[i].resolved = .ldr w rt (.lit imm19)) ∨
       (∃ rt, lm.insns[i].resolved = .ldrsw rt (.lit imm19))) ∧
      lm.poolStart % 8 = 0 ∧
      (lm.insns[i].offset : Int) + (imm19.signExtend 64).toInt * 4 =
        (lm.poolStart + 8 * slot : Int) ∧
      readU64LE img.text (lm.poolStart + 8 * slot) = lm.poolEntries[slot] :=
  hload.refines_host.2.2.2.2 i hi slot hslot

/-- Minimal AAPCS64 AArch64 JIT execution specification for calling exported symbol `entry` in `img`
mapped RX at `baseAddr`: witnesses a `LoweredModule` `lm`, a concrete `Kraken.AArch64.Host` `h`
satisfying `JitCodeLoaded`, entry offset `img.entry? entry = some off` (`off ≤ img.text.size`),
exact entry PC `Labels.label entry = baseAddr + Int64.ofNat off`, and
`armTarget.FnSpec h entry spec bound nX`. -/
@[expose] public def JitExecSpec
    (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (img : JitImage) (baseAddr : Int64)
    (entry : String) {as rs : List Ty} (spec : Spec as rs) (bound nX : Nat) : Prop :=
  ∃ (lm : LoweredModule) (h : _root_.Host) (off : Nat),
    JitCodeLoaded DecodeRel img baseAddr lm h ∧
    img.entry? entry = some off ∧
    off ≤ img.text.size ∧
    (letI := h; Labels.label entry = baseAddr + Int64.ofNat off) ∧
    armTarget.Defined h entry ∧
    armTarget.FnSpec h entry spec bound nX

/-- Monotonicity of `JitExecSpec` along any decoder refinement `DecodeRel₁ → DecodeRel₂`. -/
public theorem JitExecSpec.mono
    {DecodeRel₁ DecodeRel₂ : BitVec 32 → ResolvedInstr → Prop}
    (himpl : ∀ w ri, DecodeRel₁ w ri → DecodeRel₂ w ri)
    {img : JitImage} {baseAddr : Int64} {entry : String} {as rs : List Ty}
    {spec : Spec as rs} {bound nX : Nat}
    (hexec : JitExecSpec DecodeRel₁ img baseAddr entry spec bound nX) :
    JitExecSpec DecodeRel₂ img baseAddr entry spec bound nX := by
  rcases hexec with ⟨lm, h, off, hload, hent, hoff, hlbl, hdef, hfn⟩
  exact ⟨lm, h, off, hload.mono himpl, hent, hoff, hlbl, hdef, hfn⟩

/-- Project any non-exiting `JitExecSpec` to a concrete Kraken AArch64 `Eventually (step1 h.exe)`
execution starting at the exact JIT function pointer `baseAddr + Int64.ofNat off`. -/
public theorem JitExecSpec.eventually_returns
    {DecodeRel : BitVec 32 → ResolvedInstr → Prop}
    {img : JitImage} {baseAddr : Int64} {entry : String}
    {as rs : List Ty} {spec : Spec as rs} {bound nX : Nat}
    (hexec : JitExecSpec DecodeRel img baseAddr entry spec bound nX)
    {args : Tup Val as} {m : Mem 64} {Q : Post rs}
    (hspec : spec args m Q (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : armTarget.ArgsIn args s)
    (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 bound) bound ⋆ R) :
    ∃ (lm : LoweredModule) (h : _root_.Host) (off : Nat),
      JitCodeLoaded DecodeRel img baseAddr lm h ∧
      img.entry? entry = some off ∧
      off ≤ img.text.size ∧
      Eventually (step1 h.exe)
        (fun st => st.pc = ra ∧
          (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
            st.data.regs.getXReg r = s.regs.getXReg r) ∧
          st.data.regs.SP = s.regs.SP ∧
          ∃ rets m', Q rets m' ∧ armTarget.RetsIn rets st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆
              region (s.regs.SP.toBitVec - BitVec.ofNat 64 bound) bound ⋆ R))
        ⟨s, baseAddr + Int64.ofNat off⟩ := by
  rcases hexec with ⟨lm, h, off, hload, hent, hoff, hlbl, _, hfn⟩
  refine ⟨lm, h, off, hload, hent, hoff, ?_⟩
  letI : _root_.Host := h
  rw [← hlbl]
  exact arm64_of_returns (hh := h) hfn hspec s ra R hargs hra hsp hmem

/-! ## 2. Core `JitImage` -> `CodeImageRefinesHost` / `JitCodeLoaded` Bridge -/

private theorem mkJitCodeLoaded_of_ofArm64
    (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (hbridge : ∀ w ri, Arm64DecodeRel w ri → DecodeRel w ri)
    (globals : List String) (dirs : List _root_.Directive) (loopAlign : Bool)
    (lm : LoweredModule) (img : JitImage)
    (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
    (himgLm : ofLoweredArm64 lm = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let hsz : (emitText lm).size < 2 ^ 64 := by
      have ht := (ofLoweredArm64_spec lm img himgLm).2.2.1
      rw [← ht]; omega
    JitCodeLoaded DecodeRel img baseAddr lm
      (loweredHost baseAddr globals dirs loopAlign lm hlow hsz) := by
  intro hsz
  have hwf := lowerDirectives_wf globals dirs loopAlign lm hlow
  rcases ofLoweredArm64_spec lm img himgLm with
    ⟨hrel, harch, htext, _, _, _, hdig, hentWf, _⟩
  have hpoolSz : img.text.size = lm.poolStart + 8 * lm.poolEntries.length := by
    rw [htext]; exact emitText_size lm hwf
  have href := codeImageRefinesHost_mono hbridge
    (arm64_codeImageRefinesHost baseAddr globals dirs loopAlign lm hlow hsz)
  have hu := lowerDirectives_labelsUnique baseAddr globals dirs loopAlign lm hlow hsz
  have hlbls := lowerDirectives_label_addrOf baseAddr globals dirs loopAlign lm hlow hsz
  refine {
    arch_eq := harch
    digest_ok := hdig
    relocs_empty := hrel
    fits_addr := hfit
    text_eq := htext
    pool_size := hpoolSz
    labels_unique := hu
    refines_host := htext.symm ▸ href
    entry_addr := fun e he => ?_
  }
  obtain ⟨_, _, _, lbl, hlblMem, _, hnm, hoff⟩ := hentWf e he
  obtain ⟨k, hk, hsb, hlab, haddr⟩ := hlbls lbl hlblMem
  rw [hnm] at hk hlab
  rw [hoff] at hsb haddr
  exact ⟨k, hk, hsb, hlab.trans haddr⟩

/-- Parametric `JitImage` -> `JitCodeLoaded` / `CodeImageRefinesHost` refinement for `ofArm64`
(handles both `loopAlign = false` and `loopAlign = true`, plus inline 8-byte literal pools). -/
public theorem jitImage_ofArm64_refines_host_rel
    (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (hbridge : ∀ w ri, Arm64DecodeRel w ri → DecodeRel w ri)
    {globals : List String} {dirs : List _root_.Directive} {loopAlign : Bool} {img : JitImage}
    (himg : ofArm64 globals dirs loopAlign = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ (lm : LoweredModule) (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      JitCodeLoaded DecodeRel img baseAddr lm
        (loweredHost baseAddr globals dirs loopAlign lm hlow hsz) := by
  obtain ⟨lm, hlow, _, _, _, htext, _, _, _, _, _, _⟩ :=
    ofArm64_spec globals dirs loopAlign img himg
  have himgLm : ofLoweredArm64 lm = .ok img := by
    unfold ofArm64 at himg
    rw [hlow] at himg
    exact himg
  have hsz : (emitText lm).size < 2 ^ 64 := by
    rw [← htext]; omega
  exact ⟨lm, hlow, hsz,
    mkJitCodeLoaded_of_ofArm64 DecodeRel hbridge globals dirs loopAlign lm img hlow himgLm
      baseAddr hfit⟩

/-- `Arm64DecodeRel` specialization of `jitImage_ofArm64_refines_host_rel`. -/
public theorem jitImage_ofArm64_refines_host
    {globals : List String} {dirs : List _root_.Directive} {loopAlign : Bool} {img : JitImage}
    (himg : ofArm64 globals dirs loopAlign = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∃ (lm : LoweredModule) (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      JitCodeLoaded Arm64DecodeRel img baseAddr lm
        (loweredHost baseAddr globals dirs loopAlign lm hlow hsz) :=
  jitImage_ofArm64_refines_host_rel Arm64DecodeRel (fun _ _ h => h) himg baseAddr hfit

/-- ELF64 `.o` roundtrip refinement: any image `img` parsed by `JitImage.ofObj objBytes` whose
`(arch, text, entries)` match the verified `ofArm64` image `img₀` is identical to `img₀`
(including `img.digest`), has `0` `.rela.text` relocations / `0` undefined symbols / empty
`.rodata`, and satisfies `JitCodeLoaded DecodeRel img baseAddr lm h` (including inline literal-pool
soundness). -/
public theorem jitImage_ofObj_refines_host_rel
    (DecodeRel : BitVec 32 → ResolvedInstr → Prop)
    (hbridge : ∀ w ri, Arm64DecodeRel w ri → DecodeRel w ri)
    {globals : List String} {dirs : List _root_.Directive} {loopAlign : Bool}
    {img₀ img : JitImage} {objBytes : ByteArray}
    (himg₀ : ofArm64 globals dirs loopAlign = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .aarch64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ (lm : LoweredModule) (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      JitCodeLoaded DecodeRel img baseAddr lm
        (loweredHost baseAddr globals dirs loopAlign lm hlow hsz)) := by
  rcases JitImage.ofObj_spec objBytes img hobj with
    ⟨obj, hread, hrc0, hu0, hro0, harchObj, htextObj, _, _, hdigObj, _⟩
  rcases ofArm64_spec globals dirs loopAlign img₀ himg₀ with
    ⟨_, _, _, _, harch₀, _, _, _, _, hdig₀, _, _⟩
  have heq : img = img₀ := jitImage_eq_of_parts hdigObj hdig₀ hmatch.1 hmatch.2.1 hmatch.2.2
  have hmach : obj.mach = .aarch64 := by
    have h1 : JitArch.ofElfMach obj.mach = .aarch64 := by
      rw [← harchObj, hmatch.1, harch₀]
    rw [← JitArch.toElfMach_ofElfMach obj.mach, h1]
    rfl
  obtain ⟨lm, hlow, hsz, hload⟩ :=
    jitImage_ofArm64_refines_host_rel DecodeRel hbridge himg₀ baseAddr (by rwa [← heq])
  exact ⟨heq, ⟨obj, hread, hmach, hrc0, hu0, hro0, htextObj.symm⟩,
    ⟨lm, hlow, hsz, heq.symm ▸ hload⟩⟩

/-- `Arm64DecodeRel` specialization of `jitImage_ofObj_refines_host_rel`. -/
public theorem jitImage_ofObj_refines_host
    {globals : List String} {dirs : List _root_.Directive} {loopAlign : Bool}
    {img₀ img : JitImage} {objBytes : ByteArray}
    (himg₀ : ofArm64 globals dirs loopAlign = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .aarch64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ (lm : LoweredModule) (hlow : lowerDirectives globals dirs loopAlign = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      JitCodeLoaded Arm64DecodeRel img baseAddr lm
        (loweredHost baseAddr globals dirs loopAlign lm hlow hsz)) :=
  jitImage_ofObj_refines_host_rel Arm64DecodeRel (fun _ _ h => h) himg₀ hobj hmatch baseAddr hfit

/-! ## 3. Zero-Reproof `LinkedCert` & `LinkedCertScc` JIT Composition -/

/-- Zero-reproof composition upgrading ANY closed AArch64 `LinkedCert` whose lowered module has
`0` relocations (`ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false = .ok img`)
to `JitCodeLoaded` + `armTarget.FnSpec` + `JitExecSpec` for every exported `f.name ∈ globals` at
ANY `baseAddr : Int64` (including inline literal-pool bytes). -/
public theorem jitImage_linkedCert_sound
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound)
    {globals : List String} {img : JitImage}
    (himg : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ (lm : LoweredModule)
      (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      (∀ f ∈ mod.fns,
        armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name
          (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name
          (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨lm, hlow, hsz, hload⟩ := jitImage_ofArm64_refines_host himg baseAddr hfit
  have hcov := (ofArm64_spec globals _ false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  refine ⟨lm, hlow, hsz, hload, ?_, ?_⟩
  · intro f hf
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCert_assembled_sound cert baseAddr globals lm hlow hsz Γ hacyc hwf hwp
        (fun _ hm => nomatch hm) ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩ hf
    exact ⟨hdef, hfn⟩
  · intro f hf hfg
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCert_assembled_sound cert baseAddr globals lm hlow hsz Γ hacyc hwf hwp
        (fun _ hm => nomatch hm) ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩ hf
    obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
    obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
    exact ⟨lm, loweredHost baseAddr globals _ false lm hlow hsz, off, hload, hent, hoff, hlbl,
      hdef, hfn⟩

/-- Closed source-level non-exiting `LinkedCert` AArch64 JIT composition (`Γ f.name f.as f.rs`
directly without `legalEnv` wrapper). -/
public theorem jitImage_linkedCert_sound_src
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound)
    {globals : List String} {img : JitImage}
    (himg : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hleg : LegalSigAll lt mod.fns)
    (hnoex : ∀ f ∈ mod.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    ∃ (lm : LoweredModule)
      (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      (∀ f ∈ mod.fns,
        armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name (Γ f.name f.as f.rs)
          (cert.bound f.name) nX) := by
  obtain ⟨lm, hlow, hsz, hload⟩ := jitImage_ofArm64_refines_host himg baseAddr hfit
  have hcov := (ofArm64_spec globals _ false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  refine ⟨lm, hlow, hsz, hload, ?_, ?_⟩
  · intro f hf
    have ⟨has, hrs⟩ := hleg f hf
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCert_assembled_sound_src cert baseAddr globals lm hlow hsz Γ hacyc hwf hwp hf
        has hrs (hnoex f hf)
    exact ⟨hdef, hfn⟩
  · intro f hf hfg
    have ⟨has, hrs⟩ := hleg f hf
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCert_assembled_sound_src cert baseAddr globals lm hlow hsz Γ hacyc hwf hwp hf
        has hrs (hnoex f hf)
    obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
    obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
    exact ⟨lm, loweredHost baseAddr globals _ false lm hlow hsz, off, hload, hent, hoff, hlbl,
      hdef, hfn⟩

/-- General `loopAlign` variant of `jitImage_linkedCert_sound` when `lm` has no `.p2align` NOP
insertions (`lm.insns.all (!·.isAlignNop) = true`). -/
public theorem jitImage_linkedCert_sound_noAlignNop
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound)
    {globals : List String} {loopAlign : Bool} {lm : LoweredModule} {img : JitImage}
    (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) loopAlign =
      .ok lm)
    (himg : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) loopAlign = .ok img)
    (hnoNop : lm.insns.all (!·.isAlignNop) = true)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) loopAlign lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      (∀ f ∈ mod.fns,
        armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name
          (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name
          (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX) := by
  have himgLm : ofLoweredArm64 lm = .ok img := by
    unfold ofArm64 at himg; rw [hlow] at himg; exact himg
  have hsz : (emitText lm).size < 2 ^ 64 := by
    have ht := (ofLoweredArm64_spec lm img himgLm).2.2.1
    rw [← ht]; omega
  have hload := mkJitCodeLoaded_of_ofArm64 Arm64DecodeRel (fun _ _ h => h) globals _ loopAlign lm
    img hlow himgLm baseAddr hfit
  have hcov := (ofArm64_spec globals _ loopAlign img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  refine ⟨hsz, hload, ?_, ?_⟩
  · intro f hf
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCert_assembled_sound_noAlignNop cert baseAddr globals loopAlign lm hlow hsz hnoNop
        Γ hacyc hwf hwp (fun _ hm => nomatch hm)
        ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩ hf
    exact ⟨hdef, hfn⟩
  · intro f hf hfg
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCert_assembled_sound_noAlignNop cert baseAddr globals loopAlign lm hlow hsz hnoNop
        Γ hacyc hwf hwp (fun _ hm => nomatch hm)
        ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩ hf
    obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
    obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
    exact ⟨lm, loweredHost baseAddr globals _ loopAlign lm hlow hsz, off, hload, hent, hoff, hlbl,
      hdef, hfn⟩

/-- Zero-reproof composition upgrading ANY closed AArch64 `LinkedCertScc` whose lowered module has
`0` relocations to `JitCodeLoaded` + `armTarget.FnSpec` + `JitExecSpec` at ANY `baseAddr`. -/
public theorem jitImage_linkedCertScc_sound
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget L lt hcl mod [] exits nX maxBound [])
    {globals : List String} {img : JitImage}
    (himg : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ₀ : Env) (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ (lm : LoweredModule)
      (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      (∀ f ∈ mod.fns,
        armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name
          (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name
          (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX) := by
  obtain ⟨lm, hlow, hsz, hload⟩ := jitImage_ofArm64_refines_host himg baseAddr hfit
  have hcov := (ofArm64_spec globals _ false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  refine ⟨lm, hlow, hsz, hload, ?_, ?_⟩
  · intro f hf
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCertScc_assembled_sound cert baseAddr globals lm hlow hsz Γ₀ List.nodup_nil
        (fun _ _ hm => by simp at hm) hwf (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) hf
    exact ⟨hdef, hfn⟩
  · intro f hf hfg
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCertScc_assembled_sound cert baseAddr globals lm hlow hsz Γ₀ List.nodup_nil
        (fun _ _ hm => by simp at hm) hwf (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) hf
    obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
    obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
    exact ⟨lm, loweredHost baseAddr globals _ false lm hlow hsz, off, hload, hent, hoff, hlbl,
      hdef, hfn⟩

/-- Closed source-level `LinkedCertScc` AArch64 JIT composition (`lt.legalSig` fixes
`(f.as, f.rs)`). -/
public theorem jitImage_linkedCertScc_sound_src
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget L lt hcl mod [] exits nX maxBound [])
    {globals : List String} {img : JitImage}
    (himg : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false = .ok img)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ₀ : Env) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hleg : LegalSigAll lt mod.fns) :
    ∃ (lm : LoweredModule)
      (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      (∀ f ∈ mod.fns,
        armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name
          (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name f.as f.rs)
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name
          (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name f.as f.rs)
          (cert.bound f.name) nX) := by
  obtain ⟨lm, hlow, hsz, hload⟩ := jitImage_ofArm64_refines_host himg baseAddr hfit
  have hcov := (ofArm64_spec globals _ false img himg).choose_spec.2.2.2.2.2.2.2.2.2.2
  refine ⟨lm, hlow, hsz, hload, ?_, ?_⟩
  · intro f hf
    have ⟨has, hrs⟩ := hleg f hf
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCertScc_assembled_sound_src cert baseAddr globals lm hlow hsz Γ₀ hwf hf has hrs
    exact ⟨hdef, hfn⟩
  · intro f hf hfg
    have ⟨has, hrs⟩ := hleg f hf
    obtain ⟨hdef, hfn, _, _⟩ :=
      linkedCertScc_assembled_sound_src cert baseAddr globals lm hlow hsz Γ₀ hwf hf has hrs
    obtain ⟨off, hent, hoff⟩ := hcov f.name hfg
    obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
    exact ⟨lm, loweredHost baseAddr globals _ false lm hlow hsz, off, hload, hent, hoff, hlbl,
      hdef, hfn⟩

/-! ## 4. ELF64 `.o` Roundtrip (`JitImage.ofObj`) Certificate Composition -/

/-- Round-trip composition through `Elf64Read` / `JitImage.ofObj`: loading an emitted AArch64 `.o`
object `objBytes` whose parsed `JitImage` matches the verified `ofArm64` image `img₀` yields the
exact same `JitCodeLoaded` + `armTarget.FnSpec` + `JitExecSpec` soundness theorem (with inline
literal-pool integrity, `img = img₀`, `0` relocations, `0` undefined symbols, empty `.rodata`). -/
public theorem jitImage_ofObj_linkedCert_sound
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound)
    {globals : List String} {img₀ img : JitImage} {objBytes : ByteArray}
    (himg₀ : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .aarch64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ (lm : LoweredModule)
      (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      (∀ f ∈ mod.fns,
        armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name
          (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name
          (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX)) := by
  obtain ⟨heq, hobjInfo, _⟩ := jitImage_ofObj_refines_host himg₀ hobj hmatch baseAddr hfit
  have hcert := jitImage_linkedCert_sound cert himg₀ baseAddr (by rwa [← heq]) Γ hacyc hwf hwp
  exact ⟨heq, hobjInfo, heq.symm ▸ hcert⟩

/-- Source-level non-exiting ELF64 `.o` roundtrip composition (`JitImage.ofObj`) for AArch64. -/
public theorem jitImage_ofObj_linkedCert_sound_src
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert armTarget L lt hcl mod [] exits nX maxBound)
    {globals : List String} {img₀ img : JitImage} {objBytes : ByteArray}
    (himg₀ : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hleg : LegalSigAll lt mod.fns)
    (hnoex : ∀ f ∈ mod.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .aarch64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ (lm : LoweredModule)
      (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      (∀ f ∈ mod.fns,
        armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name (Γ f.name f.as f.rs)
          (cert.bound f.name) nX)) := by
  obtain ⟨heq, hobjInfo, _⟩ := jitImage_ofObj_refines_host himg₀ hobj hmatch baseAddr hfit
  have hcert := jitImage_linkedCert_sound_src cert himg₀ baseAddr (by rwa [← heq])
    Γ hacyc hwf hwp hleg hnoex
  exact ⟨heq, hobjInfo, heq.symm ▸ hcert⟩

/-- ELF64 `.o` roundtrip composition for AArch64 `LinkedCertScc`. -/
public theorem jitImage_ofObj_linkedCertScc_sound
    {L : TargetLayout armTarget} {lt : LegalTarget} {hcl : Rega.LabelClean armTarget.toIsa}
    {mod : Module} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertScc armTarget L lt hcl mod [] exits nX maxBound [])
    {globals : List String} {img₀ img : JitImage} {objBytes : ByteArray}
    (himg₀ : ofArm64 globals (cert.code ++ exits.map armTarget.frame.label) false = .ok img₀)
    (hobj : JitImage.ofObj objBytes = .ok img)
    (hmatch : img.arch = img₀.arch ∧ img.text = img₀.text ∧ img.entries = img₀.entries)
    (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (Γ₀ : Env) (hwf : ∀ f ∈ mod.fns, f.Wf) :
    img = img₀ ∧
    (∃ obj, readObj objBytes = .ok obj ∧
      obj.mach = .aarch64 ∧ obj.relocCount = 0 ∧ obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧ obj.text = img.text) ∧
    (∃ (lm : LoweredModule)
      (hlow : lowerDirectives globals (cert.code ++ exits.map armTarget.frame.label) false = .ok lm)
      (hsz : (emitText lm).size < 2 ^ 64),
      let h := loweredHost baseAddr globals
        (cert.code ++ exits.map armTarget.frame.label) false lm hlow hsz
      JitCodeLoaded Arm64DecodeRel img baseAddr lm h ∧
      (∀ f ∈ mod.fns,
        armTarget.Defined h f.name ∧
        armTarget.FnSpec h f.name
          (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX) ∧
      (∀ f ∈ mod.fns, f.name ∈ globals →
        JitExecSpec Arm64DecodeRel img baseAddr f.name
          (legalEnv lt (Env.onlyFn f (cert.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
          (cert.bound f.name) nX)) := by
  obtain ⟨heq, hobjInfo, _⟩ := jitImage_ofObj_refines_host himg₀ hobj hmatch baseAddr hfit
  have hcert := jitImage_linkedCertScc_sound cert himg₀ baseAddr (by rwa [← heq]) Γ₀ hwf
  exact ⟨heq, hobjInfo, heq.symm ▸ hcert⟩

end LeanQbe.T.Arm64.Asm
