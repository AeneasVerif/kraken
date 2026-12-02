module

public import LeanQbe.T.Amd64.Asm.LayoutBridge

/-!
# x86-64 Assembly Layout Soundness (`LeanQbe/Claims/X64/AsmAndJit.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level `step1` over directives, paired with
static byte-image correspondence predicate `CodeImageRefinesHost`).

## Plain-English Claim
1. `linkedCert_assembled_sound_rel` & `linkedCertScc_assembled_sound_rel`: For ANY `DecodeRel`
   extending `M0DecodeRel`, lowering/validating a closed x86-64 cert yields `h` with
   `CodeImageRefinesHost DecodeRel cert.code h.layout (emitText lm)`, `Defined`, and `FnSpec`.
2. `linkedCert_assembled_sound` & `_src`: `M0DecodeRel` specializations.

*(Superseded V1 `JitImage`/`JitBridge` theorems were pruned; host-free `byteSem` execution
certificates now live in `LeanQbe/Claims/X64/AsmV2.lean`.)*

## Trusted Definitions (TCB)
* `DecodeRelType`, `M0DecodeRel`, `CodeImageRefinesHost`, `assembleValidated`, `emitText`.

## Explicit Non-Claims / Known Gaps
* **No byte-fetching step relation (`stepB`)**: `Eventually (step1 h.exe)` runs over Kraken
  directives; `CodeImageRefinesHost` is a static predicate not connected to `stepB`
  (see `Claims/X64/AsmV2.lean` for host-free `byteSem` realizations).
* **`M0DecodeRel` self-consistency & per-artifact validation**: `M0MatchesKraken` links our own
  decoder/encoder rather than Intel XED, and `hok` is translation-validated per artifact.
* **`loopAlign` flag gap & external OS/FFI bounds**: Bridges verify `lowerDirectives ... false`
  (`loopAlign = false`); `emit_obj_x64.lean` passes `loopAlign = true,
  bindDefinedGlobalsLocally = true`. Relocations/`.bss`, OS ABI, FFI shim, toolchain, and
  microarchitecture are out of scope.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.AsmAndJit

open Kraken Kraken.X64 LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm

public section

section KeyDefinitions

/-- Hand-verified M0/M1 x86-64 decoder correspondence relation (`M0DecodeRel`). -/
public theorem M0DecodeRel_def (bs : List UInt8) (sz : Nat) (inst : _root_.Instr)
    (pc : Int64) (labels : Kraken.Label → Int64) :
    M0DecodeRel bs sz inst pc labels ↔
      ∃ ri rest, decode bs = some (ri, rest) ∧ (encodeResolved ri).length = sz ∧
        1 ≤ sz ∧ sz ≤ 15 ∧ M0MatchesKraken ri inst pc sz labels := Iff.rfl

/-- Variable-length static assembled byte-image correspondence (`CodeImageRefinesHost`): exact image
length `< 2^64`, matching raw bytes/words, and 1..15B prefix-free `DecodeRel` at every `instr`. -/
public theorem CodeImageRefinesHost_def (DecodeRel : DecodeRelType) (prog : _root_.Program)
    (layout : _root_.Layout) (image : ByteArray) :
    CodeImageRefinesHost DecodeRel prog layout image ↔
      let exe := Kraken.Layout.apply layout prog
      image.size = Kraken.Executable.sizeBefore exe prog.length ∧
      Kraken.Executable.sizeBefore exe prog.length < 2 ^ 64 ∧
      ∀ (i : Nat) (hi : i < prog.length),
        let off := Kraken.Executable.sizeBefore exe i
        let sz := @Kraken.Layout.size _ _ layout prog[i] i
        let pc := Kraken.Executable.addrOf exe i
        let slice := image.extract off (off + sz)
        match prog[i] with
        | .label _ => sz = 0
        | .byteArray bs => slice.data.toList = bs.data.toList
        | .word n e =>
          ∃ v : Int, evalConstInt e = .ok v ∧ slice.data.toList = Int.toBytes n v
        | .instr inst =>
          1 ≤ sz ∧ sz ≤ 15 ∧
          ∀ tail : List UInt8,
            DecodeRel (slice.data.toList ++ tail) sz inst pc
              (_root_.Executable.labels exe).label := Iff.rfl

/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl

/-- `x64Target.FnSpec h sym spec n nX`: machine execution satisfies `spec` on valid SysV
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    x64Target.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
        x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            x64Target.RetsIn rets st.data ∧ x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ x64Target.Defined h sym' ∧
            st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
            x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ (ra' : Int64) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
              (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl

end KeyDefinitions

/-- `DecodeRel`-parametric Kraken assembly-level soundness with static byte-image refinement. -/
theorem linkedCert_assembled_sound_rel (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host, h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns, x64Target.Defined h f.name ∧ x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)) (cert.bound f.name) nX) :=
  LeanQbe.T.Amd64.Asm.linkedCert_assembled_sound_rel DecodeRel hbridge cert hok baseAddr Γ hacyc
    hwf hwp
/-- `M0DecodeRel` Kraken assembly-level soundness with static byte-image refinement. -/
theorem linkedCert_assembled_sound {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ h : _root_.Host, h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns, x64Target.Defined h f.name ∧ x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (Env.ofModule mod Γ) f.name
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)) (cert.bound f.name) nX) :=
  LeanQbe.T.Amd64.Asm.linkedCert_assembled_sound cert hok baseAddr Γ hacyc hwf hwp
/-- Source-level non-exiting `FnSpec` on variable-length assembled x86-64 bytes. -/
theorem linkedCert_assembled_sound_src {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (Γ : Env) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hleg : LegalSigAll x64LegalTarget mod.fns) (hnoex : ∀ f ∈ mod.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    ∃ h : _root_.Host, h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost M0DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns, x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX) :=
  LeanQbe.T.Amd64.Asm.linkedCert_assembled_sound_src cert hok baseAddr Γ hacyc hwf hwp hleg hnoex
/-- `DecodeRel`-parametric Kraken assembly-level soundness for assembled `LinkedCertScc`. -/
theorem linkedCertScc_assembled_sound_rel (DecodeRel : DecodeRelType)
    (hbridge : ∀ bs sz inst pc labels,
      M0DecodeRel bs sz inst pc labels → DecodeRel bs sz inst pc labels)
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound [])
    {lm : LoweredModule} (hok : assembleValidated cert.code = .ok lm) (baseAddr : Int64)
    (hwf : ∀ f ∈ mod.fns, f.Wf) :
    ∃ h : _root_.Host, h.prog = cert.code ∧
      h.layout = lm.toLayout (assembleValidated_wf hok) cert.code baseAddr ∧
      @_root_.Host.LabelsUnique h ∧
      CodeImageRefinesHost DecodeRel cert.code h.layout (emitText lm) ∧
      (∀ f ∈ mod.fns, x64Target.Defined h f.name ∧ x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (LinkRec.Env.onlyFn f (cert.sem (fun _ _ _ _ _ _ _ => False)))
          f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (cert.bound f.name) nX) :=
  LeanQbe.T.Amd64.Asm.linkedCertScc_assembled_sound_rel DecodeRel hbridge cert hok baseAddr hwf

end

/-- info: 'LeanQbe.Claims.X64.AsmAndJit.M0DecodeRel_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmAndJit.M0DecodeRel_def
/-- info: 'LeanQbe.Claims.X64.AsmAndJit.CodeImageRefinesHost_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmAndJit.CodeImageRefinesHost_def
/-- info: 'LeanQbe.Claims.X64.AsmAndJit.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmAndJit.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.AsmAndJit.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmAndJit.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.AsmAndJit.linkedCert_assembled_sound_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmAndJit.linkedCert_assembled_sound_rel
/-- info: 'LeanQbe.Claims.X64.AsmAndJit.linkedCert_assembled_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmAndJit.linkedCert_assembled_sound
/-- info: 'LeanQbe.Claims.X64.AsmAndJit.linkedCert_assembled_sound_src' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmAndJit.linkedCert_assembled_sound_src
/-- info: 'LeanQbe.Claims.X64.AsmAndJit.linkedCertScc_assembled_sound_rel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AsmAndJit.linkedCertScc_assembled_sound_rel

end LeanQbe.Claims.X64.AsmAndJit
