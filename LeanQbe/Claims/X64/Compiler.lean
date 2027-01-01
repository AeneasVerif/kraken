module

public import Kraken.Separation
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.Amd64.LinkRec
public import LeanQbe.T.Amd64.Litmus
import LeanQbe.T.MainLemmas

/-!
# SysV x86-64 Backend Contracts & Linked Certificate Soundness (`LeanQbe/Claims/X64/Compiler.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`compile_x64_sound`, `linkedCert_x64_fnSpec`, `isEven_x64_correct`, and `tracer_x64_correct`;
concrete non-vacuity runs fix `*.host` (`x64UniformLayout`).

## Plain-English Claim
1. **Target contracts (`x64_gprSpec`, `x64_vecSpec`, `x64_frameSpec`, `x64_labelClean`,
   `x64Target_toIsa`, `x64SupportsOp_parity`):** GPR/SIMD isel, frame, regalloc, ISA, legalization.
2. **Arbitrary-host module soundness (`compile_x64_sound`, `linkedCert_x64_fnSpec`):** Any acyclic
   well-formed module compiled via `compileModule` or closed acyclic `LinkedCert` on any
   `[hh : Host]` (`IsInfixAt`, `LabelsUnique`) yields `x64Target.Defined` and `FnSpec`.
3. **Closed recursive & stateful workloads:** `isEven` and `tracer` satisfy arbitrary-`Host`
   Kraken assembly-level correctness, with concrete single-verdict runs on `*.host`
   (`isEven(4) = 1`, `recSum(3, 5) = 6`, `tracer = 42`; `recSum` has only a concrete run here).

## Trusted Definitions (TCB)
* Kraken x86-64 ISA & separation memory (`x64Mach`, `x64Target`, `Host`, `step1`, `Eventually`),
  QBE IR semantics (`Module`, `Func.wp`, `Env`, `LinkedCert`).

## Explicit Non-Claims / Known Gaps
* **Kraken assembly-level (`step1` over directives), NOT byte-level machine code**: Arbitrary-`Host`
  quantifies over symbolic `Host.prog` directives; static byte-image refinement and `byteSem`
  bridges live in `AsmV2.lean` / `ByteSem.lean`.
* **Residual obligations**: `compile_x64_sound` and `linkedCert_x64_fnSpec` take `checkAcyclic`,
  `Wf`, `LegalSigAll`/`supportsSource`, and `Func.wp`; cyclic SCCs use `MainCertScc`.
* **ABI & witness scope**: `AbiGprHolds` requires 64-bit zero-extended sub-64-bit args; `Restored`
  omits `DF`/`MXCSR`. Non-vacuity witnesses omit negative verdicts (`isEven 5 = 0`) and exit paths.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Compiler

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64
open Kraken.X64
open Kraken (Labels)

public section

section KeyDefinitions

/-- `x64Target.Defined h l`: label `l` occurs in host program `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl

/-- `x64Target.FnSpec h sym spec n nX`: machine execution of `sym` on any valid SysV x86-64
pre-state (`ArgsIn`, `raReg`, `spEntry`, `n`-byte entry stack + frame `R`) reaches return (`Q`,
`RetsIn`, `Restored`, `rsp + 8`, `R`) or declared exit `X` (`≥ nX`-byte stack). -/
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

/-- `Env.ofModule M Γ`: restricts specification environment `Γ` to symbols in `M.sigs`. -/
public theorem Env_ofModule_def (M : Module) (Γ : Env) :
    Env.ofModule M Γ = Env.restrict Γ M.sigs := rfl

/-- `legalEnv target Γ`: lifts caller-side source contracts into legalized target signatures. -/
public theorem legalEnv_def (target : LegalTarget) (Γ : Env) :
    legalEnv target Γ = fun f as' bs' xs' m' Q' X' =>
      ∃ (as bs : List Ty) (has : target.legalSig as = as') (hbs : target.legalSig bs = bs')
        (xs : Tup Val as) (P : Post bs) (E : XPost),
        cast (congrArg (Tup Val) has) (encodeTup target as xs) = xs' ∧
        (∀ r m, legalPost target P r m → Q' (cast (congrArg (Tup Val) hbs) r) m) ∧
        (∀ g cs ys m, legalXPost target E g cs ys m → X' g cs ys m) ∧
        Γ f as bs xs m' P E := rfl

/-- Label-cleanliness predicate (`Rega.NoLab`): no target directive in `c` defines a label. -/
public theorem Rega_NoLab_def (I : Isa) (c : List I.Directive) :
    Rega.NoLab I c ↔ ∀ l, I.frame.label l ∉ c := Iff.rfl

/-- Parity reference function for the `isEven`/`isOdd` mutual-recursion benchmark. -/
public theorem isEvenVal_def (n : BitVec 64) :
    LeanQbe.T.LinkRec.isEvenVal n = (if n.toNat % 2 = 0 then 1#64 else 0#64) := rfl

end KeyDefinitions

/-- SysV x86-64 GPR instruction selection target contract. -/
theorem x64_gprSpec : GprTarget x64Mach x64Gpr x64Scratch := LeanQbe.T.Amd64.x64_gprSpec

/-- SysV x86-64 SIMD vector instruction selection target contract. -/
theorem x64_vecSpec :
    VecTarget x64Mach x64Vec x64CondReads x64Frame.sp x64Scratch x64FramePreds.spOk :=
  LeanQbe.T.Amd64.x64_vecSpec

/-- SysV x86-64 stack-frame layout and prologue/epilogue contract. -/
theorem x64_frameSpec : FrameSpec x64Mach x64Frame x64CondReads x64FramePreds :=
  LeanQbe.T.Amd64.x64_frameSpec

/-- Register allocator label-hygiene invariant for `x64Target.toIsa`. -/
theorem x64_labelClean : Rega.LabelClean x64Target.toIsa := LeanQbe.T.Amd64.x64LabelClean

/-- Unfolded `x64Target.toIsa` ISA projection identity. -/
theorem x64Target_toIsa :
    x64Target.toIsa =
      { Reg := Reg64, VReg := RegMm, Cond := CondCode, Directive := Directive,
        gpr := x64Gpr, vec := x64Vec, frame := x64Frame,
        supportsAddrDisp := x64SupportsAddrDisp, supportsAddrIdx := x64SupportsAddrIdx,
        supportsTestFuse := true, supportsCmpMem := x64SupportsCmpMem,
        supportsTestMem := x64SupportsCmpMem, supportsAddrZextIdx := x64SupportsAddrIdx,
        supportsCmpMemZextIdx := x64SupportsCmpMem, addrZextGprZOnly := true,
        postPair? := some (fun ds => foldLoadMulxDirs (x64LayoutDirs ds)) } :=
  LeanQbe.T.Amd64.x64Target_toIsa

/-- Parity between `x64Target.toIsa.supportsOp` and `x64LegalTarget.isLegalOp` on packed vectors. -/
theorem x64SupportsOp_parity (t : Ty) (hp : x64LegalTarget.keepsPacked t = true) (imm : BitVec 8)
    (u1 : Tup (Arg (fun _ => Unit)) [t]) (u2 : Tup (Arg (fun _ => Unit)) [t, t])
    (u3 : Tup (Arg (fun _ => Unit)) [t, t, t])
    (uSha1 : Tup (Arg (fun _ => Unit)) [v4i32, v4i32, v4i32])
    (uSha2 : Tup (Arg (fun _ => Unit)) [v4i32, v4i32]) :
    (x64Target.toIsa.supportsOp (.copy t) u1 = true ↔
      x64LegalTarget.isLegalOp (.copy t) false = true) ∧
    (x64Target.toIsa.supportsOp (.add t) u2 = true ↔
      x64LegalTarget.isLegalOp (.add t) false = true) ∧
    (x64Target.toIsa.supportsOp (.and t) u2 = true ↔
      x64LegalTarget.isLegalOp (.and t) false = true) ∧
    (x64Target.toIsa.supportsOp (.or t) u2 = true ↔
      x64LegalTarget.isLegalOp (.or t) false = true) ∧
    (x64Target.toIsa.supportsOp (.xor t) u2 = true ↔
      x64LegalTarget.isLegalOp (.xor t) false = true) ∧
    (x64Target.toIsa.supportsOp (.not t) u1 = true ↔
      x64LegalTarget.isLegalOp (.not t) false = true) ∧
    (x64Target.toIsa.supportsOp (.ternlog t imm) u3 = true ↔
      x64LegalTarget.isLegalOp (.ternlog t imm) false = true) ∧
    (x64Target.toIsa.supportsOp (.shufd t imm) u1 = true ↔
      x64LegalTarget.isLegalOp (.shufd t imm) false = true) ∧
    (x64Target.toIsa.supportsOp (.shufb t) u2 = true ↔
      x64LegalTarget.isLegalOp (.shufb t) false = true) ∧
    (x64Target.toIsa.supportsOp (.alignr t imm) u2 = true ↔
      x64LegalTarget.isLegalOp (.alignr t imm) false = true) ∧
    (x64Target.toIsa.supportsOp (.blendw t imm) u2 = true ↔
      x64LegalTarget.isLegalOp (.blendw t imm) false = true) ∧
    (x64Target.toIsa.supportsOp (.fadd t) u2 = true ↔
      x64LegalTarget.isLegalOp (.fadd t) false = true) ∧
    (x64Target.toIsa.supportsOp (.fsub t) u2 = true ↔
      x64LegalTarget.isLegalOp (.fsub t) false = true) ∧
    (x64Target.toIsa.supportsOp .sha256rnds2 uSha1 = false ∧
      x64LegalTarget.isLegalOp .sha256rnds2 false = false) ∧
    (x64Target.toIsa.supportsOp .sha256msg1 uSha2 = false ∧
      x64LegalTarget.isLegalOp .sha256msg1 false = false) ∧
    (x64Target.toIsa.supportsOp .sha256msg2 uSha2 = false ∧
      x64LegalTarget.isLegalOp .sha256msg2 false = false) :=
  LeanQbe.T.Amd64.x64SupportsOp_parity t hp imm u1 u2 u3 uSha1 uSha2

/-- Arbitrary-host SysV x86-64 compiler soundness (`std3` axioms only). -/
theorem compile_x64_sound (host : _root_.Host) (M : Module) (Γ : Env)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (hints : List x64Target.toIsa.Hints) (code : List x64Target.Directive)
    (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
      extCallees exits nX M.fns hints = .ok (code, bounds))
    (hc : code.IsInfixAt (x64Target.mach.prog host) k₀) (hu : x64Target.LabelsUnique host)
    (hacyc : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, (f.earlyOpt).body.supportsSource x64LegalTarget = true)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees, x64Target.FnSpec host p.1.1
      (legalEnv x64LegalTarget (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ M.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, x64Target.Defined host g) :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ x64Target.Defined host p.1 ∧
      x64Target.FnSpec host p.1
        (legalEnv x64LegalTarget (Env.ofModule M Γ) p.1
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs)) p.2 nX :=
  LeanQbe.T.compile_sound x64Target host x64LegalTarget M Γ extCallees exits nX hints
    code bounds k₀ hcm hc hu hacyc hwf hsupp hwp hext hext_uniq hexits

/-- Arbitrary-`Host` Kraken assembly-level soundness for any closed acyclic SysV x86-64
`LinkedCert`. -/
theorem linkedCert_x64_fnSpec {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] nX maxBound)
    (h : _root_.Host) (Γ : Env) (k₀ : Nat) (hc : cert.code.IsInfixAt h.prog k₀)
    (hu : x64Target.LabelsUnique h) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hleg : LegalSigAll x64LegalTarget mod.fns)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    x64Target.Defined h f.name ∧
      x64Target.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.fnSpec_noExit_of_legalSigAll h Γ k₀ hc hu hacyc hwf hleg hwp hf hnoex

/-- Arbitrary-`Host` mutually-recursive `isEven` Kraken assembly-level spec (`n ≤ k ≤ 32`). -/
theorem isEven_x64_correct [hh : Host] (k₀ : Nat)
    (hc : LinkRec.evenOddCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {k : Nat} (hk : k ≤ 32) (n : BitVec 64) (hn : n.toNat ≤ k) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hrdi : s.regs.get64 .rdi = n)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (LinkRec.evenOddCompiled.boundAt k))
          (LinkRec.evenOddCompiled.boundAt k) ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
        st.data.regs.get64 .rax = LeanQbe.T.LinkRec.isEvenVal n ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (LinkRec.evenOddCompiled.boundAt k))
            (LinkRec.evenOddCompiled.boundAt k + 8) ⋆ R))
      ⟨s, Labels.label! "isEven"⟩ :=
  LinkRec.isEven_x64_correct k₀ hc hu hk n hn s ra R hrdi hsp hmem

/-- Arbitrary-`Host` heap-mutating `tracer` correctness (`%rax = a + b`, `*p := a + b`). -/
theorem tracer_x64_correct [hh : Host] (k₀ : Nat)
    (hc : Litmus.tracerCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (a b p v0 : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (ha : s.regs.get64 .rdi = a) (hb : s.regs.get64 .rsi = b) (hpp : s.regs.get64 .rdx = p)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v0 ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Litmus.tracerCompiled.bound "tracer"))
          (Litmus.tracerCompiled.bound "tracer") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = a + b ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆ cell64 p (a + b) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (Litmus.tracerCompiled.bound "tracer"))
            (Litmus.tracerCompiled.bound "tracer" + 8) ⋆ R))
      ⟨s, Labels.label! "tracer"⟩ :=
  Litmus.tracer_x64_correct k₀ hc hu a b p v0 s ra R ha hb hpp hsp hmem

/-- Unconditional concrete run: `isEven(4) = 1`. -/
theorem isEven_4_x64_nonvacuous :
    letI : Host := LinkRec.evenOddCompiled.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 1#64)
      ⟨LinkRec.evenOddState 4 4#64, Labels.label! "isEven"⟩ := LinkRec.isEven_4_x64_nonvacuous

/-- Unconditional concrete run: `isEven(5) = 0`. -/
theorem isEven_5_x64_nonvacuous :
    letI : Host := LinkRec.evenOddCompiled.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 0#64)
      ⟨LinkRec.evenOddState 5 5#64, Labels.label! "isEven"⟩ := LinkRec.isEven_5_x64_nonvacuous

/-- Unconditional concrete run: `recSum(3, 5) = 6`. -/
theorem recSum_normal_x64_nonvacuous :
    letI : Host := LinkRec.recSumCompiled.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 6#64)
      ⟨LinkRec.recSumState 5 3#64 5#64, Labels.label! "recSum"⟩ :=
  LinkRec.recSum_normal_x64_nonvacuous

/-- Unconditional concrete run: `recSum(5, 2)` exits via `out_of_fuel(3)`. -/
theorem recSum_out_of_fuel_x64_nonvacuous :
    letI : Host := LinkRec.recSumCompiled.host
    Eventually (step1 Host.exe)
      (fun st => st.pc = Labels.label! "out_of_fuel" ∧ st.data.regs.get64 .rdi = 3#64)
      ⟨LinkRec.recSumState 2 5#64 2#64, Labels.label! "recSum"⟩ :=
  LinkRec.recSum_out_of_fuel_x64_nonvacuous

/-- Unconditional concrete run: `tracer(40, 2, 0x1000) = 42`. -/
theorem tracer_x64_nonvacuous :
    letI : Host := Litmus.tracerCompiled.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 42#64 ∧
        (st.data.dmem =⋆ cell64 0x1000#64 42#64 ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (Litmus.tracerCompiled.bound "tracer"))
            (Litmus.tracerCompiled.bound "tracer" + 8) ⋆ emp))
      ⟨Litmus.tracerState0, Labels.label! "tracer"⟩ := Litmus.tracer_x64_nonvacuous

end

/-- info: 'LeanQbe.Claims.X64.Compiler.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.Compiler.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.Compiler.Env_ofModule_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.Env_ofModule_def
/-- info: 'LeanQbe.Claims.X64.Compiler.legalEnv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.legalEnv_def
/-- info: 'LeanQbe.Claims.X64.Compiler.Rega_NoLab_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.Rega_NoLab_def
/-- info: 'LeanQbe.Claims.X64.Compiler.isEvenVal_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.isEvenVal_def
/-- info: 'LeanQbe.Claims.X64.Compiler.x64_gprSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.x64_gprSpec
/-- info: 'LeanQbe.Claims.X64.Compiler.x64_vecSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.x64_vecSpec
/-- info: 'LeanQbe.Claims.X64.Compiler.x64_frameSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.x64_frameSpec
/-- info: 'LeanQbe.Claims.X64.Compiler.x64_labelClean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.x64_labelClean
/-- info: 'LeanQbe.Claims.X64.Compiler.x64Target_toIsa' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.x64Target_toIsa
/-- info: 'LeanQbe.Claims.X64.Compiler.x64SupportsOp_parity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.x64SupportsOp_parity
/-- info: 'LeanQbe.Claims.X64.Compiler.compile_x64_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.compile_x64_sound
/-- info: 'LeanQbe.Claims.X64.Compiler.linkedCert_x64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.linkedCert_x64_fnSpec
/-- info: 'LeanQbe.Claims.X64.Compiler.isEven_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.isEven_x64_correct
/-- info: 'LeanQbe.Claims.X64.Compiler.tracer_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.tracer_x64_correct
/-- info: 'LeanQbe.Claims.X64.Compiler.isEven_4_x64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.isEven_4_x64_nonvacuous
/-- info: 'LeanQbe.Claims.X64.Compiler.recSum_normal_x64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.recSum_normal_x64_nonvacuous
/-- info: 'LeanQbe.Claims.X64.Compiler.tracer_x64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Compiler.tracer_x64_nonvacuous

end LeanQbe.Claims.X64.Compiler
