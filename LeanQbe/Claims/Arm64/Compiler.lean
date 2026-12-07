module

public import LeanQbe.T.MainLemmas
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.Arm64.Targ
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.IselLemmas4
public import LeanQbe.T.Arm64.FrameLemmas
public import LeanQbe.T.Arm64.LinkRec
public import LeanQbe.T.Arm64.Litmus
public import LeanQbe.T.Examples.LinkRec
public import LeanQbe.T.Logic.Mem

/-!
# AAPCS64 AArch64 Compiler Soundness (`LeanQbe/Claims/Arm64/Compiler.lean`)

## Plain-English Claim
1. `compile_arm64_sound`: For any abstract AArch64 `host : Host`, acyclic well-formed IR
   module `M`, and `compileModule armTarget.toIsa armLegalTarget ... = .ok (code, bounds)`,
   every compiled function in `bounds` is defined in `host.prog` and satisfies `armTarget.FnSpec`
   against the legalized `Env.ofModule M Γ` contract.
2. `linkedCert_arm64_fnSpec`: Arbitrary-`Host` soundness for any closed acyclic AAPCS64
   `LinkedCert` (symmetric with `Claims/X64/Compiler.lean`).
3. `armTarget_toIsa`, `armGprSpec`, `armFrameSpec` / `arm_frameSpec`, `armLabelClean`: Verify
   scalar AAPCS64 instruction selection (`GprTarget`), exact `FrameSpec armMach armFrame
   armCondReads armFramePreds` (`SP % 16 = 0`, `X30 = ra`, `region sp 0`), and clean labels.
4. `isEven_arm64_correct` & `tracer_arm64_correct` (+ concrete `isEven_4`, `isEven_5`,
   `recSum_normal`, `recSum_out_of_fuel`, `tracer` non-vacuity runs): Closed
   `Eventually (step1 Host.exe)` soundness for mutual recursion, fuel-guarded exit calls, and
   stateful loads/stores.

## Trusted Definitions (TCB)
* Kraken AArch64 semantics (`Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64`, restated in
  `LeanQbe/Claims/Arm64/Machine.lean`).
* QBE IR AST, `Func.wp`, `Env.ofModule`, `Module.checkAcyclic`, `LegalTarget`, `cell64`, `region`.

## Explicit Non-Claims / Known Gaps
* **Assembly directive level**: Targets directives (`code.IsInfixAt`); assembled bytes, ELF
  `.o`, and `byteSem` bridges live in `AsmV2.lean` / `ByteSem.lean`.
* **Scalar AAPCS64 only**: Disables FP/vector banks (`VReg := Empty`); `X18` and `d8..d15` are
  unstated in `Restored`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Compiler

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.LinkRec
open LeanQbe.T.Arm64.LinkRec LeanQbe.T.Arm64.Litmus

public section

section KeyDefinitions
/-- A symbol `l` is defined in `h` iff its label directive appears in `armTarget.mach.prog h`. -/
public theorem armDefined_def (h : Host) (l : Sym) :
    armTarget.Defined h l ↔
      ∃ k : Nat, (armTarget.mach.prog h)[k]? = some (armTarget.frame.label l) :=
  Iff.rfl

/-- Unfolding `armTarget.FnSpec`: any precondition (`spec args m Q X`) + AAPCS64 register/stack
entry state reaches either normal return `ra` satisfying `Q rets m'` with restored callee-saved
regs/SP and `Exit` stack, or a valid tail/exit call matching `X`. -/
public theorem armFnSpec_def (h : Host) (sym : Sym) {as bs : List Ty} (spec : Spec as bs)
    (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ rets m', Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ sym' cs xs m', X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) :=
  Iff.rfl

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

/-- Mathematical predicate computed by compiled `isEven`: `1#64` iff `n` is even. -/
public theorem isEvenVal_def (n : BitVec 64) :
    isEvenVal n = if n.toNat % 2 = 0 then 1#64 else 0#64 :=
  rfl
end KeyDefinitions

/-- Arbitrary-host AAPCS64 AArch64 compiler soundness (`std3` axioms only). -/
theorem compile_arm64_sound (host : Host) (M : Module) (Γ : Env)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (hints : List armTarget.toIsa.Hints) (code : List armTarget.Directive)
    (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModule armTarget.toIsa armLegalTarget armTarget.frame.raBytes
      extCallees exits nX M.fns hints = .ok (code, bounds))
    (hc : code.IsInfixAt (armTarget.mach.prog host) k₀) (hu : armTarget.LabelsUnique host)
    (hacyc : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, (f.earlyOpt).body.supportsSource armLegalTarget = true)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees, armTarget.FnSpec host p.1.1
      (legalEnv armLegalTarget (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ M.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, armTarget.Defined host g) :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ armTarget.Defined host p.1 ∧
      armTarget.FnSpec host p.1
        (legalEnv armLegalTarget (Env.ofModule M Γ) p.1
          (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs)) p.2 nX :=
  LeanQbe.T.compile_sound armTarget host armLegalTarget M Γ extCallees exits nX hints
    code bounds k₀ hcm hc hu hacyc hwf hsupp hwp hext hext_uniq hexits

/-- Arbitrary-`Host` Kraken AArch64 soundness for any closed acyclic AAPCS64 `LinkedCert`. -/
theorem linkedCert_arm64_fnSpec {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean mod [] [] nX maxBound)
    (h : _root_.Host) (Γ : Env) (k₀ : Nat) (hc : cert.code.IsInfixAt h.prog k₀)
    (hu : armTarget.LabelsUnique h) (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hleg : LegalSigAll armLegalTarget mod.fns)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    armTarget.Defined h f.name ∧
      armTarget.FnSpec h f.name (Γ f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.fnSpec_noExit_of_legalSigAll h Γ k₀ hc hu hacyc hwf hleg hwp hf hnoex

/-- Unfolded `armTarget.toIsa` projection (scalar `Reg`, `VReg := Empty`). -/
theorem armTarget_toIsa :
    armTarget.toIsa =
      { Reg := Reg, VReg := Empty, Cond := ArmCond, Directive := Directive,
        gpr := armGpr, vec := VecIsa.empty Reg ArmCond Directive, frame := armFrame,
        supportsAddrDisp := armSupportsAddrDisp, supportsAddrIdx := armSupportsAddrIdx,
        supportsTestFuse := true, supportsCmpMem := armSupportsCmpMem,
        supportsAddrZextIdx := armSupportsAddrIdx,
        supportsCmpMemZextIdx := armSupportsCmpMem,
        postPair? := some (fun ds => pairDirs (armLayoutDirs ds)) } :=
  LeanQbe.T.Arm64.armTarget_toIsa

/-- Verified AArch64 GPR instruction selection contract. -/
theorem armGprSpec : GprTarget armMach armGpr armScratch := LeanQbe.T.Arm64.armGprSpec

/-- Exact verified AAPCS64 `X30`/`SP` frame contract (`T/Arm64/Targ.lean:196`, binding
`armFramePreds`: `SP % 16 = 0`, `X30 = ra`, `region sp 0`). -/
theorem armFrameSpec : FrameSpec armMach armFrame armCondReads armFramePreds :=
  LeanQbe.T.Arm64.arm_frameSpec

/-- Alias matching `LeanQbe.T.Arm64.arm_frameSpec` naming. -/
theorem arm_frameSpec : FrameSpec armMach armFrame armCondReads armFramePreds :=
  LeanQbe.T.Arm64.arm_frameSpec

/-- Label hygiene (`Rega.LabelClean`) for lowered AArch64 instructions. -/
theorem armLabelClean : Rega.LabelClean armTarget.toIsa := LeanQbe.T.Arm64.armLabelClean

/-- Closed arbitrary-`Host` correctness for mutually recursive `isEven` on AArch64. -/
theorem isEven_arm64_correct [hh : Host] (k₀ : Nat)
    (hc : evenOddCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {k : Nat} (hk : k ≤ 32) (n : BitVec 64) (hn : n.toNat ≤ k) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hx0 : (s.regs.getXReg .X0).toBitVec = n) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 (evenOddCompiled.boundAt k))
      (evenOddCompiled.boundAt k) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec =
      isEvenVal n ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28,
        .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 (evenOddCompiled.boundAt k))
        (evenOddCompiled.boundAt k) ⋆ R)) ⟨s, Labels.label "isEven"⟩ :=
  LeanQbe.T.Arm64.LinkRec.isEven_arm64_correct k₀ hc hu hk n hn s ra R hx0 hra hsp hmem

/-- Closed arbitrary-`Host` correctness for `tracer` (`cell64 p v0 ↦ cell64 p (a + b)`). -/
theorem tracer_arm64_correct [hh : Host] (k₀ : Nat)
    (hc : tracerCompiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (a b p v0 : BitVec 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (ha : (s.regs.getXReg .X0).toBitVec = a) (hb : (s.regs.getXReg .X1).toBitVec = b)
    (hpp : (s.regs.getXReg .X2).toBitVec = p) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 p v0 ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (tracerCompiled.bound "tracer")) (tracerCompiled.bound "tracer") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec =
      a + b ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ cell64 p (a + b) ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (tracerCompiled.bound "tracer")) (tracerCompiled.bound "tracer") ⋆ R))
      ⟨s, Labels.label "tracer"⟩ :=
  LeanQbe.T.Arm64.Litmus.tracer_arm64_correct k₀ hc hu a b p v0 s ra R ha hb hpp hra hsp hmem

/-- Concrete non-vacuous execution witness of `isEven(4) = 1` on `evenOddCompiled.host`. -/
theorem isEven_4_arm64_nonvacuous :
    letI : Host := evenOddHost
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = 1#64)
      ⟨evenOddState 4 4#64, Labels.label "isEven"⟩ :=
  LeanQbe.T.Arm64.LinkRec.isEven_4_arm64_nonvacuous

/-- Concrete second-verdict witness: `isEven(5) = 0` on `evenOddCompiled.host`. -/
theorem isEven_5_arm64_nonvacuous :
    letI : Host := evenOddHost
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = 0#64)
      ⟨evenOddState 5 5#64, Labels.label "isEven"⟩ :=
  LeanQbe.T.Arm64.LinkRec.isEven_5_arm64_nonvacuous

/-- Concrete recursive witness: `recSum(3, 5) = 6` (`T/Arm64/LinkRec.lean:238`). -/
theorem recSum_normal_arm64_nonvacuous :
    letI : Host := recSumHost
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = 6#64)
      ⟨recSumState 5 3#64 5#64, Labels.label "recSum"⟩ :=
  LeanQbe.T.Arm64.LinkRec.recSum_normal_arm64_nonvacuous

/-- Concrete exit-path witness: `recSum(5, 2)` transfers to `"out_of_fuel"` with `X0 = 3`. -/
theorem recSum_out_of_fuel_arm64_nonvacuous :
    letI : Host := recSumHost
    Eventually (step1 Host.exe)
      (fun st => st.pc = Labels.label "out_of_fuel" ∧
        (st.data.regs.getXReg .X0).toBitVec = 3#64)
      ⟨recSumState 2 5#64 2#64, Labels.label "recSum"⟩ :=
  LeanQbe.T.Arm64.LinkRec.recSum_out_of_fuel_arm64_nonvacuous

/-- Concrete non-vacuous execution witness of `tracer(40, 2, 0x1000)` -> `42#64`. -/
theorem tracer_arm64_nonvacuous :
    letI : Host := tracerHost
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = 42#64 ∧
        (st.data.dmem =⋆ cell64 0x1000#64 42#64 ⋆
          region (0x1000#64 - BitVec.ofNat 64 (tracerCompiled.bound "tracer"))
            (tracerCompiled.bound "tracer") ⋆ emp))
      ⟨tracerState0, Labels.label "tracer"⟩ :=
  LeanQbe.T.Arm64.Litmus.tracer_arm64_nonvacuous
end

/--
info: 'LeanQbe.Claims.Arm64.Compiler.compile_arm64_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.Compiler.compile_arm64_sound
/--
info: 'LeanQbe.Claims.Arm64.Compiler.linkedCert_arm64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Compiler.linkedCert_arm64_fnSpec
/--
info: 'LeanQbe.Claims.Arm64.Compiler.armFrameSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.Compiler.armFrameSpec
/--
info: 'LeanQbe.Claims.Arm64.Compiler.isEven_arm64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.Compiler.isEven_arm64_correct
/--
info: 'LeanQbe.Claims.Arm64.Compiler.tracer_arm64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Arm64.Compiler.tracer_arm64_correct
/--
info: 'LeanQbe.Claims.Arm64.Compiler.recSum_normal_arm64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Compiler.recSum_normal_arm64_nonvacuous
/--
info: 'LeanQbe.Claims.Arm64.Compiler.recSum_out_of_fuel_arm64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Compiler.recSum_out_of_fuel_arm64_nonvacuous
end LeanQbe.Claims.Arm64.Compiler
