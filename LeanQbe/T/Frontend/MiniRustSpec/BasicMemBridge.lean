/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundThm
public import LeanQbe.T.Frontend.MiniRustSpec.AeneasToReg
public import LeanQbe.T.Frontend.MiniRustSpec.RegToAeneas
public import LeanQbe.T.Frontend.MiniRustSpec.AeneasProgramBridge

/-!
# Bidirectional AeneasBelt `MiniRust.Machine` ↔ `RegFrameState` & QBE Soundness (`BasicMemBridge`)

Unifies the bidirectional operational equivalence (`AeneasToReg` and `RegToAeneas`), the
whole-program `SafeStepsIO` / `Machine.SafeProgram` bridge (`AeneasProgramBridge`), and
QBE lowering soundness (`CompileSoundThm`) (`<= std3`, `0` sorry, `0` axiom):
- **`aeneasCallWp_iff_regFuncWp`**: exact logical equivalence (`↔`) between unmodified
  AeneasBelt `MiniRust.Machine.step` (`AeneasMachineCallWp`) and `RegFuncWp`.
- **`compileFunc_sound_aeneas`**: top-level compiler soundness theorem taking
  **`AeneasMachineCallWp`** on `fn : MiniRust.Function` directly to `LeanQbe.T.Func.wp`.
- **`compileFunc_sound_safeStepsIO_u64_bin`**: whole-program compiler soundness theorem taking
  an unmodified AeneasBelt **`Specr.SafeStepsIO`** theorem on
  `MiniRust.Machine.new (BasicMem X86_64) (mkU64BinHarnessProg fn a.toNat b.toNat)`
  directly to `LeanQbe.T.Func.wp` (with zero internal `RegFuncWp` hypotheses).

## Architecture DAG

```text
Upstream/Specr/{ITree,Primitives,Collections}
  └── Upstream/Prelude/{Main,Target}
        └── Upstream/Mem/{Pointer,Interface,IntPtrCast,Basic,Concurrent,TreeBorrows}
              └── Upstream/Lang/{Types..Machine} ──► Upstream/All (verbatim AeneasBelt TCB)
                    └── UpstreamWp ──┬──► StepKit (ITree/monad + expandNonAtomic stepping kit)
                                     └──► Compile ──► CompileWf
                                            └── CompileSound{Ops,Mem,} ──► CompileSound{Main,Thm}
                                                  └── BasicMemCodec
                                                        ├── AeneasToReg{Base,}      (Machine → Reg)
                                                        ├── RegToAeneas{Base,Stmt,} (Reg → Machine)
                                                        └── AeneasProgram{Harness,Sim,Step,Bridge}
                                                              └── BasicMemBridge ──► Examples
                                                                    ├── Amd64/.../NativeMiniRustSpec
                                                                    └── Arm64/.../NativeMiniRustSpec
```
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Tup Sym Fn Func Env Post XPost i64)

public section

/-- Empty `BasicMem X86_64` refines any `Kraken.Mem 64`. -/
theorem memRel_empty_basic (km : Mem 64) : MemRel (BasicMemory.new (T := X86_64)) km := by
  unfold MemRel MemRelEx AllocsDisjoint HasFreeAddr BasicMemory.new SpecList.empty
  refine ⟨?_, ?_, ?_⟩
  · intro _ hi; cases hi
  · intro _ _ hi; cases hi
  · exact ⟨1, by omega, by omega, fun _ ha => nomatch ha⟩

/-- **Exact Bidirectional Source-Semantics Equivalence (`↔`)**:
Unmodified AeneasBelt `MiniRust.Machine.step` execution (`AeneasMachineCallWp`, including
`ConcurrentMemory`, `Thread.stepLang`, `expandNonAtomic` split-step yields, `stepUntilYield`,
`Machine.createFrame`, and `teardownLocalsLang`) is logically equivalent to `RegFuncWp`. -/
theorem aeneasCallWp_iff_regFuncWp {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {argTys : List Ty}
    {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {retTy : Ty}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hArgTys : pf.fn.args.mapM (fun nm => pf.fn.locals.get nm) = some argTys)
    (hArgsRel : ValsRel pf.argSTys args qArgs) :
    AeneasMachineCallWp pf.fn (args.zip argTys) retTy Qmr Amr ↔
    RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new
      (fun v _ => Qmr v) (fun _ => Amr) :=
  ⟨regFuncWp_of_aeneasCallWp hparse hpure hretTy hArgTys hArgsRel,
   aeneasCallWp_of_regFuncWp hparse hpure hretTy hArgTys hArgsRel⟩

/-- **Direct AeneasBelt Function-Call Compiler Soundness (`compileFunc_sound_aeneas`)**:
Compiles `fn : MiniRust.Function` (`compileFunc [] sym fn = some qfn`) and transfers any
`AeneasMachineCallWp` proof directly over unmodified `MiniRust.Machine.step` into
`LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body qArgs km Q X` (`0` bridge gaps). -/
theorem compileFunc_sound_aeneas {Γ : Env} {sym : Sym} {fn : Function}
    {pf : ParsedFn} {qfn : Fn}
    (hparse : parseFn sym fn = some pf)
    (hcomp : compileFunc [] sym fn = some qfn)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {argTys : List Ty}
    {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {retTy : Ty} {km : Mem 64}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    {Q : Post pf.retSTy.flatTys} {X : XPost}
    (hretTy : fn.locals.get fn.ret = some retTy)
    (hArgTys : fn.args.mapM (fun nm => fn.locals.get nm) = some argTys)
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hAeneas : AeneasMachineCallWp fn (args.zip argTys) retTy Qmr Amr)
    (hQ : ∀ mv qr, ValRel pf.retSTy mv qr → Qmr mv → Q qr km)
    (hA : Amr → X mrSpecAbortSym [] () km) :
    qfn = compileParsedFn [] pf ∧
      LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body qArgs km Q X := by
  have hfnEq : pf.fn = fn := (parseFn_props hparse).1
  have hRegWp := regFuncWp_of_aeneasCallWp hparse hpure
    (hfnEq.symm ▸ hretTy) (hfnEq.symm ▸ hArgTys) hArgsRel (hfnEq.symm ▸ hAeneas)
  exact compileFunc_sound hparse hcomp hpure.1 hArgsRel
    (memRel_empty_basic km)
    hRegWp
    (fun mv _ qr hv _ hq => hQ mv qr hv hq)
    (fun _ _ ha => hA ha)

/-- **Whole-Program AeneasBelt `SafeStepsIO` Compiler Soundness
(`compileFunc_sound_safeStepsIO_u64_bin`)**:
Takes an unmodified whole-program AeneasBelt coinductive `Specr.SafeStepsIO` theorem over
`MiniRust.Machine.new (BasicMem X86_64) (mkU64BinHarnessProg fn a.toNat b.toNat)` and
`MiniRust.Machine.step` (the exact theorem type of `minirust-lean/Proofs/LLBC/Adequacy.lean`),
together with upstream `AeneasMachineCallWp` call termination (`hTerm`), and yields
`LeanQbe.T.Func.wp` on the compiled QBE function. -/
theorem compileFunc_sound_safeStepsIO_u64_bin {Γ : Env} {sym : Sym} {fn : Function}
    {pf : ParsedFn} {qfn : Fn}
    (hparse : parseFn sym fn = some pf)
    (hcomp : compileFunc [] sym fn = some qfn)
    (hpure : PureLocalScalarFn pf)
    {a b : BitVec 64} {expected : Nat}
    {km : Mem 64}
    {TermOk : TerminationInfo → String → String → Prop}
    {Q : Post pf.retSTy.flatTys} {X : XPost}
    (hwf : (mkU64BinHarnessProg fn a.toNat b.toNat).checkWf X86_64 = .ok ())
    (hcc : fn.calling_convention = .Rust)
    (hret : fn.locals.get fn.ret = some (.Int u64IntTy))
    (hArgTys : fn.args.mapM (fun nm => fn.locals.get nm) = some [.Int u64IntTy, .Int u64IntTy])
    (hqArgs : Tup QVal (flatTysList pf.argSTys))
    (hArgsRel : ValsRel pf.argSTys
      [.Int (Int.ofNat a.toNat), .Int (Int.ofNat b.toNat)] hqArgs)
    (hSafeIO : SafeStepsIO (fun s => (Machine.step s).run) TermOk "" ""
      (Machine.new (BasicMem X86_64)
        (mkU64BinHarnessProg fn a.toNat b.toNat) () .Stdout .Stderr).run)
    (hTermOk : ∀ info out err, TermOk info out err →
      (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = s!"{Int.ofNat expected}\n")
    (hTerm : ∃ rv, AeneasMachineCallWp fn
      [(.Int (Int.ofNat a.toNat), .Int u64IntTy), (.Int (Int.ofNat b.toNat), .Int u64IntTy)]
      (.Int u64IntTy) (fun v => v = rv) False)
    (hQ : ∀ qr, ValRel pf.retSTy (.Int (Int.ofNat expected)) qr → Q qr km) :
    qfn = compileParsedFn [] pf ∧
      LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body hqArgs km Q X := by
  have hfnEq : pf.fn = fn := (parseFn_props hparse).1
  have hCallExpected := aeneasCallWp_of_safeStepsIO_u64_bin
    ⟨pf, hfnEq, hpure⟩ a.isLt b.isLt hwf hcc hret hSafeIO hTermOk hTerm
  exact compileFunc_sound_aeneas hparse hcomp hpure hret hArgTys hArgsRel hCallExpected
    (fun mv qr hv hmv => by subst hmv; exact hQ qr hv)
    (fun hf => False.elim hf)

end

end LeanQbe.T.Frontend.MiniRustSpec
