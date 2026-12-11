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
        └── Upstream/Mem/{Pointer,Interface,IntPtrCast,Basic,Concurrent}
              └── Upstream/Lang/{Types..Machine} (verbatim AeneasBelt TCB)
                    └── UpstreamWp ──┬──► StepKit (ITree/monad + expandNonAtomic stepping kit)
                                     └──► Compile ──► CompileWf
                                            └── CompileSound{Ops,} ──► CompileSound{Main,Thm}
                                                  └── BasicMemCodec ──► ScalarLangKit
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
open LeanQbe.T (Tup Sym Func Env Post XPost i64)

public section

/-- Empty `BasicMem X86_64` refines any `Kraken.Mem 64`. -/
theorem memRel_empty_basic (km : Mem 64) : MemRel (BasicMemory.new (T := X86_64)) km := by
  unfold MemRel MemRelEx AllocsDisjoint HasFreeAddr BasicMemory.new SpecList.empty
  refine ⟨?_, ?_, ?_⟩
  · intro _ hi; cases hi
  · intro _ _ hi; cases hi
  · exact ⟨1, by omega, by omega, fun _ ha => nomatch ha⟩

private theorem valRel_to_scalarValOk {ty : Ty} {s : STy} {v : Value BasicProv}
    {qv : Tup QVal s.flatTys}
    (hrt : ScalarRoundTrip ty) (hst : STy.ofTy ty = some s) (hvr : ValRel s v qv) :
    ScalarValOk ty v := by
  rcases hrt.1 with rfl | rfl | rfl | rfl
  · obtain ⟨_, rfl⟩ := sty_ofTy_int_inv hst
    cases v with
    | Int x => exact hvr.1
    | _ => exact False.elim hvr
  · obtain ⟨_, rfl⟩ := sty_ofTy_int_inv hst
    cases v with
    | Int x => exact hvr.1
    | _ => exact False.elim hvr
  · have hs : s = .bool := Option.some.inj hst.symm
    subst hs
    cases v with
    | Bool _ => trivial
    | _ => exact False.elim hvr
  · have hs : s = .unit := Option.some.inj hst.symm
    subst hs
    cases v with
    | Tuple vs =>
        cases vs with
        | nil => rfl
        | cons _ _ => exact False.elim hvr
    | _ => exact False.elim hvr

private theorem valsRel_to_scalarArgsOk_aux {pf : ParsedFn}
    (hpure : PureLocalScalarFn pf) :
    ∀ (nms : List LocalName) (idxs : List (Nat × STy)) (argTys : List Ty)
      (args : List (Value BasicProv)) (qArgs : Tup QVal (flatTysList (idxs.map Prod.snd))),
      nms.length = idxs.length →
      (∀ i (h1 : i < nms.length) (h2 : i < idxs.length),
        findLocalIdx pf.localEntries (nms[i]'h1) = some (idxs[i]'h2)) →
      nms.mapM (fun nm => pf.fn.locals.get nm) = some argTys →
      ValsRel (idxs.map Prod.snd) args qArgs →
      args.length = argTys.length ∧
      ∀ (i : Nat) (h1 : i < args.length) (h2 : i < argTys.length),
        ScalarValOk (argTys[i]'h2) (args[i]'h1) := by
  intro nms
  induction nms with
  | nil =>
      intro idxs argTys args qArgs hlen _ hmap hvr
      cases idxs with
      | nil =>
          cases argTys with
          | nil =>
              cases args with
              | nil => exact ⟨rfl, fun _ h1 _ => nomatch h1⟩
              | cons _ _ => exact False.elim hvr
          | cons _ _ => cases hmap
      | cons _ _ => cases hlen
  | cons nm rest ih =>
      intro idxs argTys args qArgs hlen hfind hmap hvr
      cases idxs with
      | nil => cases hlen
      | cons p idxs' =>
          cases hget : pf.fn.locals.get nm with
          | none =>
              simp only [List.mapM_cons, hget, Bind.bind, Option.bind] at hmap
              cases hmap
          | some ty =>
              simp only [List.mapM_cons, hget, Bind.bind, Option.bind] at hmap
              cases hrest : rest.mapM (fun x => pf.fn.locals.get x) with
              | none => rw [hrest] at hmap; cases hmap
              | some restTys =>
                  rw [hrest] at hmap
                  injection hmap with hTysEq; subst hTysEq
                  cases args with
                  | nil => exact False.elim hvr
                  | cons v restArgs =>
                      rcases hvr with ⟨hv, hrestVr⟩
                      have hfind0 := hfind 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                      dsimp only [List.getElem_cons_zero] at hfind0
                      have hst : STy.ofTy ty = some p.2 := by
                        obtain ⟨idx', s', hfl, hsty⟩ := hpure.1.1 nm ty hget
                        rw [hfl] at hfind0
                        have hpEq : (idx', s') = p := Option.some.inj hfind0
                        cases hpEq; exact hsty
                      have hok0 : ScalarValOk ty v :=
                        valRel_to_scalarValOk (hpure.2.2.2.2.2 nm ty hget) hst hv
                      have ⟨hlenTail, hokTail⟩ := ih idxs' restTys restArgs _
                        (Nat.succ.inj hlen)
                        (fun i h1 h2 => hfind (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
                        hrest hrestVr
                      refine ⟨congrArg Nat.succ hlenTail, fun i h1 h2 => ?_⟩
                      cases i with
                      | zero => exact hok0
                      | succ j =>
                          exact hokTail j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem valsRel_to_scalarArgsOk {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {argTys : List Ty}
    {qArgs : Tup QVal (flatTysList pf.argSTys)}
    (hArgTys : pf.fn.args.mapM (fun nm => pf.fn.locals.get nm) = some argTys)
    (hArgsRel : ValsRel pf.argSTys args qArgs) :
    args.length = argTys.length ∧
    ∀ (i : Nat) (h1 : i < args.length) (h2 : i < argTys.length),
      ScalarValOk (argTys[i]'h2) (args[i]'h1) := by
  obtain ⟨_, hlen, hmatch, _, _⟩ := parseFn_props hparse
  exact valsRel_to_scalarArgsOk_aux hpure pf.fn.args pf.argIdxs argTys args qArgs
    hlen hmatch hArgTys hArgsRel

/-- **Exact QBE-Free Bidirectional Source-Semantics Equivalence (`↔`)**:
Unmodified AeneasBelt `MiniRust.Machine.step` execution (`AeneasMachineCallWp`, including
`ConcurrentMemory`, `Thread.stepLang`, `expandNonAtomic` split-step yields, `stepUntilYield`,
`Machine.createFrame`, and `teardownLocalsLang`) is logically equivalent to `RegFuncWp`. -/
theorem aeneasCallWp_iff_regFuncWp {pf : ParsedFn}
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {argTys : List Ty}
    {retTy : Ty}
    {Qmr : Value BasicProv → Prop} {Amr : Prop}
    (hretTy : pf.fn.locals.get pf.fn.ret = some retTy)
    (hArgTys : pf.fn.args.mapM (fun nm => pf.fn.locals.get nm) = some argTys)
    (hArgsLen : args.length = argTys.length)
    (hArgsOk : ∀ (i : Nat) (h1 : i < args.length) (h2 : i < argTys.length),
      ScalarValOk (argTys[i]'h2) (args[i]'h1)) :
    AeneasMachineCallWp pf.fn (args.zip argTys) retTy Qmr Amr ↔
    RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new
      (fun v _ => Qmr v) (fun _ => Amr) :=
  ⟨regFuncWp_of_aeneasCallWp hpure hretTy hArgTys hArgsLen hArgsOk,
   aeneasCallWp_of_regFuncWp hpure hretTy hArgTys hArgsLen hArgsOk⟩

/-- **Direct AeneasBelt Function-Call Compiler Soundness (`compileFunc_sound_aeneas`)**:
Compiles `fn : MiniRust.Function` (`parseFn sym fn = some pf`) and transfers any
`AeneasMachineCallWp` proof directly over unmodified `MiniRust.Machine.step` into
`LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body qArgs km Q X` (`0` bridge gaps). -/
theorem compileFunc_sound_aeneas {Γ : Env} {sym : Sym} {fn : Function}
    {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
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
    compileFunc [] sym fn = some (compileParsedFn [] pf) ∧
      LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body qArgs km Q X := by
  have hfnEq : pf.fn = fn := (parseFn_props hparse).1
  obtain ⟨hArgsLen, hArgsOk⟩ :=
    valsRel_to_scalarArgsOk hparse hpure (hfnEq.symm ▸ hArgTys) hArgsRel
  have hRegWp := regFuncWp_of_aeneasCallWp hpure
    (hfnEq.symm ▸ hretTy) (hfnEq.symm ▸ hArgTys) hArgsLen hArgsOk (hfnEq.symm ▸ hAeneas)
  exact compileFunc_sound hparse hpure.1 hArgsRel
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
    {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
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
    compileFunc [] sym fn = some (compileParsedFn [] pf) ∧
      LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body hqArgs km Q X := by
  have hfnEq : pf.fn = fn := (parseFn_props hparse).1
  have hCallExpected := aeneasCallWp_of_safeStepsIO_u64_bin
    ⟨pf, hfnEq, hpure⟩ a.isLt b.isLt hwf hcc hret hSafeIO hTermOk hTerm
  exact compileFunc_sound_aeneas hparse hpure hret hArgTys hArgsRel hCallExpected
    (fun mv qr hv hmv => by subst hmv; exact hQ qr hv)
    (fun hf => False.elim hf)

end

end LeanQbe.T.Frontend.MiniRustSpec
