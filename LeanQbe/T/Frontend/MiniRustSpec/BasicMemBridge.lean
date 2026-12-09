/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.BasicMemToReg
public import LeanQbe.T.Frontend.MiniRustSpec.RegToBasicMem

/-!
# Bidirectional `BasicMem` ↔ `RegFrameState` Soundness Bridge (`MiniRustSpec.BasicMemBridge`)

Unifies the two simulation directions (`BasicMemToReg` and `RegToBasicMem`) into the top-level
trusted `BasicMem X86_64` compiler soundness theorem (`<= std3`, `0` sorry, `0` axiom):
- **`memRel_empty_basic`**: empty `BasicMem X86_64` refines any `Kraken.Mem 64`.
- **`compileFunc_sound_basicMem`**: top-level end-to-end compiler soundness theorem taking
  **`Step.lean`'s `FuncWp X86_64`** + `compileFunc [] sym fn = some qfn` and yielding
  `LeanQbe.T.Func.wp Γ qfn.body qArgs km Q X` with zero bridge hypotheses.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Tup Sym Fn Func Env Post XPost)

public section

/-- Monotonicity of `RegSafeExec` in its postconditions. -/
theorem RegSafeExec.mono {calleeEnv : FnSpecEnv X86_64} {fn : Function}
    {Q Q' : Value BasicProv → BasicMem X86_64 → Prop}
    {A A' : BasicMem X86_64 → Prop} {st0 : RegFrameState}
    (hQ : ∀ v m, Q v m → Q' v m) (hA : ∀ m, A m → A' m)
    (h : RegSafeExec calleeEnv fn Q A st0) :
    RegSafeExec calleeEnv fn Q' A' st0 := by
  intro Inv hInv
  apply h Inv
  intro st hst
  apply hInv
  cases hs : regStep fn st <;> rw [hs] at hst
  · exact hst
  · obtain ⟨P, E, hcall, hP, hE⟩ := hst
    exact ⟨P, E, hcall, hP, fun m hm => hA m (hE m hm)⟩
  · exact hQ _ _ hst
  · exact hA _ hst
  · exact hst

/-- Empty `BasicMem X86_64` refines any `Kraken.Mem 64`. -/
theorem memRel_empty_basic (km : Mem 64) : MemRel (BasicMemory.new (T := X86_64)) km := by
  unfold MemRel MemRelEx AllocsDisjoint HasFreeAddr BasicMemory.new SpecList.empty
  refine ⟨?_, ?_, ?_⟩
  · intro _ hi; cases hi
  · intro _ _ hi; cases hi
  · exact ⟨1, by omega, by omega, fun _ ha => nomatch ha⟩

/-- Top-level compiler soundness theorem from **trusted `Step.lean` (`FuncWp X86_64`)**
through `compileFunc` directly to `LeanQbe.T.Func.wp`
(`<= std3`, `0` sorry, `0` axiom, zero bridge gaps). -/
theorem compileFunc_sound_basicMem {Γ : Env} {sym : Sym} {fn : Function}
    {pf : ParsedFn} {qfn : Fn}
    (hparse : parseFn sym fn = some pf)
    (hcomp : compileFunc [] sym fn = some qfn)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {km : Mem 64}
    {Qmr : Value BasicProv → BasicMem X86_64 → Prop} {Amr : BasicMem X86_64 → Prop}
    {Q : Post pf.retSTy.flatTys} {X : XPost}
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hFuncWp : FuncWp X86_64 (FnSpecEnv.empty X86_64) fn args BasicMemory.new Qmr Amr)
    (hQ : ∀ mv m' qr, ValRel pf.retSTy mv qr → Qmr mv m' → Q qr km)
    (hA : ∀ m', Amr m' → X mrSpecAbortSym [] () km) :
    qfn = compileParsedFn [] pf ∧
      LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body qArgs km Q X := by
  have hfnEq : pf.fn = fn := (parseFn_props hparse).1
  exact compileFunc_sound hparse hcomp hpure.1 hArgsRel
    (memRel_empty_basic km)
    (regFuncWp_of_funcWp hparse hpure hArgsRel (hfnEq.symm ▸ hFuncWp))
    (fun mv _ qr hv _ ⟨m', hq⟩ => hQ mv m' qr hv hq)
    (fun _ _ ⟨m', ha⟩ => hA m' ha)

end

end LeanQbe.T.Frontend.MiniRustSpec
