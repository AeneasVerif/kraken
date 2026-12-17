/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.Rodata
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers & DOIT Closure (`Proofs.Ssl.Tls13M7Adapters.Basic`)

Certifies (`<= std3`, `0` `public section`, `framecalc.check true`):
- 1-to-1 signature lockstep (`specs_sigs`), duplicate-free spec table (`specs_nodup`), and
  `noExit` (`specs_noExit`) for all `8` M7 link adapters in `Src.Ssl.Tls13M7Adapters`.
- Whole-module DOIT constant-time safety (`bssl_m7_adapters_doit`: all `8/8` adapters satisfy
  `fnIsDoitSafe = true`).
- `SpecMono` monotonicity & lifting lemmas (`specMono_mono`, `specMono_of_spec`).
- Shared FrameCalc helper `withZeroOutLen_step` for `if (out_len != nullptr) *out_len = 0ULL;`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13M7Adapters
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13M7Adapters
open scoped LeanQbe.T.FC

/-! ## 1. Table Lockstep & Whole-Module DOIT Safety (`8/8` Functions) -/

/-- Exact function count of `Src.Ssl.Tls13M7Adapters`. -/
public theorem bssl_m7_adapters_fn_count : bssl_m7_adapters_fns.length = 8 := rfl

/-- 1-to-1 signature lockstep between `Spec.Ssl.Tls13M7Adapters.specs` and
`bssl_m7_adapters_fns` (`8` functions). -/
public theorem specs_sigs (ro : RoState) :
    (specs ro).map SpecEntry.sig = bssl_m7_adapters_fns.map Fn.sig := rfl

/-- Duplicate-free symbol names in `Spec.Ssl.Tls13M7Adapters.specs`. -/
public theorem specs_nodup (ro : RoState) :
    ((specs ro).map SpecEntry.name).Nodup := by
  dsimp only [specs, List.map, SpecEntry.name]; decide

/-- Every entry in `Spec.Ssl.Tls13M7Adapters.specs` has `noExit = true`. -/
public theorem specs_noExit (ro : RoState) :
    (specs ro).all SpecEntry.noExit = true := rfl

/-- Whole-module DOIT constant-time safety for all `8/8` M7 link adapters. -/
public theorem bssl_m7_adapters_doit :
    bssl_m7_adapters_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- Pointwise DOIT safety for every `fn ∈ bssl_m7_adapters_fns`. -/
public theorem bssl_m7_adapters_fns_doit :
    ∀ fn ∈ bssl_m7_adapters_fns, fnIsDoitSafe fn = true :=
  List.all_eq_true.mp bssl_m7_adapters_doit

/-! ## 2. `SpecMono` Combinators & FrameCalc Helpers -/

/-- `SpecMono S` is unconditionally monotone in `(Q, X)`. -/
public theorem specMono_mono {as bs : List Ty} (S : Spec as bs) : (SpecMono S).Mono := by
  rintro a m Q Q' X X' hQ hX ⟨Q0, X0, hQ0, hX0, hS⟩
  exact ⟨Q0, X0, fun r m' h => hQ r m' (hQ0 r m' h),
    fun f cs ys m' h => hX f cs ys m' (hX0 f cs ys m' h), hS⟩

/-- Embedding `S` into `SpecMono S`. -/
public theorem specMono_of_spec {as bs : List Ty} {S : Spec as bs} {a : Tup Val as}
    {m : Mem 64} {Q : Post bs} {X : XPost} (h : S a m Q X) :
    SpecMono S a m Q X :=
  ⟨Q, X, fun _ _ hq => hq, fun _ _ _ _ hx => hx, h⟩

/-- Lift any `wpRoInd` proof for `S` to `SpecMono S`. -/
public theorem wpRoInd_of_specMono {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs : List Ty} {body : Func as bs} {S : Spec as bs}
    (hwp : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ body xs m Q X) :
    ∀ xs m Q X, SpecMono S xs m Q X → Func.wpRoInd ro Γ Ψ body xs m Q X := by
  rintro xs m Q X ⟨Q0, X0, hQ0, hX0, hS⟩
  exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) hQ0 hX0 (body Val Cont xs) m (hwp xs m Q0 X0 hS)

/-- Reusable stepping helper for `if (outLenPtr != nullptr) *outLenPtr = 0ULL;` in `wpRoInd`. -/
public theorem withZeroOutLen_store_branch {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {outLenPtr : BitVec 64} {m : Mem 64}
    {K : Mem 64 → Prop} {J : Cont []}
    (hpre : withZeroOutLen outLenPtr m K)
    (hJ : ∀ m1, K m1 → J () m1) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
               args := (Arg.var outLenPtr, Arg.imm 0#64, ()) } fun c =>
        .jnz (Arg.var c.fst)
          (.store (t := i64) (Arg.imm 0#64) (Arg.var outLenPtr) (.jump J ()))
          (.jump J ())) m := by
  dsimp only [withZeroOutLen] at hpre
  by_cases h0 : outLenPtr = 0#64
  · rw [ite_eq_left h0] at hpre; subst h0
    sym => fsteps
  · rw [ite_eq_right h0] at hpre
    obtain ⟨R_l, hreg, hK⟩ := hpre
    sym =>
      fsteps; ftactic =>
        rename_i m1 hm1
        framecalc using hm1

#assert_std3 bssl_m7_adapters_fn_count
#assert_std3 specs_sigs
#assert_std3 specs_nodup
#assert_std3 specs_noExit
#assert_std3 bssl_m7_adapters_doit
#assert_std3 bssl_m7_adapters_fns_doit
#assert_std3 specMono_mono
#assert_std3 specMono_of_spec
#assert_std3 wpRoInd_of_specMono
#assert_std3 withZeroOutLen_store_branch

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13M7Adapters
