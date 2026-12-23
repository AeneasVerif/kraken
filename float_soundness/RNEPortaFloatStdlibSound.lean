/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloatStdlib
public import X86Float.Env
public import AArch64Float.EnvOps
public import IEEEFloat.C.Basic
public import ArchFloatHardwareEquiv.RV64GC
import RNEPortaFloatStdlibEquiv
import Kraken.Float.RNEPortaFloatLattice
import RNEPortaFloatHardwareSound
import ArchFloatHardwareEquiv.X64
import ArchFloatHardwareEquiv.AArch64
import IEEEFloat.Core.ToInt
import IEEEFloat.Core.Compare

/-!
# RNEPortaFloatStdlibSound: Direct `RNEPortaFloatStdlib` → `hardware-float` Soundness

Direct end-to-end soundness theorems connecting `RNEPortaFloatStdlib` (zero-dependency
`Init.Data.Float.Model` spec) directly to `hardware-float`:
1. Generic `IEEEFloat.Spec` deterministic ops (`neg`, `abs`, `copysign`, `cmp`, `ofInt`)
2. x86-64 `X86Float.EnvOps` (arbitrary MXCSR `env` on `.ok`) and masked `X86Float.x86Policy`
3. AArch64 `AArch64Float.Spec` (arbitrary `env.dn`) and `AArch64Float.EnvOps` (`.ok`)
4. RISC-V RV64GC `IEEEFloat.Spec RV64GC.rv64gcPolicy`

Every theorem uses the zero-cost definitional carrier `ofIEEE a : RNEPortaFloatStdlib.Bits f.toCore`
(`f.toCore.numBits = f.width` by `rfl`), exact equalities for deterministic operations, and zero
unnecessary width side-conditions.
-/

namespace RNEPortaFloatStdlibSound

@[expose] public section
/-- Zero-cost wrapper from `IEEEFloat.Bits f` to `RNEPortaFloatStdlib.Bits f.toCore` (`rfl` bit
width). -/
abbrev ofIEEE {f : IEEEFloat.Format} [f.IsWF] (a : IEEEFloat.Bits f) :
    RNEPortaFloatStdlib.Bits f.toCore := ⟨a⟩
end

public section

open IEEEFloat ArchFloatHardwareEquiv RNEPortaFloatLattice RNEPortaFloatStdlibEquiv

local notation "SBits" => RNEPortaFloatStdlib.Bits

private theorem wf_hm (f : IEEEFloat.Format) [hf : f.IsWF] :
    2 ≤ f.toCore.mantissaBitsWithoutImplicit := by
  have := hf.wf.2; simp [IEEEFloat.Format.toCore, IEEEFloat.Format.fracBits]; omega

/-! ## Section 1: Generic `IEEEFloat.Spec` Deterministic Operations -/

section GenericDeterministic
variable {f : IEEEFloat.Format} [hf : f.IsWF]

theorem neg_eq (a : IEEEFloat.Bits f) :
    (RNEPortaFloatStdlib.neg (ofIEEE a)).raw = IEEEFloat.Spec.neg f a :=
  congrArg NondetFloatCore.Bits.raw ((RNEPortaFloatStdlibEquiv.neg_eq (ofIEEE a)).trans
      (Soundness.Bridge.neg_toCore a))

theorem abs_eq (a : IEEEFloat.Bits f) :
    (RNEPortaFloatStdlib.abs (ofIEEE a)).raw = IEEEFloat.Spec.abs f a :=
  congrArg NondetFloatCore.Bits.raw ((RNEPortaFloatStdlibEquiv.abs_eq (ofIEEE a)).trans
      (Soundness.Bridge.abs_toCore a))

theorem copysign_eq (x y : IEEEFloat.Bits f) :
    (RNEPortaFloatStdlib.copysign (ofIEEE x) (ofIEEE y)).raw = IEEEFloat.C.copysign x y :=
  congrArg NondetFloatCore.Bits.raw ((RNEPortaFloatStdlibEquiv.copysign_eq (ofIEEE x) (ofIEEE
      y)).trans (X64.copysign_eq x y))

theorem compare_eq (a b : IEEEFloat.Bits f) :
    RNEPortaFloatStdlib.compare (ofIEEE a) (ofIEEE b) = (IEEEFloat.Spec.cmp f a b).toOrdering :=
  (IEEEFloat.Core.compare_eq (f := f) a b).symm

theorem ofInt_eq (P : IEEEFloat.Policy) (hP : P.flushOutput f = none) (n : Int) :
    (RNEPortaFloatStdlib.ofInt (f := f.toCore) n).raw = (IEEEFloat.Spec.ofInt P f .nearestEven
        n).1 :=
  (IEEEFloat.Core.ofInt_eq hP n).symm

end GenericDeterministic

/-! ## Section 2: x86-64 (`X86Float.EnvOps` & Masked `X86Float.x86Policy`) -/

section X86
variable {f : IEEEFloat.Format} [hf : f.IsWF]

/-! ### 2.1 `X86Float.EnvOps` (Arbitrary MXCSR `env` on Non-Faulting `.ok` Outcomes) -/

theorem x86_envOps_add_sound (env : X86Float.Env) (hrc : env.rc = .nearest)
    (hdaz : env.daz = false) (hftz : env.ftz = false) (a b : IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.add f env a b = .ok r fl)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.add (ofIEEE a) (ofIEEE b) Q) : Q (ofIEEE
        r) :=
  rnePorta_x86_envOps_add_sound env hrc hdaz hftz a b hok (fun x => Q ⟨x.raw⟩)
    ((add_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem x86_envOps_sub_sound (env : X86Float.Env) (hrc : env.rc = .nearest)
    (hdaz : env.daz = false) (hftz : env.ftz = false) (a b : IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.sub f env a b = .ok r fl)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.sub (ofIEEE a) (ofIEEE b) Q) : Q (ofIEEE
        r) :=
  rnePorta_x86_envOps_sub_sound env hrc hdaz hftz a b hok (fun x => Q ⟨x.raw⟩)
    ((sub_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem x86_envOps_mul_sound (env : X86Float.Env) (hrc : env.rc = .nearest)
    (hdaz : env.daz = false) (hftz : env.ftz = false) (a b : IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.mul f env a b = .ok r fl)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.mul (ofIEEE a) (ofIEEE b) Q) : Q (ofIEEE
        r) :=
  rnePorta_x86_envOps_mul_sound env hrc hdaz hftz a b hok (fun x => Q ⟨x.raw⟩)
    ((mul_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem x86_envOps_div_sound (env : X86Float.Env) (hrc : env.rc = .nearest)
    (hdaz : env.daz = false) (hftz : env.ftz = false) (a b : IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.div f env a b = .ok r fl)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.div (ofIEEE a) (ofIEEE b) Q) : Q (ofIEEE
        r) :=
  rnePorta_x86_envOps_div_sound env hrc hdaz hftz a b hok (fun x => Q ⟨x.raw⟩)
    ((div_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem x86_envOps_sqrt_sound (env : X86Float.Env) (hrc : env.rc = .nearest)
    (hdaz : env.daz = false) (hftz : env.ftz = false) (a : IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.sqrt f env a = .ok r fl)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.sqrt (ofIEEE a) Q) : Q (ofIEEE r) :=
  rnePorta_x86_envOps_sqrt_sound env hrc hdaz hftz a hok (fun x => Q ⟨x.raw⟩)
    ((sqrt_iff (ofIEEE a) Q (wf_hm f)).mp h)

theorem x86_envOps_fma_sound (env : X86Float.Env) (hrc : env.rc = .nearest)
    (hdaz : env.daz = false) (hftz : env.ftz = false) (x y z : IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.fma f env x y z = .ok r fl)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.fma (ofIEEE x) (ofIEEE y) (ofIEEE z) Q) :
        Q (ofIEEE r) :=
  rnePorta_x86_envOps_fma_sound env hrc hdaz hftz x y z hok (fun x => Q ⟨x.raw⟩)
    ((fma_iff (ofIEEE x) (ofIEEE y) (ofIEEE z) Q (wf_hm f)).mp h)

theorem x86_envOps_min_sound (env : X86Float.Env) (hdaz : env.daz = false) (a b : IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.min f env a b = .ok r fl)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.min (ofIEEE a) (ofIEEE b) Q) : Q (ofIEEE
        r) :=
  rnePorta_x86_envOps_min_sound env hdaz a b hok (fun x => Q ⟨x.raw⟩)
    ((min_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem x86_envOps_max_sound (env : X86Float.Env) (hdaz : env.daz = false) (a b : IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.max f env a b = .ok r fl)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.max (ofIEEE a) (ofIEEE b) Q) : Q (ofIEEE
        r) :=
  rnePorta_x86_envOps_max_sound env hdaz a b hok (fun x => Q ⟨x.raw⟩)
    ((max_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem x86_envOps_convert_sound {src dst : IEEEFloat.Format} [src.IsWF] [dst.IsWF]
    (env : X86Float.Env) (hrc : env.rc = .nearest) (hdaz : env.daz = false) (hftz : env.ftz = false)
    (a : IEEEFloat.Bits src) {r : IEEEFloat.Bits dst} {fl : IEEEFloat.Flags}
    (hok : X86Float.EnvOps.convert src dst env a = .ok r fl)
    (Q : SBits dst.toCore → Prop) (h : RNEPortaFloatStdlib.convert (ofIEEE a) Q) : Q (ofIEEE r) :=
  rnePorta_x86_envOps_convert_sound env hrc hdaz hftz a hok (fun x => Q ⟨x.raw⟩)
    ((convert_iff (ofIEEE a) Q (wf_hm src) (wf_hm dst)).mp h)

theorem x86_envOps_ofInt_eq (env : X86Float.Env) (hrc : env.rc = .nearest) (hftz : env.ftz = false)
    (n : Int) {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags}
    (hok : X86Float.EnvOps.ofInt f env n = .ok r fl) :
    r = (RNEPortaFloatStdlib.ofInt (f := f.toCore) n).raw :=
  congrArg RNEPortaFloatStdlib.Bits.raw
    (rnePorta_x86_envOps_ofInt_sound env hrc hftz n hok
      (fun x => (⟨x.raw⟩ : SBits f.toCore) = RNEPortaFloatStdlib.ofInt n)
      ((ofInt_iff n (· = RNEPortaFloatStdlib.ofInt n) (wf_hm f)).mp rfl))

theorem x86_envOps_ucomi_eq (env : X86Float.Env) (hdaz : env.daz = false) (a b : IEEEFloat.Bits f)
    {c : IEEEFloat.Spec.Cmp} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.ucomi f env a b = .ok c
        fl) :
    c.toOrdering = RNEPortaFloatStdlib.compare (ofIEEE a) (ofIEEE b) := by
  have h1 := (X64.x64Param_compare_ucomi_iff env a b hok
    (· = RNEPortaFloat.compare (Soundness.Bridge.ofIEEE a) (Soundness.Bridge.ofIEEE b))).mp
    (rnePorta_imp_x64Param_compare _ hdaz _ _ _ rfl)
  exact h1.trans (RNEPortaFloatStdlibEquiv.compare_eq (ofIEEE a) (ofIEEE b) (wf_hm f)).symm

theorem x86_envOps_comi_eq (env : X86Float.Env) (hdaz : env.daz = false) (a b : IEEEFloat.Bits f)
    {c : IEEEFloat.Spec.Cmp} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.comi f env a b = .ok c
        fl) :
    c.toOrdering = RNEPortaFloatStdlib.compare (ofIEEE a) (ofIEEE b) := by
  have h1 := (X64.x64Param_compare_comi_iff env a b hok
    (· = RNEPortaFloat.compare (Soundness.Bridge.ofIEEE a) (Soundness.Bridge.ofIEEE b))).mp
    (rnePorta_imp_x64Param_compare _ hdaz _ _ _ rfl)
  exact h1.trans (RNEPortaFloatStdlibEquiv.compare_eq (ofIEEE a) (ofIEEE b) (wf_hm f)).symm

theorem x86_envOps_cvtt_sound (env : X86Float.Env) (hdaz : env.daz = false) (w : Nat)
    (a : IEEEFloat.Bits f) {r : BitVec w} {fl : IEEEFloat.Flags}
    (hok : X86Float.EnvOps.cvtt f env w a = .ok r fl) (Q : BitVec w → Prop)
    (h : RNEPortaFloatStdlib.toIntTrunc true w (ofIEEE a) Q) : Q r :=
  rnePorta_x86_envOps_cvtt_sound env hdaz w a hok Q ((toIntTrunc_iff true w (ofIEEE a) Q (wf_hm
      f)).mp h)

theorem x86_envOps_cvtt_eq_of_some (env : X86Float.Env) (hdaz : env.daz = false) (w : Nat)
    (a : IEEEFloat.Bits f) {r v : BitVec w} {fl : IEEEFloat.Flags}
    (hok : X86Float.EnvOps.cvtt f env w a = .ok r fl)
    (hv : RNEPortaFloatStdlib.toIntTrunc? true w (ofIEEE a) = some v) : r = v :=
  x86_envOps_cvtt_sound env hdaz w a hok (· = v) (by simp [RNEPortaFloatStdlib.toIntTrunc, hv])

/-! ### 2.2 Unconditional Masked `X86Float.x86Policy` (Default `MXCSR = 0x1F80`, No `.ok`
Hypothesis) -/

theorem x86_policy_add_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.add (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.add X86Float.x86Policy f .nearestEven a b).1) :=
  (X64.x64Default_add_iff a b (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_add _ _ _ ((add_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h))

theorem x86_policy_sub_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.sub (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.sub X86Float.x86Policy f .nearestEven a b).1) :=
  (X64.x64Default_sub_iff a b (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_sub _ _ _ ((sub_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h))

theorem x86_policy_mul_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.mul (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.mul X86Float.x86Policy f .nearestEven a b).1) :=
  (X64.x64Default_mul_iff a b (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_mul _ _ _ ((mul_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h))

theorem x86_policy_div_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.div (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.div X86Float.x86Policy f .nearestEven a b).1) :=
  (X64.x64Default_div_iff a b (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_div _ _ _ ((div_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h))

theorem x86_policy_sqrt_sound (a : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.sqrt (ofIEEE a) Q) :
    Q (ofIEEE (IEEEFloat.Spec.sqrt X86Float.x86Policy f .nearestEven a).1) :=
  (X64.x64Default_sqrt_iff a (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_sqrt _ _ ((sqrt_iff (ofIEEE a) Q (wf_hm f)).mp h))

theorem x86_policy_fma_sound (x y z : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.fma (ofIEEE x) (ofIEEE y) (ofIEEE z) Q) :
    Q (ofIEEE (IEEEFloat.Spec.fma X86Float.x86Policy f .nearestEven x y z).1) :=
  (X64.x64Default_fma_iff x y z (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_fma _ _ _ _ ((fma_iff (ofIEEE x) (ofIEEE y) (ofIEEE z) Q (wf_hm f)).mp
        h))

theorem x86_policy_min_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.min (ofIEEE a) (ofIEEE b) Q) : Q (ofIEEE (X86Float.SSE.min f a b).1) :=
  (X64.x64Default_min_iff a b (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_min _ _ _ ((min_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h))

theorem x86_policy_max_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.max (ofIEEE a) (ofIEEE b) Q) : Q (ofIEEE (X86Float.SSE.max f a b).1) :=
  (X64.x64Default_max_iff a b (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_max _ _ _ ((max_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h))

theorem x86_policy_convert_sound {src dst : IEEEFloat.Format} [src.IsWF] [dst.IsWF]
    (a : IEEEFloat.Bits src) (Q : SBits dst.toCore →
        Prop) (h : RNEPortaFloatStdlib.convert (ofIEEE a) Q) :
    Q (ofIEEE (IEEEFloat.Spec.convert X86Float.x86Policy .nearestEven src dst a).1) :=
  (X64.x64Default_convert_iff a (fun x => Q ⟨x.raw⟩)).mp
    (rnePorta_imp_x64Default_convert _ _ ((convert_iff (ofIEEE a) Q (wf_hm src) (wf_hm dst)).mp h))

theorem x86_policy_ofInt_eq (n : Int) :
    (IEEEFloat.Spec.ofInt X86Float.x86Policy f .nearestEven n).1 =
      (RNEPortaFloatStdlib.ofInt (f := f.toCore) n).raw :=
  (ofInt_eq X86Float.x86Policy rfl n).symm

theorem x86_policy_toInt_sound (w : Nat) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
    (h : RNEPortaFloatStdlib.toInt true w (ofIEEE a) Q) :
    Q (IEEEFloat.Spec.toInt X86Float.x86Policy f .nearestEven true w a).1 :=
  (X64.x64Default_toInt_iff w a Q).mp
    (rnePorta_imp_x64Default_toInt w _ Q ((toInt_iff true w (ofIEEE a) Q (wf_hm f)).mp h))

theorem x86_policy_toIntTrunc_sound (w : Nat) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
    (h : RNEPortaFloatStdlib.toIntTrunc true w (ofIEEE a) Q) :
    Q (IEEEFloat.Spec.toInt X86Float.x86Policy f .towardZero true w a).1 :=
  (X64.x64Default_toIntTrunc_iff w a Q).mp
    (rnePorta_imp_x64Default_toIntTrunc w _ Q ((toIntTrunc_iff true w (ofIEEE a) Q (wf_hm f)).mp h))

end X86

/-! ## Section 3: AArch64 (`AArch64Float.Spec` & Non-Trapping `AArch64Float.EnvOps`, Arbitrary
`env.dn`) -/

section AArch64
variable {f : IEEEFloat.Format} [hf : f.IsWF]

theorem aarch64_fneg_eq (a : IEEEFloat.Bits f) :
    (RNEPortaFloatStdlib.neg (ofIEEE a)).raw = AArch64Float.Spec.fneg f a := neg_eq a

theorem aarch64_fabs_eq (a : IEEEFloat.Bits f) :
    (RNEPortaFloatStdlib.abs (ofIEEE a)).raw = AArch64Float.Spec.fabs f a := abs_eq a

theorem aarch64_fadd_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a b : IEEEFloat.Bits f)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.add (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fadd f env a b).1) :=
  rnePorta_aarch64_spec_fadd_sound env hrm hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((add_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fsub_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a b : IEEEFloat.Bits f)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.sub (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fsub f env a b).1) :=
  rnePorta_aarch64_spec_fsub_sound env hrm hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((sub_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fmul_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a b : IEEEFloat.Bits f)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.mul (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fmul f env a b).1) :=
  rnePorta_aarch64_spec_fmul_sound env hrm hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((mul_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fnmul_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a b : IEEEFloat.Bits f)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.nmul (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fnmul f env a b).1) :=
  rnePorta_aarch64_spec_fnmul_sound env hrm hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((nmul_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fdiv_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a b : IEEEFloat.Bits f)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.div (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fdiv f env a b).1) :=
  rnePorta_aarch64_spec_fdiv_sound env hrm hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((div_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fsqrt_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a : IEEEFloat.Bits f)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.sqrt (ofIEEE a) Q) :
    Q (ofIEEE (AArch64Float.Spec.fsqrt f env a).1) :=
  rnePorta_aarch64_spec_fsqrt_sound env hrm hfz hfz16 a (fun x => Q ⟨x.raw⟩)
    ((sqrt_iff (ofIEEE a) Q (wf_hm f)).mp h)

theorem aarch64_fmadd_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (x y z : IEEEFloat.Bits f)
    (Q : SBits f.toCore → Prop) (h : RNEPortaFloatStdlib.fma (ofIEEE x) (ofIEEE y) (ofIEEE z) Q) :
    Q (ofIEEE (AArch64Float.Spec.fmadd f env x y z).1) :=
  rnePorta_aarch64_spec_fmadd_sound env hrm hfz hfz16 x y z (fun x => Q ⟨x.raw⟩)
    ((fma_iff (ofIEEE x) (ofIEEE y) (ofIEEE z) Q (wf_hm f)).mp h)

theorem aarch64_fmin_sound (env : AArch64Float.Env) (hfz : env.fz = false) (hfz16 : env.fz16 =
    false)
    (a b : IEEEFloat.Bits f) (Q : SBits f.toCore →
        Prop) (h : RNEPortaFloatStdlib.min (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fmin f env a b).1) :=
  rnePorta_aarch64_spec_fmin_sound env hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((min_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fmax_sound (env : AArch64Float.Env) (hfz : env.fz = false) (hfz16 : env.fz16 =
    false)
    (a b : IEEEFloat.Bits f) (Q : SBits f.toCore →
        Prop) (h : RNEPortaFloatStdlib.max (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fmax f env a b).1) :=
  rnePorta_aarch64_spec_fmax_sound env hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((max_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fminnm_sound (env : AArch64Float.Env) (hfz : env.fz = false) (hfz16 : env.fz16 =
    false)
    (a b : IEEEFloat.Bits f) (Q : SBits f.toCore →
        Prop) (h : RNEPortaFloatStdlib.min (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fminnm f env a b).1) :=
  rnePorta_aarch64_spec_fminnm_sound env hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((min_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fmaxnm_sound (env : AArch64Float.Env) (hfz : env.fz = false) (hfz16 : env.fz16 =
    false)
    (a b : IEEEFloat.Bits f) (Q : SBits f.toCore →
        Prop) (h : RNEPortaFloatStdlib.max (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (AArch64Float.Spec.fmaxnm f env a b).1) :=
  rnePorta_aarch64_spec_fmaxnm_sound env hfz hfz16 a b (fun x => Q ⟨x.raw⟩)
    ((max_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem aarch64_fcmp_eq (env : AArch64Float.Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false)
    (a b : IEEEFloat.Bits f) :
    (AArch64Float.Spec.fcmp f env a b).1 =
      match RNEPortaFloatStdlib.compare (ofIEEE a) (ofIEEE b) with
      | some .lt => 0b1000 | some .eq => 0b0110 | some .gt => 0b0010 | none => 0b0011 := by
  have hfl : (AArch64Float.aarch64Policy env).flushInput f = none := by
    simp [AArch64Float.aarch64Policy, AArch64Float.basePolicy, AArch64Float.flushInput, hfz, hfz16]
  rw [compare_eq]
  simp only [AArch64Float.Spec.fcmp, AArch64Float.Spec.fpCompare, IEEEFloat.Spec.compare,
    IEEEFloat.Policy.unpack2, hfl]
  cases IEEEFloat.Spec.cmp f a b <;> rfl

theorem aarch64_fcmpe_eq (env : AArch64Float.Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false)
    (a b : IEEEFloat.Bits f) :
    (AArch64Float.Spec.fcmpe f env a b).1 =
      match RNEPortaFloatStdlib.compare (ofIEEE a) (ofIEEE b) with
      | some .lt => 0b1000 | some .eq => 0b0110 | some .gt => 0b0010 | none => 0b0011 := by
  have hfl : (AArch64Float.aarch64Policy env).flushInput f = none := by
    simp [AArch64Float.aarch64Policy, AArch64Float.basePolicy, AArch64Float.flushInput, hfz, hfz16]
  rw [compare_eq]
  simp only [AArch64Float.Spec.fcmpe, AArch64Float.Spec.fpCompare, IEEEFloat.Spec.compare,
    IEEEFloat.Policy.unpack2, hfl]
  cases IEEEFloat.Spec.cmp f a b <;> rfl

theorem aarch64_fcvt_sound {src dst : IEEEFloat.Format} [src.IsWF] [dst.IsWF]
    (env : AArch64Float.Env) (hrm : env.rmode = .rn) (hfz : env.fz = false) (hahp : env.ahp = false)
    (a : IEEEFloat.Bits src) (Q : SBits dst.toCore →
        Prop) (h : RNEPortaFloatStdlib.convert (ofIEEE a) Q) :
    Q (ofIEEE (AArch64Float.Spec.fcvt env src dst a).1) :=
  rnePorta_aarch64_spec_fcvt_sound env hrm hfz hahp a (fun x => Q ⟨x.raw⟩)
    ((convert_iff (ofIEEE a) Q (wf_hm src) (wf_hm dst)).mp h)

theorem aarch64_bfcvt_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn) (hfz : env.fz = false)
    (a : IEEEFloat.Bits .binary32) (Q : SBits IEEEFloat.Format.bfloat16.toCore → Prop)
    (h : RNEPortaFloatStdlib.convert (ofIEEE a) Q) :
    Q (ofIEEE (AArch64Float.Spec.bfcvt env a).1) :=
  rnePorta_aarch64_spec_bfcvt_sound env hrm hfz a (fun x => Q ⟨x.raw⟩)
    ((convert_iff (ofIEEE a) Q (wf_hm .binary32) (wf_hm .bfloat16)).mp h)

theorem aarch64_scvtf_eq {w : Nat} (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (x : BitVec w) :
    (AArch64Float.Spec.scvtf f env x).1 = (RNEPortaFloatStdlib.ofInt (f := f.toCore) x.toInt).raw :=
  congrArg RNEPortaFloatStdlib.Bits.raw
    (rnePorta_aarch64_spec_scvtf_sound env hrm hfz hfz16 x
      (fun y => (⟨y.raw⟩ : SBits f.toCore) = RNEPortaFloatStdlib.ofInt x.toInt)
      ((ofInt_iff x.toInt (· = RNEPortaFloatStdlib.ofInt x.toInt) (wf_hm f)).mp rfl))

theorem aarch64_ucvtf_eq {w : Nat} (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (hfz16 : env.fz16 = false) (x : BitVec w) :
    (AArch64Float.Spec.ucvtf f env x).1 = (RNEPortaFloatStdlib.ofInt (f := f.toCore) x.toNat).raw :=
  congrArg RNEPortaFloatStdlib.Bits.raw
    (rnePorta_aarch64_spec_ucvtf_sound env hrm hfz hfz16 x
      (fun y => (⟨y.raw⟩ : SBits f.toCore) = RNEPortaFloatStdlib.ofInt x.toNat)
      ((ofInt_iff x.toNat (· = RNEPortaFloatStdlib.ofInt x.toNat) (wf_hm f)).mp rfl))

theorem aarch64_fcvtns_sound (w : Nat) (env : AArch64Float.Env) (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
    (h : RNEPortaFloatStdlib.toInt true w (ofIEEE a) Q) :
    Q (AArch64Float.Spec.fcvtns f env w a).1 :=
  rnePorta_aarch64_spec_fcvtns_sound w env hfz hfz16 a Q ((toInt_iff true w (ofIEEE a) Q (wf_hm
      f)).mp h)

theorem aarch64_fcvtnu_sound (w : Nat) (env : AArch64Float.Env) (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
    (h : RNEPortaFloatStdlib.toInt false w (ofIEEE a) Q) :
    Q (AArch64Float.Spec.fcvtnu f env w a).1 :=
  rnePorta_aarch64_spec_fcvtnu_sound w env hfz hfz16 a Q ((toInt_iff false w (ofIEEE a) Q (wf_hm
      f)).mp h)

theorem aarch64_fcvtzs_sound (w : Nat) (env : AArch64Float.Env) (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
    (h : RNEPortaFloatStdlib.toIntTrunc true w (ofIEEE a) Q) :
    Q (AArch64Float.Spec.fcvtzs f env w a).1 :=
  rnePorta_aarch64_spec_fcvtzs_sound w env hfz hfz16 a Q ((toIntTrunc_iff true w (ofIEEE a) Q
      (wf_hm f)).mp h)

theorem aarch64_fcvtzu_sound (w : Nat) (env : AArch64Float.Env) (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
    (h : RNEPortaFloatStdlib.toIntTrunc false w (ofIEEE a) Q) :
    Q (AArch64Float.Spec.fcvtzu f env w a).1 :=
  rnePorta_aarch64_spec_fcvtzu_sound w env hfz hfz16 a Q ((toIntTrunc_iff false w (ofIEEE a) Q
      (wf_hm f)).mp h)

/-- Transfer any `AArch64Float.Spec` postcondition to a non-trapping `AArch64Float.EnvOps` `.ok`
outcome. -/
theorem aarch64_envOps_ok_transfer {α : Type} {impl : AArch64Float.TrapImpl} {env :
    AArch64Float.Env}
    {flushed : Bool} {r : α × IEEEFloat.Flags} {x : α} {fl : IEEEFloat.Flags}
    (hok : AArch64Float.finish impl env flushed r = .ok x fl) {Q : α → Prop} (h : Q r.1) : Q x :=
  (AArch64.eq_of_finish_ok hok) ▸ h

end AArch64

/-! ## Section 4: RISC-V RV64GC (`IEEEFloat.Spec RV64GC.rv64gcPolicy`) -/

section RV64GC
variable {f : IEEEFloat.Format} [hf : f.IsWF]

theorem rv64gc_fadd_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.add (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.add RV64GC.rv64gcPolicy f .nearestEven a b).1) :=
  rnePorta_rv64gc_fadd_sound a b (fun x =>
      Q ⟨x.raw⟩) ((add_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem rv64gc_fsub_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.sub (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.sub RV64GC.rv64gcPolicy f .nearestEven a b).1) :=
  rnePorta_rv64gc_fsub_sound a b (fun x =>
      Q ⟨x.raw⟩) ((sub_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem rv64gc_fmul_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.mul (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.mul RV64GC.rv64gcPolicy f .nearestEven a b).1) :=
  rnePorta_rv64gc_fmul_sound a b (fun x =>
      Q ⟨x.raw⟩) ((mul_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem rv64gc_fdiv_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.div (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.div RV64GC.rv64gcPolicy f .nearestEven a b).1) :=
  rnePorta_rv64gc_fdiv_sound a b (fun x =>
      Q ⟨x.raw⟩) ((div_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem rv64gc_fsqrt_sound (a : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.sqrt (ofIEEE a) Q) :
    Q (ofIEEE (IEEEFloat.Spec.sqrt RV64GC.rv64gcPolicy f .nearestEven a).1) :=
  rnePorta_rv64gc_fsqrt_sound a (fun x => Q ⟨x.raw⟩) ((sqrt_iff (ofIEEE a) Q (wf_hm f)).mp h)

theorem rv64gc_fmadd_sound (x y z : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.fma (ofIEEE x) (ofIEEE y) (ofIEEE z) Q) :
    Q (ofIEEE (IEEEFloat.Spec.fma RV64GC.rv64gcPolicy f .nearestEven x y z).1) :=
  rnePorta_rv64gc_fmadd_sound x y z (fun x => Q ⟨x.raw⟩)
    ((fma_iff (ofIEEE x) (ofIEEE y) (ofIEEE z) Q (wf_hm f)).mp h)

theorem rv64gc_fmin_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.min (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.minimumNumber RV64GC.rv64gcPolicy f a b).1) :=
  rnePorta_rv64gc_fmin_sound a b (fun x =>
      Q ⟨x.raw⟩) ((min_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem rv64gc_fmax_sound (a b : IEEEFloat.Bits f) (Q : SBits f.toCore → Prop)
    (h : RNEPortaFloatStdlib.max (ofIEEE a) (ofIEEE b) Q) :
    Q (ofIEEE (IEEEFloat.Spec.maximumNumber RV64GC.rv64gcPolicy f a b).1) :=
  rnePorta_rv64gc_fmax_sound a b (fun x =>
      Q ⟨x.raw⟩) ((max_iff (ofIEEE a) (ofIEEE b) Q (wf_hm f)).mp h)

theorem rv64gc_fcvt_sound {src dst : IEEEFloat.Format} [src.IsWF] [dst.IsWF]
    (a : IEEEFloat.Bits src) (Q : SBits dst.toCore →
        Prop) (h : RNEPortaFloatStdlib.convert (ofIEEE a) Q) :
    Q (ofIEEE (IEEEFloat.Spec.convert RV64GC.rv64gcPolicy .nearestEven src dst a).1) :=
  rnePorta_rv64gc_fcvt_sound a (fun x =>
      Q ⟨x.raw⟩) ((convert_iff (ofIEEE a) Q (wf_hm src) (wf_hm dst)).mp h)

theorem rv64gc_ofInt_eq (n : Int) :
    (IEEEFloat.Spec.ofInt RV64GC.rv64gcPolicy f .nearestEven n).1 =
      (RNEPortaFloatStdlib.ofInt (f := f.toCore) n).raw :=
  (ofInt_eq RV64GC.rv64gcPolicy rfl n).symm

theorem rv64gc_toInt_sound (signed : Bool) (w : Nat) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
    (h : RNEPortaFloatStdlib.toInt signed w (ofIEEE a) Q) :
    Q (IEEEFloat.Spec.toInt RV64GC.rv64gcPolicy f .nearestEven signed w a).1 :=
  rnePorta_rv64gc_toInt_sound signed w a Q ((toInt_iff signed w (ofIEEE a) Q (wf_hm f)).mp h)

theorem rv64gc_toIntTrunc_sound (signed : Bool) (w : Nat) (a : IEEEFloat.Bits f) (Q : BitVec w →
    Prop)
    (h : RNEPortaFloatStdlib.toIntTrunc signed w (ofIEEE a) Q) :
    Q (IEEEFloat.Spec.toInt RV64GC.rv64gcPolicy f .towardZero signed w a).1 :=
  rnePorta_rv64gc_toIntTrunc_sound signed w a Q ((toIntTrunc_iff signed w (ofIEEE a) Q (wf_hm
      f)).mp h)

end RV64GC

end
end RNEPortaFloatStdlibSound
