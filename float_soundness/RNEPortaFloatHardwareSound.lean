/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.RNEPortaFloatLattice
public import ArchFloatHardwareEquiv.X64
public import ArchFloatHardwareEquiv.AArch64
public import ArchFloatHardwareEquiv.RV64GC

/-!
# RNEPortaFloatHardwareSound: End-to-End `hardware-float` Soundness for `RNEPortaFloat`

Connects `Kraken.Float.RNEPortaFloat` to `X86Float.EnvOps`, `AArch64Float.Spec`, and
`IEEEFloat.Spec RV64GC.rv64gcPolicy`.
-/

public section

namespace RNEPortaFloatLattice

open Float.Model
open NondetFloatCore (Bits BF16)
open ArchFloatHardwareEquiv
open Soundness.Bridge (ofIEEE)

/-! ## Section 4: End-to-End Hardware-Float Soundness Corollaries -/

section HardwareSoundness

private theorem x86_toCfg_rm {env : X86Float.Env} (hrc : env.rc = .nearest) : (X64.toCfg env).rm =
    .rne := by
  simp [X64.toCfg, X86Float.Env.mode, hrc, X86Float.RoundingControl.toMode, toMode]

private theorem a64_toCfg_rm {env : AArch64Float.Env} (hrm : env.rmode = .rn) : (AArch64.toCfg
    env).rm = .rne := by
  simp [AArch64.toCfg, AArch64Float.Env.mode, hrm, AArch64Float.RMode.toMode, toMode]

/-! ### 4.1 x86-64 `X86Float.EnvOps` Soundness -/

local syntax "x86_bin_sound" ("[" ident,+ ":" bracketedBinder* "|" term:max* "]")* : command
local macro_rules
  | `(x86_bin_sound $[[$ops,* : $bs* | $args*]]*) => do
    let mut cmds := #[]; let env := Lean.mkIdent `env
    for h : i in [:ops.size] do
      for op in ops[i].getElems do
        let id := op.getId.eraseMacroScopes
        let n := Lean.mkIdent <| .mkSimple s!"rnePorta_x86_envOps_{id}_sound"
        let eOp := Lean.mkIdent (`X86Float.EnvOps ++ id); let rOp :=
            Lean.mkIdent (`RNEPortaFloat ++ id)
        let iff := Lean.mkIdent (`ArchFloatHardwareEquiv.X64 ++ .mkSimple s!"x64Param_{id}_iff")
        let imp := Lean.mkIdent <| .mkSimple s!"rnePorta_imp_x64Param_{id}"
        cmds := cmds.push <| ← `(theorem $n {f : IEEEFloat.Format} [f.IsWF] ($env : X86Float.Env)
            $(bs[i]!):bracketedBinder*
            (a b : IEEEFloat.Bits f) {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags}
            (hok : $eOp f $env a b = .ok r fl) (Q : Bits f.toCore →
                Prop) (h : $rOp (ofIEEE a) (ofIEEE b) Q) :
            Q (ofIEEE r) := ($iff $env a b hok Q).mp ($imp _ $(args[i]!)* _ _ Q h))
    return Lean.mkNullNode cmds

x86_bin_sound
  [add, sub, mul, div : (hrc : env.rc = .nearest) (hdaz : env.daz = false) (hftz : env.ftz =
      false) | (x86_toCfg_rm hrc) hdaz hftz]
  [min, max : (hdaz : env.daz = false) | hdaz]

theorem rnePorta_x86_envOps_sqrt_sound {f : IEEEFloat.Format} [f.IsWF] (env : X86Float.Env)
    (hrc : env.rc = .nearest) (hdaz : env.daz = false) (hftz : env.ftz = false) (a : IEEEFloat.Bits
        f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.sqrt f env a = .ok r fl)
    (Q : Bits f.toCore → Prop) (h : RNEPortaFloat.sqrt (ofIEEE a) Q) : Q (ofIEEE r) :=
  (X64.x64Param_sqrt_iff env a hok Q).mp (rnePorta_imp_x64Param_sqrt _ (x86_toCfg_rm hrc) hdaz hftz
      _ Q h)

theorem rnePorta_x86_envOps_fma_sound {f : IEEEFloat.Format} [f.IsWF] (env : X86Float.Env)
    (hrc : env.rc = .nearest) (hdaz : env.daz = false) (hftz : env.ftz = false) (x y z :
        IEEEFloat.Bits f)
    {r : IEEEFloat.Bits f} {fl : IEEEFloat.Flags} (hok : X86Float.EnvOps.fma f env x y z = .ok r fl)
    (Q : Bits f.toCore → Prop) (h : RNEPortaFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z) Q) : Q
        (ofIEEE r) :=
  (X64.x64Param_fma_iff env x y z hok Q).mp (rnePorta_imp_x64Param_fma _ (x86_toCfg_rm hrc) hdaz
      hftz _ _ _ Q h)

theorem rnePorta_x86_envOps_convert_sound {src dst : IEEEFloat.Format} [src.IsWF] [dst.IsWF]
    (env : X86Float.Env) (hrc : env.rc = .nearest) (hdaz : env.daz = false) (hftz : env.ftz = false)
    (a : IEEEFloat.Bits src) {r : IEEEFloat.Bits dst} {fl : IEEEFloat.Flags}
    (hok : X86Float.EnvOps.convert src dst env a = .ok r fl) (Q : Bits dst.toCore → Prop)
    (h : RNEPortaFloat.convert (ofIEEE a) Q) : Q (ofIEEE r) :=
  (X64.x64Param_convert_iff env a hok Q).mp (rnePorta_imp_x64Param_convert _ (x86_toCfg_rm hrc)
      hdaz hftz _ Q h)

theorem rnePorta_x86_envOps_ofInt_sound {f : IEEEFloat.Format} [f.IsWF] (env : X86Float.Env)
    (hrc : env.rc = .nearest) (hftz : env.ftz = false) (n : Int) {r : IEEEFloat.Bits f} {fl :
        IEEEFloat.Flags}
    (hok : X86Float.EnvOps.ofInt f env n = .ok r fl) (Q : Bits f.toCore →
        Prop) (h : RNEPortaFloat.ofInt n Q) :
    Q (ofIEEE r) :=
  (X64.x64Param_ofInt_iff env n hok Q).mp (rnePorta_imp_x64Param_ofInt _ (x86_toCfg_rm hrc) hftz n
      Q h)

theorem rnePorta_x86_envOps_toInt_sound {f : IEEEFloat.Format} [f.IsWF] (env : X86Float.Env)
    (hrc : env.rc = .nearest) (hdaz : env.daz = false) (w : Nat) (a : IEEEFloat.Bits f) (Q : BitVec
        w → Prop)
    (h : RNEPortaFloat.toInt true w (ofIEEE a) Q) :
    Q (IEEEFloat.Spec.toInt X86Float.x86Policy f .nearestEven true w a).1 := by
  have h1 := (X64.x64Param_toInt_iff env w a Q).mp (rnePorta_imp_x64Param_toInt _ (x86_toCfg_rm
      hrc) hdaz w _ Q h)
  simpa [X86Float.Env.mode, hrc, X86Float.RoundingControl.toMode, X86Float.EnvOps.daz,
      hdaz] using h1

theorem rnePorta_x86_envOps_cvtt_sound {f : IEEEFloat.Format} [f.IsWF] (env : X86Float.Env)
    (hdaz : env.daz = false) (w : Nat) (a : IEEEFloat.Bits f) {r : BitVec w} {fl : IEEEFloat.Flags}
    (hok : X86Float.EnvOps.cvtt f env w a = .ok r fl) (Q : BitVec w → Prop)
    (h : RNEPortaFloat.toIntTrunc true w (ofIEEE a) Q) : Q r :=
  (X64.x64Param_toIntTrunc_iff env w a hok Q).mp (rnePorta_imp_x64Param_toIntTrunc _ hdaz w _ Q h)

/-! ### 4.2 AArch64 `AArch64Float.Spec` Soundness -/

local syntax "a64_bin_sound" ("[" (ident "/" ident),+ ":" bracketedBinder* "|" term:max* "]")* :
    command
local macro_rules
  | `(a64_bin_sound $[[$[$ops / $rops],* : $bs* | $args*]]*) => do
    let mut cmds := #[]; let env := Lean.mkIdent `env
    for i in [:ops.size] do
      for j in [:ops[i]!.size] do
        let id := ops[i]![j]!.getId.eraseMacroScopes; let rid := rops[i]![j]!.getId.eraseMacroScopes
        let n := Lean.mkIdent <| .mkSimple s!"rnePorta_aarch64_spec_{id}_sound"
        let sOp := Lean.mkIdent (`AArch64Float.Spec ++ id); let rOp :=
            Lean.mkIdent (`RNEPortaFloat ++ rid)
        let iff := Lean.mkIdent (`ArchFloatHardwareEquiv.AArch64 ++ .mkSimple s!"param_{id}_wp_iff")
        let imp := Lean.mkIdent <| .mkSimple s!"rnePorta_imp_aarch64Param_{id}"
        cmds := cmds.push <| ← `(theorem $n {f : IEEEFloat.Format} [f.IsWF] ($env :
            AArch64Float.Env) $(bs[i]!):bracketedBinder*
            (a b : IEEEFloat.Bits f) (Q : Bits f.toCore → Prop) (h : $rOp (ofIEEE a) (ofIEEE b) Q) :
            Q (ofIEEE ($sOp f $env a b).1) := ($iff $env a b Q).mp ($imp _ $(args[i]!)* _ _ Q h))
    return Lean.mkNullNode cmds

a64_bin_sound
  [fadd/add, fsub/sub, fmul/mul, fnmul/nmul,
      fdiv/div : (hrm : env.rmode = .rn) (hfz : env.fz = false) (hfz16 : env.fz16 =
      false) | (a64_toCfg_rm hrm) hfz hfz16]
  [fmin/min, fmax/max, fminnm/min, fmaxnm/max : (hfz : env.fz = false) (hfz16 : env.fz16 =
      false) | hfz hfz16]

private theorem toIntBy?_signed_zero {f : Format} (rnd : Rat → Int) (a : Bits f) :
    RNEPortaFloat.toIntBy? rnd true 0 a = none := by
  unfold RNEPortaFloat.toIntBy?; cases a.toRat? <;> simp [NondetFloatCore.InRange]

local macro "mk_a64_int_sound" : command => do
  let mut cmds := #[]
  for (op, rop, sgn) in #[("fcvtzs", "toIntTrunc", true), ("fcvtzu", "toIntTrunc", false),
      ("fcvtns", "toInt", true), ("fcvtnu", "toInt", false)] do
    let n := Lean.mkIdent <| .mkSimple s!"rnePorta_aarch64_spec_{op}_sound"
    let sOp := Lean.mkIdent (`AArch64Float.Spec ++ .mkSimple op)
    let rOp := Lean.mkIdent (`RNEPortaFloat ++ .mkSimple rop)
    let iff := Lean.mkIdent (`ArchFloatHardwareEquiv.AArch64 ++ .mkSimple s!"param_{op}_wp_iff")
    let imp := Lean.mkIdent <| .mkSimple s!"rnePorta_imp_aarch64Param_{op}"
    cmds := cmds.push <| ← if sgn then
      `(theorem $n {f : IEEEFloat.Format} [f.IsWF] (w : Nat) (env : AArch64Float.Env) (hfz : env.fz
          = false)
          (hfz16 : env.fz16 = false) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
          (h : $rOp true w (ofIEEE a) Q) : Q ($sOp f env w a).1 := by
        by_cases hw : w = 0
        · subst hw
          have hall : ∀ r, Q r := by
            simpa [$rOp:ident, RNEPortaFloat.toInt?, RNEPortaFloat.toIntTrunc?,
              toIntBy?_signed_zero] using h
          exact hall _
        · exact ($iff env hw a Q).mp ($imp _ hfz hfz16 w _ Q h))
    else
      `(theorem $n {f : IEEEFloat.Format} [f.IsWF] (w : Nat) (env : AArch64Float.Env) (hfz : env.fz
          = false)
          (hfz16 : env.fz16 = false) (a : IEEEFloat.Bits f) (Q : BitVec w → Prop)
          (h : $rOp false w (ofIEEE a) Q) : Q ($sOp f env w a).1 :=
              ($iff env w a Q).mp ($imp _ hfz hfz16 w _ Q h))
  return ⟨Lean.mkNullNode cmds⟩

mk_a64_int_sound

theorem rnePorta_aarch64_spec_fsqrt_sound {f : IEEEFloat.Format} [f.IsWF] (env : AArch64Float.Env)
    (hrm : env.rmode = .rn) (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a : IEEEFloat.Bits f)
    (Q : Bits f.toCore → Prop) (h : RNEPortaFloat.sqrt (ofIEEE a) Q) : Q (ofIEEE
        (AArch64Float.Spec.fsqrt f env a).1) :=
  (AArch64.param_fsqrt_wp_iff env a Q).mp (rnePorta_imp_aarch64Param_fsqrt _ (a64_toCfg_rm hrm) hfz
      hfz16 _ Q h)

theorem rnePorta_aarch64_spec_fmadd_sound {f : IEEEFloat.Format} [f.IsWF] (env : AArch64Float.Env)
    (hrm : env.rmode = .rn) (hfz : env.fz = false) (hfz16 : env.fz16 = false) (x y z :
        IEEEFloat.Bits f)
    (Q : Bits f.toCore → Prop) (h : RNEPortaFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z) Q) :
    Q (ofIEEE (AArch64Float.Spec.fmadd f env x y z).1) :=
  (AArch64.param_fmadd_wp_iff env x y z Q).mp (rnePorta_imp_aarch64Param_fmadd _ (a64_toCfg_rm hrm)
      hfz hfz16 _ _ _ Q h)

theorem rnePorta_aarch64_spec_fcvt_sound {src dst : IEEEFloat.Format} [src.IsWF] [dst.IsWF]
    (env : AArch64Float.Env) (hrm : env.rmode = .rn) (hfz : env.fz = false) (hahp : env.ahp = false)
    (a : IEEEFloat.Bits src) (Q : Bits dst.toCore → Prop) (h : RNEPortaFloat.convert (ofIEEE a) Q) :
    Q (ofIEEE (AArch64Float.Spec.fcvt env src dst a).1) :=
  (AArch64.param_fcvt_wp_iff env hahp a Q).mp (rnePorta_imp_aarch64Param_fcvt _ (a64_toCfg_rm hrm)
      hfz _ Q h)

theorem rnePorta_aarch64_spec_bfcvt_sound (env : AArch64Float.Env) (hrm : env.rmode = .rn)
    (hfz : env.fz = false) (a : IEEEFloat.Bits .binary32) (Q : BF16 →
        Prop) (h : RNEPortaFloat.convert (ofIEEE a) Q) :
    Q (ofIEEE (AArch64Float.Spec.bfcvt env a).1) :=
  (AArch64.param_bfcvt_wp_iff env a Q).mp (rnePorta_imp_aarch64Param_bfcvt _ (a64_toCfg_rm hrm) hfz
      _ Q h)

theorem rnePorta_aarch64_spec_scvtf_sound {f : IEEEFloat.Format} [f.IsWF] {w : Nat} (env :
    AArch64Float.Env)
    (hrm : env.rmode = .rn) (hfz : env.fz = false) (hfz16 : env.fz16 = false) (x : BitVec w)
    (Q : Bits f.toCore → Prop) (h : RNEPortaFloat.ofInt x.toInt Q) : Q (ofIEEE
        (AArch64Float.Spec.scvtf f env x).1) :=
  (AArch64.param_scvtf_wp_iff env x Q).mp (rnePorta_imp_aarch64Param_scvtf _ (a64_toCfg_rm hrm) hfz
      hfz16 x Q h)

theorem rnePorta_aarch64_spec_ucvtf_sound {f : IEEEFloat.Format} [f.IsWF] {w : Nat} (env :
    AArch64Float.Env)
    (hrm : env.rmode = .rn) (hfz : env.fz = false) (hfz16 : env.fz16 = false) (x : BitVec w)
    (Q : Bits f.toCore → Prop) (h : RNEPortaFloat.ofInt (x.toNat : Int) Q) :
    Q (ofIEEE (AArch64Float.Spec.ucvtf f env x).1) :=
  (AArch64.param_ucvtf_wp_iff env x Q).mp (rnePorta_imp_aarch64Param_ucvtf _ (a64_toCfg_rm hrm) hfz
      hfz16 x Q h)

/-! ### 4.3 RV64GC `IEEEFloat.Spec rv64gcPolicy` Soundness -/

local syntax "rv_bin_sound" ("[" (ident "/" ident "/" ident),+ ":" term:max* "]")* : command
local macro_rules
  | `(rv_bin_sound $[[$[$ops / $rops / $iops],* : $rms*]]*) => do
    let mut cmds := #[]
    for i in [:ops.size] do
      for j in [:ops[i]!.size] do
        let id := ops[i]![j]!.getId.eraseMacroScopes; let rid := rops[i]![j]!.getId.eraseMacroScopes
        let iid := iops[i]![j]!.getId.eraseMacroScopes
        let n := Lean.mkIdent <| .mkSimple s!"rnePorta_rv64gc_{id}_sound"
        let iOp := Lean.mkIdent (`IEEEFloat.Spec ++ iid); let rOp :=
            Lean.mkIdent (`RNEPortaFloat ++ rid)
        let iff := Lean.mkIdent (`ArchFloatHardwareEquiv.RV64GC ++ .mkSimple s!"default_{id}_iff")
        let imp := Lean.mkIdent <| .mkSimple s!"rnePorta_imp_rv64gcDefault_{id}"
        cmds := cmds.push <| ← `(theorem $n {f : IEEEFloat.Format} [f.IsWF] (a b : IEEEFloat.Bits f)
            (Q : Bits f.toCore → Prop) (h : $rOp (ofIEEE a) (ofIEEE b) Q) :
            Q (ofIEEE ($iOp RV64GC.rv64gcPolicy f $(rms[i]!)* a b).1) :=
                ($iff a b Q).mp ($imp _ _ Q h))
    return Lean.mkNullNode cmds

rv_bin_sound
  [fadd/add/add, fsub/sub/sub, fmul/mul/mul, fdiv/div/div : .nearestEven]
  [fmin/min/minimumNumber, fmax/max/maximumNumber : ]

theorem rnePorta_rv64gc_fsqrt_sound {f : IEEEFloat.Format} [f.IsWF] (a : IEEEFloat.Bits f)
    (Q : Bits f.toCore → Prop) (h : RNEPortaFloat.sqrt (ofIEEE a) Q) :
    Q (ofIEEE (IEEEFloat.Spec.sqrt RV64GC.rv64gcPolicy f .nearestEven a).1) :=
  (RV64GC.default_fsqrt_iff a Q).mp (rnePorta_imp_rv64gcDefault_fsqrt _ Q h)

theorem rnePorta_rv64gc_fmadd_sound {f : IEEEFloat.Format} [f.IsWF] (x y z : IEEEFloat.Bits f)
    (Q : Bits f.toCore → Prop) (h : RNEPortaFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z) Q) :
    Q (ofIEEE (IEEEFloat.Spec.fma RV64GC.rv64gcPolicy f .nearestEven x y z).1) :=
  (RV64GC.default_fmadd_iff x y z Q).mp (rnePorta_imp_rv64gcDefault_fmadd _ _ _ Q h)

theorem rnePorta_rv64gc_fcvt_sound {src dst : IEEEFloat.Format} [src.IsWF] [dst.IsWF] (a :
    IEEEFloat.Bits src)
    (Q : Bits dst.toCore → Prop) (h : RNEPortaFloat.convert (ofIEEE a) Q) :
    Q (ofIEEE (IEEEFloat.Spec.convert RV64GC.rv64gcPolicy .nearestEven src dst a).1) :=
  (RV64GC.default_fcvt_iff a Q).mp (rnePorta_imp_rv64gcDefault_fcvt _ Q h)

theorem rnePorta_rv64gc_ofInt_sound {f : IEEEFloat.Format} [f.IsWF] (n : Int) (Q : Bits f.toCore →
    Prop)
    (h : RNEPortaFloat.ofInt n Q) : Q (ofIEEE (IEEEFloat.Spec.ofInt RV64GC.rv64gcPolicy f
        .nearestEven n).1) :=
  (RV64GC.default_ofInt_iff n Q).mp (rnePorta_imp_rv64gcDefault_ofInt n Q h)

theorem rnePorta_rv64gc_toInt_sound {f : IEEEFloat.Format} [f.IsWF] (signed : Bool) (w : Nat)
    (a : IEEEFloat.Bits f) (Q : BitVec w → Prop) (h : RNEPortaFloat.toInt signed w (ofIEEE a) Q) :
    Q (IEEEFloat.Spec.toInt RV64GC.rv64gcPolicy f .nearestEven signed w a).1 := by
  by_cases hw : signed = true → w ≠ 0
  · exact (RV64GC.default_toInt_iff signed hw a Q).mp (rnePorta_imp_rv64gcDefault_toInt signed w _
      Q h)
  · have hsw : signed = true ∧ w = 0 := by cases signed <;> simp_all
    rcases hsw with ⟨rfl, rfl⟩
    have hall : ∀ r, Q r := by
      simpa [RNEPortaFloat.toInt, RNEPortaFloat.toInt?, toIntBy?_signed_zero] using h
    exact hall _

theorem rnePorta_rv64gc_toIntTrunc_sound {f : IEEEFloat.Format} [f.IsWF] (signed : Bool) (w : Nat)
    (a : IEEEFloat.Bits f) (Q : BitVec w →
        Prop) (h : RNEPortaFloat.toIntTrunc signed w (ofIEEE a) Q) :
    Q (IEEEFloat.Spec.toInt RV64GC.rv64gcPolicy f .towardZero signed w a).1 := by
  by_cases hw : signed = true → w ≠ 0
  · exact (RV64GC.default_toIntTrunc_iff signed hw a Q).mp (rnePorta_imp_rv64gcDefault_toIntTrunc
      signed w _ Q h)
  · have hsw : signed = true ∧ w = 0 := by cases signed <;> simp_all
    rcases hsw with ⟨rfl, rfl⟩
    have hall : ∀ r, Q r := by
      simpa [RNEPortaFloat.toIntTrunc, RNEPortaFloat.toIntTrunc?, toIntBy?_signed_zero] using h
    exact hall _

end HardwareSoundness

end RNEPortaFloatLattice
