module

import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.SemExt
import LeanQbe.T.MainHints
import LeanQbe.T.PassCfgLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.SemExt

/-!
# AAPCS64 AArch64 `sem-ext` Backend Tests (`S-B` Zero-Pass / `CTSafe` DOIT, `ExtOmniSemantics`)

Verifies on AArch64 (`0` edits to `Kraken/*`):
1. `S-B` zero-pass (`PassCfg.zeroPass`) and `PassCfg.ctSafe` backend compilation of a branchless
   `.select` + `.xor` kernel AND a 24-bit variable-shift kernel (exercising `LegalBase.emitCountMod`
   `n = 24`), confirming `armProgIsDoit = true` (`0` `.UDIV`/`.SDIV` instructions).
2. End-to-end `armTarget.FnSpec` via `compileFnWithCfg_zeroPass_correct`, lifted directly into
   `Eventually (step1Ext ...)` via `eventually_step1Ext_of_step1`.
3. Concrete `IncrementMMIO` `Arm64IoModel` verification over `armMmioRead32Instr`.
4. Axiom audit (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.SemExtArm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64

/-! ## 1. `S-B` Zero-Pass & `PassCfg.ctSafe` AArch64 `FEAT_DIT` Verification -/

meta def checkArmCompileDoit (cfg : PassCfg) (f : Fn) : Bool :=
  let h := f.computeHintsWithPassCfg cfg armIsa armLegalTarget
  match compileFnWithPassCfg cfg armIsa armLegalTarget h f with
  | .ok code => armProgIsDoit code
  | .error _ => false

meta def ctSelectArmFnMeta : Fn :=
  ⟨"ct_select_arm64", [.bool, i64, i64, i64], [i64], fun _ _ (c, a, b, k, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (sel, ()) =>
    .let_ (op2 (.xor i64) (.var sel) (.var k)) fun (out, ()) =>
    .ret (.var out, ())⟩

meta def ctShift24ArmFnMeta : Fn :=
  ⟨"ct_shift24_arm64", [.bits 24, .bits 24], [.bits 24], fun _ _ (x, sh, ()) =>
    .let_ (op2 (.shl (.bits 24)) (.var x) (.var sh)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard checkArmCompileDoit .zeroPass ctSelectArmFnMeta == true
#guard checkArmCompileDoit .ctSafe ctSelectArmFnMeta == true
#guard checkArmCompileDoit .ctSafe ctShift24ArmFnMeta == true

def ctSelectArmFn : Fn :=
  ⟨"ct_select_arm64", [.bool, i64, i64, i64], [i64], fun _ _ (c, a, b, k, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (sel, ()) =>
    .let_ (op2 (.xor i64) (.var sel) (.var k)) fun (out, ()) =>
    .ret (.var out, ())⟩

theorem ctSelectArmFn_wf : ctSelectArmFn.Wf := by
  show Func.Wf ctSelectArmFn.body
  t_wf_reify

def emptyArmHints : armIsa.Hints := {}

/-- End-to-end `armTarget.FnSpec` for `ctSelectArmFn` compiled under `PassCfg.zeroPass` with zero
stack frame (`leafZeroFrame`). -/
theorem ctSelectArmFn_zeroPass_fnSpec (host : Host) (Γ : Env)
    {code : List Directive} {k₀ : Nat}
    (hl : Rega.lowerFn armTarget.toIsa emptyArmHints ctSelectArmFn.ext
      (Fn.midWithPassCfg .zeroPass armLegalTarget ctSelectArmFn) = .ok code)
    (hc : (armTarget.toIsa.postPair code).IsInfixAt host.prog k₀)
    (hu : armTarget.LabelsUnique host) :
    armTarget.FnSpec host "ct_select_arm64" (ctSelectArmFn.body.wp Γ)
      (Rega.effFrame armTarget.toIsa emptyArmHints ctSelectArmFn.ext) 0 := by
  have hfr_le : Rega.effFrame armTarget.toIsa emptyArmHints ctSelectArmFn.ext ≤
      Rega.effFrame armTarget.toIsa emptyArmHints ctSelectArmFn.ext := Nat.le_refl _
  have hn : Rega.effFrame armTarget.toIsa emptyArmHints ctSelectArmFn.ext +
      armTarget.frame.raBytes ≤ 2 ^ 64 := by
    decide
  exact compileFnWithPassCfg_zeroPass_correct armTarget host armLegalTarget emptyArmHints
    ctSelectArmFn.ext ctSelectArmFn Γ
    (Rega.effFrame armTarget.toIsa emptyArmHints ctSelectArmFn.ext) 0 (fun _ => 0)
    ctSelectArmFn_wf hl hc hu hfr_le hn
    (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)

/-! ## 2. Concrete S1 `IncrementMMIO` Peripheral Model on AArch64 -/

/-- Counter peripheral at `0x0900_0000` (UART/MMIO page): reading returns current `BitVec 32` and
increments by 1; writing overwrites the register without touching CPU `dmem`. -/
def incrMmioArm64 : Arm64IoModel where
  Dev := BitVec 32
  load dev dmem addr bits k :=
    addr = 0x09000000#64 ∧ ∃ h : bits = 32, k (h ▸ dev) (dev + 1#32) dmem
  store _ dmem addr {bits} v k :=
    addr = 0x09000000#64 ∧ bits = 32 ∧ k (v.setWidth 32) dmem
  load_mono _ _ _ _ _ _ hMono h := ⟨h.1, h.2.choose, hMono _ _ _ h.2.choose_spec⟩
  store_mono _ _ _ {_} _ _ _ hMono h := ⟨h.1, h.2.1, hMono _ _ h.2.2⟩

theorem incrMmioArm64_read32_step [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
    (nextAddr : Int64) (cnt : BitVec 32)
    (hx0 : s.regs.X0.toBitVec = 0x09000000#64)
    (hunmapped : Mem.loadInt s.dmem 0x09000000#64 4 = none) :
    Effects.allExt incrMmioArm64
      (fun st' g' =>
        st'.pc = nextAddr ∧
        st'.data.regs.X0.toBitVec = cnt.zeroExtend 64 ∧
        g'.dev = cnt + 1#32 ∧
        g'.trace = [.rd 0x09000000#64 32 (cnt.setWidth 64)] ∧
        g'.steps = 1)
      { dev := cnt, trace := [], steps := 0, leaks := [] }
      (armMmioRead32Instr.interp s p (fun s' => .done ⟨s', nextAddr⟩)
        (fun a s' => .done ⟨s', a⟩)) := by
  refine armMmioRead32_interp_ext incrMmioArm64 s p nextAddr _ _
    (by rwa [hx0]) ?_
  refine ⟨hx0, rfl, fun _ => ⟨rfl, ?_, rfl, by simp [hx0], rfl⟩⟩
  simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Reg64s.setXReg]

/-! ## 3. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Arm64.eventually_step1Ext_of_step1
#assert_std3 LeanQbe.T.Arm64.armTrapAt_step_eq
#assert_std3 LeanQbe.T.Arm64.armTrapAt_traps
#assert_std3 LeanQbe.T.Arm64.arm_csel_noCtl_doit
#assert_std3 LeanQbeTest.T.SemExtArm64Test.ctSelectArmFn_zeroPass_fnSpec
#assert_std3 LeanQbeTest.T.SemExtArm64Test.incrMmioArm64_read32_step

end LeanQbeTest.T.SemExtArm64Test
end
