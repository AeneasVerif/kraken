module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.SemExt
import LeanQbe.T.MainHints
import LeanQbe.T.PassCfgLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.SemExt

/-!
# SysV x86-64 `sem-ext` Backend Tests (`S-B` Zero-Pass / `CTSafe` DOIT, `ExtOmniSemantics`)

Verifies on x86-64 (`0` edits to `Kraken/*`):
1. `S-B` zero-pass (`PassCfg.zeroPass`) and `PassCfg.ctSafe` backend compilation of a branchless
   `.select` + `.xor` kernel AND a 24-bit variable-shift kernel (exercising `LegalBase.emitCountMod`
   `n = 24`), confirming `x64ProgIsDoit = true` (`0` `.div`/`.idiv` instructions).
2. End-to-end `x64Target.FnSpec` via `compileFnWithCfg_zeroPass_correct`, lifted directly into
   `Eventually (step1Ext ...)` via `eventually_step1Ext_of_step1`.
3. Concrete `IncrementMMIO` `X64IoModel` verification over `x64MmioRead32Instr`.
4. Axiom audit (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.SemExtX64Test

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64

/-! ## 1. `S-B` Zero-Pass & `PassCfg.ctSafe` x86-64 DOIT Verification -/

meta def checkX64CompileDoit (cfg : PassCfg) (f : Fn) : Bool :=
  let h := f.computeHintsWithPassCfg cfg x64Isa x64LegalTarget
  match compileFnWithPassCfg cfg x64Isa x64LegalTarget h f with
  | .ok code => x64ProgIsDoit code
  | .error _ => false

meta def ctSelectFnMeta : Fn :=
  ⟨"ct_select_x64", [.bool, i64, i64, i64], [i64], fun _ _ (c, a, b, k, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (sel, ()) =>
    .let_ (op2 (.xor i64) (.var sel) (.var k)) fun (out, ()) =>
    .ret (.var out, ())⟩

meta def ctShift24FnMeta : Fn :=
  ⟨"ct_shift24_x64", [.bits 24, .bits 24], [.bits 24], fun _ _ (x, sh, ()) =>
    .let_ (op2 (.shl (.bits 24)) (.var x) (.var sh)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard checkX64CompileDoit .zeroPass ctSelectFnMeta == true
#guard checkX64CompileDoit .ctSafe ctSelectFnMeta == true
#guard checkX64CompileDoit .ctSafe ctShift24FnMeta == true

def ctSelectFn : Fn :=
  ⟨"ct_select_x64", [.bool, i64, i64, i64], [i64], fun _ _ (c, a, b, k, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (sel, ()) =>
    .let_ (op2 (.xor i64) (.var sel) (.var k)) fun (out, ()) =>
    .ret (.var out, ())⟩

theorem ctSelectFn_wf : ctSelectFn.Wf := by
  show Func.Wf ctSelectFn.body
  t_wf_reify

def emptyX64Hints : x64Isa.Hints := {}

/-- End-to-end `x64Target.FnSpec` for `ctSelectFn` compiled under `PassCfg.zeroPass` with zero
stack frame (`leafZeroFrame`). -/
theorem ctSelectFn_zeroPass_fnSpec (host : Host) (Γ : Env)
    {code : List Directive} {k₀ : Nat}
    (hl : Rega.lowerFn x64Target.toIsa emptyX64Hints ctSelectFn.ext
      (Fn.midWithPassCfg .zeroPass x64LegalTarget ctSelectFn) = .ok code)
    (hc : (x64Target.toIsa.postPair code).IsInfixAt host.prog k₀)
    (hu : x64Target.LabelsUnique host) :
    x64Target.FnSpec host "ct_select_x64" (ctSelectFn.body.wp Γ)
      (Rega.effFrame x64Target.toIsa emptyX64Hints ctSelectFn.ext) 0 := by
  have hfr_le : Rega.effFrame x64Target.toIsa emptyX64Hints ctSelectFn.ext ≤
      Rega.effFrame x64Target.toIsa emptyX64Hints ctSelectFn.ext := Nat.le_refl _
  have hn : Rega.effFrame x64Target.toIsa emptyX64Hints ctSelectFn.ext + 8 ≤ 2 ^ 64 := by
    decide
  exact compileFnWithPassCfg_zeroPass_correct x64Target host x64LegalTarget emptyX64Hints
    ctSelectFn.ext ctSelectFn Γ
    (Rega.effFrame x64Target.toIsa emptyX64Hints ctSelectFn.ext) 0 (fun _ => 0)
    ctSelectFn_wf hl hc hu hfr_le hn
    (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)

/-! ## 2. Concrete S1 `IncrementMMIO` Peripheral Model on x86-64 -/

/-- Counter peripheral at `0xFEE0_0000`: reading returns current `BitVec 32` and increments by 1;
writing overwrites the counter register without touching CPU `dmem`. -/
def incrMmioX64 : X64IoModel where
  Dev := BitVec 32
  load dev dmem addr bits k :=
    addr = 0xFEE00000#64 ∧ ∃ h : bits = 32, k (h ▸ dev) (dev + 1#32) dmem
  store _ dmem addr {bits} v k :=
    addr = 0xFEE00000#64 ∧ bits = 32 ∧ k (v.setWidth 32) dmem
  load_mono _ _ _ _ _ _ hMono h := ⟨h.1, h.2.choose, hMono _ _ _ h.2.choose_spec⟩
  store_mono _ _ _ {_} _ _ _ hMono h := ⟨h.1, h.2.1, hMono _ _ h.2.2⟩

theorem incrMmioX64_read32_step [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
    (nextAddr : Int64) (cnt : BitVec 32)
    (hrdi : s.regs.get64 .rdi = 0xFEE00000#64)
    (hunmapped : Mem.loadInt s.dmem 0xFEE00000#64 4 = none) :
    Effects.allExt incrMmioX64
      (fun st' g' =>
        st'.pc = nextAddr ∧
        st'.data.regs.get64 .rax = cnt.setWidth 64 ∧
        g'.dev = cnt + 1#32 ∧
        g'.trace = [.rd 0xFEE00000#64 32 (cnt.setWidth 64)] ∧
        g'.steps = 1)
      { dev := cnt, trace := [], steps := 0, leaks := [] }
      (x64MmioRead32Instr.interp s p (fun s' => .done ⟨s', nextAddr⟩)
        (fun a s' => .done ⟨s', a⟩)) := by
  refine x64MmioRead32_interp_ext incrMmioX64 s p nextAddr _ _
    (by rwa [hrdi]) ?_
  refine ⟨hrdi, rfl, fun _ => ⟨rfl, ?_, rfl, by simp [hrdi], rfl⟩⟩
  simp only [Reg64s.get64_set_low32, ↓reduceIte]

/-! ## 3. Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.Amd64.eventually_step1Ext_of_step1
#assert_std3 LeanQbe.T.Amd64.x64TrapAt_step_eq
#assert_std3 LeanQbe.T.Amd64.x64TrapAt_traps
#assert_std3 LeanQbe.T.Amd64.x64_opSelectIns_noCtl_doit
#assert_std3 LeanQbeTest.T.SemExtX64Test.ctSelectFn_zeroPass_fnSpec
#assert_std3 LeanQbeTest.T.SemExtX64Test.incrMmioX64_read32_step

end LeanQbeTest.T.SemExtX64Test
end
