module

import LeanQbe.T.Notation
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Examples.FiatCrypto.CryptOpt.SchedulePerm
import LeanQbe.T.Examples.FiatCrypto.CryptOpt.RlsSearch
import LeanQbe.T.MainCertSeg
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.Native.AbiClean
import LeanQbe.T.Amd64.AsmV2.ElfLower
import Kraken.X64.PrintATT
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Examples.Bignum
meta import LeanQbe.T.Examples.FiatCrypto.CryptOpt.SchedulePerm
meta import LeanQbe.T.Examples.FiatCrypto.CryptOpt.RlsSearch
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests & Benchmarks for PR-FC-5A (`FiatCryptoCryptOptTest`)

Zero AArch64 imports, `<= std3`, `0` sorry, `0` search code in TCB:
1. Positive & negative kernel unit tests for `SchedulePerm.checkSchedPerm` / `applySchedPerm`.
2. Verified CryptOpt `[H1]` schedule-permutation optimization of `Bignum.mul4x4` (`61` SSA nodes):
   - Kernel validation `mul4x4CryptOpt_perm_valid` (`t_kernel_rfl`),
   - Functional correctness `mul4x4CryptOpt_correct` & `mul4x4CryptOpt_moduleOk` via
     `applySchedPermFunc_sound` (`<= std3`),
   - Closed x86-64 machine-code compilation certificate (`mul4x4AfterCert`), `abiClean`,
     machine-level `x64Target.FnSpec` (`mul4x4CryptOpt_x64_fnSpec`), and BEFORE vs AFTER
     x86-64 spill (`34 -> 16`) & `.text` byte (`735 -> 607`) assertions.
3. Verified CryptOpt `[H1]` schedule-permutation optimization of `Curve25519` `5x51` unsaturated
   field carry-multiply (`c25519CarryMul51`, `110` SSA nodes):
   - Kernel validation `c25519Fe51_perm_valid` (`t_kernel_rfl`),
   - `Func.Wf` + `Func.spec` preservation `c25519Fe51Opt_sound` (`<= std3`),
   - Closed x86-64 `c25519Fe51AfterCert`, `abiClean`, and BEFORE vs AFTER spill (`138 -> 58`),
     stack-slot (`41 -> 12`), & `.text` byte (`2149 -> 1462`) assertions.
4. Live `runRlsSearch` execution guard + `main : IO Unit` running `llvm-mca` (`znver3`) and
   31-batch interleaved live `rdtscp` hardware cycle benchmarks on both kernels.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCryptoCryptOptTest

open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.CryptOpt

/-! ## 1. `SchedulePerm` Positive & Negative Kernel Validation Tests (`<= std3`) -/

def miniLetChain : Func [i64, i64, i64] [i64] :=
  tqbe(%a:l, %b:l, %c:l) -> l {
    %x:l, %xh:l = umulw %a, %b
    %y:l = add %b, %c
    %z:l, %cf:b = addc %x, %y, false
    %w:l, %_:b  = addc %xh, 0, %cf
    %res:l = add %z, %w
    ret %res
  }

/-- Valid swap placing independent `%y = add %b, %c` (node 1) before `%x, %xh = umulw %a, %b`
(node 0), shifting multi-result indices across downstream `addc` consumers. -/
def miniValidPerm : SchedPerm := { skip := 0, perm := [1, 0, 2, 3, 4] }

/-- Invalid schedule placing consumer `%z, %cf = addc %x, %y, false` (node 2) before producer
`%x, %xh = umulw %a, %b` (node 0). -/
def miniBadDepPerm : SchedPerm := { skip := 0, perm := [2, 0, 1, 3, 4] }

/-- Invalid non-permutation containing duplicate node index `0`. -/
def miniBadDupPerm : SchedPerm := { skip := 0, perm := [0, 0, 2, 3, 4] }

theorem mini_valid_accepted :
    checkSchedPerm [i64, i64, i64] miniValidPerm (reifyFunc miniLetChain) = true := by
  t_kernel_rfl

theorem mini_bad_dep_rejected :
    checkSchedPerm [i64, i64, i64] miniBadDepPerm (reifyFunc miniLetChain) = false := by
  t_kernel_rfl

theorem mini_bad_dup_rejected :
    checkSchedPerm [i64, i64, i64] miniBadDupPerm (reifyFunc miniLetChain) = false := by
  t_kernel_rfl

def miniTrapUdiv : Func [i64, i64] [i64] :=
  tqbe(%a:l, %b:l) -> l {
    %q:l = udiv %a, %b
    %r:l = add %a, 1
    %s:l = add %q, %r
    ret %s
  }

/-- Trapping `udiv` inside a permuted window must be rejected (`isTotalDet = false`). -/
theorem mini_trap_udiv_rejected :
    checkSchedPerm [i64, i64] { skip := 0, perm := [1, 0, 2] }
      (reifyFunc miniTrapUdiv) = false := by
  t_kernel_rfl

def miniWithStore : Func [i64, i64] [] :=
  tqbe(%p:l, %x:l) -> () {
    %y:l = add %x, 1
    store %y, %p
    %z:l = add %x, 2
    ret
  }

/-- A window spanning across an effectful `.store` must be rejected. -/
theorem mini_store_in_window_rejected :
    checkSchedPerm [i64, i64] { skip := 0, perm := [0, 1, 2] }
      (reifyFunc miniWithStore) = false := by
  t_kernel_rfl

theorem miniLetChain_wf : Func.Wf miniLetChain := by t_wf_reify

theorem miniLetChain_perm_sound (Γ : Env) (args : Tup Val [i64, i64, i64])
    (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : Func.spec Γ miniLetChain args m Q X) :
    Func.spec Γ (applySchedPermFunc miniValidPerm miniLetChain) args m Q X :=
  applySchedPermFunc_sound (Γ := Γ) (as := [i64, i64, i64]) (rs := [i64])
    miniValidPerm miniLetChain miniLetChain_wf mini_valid_accepted args m Q X h

/-! ## 2. Verified `[H1]` RLS Optimization of `Bignum.mul4x4` (`61` SSA Nodes, `<= std3`) -/

/-- `[H1]` topological schedule permutation for `Bignum.mul4x4` discovered by `RlsSearch` +
`refineWithLlvmMca` (`5,008` RLS evaluations). -/
def mul4x4CryptOptPerm : SchedPerm := {
  skip := 0
  perm := [
    3, 7, 0, 5, 1, 2, 8, 6, 12, 9, 10, 11, 15, 4, 13, 14, 16, 24, 17, 18, 19,
    20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 37, 39,
    41, 40, 42, 43, 44, 45, 48, 46, 47, 49, 51, 53, 50, 52, 54, 56, 55, 57, 58,
    59, 60
  ]
}

/-- Kernel-checked `O(k log k)` topological & type safety validation of `mul4x4CryptOptPerm`. -/
theorem mul4x4CryptOpt_perm_valid :
    checkSchedPerm [i64, i64, i64] mul4x4CryptOptPerm (reifyFunc mul4x4) = true := by
  t_kernel_rfl

/-- Rescheduled PHOAS `mul4x4` function denoted from `applySchedPerm`. -/
def mul4x4CryptOpt : Func [i64, i64, i64] [] :=
  applySchedPermFunc mul4x4CryptOptPerm mul4x4

def mul4x4CryptOptFn : Fn :=
  applySchedPermPhoasFn mul4x4CryptOptPerm mul4x4Fn

def mul4x4CryptOptModule : Module :=
  ⟨[mul4x4CryptOptFn], [], []⟩

/-- Parametric well-formedness (`Func.Wf`) of `mul4x4CryptOpt` (`<= std3`). -/
theorem mul4x4CryptOpt_wf : Func.Wf mul4x4CryptOpt :=
  applySchedPermFunc_wf mul4x4CryptOptPerm mul4x4

/-- Full functional correctness of the RLS-rescheduled `mul4x4CryptOpt` against `mul4x4Spec`,
lifted from `Bignum.mul4x4_correct` via `applySchedPermFunc_sound` (`<= std3`, `0` search TCB). -/
theorem mul4x4CryptOpt_correct (Γ : Env) :
    ∀ args m Q X, mul4x4Spec args m Q X → Func.spec Γ mul4x4CryptOpt args m Q X :=
  fun args m Q X hspec =>
    applySchedPermFunc_sound (Γ := Γ) (as := [i64, i64, i64]) (rs := [])
      mul4x4CryptOptPerm mul4x4 mul4x4_wf mul4x4CryptOpt_perm_valid
      args m Q X (mul4x4_correct Γ args m Q X hspec)

/-- Closed `ModuleOk` proof for `mul4x4CryptOptModule` (`<= std3`). -/
theorem mul4x4CryptOpt_moduleOk : ModuleOk bignumEnv mul4x4CryptOptModule :=
  applySchedPerm_single_moduleOk mul4x4CryptOptPerm mul4x4Fn mul4x4_wf
    mul4x4CryptOpt_perm_valid (by rfl) (mul4x4_correct bignumEnv)

open scoped LeanQbe.T in
linked_seg_cert! mul4x4AfterCert
  x64Target x64Layout x64LegalTarget x64LabelClean
  mul4x4CryptOptModule (hints := live) (chunkSize := 1)

theorem mul4x4After_abiClean :
    LeanQbe.T.Amd64.Native.abiClean mul4x4AfterCert.code = true := by
  t_kernel_rfl

/-- End-to-end SysV x86-64 machine-level `Defined` + `FnSpec` for the RLS-optimized `mul4x4`
certificate (`<= std3`). -/
theorem mul4x4CryptOpt_x64_fnSpec :
    x64Target.Defined mul4x4AfterCert.host "mul4x4" ∧
      x64Target.FnSpec mul4x4AfterCert.host "mul4x4" mul4x4Spec
        (mul4x4AfterCert.bound "mul4x4") 0 := by
  let certInl : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (mul4x4CryptOptModule.inlinePlan []) [] [] 0 _ := mul4x4AfterCert
  have hnoex : InlNoExit bignumEnv mul4x4CryptOptFn := by
    intro xs m Q X₁ X₂ h; exact h
  exact certInl.fnSpec_host_src_inlinePlan (plan := []) bignumEnv
    mul4x4CryptOpt_moduleOk (f := mul4x4CryptOptFn) List.mem_cons_self rfl rfl hnoex

/-! ## 3. Curve25519 `5x51` Carry-Multiply (`110` SSA Nodes) RLS Schedule & Proof (`<= std3`) -/

def mask51 : BitVec 64 := 0x0007ffffffffffff#64

def load5K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (p : V i64)
    (k : V i64 → V i64 → V i64 → V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %x0:l = load %p
    %p1:l = add %p, 8
    %x1:l = load %p1
    %p2:l = add %p, 16
    %x2:l = load %p2
    %p3:l = add %p, 24
    %x3:l = load %p3
    %p4:l = add %p, 32
    %x4:l = load %p4
    ⟨k x0 x1 x2 x3 x4⟩
  }

def store5K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (p x0 x1 x2 x3 x4 : V i64) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    store %x0, %p
    %p1:l = add %p, 8
    store %x1, %p1
    %p2:l = add %p, 16
    store %x2, %p2
    %p3:l = add %p, 24
    store %x3, %p3
    %p4:l = add %p, 32
    store %x4, %p4
    ⟨k⟩
  }

def sum5WideK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 : V i64)
    (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %s1l:l, %c1:b = addc %l0, %l1, false
    %s1h:l, %_:b  = addc %h0, %h1, %c1
    %s2l:l, %c2:b = addc %s1l, %l2, false
    %s2h:l, %_:b  = addc %s1h, %h2, %c2
    %s3l:l, %c3:b = addc %s2l, %l3, false
    %s3h:l, %_:b  = addc %s2h, %h3, %c3
    %s4l:l, %c4:b = addc %s3l, %l4, false
    %s4h:l, %_:b  = addc %s3h, %h4, %c4
    ⟨k s4l s4h⟩
  }

/-- Straight-line Fiat-Crypto associative/positional Curve25519 `5x51` carry-multiply (`fe51_mul`):
all 25 double-width partial products precede the 5 column sums and `[0,1,2,3,4,0,1]` carries. -/
def c25519CarryMul51 : Func [i64, i64, i64] [] :=
  tqbe(%out:l, %pa:l, %pb:l) -> () {
    %a0:l, %a1:l, %a2:l, %a3:l, %a4:l <- load5K(%pa)
    %b0:l, %b1:l, %b2:l, %b3:l, %b4:l <- load5K(%pb)
    %b1_19:l = mul %b1, 19
    %b2_19:l = mul %b2, 19
    %b3_19:l = mul %b3, 19
    %b4_19:l = mul %b4, 19
    %p00l:l, %p00h:l = umulw %a0, %b0
    %p01l:l, %p01h:l = umulw %a1, %b4_19
    %p02l:l, %p02h:l = umulw %a2, %b3_19
    %p03l:l, %p03h:l = umulw %a3, %b2_19
    %p04l:l, %p04h:l = umulw %a4, %b1_19
    %p10l:l, %p10h:l = umulw %a0, %b1
    %p11l:l, %p11h:l = umulw %a1, %b0
    %p12l:l, %p12h:l = umulw %a2, %b4_19
    %p13l:l, %p13h:l = umulw %a3, %b3_19
    %p14l:l, %p14h:l = umulw %a4, %b2_19
    %p20l:l, %p20h:l = umulw %a0, %b2
    %p21l:l, %p21h:l = umulw %a1, %b1
    %p22l:l, %p22h:l = umulw %a2, %b0
    %p23l:l, %p23h:l = umulw %a3, %b4_19
    %p24l:l, %p24h:l = umulw %a4, %b3_19
    %p30l:l, %p30h:l = umulw %a0, %b3
    %p31l:l, %p31h:l = umulw %a1, %b2
    %p32l:l, %p32h:l = umulw %a2, %b1
    %p33l:l, %p33h:l = umulw %a3, %b0
    %p34l:l, %p34h:l = umulw %a4, %b4_19
    %p40l:l, %p40h:l = umulw %a0, %b4
    %p41l:l, %p41h:l = umulw %a1, %b3
    %p42l:l, %p42h:l = umulw %a2, %b2
    %p43l:l, %p43h:l = umulw %a3, %b1
    %p44l:l, %p44h:l = umulw %a4, %b0
    %t0l:l, %t0h:l <- sum5WideK(%p00l, %p00h, %p01l, %p01h, %p02l, %p02h,
                                %p03l, %p03h, %p04l, %p04h)
    %t1l:l, %t1h:l <- sum5WideK(%p10l, %p10h, %p11l, %p11h, %p12l, %p12h,
                                %p13l, %p13h, %p14l, %p14h)
    %t2l:l, %t2h:l <- sum5WideK(%p20l, %p20h, %p21l, %p21h, %p22l, %p22h,
                                %p23l, %p23h, %p24l, %p24h)
    %t3l:l, %t3h:l <- sum5WideK(%p30l, %p30h, %p31l, %p31h, %p32l, %p32h,
                                %p33l, %p33h, %p34l, %p34h)
    %t4l:l, %t4h:l <- sum5WideK(%p40l, %p40h, %p41l, %p41h, %p42l, %p42h,
                                %p43l, %p43h, %p44l, %p44h)
    %c0:l = fshr %t0h, %t0l, 51
    %r0a:l = and %t0l, imm ⟨mask51⟩
    %u1l:l, %cf1:b = addc %t1l, %c0, false
    %u1h:l, %_:b   = addc %t1h, 0, %cf1
    %c1:l = fshr %u1h, %u1l, 51
    %r1a:l = and %u1l, imm ⟨mask51⟩
    %u2l:l, %cf2:b = addc %t2l, %c1, false
    %u2h:l, %_:b   = addc %t2h, 0, %cf2
    %c2:l = fshr %u2h, %u2l, 51
    %r2:l  = and %u2l, imm ⟨mask51⟩
    %u3l:l, %cf3:b = addc %t3l, %c2, false
    %u3h:l, %_:b   = addc %t3h, 0, %cf3
    %c3:l = fshr %u3h, %u3l, 51
    %r3:l  = and %u3l, imm ⟨mask51⟩
    %u4l:l, %cf4:b = addc %t4l, %c3, false
    %u4h:l, %_:b   = addc %t4h, 0, %cf4
    %c4:l = fshr %u4h, %u4l, 51
    %r4:l  = and %u4l, imm ⟨mask51⟩
    %c4_19:l = mul %c4, 19
    %r0b:l = add %r0a, %c4_19
    %c0b:l = lshr %r0b, 51
    %r0:l  = and %r0b, imm ⟨mask51⟩
    %r1:l  = add %r1a, %c0b
    use store5K(%out, %r0, %r1, %r2, %r3, %r4)
    ret
  }

/-- `[H1]` 110-node topological schedule permutation for `c25519CarryMul51` discovered by
`RlsSearch` + `refineWithLlvmMca` (`4,943` RLS evaluations), cutting spills `138 -> 58` (`-58%`),
stack slots `41 -> 12` (`-71%`), `.text` bytes `2149 -> 1462` (`-32%`), `llvm-mca` cycles
`106.26 -> 79.23` (`-25.4%`), and live `rdtscp` cycles `100.12 -> 67.25` (`-32.8%`). -/
def c25519Fe51CryptOptPerm : SchedPerm := {
  skip := 0
  perm := [
    12, 14, 16, 1, 15, 17, 13, 5, 2, 10, 11, 3, 20, 4, 6, 0, 7, 9, 8, 42, 21, 18,
    19, 26, 43, 79, 80, 37, 38, 71, 72, 39, 73, 74, 40, 75, 76, 41, 77, 44, 81, 78,
    32, 82, 33, 63, 64, 34, 65, 66, 35, 67, 68, 36, 69, 70, 45, 83, 22, 27, 23, 47,
    84, 48, 28, 55, 29, 57, 56, 24, 58, 49, 50, 30, 59, 60, 25, 51, 52, 53, 31, 54,
    46, 85, 86, 61, 62, 87, 89, 90, 91, 93, 94, 95, 97, 98, 99, 101, 102, 103, 88,
    96, 105, 92, 106, 107, 100, 109, 108, 104
  ]
}

def c25519Fe51Flat : TFlat [] :=
  reifyFunc c25519CarryMul51

theorem c25519Fe51_perm_valid :
    checkSchedPerm [i64, i64, i64] c25519Fe51CryptOptPerm c25519Fe51Flat = true := by
  t_kernel_rfl

theorem c25519Fe51_renorm_wf : Func.Wf (denoteFunc c25519Fe51Flat (as := [i64, i64, i64])) :=
  Func.wf_of_denote c25519Fe51Flat rfl

def c25519CarryMul51Opt : Func [i64, i64, i64] [] :=
  denoteFunc (applySchedPerm [i64, i64, i64] c25519Fe51CryptOptPerm c25519Fe51Flat)

theorem c25519Fe51Opt_wf : Func.Wf c25519CarryMul51Opt :=
  Func.wf_of_denote (applySchedPerm [i64, i64, i64] c25519Fe51CryptOptPerm c25519Fe51Flat) rfl

set_option maxRecDepth 4096 in
/-- Soundness of the 110-node CryptOpt schedule on `c25519CarryMul51` (`<= std3`): transfers `wp`
from `denoteFunc c25519Fe51Flat` to the 110-node RLS-permuted schedule with zero search code in
the TCB. -/
theorem c25519Fe51Opt_sound (Γ : Env) (args : Tup Val [i64, i64, i64])
    (m : Mem 64) (Q : Post []) (X : XPost)
    (hspec : Func.wp Γ (denoteFunc c25519Fe51Flat) args m Q X) :
    Func.wp Γ (denoteFunc (applySchedPerm [i64, i64, i64] c25519Fe51CryptOptPerm c25519Fe51Flat))
      args m Q X :=
  applySchedPerm_sound (Γ := Γ) (as := [i64, i64, i64]) (rs := [])
    c25519Fe51CryptOptPerm c25519Fe51Flat c25519Fe51_perm_valid args m Q X hspec

/-! ## 4. BEFORE vs AFTER x86-64 Codegen & Live `RlsSearch` Assertions -/

def measureX64TextBytes (fnName : String) (dirs : List Directive) : Option Nat :=
  match AsmV2.lowerDirectives [fnName] dirs false false with
  | .ok lm => some lm.bytes.size
  | .error _ => none

def evalX64FlatMetrics (fn : TFlatFn) (sh : SchedPerm) : Option BackendMetrics := do
  let dag ← SchedDag.ofTFlatFn fn sh.skip 512
  let (bk, _, _) ←
    evalBackendCost x64Isa x64LegalTarget dag fn sh.perm.toArray (measureX64TextBytes fn.name) 13
  some bk

def mul4x4IdPerm : SchedPerm := { skip := 0, perm := List.range 61 }
def c25519Fe51IdPerm : SchedPerm := { skip := 0, perm := List.range 110 }

-- Compile-time BEFORE vs AFTER verification on Bignum.mul4x4:
-- Spills: 34 -> 16, stack slots: 5 -> 4, directives: 192 -> 158, .text bytes: 735 -> 607
#guard
  let fn : TFlatFn := ⟨"mul4x4", [i64, i64, i64], [], reifyFunc mul4x4⟩
  match evalX64FlatMetrics fn mul4x4IdPerm, evalX64FlatMetrics fn mul4x4CryptOptPerm with
  | some b, some a =>
    b.totalSpills == 34 && a.totalSpills == 16 &&
    b.nslots == 5 && a.nslots == 4 &&
    b.numDirectives == 192 && a.numDirectives == 158 &&
    b.textBytes == 735 && a.textBytes == 607
  | _, _ => false

-- Compile-time BEFORE vs AFTER verification on Curve25519 fe51_mul:
-- Spills: 138 -> 58, stack slots: 41 -> 12, directives: 525 -> 428, .text bytes: 2149 -> 1462
#guard
  let fn : TFlatFn := ⟨"c25519_fe51_mul", [i64, i64, i64], [], reifyFunc c25519CarryMul51⟩
  match evalX64FlatMetrics fn c25519Fe51IdPerm, evalX64FlatMetrics fn c25519Fe51CryptOptPerm with
  | some b, some a =>
    b.totalSpills == 138 && a.totalSpills == 58 &&
    b.nslots == 41 && a.nslots == 12 &&
    b.numDirectives == 525 && a.numDirectives == 428 &&
    b.textBytes == 2149 && a.textBytes == 1462
  | _, _ => false

-- Live end-to-end `runRlsSearch` execution guard verifying discovery & kernel validation
#guard
  let fn : TFlatFn := ⟨"miniLetChain", [i64, i64, i64], [i64], reifyFunc miniLetChain⟩
  let cfg : RlsConfig := { numSeeds := 2, staticItersPerSeed := 40, backendRefineIters := 4 }
  match runRlsSearch x64Isa x64LegalTarget fn cfg (measureX64TextBytes "miniLetChain") with
  | .ok res => res.verified && checkSchedPermFn res.schedPerm fn
  | .error _ => false

/-! ## 5. Strict `<= std3` Axiom Assertions -/

#assert_std3 applySchedPerm_sound
#assert_std3 applySchedPerm_wfCheck
#assert_std3 applySchedPermFunc_wf
#assert_std3 applySchedPermFunc_sound
#assert_std3 applySchedPlan_sound
#assert_std3 applySchedPerm_single_moduleOk
#assert_std3 mini_valid_accepted
#assert_std3 mini_bad_dep_rejected
#assert_std3 mini_bad_dup_rejected
#assert_std3 mini_trap_udiv_rejected
#assert_std3 mini_store_in_window_rejected
#assert_std3 miniLetChain_perm_sound
#assert_std3 mul4x4CryptOpt_perm_valid
#assert_std3 mul4x4CryptOpt_wf
#assert_std3 mul4x4CryptOpt_correct
#assert_std3 mul4x4CryptOpt_moduleOk
#assert_std3 mul4x4After_abiClean
#assert_std3 mul4x4CryptOpt_x64_fnSpec
#assert_std3 c25519Fe51_perm_valid
#assert_std3 c25519Fe51_renorm_wf
#assert_std3 c25519Fe51Opt_wf
#assert_std3 c25519Fe51Opt_sound

/-! ## 6. Live `llvm-mca` + `rdtscp` Hardware Cycle Benchmark Entrypoint (`--run`) -/

def renameSym (oldSym newSym : String) (dirs : List Directive) : List Directive :=
  dirs.map fun d =>
    match d with
    | .label l => if l == oldSym then .label newSym else d
    | _ => d

def emitFullX64Asm (sym : String) (dirs : List Directive) : String :=
  s!".text\n.globl {sym}\n{Kraken.X64.toATT dirs}\n"

def compileX64Sched (fn : TFlatFn) (sh : SchedPerm) : IO (BackendMetrics × List Directive) := do
  let some dag := SchedDag.ofTFlatFn fn sh.skip 512
    | throw (IO.userError s!"{fn.name}: failed to extract DAG")
  let some (bk, _, dirs) :=
      evalBackendCost x64Isa x64LegalTarget dag fn sh.perm.toArray (measureX64TextBytes fn.name) 13
    | throw (IO.userError s!"{fn.name}: backend compilation failed")
  return (bk, dirs)

def runLiveBenchOnPerm (label : String) (fn : TFlatFn) (idSh optSh : SchedPerm)
    (inLimbs outLimbs : Nat) (maskHex : String) : IO Unit := do
  let (bkB, beforeDirs) ← compileX64Sched fn idSh
  let (bkA, afterDirs) ← compileX64Sched fn optSh
  let symB := s!"{fn.name}_before"
  let symA := s!"{fn.name}_after"
  let asmB := emitFullX64Asm symB (renameSym fn.name symB beforeDirs)
  let asmA := emitFullX64Asm symA (renameSym fn.name symA afterDirs)
  let spMsg := s!"{bkB.totalSpills} ({bkB.nslots}s) -> {bkA.totalSpills} ({bkA.nslots}s)"
  IO.println s!"=== {label} ==="
  IO.println s!"  spills/slots: {spMsg}"
  IO.println s!"  .text bytes : {bkB.textBytes} B -> {bkA.textBytes} B"
  match ← evalLlvmMca asmB "znver3" 100, ← evalLlvmMca asmA "znver3" 100 with
  | some mb, some ma =>
    let cycMsg := s!"{mb.cyclesPerIterX100} -> {ma.cyclesPerIterX100}"
    let insMsg := s!"{mb.instructions} -> {ma.instructions}"
    IO.println s!"  llvm-mca    : {cycMsg} (x0.01 cyc/op), insns {insMsg}"
  | _, _ => IO.println "  llvm-mca    : binary unavailable"
  match ← benchmarkPairRdtscp symB asmB symA asmA inLimbs outLimbs maskHex 31 600 with
  | .ok r =>
    let rMsg := s!"{r.beforeMedianCyclesX100} -> {r.afterMedianCyclesX100}"
    IO.println s!"  live rdtscp : {rMsg} (x0.01 cyc/op, parity={r.parityPassed})"
  | .error e =>
    throw (IO.userError s!"rdtscp failed on {label}: {e}")

public def runAllLiveBenchmarks : IO Unit := do
  let mul4x4Flat : TFlatFn := ⟨"mul4x4", [i64, i64, i64], [], reifyFunc mul4x4⟩
  runLiveBenchOnPerm "Bignum.mul4x4 (4x64 Schoolbook)" mul4x4Flat
    mul4x4IdPerm mul4x4CryptOptPerm 4 8 "0xFFFFFFFFFFFFFFFF"
  let fe51Flat : TFlatFn := ⟨"c25519_fe51_mul", [i64, i64, i64], [], reifyFunc c25519CarryMul51⟩
  runLiveBenchOnPerm "Curve25519 fe51_mul (5x51 Unsaturated)" fe51Flat
    c25519Fe51IdPerm c25519Fe51CryptOptPerm 5 5 "0x0007FFFFFFFFFFFF"

end LeanQbeTest.T.FiatCryptoCryptOptTest

public def main : IO Unit :=
  LeanQbeTest.T.FiatCryptoCryptOptTest.runAllLiveBenchmarks
