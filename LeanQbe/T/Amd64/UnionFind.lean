module

public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.BenchmarkCertKit
public import LeanQbe.T.Amd64.KernelsOracle
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.KernelsOracle
meta import LeanQbe.T.Examples.UnionFind

/-!
# Union-Find (`ufFns`) on SysV x64
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.UnionFind

open Std Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Examples.UnionFind LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.BenchmarkCertKit LeanQbe.T.Amd64
open Kraken (Labels)

open scoped LeanQbe.T

linked_seg_cert! ufCert x64Target x64Layout x64LegalTarget x64LabelClean
  ufModule (hints := KernelsOracle.ufHints) (compile := true)

@[expose] def ufHints : List x64Target.toIsa.Hints :=
  chunksHints ufCert.chunks

theorem compiled_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 ufFns ufHints 2048 = true :=
  linkedCert_checkCompile ufCert

/-- Staged literal-backed `Compiled` bundle on `ufFns` for SysV x64. -/
@[expose] def compiled : Compiled x64Target x64LegalTarget [] [] 0 ufFns ufHints 2048 :=
  compileCheckedLit x64Target x64Layout x64LegalTarget x64LabelClean [] [] 0 ufFns ufHints 2048
    (chunksCode ufCert.chunks) (chunksBounds ufCert.chunks)
    (linkedCert_compileModule ufCert) (linkedCert_checkLit ufCert)

theorem ufFns_supportsSource :
    ∀ f ∈ ufModule.fns, (f.earlyOpt).body.supportsSource x64LegalTarget = true :=
  ufCert.supportsAll

section Generic
variable [hh : Host]

/-- Closed `FnSpec` for every function in `ufModule` on `x64Target`. -/
theorem uf_module_fnspec (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ ufModule.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (ufEnv f.name f.as f.rs) (compiled.bound f.name) 0 :=
  uf_module_fnspec_gen compiled hh rfl ufFns_supportsSource k₀ hc hu hf

/-- End-to-end correctness of compiled `find` on Kraken x64. -/
theorem find_x64_correct (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (p x : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hp : s.regs.get64 .rdi = p) (hxx : s.regs.get64 .rsi = x)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ uf p n rep ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "find"))
          (compiled.bound "find") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = rep x ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆ uf p n rep ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "find"))
            (compiled.bound "find" + 8) ⋆ R))
      ⟨s, Labels.label! "find"⟩ :=
  uf_find_abi_correct x64BenchAbi hh compiled ufFns_supportsSource
    k₀ hc hu p x n rep hx s ra R hp hxx hsp hmem

/-- End-to-end correctness of compiled `union` (calling `find` twice) on Kraken x64. -/
theorem union_x64_correct (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (p x y : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64)
    (hx : x.toNat < n) (hy : y.toNat < n)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hp : s.regs.get64 .rdi = p) (hxx : s.regs.get64 .rsi = x) (hyy : s.regs.get64 .rdx = y)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ uf p n rep ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "union"))
          (compiled.bound "union") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆ uf p n (merge rep x y) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "union"))
            (compiled.bound "union" + 8) ⋆ R))
      ⟨s, Labels.label! "union"⟩ :=
  uf_unionLike_abi_correct x64BenchAbi hh compiled ufFns_supportsSource k₀ hc hu
    (fn := ⟨"union", [i64, i64, i64], [], union⟩) (by simp [ufModule, ufFns]) rfl rfl rfl
    p x y n rep hx hy s ra R hp hxx hyy hsp hmem

/-- End-to-end correctness of compiled `unionInline` on Kraken x64. -/
theorem unionInline_x64_correct (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (p x y : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64)
    (hx : x.toNat < n) (hy : y.toNat < n)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hp : s.regs.get64 .rdi = p) (hxx : s.regs.get64 .rsi = x) (hyy : s.regs.get64 .rdx = y)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ uf p n rep ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "unionInline"))
          (compiled.bound "unionInline") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆ uf p n (merge rep x y) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "unionInline"))
            (compiled.bound "unionInline" + 8) ⋆ R))
      ⟨s, Labels.label! "unionInline"⟩ :=
  uf_unionLike_abi_correct x64BenchAbi hh compiled ufFns_supportsSource k₀ hc hu
    (fn := ⟨"unionInline", [i64, i64, i64], [], unionInline⟩) (by simp [ufModule, ufFns])
    rfl rfl rfl p x y n rep hx hy s ra R hp hxx hyy hsp hmem

end Generic

abbrev ufHost : Host := compiled.host
attribute [local instance] ufHost

abbrev ufInitBytes := LeanQbe.T.Examples.BenchmarkCertKit.ufInitBytes

@[expose] def findState0 : MachineData :=
  x64Init.initState (as := [i64, i64]) (compiled.bound "find") ufInitBytes (0x1000#64, 3#64, ())
@[expose] def unionState0 : MachineData :=
  x64Init.initState (as := [i64, i64, i64]) (compiled.bound "union") ufInitBytes
    (0x1000#64, 1#64, 2#64, ())
@[expose] def unionInlineState0 : MachineData :=
  x64Init.initState (as := [i64, i64, i64]) (compiled.bound "unionInline") ufInitBytes
    (0x1000#64, 1#64, 2#64, ())

/-- Concrete execution of `find` on `init 4` at `0x1000`: `find(0x1000, 3)` returns `3` in
`rax`. -/
theorem find_x64_nonvacuous :
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 3#64 ∧
        (st.data.dmem =⋆ uf 0x1000#64 4 id ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (compiled.bound "find"))
            (compiled.bound "find" + 8) ⋆ emp))
      ⟨findState0, Labels.label! "find"⟩ :=
  uf_find_abi_nonvacuous x64BenchAbi compiled ufFns_supportsSource

/-- Concrete execution of `union` (calling `find` twice) on `init 4` at `0x1000`. -/
theorem union_x64_nonvacuous :
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧
        (st.data.dmem =⋆ uf 0x1000#64 4 (merge id 1 2) ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (compiled.bound "union"))
            (compiled.bound "union" + 8) ⋆ emp) ∧
        merge id 1 2 1 = merge id 1 2 2 ∧ merge id 1 2 0 ≠ merge id 1 2 1)
      ⟨unionState0, Labels.label! "union"⟩ :=
  uf_unionLike_abi_nonvacuous x64BenchAbi compiled ufFns_supportsSource
    (fn := ⟨"union", [i64, i64, i64], [], union⟩) (by simp [ufModule, ufFns]) rfl rfl rfl

/-- Concrete execution of `unionInline` on `init 4` at `0x1000`. -/
theorem unionInline_x64_nonvacuous :
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧
        (st.data.dmem =⋆ uf 0x1000#64 4 (merge id 1 2) ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (compiled.bound "unionInline"))
            (compiled.bound "unionInline" + 8) ⋆ emp) ∧
        merge id 1 2 1 = merge id 1 2 2 ∧ merge id 1 2 0 ≠ merge id 1 2 1)
      ⟨unionInlineState0, Labels.label! "unionInline"⟩ :=
  uf_unionLike_abi_nonvacuous x64BenchAbi compiled ufFns_supportsSource
    (fn := ⟨"unionInline", [i64, i64, i64], [], unionInline⟩) (by simp [ufModule, ufFns])
    rfl rfl rfl

end LeanQbe.T.Amd64.UnionFind
