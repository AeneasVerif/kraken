module

import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.KStep
import Kraken.Eval
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Kraken.X64.Semantics
meta import Kraken.X64.Semantics
import Kraken.X64.Sep

/-!
# Track C Held Benchmark: Amd64 (X64) `KStep` over C Structs (`record → bytes`)

Benchmarks X64 `movq`/`movl`/`addq`/`addl` stepping (`kprologue` / `kstep` / `kframe`)
refolding into structural `S.At` / `S.toBytes` over real repo C layouts:
1. `KissatDimacs` (`32B`): `movq`/`addq`/`movq` read-modify-write
2. `ArAigDesc` (`32B`): `of_region_frame` → `movq`/`movl` → `region` collapse
3. Padded `BstNode` (`24B`, 4B `_pad0`): `movl`/`addl`/`movl`/`movq` preserving `_pad0`
4. Nested `OuterDimacs` (`48B`, embedded `KissatDimacs d`): refolding into nested `set_d_mv`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.FrameCalc.RecordX64KStepBenchTest

open Std Std.ExtHashMap Kraken.X64.Parser
open Kraken (WellFormedLayout)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

c0_record_bytes! [ArAigDesc, BstNode, OuterDimacs] "
typedef struct {
  u64 aig;
  u64 olit;
  u32 M;
  u32 I;
  u32 A;
  u32 O;
} ArAigDesc;

typedef struct {
  u64 left;
  u32 key;
  u64 right;
} BstNode;

typedef struct {
  u64 mv;
  u64 nc;
  u64 cur;
  u64 val;
} KissatDimacs;

typedef struct {
  KissatDimacs d;
  u64 arena_cap;
  u64 wcap;
} OuterDimacs;
"

private abbrev x64W : Nat :=
  instToExprWidth.toExpr.match_1 (fun _ => Nat)
    (@AddressSize.address_size (AddressSize.mk Width.W64))
    (fun _ => 8) (fun _ => 16) (fun _ => 32) (fun _ => 64)

private theorem ksimp_setWidth_to_w (x : BitVec 64) : BitVec.setWidth x64W x = x := by
  dsimp [x64W, AddressSize.address_size]; exact BitVec.setWidth_eq x

private theorem ksimp_bv_ofNat_u64_w (u : UInt64) :
    BitVec.ofNat x64W (u.toBitVec.toNat >>> 0) = u.toBitVec := by
  simp [x64W, AddressSize.address_size, Nat.shiftRight_zero, BitVec.ofNat_uInt64ToNat]

private theorem ksimp_bv_ofNat_u64_w2 (u : UInt64) :
    BitVec.ofNat x64W u.toNat = u.toBitVec := by
  simp [x64W, AddressSize.address_size, BitVec.ofNat_uInt64ToNat]

private theorem ksimp_setWidth_w (x : BitVec x64W) : BitVec.setWidth 64 x = x := by
  dsimp [x64W, AddressSize.address_size]; exact BitVec.setWidth_eq x

private theorem ksimp_toInt_w (u : UInt64) : @BitVec.toInt x64W u.toBitVec = u.toBitVec.toInt := rfl
private theorem ksimp_ofInt_w (i : Int) : BitVec.ofInt x64W i = BitVec.ofInt 64 i := rfl
private theorem ksimp_int64_toInt_8 : (8 : Int64).toInt = 8 := rfl
private theorem ksimp_int64_toInt_16 : (16 : Int64).toInt = 16 := rfl
private theorem ksimp_int64_toInt_20 : (20 : Int64).toInt = 20 := rfl
private theorem ksimp_int64_toInt_24 : (24 : Int64).toInt = 24 := rfl
private theorem ksimp_int64_toInt_32 : (32 : Int64).toInt = 32 := rfl

private theorem ksimp_ofInt_ofBytes64 (v : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes 64 8 rfl v

private theorem ksimp_ofInt_ofBytes32 (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v.toInt)) = v :=
  BitVec.ofInt_ofBytes_toBytes 32 4 rfl v

private theorem setWidth32_setWidth64 (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  ext i hi; simp

attribute [local ksimp] ksimp_setWidth_to_w ksimp_bv_ofNat_u64_w ksimp_bv_ofNat_u64_w2
  ksimp_setWidth_w ksimp_toInt_w ksimp_ofInt_w
  ksimp_int64_toInt_8 ksimp_int64_toInt_16
  ksimp_int64_toInt_20 ksimp_int64_toInt_24 ksimp_int64_toInt_32
  ksimp_ofInt_ofBytes64 ksimp_ofInt_ofBytes32 setWidth32_setWidth64
  Nat.shiftRight_zero BitVec.ofNat_toNat BitVec.setWidth_eq

/-! ## 1. `KissatDimacs` (`32B`): `movq`/`addq`/`movq` -/

def x64_dimacs_upd_prog : Program := ⸨prog|
  movq (%rdi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  movq 8(%rdi), %rcx
  movq %rcx, 24(%rdi)
⸩

theorem x64_dimacs_upd_correct [layout : WellFormedLayout x64_dimacs_upd_prog]
    (s₀ : MachineData)
    (d : KissatDimacs) (R : DataMem → Prop)
    (h_mem : (Eq (d.At s₀.regs.rdi.toBitVec) ⋆ R) s₀.dmem) :
    Eventually (step1 x64_dimacs_upd_prog.toExecutable)
      (fun s' =>
        s'.1.regs.rax = UInt64.ofBitVec (d.mv + 1#64) ∧
        s'.1.regs.rcx = UInt64.ofBitVec d.nc ∧
        (Eq (({ d with mv := d.mv + 1#64, val := d.nc } : KissatDimacs).At
            s₀.regs.rdi.toBitVec) ⋆ R)
          s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue x64_dimacs_upd_prog with s₀
  simp only at h_mem
  sym =>
  kstep; kframe; kstep; kframe; kstep; kframe; kstep; kframe; kstep
  tactic =>
  apply Eventually.done
  refine ⟨?_, ?_, ?_⟩
  · simp +zetaDelta only [Nat.shiftRight_zero, BitVec.ofNat_toNat]
    exact congrArg UInt64.ofBitVec (BitVec.add_comm 1#64 d.mv)
  · rfl
  · framecalc

/-! ## 2. `ArAigDesc` (`32B`): `of_region_frame` → `movq`/`movl` → `region` -/

def x64_ar_region_prog : Program := ⸨prog|
  movq %rsi, (%rdi)
  movq %rdx, 8(%rdi)
  movl %ecx, 16(%rdi)
  movl %r8d, 20(%rdi)
  movl %r9d, 24(%rdi)
  movl 24(%rdi), %eax
  movq 8(%rdi), %r10
⸩

theorem x64_ar_region_correct [layout : WellFormedLayout x64_ar_region_prog]
    (s₀ : MachineData)
    (R : DataMem → Prop)
    (h_mem : (region s₀.regs.rdi.toBitVec 32 ⋆ R) s₀.dmem) :
    Eventually (step1 x64_ar_region_prog.toExecutable)
      (fun s' =>
        s'.1.regs.r10 = s₀.regs.rdx ∧
        (region s₀.regs.rdi.toBitVec 32 ⋆ R) s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  obtain ⟨d0, hd0⟩ := ArAigDesc.of_region_frame h_mem
  clear h_mem
  kprologue x64_ar_region_prog with s₀
  simp only at hd0
  sym =>
  kstep; kframe; kstep; kframe; kstep; kframe; kstep; kframe; kstep; kframe
  kstep; kframe; kstep; kframe; kstep
  tactic =>
  apply Eventually.done
  refine ⟨?_, ?_⟩
  · rfl
  · framecalc

/-! ## 3. Padded `BstNode` (`24B`): `movl`/`addl`/`movl`/`movq` preserving `_pad0` -/

def x64_bst_prog : Program := ⸨prog|
  movl 8(%rdi), %eax
  addl $1, %eax
  movl %eax, 8(%rdi)
  movq %rsi, 16(%rdi)
  movq (%rdi), %r8
⸩

theorem x64_bst_correct [layout : WellFormedLayout x64_bst_prog] (s₀ : MachineData)
    (b : BstNode) (R : DataMem → Prop)
    (h_mem : (Eq (b.At s₀.regs.rdi.toBitVec) ⋆ R) s₀.dmem) :
    Eventually (step1 x64_bst_prog.toExecutable)
      (fun s' =>
        s'.1.regs.r8 = UInt64.ofBitVec b.left ∧
        (Eq (({ b with key := b.key + 1#32, right := s₀.regs.rsi.toBitVec } : BstNode).At
            s₀.regs.rdi.toBitVec) ⋆ R)
          s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue x64_bst_prog with s₀
  simp only at h_mem
  sym =>
  kstep; kframe; kstep; kframe; kstep; kframe; kstep; kframe; kstep
  tactic =>
  apply Eventually.done
  refine ⟨?_, ?_⟩
  · rfl
  · framecalc

/-! ## 4. Nested `OuterDimacs` (`48B`): X64 update refolding into nested `d` + outer fields -/

def x64_outer_dimacs_prog : Program := ⸨prog|
  movq (%rdi), %rax
  addq $1, %rax
  movq %rax, (%rdi)
  movq %rsi, 32(%rdi)
  movq 8(%rdi), %rcx
⸩

theorem x64_outer_dimacs_correct [layout : WellFormedLayout x64_outer_dimacs_prog]
    (s₀ : MachineData)
    (o : OuterDimacs) (R : DataMem → Prop)
    (h_mem : (Eq (o.At s₀.regs.rdi.toBitVec) ⋆ R) s₀.dmem) :
    Eventually (step1 x64_outer_dimacs_prog.toExecutable)
      (fun s' =>
        s'.1.regs.rcx = UInt64.ofBitVec o.d.nc ∧
        (Eq (({ o with d := { o.d with mv := o.d.mv + 1#64 }, arena_cap := s₀.regs.rsi.toBitVec }
            : OuterDimacs).At s₀.regs.rdi.toBitVec) ⋆ R)
          s'.1.dmem)
      ⟨s₀, layout.start⟩ := by
  kprologue x64_outer_dimacs_prog with s₀
  simp only at h_mem
  sym =>
  kstep; kframe; kstep; kframe; kstep; kframe; kstep; kframe; kstep
  tactic =>
  apply Eventually.done
  refine ⟨?_, ?_⟩
  · rfl
  · framecalc

#eval Lean.collectAxioms ``x64_dimacs_upd_correct
#eval Lean.collectAxioms ``x64_ar_region_correct
#eval Lean.collectAxioms ``x64_bst_correct
#eval Lean.collectAxioms ``x64_outer_dimacs_correct

end LeanQbeTest.T.FrameCalc.RecordX64KStepBenchTest
