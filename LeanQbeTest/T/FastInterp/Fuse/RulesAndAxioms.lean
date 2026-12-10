/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.VM
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.FuseLemmas
import LeanQbeTest.T.FastInterp.BsHarness
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbeTest.T.FastInterp.BsHarness
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Superinstruction Fusion Rule Tests & Axiom Audit (`Fuse.RulesAndAxioms`)

Sharded from `FastInterpFuseTest` (Sections 5..6): `incjlt`, `matchZeroBr?`, coalesced self-index,
`jsgt8`, `jvgt`, and single-line `#print axioms` checks (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbeTest.T.FastInterp.BsHarness

/-! ## 1. In-Place Increment-Branch (`incjlt`) Fusion on Valid `Prog` -/

private def incjltCode : Array Instr := #[
  .movI 2 0,
  .movI 3 0,
  .addM 3 3 2 fullMask64,
  .addI 2 2 1 fullMask64,
  .cmp 2 4 2 0 0,
  .jnz 4 2,
  .ret 3
]

private def incjltProg : Prog := {
  code := incjltCode
  fns := #[⟨0, 7, 1, 1, 5⟩]
  fnNames := #["sum_up"]
}

private def incjltFused : Prog := fuse incjltProg
private def incjltFn : FnInfo := entryFnAt incjltProg 0
private def incjltFusedFn : FnInfo := entryFnAt incjltFused 0

#guard incjltFused.code.size < incjltProg.code.size
#guard incjltFused.code.any (fun | .incjlt _ _ _ => true | _ => false)
#guard dispatchCount incjltFused 0 [10] [] 200 * 100 ≤
  dispatchCount incjltProg 0 [10] [] 200 * 70

private theorem incjlt_wf : incjltProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem incjlt_cl : incjltProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem incjlt_find : incjltProg.findFn "sum_up" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

theorem incjlt_fused_halts :
    VM.SafeHalts incjltFused (initVMState incjltFusedFn [10] ByteArray.empty) :=
  halts_fused_of_avm_done incjltProg "sum_up" 0 incjltFn [10] ∅ ByteArray.empty 200
    incjlt_wf incjlt_cl incjlt_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, incjlt_find]; decide)

#guard (runSafeWith incjltFused incjltFusedFn [10] ByteArray.empty incjlt_fused_halts).1 == [45]

/-! ## 2. Generalized `matchZeroBr?` (`jeqI 0`, `jneI 0`) + `incjlt` (`o=5`) -/

private def zeroBrCode : Array Instr := #[
  .movI 1 0,
  .movI 2 0,
  .andI 3 1 1,
  .cmpI 0 4 3 0 0,
  .jeqI 4 0 7,
  .addI 2 2 1 fullMask64,
  .jmp 8,
  .addI 2 2 10 fullMask64,
  .addI 1 1 1 fullMask64,
  .cmp 5 4 1 0 0,
  .jeqI 4 0 2,
  .cmpI 4 4 2 0 0,
  .jneI 4 0 14,
  .ret 0,
  .ret 2
]

private def zeroBrProg : Prog := {
  code := zeroBrCode
  fns := #[⟨0, 15, 1, 1, 5⟩]
  fnNames := #["even_odd"]
}

private def zeroBrFused : Prog := fuse zeroBrProg
private def zeroBrFn : FnInfo := entryFnAt zeroBrProg 0
private def zeroBrFusedFn : FnInfo := entryFnAt zeroBrFused 0

#guard zeroBrFused.code.size < zeroBrProg.code.size
#guard zeroBrFused.code.any (fun | .jtst _ _ _ => true | _ => false)
#guard zeroBrFused.code.any (fun | .incjlt _ _ _ => true | _ => false)
#guard zeroBrFused.code.any (fun | .jneI 2 0 _ => true | _ => false)
#guard !(zeroBrFused.code.any fun
  | .cmp _ _ _ _ _ | .cmpI _ _ _ _ _ => true | _ => false)
#guard dispatchCount zeroBrFused 0 [4] [] 200 * 100 ≤
  dispatchCount zeroBrProg 0 [4] [] 200 * 55

private theorem zeroBr_wf : zeroBrProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem zeroBr_cl : zeroBrProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem zeroBr_find : zeroBrProg.findFn "even_odd" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

theorem zeroBr_fused_halts :
    VM.SafeHalts zeroBrFused (initVMState zeroBrFusedFn [4] ByteArray.empty) :=
  halts_fused_of_avm_done zeroBrProg "even_odd" 0 zeroBrFn [4] ∅ ByteArray.empty 200
    zeroBr_wf zeroBr_cl zeroBr_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, zeroBr_find]; decide)

#guard (runSafeWith zeroBrFused zeroBrFusedFn [4] ByteArray.empty zeroBr_fused_halts).1 == [22]

/-! ## 3. Coalesced Self-Index (`t == i`) in `ld4x` and `st4x` -/

private def coalesceIdxCode : Array Instr := #[
  .shlI 1 1 2 fullMask64,
  .addM 3 0 1 fullMask64,
  .ld4 1 3 0xffffffff,
  .shlI 1 1 2 fullMask64,
  .addM 3 0 1 fullMask64,
  .ld4 2 3 0xffffffff,
  .movI 1 3,
  .shlI 1 1 2 fullMask64,
  .addM 3 0 1 fullMask64,
  .st4 2 3,
  .addI 3 0 12 fullMask64,
  .ld4 4 3 0xffffffff,
  .ret 4
]

private def coalesceIdxProg : Prog := {
  code := coalesceIdxCode
  fns := #[⟨0, 13, 2, 1, 5⟩]
  fnNames := #["coal_idx"]
}

private def coalesceIdxFused : Prog := fuse coalesceIdxProg
private def coalesceIdxFn : FnInfo := entryFnAt coalesceIdxProg 0
private def coalesceIdxFusedFn : FnInfo := entryFnAt coalesceIdxFused 0

#guard coalesceIdxFused.code.size < coalesceIdxProg.code.size
#guard coalesceIdxFused.code.any (fun | .ld4x _ _ _ _ _ => true | _ => false)
#guard coalesceIdxFused.code.any (fun | .st4x _ _ _ _ => true | _ => false)
#guard !(coalesceIdxFused.code.any fun
  | .shlI _ _ _ _ | .st4 _ _ => true | _ => false)
#guard dispatchCount coalesceIdxFused 0 [0, 1] (List.replicate 16 0) 200 * 100 ≤
  dispatchCount coalesceIdxProg 0 [0, 1] (List.replicate 16 0) 200 * 60

private def coalInBs : ByteArray := ByteArray.mk #[
  0, 0, 0, 0,
  2, 0, 0, 0,
  0x2a, 0, 0, 0,
  0, 0, 0, 0
]
private def coalInitList : List UInt8 := coalInBs.data.toList
private def coalMem : ByteArray := initMemRaw coalInBs ByteArray.empty 0

private theorem coal_wf : coalesceIdxProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem coal_cl : coalesceIdxProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem coal_find : coalesceIdxProg.findFn "coal_idx" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem coal_mem_lt : coalMem.size < USize.size :=
  initMemRaw_lt_usize coalInBs 0 (by decide)
private theorem coal_mem_ref : MemRefines coalMem (coalInitList.At 0#64) := by
  simpa [coalMem, coalInitList] using initMemRaw_refines_bs coalInBs 0 (by decide)

theorem coal_fused_halts :
    VM.SafeHalts coalesceIdxFused (initVMState coalesceIdxFusedFn [0, 1] coalMem) :=
  halts_fused_of_runBs coalesceIdxProg "coal_idx" 0 coalesceIdxFn [0, 1]
    coalInitList coalMem 100 coal_wf coal_cl coal_find (by decide) (by decide)
    coal_mem_lt coal_mem_ref (by decide)

#guard (runSafeWith coalesceIdxFused coalesceIdxFusedFn [0, 1]
  coalMem coal_fused_halts).1 == [0x2a]

/-! ## 4. Signed-Byte `cmpI 9 _ _ 1 56 -> .jnz` (`jsgt8`) Fusion -/

private def sge1ByteCode : Array Instr := #[
  .cmpI 9 1 0 1 56,
  .jnz 1 4,
  .movI 2 0,
  .ret 2,
  .movI 2 1,
  .ret 2
]

private def sge1ByteProg : Prog := {
  code := sge1ByteCode
  fns := #[⟨0, 6, 1, 1, 3⟩]
  fnNames := #["sge1_byte"]
}

private def sge1ByteFused : Prog := fuse sge1ByteProg
private def sge1ByteFn : FnInfo := entryFnAt sge1ByteProg 0
private def sge1ByteFusedFn : FnInfo := entryFnAt sge1ByteFused 0

#guard sge1ByteFused.code.size < sge1ByteProg.code.size
#guard sge1ByteFused.code.any (fun | .jsgt8 0 _ => true | _ => false)
#guard !(sge1ByteFused.code.any (fun | .cmpI _ _ _ _ _ => true | _ => false))
#guard dispatchCount sge1ByteFused 0 [1] [] 50 < dispatchCount sge1ByteProg 0 [1] [] 50
#guard dispatchCount sge1ByteFused 0 [255] [] 50 < dispatchCount sge1ByteProg 0 [255] [] 50
#guard dispatchCount sge1ByteFused 0 [1] [] 50 == 3
#guard dispatchCount sge1ByteFused 0 [255] [] 50 == 3

private def sge1ByteLiveProg : Prog := {
  code := #[
    .cmpI 9 1 0 1 56,
    .jnz 1 3,
    .ret 1,
    .movI 2 1,
    .ret 2
  ]
  fns := #[⟨0, 5, 1, 1, 3⟩]
  fnNames := #["sge1_live"]
}

#guard !((fuse sge1ByteLiveProg).code.any (fun | .jsgt8 _ _ => true | _ => false))

private theorem sge1Byte_wf : sge1ByteProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem sge1Byte_cl : sge1ByteProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem sge1Byte_find : sge1ByteProg.findFn "sge1_byte" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

theorem sge1Byte_fused_halts :
    VM.SafeHalts sge1ByteFused (initVMState sge1ByteFusedFn [1] ByteArray.empty) :=
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [1] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide)

theorem sge1Byte_neg_halts :
    VM.SafeHalts sge1ByteFused (initVMState sge1ByteFusedFn [255] ByteArray.empty) :=
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [255] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide)

#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [0] ByteArray.empty (
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [0] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide))).1 == [0]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [1] ByteArray.empty sge1Byte_fused_halts).1 == [1]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [127] ByteArray.empty (
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [127] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide))).1 == [1]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [128] ByteArray.empty (
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [128] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide))).1 == [0]
#guard
  (runSafeWith sge1ByteFused sge1ByteFusedFn [255] ByteArray.empty sge1Byte_neg_halts).1 == [0]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [0xffffffffffffff01] ByteArray.empty (
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [0xffffffffffffff01] ∅
    ByteArray.empty 50 sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide)
    initMem_empty_lt (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide))).1 == [1]

/-! ## 5. Indexed Value Compare `.addM + .ld1 + .cmpI 9 _ _ 1 56 + .jnz` (`jvgt`) Fusion -/

private def jvgtSge1Code : Array Instr := #[
  .addM 2 0 1 fullMask64,
  .ld1 3 2 0xff,
  .cmpI 9 4 3 1 56,
  .jnz 4 6,
  .movI 5 10,
  .ret 5,
  .movI 5 20,
  .ret 5
]

private def jvgtSge1Prog : Prog := {
  code := jvgtSge1Code
  fns := #[⟨0, 8, 2, 1, 6⟩]
  fnNames := #["jvgt_sge1"]
}

private def jvgtSge1Fused : Prog := fuse jvgtSge1Prog
private def jvgtSge1Fn : FnInfo := entryFnAt jvgtSge1Prog 0
private def jvgtSge1FusedFn : FnInfo := entryFnAt jvgtSge1Fused 0

private def jvgtSge1InBs : ByteArray := ByteArray.mk #[0x00, 0x01, 0xff, 0x7f]
private def jvgtSge1InitList : List UInt8 := jvgtSge1InBs.data.toList
private def jvgtSge1Mem : ByteArray := initMemRaw jvgtSge1InBs ByteArray.empty 0

#guard jvgtSge1Fused.code.size < jvgtSge1Prog.code.size
#guard jvgtSge1Fused.code.any (fun | .jvgt 0 1 _ => true | _ => false)
#guard !(jvgtSge1Fused.code.any (fun
  | .addM _ _ _ _ | .ld1 _ _ _ | .cmpI _ _ _ _ _ | .jnz _ _ => true | _ => false))
#guard dispatchCount jvgtSge1Fused 0 [0, 1] [0, 1, 255, 127] 50 * 2 ==
  dispatchCount jvgtSge1Prog 0 [0, 1] [0, 1, 255, 127] 50
#guard dispatchCount jvgtSge1Fused 0 [0, 2] [0, 1, 255, 127] 50 * 2 ==
  dispatchCount jvgtSge1Prog 0 [0, 2] [0, 1, 255, 127] 50

private def jvgtSge1LiveProg : Prog := {
  code := #[
    .addM 2 0 1 fullMask64,
    .ld1 3 2 0xff,
    .cmpI 9 4 3 1 56,
    .jnz 4 5,
    .ret 3,
    .movI 5 20,
    .ret 5
  ]
  fns := #[⟨0, 7, 2, 1, 6⟩]
  fnNames := #["jvgt_live"]
}

#guard !((fuse jvgtSge1LiveProg).code.any (fun | .jvgt _ _ _ => true | _ => false))

private theorem jvgtSge1_wf : jvgtSge1Prog.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem jvgtSge1_cl : jvgtSge1Prog.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem jvgtSge1_find : jvgtSge1Prog.findFn "jvgt_sge1" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem jvgtSge1_mem_lt : jvgtSge1Mem.size < USize.size :=
  initMemRaw_lt_usize jvgtSge1InBs 0 (by decide)
private theorem jvgtSge1_mem_ref : MemRefines jvgtSge1Mem (jvgtSge1InitList.At 0#64) := by
  simpa [jvgtSge1Mem, jvgtSge1InitList] using initMemRaw_refines_bs jvgtSge1InBs 0 (by decide)

theorem jvgtSge1_fused_halts :
    VM.SafeHalts jvgtSge1Fused (initVMState jvgtSge1FusedFn [0, 1] jvgtSge1Mem) :=
  halts_fused_of_runBs jvgtSge1Prog "jvgt_sge1" 0 jvgtSge1Fn [0, 1]
    jvgtSge1InitList jvgtSge1Mem 50 jvgtSge1_wf jvgtSge1_cl jvgtSge1_find (by decide) (by decide)
    jvgtSge1_mem_lt jvgtSge1_mem_ref (by decide)

theorem jvgtSge1_neg_halts :
    VM.SafeHalts jvgtSge1Fused (initVMState jvgtSge1FusedFn [0, 2] jvgtSge1Mem) :=
  halts_fused_of_runBs jvgtSge1Prog "jvgt_sge1" 0 jvgtSge1Fn [0, 2]
    jvgtSge1InitList jvgtSge1Mem 50 jvgtSge1_wf jvgtSge1_cl jvgtSge1_find (by decide) (by decide)
    jvgtSge1_mem_lt jvgtSge1_mem_ref (by decide)

#guard (runSafeWith jvgtSge1Fused jvgtSge1FusedFn [0, 0] jvgtSge1Mem (
  halts_fused_of_runBs jvgtSge1Prog "jvgt_sge1" 0 jvgtSge1Fn [0, 0]
    jvgtSge1InitList jvgtSge1Mem 50 jvgtSge1_wf jvgtSge1_cl jvgtSge1_find (by decide) (by decide)
    jvgtSge1_mem_lt jvgtSge1_mem_ref (by decide))).1 == [10]
#guard
  (runSafeWith jvgtSge1Fused jvgtSge1FusedFn [0, 1] jvgtSge1Mem jvgtSge1_fused_halts).1 == [20]
#guard
  (runSafeWith jvgtSge1Fused jvgtSge1FusedFn [0, 2] jvgtSge1Mem jvgtSge1_neg_halts).1 == [10]
#guard (runSafeWith jvgtSge1Fused jvgtSge1FusedFn [0, 3] jvgtSge1Mem (
  halts_fused_of_runBs jvgtSge1Prog "jvgt_sge1" 0 jvgtSge1Fn [0, 3]
    jvgtSge1InitList jvgtSge1Mem 50 jvgtSge1_wf jvgtSge1_cl jvgtSge1_find (by decide) (by decide)
    jvgtSge1_mem_lt jvgtSge1_mem_ref (by decide))).1 == [20]

/-! ## 5b. `FUSEAMODE-AFFINE2` 2-Level Affine `addI` Chain & Indexed Base/Idx `disp` Folding -/

private def affine2Code : Array Instr := #[
  .addI 3 1 3 fullMask64,
  .addI 8 3 1 fullMask64,
  .shlI 5 3 2 fullMask64,
  .shlI 9 8 2 fullMask64,
  .addM 6 0 5 fullMask64,
  .addM 10 0 9 fullMask64,
  .ld4 7 6 0xffffffff,
  .ld4 11 10 0xffffffff,
  .addI 3 2 16 fullMask64,
  .addI 4 1 1 fullMask64,
  .ld8x 5 3 4 8 fullMask64,
  .addM 6 7 11 fullMask64,
  .addM 0 6 5 fullMask64,
  .ret 0
]

private def affine2Prog : Prog := {
  code := affine2Code
  fns := #[⟨0, 14, 3, 1, 12⟩]
  fnNames := #["affine2_fold"]
}

private def affine2Fused : Prog := fuse affine2Prog
private def affine2Fn : FnInfo := entryFnAt affine2Prog 0
private def affine2FusedFn : FnInfo := entryFnAt affine2Fused 0

#guard affine2Fused.code == #[
  .ld4x 7 0 1 12 0xffffffff,
  .ld4x 11 0 1 16 0xffffffff,
  .ld8x 5 2 1 32 fullMask64,
  .addM 6 7 11 fullMask64,
  .addM 0 6 5 fullMask64,
  .ret 0
]

-- Negative guard: if intermediate `s3 = ref + 3` remains live (`ret 3`), `s3` is not dropped
private def affine2LiveProg : Prog := {
  code := #[
    .addI 3 1 3 fullMask64,
    .shlI 5 3 2 fullMask64,
    .addM 6 0 5 fullMask64,
    .ld4 7 6 0xffffffff,
    .addM 0 7 3 fullMask64,
    .ret 0
  ]
  fns := #[⟨0, 6, 2, 1, 8⟩]
  fnNames := #["affine2_live"]
}

#guard (fuse affine2LiveProg).code.any (fun | .addI 3 1 3 _ => true | _ => false)

private def affine2InBs : ByteArray := ByteArray.mk (
  Array.replicate 16 0 ++
  #[10, 0, 0, 0, 20, 0, 0, 0] ++
  Array.replicate 16 0 ++
  #[12, 0, 0, 0, 0, 0, 0, 0] ++
  Array.replicate 16 0
)
private def affine2InitList : List UInt8 := affine2InBs.data.toList
private def affine2Mem : ByteArray := initMemRaw affine2InBs ByteArray.empty 0

private theorem affine2_wf : affine2Prog.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem affine2_cl : affine2Prog.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem affine2_find : affine2Prog.findFn "affine2_fold" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem affine2_mem_lt : affine2Mem.size < USize.size :=
  initMemRaw_lt_usize affine2InBs 0 (by decide)
private theorem affine2_mem_ref : MemRefines affine2Mem (affine2InitList.At 0#64) := by
  simpa [affine2Mem, affine2InitList] using initMemRaw_refines_bs affine2InBs 0 (by decide)

theorem affine2_fused_halts :
    VM.SafeHalts affine2Fused (initVMState affine2FusedFn [0, 1, 0] affine2Mem) :=
  halts_fused_of_runBs affine2Prog "affine2_fold" 0 affine2Fn [0, 1, 0]
    affine2InitList affine2Mem 50 affine2_wf affine2_cl affine2_find (by decide) (by decide)
    affine2_mem_lt affine2_mem_ref (by decide)

#guard
  (runSafeWith affine2Fused affine2FusedFn [0, 1, 0] affine2Mem affine2_fused_halts).1 == [42]

/-! ## 5c. `JS8-NORM` Non-Adjacent & Post-`CleanJmp` Self-Coalesced Signed-8-Bit Normalization -/

private def js8NormCode : Array Instr := #[
  .cmpI 6 1 0 1 56,
  .movI 2 10,
  .jeqI 1 0 8,
  .cmpI 7 1 0 0xff 56,
  .movI 2 20,
  .jnz 1 12,
  .movI 2 30,
  .ret 2,
  .mov 3 0,
  .cmpI 9 3 3 1 56,
  .jmp 11,
  .jnz 3 13,
  .ret 2,
  .movI 2 40,
  .ret 2
]

private def js8NormProg : Prog := {
  code := js8NormCode
  fns := #[⟨0, 15, 1, 1, 4⟩]
  fnNames := #["js8_norm"]
}

private def js8NormFused : Prog := fuse js8NormProg
private def js8NormFn : FnInfo := entryFnAt js8NormProg 0
private def js8NormFusedFn : FnInfo := entryFnAt js8NormFused 0

#guard js8NormFused.code.size < js8NormProg.code.size
#guard !(js8NormFused.code.any fun | .cmpI .. => true | _ => false)
#guard js8NormFused.code.any (fun | .jsgt8 0 _ => true | _ => false)
#guard js8NormFused.code.any (fun | .jsgt8 3 _ => true | _ => false)
#guard js8NormFused.code.any (fun | .jslt8 0 _ => true | _ => false)

-- Negative guard: self-coalesced `cmpI 9 0 0 1 56` live on fallthrough exit must NOT fuse
private def selfJs8LiveProg : Prog := {
  code := #[
    .cmpI 9 0 0 1 56,
    .jmp 2,
    .jnz 0 4,
    .ret 0,
    .movI 1 1,
    .ret 1
  ]
  fns := #[⟨0, 6, 1, 1, 2⟩]
  fnNames := #["self_js8_live"]
}

#guard !((fuse selfJs8LiveProg).code.any fun | .jsgt8 .. => true | _ => false)

private theorem js8Norm_wf : js8NormProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem js8Norm_cl : js8NormProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem js8Norm_find : js8NormProg.findFn "js8_norm" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

theorem js8Norm_pos_halts :
    VM.SafeHalts js8NormFused (initVMState js8NormFusedFn [5] ByteArray.empty) :=
  halts_fused_of_avm_done js8NormProg "js8_norm" 0 js8NormFn [5] ∅ ByteArray.empty 50
    js8Norm_wf js8Norm_cl js8Norm_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, js8Norm_find]; decide)

theorem js8Norm_neg_halts :
    VM.SafeHalts js8NormFused (initVMState js8NormFusedFn [255] ByteArray.empty) :=
  halts_fused_of_avm_done js8NormProg "js8_norm" 0 js8NormFn [255] ∅ ByteArray.empty 50
    js8Norm_wf js8Norm_cl js8Norm_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, js8Norm_find]; decide)

#guard (runSafeWith js8NormFused js8NormFusedFn [0] ByteArray.empty (
  halts_fused_of_avm_done js8NormProg "js8_norm" 0 js8NormFn [0] ∅ ByteArray.empty 50
    js8Norm_wf js8Norm_cl js8Norm_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, js8Norm_find]; decide))).1 == [30]
#guard (runSafeWith js8NormFused js8NormFusedFn [5] ByteArray.empty js8Norm_pos_halts).1 == [40]
#guard (runSafeWith js8NormFused js8NormFusedFn [255] ByteArray.empty js8Norm_neg_halts).1 == [20]
#guard (runSafeWith js8NormFused js8NormFusedFn [128] ByteArray.empty (
  halts_fused_of_avm_done js8NormProg "js8_norm" 0 js8NormFn [128] ∅ ByteArray.empty 50
    js8Norm_wf js8Norm_cl js8Norm_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, js8Norm_find]; decide))).1 == [20]

/-! ## 6. Single-Line Kernel Axiom Footprint Checks (`<= std3`) -/


#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.cleanProgJmps_wf, ``LeanQbe.T.FastInterp.cleanProgJmps_closed,
  ``LeanQbe.T.FastInterp.cleanProgJmps_fn_spec, ``LeanQbe.T.FastInterp.cleanProgJmps_sound,
  ``LeanQbe.T.FastInterp.fuseCore_wf, ``LeanQbe.T.FastInterp.fuseCore_closed,
  ``LeanQbe.T.FastInterp.fuseCore_fn_spec, ``LeanQbe.T.FastInterp.fuseCore_sound,
  ``LeanQbe.T.FastInterp.fuseAmode_wf, ``LeanQbe.T.FastInterp.fuseAmode_closed,
  ``LeanQbe.T.FastInterp.fuseAmode_fn_spec, ``LeanQbe.T.FastInterp.fuseAmode_sound,
  ``LeanQbe.T.FastInterp.fuse_wf, ``LeanQbe.T.FastInterp.fuse_closed,
  ``LeanQbe.T.FastInterp.fuse_fn_spec, ``LeanQbe.T.FastInterp.fuse_sound,
  ``LeanQbe.T.FastInterp.tryMatch4_sim, ``LeanQbe.T.FastInterp.tryMatch3_sim,
  ``LeanQbe.T.FastInterp.tryMatch2_sim, ``LeanQbe.T.FastInterp.stepSafe_eq_dstep_super]
end LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms

namespace Ax
open LeanQbe.T.FastInterp LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms

private theorem incjlt_fused_halts_ax :
    VM.SafeHalts incjltFused (initVMState incjltFusedFn [10] ByteArray.empty) :=
  incjlt_fused_halts
private theorem zeroBr_fused_halts_ax :
    VM.SafeHalts zeroBrFused (initVMState zeroBrFusedFn [4] ByteArray.empty) :=
  zeroBr_fused_halts
private theorem coal_fused_halts_ax :
    VM.SafeHalts coalesceIdxFused (initVMState coalesceIdxFusedFn [0, 1] coalMem) :=
  coal_fused_halts
private theorem sge1Byte_fused_halts_ax :
    VM.SafeHalts sge1ByteFused (initVMState sge1ByteFusedFn [1] ByteArray.empty) :=
  sge1Byte_fused_halts
private theorem sge1Byte_neg_halts_ax :
    VM.SafeHalts sge1ByteFused (initVMState sge1ByteFusedFn [255] ByteArray.empty) :=
  sge1Byte_neg_halts
private theorem jvgtSge1_fused_halts_ax :
    VM.SafeHalts jvgtSge1Fused (initVMState jvgtSge1FusedFn [0, 1] jvgtSge1Mem) :=
  jvgtSge1_fused_halts
private theorem jvgtSge1_neg_halts_ax :
    VM.SafeHalts jvgtSge1Fused (initVMState jvgtSge1FusedFn [0, 2] jvgtSge1Mem) :=
  jvgtSge1_neg_halts
private theorem affine2_fused_halts_ax :
    VM.SafeHalts affine2Fused (initVMState affine2FusedFn [0, 1, 0] affine2Mem) :=
  affine2_fused_halts
private theorem js8Norm_pos_halts_ax :
    VM.SafeHalts js8NormFused (initVMState js8NormFusedFn [5] ByteArray.empty) :=
  js8Norm_pos_halts
private theorem js8Norm_neg_halts_ax :
    VM.SafeHalts js8NormFused (initVMState js8NormFusedFn [255] ByteArray.empty) :=
  js8Norm_neg_halts

/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.incjlt_fused_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incjlt_fused_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.zeroBr_fused_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroBr_fused_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.coal_fused_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coal_fused_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.sge1Byte_fused_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sge1Byte_fused_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.sge1Byte_neg_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sge1Byte_neg_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.jvgtSge1_fused_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jvgtSge1_fused_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.jvgtSge1_neg_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jvgtSge1_neg_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.affine2_fused_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms affine2_fused_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.js8Norm_pos_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms js8Norm_pos_halts_ax
/-- info:
'_private.LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms.0.Ax.js8Norm_neg_halts_ax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms js8Norm_neg_halts_ax

end Ax
