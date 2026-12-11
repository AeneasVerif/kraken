/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Wf
import LeanQbe.T.WfLemmas
import LeanQbe.T.WP
import LeanQbe.T.WPLemmas
import LeanQbe.T.Module
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Cell
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.CompileStack
import LeanQbe.T.FastInterp.CompileStackWfLemmas
import LeanQbe.T.FastInterp.CompileStackSound
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.FuseLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64Dec
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.CallBank
import LeanQbe.T.FastInterp.CallBankLemmas
import LeanQbe.T.FastInterp.Mem
import LeanQbeTest.T.Common.StrUtil
import LeanQbeTest.T.Common.StackAllocContCommon
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.CompileStack
meta import LeanQbe.T.FastInterp.CompileStackSound
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.Common.StackAllocContCommon

/-!
# Stage SA-3 `FastInterp` `Pack64VM` `stackAddr` (Opcode `132`) + `CallBank.sp` Verification Suite

M6 private-import leaf test (`rdeps == 0`, `<= std3`, `0` `sorry`/`unsafe`/`native_decide`):
1. Verified multi-frame module (`sa3_inner_frame` + `sa3_outer_frame`) where both caller and
   callee allocate local buffers via `Expr.stackalloc`, proving `ModuleOk` and exercising
   `CallBank.sp` push/pop across calls without clobbering the caller's stack frame.
2. Unconditional closed `<= std3` `AVM` (`sa1Loop_avm_returns`, `sa1Nested_avm_returns`,
   `sa3Outer_avm_returns`) and `Pack64VM.runPackedSafe` / `execPack64Stack` soundness theorems
   (`sa1Loop_pack64_sound`, `sa1Nested_pack64_sound`, `sa3Outer_pack64_sound`,
   `sa3Outer_execPack64Stack_sound`), discharging `compileStack` and stack-arena budget bounds in
   the Lean kernel via `t_kernel_rfl`.
3. Opcode `132` (`stackAddrOpcode`), lexical slab reuse, `FastInterp.compile` rejection guard, and
   fail-closed `compileStack` diagnostics (unaligned `spInit`, externs, duplicate names, bad align,
   `roAddr`).
4. Live 3-way bit-exact parity (`FlatInterp.interpFnStack == FastInterp.execPack64Stack == PrintC`
   ISO C99 compiled with `gcc -O2 -fsanitize=address,undefined -fno-sanitize-recover=all`) across
   SA-1 loop & nested allocations, multi-frame caller+callee, 4-level multi-frame `.stackalloc`
   chains, recursive `.stackalloc` IR frames, loops with `break`/`continue`, caller-pointer
   disjointness, and indirect `callTable` stack-allocating dispatch.
5. `#assert_std3` + `Lean.collectAxioms` (`<= std3`) kernel axiom purity guards across all stack
   compiler, `CallBank.sp`, `Pack64`, and soundness theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.StackallocFastInterpSa3Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbeTest.T.Common.StrUtil
open LeanQbeTest.T.Common.StackAllocContCommon
open FC.Head

/-! ## 1. Verified Multi-Frame Caller + Callee Module (`sa3MultiMod`) -/

/-- `sa3_inner_frame(y)`: allocates two nested 16-byte stack buffers (`pIn`, `pBuf`), stores
`y + 3` at `[pIn]`, `y * 2` at `[pIn + 8]`, `0` at `[pBuf]`, `11` at `[pBuf + 8]`, loads them
back and returns `3 * y + 14`. -/
private def sa3_inner_frame : Fn where
  name := "sa3_inner_frame"
  as := [i64]
  rs := [i64]
  body _ _ := fun (y, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun pIn doneIn =>
        .let_ ⟨.add i64, (.var pIn, .imm 8#64, ())⟩ fun (pIn8, ()) =>
        .let_ ⟨.add i64, (.var y, .imm 3#64, ())⟩ fun (ya, ()) =>
        .let_ ⟨.mul i64, (.var y, .imm 2#64, ())⟩ fun (yb, ()) =>
        .store (t := i64) (.var ya) (.var pIn)
        (.store (t := i64) (.var yb) (.var pIn8)
          (.stackalloc 16 8 (ts := [i64])
            (fun pBuf doneBuf =>
              .let_ ⟨.add i64, (.var pBuf, .imm 8#64, ())⟩ fun (pBuf8, ()) =>
              .store (t := i64) (.imm 0#64) (.var pBuf)
              (.store (t := i64) (.imm 11#64) (.var pBuf8)
                (.load i64 (.var pBuf8) fun b1 =>
                  .jump doneBuf (.var b1, ()))))
            (fun (b1, ()) =>
              .load i64 (.var pIn) fun a0 =>
              .load i64 (.var pIn8) fun a1 =>
              .let_ ⟨.add i64, (.var a0, .var a1, ())⟩ fun (s0, ()) =>
              .let_ ⟨.add i64, (.var s0, .var b1, ())⟩ fun (s1, ()) =>
              .jump doneIn (.var s1, ())))))
      (fun (r, ()) => .ret (.var r, ()))

/-- `sa3_outer_frame(x)`: allocates a 16-byte stack buffer `pOut`, stores `x + 5` and `100`,
calls `sa3_inner_frame(x + 5)`, reloads both caller stack cells after return (verifying
`CallBank.sp` push/pop isolation), and returns `4 * x + 134`. -/
private def sa3_outer_frame : Fn where
  name := "sa3_outer_frame"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun pOut doneOut =>
        .let_ ⟨.add i64, (.var pOut, .imm 8#64, ())⟩ fun (pOut8, ()) =>
        .let_ ⟨.add i64, (.var x, .imm 5#64, ())⟩ fun (oa, ()) =>
        .store (t := i64) (.var oa) (.var pOut)
        (.store (t := i64) (.imm 100#64) (.var pOut8)
          (.load i64 (.var pOut) fun arg0 =>
            .call "sa3_inner_frame" (as := [i64]) (bs := [i64]) (.var arg0, ())
              fun (sub, ()) =>
              .load i64 (.var pOut) fun ra =>
              .load i64 (.var pOut8) fun rb =>
              .let_ ⟨.add i64, (.var ra, .var rb, ())⟩ fun (s0, ()) =>
              .let_ ⟨.add i64, (.var s0, .var sub, ())⟩ fun (s1, ()) =>
              .jump doneOut (.var s1, ()))))
      (fun (r, ()) => .ret (.var r, ()))

private theorem sa3Inner_wf : sa3_inner_frame.Wf := by t_wf_reify
private theorem sa3Outer_wf : sa3_outer_frame.Wf := by t_wf_reify

private def sa3MultiMod : Module := ⟨[sa3_inner_frame, sa3_outer_frame], [], [], []⟩

private def sa3MultiEnv : Env
  | "sa3_inner_frame", [.bits 64], [.bits 64] =>
    fun (y, ()) m Q _ => Q (3#64 * y + 14#64, ()) m
  | "sa3_outer_frame", [.bits 64], [.bits 64] =>
    fun (x, ()) m Q _ => Q (4#64 * x + 134#64, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem bytes_to_two_cells {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs.length = 16) (hm : (R ⋆ bytes p bs) m) :
    (cell64 p (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))) ⋆
      (cell64 (p + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bs.drop 8))) ⋆ R)) m := by
  have ht : (bs.take 8).length = 8 := by simp [hlen]
  have hd : (bs.drop 8).length = 8 := by simp [hlen]
  have h1 : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have hsp : (R ⋆ (bytes p (bs.take 8) ⋆ bytes (p + 8#64) (bs.drop 8))) m := by
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hm
    rw [h1] at hb
    have hsplit := FC.bytes_append_split p (bs.take 8) (bs.drop 8) 8 ht (by simp [hlen])
    rwa [hsplit] at hb
  have hcells : (R ⋆ (cell64 p (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))) ⋆
      cell64 (p + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bs.drop 8))))) m :=
    Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ => Std.ExtHashMap.sep_mono
        (fun _ hb => FC.cell64_of_bytes p (bs.take 8) ht _ hb)
        (fun _ hb => FC.cell64_of_bytes (p + 8#64) (bs.drop 8) hd _ hb)) hsp
  exact sep_cast hcells (by ac_rfl)

private theorem two_cells_to_bytes_sep {p v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v0 ⋆ (cell64 (p + 8#64) v1 ⋆ R)) m) :
    (bytes p (Int.toBytes 8 v0.toInt ++ Int.toBytes 8 v1.toInt) ⋆ R) m := by
  have hm1 : ((bytes p (Int.toBytes 8 v0.toInt) ⋆
      bytes (p + 8#64) (Int.toBytes 8 v1.toInt)) ⋆ R) m :=
    sep_cast hm (by unfold cell64; ac_rfl)
  refine Std.ExtHashMap.sep_mono (fun m' hb => ?_) (fun _ h => h) hm1
  have hlen0 : (Int.toBytes 8 v0.toInt).length = 8 := Int.toBytes_length 8 v0.toInt
  have hlen1 : (Int.toBytes 8 v1.toInt).length = 8 := Int.toBytes_length 8 v1.toInt
  have hsplit := FC.bytes_append_split p (Int.toBytes 8 v0.toInt)
    (Int.toBytes 8 v1.toInt) 8 hlen0 (by simp [hlen0, hlen1])
  rwa [hsplit]

theorem sa3Inner_wp (Γ : Env) (y : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (hQ : Q (3#64 * y + 14#64, ()) m) :
    Func.wp Γ sa3_inner_frame.body (y, ()) m Q X := by
  dsimp only [Func.wp, sa3_inner_frame]
  refine head_wp_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro pIn bsIn _ hlenIn m1 hm1 doneIn hdoneIn
  have hmIn0 := bytes_to_two_cells hlenIn hm1
  refine head_wp_add rfl rfl ?_
  refine head_wp_add rfl rfl ?_
  refine head_wp_mul rfl rfl ?_
  refine head_wp_store rfl rfl (store_cell64 (y + 3#64) hmIn0) fun m2 hm2 => ?_
  have hm2' : (cell64 (pIn + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bsIn.drop 8))) ⋆
      (cell64 pIn (y + 3#64) ⋆ Eq m)) m2 := sep_cast hm2 (by ac_rfl)
  refine head_wp_store rfl rfl (store_cell64 (y * 2#64) hm2') fun m3 hm3 => ?_
  refine head_wp_stackalloc (H := Eq m3) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro pBuf bsBuf _ hlenBuf m4 hm4 doneBuf hdoneBuf
  have hmBuf0 := bytes_to_two_cells hlenBuf hm4
  refine head_wp_add rfl rfl ?_
  refine head_wp_store rfl rfl (store_cell64 0#64 hmBuf0) fun m5 hm5 => ?_
  have hm5' : (cell64 (pBuf + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bsBuf.drop 8))) ⋆
      (cell64 pBuf 0#64 ⋆ Eq m3)) m5 := sep_cast hm5 (by ac_rfl)
  refine head_wp_store rfl rfl (store_cell64 11#64 hm5') fun m6 hm6 => ?_
  refine head_wp_load rfl (loadVal_cell64 hm6) ?_
  refine hdoneBuf (11#64, ()) m6 ?_
  have hm6a : (cell64 pBuf 0#64 ⋆ (cell64 (pBuf + 8#64) 11#64 ⋆ Eq m3)) m6 := by
    dsimp only [Arg.val] at hm6; exact sep_cast hm6 (by ac_rfl)
  refine reclaim_stackalloc_of_framed (two_cells_to_bytes_sep hm6a)
    (by simp [Int.toBytes_length]) ?_
  intro m7 hm7; subst hm7
  have hm3a : (cell64 pIn (y + 3#64) ⋆ (cell64 (pIn + 8#64) (y * 2#64) ⋆ Eq m)) m3 := by
    dsimp only [Arg.val] at hm3; exact sep_cast hm3 (by ac_rfl)
  refine head_wp_load rfl (loadVal_cell64 hm3a) ?_
  refine head_wp_load rfl (loadVal_cell64 hm3) ?_
  refine head_wp_add rfl rfl ?_
  refine head_wp_add rfl rfl ?_
  refine hdoneIn (y + 3#64 + y * 2#64 + 11#64, ()) m3 ?_
  refine reclaim_stackalloc_of_framed (two_cells_to_bytes_sep hm3a)
    (by simp [Int.toBytes_length]) ?_
  intro m8 hm8; subst hm8
  dsimp only [wp, vals, Arg.val]
  have hres : y + 3#64 + y * 2#64 + 11#64 = 3#64 * y + 14#64 := by grind
  simpa [hres] using hQ

theorem sa3Outer_wp (Γ : Env)
    (hInner : ∀ (y : BitVec 64) (m0 : Mem 64),
      Γ "sa3_inner_frame" [i64] [i64] (y, ()) m0
        (fun r m' => r = (3#64 * y + 14#64, ()) ∧ m' = m0)
        (fun _ _ _ _ => False))
    (x : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hQ : Q (4#64 * x + 134#64, ()) m) :
    Func.wp Γ sa3_outer_frame.body (x, ()) m Q X := by
  dsimp only [Func.wp, sa3_outer_frame]
  refine head_wp_stackalloc (H := Eq m) rfl (checkStackAllocOk_iff.mp rfl) ?_
  intro pOut bsOut _ hlenOut m1 hm1 doneOut hdoneOut
  have hmOut0 := bytes_to_two_cells hlenOut hm1
  refine head_wp_add rfl rfl ?_
  refine head_wp_add rfl rfl ?_
  refine head_wp_store rfl rfl (store_cell64 (x + 5#64) hmOut0) fun m2 hm2 => ?_
  have hm2' : (cell64 (pOut + 8#64) (BitVec.ofInt 64 (Int.ofBytes (bsOut.drop 8))) ⋆
      (cell64 pOut (x + 5#64) ⋆ Eq m)) m2 := sep_cast hm2 (by ac_rfl)
  refine head_wp_store rfl rfl (store_cell64 100#64 hm2') fun m3 hm3 => ?_
  have hm3a : (cell64 pOut (x + 5#64) ⋆ (cell64 (pOut + 8#64) 100#64 ⋆ Eq m)) m3 := by
    dsimp only [Arg.val] at hm3; exact sep_cast hm3 (by ac_rfl)
  refine head_wp_load rfl (loadVal_cell64 hm3a) ?_
  rw [wp]
  refine ⟨fun r m' => r = (3#64 * (x + 5#64) + 14#64, ()) ∧ m' = m3,
    fun _ _ _ _ => False, hInner (x + 5#64) m3, ?_, fun _ _ _ _ hf => False.elim hf⟩
  rintro _ m4 ⟨rfl, rfl⟩
  refine head_wp_load rfl (loadVal_cell64 hm3a) ?_
  refine head_wp_load rfl (loadVal_cell64 hm3) ?_
  refine head_wp_add rfl rfl ?_
  refine head_wp_add rfl rfl ?_
  refine hdoneOut (x + 5#64 + 100#64 + (3#64 * (x + 5#64) + 14#64), ()) m4 ?_
  refine reclaim_stackalloc_of_framed (two_cells_to_bytes_sep hm3a)
    (by simp [Int.toBytes_length]) ?_
  intro m5 hm5; subst hm5
  dsimp only [wp, vals, Arg.val]
  have hres : x + 5#64 + 100#64 + (3#64 * (x + 5#64) + 14#64) = 4#64 * x + 134#64 := by grind
  simpa [hres] using hQ

theorem sa3MultiMod_acyclic : sa3MultiMod.checkAcyclic = true := by t_kernel_rfl

theorem sa3MultiMod_moduleOk : ModuleOk sa3MultiEnv sa3MultiMod := by
  refine Module.moduleOk_of_checkAcyclic sa3MultiMod_acyclic ?_ ?_
  · intro fn hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact sa3Inner_wf
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact sa3Outer_wf
      · nomatch hmem
  · intro fn hmem xs m Q X hspec
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rcases xs with ⟨y, ⟨⟩⟩
      exact sa3Inner_wp sa3MultiEnv y m Q X hspec
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · rcases xs with ⟨x, ⟨⟩⟩
        exact sa3Outer_wp sa3MultiEnv (fun _ _ => ⟨rfl, rfl⟩) x m Q X hspec
      · nomatch hmem

/-! ## 2. Kernel-Verified `compileStack` Compilation & Unconditional `<= std3` `AVM` / `Pack64VM`
Soundness on `saMod` & `sa3MultiMod` -/

private def mkZeroMem (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

private theorem mkZeroMem_size (n : Nat) : (mkZeroMem n).size = n :=
  Array.size_replicate

private theorem usize_gt_64k : (0x10000 : Nat) < USize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]

private def sa1Prog : FastInterp.Prog :=
  match FastInterp.compileStack saMod FastInterp.defaultFastStackSp with
  | .ok P => P
  | .error _ => default

private theorem sa1Prog_isOk :
    (FastInterp.compileStack saMod FastInterp.defaultFastStackSp).isOk = true := by
  t_kernel_rfl

theorem sa1Prog_compile :
    FastInterp.compileStack saMod FastInterp.defaultFastStackSp = .ok sa1Prog := by
  have h := sa1Prog_isOk
  dsimp only [sa1Prog]
  cases hc : FastInterp.compileStack saMod FastInterp.defaultFastStackSp with
  | error _ => rw [hc] at h; cases h
  | ok _ => rfl

private theorem sa1Prog_budget_ble :
    Nat.ble (0 + sa1Prog.totalStackBytes) FastInterp.defaultFastStackSp.toNat = true := by
  t_kernel_rfl

private def sa3MultiProg : FastInterp.Prog :=
  match FastInterp.compileStack sa3MultiMod FastInterp.defaultFastStackSp with
  | .ok P => P
  | .error _ => default

private theorem sa3MultiProg_isOk :
    (FastInterp.compileStack sa3MultiMod FastInterp.defaultFastStackSp).isOk = true := by
  t_kernel_rfl

theorem sa3MultiProg_compile :
    FastInterp.compileStack sa3MultiMod FastInterp.defaultFastStackSp = .ok sa3MultiProg := by
  have h := sa3MultiProg_isOk
  dsimp only [sa3MultiProg]
  cases hc : FastInterp.compileStack sa3MultiMod FastInterp.defaultFastStackSp with
  | error _ => rw [hc] at h; cases h
  | ok _ => rfl

private theorem sa3MultiProg_budget_ble :
    Nat.ble (0 + sa3MultiProg.totalStackBytes) FastInterp.defaultFastStackSp.toNat = true := by
  t_kernel_rfl

theorem sa1Loop_avm_returns (x : BitVec 64) {m_heap m_full : Mem 64}
    (hmem : (Eq m_heap ⋆ region 0#64 0x10000) m_full) :
    let P_f := FastInterp.fuse sa1Prog
    ∃ (steps : Nat) (m_full' : Mem 64),
      FastInterp.AVM.run P_f steps
        (FastInterp.AVM.init P_f "sa_loop_sum" [FastInterp.encVal (t := i64) x] m_full) =
        .done [FastInterp.encVal (t := i64) (4#64 * x + 6#64)] m_full' ∧
      (Eq m_heap ⋆ region 0#64 0x10000) m_full' := by
  obtain ⟨steps, rets, m_heap', m_full', hrun, hmOut, hEqR, hEqM⟩ :=
    FastInterp.compileStack_sound saMod_moduleOk rfl sa1Prog_compile
      (fn := saLoopSumFn) List.mem_cons_self (args := ((x, ()) : Tup Val [i64]))
      (Q := fun (r : Tup Val [i64]) m' => r = (4#64 * x + 6#64, ()) ∧ m' = m_heap)
      (spLo := 0) (Nat.le_of_ble_eq_true sa1Prog_budget_ble) hmem
      (saLoopSum_wp (Env.ofModule saMod saEnv) x m_heap _ _ ⟨rfl, rfl⟩)
  subst hEqR; subst hEqM
  obtain ⟨stepsF, hrunF⟩ := FastInterp.fuse_sound (FastInterp.compileStack_wf sa1Prog_compile) hrun
  exact ⟨stepsF, m_full', hrunF, hmOut⟩

theorem sa1Nested_avm_returns (x : BitVec 64) {m_heap m_full : Mem 64}
    (hmem : (Eq m_heap ⋆ region 0#64 0x10000) m_full) :
    let P_f := FastInterp.fuse sa1Prog
    ∃ (steps : Nat) (m_full' : Mem 64),
      FastInterp.AVM.run P_f steps
        (FastInterp.AVM.init P_f "sa_nested" [FastInterp.encVal (t := i64) x] m_full) =
        .done [FastInterp.encVal (t := i64) (x + 30#64)] m_full' ∧
      (Eq m_heap ⋆ region 0#64 0x10000) m_full' := by
  obtain ⟨steps, rets, m_heap', m_full', hrun, hmOut, hEqR, hEqM⟩ :=
    FastInterp.compileStack_sound saMod_moduleOk rfl sa1Prog_compile
      (fn := saNestedFn) (List.mem_cons_of_mem _ List.mem_cons_self)
      (args := ((x, ()) : Tup Val [i64]))
      (Q := fun (r : Tup Val [i64]) m' => r = (x + 30#64, ()) ∧ m' = m_heap)
      (spLo := 0) (Nat.le_of_ble_eq_true sa1Prog_budget_ble) hmem
      (saNested_wp (Env.ofModule saMod saEnv) x m_heap _ _ ⟨rfl, rfl⟩)
  subst hEqR; subst hEqM
  obtain ⟨stepsF, hrunF⟩ := FastInterp.fuse_sound (FastInterp.compileStack_wf sa1Prog_compile) hrun
  exact ⟨stepsF, m_full', hrunF, hmOut⟩

theorem sa3Outer_avm_returns (x : BitVec 64) {m_heap m_full : Mem 64}
    (hmem : (Eq m_heap ⋆ region 0#64 0x10000) m_full) :
    let P_f := FastInterp.fuse sa3MultiProg
    ∃ (steps : Nat) (m_full' : Mem 64),
      FastInterp.AVM.run P_f steps
        (FastInterp.AVM.init P_f "sa3_outer_frame" [FastInterp.encVal (t := i64) x] m_full) =
        .done [FastInterp.encVal (t := i64) (4#64 * x + 134#64)] m_full' ∧
      (Eq m_heap ⋆ region 0#64 0x10000) m_full' := by
  have hsig : ("sa3_inner_frame", [i64], [i64]) ∈ sa3MultiMod.sigs := List.mem_cons_self
  obtain ⟨steps, rets, m_heap', m_full', hrun, hmOut, hEqR, hEqM⟩ :=
    FastInterp.compileStack_sound sa3MultiMod_moduleOk rfl sa3MultiProg_compile
      (fn := sa3_outer_frame) (List.mem_cons_of_mem _ List.mem_cons_self)
      (args := ((x, ()) : Tup Val [i64]))
      (Q := fun (r : Tup Val [i64]) m' => r = (4#64 * x + 134#64, ()) ∧ m' = m_heap)
      (spLo := 0) (Nat.le_of_ble_eq_true sa3MultiProg_budget_ble) hmem
      (sa3Outer_wp (Env.ofModule sa3MultiMod sa3MultiEnv)
        (fun _ _ => ⟨hsig, rfl, rfl⟩) x m_heap _ _ ⟨rfl, rfl⟩)
  subst hEqR; subst hEqM
  obtain ⟨stepsF, hrunF⟩ :=
    FastInterp.fuse_sound (FastInterp.compileStack_wf sa3MultiProg_compile) hrun
  exact ⟨stepsF, m_full', hrunF, hmOut⟩

theorem sa1Loop_pack64_sound (x : BitVec 64) {P : FastInterp.Prog} (hP : P = sa1Prog)
    (hchk : FastInterp.checkPacked (FastInterp.fuse (FastInterp.slotAlloc P))
      (FastInterp.packProg (FastInterp.fuse (FastInterp.slotAlloc P))) = true) :
    let P_opt := FastInterp.fuse (FastInterp.slotAlloc P)
    let pp := FastInterp.packProg P_opt
    let entryIdx := (P_opt.findFn "sa_loop_sum").getD 0
    let entryInfo := P_opt.fns[entryIdx]?.getD default
    let mem0 := mkZeroMem 0x10000
    let s0 := FastInterp.initVMState entryInfo [FastInterp.encVal (t := i64) x] mem0
    ∃ (hs : FastInterp.VM.SafeHalts P_opt s0) (m_full' : Mem 64),
      let res := FastInterp.runPackedSafe P_opt pp hchk
        s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      res.1 = [FastInterp.encVal (t := i64) (4#64 * x + 6#64)] ∧
      res.2.size = 0x10000 ∧
      FastInterp.MemRefines res.2 m_full' ∧
      (Eq (∅ : Mem 64) ⋆ region 0#64 0x10000) m_full' := by
  have hc : FastInterp.compileStack saMod FastInterp.defaultFastStackSp = .ok P :=
    hP ▸ sa1Prog_compile
  have hbud : 0 + P.totalStackBytes ≤ FastInterp.defaultFastStackSp.toNat :=
    hP ▸ Nat.le_of_ble_eq_true sa1Prog_budget_ble
  have hmemSz : (mkZeroMem 0x10000).size < USize.size := by
    rw [mkZeroMem_size]; exact usize_gt_64k
  have hlt40 : (mkZeroMem 0x10000).size.toUInt64 < (0x10000000000 : UInt64) := by
    rw [mkZeroMem_size]; decide
  have hmem0 := FastInterp.empty_heap_stack_region (mkZeroMem 0x10000)
    FastInterp.defaultFastStackSp (mkZeroMem_size 0x10000)
  obtain ⟨hs, rets, m_heap', m_full', hrs, hsz, href, hmOut, hEqR, hEqM⟩ :=
    FastInterp.compileStack_pack64_sound saMod_moduleOk rfl hc
      (fn := saLoopSumFn) List.mem_cons_self ((x, ()) : Tup Val [i64])
      (mkZeroMem 0x10000) hmemSz hlt40 _ hchk
      (Q := fun (r : Tup Val [i64]) m' => r = (4#64 * x + 6#64, ()) ∧ m' = ∅)
      (spLo := 0) hbud hmem0
      (saLoopSum_wp (Env.ofModule saMod saEnv) x ∅ _ _ ⟨rfl, rfl⟩)
  subst hEqR; subst hEqM
  rw [mkZeroMem_size] at hsz
  exact ⟨hs, m_full', hrs, hsz, href, hmOut⟩

theorem sa1Nested_pack64_sound (x : BitVec 64) {P : FastInterp.Prog} (hP : P = sa1Prog)
    (hchk : FastInterp.checkPacked (FastInterp.fuse (FastInterp.slotAlloc P))
      (FastInterp.packProg (FastInterp.fuse (FastInterp.slotAlloc P))) = true) :
    let P_opt := FastInterp.fuse (FastInterp.slotAlloc P)
    let pp := FastInterp.packProg P_opt
    let entryIdx := (P_opt.findFn "sa_nested").getD 0
    let entryInfo := P_opt.fns[entryIdx]?.getD default
    let mem0 := mkZeroMem 0x10000
    let s0 := FastInterp.initVMState entryInfo [FastInterp.encVal (t := i64) x] mem0
    ∃ (hs : FastInterp.VM.SafeHalts P_opt s0) (m_full' : Mem 64),
      let res := FastInterp.runPackedSafe P_opt pp hchk
        s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      res.1 = [FastInterp.encVal (t := i64) (x + 30#64)] ∧
      res.2.size = 0x10000 ∧
      FastInterp.MemRefines res.2 m_full' ∧
      (Eq (∅ : Mem 64) ⋆ region 0#64 0x10000) m_full' := by
  have hc : FastInterp.compileStack saMod FastInterp.defaultFastStackSp = .ok P :=
    hP ▸ sa1Prog_compile
  have hbud : 0 + P.totalStackBytes ≤ FastInterp.defaultFastStackSp.toNat :=
    hP ▸ Nat.le_of_ble_eq_true sa1Prog_budget_ble
  have hmemSz : (mkZeroMem 0x10000).size < USize.size := by
    rw [mkZeroMem_size]; exact usize_gt_64k
  have hlt40 : (mkZeroMem 0x10000).size.toUInt64 < (0x10000000000 : UInt64) := by
    rw [mkZeroMem_size]; decide
  have hmem0 := FastInterp.empty_heap_stack_region (mkZeroMem 0x10000)
    FastInterp.defaultFastStackSp (mkZeroMem_size 0x10000)
  obtain ⟨hs, rets, m_heap', m_full', hrs, hsz, href, hmOut, hEqR, hEqM⟩ :=
    FastInterp.compileStack_pack64_sound saMod_moduleOk rfl hc
      (fn := saNestedFn) (List.mem_cons_of_mem _ List.mem_cons_self)
      ((x, ()) : Tup Val [i64]) (mkZeroMem 0x10000) hmemSz hlt40 _ hchk
      (Q := fun (r : Tup Val [i64]) m' => r = (x + 30#64, ()) ∧ m' = ∅)
      (spLo := 0) hbud hmem0
      (saNested_wp (Env.ofModule saMod saEnv) x ∅ _ _ ⟨rfl, rfl⟩)
  subst hEqR; subst hEqM
  rw [mkZeroMem_size] at hsz
  exact ⟨hs, m_full', hrs, hsz, href, hmOut⟩

theorem sa3Outer_pack64_sound (x : BitVec 64)
    (hchk : FastInterp.checkPacked (FastInterp.fuse (FastInterp.slotAlloc sa3MultiProg))
      (FastInterp.packProg (FastInterp.fuse (FastInterp.slotAlloc sa3MultiProg))) = true) :
    let P_opt := FastInterp.fuse (FastInterp.slotAlloc sa3MultiProg)
    let pp := FastInterp.packProg P_opt
    let entryIdx := (P_opt.findFn "sa3_outer_frame").getD 0
    let entryInfo := P_opt.fns[entryIdx]?.getD default
    let mem0 := mkZeroMem 0x10000
    let s0 := FastInterp.initVMState entryInfo [FastInterp.encVal (t := i64) x] mem0
    ∃ (hs : FastInterp.VM.SafeHalts P_opt s0) (m_full' : Mem 64),
      let res := FastInterp.runPackedSafe P_opt pp hchk
        s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
      res.1 = [FastInterp.encVal (t := i64) (4#64 * x + 134#64)] ∧
      res.2.size = 0x10000 ∧
      FastInterp.MemRefines res.2 m_full' ∧
      (Eq (∅ : Mem 64) ⋆ region 0#64 0x10000) m_full' := by
  have hmemSz : (mkZeroMem 0x10000).size < USize.size := by
    rw [mkZeroMem_size]; exact usize_gt_64k
  have hlt40 : (mkZeroMem 0x10000).size.toUInt64 < (0x10000000000 : UInt64) := by
    rw [mkZeroMem_size]; decide
  have hmem0 := FastInterp.empty_heap_stack_region (mkZeroMem 0x10000)
    FastInterp.defaultFastStackSp (mkZeroMem_size 0x10000)
  have hsig : ("sa3_inner_frame", [i64], [i64]) ∈ sa3MultiMod.sigs := List.mem_cons_self
  obtain ⟨hs, rets, m_heap', m_full', hrs, hsz, href, hmOut, hEqR, hEqM⟩ :=
    FastInterp.compileStack_pack64_sound sa3MultiMod_moduleOk rfl sa3MultiProg_compile
      (fn := sa3_outer_frame) (List.mem_cons_of_mem _ List.mem_cons_self)
      ((x, ()) : Tup Val [i64]) (mkZeroMem 0x10000) hmemSz hlt40 _ hchk
      (Q := fun (r : Tup Val [i64]) m' => r = (4#64 * x + 134#64, ()) ∧ m' = ∅)
      (spLo := 0) (Nat.le_of_ble_eq_true sa3MultiProg_budget_ble) hmem0
      (sa3Outer_wp (Env.ofModule sa3MultiMod sa3MultiEnv)
        (fun _ _ => ⟨hsig, rfl, rfl⟩) x ∅ _ _ ⟨rfl, rfl⟩)
  subst hEqR; subst hEqM
  rw [mkZeroMem_size] at hsz
  exact ⟨hs, m_full', hrs, hsz, href, hmOut⟩

theorem sa3Outer_execPack64Stack_sound (x : BitVec 64) (fuel : Nat)
    {rawRets : List UInt64} {memOut : ByteArray}
    (hexec : FastInterp.execPack64Stack sa3MultiMod FastInterp.defaultFastStackSp
      "sa3_outer_frame" [FastInterp.encVal (t := i64) x] (mkZeroMem 0x10000) fuel =
      some (rawRets, memOut)) :
    rawRets = [FastInterp.encVal (t := i64) (4#64 * x + 134#64)] ∧ memOut.size = 0x10000 := by
  have hmemSz : (mkZeroMem 0x10000).size < USize.size := by
    rw [mkZeroMem_size]; exact usize_gt_64k
  have hmem0 := FastInterp.empty_heap_stack_region (mkZeroMem 0x10000)
    FastInterp.defaultFastStackSp (mkZeroMem_size 0x10000)
  have hsig : ("sa3_inner_frame", [i64], [i64]) ∈ sa3MultiMod.sigs := List.mem_cons_self
  have hwp : Func.wp (Env.ofModule sa3MultiMod sa3MultiEnv) sa3_outer_frame.body
      ((x, ()) : Tup Val [i64]) ∅
      (fun r m' => r = (4#64 * x + 134#64, ()) ∧ m' = ∅) (fun _ _ _ _ => False) :=
    sa3Outer_wp (Env.ofModule sa3MultiMod sa3MultiEnv)
      (fun _ _ => ⟨hsig, rfl, rfl⟩) x ∅ _ _ ⟨rfl, rfl⟩
  obtain ⟨rets, m_heap', _, hrs, hsz, _, _, hEqR, _⟩ :=
    FastInterp.execPack64Stack_sound sa3MultiMod_moduleOk rfl sa3MultiProg_compile
      (fn := sa3_outer_frame) (List.mem_cons_of_mem _ List.mem_cons_self)
      ((x, ()) : Tup Val [i64]) (mkZeroMem 0x10000) hmemSz fuel
      (Q := fun (r : Tup Val [i64]) m' => r = (4#64 * x + 134#64, ()) ∧ m' = ∅)
      (spLo := 0) (Nat.le_of_ble_eq_true sa3MultiProg_budget_ble) hmem0 hwp hexec
  subst hEqR
  rw [mkZeroMem_size] at hsz
  exact ⟨hrs, hsz⟩

/-! ## 3. Opcode `132` (`stackAddrOpcode`), Lexical Slab Reuse, & Fail-Closed Diagnostics -/

theorem fastInterp_compile_still_rejects_saMod :
    (match FastInterp.compile saMod with
     | .error (.unsupportedConstruct "sa_loop_sum" "unsupported stackalloc") => true
     | _ => false) = true := by
  decide

theorem fastInterp_compile_still_rejects_sa3MultiMod :
    (match FastInterp.compile sa3MultiMod with
     | .error (.unsupportedConstruct "sa3_inner_frame" "unsupported stackalloc") => true
     | _ => false) = true := by
  decide

private def countPackedOpcode (words : ByteArray) (op : UInt8) : Nat :=
  let nWords := words.size / 8
  (List.range nWords).countP fun i => words.data.getD (i * 8) 0 == op

private def checkOpcode132AndLayout : Bool :=
  match FastInterp.compileStack saMod FastInterp.defaultFastStackSp,
        FastInterp.compileStack sa3MultiMod FastInterp.defaultFastStackSp with
  | .ok p1, .ok p3 =>
    let p1Opt := FastInterp.fuse (FastInterp.slotAlloc p1)
    let pp1 := FastInterp.packProg p1Opt
    let p3Opt := FastInterp.fuse (FastInterp.slotAlloc p3)
    let pp3 := FastInterp.packProg p3Opt
    p1.stackActive &&
    p1.spInit == FastInterp.defaultFastStackSp &&
    p1.fnStackBytes == #[16, 32] &&
    FastInterp.checkPacked p1Opt pp1 &&
    decide (0 < countPackedOpcode pp1.words FastInterp.stackAddrOpcode) &&
    p3.stackActive &&
    p3.fnStackBytes == #[32, 16] &&
    FastInterp.checkPacked p3Opt pp3 &&
    decide (0 < countPackedOpcode pp3.words FastInterp.stackAddrOpcode)
  | _, _ => false

/-- info: true -/
#guard_msgs in
#eval checkOpcode132AndLayout

private def seqReuseFn : Fn where
  name := "seq_reuse"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .stackalloc 32 8 (ts := [i64])
      (fun p1 d1 =>
        .store (.var x) (.var p1) (.load i64 (.var p1) fun v1 => .jump d1 (.var v1, ())))
      (fun (a, ()) =>
        .stackalloc 32 8 (ts := [i64])
          (fun p2 d2 =>
            .store (.var a) (.var p2) (.load i64 (.var p2) fun v2 => .jump d2 (.var v2, ())))
          (fun (b, ()) => .ret (.var b, ())))

#guard FastInterp.fnStackSlabBytes (reifyFunc seqReuseFn.body) == 32

private def badAlignFn (sz al : Nat) : Fn where
  name := "bad_align"
  as := []
  rs := [i64]
  body _ _ := fun () =>
    .stackalloc sz al (ts := [i64])
      (fun p d => .jump d (.var p, ()))
      (fun (r, ()) => .ret (.var r, ()))

private def roAddrRejectFn : Fn where
  name := "ro_reject"
  as := []
  rs := [i64]
  body _ _ := fun () =>
    .roAddr "ro_sym" fun p => .ret (.var p, ())

#guard (match FastInterp.compileStack saMod 0x10008 with
  | .error (.unsupportedConstruct "" "unaligned spInit") => true
  | _ => false)

#guard (match FastInterp.compileStack ⟨[saLoopSumFn], [⟨"ext", [i64], [i64]⟩], [], []⟩ with
  | .error (.hasExterns ["ext"]) => true
  | _ => false)

#guard (match FastInterp.compileStack ⟨[saLoopSumFn, saLoopSumFn], [], [], []⟩ with
  | .error .duplicateFnNames => true
  | _ => false)

#guard (match FastInterp.compileStack ⟨[badAlignFn 8 0], [], [], []⟩ with
  | .error (.unsupportedConstruct "bad_align" "invalid stackalloc size/align") => true
  | _ => false)

#guard (match FastInterp.compileStack ⟨[badAlignFn 0x80000000 8], [], [], []⟩ with
  | .error (.unsupportedConstruct "bad_align" "invalid stackalloc size/align") => true
  | _ => false)

#guard (match FastInterp.compileStack ⟨[badAlignFn 16 3], [], [], []⟩ with
  | .error (.unsupportedConstruct "bad_align" "invalid stackalloc size/align") => true
  | _ => false)

#guard (match FastInterp.compileStack ⟨[badAlignFn 32 32], [], [], []⟩ with
  | .error (.unsupportedConstruct "bad_align" "invalid stackalloc size/align") => true
  | _ => false)

#guard (match FastInterp.compileStack ⟨[roAddrRejectFn], [], [], []⟩ with
  | .error (.unsupportedConstruct "ro_reject" "roAddr not supported") => true
  | _ => false)

/-! ## 4. Extended Workloads (4-Frame Chain, Recursive IR, Loops, Disjoint Heap, `callTable`) -/

private def irChainD0 : Fn where
  name := "ir_sa3_chain_d0"
  as := [i64]
  rs := [i64]
  body _ _ := fun (v, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun leaf done =>
        .let_ ⟨.add i64, (.var leaf, .imm 8#64, ())⟩ fun (leaf8, ()) =>
        .let_ ⟨.add i64, (.var v, .imm 7#64, ())⟩ fun (v7, ()) =>
        .store (t := i64) (.var v7) (.var leaf)
        (.store (t := i64) (.imm 19#64) (.var leaf8)
          (.load i64 (.var leaf) fun l0 =>
            .load i64 (.var leaf8) fun l1 =>
            .let_ ⟨.add i64, (.var l0, .var l1, ())⟩ fun (s, ()) =>
            .jump done (.var s, ()))))
      (fun (r, ()) => .ret (.var r, ()))

private def irChainD1 : Fn where
  name := "ir_sa3_chain_d1"
  as := [i64]
  rs := [i64]
  body _ _ := fun (v, ()) =>
    .stackalloc 24 8 (ts := [i64])
      (fun f1 done =>
        .let_ ⟨.add i64, (.var f1, .imm 8#64, ())⟩ fun (f1_8, ()) =>
        .let_ ⟨.add i64, (.var f1, .imm 16#64, ())⟩ fun (f1_16, ()) =>
        .let_ ⟨.add i64, (.var v, .imm 3#64, ())⟩ fun (pre, ()) =>
        .store (t := i64) (.var pre) (.var f1)
        (.store (t := i64) (.imm 11#64) (.var f1_8)
          (.store (t := i64) (.imm 0#64) (.var f1_16)
            (.let_ ⟨.add i64, (.var pre, .imm 2#64, ())⟩ fun (arg, ()) =>
              .call "ir_sa3_chain_d0" (as := [i64]) (bs := [i64]) (.var arg, ()) fun (c0, ()) =>
              .load i64 (.var f1) fun rPre =>
              .load i64 (.var f1_8) fun rTag =>
              .load i64 (.var f1_16) fun rPad =>
              .let_ ⟨.add i64, (.var c0, .var rPre, ())⟩ fun (t0, ()) =>
              .let_ ⟨.add i64, (.var t0, .var rTag, ())⟩ fun (t1, ()) =>
              .let_ ⟨.add i64, (.var t1, .var rPad, ())⟩ fun (t2, ()) =>
              .jump done (.var t2, ())))))
      (fun (r, ()) => .ret (.var r, ()))

private def irChainD2 : Fn where
  name := "ir_sa3_chain_d2"
  as := [i64]
  rs := [i64]
  body _ _ := fun (v, ()) =>
    .stackalloc 24 8 (ts := [i64])
      (fun f2 done =>
        .stackalloc 16 8 (ts := [i64])
          (fun s2 done2 =>
            .let_ ⟨.add i64, (.var s2, .imm 8#64, ())⟩ fun (s2_8, ()) =>
            .let_ ⟨.add i64, (.var v, .imm 5#64, ())⟩ fun (pre, ()) =>
            .store (t := i64) (.var pre) (.var f2)
            (.store (t := i64) (.imm 0#64) (.var s2)
              (.store (t := i64) (.imm 23#64) (.var s2_8)
                (.let_ ⟨.mul i64, (.var pre, .imm 2#64, ())⟩ fun (arg, ()) =>
                  .call "ir_sa3_chain_d1" (as := [i64]) (bs := [i64]) (.var arg, ())
                    fun (c1, ()) =>
                  .load i64 (.var f2) fun rPre =>
                  .load i64 (.var s2_8) fun r1 =>
                  .load i64 (.var s2) fun r0 =>
                  .let_ ⟨.add i64, (.var c1, .var rPre, ())⟩ fun (t0, ()) =>
                  .let_ ⟨.add i64, (.var t0, .var r1, ())⟩ fun (t1, ()) =>
                  .let_ ⟨.add i64, (.var t1, .var r0, ())⟩ fun (t2, ()) =>
                  .jump done2 (.var t2, ())))))
          (fun (res, ()) => .jump done (.var res, ())))
      (fun (r, ()) => .ret (.var r, ()))

private def irChainD3 : Fn where
  name := "ir_sa3_chain_d3"
  as := [i64]
  rs := [i64]
  body _ _ := fun (v, ()) =>
    .stackalloc 24 8 (ts := [i64])
      (fun f3 done =>
        .stackalloc 32 16 (ts := [i64])
          (fun s3 done2 =>
            .let_ ⟨.add i64, (.var f3, .imm 8#64, ())⟩ fun (f3_8, ()) =>
            .let_ ⟨.add i64, (.var s3, .imm 8#64, ())⟩ fun (s3_8, ()) =>
            .let_ ⟨.add i64, (.var s3, .imm 24#64, ())⟩ fun (s3_24, ()) =>
            .let_ ⟨.add i64, (.var v, .imm 1#64, ())⟩ fun (pre, ()) =>
            .store (t := i64) (.var pre) (.var f3)
            (.store (t := i64) (.imm 29#64) (.var f3_8)
              (.store (t := i64) (.imm 0#64) (.var s3_8)
                (.store (t := i64) (.imm 31#64) (.var s3_24)
                  (.call "ir_sa3_chain_d2" (as := [i64]) (bs := [i64]) (.var pre, ())
                    fun (c2, ()) =>
                    .load i64 (.var f3) fun rPre =>
                    .load i64 (.var f3_8) fun rTag =>
                    .load i64 (.var s3_24) fun r3 =>
                    .load i64 (.var s3_8) fun r1 =>
                    .let_ ⟨.add i64, (.var c2, .var rPre, ())⟩ fun (t0, ()) =>
                    .let_ ⟨.add i64, (.var t0, .var rTag, ())⟩ fun (t1, ()) =>
                    .let_ ⟨.add i64, (.var t1, .var r3, ())⟩ fun (t2, ()) =>
                    .let_ ⟨.add i64, (.var t2, .var r1, ())⟩ fun (t3, ()) =>
                    .jump done2 (.var t3, ()))))))
          (fun (res, ()) => .jump done (.var res, ())))
      (fun (r, ()) => .ret (.var r, ()))

/-- Loop with `continue` (`i == 1`) and `break` (`i >= limit`) allocating per-iteration stack
buffers inside the loop body. -/
private def irLoopBreakContFn : Fn where
  name := "ir_sa3_loop_break_cont"
  as := [i64]
  rs := [i64]
  body _ _ := fun (limit, ()) =>
    .group (sig := [[i64, i64]])
      (fun (lp, ()) =>
        .cons (ts := [i64, i64])
          (fun (i, acc, ()) =>
            .let_ ⟨.cmp .ult i64 .bool rfl, (.var i, .imm 8#64, ())⟩ fun (lt8, ()) =>
            .jnz (.var lt8)
              (.stackalloc 24 8 (ts := [i64, i64])
                (fun fr doneFr =>
                  .stackalloc 16 8 (ts := [i64, i64])
                    (fun tmp doneTmp =>
                      .let_ ⟨.add i64, (.var fr, .imm 16#64, ())⟩ fun (frPad, ()) =>
                      .let_ ⟨.add i64, (.var tmp, .imm 8#64, ())⟩ fun (tmp8, ()) =>
                      .let_ ⟨.add i64, (.var i, .imm 1#64, ())⟩ fun (i1, ()) =>
                      .let_ ⟨.mul i64, (.var i, .imm 3#64, ())⟩ fun (i3, ()) =>
                      .store (t := i64) (.var i1) (.var fr)
                      (.store (t := i64) (.imm 0#64) (.var frPad)
                        (.store (t := i64) (.var i3) (.var tmp8)
                          (.let_ ⟨.eq i64, (.var i, .imm 1#64, ())⟩ fun (isOne, ()) =>
                            .jnz (.var isOne)
                              (.jump doneTmp (.imm 1#64, .var acc, ()))
                              (.let_ ⟨.cmp .uge i64 .bool rfl, (.var i, .var limit, ())⟩
                                fun (isDone, ()) =>
                                .jnz (.var isDone)
                                  (.jump doneTmp (.imm 2#64, .var acc, ()))
                                  (.load i64 (.var fr) fun vPre =>
                                    .load i64 (.var tmp8) fun vTmp =>
                                    .load i64 (.var frPad) fun vPad =>
                                    .let_ ⟨.add i64, (.var acc, .var vPre, ())⟩ fun (a1, ()) =>
                                    .let_ ⟨.add i64, (.var a1, .var vTmp, ())⟩ fun (a2, ()) =>
                                    .let_ ⟨.add i64, (.var a2, .var vPad, ())⟩ fun (a3, ()) =>
                                    .jump doneTmp (.imm 0#64, .var a3, ())))))))
                    (fun (tag, acc', ()) => .jump doneFr (.var tag, .var acc', ())))
                (fun (tag, acc', ()) =>
                  .let_ ⟨.eq i64, (.var tag, .imm 2#64, ())⟩ fun (doBreak, ()) =>
                  .jnz (.var doBreak)
                    (.ret (.var acc', ()))
                    (.let_ ⟨.add i64, (.var i, .imm 1#64, ())⟩ fun (nextI, ()) =>
                      .jump lp (.var nextI, .var acc', ()))))
              (.ret (.var acc, ())))
          .nil)
      (fun (lp, ()) => .jump lp (.imm 0#64, .imm 0#64, ()))

/-- Verifies caller heap memory `*caller_p` is disjoint from local stack allocations (`48B`). -/
private def irCallerDisjointFn : Fn where
  name := "ir_sa3_caller_disjoint"
  as := [i64, i64]
  rs := [i64]
  body _ _ := fun (callerP, x, ()) =>
    .load i64 (.var callerP) fun orig =>
    .stackalloc 24 8 (ts := [i64])
      (fun localFr doneFr =>
        .stackalloc 24 8 (ts := [i64])
          (fun localArr doneArr =>
            .let_ ⟨.add i64, (.var localFr, .imm 8#64, ())⟩ fun (fr8, ()) =>
            .let_ ⟨.add i64, (.var localArr, .imm 8#64, ())⟩ fun (arr8, ()) =>
            .let_ ⟨.add i64, (.var localArr, .imm 16#64, ())⟩ fun (arr16, ()) =>
            .let_ ⟨.add i64, (.var x, .imm 100#64, ())⟩ fun (x100, ()) =>
            .let_ ⟨.add i64, (.var x, .imm 200#64, ())⟩ fun (x200, ()) =>
            .store (t := i64) (.var x100) (.var localFr)
            (.store (t := i64) (.var x200) (.var fr8)
              (.store (t := i64) (.imm 777#64) (.var localArr)
                (.store (t := i64) (.imm 0#64) (.var arr8)
                  (.store (t := i64) (.imm 888#64) (.var arr16)
                    (.load i64 (.var callerP) fun after =>
                      .let_ ⟨.add i64, (.var orig, .var x, ())⟩ fun (upd, ()) =>
                      .store (t := i64) (.var upd) (.var callerP)
                      (.load i64 (.var localFr) fun vPre =>
                        .load i64 (.var arr16) fun v2 =>
                        .load i64 (.var arr8) fun v1 =>
                        .let_ ⟨.sub i64, (.var after, .var orig, ())⟩ fun (diff, ()) =>
                        .let_ ⟨.add i64, (.var diff, .var vPre, ())⟩ fun (t0, ()) =>
                        .let_ ⟨.add i64, (.var t0, .var v2, ())⟩ fun (t1, ()) =>
                        .let_ ⟨.add i64, (.var t1, .var v1, ())⟩ fun (t2, ()) =>
                        .jump doneArr (.var t2, ()))))))))
          (fun (res, ()) => .jump doneFr (.var res, ())))
      (fun (r, ()) => .ret (.var r, ()))

/-- Stack-allocating callee #0 for `callTable` indirect stack dispatch. -/
private def irCtAddFn : Fn where
  name := "ir_sa3_ct_add"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun buf done =>
        .let_ ⟨.add i64, (.var buf, .imm 8#64, ())⟩ fun (buf8, ()) =>
        .store (t := i64) (.var x) (.var buf)
        (.store (t := i64) (.imm 10#64) (.var buf8)
          (.load i64 (.var buf) fun v0 =>
            .load i64 (.var buf8) fun v1 =>
            .let_ ⟨.add i64, (.var v0, .var v1, ())⟩ fun (s, ()) =>
            .jump done (.var s, ()))))
      (fun (r, ()) => .ret (.var r, ()))

/-- Stack-allocating callee #1 for `callTable` indirect stack dispatch. -/
private def irCtMulFn : Fn where
  name := "ir_sa3_ct_mul"
  as := [i64]
  rs := [i64]
  body _ _ := fun (x, ()) =>
    .stackalloc 24 8 (ts := [i64])
      (fun buf done =>
        .let_ ⟨.add i64, (.var buf, .imm 8#64, ())⟩ fun (buf8, ()) =>
        .let_ ⟨.add i64, (.var buf, .imm 16#64, ())⟩ fun (buf16, ()) =>
        .let_ ⟨.mul i64, (.var x, .imm 4#64, ())⟩ fun (x4, ()) =>
        .store (t := i64) (.var x4) (.var buf)
        (.store (t := i64) (.imm 10#64) (.var buf8)
          (.store (t := i64) (.imm 2#64) (.var buf16)
            (.load i64 (.var buf) fun v0 =>
              .load i64 (.var buf8) fun v1 =>
              .load i64 (.var buf16) fun v2 =>
              .let_ ⟨.add i64, (.var v0, .var v1, ())⟩ fun (t0, ()) =>
              .let_ ⟨.add i64, (.var t0, .var v2, ())⟩ fun (t1, ()) =>
              .jump done (.var t1, ())))))
      (fun (r, ()) => .ret (.var r, ()))

private def sa3PolyTbl : CallTable := ⟨"sa3_poly_tbl", ["ir_sa3_ct_add", "ir_sa3_ct_mul"]⟩

/-- Caller with its own stack slab invoking stack-allocating callees through `.callTable` and
reloading its stack slot afterwards to verify `CallBank.sp` preservation across `callTable`. -/
private def irPolyStackFn : Fn where
  name := "ir_sa3_poly_stack"
  as := [i32, i64]
  rs := [i64]
  body _ _ := fun (which, x, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun localBox done =>
        .let_ ⟨.add i64, (.var x, .imm 3#64, ())⟩ fun (saved, ()) =>
        .store (t := i64) (.var saved) (.var localBox)
        (.callTable sa3PolyTbl (as := [i64]) (bs := [i64]) (.var which) (.var x, ())
          fun (sub, ()) =>
          .load i64 (.var localBox) fun reload =>
          .let_ ⟨.add i64, (.var sub, .var reload, ())⟩ fun (tot, ()) =>
          .jump done (.var tot, ())))
      (fun (r, ()) => .ret (.var r, ()))

/-- Genuine recursive `Expr.stackalloc` IR function: at each recursion depth `d > 0`, allocates
a 16-byte stack frame, stores `seed + d` at `[p]` and `d * 7` at `[p + 8]`, recurses with
`(d - 1, seed + 2)`, and loads both outer stack slots back after `CallBank.sp` pops. -/
private def irRecStackFn : Fn where
  name := "ir_sa3_rec_stack"
  as := [i64, i64]
  rs := [i64]
  body _ _ := fun (d, seed, ()) =>
    .stackalloc 16 8 (ts := [i64])
      (fun p done =>
        .let_ ⟨.add i64, (.var seed, .var d, ())⟩ fun (pre, ()) =>
        .let_ ⟨.mul i64, (.var d, .imm 7#64, ())⟩ fun (tag, ()) =>
        .let_ ⟨.add i64, (.var p, .imm 8#64, ())⟩ fun (p8, ()) =>
        .store (.var pre) (.var p)
        (.store (.var tag) (.var p8)
        (.let_ ⟨.eq i64, (.var d, .imm 0#64, ())⟩ fun (isZero, ()) =>
          .jnz (.var isZero)
            (.load i64 (.var p) fun v0 =>
              .let_ ⟨.add i64, (.var v0, .imm 19#64, ())⟩ fun (r0, ()) =>
              .jump done (.var r0, ()))
            (.let_ ⟨.sub i64, (.var d, .imm 1#64, ())⟩ fun (d1, ()) =>
              .let_ ⟨.add i64, (.var seed, .imm 2#64, ())⟩ fun (s2, ()) =>
              .call "ir_sa3_rec_stack" (as := [i64, i64]) (bs := [i64])
                (.var d1, .var s2, ()) fun (child, ()) =>
              .load i64 (.var p) fun vPre =>
              .load i64 (.var p8) fun vTag =>
              .let_ ⟨.add i64, (.var child, .var vPre, ())⟩ fun (t1, ()) =>
              .let_ ⟨.add i64, (.var t1, .var vTag, ())⟩ fun (t2, ()) =>
              .let_ ⟨.add i64, (.var t2, .imm 19#64, ())⟩ fun (t3, ()) =>
              .jump done (.var t3, ())))))
      (fun (r, ()) => .ret (.var r, ()))

private theorem irChainD0_wf : irChainD0.Wf := by t_wf_reify
private theorem irChainD1_wf : irChainD1.Wf := by t_wf_reify
private theorem irChainD2_wf : irChainD2.Wf := by t_wf_reify
private theorem irChainD3_wf : irChainD3.Wf := by t_wf_reify
private theorem irLoopBreakCont_wf : irLoopBreakContFn.Wf := by t_wf_reify
private theorem irCallerDisjoint_wf : irCallerDisjointFn.Wf := by t_wf_reify
private theorem irCtAdd_wf : irCtAddFn.Wf := by t_wf_reify
private theorem irCtMul_wf : irCtMulFn.Wf := by t_wf_reify
private theorem irPolyStack_wf : irPolyStackFn.Wf := by t_wf_reify
private theorem irRecStack_wf : irRecStackFn.Wf := by t_wf_reify

private def sa3AllMod : Module :=
  ⟨saMod.fns ++ sa3MultiMod.fns ++
    [ irChainD0, irChainD1, irChainD2, irChainD3
    , irLoopBreakContFn, irCallerDisjointFn
    , irCtAddFn, irCtMulFn, irPolyStackFn
    , irRecStackFn ],
   [], [], []⟩

/-! ## 5. Live 3-Way Parity (`FlatInterp == FastInterp Pack64VM == PrintC` C99 ASan+UBSan) -/

private def runFlat1 (fn : Fn) (x : BitVec 64)
    (has : fn.as = [i64] := by rfl) (hrs : fn.rs = [i64] := by rfl) : Option UInt64 :=
  match interpFnStack sa3AllMod 4000 fn (has ▸ ((x, ()) : Tup Val [i64])) ∅ with
  | .ok res _ =>
    let (r, ()) : Tup Val [i64] := hrs ▸ res
    some (UInt64.ofBitVec r)
  | _ => none

private def runFlat2 (fn : Fn) (x y : BitVec 64)
    (has : fn.as = [i64, i64] := by rfl) (hrs : fn.rs = [i64] := by rfl) : Option UInt64 :=
  match interpFnStack sa3AllMod 4000 fn (has ▸ ((x, y, ()) : Tup Val [i64, i64])) ∅ with
  | .ok res _ =>
    let (r, ()) : Tup Val [i64] := hrs ▸ res
    some (UInt64.ofBitVec r)
  | _ => none

private def runFlatPoly (which : BitVec 32) (x : BitVec 64) : Option UInt64 :=
  match interpFnStack sa3AllMod 4000 irPolyStackFn (which, x, ()) ∅ with
  | .ok (r, ()) _ => some (UInt64.ofBitVec r)
  | _ => none

private def runFlatDisjoint (initCell x : BitVec 64) : Option (UInt64 × UInt64) :=
  let cAddr : BitVec 64 := 0x1000#64
  let m0 : Mem 64 := (Int.toBytes 8 initCell.toInt).At cAddr
  match interpFnStack sa3AllMod 2000 irCallerDisjointFn (cAddr, x, ()) m0 with
  | .ok (r, ()) mOut =>
    match loadVal mOut i64 cAddr with
    | some finalCell => some (UInt64.ofBitVec r, UInt64.ofBitVec finalCell)
    | none => none
  | _ => none

private def runPack1 (fnName : String) (x : UInt64) : Option UInt64 :=
  match FastInterp.execPack64Stack sa3AllMod FastInterp.defaultFastStackSp
      fnName [x] (mkZeroMem 0x10000) 20000 with
  | some ([r], _) => some r
  | _ => none

private def runPack2 (fnName : String) (x y : UInt64) : Option UInt64 :=
  match FastInterp.execPack64Stack sa3AllMod FastInterp.defaultFastStackSp
      fnName [x, y] (mkZeroMem 0x10000) 20000 with
  | some ([r], _) => some r
  | _ => none

private def writeU64At (mem : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  (List.range 8).foldl (fun b i =>
    b.set! (off + i) ((v >>> (i * 8).toUInt64).toUInt8)) mem

private def readU64At (mem : ByteArray) (off : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc i =>
    acc ||| ((mem.data.getD (off + i) 0).toUInt64 <<< (i * 8).toUInt64)) 0

private def runPackDisjoint (initCell x : UInt64) : Option (UInt64 × UInt64) :=
  let mem0 := writeU64At (mkZeroMem 0x10000) 0x1000 initCell
  match FastInterp.execPack64Stack sa3AllMod FastInterp.defaultFastStackSp
      "ir_sa3_caller_disjoint" [0x1000, x] mem0 20000 with
  | some ([r], memOut) => some (r, readU64At memOut 0x1000)
  | _ => none

private def sa3FlatResults : List (Option UInt64) :=
  [ runFlat1 saLoopSumFn 0#64
  , runFlat1 saLoopSumFn 10#64
  , runFlat1 saNestedFn 0#64
  , runFlat1 saNestedFn 10#64
  , runFlat1 sa3_outer_frame 0#64
  , runFlat1 sa3_outer_frame 7#64
  , runFlat1 irChainD3 0#64
  , runFlat1 irChainD3 5#64
  , runFlat2 irRecStackFn 0#64 5#64
  , runFlat2 irRecStackFn 6#64 5#64
  , runFlat1 irLoopBreakContFn 2#64
  , runFlat1 irLoopBreakContFn 4#64
  , (runFlatDisjoint 537#64 5#64).map (·.1)
  , (runFlatDisjoint 537#64 5#64).map (·.2)
  , runFlatPoly 0#32 5#64
  , runFlatPoly 1#32 5#64 ]

private def sa3PackResults : List (Option UInt64) :=
  [ runPack1 "sa_loop_sum" 0
  , runPack1 "sa_loop_sum" 10
  , runPack1 "sa_nested" 0
  , runPack1 "sa_nested" 10
  , runPack1 "sa3_outer_frame" 0
  , runPack1 "sa3_outer_frame" 7
  , runPack1 "ir_sa3_chain_d3" 0
  , runPack1 "ir_sa3_chain_d3" 5
  , runPack2 "ir_sa3_rec_stack" 0 5
  , runPack2 "ir_sa3_rec_stack" 6 5
  , runPack1 "ir_sa3_loop_break_cont" 2
  , runPack1 "ir_sa3_loop_break_cont" 4
  , (runPackDisjoint 537 5).map (·.1)
  , (runPackDisjoint 537 5).map (·.2)
  , runPack2 "ir_sa3_poly_stack" 0 5
  , runPack2 "ir_sa3_poly_stack" 1 5 ]

#guard sa3FlatResults.all Option.isSome && sa3FlatResults == sa3PackResults

private def sa3AsanDriverC : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "extern uint64_t sa_loop_sum(uint64_t);\n" ++
  "extern uint64_t sa_nested(uint64_t);\n" ++
  "extern uint64_t sa3_outer_frame(uint64_t);\n" ++
  "extern uint64_t ir_sa3_chain_d3(uint64_t);\n" ++
  "extern uint64_t ir_sa3_rec_stack(uint64_t, uint64_t);\n" ++
  "extern uint64_t ir_sa3_loop_break_cont(uint64_t);\n" ++
  "extern uint64_t ir_sa3_caller_disjoint(uint64_t, uint64_t);\n" ++
  "extern uint64_t ir_sa3_poly_stack(uint32_t, uint64_t);\n" ++
  "int main(void) {\n" ++
  "  uint64_t cell = 537ULL;\n" ++
  "  uint64_t r_disj = ir_sa3_caller_disjoint((uint64_t)(uintptr_t)&cell, 5ULL);\n" ++
  "  printf(\"%llu %llu %llu %llu %llu %llu %llu %llu %llu %llu %llu\"" ++
  " \" %llu %llu %llu %llu %llu\\n\",\n" ++
  "    (unsigned long long)sa_loop_sum(0ULL),\n" ++
  "    (unsigned long long)sa_loop_sum(10ULL),\n" ++
  "    (unsigned long long)sa_nested(0ULL),\n" ++
  "    (unsigned long long)sa_nested(10ULL),\n" ++
  "    (unsigned long long)sa3_outer_frame(0ULL),\n" ++
  "    (unsigned long long)sa3_outer_frame(7ULL),\n" ++
  "    (unsigned long long)ir_sa3_chain_d3(0ULL),\n" ++
  "    (unsigned long long)ir_sa3_chain_d3(5ULL),\n" ++
  "    (unsigned long long)ir_sa3_rec_stack(0ULL, 5ULL),\n" ++
  "    (unsigned long long)ir_sa3_rec_stack(6ULL, 5ULL),\n" ++
  "    (unsigned long long)ir_sa3_loop_break_cont(2ULL),\n" ++
  "    (unsigned long long)ir_sa3_loop_break_cont(4ULL),\n" ++
  "    (unsigned long long)r_disj,\n" ++
  "    (unsigned long long)cell,\n" ++
  "    (unsigned long long)ir_sa3_poly_stack(0U, 5ULL),\n" ++
  "    (unsigned long long)ir_sa3_poly_stack(1U, 5ULL));\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show Lean.MetaM Unit from do
  unless sa3FlatResults.all Option.isSome && sa3FlatResults == sa3PackResults do
    throwError "FlatInterp vs FastInterp Pack64VM mismatch!"
  let cSrc ← match PrintC.ppTModule sa3AllMod with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppTModule failed on sa3AllMod: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sa3_pack64_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "sa3_mod.c"
    let drvFile := dir / "sa3_drv.c"
    let binFile := dir / "sa3_asan_bin"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile sa3AsanDriverC
    let _ ← runCmdIO "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-Wno-unused-function", "-Wno-unused-label", "-Wno-unused-variable"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let outRaw ← runCmdIO binFile.toString #[]
    let got := outRaw.trimAscii.toString
    let want := String.intercalate " "
      (sa3PackResults.map fun o => toString (o.getD 0).toNat)
    unless got == want do
      throwError "3-Way Parity mismatch:\n  got:  {got}\n  want: {want}"
  finally
    IO.FS.removeDirAll dir

/-! ## 6. `#assert_std3` & Kernel `Lean.collectAxioms` (`<= std3`) Guards -/

#assert_std3 LeanQbe.T.FastInterp.compileStack_wf
#assert_std3 LeanQbe.T.FastInterp.compileStack_closed
#assert_std3 LeanQbe.T.FastInterp.compileStack_fnCover
#assert_std3 LeanQbe.T.FastInterp.compileStack_spInit
#assert_std3 LeanQbe.T.FastInterp.compileStack_stackActive
#assert_std3 LeanQbe.T.FastInterp.compileStack_fn_info
#assert_std3 LeanQbe.T.FastInterp.compileStack_sound
#assert_std3 LeanQbe.T.FastInterp.fuse_sound
#assert_std3 sa3Inner_wp
#assert_std3 sa3Outer_wp
#assert_std3 sa3MultiMod_moduleOk
#assert_std3 sa1Prog_compile
#assert_std3 sa3MultiProg_compile
#assert_std3 sa1Loop_avm_returns
#assert_std3 sa1Nested_avm_returns
#assert_std3 sa3Outer_avm_returns
#assert_std3 irChainD0_wf
#assert_std3 irChainD1_wf
#assert_std3 irChainD2_wf
#assert_std3 irChainD3_wf
#assert_std3 irLoopBreakCont_wf
#assert_std3 irCallerDisjoint_wf
#assert_std3 irCtAdd_wf
#assert_std3 irCtMul_wf
#assert_std3 irPolyStack_wf
#assert_std3 irRecStack_wf
#assert_std3 fastInterp_compile_still_rejects_saMod
#assert_std3 fastInterp_compile_still_rejects_sa3MultiMod

-- Kernel `collectAxioms` guard (`<= std3`, `0` `sorryAx`) on all `ByteArrayLE`-backed `Pack64VM`
-- and `CallBank.sp` soundness theorems:
#eval show Lean.CoreM Unit from do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Lean.Name :=
    #[ ``LeanQbe.T.FastInterp.dec_op132
     , ``LeanQbe.T.FastInterp.bankSpRel_of_initEmpty
     , ``LeanQbe.T.FastInterp.compileStack_opt_vm_sound
     , ``LeanQbe.T.FastInterp.compileStack_pack64_sound
     , ``LeanQbe.T.FastInterp.execPack64Stack_sound
     , ``sa1Loop_pack64_sound
     , ``sa1Nested_pack64_sound
     , ``sa3Outer_pack64_sound
     , ``sa3Outer_execPack64Stack_sound ]
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      unless allowed.contains ax do
        throwError "Disallowed axiom `{ax}` in `{nm}` (axioms: {axs.toList})"

end LeanQbeTest.T.StackallocFastInterpSa3Test
