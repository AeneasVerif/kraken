/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryCarve
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.CarveStages
import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_parse_header
import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
import LeanQbe.T.Examples.Kissat.Proofs.Full
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# Vibesat Carving-Prelude Stepping (`Vibesat.DetReloc.BoundaryStep`)

Steps `vibesat_solve_bytes` deterministically to its tail call `vibesat_solve_bytes_wasm`:
- `vibesat_solve_bytes_step_lt1m_eq`: `3456 ≤ wlen < 1048576` (`carve = false`, zero writes).
- `vibesat_solve_bytes_step_parseHeader_false`: `1048576 ≤ wlen` when `kissat_parse_header`
  returns `false`.
- `vibesat_solve_bytes_step_parseHeader_some`: `1048576 ≤ wlen` when
  `parseHeader = some (mv, nc, _)`
  covering both `carve = false` and `carve = true` (16 KiB zero loop + `vm[0..2]` setup).
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full

public section

private theorem sep_left_comm (P Q R : Mem 64 → Prop) :
    (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

private theorem vibesat_solve_bytes_step_prelude {Γ : Env}
    {inPtr cnf_len workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (hw3456 : 3456 ≤ wlen)
    (hfl0 : fuel ≠ 0#64) (hclen : cnf_len = BitVec.ofNat 64 cnfBytes.length)
    (hk : wp Γ Q X
      (.group (sig := [[i64, i64]])
        (fun _ => Blocks.cons (fun xs =>
          .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "vibesat_solve_bytes_wasm"
            (.var inPtr, .var cnf_len, .var workPtr, .var xs.fst, .var fuel, .var xs.snd.fst, ())
            fun r => .ret (.var r.fst, ())) .nil)
        (fun Jpar =>
          let avail := BitVec.ofNat 64 wlen
          .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var avail, .imm 1048576, ())) fun p4 =>
            .jnz (.var p4.fst)
              (.let_ (op2 (.add i64) (.var workPtr) (.var avail)) fun p5 =>
                .let_ (op2 (.sub i64) (.var p5.fst) (.imm 32)) fun p6 =>
                  .let_ (Op.mk (.not i64) (.imm 31, ())) fun p7 =>
                    .let_ (op2 (.and i64) (.var p6.fst) (.var p7.fst)) fun p8 =>
                      .let_ (Op.mk (.sext 32 64) (.imm 2, ())) fun p9 =>
                        .let_ (op2 (.lshr i64) (.var avail) (.var p9.fst)) fun p10 =>
                          .let_ (Op.mk (.not i64) (.imm 65535, ())) fun p11 =>
                            .let_ (op2 (.and i64) (.var p10.fst) (.var p11.fst)) fun p12 =>
                              .group (sig := [[i64]])
                                (fun _ => Blocks.cons (fun p13 =>
                                  .group (sig := [[i64]])
                                    (fun _ => Blocks.cons (fun p14 =>
                                      vibesatCarveBodyExpr inPtr cnf_len workPtr avail
                                        p14.fst p8.fst Jpar.fst)
                                      .nil)
                                    (fun Js2 =>
                                      .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                        (.var p13.fst, .imm 16777216, ())) fun q1 =>
                                        .jnz (.var q1.fst) (.jump Js2.fst (.imm 16777216, ()))
                                          (.jump Js2.fst (.var p13.fst, ())))) .nil)
                                (fun Js1 =>
                                  .let_ (Op.mk (.cmp .ult i64 .bool rfl)
                                    (.var p12.fst, .imm 524288, ())) fun q0 =>
                                    .jnz (.var q0.fst) (.jump Js1.fst (.imm 524288, ()))
                                      (.jump Js1.fst (.var p12.fst, ()))))
              (.jump Jpar.fst (.var avail, .imm 0, ())))) m) :
    Func.wp Γ vibesat_solve_bytes_body (inPtr, cnf_len, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m Q X := by
  have hc_lt : cnfBytes.length < 2 ^ 64 := by have := hbuf.in_fit; omega
  have hw_lt : wlen < 2 ^ 64 := by have := hbuf.work_fit; omega
  have hpad0 : alignPad workPtr = 0 := by
    unfold alignPad; have := hbuf.workAlign64; omega
  unfold Func.wp vibesat_solve_bytes_body
  c0_hstraight
  refine wp_jnz_iff (fuel = 0#64) (by simp [Arg.val, beq_iff_eq])
    (fun h => absurd h hfl0) fun _ => ?_
  c0_hstraight
  refine wp_jnz_iff (inPtr = 0#64) (by simp [Arg.val, beq_iff_eq])
    (fun h => absurd h hbuf.inNe0) fun _ => ?_
  c0_hstraight
  refine wp_jnz_iff (workPtr = 0#64) (by simp [Arg.val, beq_iff_eq])
    (fun h => absurd h hbuf.2.1) fun _ => ?_
  c0_hstraight
  refine wp_jnz_false (by
    rw [hclen]
    exact Proofs.Search.bv64_ugt_sub_allOnes_false inPtr (BitVec.ofNat 64 cnfBytes.length)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]; exact hbuf.in_fit)) ?_
  c0_hstraight
  refine wp_jnz_false (Proofs.Search.bv64_ugt_sub_allOnes_false workPtr (BitVec.ofNat 64 wlen)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]; exact hbuf.work_fit)) ?_
  c0_hstraight
  refine wp_jnz_iff (wlen < alignPad workPtr + 3456) ?_
    (fun hlt => by rw [hpad0] at hlt; omega) fun _ => ?_
  · dsimp only [Arg.val]; rw [align_pad_bv_eq workPtr]
    change decide (BitVec.ofNat 64 wlen < BitVec.ofNat 64 (alignPad workPtr) + 3456#64) = true ↔ _
    rw [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt,
      Nat.mod_eq_of_lt (by have := alignPad_lt8 workPtr; omega),
      Nat.mod_eq_of_lt (by decide : 3456 < 2 ^ 64),
      Nat.mod_eq_of_lt (by have := alignPad_lt8 workPtr; omega)]
  · c0_hstraight
    rw [align_pad_bv_eq workPtr, hpad0, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero, BitVec.sub_zero]
    exact hk

theorem vibesat_solve_bytes_step_lt1m_eq {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat} {m : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hw3456 : 3456 ≤ wlen) (hwlt1m : wlen < 1048576) (hfl0 : fuel ≠ 0#64)
    {f_w : Nat}
    (hrun_w : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ()) m =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
          m).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
          m).2) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
      m := by
  have hModOk := runEnv_vibesat_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    hnd hops_g
  let argsW : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
  let resW : Tup Val [i64] × Mem 64 :=
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm argsW m
  have hw_lt : wlen < 2 ^ 64 := by have := hbuf.work_fit; omega
  have hwp : Func.wp (Env.ofModule (vibesatLinkedMod topoMod) (runEnv (vibesatLinkedMod topoMod)))
      vibesat_solve_bytes_body
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun r m' => r = resW.1 ∧ m' = resW.2) (fun _ _ _ _ => False) := by
    refine vibesat_solve_bytes_step_prelude hbuf hw3456 hfl0 rfl ?_
    refine wp_join_group (fun xs m' => xs = (BitVec.ofNat 64 wlen, 0#64, ()) ∧ m' = m) ?_ ?_
    · intro _ xs m' ⟨hxs, hm'⟩
      cases hxs; cases hm'
      have hrun_w' : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
          (vals (.var inPtr, .var (BitVec.ofNat 64 cnfBytes.length), .var workPtr,
            .var (BitVec.ofNat 64 wlen), .var fuel, .var 0#64, ())) m =
          .ok resW.1 resW.2 := hrun_w
      refine ⟨_, _, runEnv_vibesat_call_intro (P := fun (r : Tup Val [i64]) m'' =>
          r = resW.1 ∧ m'' = resW.2)
        hModOk.nodup (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hrun_w' ⟨rfl, rfl⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro r m' ⟨rfl, rfl⟩; c0_hstraight; exact ⟨rfl, rfl⟩
    · intro Jpar hJpar
      c0_hstraight
      refine wp_jnz_false (by
        dsimp only [Arg.val]; unfold BitVec.ule; rw [decide_eq_false_iff_not,
          show (1048576 : BitVec 64).toNat = 1048576 from by decide,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]; omega) ?_
      c0_hstraight
      exact hJpar (BitVec.ofNat 64 wlen, 0#64, ()) m ⟨rfl, rfl⟩
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨_, _, _, hrun, hok⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hwp
  rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl

private theorem vibesat_solve_bytes_step_ge1m_prelude {Γ : Env}
    {inPtr cnf_len workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (Inv : Tup Val [i64, i64] → Mem 64 → Prop)
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (h1m : 1048576 ≤ wlen)
    (hfl0 : fuel ≠ 0#64) (hclen : cnf_len = BitVec.ofNat 64 cnfBytes.length)
    (hJpar : ∀ (xs : Tup Val [i64, i64]) m', Inv xs m' →
      wp Γ Q X
        (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "vibesat_solve_bytes_wasm"
          (.var inPtr, .var cnf_len, .var workPtr, .var xs.fst, .var fuel, .var xs.snd.fst, ())
          fun r => .ret (.var r.fst, ())) m')
    (hk : ∀ (Js3 : Cont [i64, i64]),
      (∀ xs m', Inv xs m' → Js3 xs m') →
      wp Γ Q X
        (let avail := BitVec.ofNat 64 wlen
         let wasmMem := workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)
         let vmCtx := workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)
         let memBytes := BitVec.ofNat 64 (vibesatWasmBytes wlen)
         .call (as := [i64, i64, i64]) (bs := [.bool]) "kissat_parse_header"
           (.var inPtr, .var (inPtr + cnf_len), .var (workPtr + 2304), ()) fun p29 =>
           .jnz (.var p29.fst)
             (.load i64 (.var (workPtr + 2304)) fun ld =>
               .let_ (op2 (.add i64) (.var (workPtr + 2304)) (.imm 8)) fun p30 =>
                 .load i64 (.var p30.fst) fun ld1 =>
                   .call (as := [i64]) (bs := [i64]) "kissat_fixed_bytes" (.var ld, ()) fun p31 =>
                     .let_ (op2 (.sub i64) (.var (wasmMem - workPtr)) (.imm 2304)) fun p32 =>
                       .group (sig := [[i64, i64]])
                         (fun _ => Blocks.cons (fun p =>
                           .jump Js3 (.var p.fst, .var p.snd.fst, ())) .nil)
                         (fun Js4 =>
                           .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p32.fst, .var p31.fst, ()))
                             fun p33 =>
                             .jnz (.var p33.fst)
                               (.let_ (op2 (.sub i64) (.var p32.fst) (.var p31.fst)) fun p34 =>
                                 .let_ (op2 (.mul i64) (.var ld1) (.imm 40)) fun p35 =>
                                   .let_ (op2 (.add i64) (.var p35.fst) (.imm 136)) fun p36 =>
                                     .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                                       (.var p34.fst, .var p36.fst, ())) fun p37 =>
                                       .jnz (.var p37.fst)
                                         (vibesatCarveZeroExpr wasmMem memBytes vmCtx
                                           (wasmMem - workPtr) Js4.fst)
                                         (.jump Js4.fst (.var avail, .imm 0, ())))
                               (.jump Js4.fst (.var avail, .imm 0, ()))))
             (.jump Js3 (.var avail, .imm 0, ()))) m) :
    Func.wp Γ vibesat_solve_bytes_body (inPtr, cnf_len, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m Q X := by
  have hw_lt : wlen < 2 ^ 64 := by have := hbuf.work_fit; omega
  have hvm_b := vibesatVmBaseOff_bounds h1m
  have hwb_b := vibesatWasmBytes_bounds wlen
  have hg := vibesatCarveGeom_of_ge h1m
  refine vibesat_solve_bytes_step_prelude hbuf (by omega) hfl0 hclen ?_
  refine wp_join_group Inv ?_ ?_
  · intro _ xs m' hxs; exact hJpar xs m' hxs
  · intro Jpar hJpar
    c0_hstraight
    refine wp_jnz_true (by
      dsimp only [Arg.val]
      rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat,
        show (1048576 : BitVec 64).toNat = 1048576 from by decide,
        Nat.mod_eq_of_lt hw_lt]; omega) ?_
    c0_hstraight
    have ⟨hvm_eq, hwb_eq, hwm_eq⟩ :=
      carve_geom_bv64 (workPtr := workPtr) (wlen := wlen)
        hbuf.workAlign64 hbuf.work_fit h1m
    let vmCtxBv := ((workPtr + BitVec.ofNat 64 wlen) - 32#64) &&& ~~~31#64
    let mem0 := (BitVec.ofNat 64 wlen >>> BitVec.signExtend 64 2#32) &&& ~~~65535#64
    let wasmBytesBv :=
      if mem0 < 524288#64 then 524288#64
      else if 16777216#64 < mem0 then 16777216#64
      else mem0
    let vmCtx := workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)
    let memBytes := BitVec.ofNat 64 (vibesatWasmBytes wlen)
    let wasmMem := workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)
    have hvm_bv : vmCtxBv = vmCtx := hvm_eq
    have hwb_bv : wasmBytesBv = memBytes := hwb_eq
    have hwm_bv : (vmCtx - memBytes) &&& ~~~(15 : BitVec 64) = wasmMem := by
      dsimp only [vmCtx, memBytes, wasmMem]
      rw [← hvm_eq, ← hwb_eq]; exact hwm_eq
    have hw_fit := hbuf.work_fit
    have step_clamp : ∀ mb : BitVec 64,
        mb = wasmBytesBv →
        wp Γ Q X (vibesatCarveBodyExpr inPtr cnf_len workPtr (BitVec.ofNat 64 wlen) mb vmCtxBv Jpar)
          m := by
      intro mb rfl
      rw [hvm_bv, hwb_bv]
      unfold vibesatCarveBodyExpr
      c0_hstraight
      refine wp_join_group Inv
        (fun _ xs m' hp => by c0_hstraight; exact hJpar xs m' hp) fun Js1 hJs1 => ?_
      c0_hstraight
      have hvm_nat : vmCtx.toNat = workPtr.toNat + vibesatVmBaseOff wlen := by
        dsimp only [vmCtx]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hwb_nat : memBytes.toNat = vibesatWasmBytes wlen := by
        dsimp only [memBytes]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hwm_nat : wasmMem.toNat = workPtr.toNat + vibesatWasmMemOff wlen := by
        dsimp only [wasmMem]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have h68992_nat : (workPtr + ((3456 : BitVec 64) + 65536)).toNat = workPtr.toNat + 68992 := by
        rw [show ((3456 : BitVec 64) + 65536 : BitVec 64) = 68992#64 from rfl, BitVec.toNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 68992 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      have hp17_nat : (workPtr + ((3456 : BitVec 64) + 65536) + memBytes).toNat =
          workPtr.toNat + 68992 + vibesatWasmBytes wlen := by
        rw [BitVec.toNat_add, h68992_nat, hwb_nat, Nat.mod_eq_of_lt (by omega)]
      refine wp_jnz_true (by
        dsimp only [Arg.val]; unfold BitVec.ult
        rw [decide_eq_true_eq, hp17_nat, hvm_nat]; omega) ?_
      c0_hstraight
      rw [hwm_bv]
      refine wp_join_group Inv
        (fun _ xs m' hp => by c0_hstraight; exact hJs1 xs m' hp) fun Js2 hJs2 => ?_
      c0_hstraight
      refine wp_jnz_true (by
        dsimp only [Arg.val]
        rw [BitVec.ule_iff_le, BitVec.le_def, h68992_nat, hwm_nat]; omega) ?_
      c0_hstraight
      refine wp_jnz_true (by
        dsimp only [Arg.val]
        rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_add, hwm_nat,
          hwb_nat, hvm_nat, Nat.mod_eq_of_lt (by omega)]; omega) ?_
      c0_hstraight
      refine wp_join_group Inv
        (fun _ xs m' hp => by c0_hstraight; exact hJs2 xs m' hp) fun Js3 hJs3 => ?_
      c0_hstraight
      exact hk Js3 hJs3
    let m1Bv := if mem0 < 524288#64 then 524288#64 else mem0
    have hwasm_eq : (if 16777216#64 < m1Bv then 16777216#64 else m1Bv) =
        wasmBytesBv := by
      by_cases h1 : mem0 < 524288#64
      · simp [m1Bv, wasmBytesBv, h1]
      · simp [m1Bv, wasmBytesBv, h1]
    refine wp_join_group (fun ys m' => ys = (m1Bv, ()) ∧ m' = m) ?_ ?_
    · intro _ ys m' ⟨hys, hm'⟩
      cases hys; cases hm'
      c0_hstraight
      refine wp_join_group (fun zs m'' => zs = (wasmBytesBv, ()) ∧ m'' = m) ?_ ?_
      · intro _ zs m'' ⟨hzs, hm''⟩
        cases hzs; cases hm''
        exact step_clamp wasmBytesBv rfl
      · intro Js2 hJs2
        c0_hstraight
        by_cases hgt : 16777216#64 < m1Bv
        · refine wp_jnz_true (by dsimp only [Arg.val]; exact decide_eq_true hgt) ?_
          · c0_hstraight
            exact hJs2 (16777216#64, ()) m
              ⟨by rw [← hwasm_eq]; simp [hgt], rfl⟩
        · refine wp_jnz_false (by dsimp only [Arg.val]; exact decide_eq_false hgt) ?_
          · c0_hstraight
            exact hJs2 (m1Bv, ()) m ⟨by rw [← hwasm_eq]; simp [hgt], rfl⟩
    · intro Js1 hJs1
      c0_hstraight
      by_cases hlt : mem0 < 524288#64
      · refine wp_jnz_true (by dsimp only [Arg.val]; exact decide_eq_true hlt) ?_
        · c0_hstraight; exact hJs1 (524288#64, ()) m ⟨by simp [m1Bv, hlt], rfl⟩
      · refine wp_jnz_false (by dsimp only [Arg.val]; exact decide_eq_false hlt) ?_
        · c0_hstraight; exact hJs1 (mem0, ()) m ⟨by simp [m1Bv, hlt], rfl⟩

theorem vibesat_solve_bytes_step_parseHeader_false {wm : WModule} {topoMod : Module}
    {wf : WFunc} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat} {m m_ph : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen) (h1m : 1048576 ≤ wlen)
    (hfl0 : fuel ≠ 0#64) {f_ph f_w : Nat}
    (hph : interpFn kissatModule f_ph Src.Dimacs.fns[5]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m =
      .ok (false, ()) m_ph)
    (hrun_w : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
      m_ph =
      .ok (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
          m_ph).1
        (detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
          m_ph).2) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ())
      m_ph := by
  have hModOk := runEnv_vibesat_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    hnd hops_g
  have hph_v : interpFn (vibesatLinkedMod topoMod) f_ph Src.Dimacs.fns[5]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m =
      .ok (false, ()) m_ph :=
    interpFn_kissat40_to_vibesat hnd (by unfold kissat40Fns; simp [List.getElem_mem]) hph
  let resW : Tup Val [i64] × Mem 64 :=
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, 0#64, ()) m_ph
  have hwp : Func.wp (Env.ofModule (vibesatLinkedMod topoMod) (runEnv (vibesatLinkedMod topoMod)))
      vibesat_solve_bytes_body
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun r m' => r = resW.1 ∧ m' = resW.2) (fun _ _ _ _ => False) := by
    refine vibesat_solve_bytes_step_ge1m_prelude
      (fun xs m' => xs = (BitVec.ofNat 64 wlen, 0#64, ()) ∧ m' = m_ph) hbuf h1m hfl0 rfl ?_ ?_
    · intro _ _ ⟨hxs, hm'⟩
      cases hxs; cases hm'
      have hrun_w' : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
          (vals (.var inPtr, .var (BitVec.ofNat 64 cnfBytes.length), .var workPtr,
            .var (BitVec.ofNat 64 wlen), .var fuel, .var 0#64, ())) m_ph =
          .ok resW.1 resW.2 := hrun_w
      refine ⟨_, _, runEnv_vibesat_call_intro (P := fun (r : Tup Val [i64]) m'' =>
          r = resW.1 ∧ m'' = resW.2)
          hModOk.nodup (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hrun_w' ⟨rfl, rfl⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro r m'' ⟨hr, hm''⟩; cases hr; cases hm''; c0_hstraight; exact ⟨rfl, rfl⟩
    · intro Js3 hJs3
      have hph_v' : interpFn (vibesatLinkedMod topoMod) f_ph Src.Dimacs.fns[5]
          (vals (.var inPtr, .var (inPtr + BitVec.ofNat 64 cnfBytes.length),
            .var (workPtr + 2304), ())) m = .ok (false, ()) m_ph := hph_v
      refine ⟨_, _, runEnv_vibesat_call_intro
          (P := fun r m'' => r = (false, ()) ∧ m'' = m_ph)
          hModOk.nodup (fnMem_parseHeader_v (topoMod := topoMod)) hph_v' ⟨rfl, rfl⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro r m'' ⟨hr, hm''⟩; cases hr; cases hm''
      c0_hstraight
      refine wp_jnz_false rfl ?_
      c0_hstraight
      exact hJs3 (BitVec.ofNat 64 wlen, 0#64, ()) m_ph ⟨rfl, rfl⟩
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨_, _, _, hrun, hok⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hwp
  rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl

private theorem step_carve_post_mem_eq {inPtr workPtr : BitVec 64}
    {cnfBytes wAfterHdr : List UInt8} {wlen offW wb offV : Nat} {m_ph : Mem 64}
    (hwah_len : wAfterHdr.length = wlen)
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (h1m : 1048576 ≤ wlen)
    (hm_ph_eq : m_ph = (cnfBytes.At inPtr).union (wAfterHdr.At workPtr))
    (hoffW : 2304 ≤ offW) (hwb_ge : 16384 ≤ wb) (hwb_le : offW + wb ≤ offV)
    (hoffV : offV + 32 ≤ wlen) (hwb_lt : wb < 2 ^ 63) :
    let vmBytes : List UInt8 :=
      Int.toBytes 8 (workPtr + BitVec.ofNat 64 offW).toInt ++
      Int.toBytes 8 (wb : Int) ++ Int.toBytes 8 (wb : Int)
    let wZ := spliceBytes wAfterHdr offW (List.replicate 16384 0)
    let wPost := spliceBytes wZ offV vmBytes
    (region (workPtr + BitVec.ofNat 64 offW) 16384 ⋆
      (bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW) ⋆
        bytes (workPtr + BitVec.ofNat 64 (offW + 16384))
          ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ⋆
        region (workPtr + BitVec.ofNat 64 offV) 24 ⋆
        bytes (workPtr + BitVec.ofNat 64 (offV + 24)) (wAfterHdr.drop (offV + 24)))) m_ph ∧
    ∀ m_out,
      (cell64 (workPtr + BitVec.ofNat 64 offV) (workPtr + BitVec.ofNat 64 offW) ⋆
       cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) (BitVec.ofNat 64 wb) ⋆
       cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) (BitVec.ofNat 64 wb) ⋆
       bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0) ⋆
       bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW) ⋆
       bytes (workPtr + BitVec.ofNat 64 (offW + 16384))
         ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ⋆
       bytes (workPtr + BitVec.ofNat 64 (offV + 24)) (wAfterHdr.drop (offV + 24))) m_out →
      m_out = (cnfBytes.At inPtr).union (wPost.At workPtr) := by
  intro vmBytes wZ wPost
  have hw_fit := hbuf.work_fit
  have hvmB_l : vmBytes.length = 24 := by simp [vmBytes, Int.toBytes_length]
  have hwZ_l : wZ.length = wlen := by
    rw [spliceBytes_length (by rw [List.length_replicate, hwah_len]; omega), hwah_len]
  have hwb_toInt : (BitVec.ofNat 64 wb).toInt = (wb : Int) := by
    simp only [BitVec.toInt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : wb < 2 ^ 64)]
    split <;> omega
  refine ⟨?_, fun m_out hm_out => ?_⟩
  · have hsplit_a : wAfterHdr =
        wAfterHdr.take offW ++
        (((wAfterHdr.drop offW).take 16384) ++
        (((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ++
        (((wAfterHdr.drop offV).take 24) ++
        wAfterHdr.drop (offV + 24)))) := by
      have s1 := List.take_append_drop offW wAfterHdr
      have s2 := List.take_append_drop 16384 (wAfterHdr.drop offW)
      have s3 := List.take_append_drop (offV - (offW + 16384)) (wAfterHdr.drop (offW + 16384))
      have s4 := List.take_append_drop 24 (wAfterHdr.drop offV)
      rw [List.drop_drop] at s2 s3 s4
      rw [show offW + 16384 + (offV - (offW + 16384)) = offV by omega] at s3
      rw [s4, s3, s2, s1]
    have hl1 : (wAfterHdr.take offW).length = offW :=
      List.length_take_of_le (by rw [hwah_len]; omega)
    have hl2 : ((wAfterHdr.drop offW).take 16384).length = 16384 :=
      List.length_take_of_le (by rw [List.length_drop, hwah_len]; omega)
    have hl3 : ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))).length =
        offV - (offW + 16384) :=
      List.length_take_of_le (by rw [List.length_drop, hwah_len]; omega)
    have hl4 : ((wAfterHdr.drop offV).take 24).length = 24 :=
      List.length_take_of_le (by rw [List.length_drop, hwah_len]; omega)
    have hm_base : (bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW ++
        (((wAfterHdr.drop offW).take 16384) ++
        (((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ++
        (((wAfterHdr.drop offV).take 24) ++
        wAfterHdr.drop (offV + 24)))))) m_ph := by
      rw [← hsplit_a]
      exact sep_iff.mpr ⟨_, _, hm_ph_eq.symm,
        bytes_At_inter_empty hbuf.in_fit (hwah_len ▸ hbuf.work_fit) (hwah_len ▸ hdj), rfl, rfl⟩
    rw [bytes_append_sep_bnd hl1 (by
        simp only [List.length_append, hl2, hl3, hl4, List.length_drop, hwah_len]; omega),
      bytes_append_sep_bnd hl2 (by
        simp only [List.length_append, hl3, hl4, List.length_drop, hwah_len]; omega),
      bytes_append_sep_bnd hl3 (by
        simp only [List.length_append, hl4, List.length_drop, hwah_len]; omega),
      bytes_append_sep_bnd hl4 (by rw [List.length_drop, hwah_len]; omega)] at hm_base
    simp only [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
      show offW + 16384 + (offV - (offW + 16384)) = offV by omega] at hm_base
    have hr2 : ∀ m_r, bytes (workPtr + BitVec.ofNat 64 offW)
          ((wAfterHdr.drop offW).take 16384) m_r →
        region (workPtr + BitVec.ofNat 64 offW) 16384 m_r :=
      fun _ h => by unfold bytes at h; exact ⟨_, hl2, h.symm⟩
    have hr4 : ∀ m_r, bytes (workPtr + BitVec.ofNat 64 offV)
          ((wAfterHdr.drop offV).take 24) m_r →
        region (workPtr + BitVec.ofNat 64 offV) 24 m_r :=
      fun _ h => by unfold bytes at h; exact ⟨_, hl4, h.symm⟩
    have hm_reg1 :=
      sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2 => sep_mono hr2 h2) h1) hm_base
    have hm_reg := sep_mono_r (fun _ h1 => sep_mono_r (fun _ h2 =>
      sep_mono_r (fun _ h3 => sep_mono_r (fun _ h4 => sep_mono hr4 h4) h3) h2) h1) hm_reg1
    rw [sep_left_comm (bytes workPtr (wAfterHdr.take offW))
        (region (workPtr + BitVec.ofNat 64 offW) 16384),
      sep_left_comm (bytes inPtr cnfBytes)
        (region (workPtr + BitVec.ofNat 64 offW) 16384),
      ← sep_assoc (bytes inPtr cnfBytes) (bytes workPtr (wAfterHdr.take offW)) _,
      ← sep_assoc (bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW)) _ _,
      ← sep_assoc (bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW) ⋆
        bytes (workPtr + BitVec.ofNat 64 (offW + 16384)) _) _ _] at hm_reg
    exact hm_reg
  · have hvm_b_at :
        (cell64 (workPtr + BitVec.ofNat 64 offV) (workPtr + BitVec.ofNat 64 offW) ⋆
         cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) (BitVec.ofNat 64 wb) ⋆
         cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) (BitVec.ofNat 64 wb)) =
        bytes (workPtr + BitVec.ofNat 64 offV) vmBytes := by
      symm; dsimp only [vmBytes]
      rw [← hwb_toInt, List.append_assoc,
        bytes_append_sep_bnd (Int.toBytes_length 8 _) (by
          simp only [List.length_append, Int.toBytes_length]; omega),
        bytes_append_sep_bnd (Int.toBytes_length 8 _) (by rw [Int.toBytes_length]; omega),
        show (workPtr + BitVec.ofNat 64 offV + 8#64) + 8#64 =
          workPtr + BitVec.ofNat 64 offV + 16#64 from by rw [BitVec.add_assoc]; rfl,
        ← sep_assoc]; rfl
    have hwpost_bytes : bytes workPtr wPost =
        (bytes workPtr (wAfterHdr.take offW) ⋆
         bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0) ⋆
         bytes (workPtr + BitVec.ofNat 64 (offW + 16384))
           ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ⋆
         bytes (workPtr + BitVec.ofNat 64 offV) vmBytes ⋆
         bytes (workPtr + BitVec.ofNat 64 (offV + 24)) (wAfterHdr.drop (offV + 24))) := by
      have hl1 : (wAfterHdr.take offW).length = offW :=
        List.length_take_of_le (by rw [hwah_len]; omega)
      have hl2 : (List.replicate 16384 (0 : UInt8)).length = 16384 := List.length_replicate
      have hl3 : ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))).length =
          offV - (offW + 16384) :=
        List.length_take_of_le (by rw [List.length_drop, hwah_len]; omega)
      have hz_eq : wZ.take offV =
          wAfterHdr.take offW ++ List.replicate 16384 0 ++
            (wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384)) := by
        apply List.ext_getElem?; intro i
        by_cases h1 : i < offW
        · rw [List.getElem?_take_of_lt (by omega),
            spliceBytes_get?_lt (by rw [hwah_len]; omega) h1,
            List.getElem?_append_left (by rw [List.length_append, hl1, hl2]; omega),
            List.getElem?_append_left (by rw [hl1]; omega),
            List.getElem?_take_of_lt h1]
        · by_cases h2 : i < offW + 16384
          · rw [List.getElem?_take_of_lt (by omega),
              spliceBytes_get?_mid (by rw [hwah_len]; omega) (by omega) (by
                rw [List.length_replicate]; exact h2),
              List.getElem?_append_left (by rw [List.length_append, hl1, hl2]; omega),
              List.getElem?_append_right (by rw [hl1]; omega), hl1]
          · by_cases h3 : i < offV
            · rw [List.getElem?_take_of_lt h3,
                spliceBytes_get?_ge (by rw [List.length_replicate, hwah_len]; omega)
                  (by rw [List.length_replicate]; omega),
                List.getElem?_append_right (by rw [List.length_append, hl1, hl2]; omega),
                List.length_append, hl1, hl2, List.getElem?_take_of_lt (by omega),
                List.getElem?_drop]
              exact congrArg (wAfterHdr[·]?) (by omega)
            · rw [List.getElem?_eq_none (by simp only [List.length_take, hwZ_l]; omega),
                List.getElem?_eq_none (by simp only [List.length_append, hl1, hl2, hl3]; omega)]
      have hz_drop : wZ.drop (offV + 24) = wAfterHdr.drop (offV + 24) := by
        apply List.ext_getElem?; intro i
        rw [List.getElem?_drop, List.getElem?_drop]
        exact spliceBytes_get?_ge (by rw [List.length_replicate, hwah_len]; omega)
          (by rw [List.length_replicate]; omega)
      dsimp only [wPost]
      rw [spliceBytes_sep (by rw [hwZ_l]; exact hbuf.work_fit) (by rw [hvmB_l, hwZ_l]; omega),
        hvmB_l, hz_eq, hz_drop,
        bytes_append_sep_bnd (n := offW + 16384) (by rw [List.length_append, hl1, hl2])
          (by simp only [List.length_append, hl1, hl2, hl3]; omega),
        bytes_append_sep_bnd hl1 (by omega)]
    have hm_all : (bytes inPtr cnfBytes ⋆ bytes workPtr wPost) m_out := by
      rw [hvm_b_at] at hm_out
      rw [sep_comm (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes)
          (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0)),
        sep_assoc (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0))
          (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes) (bytes inPtr cnfBytes),
        sep_comm (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes) (bytes inPtr cnfBytes),
        ← sep_assoc (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0))
          (bytes inPtr cnfBytes) (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes),
        sep_assoc (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0) ⋆
            bytes inPtr cnfBytes)
          (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes) (bytes workPtr (wAfterHdr.take offW)),
        sep_comm (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes)
          (bytes workPtr (wAfterHdr.take offW)),
        ← sep_assoc (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0) ⋆
            bytes inPtr cnfBytes)
          (bytes workPtr (wAfterHdr.take offW)) (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes),
        sep_assoc _ (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes)
          (bytes (workPtr + BitVec.ofNat 64 (offW + 16384)) _),
        sep_comm (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes)
          (bytes (workPtr + BitVec.ofNat 64 (offW + 16384)) _),
        ← sep_assoc _ (bytes (workPtr + BitVec.ofNat 64 (offW + 16384)) _)
          (bytes (workPtr + BitVec.ofNat 64 offV) vmBytes),
        sep_comm (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0))
          (bytes inPtr cnfBytes),
        sep_assoc (bytes inPtr cnfBytes)
          (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0))
          (bytes workPtr (wAfterHdr.take offW)),
        sep_comm (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0))
          (bytes workPtr (wAfterHdr.take offW)),
        sep_assoc (bytes inPtr cnfBytes) _ _,
        sep_assoc (bytes inPtr cnfBytes) _ _,
        sep_assoc (bytes inPtr cnfBytes) _ _] at hm_out
      rw [hwpost_bytes]; exact hm_out
    rcases sep_iff.mp hm_all with ⟨_, _, hu, _, rfl, rfl⟩
    exact hu.symm

private theorem vibesat_solve_bytes_step_parseHeader_some_carve
    {wm : WModule} {topoMod : Module} {wf : WFunc}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (h1m : 1048576 ≤ wInit.length) (hfl0 : fuel ≠ 0#64)
    {mv nc : Nat} {rest : List UInt8}
    (hph : Ref.parseHeader cnfBytes = some (mv, nc, rest))
    (hcarve : vibesatCarveCondBool cnfBytes wInit.length = true)
    {d' : KissatDimacs} {m_ph : Mem 64}
    (hmv_b : mv < dimacsBound) (hnc_b : nc < dimacsBound)
    (hdmv : d'.mv = BitVec.ofNat 64 mv) (hdnc : d'.nc = BitVec.ofNat 64 nc)
    (hdval : d'.val = BitVec.ofNat 64 nc)
    (hm_ph_eq : m_ph = (cnfBytes.At inPtr).union ((spliceBytes wInit 2304 d'.toBytes).At workPtr))
    {f_ph : Nat}
    (hph_v : interpFn (vibesatLinkedMod topoMod) f_ph Src.Dimacs.fns[5]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr)) = .ok (true, ()) m_ph)
    (hModOk : ModuleOk (runEnv (vibesatLinkedMod topoMod)) (vibesatLinkedMod topoMod))
    (hld_mv : loadVal m_ph i64 (workPtr + 2304#64) = some (BitVec.ofNat 64 mv))
    (hld_nc : loadVal m_ph i64 (workPtr + 2304#64 + 8#64) = some (BitVec.ofNat 64 nc))
    (hba_sub : ((workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) - workPtr) - 2304) =
      BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304))
    (hba_nat : (BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304)).toNat =
      vibesatWasmMemOff wInit.length - 2304)
    (hfb_nat : (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv)).toNat =
      Kissat.Spec.Internal.fullFixedBytes mv)
    (hcl_nat : (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136)
    (hsh_c : VibesatCarveShape (vibesatCarveCondBool cnfBytes wInit.length) wInit.length) :
    ∃ (dOut : KissatDimacs) (wPost : List UInt8),
      mv < dimacsBound ∧ nc < dimacsBound ∧
      dOut.mv = BitVec.ofNat 64 mv ∧ dOut.nc = BitVec.ofNat 64 nc ∧
      dOut.val = BitVec.ofNat 64 nc ∧ wPost.length = wInit.length ∧
      (∀ off, off < wInit.length → off < 2304 ∨
        (2336 ≤ off ∧ (true = false ∨
          (¬(vibesatWasmMemOff wInit.length ≤ off ∧ off < vibesatWasmMemOff wInit.length + 16384) ∧
           ¬(vibesatVmBaseOff wInit.length ≤ off ∧ off < vibesatVmBaseOff wInit.length + 24)))) →
        wPost[off]? = wInit[off]?) ∧
      (∀ off, 2304 ≤ off → off < 2336 → wPost[off]? = dOut.toBytes[off - 2304]?) ∧
      (true = true →
        (wPost.drop (vibesatWasmMemOff wInit.length)).take 16384 = List.replicate 16384 0 ∧
        (wPost.drop (vibesatVmBaseOff wInit.length)).take 24 =
          Int.toBytes 8 (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length)).toInt ++
          Int.toBytes 8 (vibesatWasmBytes wInit.length) ++
          Int.toBytes 8 (vibesatWasmBytes wInit.length)) ∧
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        ((cnfBytes.At inPtr).union (wInit.At workPtr)) =
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 (vibesatWasmMemOff wInit.length), fuel,
          workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length), ())
        ((cnfBytes.At inPtr).union (wPost.At workPtr)) := by
  have hw_fit := hbuf.work_fit
  have hvm_b := vibesatVmBaseOff_bounds h1m
  have hwb_b := vibesatWasmBytes_bounds wInit.length
  have hg := vibesatCarveGeom_of_ge h1m
  let wAfterHdr := spliceBytes wInit 2304 d'.toBytes
  have hwah_len : wAfterHdr.length = wInit.length :=
    spliceBytes_length (by rw [KissatDimacs.toBytes_length]; omega)
  have hcc : vibesatWasmCarveCond cnfBytes wInit.length :=
    vibesatCarveCondBool_true_iff.mp hcarve
  have hs := hsh_c.2 hcarve
  have hwc_ge : vibesatWasmMemOff wInit.length + 16384 ≤ vibesatVmBaseOff wInit.length := by
    have := hcc.2.2.2.1; omega
  let offW := vibesatWasmMemOff wInit.length
  let wb := vibesatWasmBytes wInit.length
  let offV := vibesatVmBaseOff wInit.length
  let vmBytes : List UInt8 :=
    Int.toBytes 8 (workPtr + BitVec.ofNat 64 offW).toInt ++
    Int.toBytes 8 (wb : Int) ++ Int.toBytes 8 (wb : Int)
  have hvmB_l : vmBytes.length = 24 := by simp [vmBytes, Int.toBytes_length]
  let wZ := spliceBytes wAfterHdr offW (List.replicate 16384 0)
  have hwZ_l : wZ.length = wInit.length := by
    rw [spliceBytes_length (by rw [List.length_replicate, hwah_len]; omega), hwah_len]
  let wPost := spliceBytes wZ offV vmBytes
  have hwPost_l : wPost.length = wInit.length := by
    rw [spliceBytes_length (by rw [hvmB_l, hwZ_l]; omega), hwZ_l]
  have hwb_toInt : (BitVec.ofNat 64 wb).toInt = (wb : Int) := by
    simp only [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wb < 2 ^ 64)]
    split <;> omega
  have hdim_b : dimacsBound ≤ 10 ^ 9 := by unfold dimacsBound; decide
  have hfb_lt : Kissat.Spec.Internal.fullFixedBytes mv < 2 ^ 64 := by
    unfold Kissat.Spec.Internal.fullFixedBytes Kissat.Spec.Internal.valsBytes
      Kissat.Spec.Internal.markBytes Kissat.Spec.Internal.u32FullBytes
      Kissat.Spec.Internal.fullMinDepthOf
    split <;> omega
  have hwp_fb : fullEnv "kissat_fixed_bytes" [i64] [i64] (BitVec.ofNat 64 mv, ()) m_ph
      (fun r m' => r = (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) ∧ m' = m_ph)
      (fun _ _ _ _ => False) := by
    refine fullEnv_has_fixed_bytes _ _ _ _ ⟨by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl⟩
  obtain ⟨⟨hr_fb, hm_fb⟩, f_fb, hrun_fb⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_fixedBytes hwp_fb
  rw [hr_fb, hm_fb] at hrun_fb
  have hfb_v := interpFn_kissat40_to_vibesat hnd (by unfold kissat40Fns; simp [List.getElem_mem])
    hrun_fb
  have hw_sub : Kissat.Spec.Internal.fullFixedBytes mv ≤ offW - 2304 ∧
      nc * 40 + 136 ≤ (offW - 2304) - Kissat.Spec.Internal.fullFixedBytes mv := by
    rcases hcc with ⟨_, _, _, _, mv', nc', rest', hph', hf0', hnc'⟩
    rw [hph] at hph'; cases hph'; exact ⟨hf0', hnc'⟩
  obtain ⟨hm_ph_split, hm_post_eq⟩ :=
    step_carve_post_mem_eq (offW := offW) (wb := wb) (offV := offV)
      hwah_len hbuf hdj h1m hm_ph_eq (by omega) (by omega) (by omega)
      (by omega) (by omega)
  let mPost := (cnfBytes.At inPtr).union (wPost.At workPtr)
  have hpost_z : (wPost.drop offW).take 16384 = List.replicate 16384 0 := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 16384
    · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_replicate]
      simp only [hi, ↓reduceIte]
      have hlt_v : offW + i < offV := by omega
      dsimp only [wPost, wZ]
      rw [spliceBytes_get?_lt (by rw [hwZ_l]; omega) hlt_v,
        spliceBytes_get?_mid (by rw [hwah_len]; omega) (by omega)
          (by rw [List.length_replicate]; omega),
        List.getElem?_replicate]
      simp only [show offW + i - offW < 16384 from by omega, ↓reduceIte]
    · have hl_none : ((wPost.drop offW).take 16384).length ≤ i := by
        rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_not_lt hi)
      rw [List.getElem?_eq_none hl_none,
        List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
  have hpost_vm : (wPost.drop offV).take 24 = vmBytes := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < 24
    · rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
      dsimp only [wPost]
      rw [spliceBytes_get?_mid (by rw [hwZ_l]; omega) (by omega) (by rw [hvmB_l]; omega)]
      exact congrArg (vmBytes[·]?) (by omega)
    · have hl_none : ((wPost.drop offV).take 24).length ≤ i := by
        rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_not_lt hi)
      rw [List.getElem?_eq_none hl_none, List.getElem?_eq_none (by rw [hvmB_l]; omega)]
  have hm_inv : WasmMemInv true (workPtr + BitVec.ofNat 64 offV)
      (workPtr + BitVec.ofNat 64 offW) (BitVec.ofNat 64 wb) (BitVec.ofNat 64 wb)
      (fun hm => (solveBytesMem inPtr workPtr cnfBytes offW ⋆
        (region (workPtr + BitVec.ofNat 64 offW + BitVec.ofNat 64 wb)
          (offV - (offW + wb)) ⋆
        region ((workPtr + BitVec.ofNat 64 offV) + 24#64) (wInit.length - (offV + 24)))) hm)
      mPost := by
    have hsh_t : VibesatCarveShape true wInit.length := by rw [← hcarve]; exact hsh_c
    have hoffW_le : offW ≤ wInit.length := by omega
    have hinv := vibesat_wasmMemInv_of_prefix (inPtr := inPtr) (workPtr := workPtr)
      (cnfBytes := cnfBytes) (wInit := wPost) (wPre := wPost.take offW) (ka := offW)
      (hwPost_l ▸ hbuf) (hwPost_l ▸ hdj) hs.2.1 (by rw [hwPost_l]; exact hoffW_le)
      (List.length_take_of_le (by rw [hwPost_l]; exact hoffW_le))
      (fun _ => ⟨hwPost_l ▸ hsh_t, by rw [hwPost_l], hpost_z, by
        simpa only [hwPost_l, ← hwb_toInt] using hpost_vm⟩)
    have hlt_w : decide (offW < wPost.length) = true := decide_eq_true (by rw [hwPost_l]; omega)
    simp only [hlt_w, ↓reduceIte, List.take_append_drop] at hinv
    simpa only [hwPost_l] using hinv
  have hm_inv_if :
      (if true = true then
          WasmMemInv true (workPtr + BitVec.ofNat 64 offV)
            (workPtr + BitVec.ofNat 64 offW) (BitVec.ofNat 64 wb) (BitVec.ofNat 64 wb)
            (fun hm => (solveBytesMem inPtr workPtr cnfBytes offW ⋆
              (region (workPtr + BitVec.ofNat 64 offW + BitVec.ofNat 64 wb)
                (offV - (offW + wb)) ⋆
              region ((workPtr + BitVec.ofNat 64 offV) + 24#64) (wInit.length - (offV + 24)))) hm)
            mPost
        else
          WasmMemInv false 0#64 0#64 0#64 0#64
            (fun hm => (solveBytesMem inPtr workPtr cnfBytes wInit.length ⋆ emp) hm)
            mPost) := by
    simp only [↓reduceIte]; exact hm_inv
  have hsh_t : VibesatCarveShape true wInit.length := by rw [← hcarve]; exact hsh_c
  obtain ⟨⟨f_w, hrun_w⟩, _⟩ := vibesat_wasm_run_of_inv hv haux hsub hacyc hext hexits hwf hnm hmem
    hty hfEntry hnd hops_g hbuf hsh_t (carve := true) (fuel := fuel) (m := mPost) hm_inv_if
  let resW : Tup Val [i64] × Mem 64 :=
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 offW,
        fuel, workPtr + BitVec.ofNat 64 offV, ()) mPost
  have hwp : Func.wp (Env.ofModule (vibesatLinkedMod topoMod) (runEnv (vibesatLinkedMod topoMod)))
      vibesat_solve_bytes_body
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length,
        fuel, ()) ((cnfBytes.At inPtr).union (wInit.At workPtr))
      (fun r m' => r = resW.1 ∧ m' = resW.2) (fun _ _ _ _ => False) := by
    refine vibesat_solve_bytes_step_ge1m_prelude
      (fun xs m' => xs = (BitVec.ofNat 64 offW, workPtr + BitVec.ofNat 64 offV, ()) ∧
        m' = mPost) hbuf h1m hfl0 rfl ?_ ?_
    · intro _ _ ⟨hxs, hm'⟩
      cases hxs; cases hm'
      have hrun_w' : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
          (vals (.var inPtr, .var (BitVec.ofNat 64 cnfBytes.length), .var workPtr,
            .var (BitVec.ofNat 64 offW), .var fuel,
            .var (workPtr + BitVec.ofNat 64 offV), ())) mPost =
          .ok resW.1 resW.2 := by
        simp only [↓reduceIte] at hrun_w
        exact hrun_w
      refine ⟨_, _, runEnv_vibesat_call_intro (P := fun (r : Tup Val [i64]) m'' =>
          r = resW.1 ∧ m'' = resW.2)
          hModOk.nodup (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hrun_w' ⟨rfl, rfl⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro r m'' ⟨hr, hm''⟩; cases hr; cases hm''; c0_hstraight; exact ⟨rfl, rfl⟩
    · intro Js3 hJs3
      have hph_v' : interpFn (vibesatLinkedMod topoMod) f_ph Src.Dimacs.fns[5]
          (vals (.var inPtr, .var (inPtr + BitVec.ofNat 64 cnfBytes.length),
            .var (workPtr + 2304), ())) ((cnfBytes.At inPtr).union (wInit.At workPtr)) =
          .ok (true, ()) m_ph := hph_v
      refine ⟨_, _, runEnv_vibesat_call_intro
          (P := fun r m'' => r = (true, ()) ∧ m'' = m_ph)
          hModOk.nodup (fnMem_parseHeader_v (topoMod := topoMod)) hph_v' ⟨rfl, rfl⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro _ _ ⟨hr, hm''⟩; cases hr; cases hm''
      c0_hstraight
      refine wp_jnz_true rfl ?_
      refine ⟨BitVec.ofNat 64 mv, hld_mv, ?_⟩
      c0_hstraight
      refine ⟨BitVec.ofNat 64 nc, hld_nc, ?_⟩
      c0_hstraight
      refine ⟨_, _, runEnv_vibesat_call_intro
          (P := fun r m'' =>
            r = (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) ∧ m'' = m_ph)
          hModOk.nodup fnMem_fixedBytes_bnd hfb_v ⟨rfl, rfl⟩,
        ?_, fun _ _ _ _ h => h⟩
      rintro _ _ ⟨hr, hm''⟩; cases hr; cases hm''
      c0_hstraight
      rw [hba_sub]
      refine wp_join_group (fun xs m' =>
          xs = (BitVec.ofNat 64 offW, workPtr + BitVec.ofNat 64 offV, ()) ∧ m' = mPost)
        (fun _ xs m' hp => by c0_hstraight; exact hJs3 xs m' hp) fun Js4 hJs4 => ?_
      c0_hstraight
      have hule1 : BitVec.ule (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv))
          (BitVec.ofNat 64 (offW - 2304)) = true := by
        rw [BitVec.ule_iff_le, BitVec.le_def, hfb_nat, hba_nat]; exact hw_sub.1
      refine wp_jnz_true (by simp only [Arg.val]; exact hule1) ?_
      c0_hstraight
      have hle_sub : BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv) ≤
          BitVec.ofNat 64 (offW - 2304) := by
        rw [BitVec.le_def, hfb_nat, hba_nat]; exact hw_sub.1
      have hule2 : BitVec.ule (BitVec.ofNat 64 nc * 40#64 + 136#64)
          (BitVec.ofNat 64 (offW - 2304) -
            BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv)) = true := by
        rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_sub_of_le hle_sub,
          hba_nat, hfb_nat, hcl_nat]; exact hw_sub.2
      refine wp_jnz_true (by simp only [Arg.val]; exact hule2) ?_
      unfold vibesatCarveZeroExpr
      refine zero_wasm_loop_zeros_wp hm_ph_split fun m2 hm2 => ?_
      c0_hstraight
      have hm2_vm : (region (workPtr + BitVec.ofNat 64 offV) 24 ⋆
          (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0) ⋆
           (bytes inPtr cnfBytes ⋆ bytes workPtr (wAfterHdr.take offW) ⋆
            bytes (workPtr + BitVec.ofNat 64 (offW + 16384))
              ((wAfterHdr.drop (offW + 16384)).take (offV - (offW + 16384))) ⋆
            bytes (workPtr + BitVec.ofNat 64 (offV + 24)) (wAfterHdr.drop (offV + 24))))) m2 := by
        rw [sep_assoc (bytes inPtr cnfBytes ⋆ _ ⋆ _) (region (workPtr + BitVec.ofNat 64 offV) 24)
            (bytes (workPtr + BitVec.ofNat 64 (offV + 24)) _),
          sep_comm (region (workPtr + BitVec.ofNat 64 offV) 24)
            (bytes (workPtr + BitVec.ofNat 64 (offV + 24)) _),
          ← sep_assoc (bytes inPtr cnfBytes ⋆ _ ⋆ _)
            (bytes (workPtr + BitVec.ofNat 64 (offV + 24)) _)
            (region (workPtr + BitVec.ofNat 64 offV) 24),
          sep_comm _ (region (workPtr + BitVec.ofNat 64 offV) 24),
          sep_left_comm (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0))] at hm2
        exact hm2
      have h24_to_cells := sep_mono (fun _ hr => region24_to_cells3 hr) hm2_vm
      simp only [sep_ex_l] at h24_to_cells
      rcases h24_to_cells with ⟨v0, v1, v2, hm2_c⟩
      rw [sep_assoc] at hm2_c
      rw [sep_assoc (cell64 (workPtr + BitVec.ofNat 64 offV) _)] at hm2_c
      have hmul0 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 8 : BitVec 64) = 0 := by
        decide
      have hadd0 : (workPtr + BitVec.ofNat 64 offV + 0 : BitVec 64) =
          workPtr + BitVec.ofNat 64 offV :=
        BitVec.add_zero _
      rw [hmul0, hadd0]
      refine ⟨(store_cell64 (workPtr + BitVec.ofNat 64 offW) hm2_c).1, ?_⟩
      c0_hstraight
      have hmul1 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) * 8 : BitVec 64) = 8#64 := by
        decide
      rw [hmul1]
      have hm3 := (store_cell64 (workPtr + BitVec.ofNat 64 offW) hm2_c).2
      rw [sep_left_comm (cell64 (workPtr + BitVec.ofNat 64 offV) _)] at hm3
      refine ⟨(store_cell64 (BitVec.ofNat 64 wb) hm3).1, ?_⟩
      c0_hstraight
      have hmul2 : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 2) * 8 : BitVec 64) = 16#64 := by
        decide
      rw [hmul2]
      have hm4 := (store_cell64 (BitVec.ofNat 64 wb) hm3).2
      rw [sep_left_comm (cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) _)
          (cell64 (workPtr + BitVec.ofNat 64 offV) _),
        sep_left_comm (cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) _)
          (cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) _),
        sep_left_comm (cell64 (workPtr + BitVec.ofNat 64 offV) _)
          (cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) _)] at hm4
      refine ⟨(store_cell64 (BitVec.ofNat 64 wb) hm4).1, ?_⟩
      have hm5 := (store_cell64 (BitVec.ofNat 64 wb) hm4).2
      rw [sep_left_comm (cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) _)
          (cell64 (workPtr + BitVec.ofNat 64 offV) _),
        sep_left_comm (cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) _)
          (cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) _),
        ← sep_assoc (cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) _)
          (cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) _),
        ← sep_assoc (cell64 (workPtr + BitVec.ofNat 64 offV) _),
        ← sep_assoc (cell64 (workPtr + BitVec.ofNat 64 offV) _)
          (cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) _)
          (cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) _),
        ← sep_assoc (cell64 (workPtr + BitVec.ofNat 64 offV) _
          ⋆ cell64 (workPtr + BitVec.ofNat 64 offV + 8#64) _
          ⋆ cell64 (workPtr + BitVec.ofNat 64 offV + 16#64) _)
          (bytes (workPtr + BitVec.ofNat 64 offW) (List.replicate 16384 0)),
        ← sep_assoc _ _ (bytes (workPtr + BitVec.ofNat 64 (offV + 24)) _),
        ← sep_assoc _ _ (bytes (workPtr + BitVec.ofNat 64 (offW + 16384)) _),
        ← sep_assoc _ (bytes inPtr cnfBytes) (bytes workPtr (wAfterHdr.take offW))] at hm5
      have hm_end := (hm_post_eq _ hm5).symm
      have hadd_sub_w : workPtr + BitVec.ofNat 64 offW - workPtr = BitVec.ofNat 64 offW := by
        have hge_w : workPtr ≤ workPtr + BitVec.ofNat 64 offW := by
          rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact Nat.le_add_right _ _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le hge_w, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
      rw [hadd_sub_w]
      exact hm_end ▸ hJs4 (BitVec.ofNat 64 offW, workPtr + BitVec.ofNat 64 offV, ())
        mPost ⟨rfl, rfl⟩
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨_, _, _, hrun, hok⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hwp
  have hret_eq : detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
      ((cnfBytes.At inPtr).union (wInit.At workPtr)) =
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 offW,
          fuel, workPtr + BitVec.ofNat 64 offV, ()) mPost := by
    rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl
  refine ⟨d', wPost, hmv_b, hnc_b, hdmv, hdnc, hdval, hwPost_l, ?_, ?_,
    fun _ => ⟨hpost_z, by simpa only [← hwb_toInt] using hpost_vm⟩, hret_eq⟩
  · intro off hoff hor
    rcases hor with hlt | ⟨hge2336, hor'⟩
    · dsimp only [wPost, wZ, wAfterHdr]
      rw [spliceBytes_get?_lt (by rw [hwZ_l]; omega) (by omega),
        spliceBytes_get?_lt (by rw [hwah_len]; omega) (by omega),
        spliceBytes_get?_lt (by omega) hlt]
    · rcases hor' with hc_f | ⟨hnoW, hnoV⟩
      · exact Bool.noConfusion hc_f
      · dsimp only [wPost, wZ, wAfterHdr]
        have hgeV_or : offV + 24 ≤ off ∨ off < offV := by omega
        have hgeW_or : offW + 16384 ≤ off ∨ off < offW := by omega
        rcases hgeV_or with hgeV | hltV
        · rw [spliceBytes_get?_ge (by rw [hvmB_l, hwZ_l]; omega) (by rw [hvmB_l]; exact hgeV),
            spliceBytes_get?_ge (by rw [List.length_replicate, hwah_len]; omega)
              (by rw [List.length_replicate]; omega),
            spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; omega)
              (by rw [KissatDimacs.toBytes_length]; exact hge2336)]
        · rw [spliceBytes_get?_lt (by rw [hwZ_l]; omega) hltV]
          rcases hgeW_or with hgeW | hltW
          · rw [spliceBytes_get?_ge (by rw [List.length_replicate, hwah_len]; omega)
                (by rw [List.length_replicate]; exact hgeW),
              spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; omega)
                (by rw [KissatDimacs.toBytes_length]; exact hge2336)]
          · rw [spliceBytes_get?_lt (by rw [hwah_len]; omega) hltW,
              spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; omega)
                (by rw [KissatDimacs.toBytes_length]; exact hge2336)]
  · intro off hlo hhi
    dsimp only [wPost, wZ, wAfterHdr]
    rw [spliceBytes_get?_lt (by rw [hwZ_l]; omega) (by omega),
      spliceBytes_get?_lt (by rw [hwah_len]; omega) (by omega),
      spliceBytes_get?_mid (by omega) hlo (by rw [KissatDimacs.toBytes_length]; exact hhi)]

theorem vibesat_solve_bytes_step_parseHeader_some {wm : WModule} {topoMod : Module}
    {wf : WFunc} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (hops_g : topoMod.opsDet = true)
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit.length)
    (h1m : 1048576 ≤ wInit.length) (hfl0 : fuel ≠ 0#64)
    {mv nc : Nat} {rest : List UInt8}
    (hph : Ref.parseHeader cnfBytes = some (mv, nc, rest)) :
    let carve := vibesatCarveCondBool cnfBytes wInit.length
    let ka := if carve then vibesatWasmMemOff wInit.length else wInit.length
    let vmCtx := if carve then workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wInit.length) else 0#64
    let m₁ := (cnfBytes.At inPtr).union (wInit.At workPtr)
    ∃ (d' : KissatDimacs) (wPost : List UInt8),
      mv < dimacsBound ∧ nc < dimacsBound ∧
      d'.mv = BitVec.ofNat 64 mv ∧ d'.nc = BitVec.ofNat 64 nc ∧ d'.val = BitVec.ofNat 64 nc ∧
      wPost.length = wInit.length ∧
      (∀ off, off < wInit.length → off < 2304 ∨
        (2336 ≤ off ∧ (carve = false ∨
          (¬(vibesatWasmMemOff wInit.length ≤ off ∧ off < vibesatWasmMemOff wInit.length + 16384) ∧
           ¬(vibesatVmBaseOff wInit.length ≤ off ∧ off < vibesatVmBaseOff wInit.length + 24)))) →
        wPost[off]? = wInit[off]?) ∧
      (∀ off, 2304 ≤ off → off < 2336 → wPost[off]? = d'.toBytes[off - 2304]?) ∧
      (carve = true →
        (wPost.drop (vibesatWasmMemOff wInit.length)).take 16384 = List.replicate 16384 0 ∧
        (wPost.drop (vibesatVmBaseOff wInit.length)).take 24 =
          Int.toBytes 8 (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length)).toInt ++
          Int.toBytes 8 (vibesatWasmBytes wInit.length) ++
          Int.toBytes 8 (vibesatWasmBytes wInit.length)) ∧
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        m₁ =
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vmCtx, ())
        ((cnfBytes.At inPtr).union (wPost.At workPtr)) := by
  intro carve ka vmCtx m₁
  have hw_len := hbuf.work_fit
  have hvm_b := vibesatVmBaseOff_bounds h1m
  have hwb_b := vibesatWasmBytes_bounds wInit.length
  have hg := vibesatCarveGeom_of_ge h1m
  have hw3456 : 3456 ≤ wInit.length := by omega
  let wPre := wInit.take 2304
  let wD := (wInit.drop 2304).take 32
  let wPost2336 := wInit.drop 2336
  have hpre_l : wPre.length = 2304 := List.length_take_of_le (by omega)
  have hwd_l : wD.length = 32 := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hpo_l : wPost2336.length = wInit.length - 2336 := List.length_drop
  have hw_app : wPre ++ wD ++ wPost2336 = wInit := by
    have h1 := List.take_append_drop 2304 wInit
    have h2 := List.take_append_drop 32 (wInit.drop 2304)
    rw [List.drop_drop] at h2
    dsimp only [wPre, wD, wPost2336]
    rw [List.append_assoc, h2, h1]
  have hdj_cw : (cnfBytes.At inPtr).inter (wInit.At workPtr) = ∅ :=
    bytes_At_inter_empty hbuf.in_fit hbuf.work_fit hdj
  have hm_sep : (bytes inPtr cnfBytes ⋆ bytes workPtr wInit) m₁ :=
    sep_iff.mpr ⟨_, _, rfl, hdj_cw, rfl, rfl⟩
  have hm_split : (bytes inPtr cnfBytes ⋆ bytes workPtr wPre ⋆ bytes (workPtr + 2304#64) wD ⋆
      bytes (workPtr + 2336#64) wPost2336) m₁ := by
    rw [← hw_app] at hm_sep
    rw [bytes_append_sep_bnd (by rw [List.length_append, hpre_l, hwd_l])
        (by simp only [List.length_append, hpre_l, hwd_l, hpo_l]; omega),
      bytes_append_sep_bnd hpre_l (by omega)] at hm_sep
    simpa only [show BitVec.ofNat 64 2304 = 2304#64 from rfl,
      show BitVec.ofNat 64 (2304 + 32) = 2336#64 from rfl, sep_assoc] using hm_sep
  obtain ⟨d0, hd0_eq⟩ := KissatDimacs.of_region (⟨wD, hwd_l, rfl⟩ : region (workPtr + 2304#64) 32 _)
  have hd0_eq' : Eq (d0.At (workPtr + 2304#64)) = bytes (workPtr + 2304#64) wD := by
    change Eq (d0.toBytes.At (workPtr + 2304#64)) = Eq (wD.At (workPtr + 2304#64)); rw [hd0_eq]
  have hwp_ph : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
      (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m₁
      (fun r m' => r = (true, ()) ∧ ∃ (j : Nat), mv < dimacsBound ∧ nc < dimacsBound ∧
        j ≤ cnfBytes.length ∧
        (bytes inPtr cnfBytes ⋆
          Eq ({ d0 with mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc,
                        cur := inPtr + BitVec.ofNat 64 j,
                        val := BitVec.ofNat 64 nc }.At (workPtr + 2304#64)) ⋆
          bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336) m')
      (fun _ _ _ _ => False) := by
    refine fullEnv_has_parse_header _ _ _ _
      ⟨d0, cnfBytes, bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336,
        rfl, hbuf.in_fit, by rw [hd0_eq']; framecalc using hm_split, ?_⟩
    rw [hph]
    exact fun j m' hmv hnc hj _ hm' => ⟨rfl, j, hmv, hnc, hj, by framecalc using hm'⟩
  obtain ⟨⟨hph_fst, j, hmv_b, hnc_b, _, hm_ph⟩, f_ph, hrun_ph⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_parseHeader hwp_ph
  let d' : KissatDimacs :=
    { d0 with mv := BitVec.ofNat 64 mv, nc := BitVec.ofNat 64 nc,
              cur := inPtr + BitVec.ofNat 64 j, val := BitVec.ofNat 64 nc }
  let m_ph := (detOutcome kissatModule Src.Dimacs.fns[5]
    (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m₁).2
  rw [hph_fst] at hrun_ph
  change interpFn kissatModule f_ph Src.Dimacs.fns[5]
    (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr + 2304#64, ()) m₁ =
    .ok (true, ()) m_ph at hrun_ph
  change (bytes inPtr cnfBytes ⋆ Eq (d'.At (workPtr + 2304#64)) ⋆
    bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336) m_ph at hm_ph
  have hph_v := interpFn_kissat40_to_vibesat hnd (by unfold kissat40Fns; simp [List.getElem_mem])
    hrun_ph
  let wAfterHdr := spliceBytes wInit 2304 d'.toBytes
  have hwah_len : wAfterHdr.length = wInit.length :=
    spliceBytes_length (by rw [KissatDimacs.toBytes_length]; omega)
  have hm_ph_eq : m_ph = (cnfBytes.At inPtr).union (wAfterHdr.At workPtr) := by
    have hsp : bytes workPtr wAfterHdr = (bytes workPtr wPre ⋆
        Eq (d'.At (workPtr + 2304#64)) ⋆ bytes (workPtr + 2336#64) wPost2336) := by
      dsimp only [wAfterHdr]
      rw [spliceBytes_sep hbuf.work_fit (by rw [KissatDimacs.toBytes_length]; omega),
        KissatDimacs.toBytes_length]
      rfl
    have hm_a : (bytes inPtr cnfBytes ⋆ bytes workPtr wAfterHdr) m_ph := by
      rw [hsp]; framecalc using hm_ph
    rcases sep_iff.mp hm_a with ⟨_, _, hu, _, rfl, rfl⟩
    exact hu.symm
  have hdim_b : dimacsBound ≤ 10 ^ 9 := by unfold dimacsBound; decide
  have hfb_lt : Kissat.Spec.Internal.fullFixedBytes mv < 2 ^ 64 := by
    unfold Kissat.Spec.Internal.fullFixedBytes Kissat.Spec.Internal.valsBytes
      Kissat.Spec.Internal.markBytes Kissat.Spec.Internal.u32FullBytes
      Kissat.Spec.Internal.fullMinDepthOf
    split <;> omega
  have hwp_fb : fullEnv "kissat_fixed_bytes" [i64] [i64] (BitVec.ofNat 64 mv, ()) m_ph
      (fun r m' => r = (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) ∧ m' = m_ph)
      (fun _ _ _ _ => False) := by
    refine fullEnv_has_fixed_bytes _ _ _ _ ⟨by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl⟩
  obtain ⟨⟨hr_fb, hm_fb⟩, f_fb, hrun_fb⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_fixedBytes hwp_fb
  rw [hr_fb, hm_fb] at hrun_fb
  have hfb_v := interpFn_kissat40_to_vibesat hnd (by unfold kissat40Fns; simp [List.getElem_mem])
    hrun_fb
  have hModOk := runEnv_vibesat_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    hnd hops_g
  have hld_mv : loadVal m_ph i64 (workPtr + 2304#64) = some (BitVec.ofNat 64 mv) := by
    have hcell : ∃ F : Mem 64 → Prop, (cell64 (workPtr + 2304#64) d'.mv ⋆ F) m_ph := by
      have hm_d : (Eq (d'.At (workPtr + 2304#64)) ⋆
          (bytes inPtr cnfBytes ⋆ bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336))
          m_ph := by framecalc using hm_ph
      rw [dimacs_At_cells d' (workPtr + 2304#64)] at hm_d
      exact ⟨_, by framecalc using hm_d⟩
    obtain ⟨_, hF⟩ := hcell
    exact loadVal_cell64 hF
  have hld_nc : loadVal m_ph i64 (workPtr + 2304#64 + 8#64) = some (BitVec.ofNat 64 nc) := by
    have hcell : ∃ F : Mem 64 → Prop, (cell64 (workPtr + 2304#64 + 8#64) d'.nc ⋆ F) m_ph := by
      have hm_d : (Eq (d'.At (workPtr + 2304#64)) ⋆
          (bytes inPtr cnfBytes ⋆ bytes workPtr wPre ⋆ bytes (workPtr + 2336#64) wPost2336))
          m_ph := by framecalc using hm_ph
      rw [dimacs_At_cells d' (workPtr + 2304#64)] at hm_d
      exact ⟨_, by framecalc using hm_d⟩
    obtain ⟨_, hF⟩ := hcell
    exact loadVal_cell64 hF
  have hba_sub :
      ((workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) - workPtr) - 2304) =
      BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304) := by
    have hadd_sub :
        workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) - workPtr =
        BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) := by
      have hge_w : workPtr ≤ workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) := by
        rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact Nat.le_add_right _ _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hge_w, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
    rw [hadd_sub]
    apply BitVec.eq_of_toNat_eq
    have h2304 : (2304 : BitVec 64).toNat = 2304 := by decide
    have hvw : (BitVec.ofNat 64 (vibesatWasmMemOff wInit.length)).toNat =
        vibesatWasmMemOff wInit.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hle2304 : (2304 : BitVec 64) ≤ BitVec.ofNat 64 (vibesatWasmMemOff wInit.length) := by
      rw [BitVec.le_def, hvw, h2304]; omega
    rw [BitVec.toNat_sub_of_le hle2304, hvw, h2304,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hba_nat : (BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304)).toNat =
      vibesatWasmMemOff wInit.length - 2304 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfb_nat : (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv)).toNat =
      Kissat.Spec.Internal.fullFixedBytes mv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcl_nat : (BitVec.ofNat 64 nc * 40#64 + 136#64).toNat = nc * 40 + 136 := by
    have hnc_lt : nc < 2 ^ 64 := by omega
    have hnc40_lt : nc * 40 < 2 ^ 64 := by omega
    have hnc136_lt : nc * 40 + 136 < 2 ^ 64 := by omega
    have hnc_nat : (BitVec.ofNat 64 nc).toNat = nc := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc_lt]
    have h40 : (40#64 : BitVec 64).toNat = 40 := by decide
    have h136 : (136#64 : BitVec 64).toNat = 136 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_mul, hnc_nat, h40, h136,
      Nat.mod_eq_of_lt hnc40_lt, Nat.mod_eq_of_lt hnc136_lt]
  have hsh_c := vibesatCarveShape_of_condBool (cnfBytes := cnfBytes) hw3456
  cases hcarve : carve
  · have hm_inv : WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes wInit.length ⋆ emp) hm) m_ph := by
      simp only [WasmMemInv, Bool.false_eq_true, ↓reduceIte, sep_emp, Solver.solveBytesMem]
      exact sep_iff.mpr ⟨_, _, hm_ph_eq.symm,
        bytes_At_inter_empty hbuf.in_fit (hwah_len ▸ hbuf.work_fit) (hwah_len ▸ hdj),
        rfl, ⟨wAfterHdr, hwah_len, rfl⟩⟩
    obtain ⟨⟨f_w, hrun_w⟩, _⟩ := vibesat_wasm_run_of_inv hv haux hsub hacyc hext hexits hwf hnm hmem
      hty hfEntry hnd hops_g hbuf (hcarve ▸ hsh_c) (carve := false) (fuel := fuel) hm_inv
    let resW : Tup Val [i64] × Mem 64 :=
      detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length,
          fuel, 0#64, ()) m_ph
    have hfail_cond :
        ¬(Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wInit.length - 2304 ∧
          nc * 40 + 136 ≤ (vibesatWasmMemOff wInit.length - 2304) -
            Kissat.Spec.Internal.fullFixedBytes mv) := by
      intro ⟨h1, h2⟩
      have hct : vibesatCarveCondBool cnfBytes wInit.length = true := by
        unfold vibesatCarveCondBool; rw [hph]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1m, h1, h2⟩
      change carve = true at hct; rw [hcarve] at hct; cases hct
    have hwp : Func.wp (Env.ofModule (vibesatLinkedMod topoMod) (runEnv (vibesatLinkedMod topoMod)))
        vibesat_solve_bytes_body
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length,
          fuel, ()) m₁
        (fun r m' => r = resW.1 ∧ m' = resW.2) (fun _ _ _ _ => False) := by
      refine vibesat_solve_bytes_step_ge1m_prelude
        (fun xs m' => xs = (BitVec.ofNat 64 wInit.length, 0#64, ()) ∧ m' = m_ph)
        hbuf h1m hfl0 rfl ?_ ?_
      · intro _ _ ⟨hxs, hm'⟩
        cases hxs; cases hm'
        have hrun_w' : interpFn (vibesatLinkedMod topoMod) f_w fnVibesatSolveBytesWasm
            (vals (.var inPtr, .var (BitVec.ofNat 64 cnfBytes.length), .var workPtr,
              .var (BitVec.ofNat 64 wInit.length), .var fuel, .var 0#64, ())) m_ph =
            .ok resW.1 resW.2 := hrun_w
        refine ⟨_, _, runEnv_vibesat_call_intro (P := fun (r : Tup Val [i64]) m'' =>
            r = resW.1 ∧ m'' = resW.2)
            hModOk.nodup (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hrun_w' ⟨rfl, rfl⟩,
          ?_, fun _ _ _ _ h => h⟩
        rintro r m'' ⟨hr, hm''⟩; cases hr; cases hm''; c0_hstraight; exact ⟨rfl, rfl⟩
      · intro Js3 hJs3
        have hph_v' : interpFn (vibesatLinkedMod topoMod) f_ph Src.Dimacs.fns[5]
            (vals (.var inPtr, .var (inPtr + BitVec.ofNat 64 cnfBytes.length),
              .var (workPtr + 2304), ())) m₁ = .ok (true, ()) m_ph := hph_v
        refine ⟨_, _, runEnv_vibesat_call_intro
            (P := fun r m'' => r = (true, ()) ∧ m'' = m_ph)
            hModOk.nodup (fnMem_parseHeader_v (topoMod := topoMod)) hph_v' ⟨rfl, rfl⟩,
          ?_, fun _ _ _ _ h => h⟩
        rintro _ _ ⟨hr, hm''⟩; cases hr; cases hm''
        c0_hstraight
        refine wp_jnz_true rfl ?_
        refine ⟨BitVec.ofNat 64 mv, hld_mv, ?_⟩
        c0_hstraight
        refine ⟨BitVec.ofNat 64 nc, hld_nc, ?_⟩
        c0_hstraight
        refine ⟨_, _, runEnv_vibesat_call_intro
            (P := fun r m'' =>
              r = (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv), ()) ∧ m'' = m_ph)
            hModOk.nodup fnMem_fixedBytes_bnd hfb_v ⟨rfl, rfl⟩,
          ?_, fun _ _ _ _ h => h⟩
        rintro _ _ ⟨hr, hm''⟩; cases hr; cases hm''
        c0_hstraight
        rw [hba_sub]
        refine wp_join_group
          (fun xs m' => xs = (BitVec.ofNat 64 wInit.length, 0#64, ()) ∧ m' = m_ph)
          (fun _ xs m' hp => by c0_hstraight; exact hJs3 xs m' hp) fun Js4 hJs4 => ?_
        c0_hstraight
        by_cases hf0 :
            Kissat.Spec.Internal.fullFixedBytes mv ≤ vibesatWasmMemOff wInit.length - 2304
        · have hule1 : BitVec.ule (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv))
              (BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304)) = true := by
            rw [BitVec.ule_iff_le, BitVec.le_def, hfb_nat, hba_nat]; exact hf0
          refine wp_jnz_true (by simp only [Arg.val]; exact hule1) ?_
          c0_hstraight
          have hle_sub : BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv) ≤
              BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304) := by
            rw [BitVec.le_def, hfb_nat, hba_nat]; exact hf0
          have hule2 : BitVec.ule (BitVec.ofNat 64 nc * 40#64 + 136#64)
              (BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304) -
                BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv)) = false := by
            unfold BitVec.ule; rw [decide_eq_false_iff_not,
              BitVec.toNat_sub_of_le hle_sub, hba_nat, hfb_nat, hcl_nat]
            intro h2; exact hfail_cond ⟨hf0, h2⟩
          refine wp_jnz_false (by simp only [Arg.val]; exact hule2) ?_
          c0_hstraight
          exact hJs4 (BitVec.ofNat 64 wInit.length, 0#64, ()) m_ph ⟨rfl, rfl⟩
        · have hule1 : BitVec.ule (BitVec.ofNat 64 (Kissat.Spec.Internal.fullFixedBytes mv))
              (BitVec.ofNat 64 (vibesatWasmMemOff wInit.length - 2304)) = false := by
            unfold BitVec.ule; rw [decide_eq_false_iff_not, hfb_nat, hba_nat]
            exact hf0
          refine wp_jnz_false (by simp only [Arg.val]; exact hule1) ?_
          c0_hstraight
          exact hJs4 (BitVec.ofNat 64 wInit.length, 0#64, ()) m_ph ⟨rfl, rfl⟩
    haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
      ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
    obtain ⟨_, _, _, hrun, hok⟩ :=
      interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hwp
    have hret_eq : detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length, fuel, ())
        m₁ =
        detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit.length,
            fuel, 0#64, ()) m_ph := by
      rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl
    refine ⟨d', wAfterHdr, hmv_b, hnc_b, rfl, rfl, rfl, hwah_len, ?_, ?_,
      fun h => Bool.noConfusion h, ?_⟩
    · intro off hoff hor
      have hge2336 : 2336 ≤ off ∨ off < 2304 := by
        rcases hor with hlt | ⟨hge, _⟩
        · exact .inr hlt
        · exact .inl hge
      rcases hge2336 with hge | hlt
      · exact spliceBytes_get?_ge (by rw [KissatDimacs.toBytes_length]; omega)
          (by rw [KissatDimacs.toBytes_length]; exact hge)
      · exact spliceBytes_get?_lt (by omega) hlt
    · intro off hlo hhi
      rw [spliceBytes_get?_mid (by omega) hlo (by rw [KissatDimacs.toBytes_length]; exact hhi)]
    · simpa [carve, ka, vmCtx, hcarve, hm_ph_eq] using hret_eq
  · have hc_res := vibesat_solve_bytes_step_parseHeader_some_carve hv haux hsub hacyc hext hexits
      hwf hnm hmem hty hfEntry hnd hops_g hbuf hdj h1m hfl0 hph hcarve hmv_b hnc_b rfl rfl rfl
      hm_ph_eq hph_v hModOk hld_mv hld_nc hba_sub hba_nat hfb_nat hcl_nat hsh_c
    simpa only [carve, ka, vmCtx, m₁, hcarve, ↓reduceIte] using hc_res

end

end LeanQbe.T.Examples.Vibesat.DetReloc
