/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgGcdBallWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRatPolyWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Helper Combinators & Row Sub-Loop WPs for `vsf_interp` & `vsf_ucontent`
  (`BRep/Proofs/VKernelAlgBivVsfCoreHelpers.lean`)

Split from `VKernelAlgBivVsfCoreWp.lean` to keep every module well below the 2,500 LOC ceiling.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared AST Abbrevs, Arithmetic, Memory, & Call-Check WP Combinators -/

public abbrev eCAdd {rs : List Ty} (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.add i64) a b) fun p => k p.fst

public abbrev eCIdx32 {rs : List Ty} (base idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.mul i64) idx (Arg.imm 32)) fun p1 => eCAdd base (Arg.var p1.fst) k

public abbrev eCChkRc {hc : Ty.bool = Ty.bool} (rc : Val i64)
    (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc) (Arg.imm 1)) fun c =>
  Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc, ())) kOk

public abbrev eCTrimRow {hc1 hc2 : Ty.bool = Ty.bool} (hPtr jBv hMaxUBv : Val i64)
    (kAfter : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun prl =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => kAfter prl) Blocks.nil)
        (fun Jt =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc1) (Arg.var prl.fst) (Arg.imm 0))
            fun c1 => Expr.jnz (Arg.var c1.fst)
            (Expr.load i64 (Arg.var hPtr) fun hc =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm =>
             eCAdd (Arg.var jm.fst) (Arg.var prl.fst) fun s1 =>
             Expr.let_ (op2 (OpCode.sub i64) (Arg.var s1) (Arg.imm 1)) fun idx =>
             eCIdx32 (Arg.var hc) (Arg.var idx.fst) fun pEl =>
             eCAdd (Arg.var pEl) (Arg.imm 8) fun p8 =>
             Expr.load i64 (Arg.var p8) fun ldL =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var ldL) (Arg.imm 0))
               fun c2 => Expr.jnz (Arg.var c2.fst)
               (Expr.let_ (op2 (OpCode.sub i64) (Arg.var prl.fst) (Arg.imm 1)) fun r1 =>
                Expr.jump Js.fst (Arg.var r1.fst, ()))
               (Expr.jump Jt.fst ()))
            (Expr.jump Jt.fst ()))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.var hMaxUBv, ()))

public abbrev eCCopyRowToPv {hc : Ty.bool = Ty.bool} (hPtr pvPtr jBv rlBv : Val i64)
    (kAfter : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun pk =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var pk.fst) (Arg.var rlBv))
        fun ck => Expr.jnz (Arg.var ck.fst)
        (Expr.load i64 (Arg.var pvPtr) fun pvc =>
         eCIdx32 (Arg.var pvc) (Arg.var pk.fst) fun pDst =>
         Expr.load i64 (Arg.var hPtr) fun hc =>
         Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm =>
         eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
         eCIdx32 (Arg.var hc) (Arg.var idx) fun pSrc =>
         Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
           (Arg.var pDst, Arg.var pSrc, ()) fun _ =>
         eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 => Expr.jump Js.fst (Arg.var k1, ()))
        (eCAdd (Arg.var pvPtr) (Arg.imm 8) fun p8 =>
         Expr.store (t := i64) (Arg.var rlBv) (Arg.var p8) (kAfter pk))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

public abbrev eCCopySfvToUc {hc : Ty.bool = Ty.bool} (ucPtr sfvPtr : Val i64)
    (kAfter : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun pk =>
      eCAdd (Arg.var sfvPtr) (Arg.imm 8) fun p8 =>
      Expr.load i64 (Arg.var p8) fun sLen =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var pk.fst) (Arg.var sLen))
        fun ck => Expr.jnz (Arg.var ck.fst)
        (Expr.load i64 (Arg.var ucPtr) fun ucc =>
         eCIdx32 (Arg.var ucc) (Arg.var pk.fst) fun pDst =>
         Expr.load i64 (Arg.var sfvPtr) fun sfvc =>
         eCIdx32 (Arg.var sfvc) (Arg.var pk.fst) fun pSrc =>
         Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
           (Arg.var pDst, Arg.var pSrc, ()) fun _ =>
         eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 => Expr.jump Js.fst (Arg.var k1, ()))
        (eCAdd (Arg.var sfvPtr) (Arg.imm 8) fun ps8 =>
         Expr.load i64 (Arg.var ps8) fun sLen2 =>
         eCAdd (Arg.var ucPtr) (Arg.imm 8) fun pu8 =>
         Expr.store (t := i64) (Arg.var sLen2) (Arg.var pu8) (kAfter pk))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

public abbrev eCFillRowOut {hc1 hc2 : Ty.bool = Ty.bool} (outPtr sfvPtr jBv z0Bv : Val i64)
    (kExit : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun pk =>
      eCAdd (Arg.var outPtr) (Arg.imm 24) fun po24 =>
      Expr.load i64 (Arg.var po24) fun oSu =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pk.fst) (Arg.var oSu))
        fun ck => Expr.jnz (Arg.var ck.fst)
        (Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
            Expr.jump Js.fst (Arg.var k1, ())) Blocks.nil)
          (fun Jif =>
            eCAdd (Arg.var sfvPtr) (Arg.imm 8) fun p8 =>
            Expr.load i64 (Arg.var p8) fun sLen =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc2) (Arg.var pk.fst)
              (Arg.var sLen)) fun clt => Expr.jnz (Arg.var clt.fst)
              (Expr.load i64 (Arg.var outPtr) fun oc =>
               eCAdd (Arg.var outPtr) (Arg.imm 24) fun osu1 =>
               Expr.load i64 (Arg.var osu1) fun ldSu =>
               Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var ldSu)) fun jm =>
               eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
               eCIdx32 (Arg.var oc) (Arg.var idx) fun pDst =>
               Expr.load i64 (Arg.var sfvPtr) fun sc =>
               eCIdx32 (Arg.var sc) (Arg.var pk.fst) fun pSrc =>
               Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                 (Arg.var pDst, Arg.var pSrc, ()) fun _ => Expr.jump Jif.fst ())
              (Expr.load i64 (Arg.var outPtr) fun oc0 =>
               eCAdd (Arg.var outPtr) (Arg.imm 24) fun os0 =>
               Expr.load i64 (Arg.var os0) fun su0 =>
               Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su0)) fun jm0 =>
               eCAdd (Arg.var jm0.fst) (Arg.var pk.fst) fun idx0 =>
               eCIdx32 (Arg.var oc0) (Arg.var idx0) fun pd0 =>
               Expr.store (t := i64) (Arg.var z0Bv) (Arg.var pd0)
                 (Expr.load i64 (Arg.var outPtr) fun oc1 =>
                  eCAdd (Arg.var outPtr) (Arg.imm 24) fun os1 =>
                  Expr.load i64 (Arg.var os1) fun su1 =>
                  Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su1)) fun jm1 =>
                  eCAdd (Arg.var jm1.fst) (Arg.var pk.fst) fun idx1 =>
                  eCIdx32 (Arg.var oc1) (Arg.var idx1) fun pd1 =>
                  eCAdd (Arg.var pd1) (Arg.imm 8) fun pd18 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var pd18)
                    (Expr.load i64 (Arg.var outPtr) fun oc2 =>
                     eCAdd (Arg.var outPtr) (Arg.imm 24) fun os2 =>
                     Expr.load i64 (Arg.var os2) fun su2 =>
                     Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su2)) fun jm2 =>
                     eCAdd (Arg.var jm2.fst) (Arg.var pk.fst) fun idx2 =>
                     eCIdx32 (Arg.var oc2) (Arg.var idx2) fun pd2 =>
                     eCAdd (Arg.var pd2) (Arg.imm 16) fun pd216 =>
                     Expr.store (t := i64) (Arg.imm 0) (Arg.var pd216)
                       (Expr.load i64 (Arg.var outPtr) fun oc3 =>
                        eCAdd (Arg.var outPtr) (Arg.imm 24) fun os3 =>
                        Expr.load i64 (Arg.var os3) fun su3 =>
                        Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su3)) fun jm3 =>
                        eCAdd (Arg.var jm3.fst) (Arg.var pk.fst) fun idx3 =>
                        eCIdx32 (Arg.var oc3) (Arg.var idx3) fun pd3 =>
                        eCAdd (Arg.var pd3) (Arg.imm 24) fun pd324 =>
                        Expr.store (t := i64) (Arg.imm 0) (Arg.var pd324)
                          (Expr.jump Jif.fst ())))))))
        kExit) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

public theorem vk_vc_zero_in_arena {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hLe : off ≤ st.len) : VkAlgNumInArena st ⟨off, 0, 0, 0⟩ :=
  ⟨by omega, vkAlgNumWf_mk (by have := hWf.1; have := hWf.2.2.1; omega)
    (by omega) (Nat.zero_le _) (fun _ => rfl) (fun _ h => by omega) (fun h => by omega)⟩

public theorem vk_vc_scr_nums {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 scrPtr = some numsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hN, _⟩; exact hN

public theorem vk_vc_scr_polys {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 16#64) = some polysPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hP, _⟩; exact hP

public theorem vk_vc_scr_bivs {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 32#64) = some bivsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB, _⟩; exact hB

public theorem vk_vc_pair_split {base : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots base (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * a)) (4 * b) ⋆ F) m := by
  have h := vkAlgWordSlots_split_sep (n := 4 * (a + b)) (4 * a) (by omega) hm
  rw [show 8 * (4 * a) = 32 * a by omega, show 4 * (a + b) - 4 * a = 4 * b by omega] at h
  exact fperm% h

public theorem vk_vc_pair_join {base : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * a)) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots base (4 * (a + b)) ⋆ F) m := by
  apply vkAlgWordSlots_join_sep (n := 4 * (a + b)) (4 * a) (by omega)
  rw [show 8 * (4 * a) = 32 * a by omega, show 4 * (a + b) - 4 * a = 4 * b by omega]
  exact hm

public theorem vk_vc_pair_split_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m := by
  have h := vk_vc_pair_split (a := a) (b := b) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 32 * a = 32 * (off + a) by omega] at h; exact h

public theorem vk_vc_pair_join_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m := by
  apply vk_vc_pair_join (a := a) (b := b)
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 32 * a = 32 * (off + a) by omega]; exact hm

public theorem vk_vc_p16_split {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ F) m := by
  have h := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4) hm
  rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide] at h
  exact h

public theorem vk_vc_p12_join {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m := by
  have h := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4) (by
    rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]; exact hm)
  rw [show 12 + 4 = 16 by decide] at h; exact h

public theorem vk_vc_poly1_freeze {p cPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ F) m) :
    ∃ (mP : Mem 64) (pad : Nat),
      VkAlgPoly1BufAt p cPtr cap st cs mP ∧
      (∀ n ∈ cs, VkAlgNumInArena st n) ∧
      (∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
      VkAlgPoly1RoAt p ⟨cs, cap, pad⟩ mP ∧
      (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hEmp : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ emp) mP := by rwa [sep_emp]
  obtain ⟨pad, hRo⟩ := vkAlgPoly1BufAt_to_ro hEmp
  exact ⟨mP, pad, hP, hP.2.2.1, hP.2.2.2.1, hRo, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

public theorem vk_vc_poly2_grid_freeze {p cPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufGridAt p cPtr su st lu lv grid ⋆ F) m) :
    ∃ mP : Mem 64,
      VkAlgPoly2BufGridAt p cPtr su st lu lv grid mP ∧
      VkAlgPoly2GridInArena st lu lv su grid ∧
      VkAlgPoly2RoAt p lu lv su grid mP ∧
      (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hEmp : (VkAlgPoly2BufGridAt p cPtr su st lu lv grid ⋆ emp) mP := by rwa [sep_emp]
  obtain ⟨hIn, _, _, _, _, hRo⟩ := vkAlgPoly2BufGridAt_to_ro hEmp
  exact ⟨mP, hP, hIn, hRo, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

public theorem vk_vc_row_eq_range {hMaxU su : Nat} {f : Nat → Int} (hle : hMaxU ≤ su)
    (hZero : ∀ kk, hMaxU ≤ kk → kk < su → f kk = 0) :
    vkAlgPoly1Eq ((List.range hMaxU).map f) ((List.range su).map f) := by
  rw [vkAlgPoly1Eq_iff_getD]; intro i
  by_cases hi1 : i < hMaxU
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi1]), Option.getD_some,
      List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    by_cases hi2 : i < su
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi2]), Option.getD_some,
        List.getElem_map, List.getElem_range, hZero i (by omega) hi2]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]

public theorem vk_vc_mul_congr_left {p1 p2 q : List Int} (h : vkAlgPoly1Eq p1 p2) :
    vkAlgPoly1Eq (vkAlgPoly1Mul p1 q) (vkAlgPoly1Mul p2 q) := by
  rw [vkAlgPoly1Eq_iff_evalReal]; intro x
  rw [vkAlgEvalPoly1Real_mul, vkAlgEvalPoly1Real_mul, vkAlgPoly1Eq_evalReal h x]

public theorem vk_vc_gcd_ne_nil {a b g : List Int} (hGcd : vkAlgPoly1IsGcdQ a b g)
    (ha : vkAlgPoly1Norm a ≠ []) : g ≠ [] := by
  intro h0; subst h0
  obtain ⟨c, q, hc, heq⟩ := hGcd.1
  apply ha
  apply vkAlgPoly1Norm_eq_nil_of_evalReal_zero; intro x
  have hx := vkAlgPoly1Eq_evalReal heq x
  rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul] at hx
  simp only [vkAlgEvalPoly1Real, CReal.mul_zero] at hx
  exact (CReal.mul_eq_zero_iff.mp hx).resolve_left (vkAlg_ofInt_ne_zero hc)

public theorem vk_vc_prim_ne_nil {p : List Int} (hp : vkAlgPoly1Norm p ≠ []) :
    vkAlgPoly1PrimPart p ≠ [] := by
  intro h0
  obtain ⟨c, hc, heq⟩ := vkAlgPoly1PrimPart_scale p
  rw [h0] at heq
  apply hp; apply vkAlgPoly1Norm_eq_nil_of_evalReal_zero; intro x
  have hx := vkAlgPoly1Eq_evalReal heq x
  rw [vkAlgEvalPoly1Real_scale] at hx
  simp only [vkAlgEvalPoly1Real, CReal.mul_zero] at hx
  exact hx.symm

public theorem vk_vc_poly1_norm_ne_of_top {st : VkAlgArenaState} {cs : List VkAlgNumModel}
    (hIn : ∀ x ∈ cs, VkAlgNumInArena st x) (hPos : 0 < cs.length)
    (hTop : 0 < (cs[cs.length - 1]'(by omega)).len) :
    vkAlgPoly1Norm (cs.map (vkAlgNumVal st.limbs)) ≠ [] := by
  intro h0
  have h1 := ((vkAlgPoly1Eq_iff_getD _ []).mp h0) (cs.length - 1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
    List.getElem_map, List.getD_nil] at h1
  have hL0 := (vkAlgNumVal_eq_zero_iff (hIn _ (List.getElem_mem (by omega))).2).mp h1
  omega

public theorem vk_vc_arr4_to_wordSlots {p w0 w1 w2 w3 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p [w0, w1, w2, w3] ⋆ F) m) : (VkAlgWordSlots p 4 ⋆ F) m :=
  sep_mono (fun _ h => ⟨[w0, w1, w2, w3], rfl, h⟩) hm

public theorem vk_vc_numRoArr_lift {p : BitVec 64} {xs : List VkAlgNumModel}
    {m0 m : Mem 64} {F : Mem 64 → Prop} (hm : (F ⋆ Eq m0) m) (hRo : VkAlgNumRoArrayAt p xs m0) :
    VkAlgNumRoArrayAt p xs m :=
  ⟨hRo.1, fun i hi => vkAlgNumRoAt_lift hm (hRo.2 i hi)⟩

public theorem vk_vc_numArr_freeze {p : BitVec 64} {xs : List VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} (hLen : xs.length < 2 ^ 58)
    (hm : (VkAlgNumArrayAt p xs ⋆ F) m) :
    ∃ mP : Mem 64, VkAlgNumArrayAt p xs mP ∧ VkAlgNumRoArrayAt p xs mP ∧ (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hEmp : (VkAlgNumArrayAt p xs ⋆ emp) mP := by rwa [sep_emp]
  exact ⟨mP, hP, vkAlgNumArrayAt_to_ro hLen hEmp, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

public theorem vk_vc_wp_init3_poly1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m)
    (hk : ∀ m3, (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ F) m3 → wp Γ Q X k m3) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var bufPtr) (Arg.var hdrPtr)
      (eCAdd (Arg.var hdrPtr) (Arg.imm 16) fun p16 =>
       Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 cap)) (Arg.var p16)
         (eCAdd (Arg.var hdrPtr) (Arg.imm 8) fun p8 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p8) k))) m := by
  obtain ⟨o0, o1, o2, hm3⟩ := vkAlgPoly1BufSlot_init3_steps hCapLe hm
  apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o2; exact hk _ hm3

public theorem vk_vc_poly1_init_nil {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m) :
    let m1 := storeMem m i64 hdrPtr bufPtr
    let m2 := storeMem m1 i64 (hdrPtr + 16#64) (BitVec.ofNat 64 cap)
    let m3 := storeMem m2 i64 (hdrPtr + 8#64) 0#64
    storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 16#64) ∧ storeOk m2 i64 (hdrPtr + 8#64) ∧
    (VkAlgPoly1BufAt hdrPtr bufPtr cap st [] ⋆ F) m3 := by
  obtain ⟨mH, mRest, hu, hdj, ⟨ws, hWLen, hWArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkAlgWordSlots hdrPtr 4 ⋆ (VkAlgWordSlots bufPtr (4 * cap) ⋆ F)) m)
  match ws, hWLen, hWArr with
  | [w0, w1, w2, w3], _, hArr =>
    have h0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ (VkAlgWordSlots bufPtr (4 * cap) ⋆ F)) m :=
      sep_iff.mpr ⟨mH, mRest, hu, hdj, hArr, hRest⟩
    obtain ⟨o0, hm1⟩ := store_array64 bufPtr (i := 0) (by simp) h0
    simp only [List.set_cons_zero, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      at o0 hm1
    obtain ⟨o1, hm2⟩ := store_array64 (BitVec.ofNat 64 cap) (i := 2) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at o1 hm2
    obtain ⟨o2, hm3⟩ := store_array64 0#64 (i := 1) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at o2 hm3
    have hNil : (VkAlgNumArrayAt bufPtr [] ⋆
        VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * 0)) (4 * (cap - 0)) ⋆
        array64 hdrPtr [bufPtr, 0#64, BitVec.ofNat 64 cap, w3] ⋆ F)
        (storeMem (storeMem (storeMem m i64 hdrPtr bufPtr) i64 (hdrPtr + 16#64)
          (BitVec.ofNat 64 cap)) i64 (hdrPtr + 8#64) 0#64) := by
      rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
      exact fperm% hm3
    have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0) hCapLe (Nat.le_refl _)
      (Nat.zero_le _) (fun _ h => by simp at h) (fun h => by omega) (fperm% hNil)
    exact ⟨o0, o1, o2, fperm% hPk⟩

public theorem vk_vc_wp_init3_poly1_nil {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState} {F : Mem 64 → Prop}
    {m : Mem 64} {k : Expr Val Cont rs} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m)
    (hk : ∀ m3, (VkAlgPoly1BufAt hdrPtr bufPtr cap st [] ⋆ F) m3 → wp Γ Q X k m3) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var bufPtr) (Arg.var hdrPtr)
      (eCAdd (Arg.var hdrPtr) (Arg.imm 16) fun p16 =>
       Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 cap)) (Arg.var p16)
         (eCAdd (Arg.var hdrPtr) (Arg.imm 8) fun p8 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p8) k))) m := by
  obtain ⟨o0, o1, o2, hm3⟩ := vk_vc_poly1_init_nil (st := st) hCapLe hm
  apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o2; exact hk _ hm3

public theorem vk_vc_poly1_zero_ok {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ F) m) :
    storeOk m i64 (outPtr + 8#64) ∧
    (VkAlgPoly1BufAt outPtr outCPtr outCap st [] ⋆ F) (storeMem m i64 (outPtr + 8#64) 0#64) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hCap, ol, op, hSep⟩, h2⟩ := sep_iff.mp hm
  have hmOpen : (array64 outPtr [outCPtr, ol, BitVec.ofNat 64 outCap, op] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  obtain ⟨ok0, hm0⟩ := store_array64 0#64 (i := 1) (by simp) (fperm% hmOpen)
  simp only [List.set_cons_succ, List.set_cons_zero] at hm0
  have hNil : (VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * 0)) (4 * (outCap - 0)) ⋆
      array64 outPtr [outCPtr, 0#64, BitVec.ofNat 64 outCap, op] ⋆ F)
      (storeMem m i64 (outPtr + 8#64) 0#64) := by
    rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
    exact fperm% hm0
  have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0) hCap (Nat.le_refl _)
    (Nat.zero_le _) (fun _ h => by simp at h) (fun h => by omega) (fperm% hNil)
  exact ⟨ok0, fperm% hPk⟩

public theorem vk_vc_wp_copy_into_arr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arrPtr srcPtr : BitVec 64} {xs : List VkAlgNumModel} {i : Nat} {src : VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (VkAlgNumArrayAt arrPtr xs ⋆ F) m)
    (hSrcRo : ∀ mF, (VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ F) mF →
      VkAlgNumRoAt srcPtr src mF)
    (hk : ∀ m', (VkAlgNumArrayAt arrPtr (xs.set i { src with pad := 0 }) ⋆ F) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var (arrPtr + BitVec.ofNat 64 (32 * i)), Arg.var srcPtr, PUnit.unit) k) m := by
  have hSp := vkAlgNumArrayAt_split_elem hi hm
  have hSl := vkAlgNumAt_to_slot_sep
    (fperm% hSp : (VkAlgNumAt (arrPtr + BitVec.ofNat 64 (32 * i)) _ ⋆ _) m)
  apply wp_call_of_spec; apply hCopy
  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨src, _, fperm% hSl, fun mF hmF => hSrcRo mF (fperm% hmF), fun m' hm' =>
    hk m' (vkAlgNumArrayAt_join_elem hi { src with pad := 0 } (fperm% hm'))⟩

public theorem vk_vc_store_zero_elem_steps {arrPtr : BitVec 64} {xs : List VkAlgNumModel}
    {i off : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hOff : off < 2 ^ 64) (hm : (VkAlgNumArrayAt arrPtr xs ⋆ F) m) :
    let p := arrPtr + BitVec.ofNat 64 (32 * i)
    let m1 := storeMem m i64 p (BitVec.ofNat 64 off)
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧
    (∃ w1 w2 w3, (array64 p [BitVec.ofNat 64 off, w1, w2, w3] ⋆ F ⋆
      VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) m1) ∧
    (∃ w2 w3, (array64 p [BitVec.ofNat 64 off, 0#64, w2, w3] ⋆ F ⋆
      VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) m2) ∧
    (∃ w3, (array64 p [BitVec.ofNat 64 off, 0#64, 0#64, w3] ⋆ F ⋆
      VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) m3) ∧
    (VkAlgNumArrayAt arrPtr (xs.set i ⟨off, 0, 0, 0⟩) ⋆ F) m4 := by
  have hSp := vkAlgNumArrayAt_split_elem hi hm
  have hSl := vkAlgNumAt_to_slot_sep
    (fperm% hSp : (VkAlgNumAt (arrPtr + BitVec.ofNat 64 (32 * i)) _ ⋆ _) m)
  obtain ⟨mS, mRest, hu, hdj, ⟨ws, hWLen, hWArr⟩, hRest⟩ := sep_iff.mp
    (fperm% [VkAlgNumSlot] hSl : (VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * i)) 4 ⋆
      (F ⋆ VkAlgNumArrayAt arrPtr (xs.take i) ⋆
       VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)))) m)
  match ws, hWLen, hWArr with
  | [w0, w1, w2, w3], _, hArr =>
    have h0 : (array64 (arrPtr + BitVec.ofNat 64 (32 * i)) [w0, w1, w2, w3] ⋆
        (F ⋆ VkAlgNumArrayAt arrPtr (xs.take i) ⋆
         VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)))) m :=
      sep_iff.mpr ⟨mS, mRest, hu, hdj, hArr, hRest⟩
    obtain ⟨o0, hm1⟩ := store_array64 (BitVec.ofNat 64 off) (i := 0) (by simp) h0
    simp only [List.set_cons_zero, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      at o0 hm1
    obtain ⟨o1, hm2⟩ := store_array64 0#64 (i := 1) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at o1 hm2
    obtain ⟨o2, hm3⟩ := store_array64 0#64 (i := 2) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at o2 hm3
    obtain ⟨o3, hm4⟩ := store_array64 0#64 (i := 3) (by simp) hm3
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at o3 hm4
    have hAt : (VkAlgNumAt (arrPtr + BitVec.ofNat 64 (32 * i)) ⟨off, 0, 0, 0⟩ ⋆
        (F ⋆ VkAlgNumArrayAt arrPtr (xs.take i) ⋆
         VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))))
        (storeMem (storeMem (storeMem (storeMem m i64 (arrPtr + BitVec.ofNat 64 (32 * i))
          (BitVec.ofNat 64 off)) i64 (arrPtr + BitVec.ofNat 64 (32 * i) + 8#64) 0#64) i64
          (arrPtr + BitVec.ofNat 64 (32 * i) + 16#64) 0#64) i64
          (arrPtr + BitVec.ofNat 64 (32 * i) + 24#64) 0#64) := by
      obtain ⟨ma, mb, hua, hdja, ha, hb⟩ := sep_iff.mp hm4
      refine sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hOff, by simp, by simp, by simp, ?_⟩, hb⟩
      simpa [vkAlgNumWords] using ha
    exact ⟨o0, o1, o2, o3, ⟨w1, w2, w3, fperm% hm1⟩, ⟨w2, w3, fperm% hm2⟩, ⟨w3, fperm% hm3⟩,
      vkAlgNumArrayAt_join_elem hi ⟨off, 0, 0, 0⟩ (fperm% hAt)⟩

public theorem vk_vc_call_newton_chk {Γ : Env}
    (hNewt : Γ.Has "brep_vkalg_newton_interp" brepVkAlgNewtonInterpSpec)
    {arenaPtr yPtr degBv x0Bv outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
     ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat} {st : VkAlgArenaState}
    {ys : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hDeg : degBv.toNat ≤ vkAlgMaxDeg) (hX0 : x0Bv.toNat < 256)
    (hYLen : ys.length = degBv.toNat + 1) (hYIn : ∀ x ∈ ys, VkAlgNumInArena st x)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
           VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m)
    (hRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → outCs.length ≤ degBv.toNat + 1 →
      (∀ k, k ≤ degBv.toNat →
        vkAlgEvalPoly1Int (outCs.map (vkAlgNumVal st'.limbs)) ((x0Bv.toNat + k : Nat) : Int) =
          vkAlgNumVal st.limbs (ys.getD k default)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_newton_interp"
      (Arg.var arenaPtr, Arg.var yPtr, Arg.var degBv, Arg.var x0Bv, Arg.var outPtr,
       Arg.var scrPtr, ()) fun rc => eCChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hNewt
  dsimp only [vals, Arg.val, brepVkAlgNewtonInterpSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, outCap, st, ys, R, hDeg, hX0, hYLen, hYIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨outCs, hOLen, hOEval, hm'⟩ := h1Ok (by assumption)
      exact hOk st' outCs m' hWf' hExt' hOLen hOEval hm'

public theorem vk_vc_call_prim_chk {Γ : Env}
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    {arenaPtr pPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hPIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      outCs.map (vkAlgNumVal st'.limbs) = vkAlgPoly1PrimPart (poly.toIntList st.limbs) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_prim_part"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, ())
      fun rc => eCChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hPrim
  dsimp only [vals, Arg.val, brepVkAlgPoly1PrimPartSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, st, poly, outCap, R, hPIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨outCs, hPrimEq, hm'⟩ := h1Ok (by assumption)
      exact hOk st' outCs m' hWf' hExt' hPrimEq hm'

public theorem vk_vc_call_gcd_chk {Γ : Env}
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    {arenaPtr aPtr bPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
     ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat} {st : VkAlgArenaState}
    {pa pb : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf)
    (hAIn : ∀ n ∈ pa.coeffs, VkAlgNumInArena st n) (hBIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      vkAlgPoly1IsGcdQ (pa.toIntList st.limbs) (pb.toIntList st.limbs)
        (outCs.map (vkAlgNumVal st'.limbs)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_gcd_prs"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ())
      fun rc => eCChkRc (hc := hc) rc.fst kOk) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · apply wp_call_of_spec; apply hGcd
    dsimp only [vals, Arg.val, brepVkAlgPoly1GcdPrsSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hA : aPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hB : bPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSP : scrPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h))))
    apply wp_call_of_spec; apply hGcd
    dsimp only [vals, Arg.val, brepVkAlgPoly1GcdPrsSpec]
    right; refine ⟨hAP, hA, hB, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr,
      bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, st, pa, pb, R, hAIn, hBIn, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        obtain ⟨outCs, hGcdQ, _, hm'⟩ := h1Ok (by assumption)
        exact hOk st' outCs m' hWf' hExt' hGcdQ hm'

public theorem vk_vc_call_divex_chk {Γ : Env}
    (hDiv : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec)
    {arenaPtr aPtr bPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
     ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat} {st : VkAlgArenaState}
    {pa pb : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hAIn : ∀ n ∈ pa.coeffs, VkAlgNumInArena st n) (hBIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      vkAlgPoly1Eq (vkAlgPoly1Mul (outCs.map (vkAlgNumVal st'.limbs)) (pb.toIntList st.limbs))
        (pa.toIntList st.limbs) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_div_exact"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ())
      fun rc => eCChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hDiv
  dsimp only [vals, Arg.val, brepVkAlgPoly1DivExactSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, outCap, st, pa, pb, R, hAIn, hBIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨outCs, _, _, hDivEq, hm'⟩ := h1Ok (by assumption)
      exact hOk st' outCs m' hWf' hExt' hDivEq hm'


public theorem vk_vc_pv_eq_hrow {st : VkAlgArenaState} {hMaxU dMax j rl : Nat}
    {hGrid pvCs : List VkAlgNumModel}
    (hJLt : j < dMax) (hHMax13 : hMaxU ≤ 13) (hRlLe : rl ≤ hMaxU)
    (hGLen : hGrid.length = dMax * 13)
    (hHIn : VkAlgPoly2GridInArena st hMaxU dMax 13 hGrid) (hPvLen : pvCs.length = rl)
    (hPvVals : ∀ ii, ii < rl →
      vkAlgNumVal st.limbs (pvCs.getD ii default) =
        vkAlgNumVal st.limbs (hGrid.getD (j * 13 + ii) default))
    (hZero : ∀ ii, rl ≤ ii → ii < hMaxU → (hGrid.getD (j * 13 + ii) default).len = 0) :
    vkAlgPoly1Eq (pvCs.map (vkAlgNumVal st.limbs))
      ((vkAlgGridToPoly2 st.limbs hMaxU dMax 13 hGrid).getD j []) := by
  rw [vkAlgPoly1Eq_iff_getD]; intro i
  rw [vkAlgGridToPoly2_getD]
  by_cases hi1 : i < rl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hPvLen, hi1]),
      Option.getD_some, List.getElem_map,
      ← Option.getD_some (a := pvCs[i]'(by omega)) (b := default),
      ← List.getElem?_eq_getElem (by omega), ← List.getD_eq_getElem?_getD,
      hPvVals i hi1, ite_eq_left ⟨hJLt, by omega⟩]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hPvLen]; omega),
      Option.getD_none]
    by_cases hi2 : i < hMaxU
    · rw [ite_eq_left ⟨hJLt, hi2⟩]
      have hLt : j * 13 + i < hGrid.length := by rw [hGLen]; omega
      have hIn := hHIn j i hJLt hi2 hLt
      have hL0 := hZero i (by omega) hi2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some] at hL0 ⊢
      exact ((vkAlgNumVal_eq_zero_iff hIn.2).mpr hL0).symm
    · rw [ite_eq_right (by omega)]

public theorem vk_vc_ucont_trim_row_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hPtr : BitVec 64} {jBv hMaxUBv : BitVec 64} {hMaxU dMax : Nat}
    {hGrid : List VkAlgNumModel} {mH m0 : Mem 64} {F : Mem 64 → Prop}
    {kAfter : Tup Val [i64] → Expr Val Cont [i64]} {hc1 hc2 : Ty.bool = Ty.bool}
    (hHMax : hMaxUBv = BitVec.ofNat 64 hMaxU) (hJLt : jBv.toNat < dMax)
    (hHRo : VkAlgPoly2RoAt hPtr hMaxU dMax 13 hGrid mH)
    (hm0 : (Eq mH ⋆ F) m0)
    (hk : ∀ rl : BitVec 64, ∀ hRlLe : rl.toNat ≤ hMaxU,
      (∀ _hp : 0 < rl.toNat,
        0 < (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'(by
          rcases hHRo with ⟨_, hLu, _, _, hGL, _⟩; omega)).len) →
      (∀ i, rl.toNat ≤ i → i < hMaxU → (hGrid.getD (jBv.toNat * 13 + i) default).len = 0) →
      wp Γ Q X (kAfter (rl, ())) m0) :
    wp Γ Q X (eCTrimRow (hc1 := hc1) (hc2 := hc2) hPtr jBv hMaxUBv kAfter) m0 := by
  have hHRo0 := vkAlgPoly2RoAt_lift (fperm% hm0 : (_ ⋆ Eq mH) m0) hHRo
  rcases hHRo0 with ⟨hCPtr, hLu13, _, hLv13, hGLen, hLdHC, _, _, _, hArr⟩
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (rl, ()) mlT => m0 = mlT ∧ rl.toNat ≤ hMaxU ∧
      ∀ i, rl.toNat ≤ i → i < hMaxU → (hGrid.getD (jBv.toNat * 13 + i) default).len = 0)
    (μ := fun (rl, ()) => rl.toNat)
  · fjump
    have hEq : hMaxUBv.toNat = hMaxU := by rw [hHMax, vkAlg_bv64_ofNat_toNat (by omega)]
    exact ⟨rfl, by omega, fun _ h1 h2 => by omega⟩
  rename_i ihT hRlLe hZeroT
  apply wp_join_group (ts := []) (P := fun () mF =>
    m0 = mF ∧ (∀ _hp : 0 < rl.toNat,
      0 < (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'(by omega)).len))
  · rintro _Jt ⟨⟩ _ ⟨rfl, hPos⟩; exact hk rl hRlLe hPos hZeroT
  intro Jt hJt
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hRlPos : 0 < rl.toNat := by omega
      have hIdxLt : jBv.toNat * 13 + (rl.toNat - 1) < hGrid.length := by rw [hGLen]; omega
      have hIdxBv : (jBv * 13 + rl - 1).toNat = jBv.toNat * 13 + (rl.toNat - 1) := by
        have hSum : (jBv * 13 + rl).toNat = jBv.toNat * 13 + rl.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        change ((jBv * 13 + rl) - 1#64).toNat = _
        rw [vkAlg_bv64_sub1_toNat (by omega), hSum]; omega
      have hEl := hArr.2 (jBv.toNat * 13 + (rl.toNat - 1)) hIdxLt
      have hLdL : loadVal m0 i64 (hCPtr + BitVec.ofNat 64 (32 * (jBv.toNat * 13 + (rl.toNat - 1)))
          + 8#64) = some (BitVec.ofNat 64 (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'hIdxLt).len) :=
        hEl.2.2.2.2.2.1
      have hElLt : (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'hIdxLt).len < 2 ^ 64 := hEl.2.1
      have hR1 : (rl - 1).toNat = rl.toNat - 1 := by
        change (rl - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat hRlPos
      apply vkAlg_wp_load64 hLdHC; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + rl - 1), hIdxBv]
      apply vkAlg_wp_load64 hLdL; sym =>
        fsteps_nogrp
        · ftactic => rw [hR1]; omega
        · ftactic =>
          have hL0 : (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'hIdxLt).len = 0 := by
            have := congrArg BitVec.toNat (by assumption :
              BitVec.ofNat 64 (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'hIdxLt).len = 0)
            rw [vkAlg_bv64_ofNat_toNat hElLt] at this; exact this
          refine ⟨rfl, by rw [hR1]; omega, fun i hi1 hi2 => ?_⟩
          rw [hR1] at hi1
          by_cases hEq : i = rl.toNat - 1
          · subst hEq; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt,
              Option.getD_some]; exact hL0
          · exact hZeroT i (by omega) hi2
        · ftactic =>
          have hNz := vkAlg_bv64_ne0_pos (by assumption :
            BitVec.ofNat 64 (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'hIdxLt).len ≠ 0)
          exact ⟨rfl, fun _ => hNz⟩
    · ftactic => exact ⟨rfl, fun hp => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at *; omega⟩

public theorem vk_vc_ucont_copy_row_to_pv_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {hPtr pvPtr pvCPtr : BitVec 64} {jBv rlBv : BitVec 64} {hMaxU dMax : Nat}
    {st : VkAlgArenaState} {hGrid : List VkAlgNumModel} {F : Mem 64 → Prop} {mH m0 : Mem 64}
    {kAfter : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hJLt : jBv.toNat < dMax) (hRlLe : rlBv.toNat ≤ hMaxU) (hRlPos : 0 < rlBv.toNat)
    (hHRo : VkAlgPoly2RoAt hPtr hMaxU dMax 13 hGrid mH)
    (hHIn : VkAlgPoly2GridInArena st hMaxU dMax 13 hGrid)
    (hTopPos : 0 < (hGrid[jBv.toNat * 13 + (rlBv.toNat - 1)]'(by
      rcases hHRo with ⟨_, hLu, _, _, hGL, _⟩; omega)).len)
    (hm0 : (VkAlgPoly1BufSlot pvPtr pvCPtr 33 ⋆ Eq mH ⋆ F) m0)
    (hk : ∀ (kEnd : BitVec 64) (pvCs : List VkAlgNumModel) (m' : Mem 64),
      pvCs.length = rlBv.toNat →
      (∀ ii, ii < rlBv.toNat →
        vkAlgNumVal st.limbs (pvCs.getD ii default) =
          vkAlgNumVal st.limbs (hGrid.getD (jBv.toNat * 13 + ii) default)) →
      (VkAlgPoly1BufAt pvPtr pvCPtr 33 st pvCs ⋆ Eq mH ⋆ F) m' →
      wp Γ Q X (kAfter (kEnd, ())) m') :
    wp Γ Q X (eCCopyRowToPv (hc := hc) hPtr pvPtr jBv rlBv kAfter) m0 := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have ⟨hC0, hLu13, _, hLv13, hGLen, _⟩ := hHRo
  obtain ⟨m1, m2, hu, hdj, ⟨hCapLe, ol, op, hSep⟩, h2⟩ := sep_iff.mp
    (fperm% hm0 : (VkAlgPoly1BufSlot pvPtr pvCPtr 33 ⋆ (Eq mH ⋆ F)) m0)
  have hmOpen : (array64 pvPtr [pvCPtr, ol, 33#64, op] ⋆
      VkAlgWordSlots pvCPtr (4 * 33) ⋆ Eq mH ⋆ F) m0 :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  have hSp := vkAlgWordSlots_split_sep (n := 4 * 33) (4 * rlBv.toNat) (by omega)
    (fperm% hmOpen : (VkAlgWordSlots pvCPtr _ ⋆ _) m0)
  rw [show 8 * (4 * rlBv.toNat) = 32 * rlBv.toNat by omega,
    show 4 * 33 - 4 * rlBv.toNat = 4 * (33 - rlBv.toNat) by omega] at hSp
  obtain ⟨pv0, hPv0Len, hmPv0⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSp : (VkAlgWordSlots pvCPtr (4 * rlBv.toNat) ⋆ _) m0)
  have hmPv0H : VkAlgHide _ := ⟨hmPv0⟩; clear hm0 hmOpen hSp hmPv0 hSep h2
  floop_inv
    (inv := fun (k, ()) mlK =>
      k.toNat ≤ rlBv.toNat ∧ ∃ pvCs : List VkAlgNumModel, pvCs.length = rlBv.toNat ∧
        (∀ ii, ii < k.toNat → ∀ h : ii < pvCs.length, VkAlgNumInArena st (pvCs[ii]'h)) ∧
        (∀ ii, ii < k.toNat → ∀ (h : ii < pvCs.length) (hG : jBv.toNat * 13 + ii < hGrid.length),
          (pvCs[ii]'h).len = (hGrid[jBv.toNat * 13 + ii]'hG).len) ∧
        VkAlgHide (∀ ii, ii < k.toNat →
          vkAlgNumVal st.limbs (pvCs.getD ii default) =
            vkAlgNumVal st.limbs (hGrid.getD (jBv.toNat * 13 + ii) default)) ∧
        (array64 pvPtr [pvCPtr, ol, 33#64, op] ⋆ VkAlgNumArrayAt pvCPtr pvCs ⋆
         VkAlgWordSlots (pvCPtr + BitVec.ofNat 64 (32 * rlBv.toNat)) (4 * (33 - rlBv.toNat)) ⋆
         Eq mH ⋆ F) mlK)
    (μ := fun (k, ()) => rlBv.toNat - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, pv0, hPv0Len, fun _ h0 => by simp at h0, fun _ h0 => by simp at h0,
      ⟨fun _ h0 => by simp at h0⟩, fperm% hmPv0H.val⟩
  rename_i mlK ihK hKLe pvCs hPvLen hPvInK hPvLens hPvValK hmK
  have hLdPvC : loadVal mlK i64 pvPtr = some pvCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmK : (array64 pvPtr _ ⋆ _) mlK)
  have hHRoK := vkAlgPoly2RoAt_lift (fperm% hmK : (_ ⋆ Eq mH) mlK) hHRo
  rcases hHRoK with ⟨hCK, _, _, _, _, hLdHCK, _, _, _, _⟩
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLt : k.toNat < rlBv.toNat := by omega
      have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hKLtP : k.toNat < pvCs.length := by omega
      have hIdxLt : jBv.toNat * 13 + k.toNat < hGrid.length := by rw [hGLen]; omega
      have hIdxBv : (jBv * 13 + k).toNat = jBv.toNat * 13 + k.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      apply vkAlg_wp_load64 hLdPvC; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdHCK; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := k)]
      apply vk_vc_wp_copy_into_arr hCopy (src := hGrid[jBv.toNat * 13 + k.toNat]'hIdxLt)
        hKLtP (fperm% hmKH.val) (fun mF hmF => by
          have hHRoF := vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mH) mF) hHRo
          rcases hHRoF with ⟨hCF, _, _, _, _, hLdF, _, _, _, hArrF⟩
          have hCEq : hCF = hCK := by
            rcases hHRo with ⟨hC0', _, _, _, _, l0, _⟩
            have h1 := loadVal_frame (fperm% hmKH.val : (Eq mH ⋆ _) mlK) l0
            have h2 := loadVal_frame (fperm% hmF : (Eq mH ⋆ _) mF) l0
            exact (Option.some.inj (hLdF.symm.trans h2)).trans
              (Option.some.inj (hLdHCK.symm.trans h1)).symm
          rw [← hCEq, vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          exact hArrF.2 (jBv.toNat * 13 + k.toNat) hIdxLt)
      intro m1 hm1
      sym =>
        fsteps_nogrp
        · ftactic => rw [hK1]; omega
        · ftactic =>
          refine ⟨by rw [hK1]; omega,
            pvCs.set k.toNat { hGrid[jBv.toNat * 13 + k.toNat]'hIdxLt with pad := 0 },
            by simp [hPvLen], fun ii hii h => ?_, fun ii hii h hG => ?_,
            ⟨fun ii hii => ?_⟩, fperm% hm1⟩
          · by_cases hEq : ii = k.toNat
            · subst hEq; rw [List.getElem_set_self]
              exact vkAlgNumInArena_zeroPad (hHIn jBv.toNat k.toNat hJLt (by omega) hIdxLt)
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hPvInK ii (by rw [hK1] at hii; omega) (by simp at h; exact h)
          · by_cases hEq : ii = k.toNat
            · subst hEq; simp
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hPvLens ii (by rw [hK1] at hii; omega) (by simp at h; exact h) hG
          · rw [hK1] at hii
            have hLt : ii < pvCs.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some]
            by_cases hEq : ii = k.toNat
            · subst hEq; rw [List.getElem_set_self, vkAlgNumVal_zeroPad,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxLt, Option.getD_some]
            · rw [List.getElem_set_ne (Ne.symm hEq),
                ← Option.getD_some (a := pvCs[ii]'hLt) (b := default),
                ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
              exact hPvValK.val ii (by omega)
    ftactic =>
    have hKEq : k.toNat = rlBv.toNat := by omega
    obtain ⟨okLen, hmLen⟩ := store_array64 rlBv (i := 1) (by simp)
      (fperm% hmKH.val : (array64 pvPtr _ ⋆ _) mlK)
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okLen hmLen
    have hRlBvEq : rlBv = BitVec.ofNat 64 rlBv.toNat :=
      BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
    rw [hRlBvEq] at hmLen; rw [vkAlg_bv64_ofNat_toNat (by omega)] at hmLen
    have hAllIn : ∀ x ∈ pvCs, VkAlgNumInArena st x := by
      intro x hx; obtain ⟨ii, hii, rfl⟩ := List.getElem_of_mem hx
      exact hPvInK ii (by omega) hii
    have hTopPv : ∀ h : 0 < pvCs.length, 0 < (pvCs[pvCs.length - 1]'(by omega)).len := by
      intro _; have h1 := hPvLens (rlBv.toNat - 1) (by omega) (by omega) (by rw [hGLen]; omega)
      simp only [hPvLen]; rw [h1]; exact hTopPos
    have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := pvCs) (dlen := pvCs.length) hCapLe
      (Nat.le_refl _) (by omega) (by rw [List.take_length]; exact hAllIn)
      (fun h => by simpa [List.take_length] using hTopPv h) (by rw [hPvLen]; exact fperm% hmLen)
    rw [List.take_length, ← hRlBvEq] at hPk
    have hPkH : VkAlgHide _ := ⟨hPk⟩; clear hmLen hPk
    apply vkAlg_wp_store64 okLen
    exact hk k pvCs _ hPvLen (fun ii hii => hPvValK.val ii (by omega)) (fperm% hPkH.val)

public theorem vk_vc_ucont_copy_sfv_to_uc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {ucPtr ucCPtr sfvPtr : BitVec 64} {st : VkAlgArenaState}
    {sfvCs : List VkAlgNumModel} {sfvPad : Nat} {F : Mem 64 → Prop} {mSfv m0 : Mem 64}
    {kAfter : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hSfvIn : ∀ x ∈ sfvCs, VkAlgNumInArena st x)
    (hSfvTop : ∀ h : 0 < sfvCs.length, 0 < (sfvCs[sfvCs.length - 1]'(by omega)).len)
    (hSfvRo : VkAlgPoly1RoAt sfvPtr ⟨sfvCs, 33, sfvPad⟩ mSfv)
    (hm0 : (VkAlgPoly1BufSlot ucPtr ucCPtr 33 ⋆ Eq mSfv ⋆ F) m0)
    (hk : ∀ (kEnd : BitVec 64) (ucCs : List VkAlgNumModel) (m' : Mem 64),
      ucCs.length = sfvCs.length →
      (VkAlgPoly1BufAt ucPtr ucCPtr 33 st ucCs ⋆ Eq mSfv ⋆ F) m' →
      wp Γ Q X (kAfter (kEnd, ())) m') :
    wp Γ Q X (eCCopySfvToUc (hc := hc) ucPtr sfvPtr kAfter) m0 := by
  have hSfvCap : sfvCs.length ≤ 33 := by
    rcases hSfvRo with ⟨_, h1, _⟩; exact h1
  obtain ⟨m1, m2, hu, hdj, ⟨hCapLe, ol, op, hSep⟩, h2⟩ := sep_iff.mp
    (fperm% hm0 : (VkAlgPoly1BufSlot ucPtr ucCPtr 33 ⋆ (Eq mSfv ⋆ F)) m0)
  have hmOpen : (array64 ucPtr [ucCPtr, ol, 33#64, op] ⋆
      VkAlgWordSlots ucCPtr (4 * 33) ⋆ Eq mSfv ⋆ F) m0 :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  have hSp := vkAlgWordSlots_split_sep (n := 4 * 33) (4 * sfvCs.length) (by omega)
    (fperm% hmOpen : (VkAlgWordSlots ucCPtr _ ⋆ _) m0)
  rw [show 8 * (4 * sfvCs.length) = 32 * sfvCs.length by omega,
    show 4 * 33 - 4 * sfvCs.length = 4 * (33 - sfvCs.length) by omega] at hSp
  obtain ⟨uc0, hUc0Len, hmUc0⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSp : (VkAlgWordSlots ucCPtr (4 * sfvCs.length) ⋆ _) m0)
  have hmUc0H : VkAlgHide _ := ⟨hmUc0⟩; clear hm0 hmOpen hSp hmUc0 hSep h2
  floop_inv
    (inv := fun (k, ()) mlK =>
      k.toNat ≤ sfvCs.length ∧ ∃ ucCs : List VkAlgNumModel, ucCs.length = sfvCs.length ∧
        (∀ ii, ii < k.toNat → ∀ h : ii < ucCs.length, VkAlgNumInArena st (ucCs[ii]'h)) ∧
        (∀ ii, ii < k.toNat → ∀ (h : ii < ucCs.length) (hS : ii < sfvCs.length),
          (ucCs[ii]'h).len = (sfvCs[ii]'hS).len) ∧
        (array64 ucPtr [ucCPtr, ol, 33#64, op] ⋆ VkAlgNumArrayAt ucCPtr ucCs ⋆
         VkAlgWordSlots (ucCPtr + BitVec.ofNat 64 (32 * sfvCs.length)) (4 * (33 - sfvCs.length)) ⋆
         Eq mSfv ⋆ F) mlK)
    (μ := fun (k, ()) => sfvCs.length - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, uc0, hUc0Len, fun _ h0 => by simp at h0, fun _ h0 => by simp at h0,
      fperm% hmUc0H.val⟩
  rename_i mlK ihK hKLe ucCs hUcLen hUcInK hUcLens hmK
  have hLdUcC : loadVal mlK i64 ucPtr = some ucCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmK : (array64 ucPtr _ ⋆ _) mlK)
  have hSfvRoK := vkAlgPoly1RoAt_lift (fperm% hmK : (_ ⋆ Eq mSfv) mlK) hSfvRo
  rcases hSfvRoK with ⟨sfvCK, _, _, _, hLdSfvCK, hLdSfvLenK, _, _, _⟩
  dsimp only at hLdSfvLenK
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSfvLenK; sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLt : k.toNat < sfvCs.length := by
        have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
      have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hKLtU : k.toNat < ucCs.length := by omega
      apply vkAlg_wp_load64 hLdUcC; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdSfvCK; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := k)]
      apply vk_vc_wp_copy_into_arr hCopy (src := sfvCs[k.toNat]'hKLt) hKLtU (fperm% hmKH.val)
        (fun mF hmF => by
          have hSRoF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mSfv) mF) hSfvRo
          rcases hSRoF with ⟨sfvCF, _, _, _, hLdF, _, _, _, hArrF⟩
          have hCEq : sfvCF = sfvCK := by
            rcases hSfvRo with ⟨s0, _, _, _, l0, _⟩
            have h1 := loadVal_frame (fperm% hmKH.val : (Eq mSfv ⋆ _) mlK) l0
            have h2 := loadVal_frame (fperm% hmF : (Eq mSfv ⋆ _) mF) l0
            exact (Option.some.inj (hLdF.symm.trans h2)).trans
              (Option.some.inj (hLdSfvCK.symm.trans h1)).symm
          rw [← hCEq, vkAlg_bv64_mul32 (i := k)]
          exact hArrF.2 k.toNat hKLt)
      intro m1 hm1
      sym =>
        fsteps_nogrp
        · ftactic => rw [hK1]; omega
        · ftactic =>
          refine ⟨by rw [hK1]; omega,
            ucCs.set k.toNat { sfvCs[k.toNat]'hKLt with pad := 0 }, by simp [hUcLen],
            fun ii hii h => ?_, fun ii hii h hS => ?_, fperm% hm1⟩
          · by_cases hEq : ii = k.toNat
            · subst hEq; rw [List.getElem_set_self]
              exact vkAlgNumInArena_zeroPad (hSfvIn _ (List.getElem_mem hKLt))
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hUcInK ii (by rw [hK1] at hii; omega) (by simp at h; exact h)
          · by_cases hEq : ii = k.toNat
            · subst hEq; simp
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hUcLens ii (by rw [hK1] at hii; omega) (by simp at h; exact h) hS
    ftactic =>
    have hKEq : k.toNat = sfvCs.length := by
      have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
    obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 sfvCs.length) (i := 1) (by simp)
      (fperm% hmKH.val : (array64 ucPtr _ ⋆ _) mlK)
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okLen hmLen
    have hAllIn : ∀ x ∈ ucCs, VkAlgNumInArena st x := by
      intro x hx; obtain ⟨ii, hii, rfl⟩ := List.getElem_of_mem hx
      exact hUcInK ii (by omega) hii
    have hTopUc : ∀ h : 0 < ucCs.length, 0 < (ucCs[ucCs.length - 1]'(by omega)).len := by
      intro hPos
      have h1 := hUcLens (sfvCs.length - 1) (by omega) (by omega) (by omega)
      simp only [hUcLen]; rw [h1]; exact hSfvTop (by omega)
    have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := ucCs) (dlen := ucCs.length) hCapLe
      (Nat.le_refl _) (by omega) (by rw [List.take_length]; exact hAllIn)
      (fun h => by simpa [List.take_length] using hTopUc h) (by rw [hUcLen]; exact fperm% hmLen)
    rw [List.take_length] at hPk
    have hPkH : VkAlgHide _ := ⟨hPk⟩; clear hmLen hPk
    apply vkAlg_wp_load64 hLdSfvLenK; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 okLen
    exact hk k ucCs _ hUcLen (fperm% hPkH.val)

public theorem vk_vc_ucont_fill_row_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {outPtr outCPtr sfvPtr : BitVec 64} {jBv z0Bv : BitVec 64} {dMax outSu z0 : Nat}
    {st : VkAlgArenaState} {outG sfvCs : List VkAlgNumModel} {sfvPad : Nat}
    {F : Mem 64 → Prop} {mSfv m0 : Mem 64} {kExit : Expr Val Cont [i64]}
    {hc1 hc2 : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hDMax : dMax ≤ 13) (hSuLe : outSu ≤ 13) (hJLt : jBv.toNat < dMax)
    (hGLen : outG.length = dMax * outSu) (hZ0Eq : z0Bv = BitVec.ofNat 64 z0) (hZ0Le : z0 ≤ st.len)
    (hSfvIn : ∀ x ∈ sfvCs, VkAlgNumInArena st x)
    (hSfvRo : VkAlgPoly1RoAt sfvPtr ⟨sfvCs, 33, sfvPad⟩ mSfv)
    (hPrev : ∀ jj kk, jj < jBv.toNat → kk < outSu → ∀ h : jj * outSu + kk < outG.length,
      VkAlgNumInArena st (outG[jj * outSu + kk]'h))
    (hOutRo : ∀ mF, F mF →
      loadVal mF i64 outPtr = some outCPtr ∧
      loadVal mF i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu))
    (hm0 : (VkAlgNumArrayAt outCPtr outG ⋆ Eq mSfv ⋆ F) m0)
    (hAfter : ∀ (outG' : List VkAlgNumModel) (m' : Mem 64),
      outG'.length = dMax * outSu →
      (∀ jj kk, jj < jBv.toNat + 1 → kk < outSu → ∀ h : jj * outSu + kk < outG'.length,
        VkAlgNumInArena st (outG'[jj * outSu + kk]'h)) →
      (∀ jj kk, jj < jBv.toNat → kk < outSu →
        outG'.getD (jj * outSu + kk) default = outG.getD (jj * outSu + kk) default) →
      (∀ kk, kk < outSu →
        vkAlgNumVal st.limbs (outG'.getD (jBv.toNat * outSu + kk) default) =
          (sfvCs.map (vkAlgNumVal st.limbs)).getD kk 0) →
      (VkAlgNumArrayAt outCPtr outG' ⋆ Eq mSfv ⋆ F) m' → wp Γ Q X kExit m') :
    wp Γ Q X (eCFillRowOut (hc1 := hc1) (hc2 := hc2) outPtr sfvPtr jBv z0Bv kExit) m0 := by
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  have hLdOF : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (F ⋆ P) mx →
      loadVal mx i64 outPtr = some outCPtr ∧
      loadVal mx i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := fun h => by
    obtain ⟨m1, m2, hu, hdj, h1, _⟩ := sep_iff.mp h
    obtain ⟨l1, l2⟩ := hOutRo m1 h1
    exact ⟨loadVal_frame (F := Eq m2) (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) l1,
      loadVal_frame (F := Eq m2) (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) l2⟩
  floop_inv
    (inv := fun (k, ()) mlK =>
      k.toNat ≤ outSu ∧ ∃ gK : List VkAlgNumModel, gK.length = dMax * outSu ∧
        (∀ jj kk, (jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat)) → kk < outSu →
          ∀ h : jj * outSu + kk < gK.length, VkAlgNumInArena st (gK[jj * outSu + kk]'h)) ∧
        VkAlgHide ((∀ jj kk, jj < jBv.toNat → kk < outSu →
          gK.getD (jj * outSu + kk) default = outG.getD (jj * outSu + kk) default) ∧
          (∀ kk, kk < k.toNat →
            vkAlgNumVal st.limbs (gK.getD (jBv.toNat * outSu + kk) default) =
              (sfvCs.map (vkAlgNumVal st.limbs)).getD kk 0)) ∧
        (VkAlgNumArrayAt outCPtr gK ⋆ Eq mSfv ⋆ F) mlK)
    (μ := fun (k, ()) => outSu - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, outG, hGLen, fun jj kk hjk hkk h => match hjk with
      | Or.inl hlt => hPrev jj kk hlt hkk h
      | Or.inr ⟨_, h0⟩ => by simp at h0,
      ⟨fun _ _ _ _ => rfl, fun _ h0 => by simp at h0⟩, hm0H.val⟩
  rename_i mlK ihK hKLe gK hGLenK hGInK hGValK hmK
  have hSfvRoK := vkAlgPoly1RoAt_lift (fperm% hmK : (_ ⋆ Eq mSfv) mlK) hSfvRo
  rcases hSfvRoK with ⟨sfvCK, hSfvCap, _, _, hLdSfvCK, hLdSfvLenK, _, _, _⟩
  dsimp only at hSfvCap hLdSfvLenK
  obtain ⟨hLdOCK, hLdOSuK⟩ := hLdOF (fperm% hmK : (F ⋆ _) mlK)
  have hSu64 := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega)
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOSuK; sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLt : k.toNat < outSu := by omega
      have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hIdxLt : jBv.toNat * outSu + k.toNat < gK.length := by
        rw [hGLenK]
        have h1 : jBv.toNat * outSu + k.toNat < (jBv.toNat + 1) * outSu := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (jBv.toNat + 1) * outSu ≤ dMax * outSu := Nat.mul_le_mul_right _ (by omega)
        omega
      have hIdxBv : (jBv * BitVec.ofNat 64 outSu + k).toNat = jBv.toNat * outSu + k.toNat := by
        have hMulLe : jBv.toNat * outSu ≤ 13 * 13 :=
          Nat.mul_le_mul (by omega : jBv.toNat ≤ 13) (by omega : outSu ≤ 13)
        rw [BitVec.toNat_add, BitVec.toNat_mul, hSu64, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      apply wp_join_group (ts := []) (P := fun () mA =>
        ∃ gK' : List VkAlgNumModel, gK'.length = dMax * outSu ∧
          (∀ jj kk, (jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat + 1)) → kk < outSu →
            ∀ h : jj * outSu + kk < gK'.length, VkAlgNumInArena st (gK'[jj * outSu + kk]'h)) ∧
          VkAlgHide ((∀ jj kk, jj < jBv.toNat → kk < outSu →
            gK'.getD (jj * outSu + kk) default = outG.getD (jj * outSu + kk) default) ∧
            (∀ kk, kk < k.toNat + 1 →
              vkAlgNumVal st.limbs (gK'.getD (jBv.toNat * outSu + kk) default) =
                (sfvCs.map (vkAlgNumVal st.limbs)).getD kk 0)) ∧
          (VkAlgNumArrayAt outCPtr gK' ⋆ Eq mSfv ⋆ F) mA)
      · rintro _Jif ⟨⟩ mA ⟨gK', hGLen', hGIn', hGVal', hmA⟩
        have hmAH : VkAlgHide _ := ⟨hmA⟩; clear hmA
        sym =>
          fsteps_nogrp
          · ftactic => rw [hK1]; omega
          · ftactic => exact ⟨by rw [hK1]; omega, gK', hGLen',
              fun jj kk hjk hkk h => hGIn' jj kk (by rw [hK1] at hjk; exact hjk) hkk h,
              ⟨hGVal'.val.1, fun kk hkk => hGVal'.val.2 kk (by rw [hK1] at hkk; exact hkk)⟩,
              hmAH.val⟩
      intro Jif hJif
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdSfvLenK; sym =>
        fsteps_nogrp
        · ftactic =>
          have hKLtS : k.toNat < sfvCs.length := by
            have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
          apply vkAlg_wp_load64 hLdOCK; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdOSuK; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSfvCK; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv]
          apply vk_vc_wp_copy_into_arr hCopy (src := sfvCs[k.toNat]'hKLtS) hIdxLt (fperm% hmKH.val)
            (fun mF hmF => by
              have hSF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mSfv) mF) hSfvRo
              rcases hSF with ⟨sfvCF, _, _, _, hLdF', _, _, _, hArrF⟩
              have hCEq : sfvCF = sfvCK := by
                rcases hSfvRo with ⟨s0, _, _, _, l0, _⟩
                have h1 := loadVal_frame (fperm% hmKH.val : (Eq mSfv ⋆ _) mlK) l0
                have h2 := loadVal_frame (fperm% hmF : (Eq mSfv ⋆ _) mF) l0
                exact (Option.some.inj (hLdF'.symm.trans h2)).trans
                  (Option.some.inj (hLdSfvCK.symm.trans h1)).symm
              rw [← hCEq, vkAlg_bv64_mul32 (i := k)]
              exact hArrF.2 k.toNat hKLtS)
          intro m1 hm1
          sym => fsteps_nogrp; ftactic =>
          refine ⟨gK.set (jBv.toNat * outSu + k.toNat) { sfvCs[k.toNat]'hKLtS with pad := 0 },
            by simp [hGLenK], fun jj kk hjk hkk h => ?_,
            ⟨fun jj kk hjj hkk => ?_, fun kk hkk => ?_⟩, fperm% hm1⟩
          · by_cases hEq : jj * outSu + kk = jBv.toNat * outSu + k.toNat
            · simp only [hEq, List.getElem_set_self]
              exact vkAlgNumInArena_zeroPad (hSfvIn _ (List.getElem_mem hKLtS))
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              have hPrevK : jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat) := by
                rcases hjk with h1 | ⟨rfl, h2⟩
                · exact Or.inl h1
                · by_cases hkE : kk = k.toNat
                  · subst hkE; exact absurd rfl hEq
                  · exact Or.inr ⟨rfl, by omega⟩
              exact hGInK jj kk hPrevK hkk (by simp at h; exact h)
          · have hLt : jj * outSu + kk < gK.length := by
              rw [hGLenK]
              have h1 : jj * outSu + kk < (jj + 1) * outSu := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (jj + 1) * outSu ≤ dMax * outSu := Nat.mul_le_mul_right _ (by omega)
              omega
            have hNe : jBv.toNat * outSu + k.toNat ≠ jj * outSu + kk := by
              have h1 : jj * outSu + kk < (jj + 1) * outSu := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (jj + 1) * outSu ≤ jBv.toNat * outSu := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some, List.getElem_set_ne hNe,
              ← Option.getD_some (a := gK[jj * outSu + kk]'hLt) (b := default),
              ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
            exact hGValK.val.1 jj kk hjj hkk
          · have hLt : jBv.toNat * outSu + kk < gK.length := by
              rw [hGLenK]
              have h1 : jBv.toNat * outSu + kk < (jBv.toNat + 1) * outSu := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (jBv.toNat + 1) * outSu ≤ dMax * outSu := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some]
            by_cases hkE : kk = k.toNat
            · subst hkE; rw [List.getElem_set_self, vkAlgNumVal_zeroPad,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hKLtS]),
                Option.getD_some, List.getElem_map]
            · rw [List.getElem_set_ne (by omega),
                ← Option.getD_some (a := gK[jBv.toNat * outSu + kk]'hLt) (b := default),
                ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
              exact hGValK.val.2 kk (by omega)
        · ftactic =>
          have hKGeS : sfvCs.length ≤ k.toNat := by
            have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
          have hZ064 : z0 < 2 ^ 64 := by
            have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
          obtain ⟨o0, o1, o2, o3, ⟨_, _, _, hM1⟩, ⟨_, _, hM2⟩, ⟨_, hM3⟩, hm4⟩ :=
            vk_vc_store_zero_elem_steps (off := z0) hIdxLt hZ064
              (fperm% hmKH.val : (VkAlgNumArrayAt outCPtr gK ⋆ (Eq mSfv ⋆ F)) mlK)
          obtain ⟨hLdO1, hLdSu1⟩ := hLdOF (fperm% hM1 : (F ⋆ _) _)
          obtain ⟨hLdO2, hLdSu2⟩ := hLdOF (fperm% hM2 : (F ⋆ _) _)
          obtain ⟨hLdO3, hLdSu3⟩ := hLdOF (fperm% hM3 : (F ⋆ _) _)
          have hm4H : VkAlgHide _ := ⟨hm4⟩; clear hm4 hM1 hM2 hM3
          apply vkAlg_wp_load64 hLdOCK; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdOSuK; sym => fsteps_nogrp; ftactic =>
          (try dsimp only)
          rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv, hZ0Eq]
          apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdO1; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSu1; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv]
          apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdO2; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSu2; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv]
          apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdO3; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSu3; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv]
          apply vkAlg_wp_store64_imm o3
          apply hJif
          refine ⟨gK.set (jBv.toNat * outSu + k.toNat) ⟨z0, 0, 0, 0⟩, by simp [hGLenK],
            fun jj kk hjk hkk h => ?_,
            ⟨fun jj kk hjj hkk => ?_, fun kk hkk => ?_⟩, fperm% hm4H.val⟩
          · by_cases hEq : jj * outSu + kk = jBv.toNat * outSu + k.toNat
            · simp only [hEq, List.getElem_set_self]
              exact vk_vc_zero_in_arena hWf hZ0Le
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              have hPrevK : jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat) := by
                rcases hjk with h1 | ⟨rfl, h2⟩
                · exact Or.inl h1
                · by_cases hkE : kk = k.toNat
                  · subst hkE; exact absurd rfl hEq
                  · exact Or.inr ⟨rfl, by omega⟩
              exact hGInK jj kk hPrevK hkk (by simp at h; exact h)
          · have hLt : jj * outSu + kk < gK.length := by
              rw [hGLenK]
              have h1 : jj * outSu + kk < (jj + 1) * outSu := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (jj + 1) * outSu ≤ dMax * outSu := Nat.mul_le_mul_right _ (by omega)
              omega
            have hNe : jBv.toNat * outSu + k.toNat ≠ jj * outSu + kk := by
              have h1 : jj * outSu + kk < (jj + 1) * outSu := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (jj + 1) * outSu ≤ jBv.toNat * outSu := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some, List.getElem_set_ne hNe,
              ← Option.getD_some (a := gK[jj * outSu + kk]'hLt) (b := default),
              ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
            exact hGValK.val.1 jj kk hjj hkk
          · have hLt : jBv.toNat * outSu + kk < gK.length := by
              rw [hGLenK]
              have h1 : jBv.toNat * outSu + kk < (jBv.toNat + 1) * outSu := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (jBv.toNat + 1) * outSu ≤ dMax * outSu := Nat.mul_le_mul_right _ (by omega)
              omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some]
            by_cases hkE : kk = k.toNat
            · subst hkE; rw [List.getElem_set_self,
                (vkAlgNumVal_eq_zero_iff (vk_vc_zero_in_arena hWf hZ0Le).2).mpr rfl,
                List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by simp; omega), Option.getD_none]
            · rw [List.getElem_set_ne (by omega),
                ← Option.getD_some (a := gK[jBv.toNat * outSu + kk]'hLt) (b := default),
                ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
              exact hGValK.val.2 kk (by omega)
    ftactic =>
    exact hAfter gK mlK hGLenK (fun jj kk hjj hkk h =>
      hGInK jj kk (if hE : jj = jBv.toNat then Or.inr ⟨hE, by omega⟩
        else Or.inl (by omega)) hkk h) hGValK.val.1
      (fun kk hkk => hGValK.val.2 kk (by omega)) hmKH.val


#assert_std3 eCAdd
#assert_std3 eCIdx32
#assert_std3 eCChkRc
#assert_std3 eCTrimRow
#assert_std3 eCCopyRowToPv
#assert_std3 eCCopySfvToUc
#assert_std3 eCFillRowOut
#assert_std3 vk_vc_zero_in_arena
#assert_std3 vk_vc_scr_nums
#assert_std3 vk_vc_scr_polys
#assert_std3 vk_vc_scr_bivs
#assert_std3 vk_vc_pair_split
#assert_std3 vk_vc_pair_join
#assert_std3 vk_vc_pair_split_off
#assert_std3 vk_vc_pair_join_off
#assert_std3 vk_vc_p16_split
#assert_std3 vk_vc_p12_join
#assert_std3 vk_vc_poly1_freeze
#assert_std3 vk_vc_poly2_grid_freeze
#assert_std3 vk_vc_row_eq_range
#assert_std3 vk_vc_mul_congr_left
#assert_std3 vk_vc_gcd_ne_nil
#assert_std3 vk_vc_prim_ne_nil
#assert_std3 vk_vc_poly1_norm_ne_of_top
#assert_std3 vk_vc_arr4_to_wordSlots
#assert_std3 vk_vc_numRoArr_lift
#assert_std3 vk_vc_numArr_freeze
#assert_std3 vk_vc_wp_init3_poly1
#assert_std3 vk_vc_poly1_init_nil
#assert_std3 vk_vc_wp_init3_poly1_nil
#assert_std3 vk_vc_poly1_zero_ok
#assert_std3 vk_vc_wp_copy_into_arr
#assert_std3 vk_vc_store_zero_elem_steps
#assert_std3 vk_vc_call_newton_chk
#assert_std3 vk_vc_call_prim_chk
#assert_std3 vk_vc_call_gcd_chk
#assert_std3 vk_vc_call_divex_chk
#assert_std3 vk_vc_pv_eq_hrow
#assert_std3 vk_vc_ucont_trim_row_wp
#assert_std3 vk_vc_ucont_copy_row_to_pv_wp
#assert_std3 vk_vc_ucont_copy_sfv_to_uc_wp
#assert_std3 vk_vc_ucont_fill_row_wp

end LeanQbe.T.Examples.BRep.Proofs
