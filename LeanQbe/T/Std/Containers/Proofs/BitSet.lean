/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.BitSet
public import LeanQbe.T.Std.Containers.Spec.BitSet
public import LeanQbe.T.Std.Containers.Proofs.BitSetBase
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Std.Containers.Proofs.ExecKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# `C0BitSet` WP Proofs, `ModuleOk`, `NativeProc`, `Spec6At` (`Std/Containers/Proofs/BitSet.lean`)

Kernel-checked (`set_option framecalc.check true`, `<= std3`) weakest-precondition proofs for all
12 functions of `c0BitSetMod`, plus `c0BitSetMod_moduleOk`, `c0BitSetUnit`, `c0BitSetExecProc`
(`NativeProc`), and `c0BitSetFi6Spec6` (`Spec6At`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.Containers.Proofs.BitSet

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Native
open LeanQbe.T.Std.Containers.Src.BitSet
open LeanQbe.T.Std.Containers.Spec.ExecCommon
open LeanQbe.T.Std.Containers.Spec.BitSet
open LeanQbe.T.Std.Containers.Proofs.ExecKit

/-! ## 1. `exec` Loop Prefix Invariants & Word-Tail Frame Helpers -/

private def bsStepPair (st : List Bool × List Bool) (code arg : BitVec 64) :
    (List Bool × List Bool) × BitVec 64 :=
  let r := bitsetExecStep st.1 st.2 code arg
  ((r.1, r.2.1), r.2.2)

private abbrev execPrefix (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    BitVec 64 × (List Bool × List Bool) :=
  execPrefixGen (List.replicate 256 false, List.replicate 256 false) bsStepPair ops k

private theorem bitsetExecStep_length (bs1 bs2 : List Bool) (code arg : BitVec 64)
    (h1 : bs1.length ≤ 256) (h2 : bs2.length ≤ 256) :
    (bitsetExecStep bs1 bs2 code arg).1.length ≤ 256 ∧
    (bitsetExecStep bs1 bs2 code arg).2.1.length ≤ 256 := by
  unfold bitsetExecStep
  by_cases c0 : code == 0#64
  · rw [ite_eq_left c0]; simp [bsSet_length, h1, h2]
  · rw [ite_eq_right c0]
    by_cases c1 : code == 1#64
    · rw [ite_eq_left c1]; simp [bsClr_length, h1, h2]
    · rw [ite_eq_right c1]
      by_cases c2 : code == 2#64
      · rw [ite_eq_left c2]; simp [h1, h2]
      · rw [ite_eq_right c2]
        by_cases c3 : code == 3#64
        · rw [ite_eq_left c3]; simp [h1, h2]
        · rw [ite_eq_right c3]
          by_cases c4 : code == 4#64
          · rw [ite_eq_left c4]; simp [h1, h2]
          · rw [ite_eq_right c4]
            by_cases c5 : code == 5#64
            · rw [ite_eq_left c5]; simp [bsSet_length, h1, h2]
            · rw [ite_eq_right c5]
              by_cases c6 : code == 6#64
              · rw [ite_eq_left c6]
                by_cases heq : bs1.length = bs2.length
                · simp [beq_iff_eq.mpr heq, bsUnion_length heq, h1, h2]
                · simp [mt beq_iff_eq.mp heq, h1, h2]
              · rw [ite_eq_right c6]
                by_cases c7 : code == 7#64
                · rw [ite_eq_left c7]
                  by_cases heq : bs1.length = bs2.length
                  · simp [beq_iff_eq.mpr heq, bsInter_length heq, h1, h2]
                  · simp [mt beq_iff_eq.mp heq, h1, h2]
                · rw [ite_eq_right c7]
                  by_cases c8 : code == 8#64
                  · rw [ite_eq_left c8]; simp [List.length_replicate, h1, h2]
                  · rw [ite_eq_right c8]
                    have hmod : (arg &&& 255#64).toNat < 256 := by
                      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
                        Nat.and_two_pow_sub_one_eq_mod]
                      exact Nat.mod_lt _ (by decide)
                    simp only [List.length_replicate]
                    omega

private theorem execPrefix_length (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    (execPrefix ops k).2.1.length ≤ 256 ∧ (execPrefix ops k).2.2.length ≤ 256 :=
  execPrefixGen_inv (fun st => st.1.length ≤ 256 ∧ st.2.length ≤ 256)
    (List.replicate 256 false, List.replicate 256 false) bsStepPair
    (by simp only [List.length_replicate]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ h => bitsetExecStep_length _ _ _ _ h.1 h.2) ops k

private theorem execBitSetLoop_eq_prefix (ops : List (BitVec 64 × BitVec 64)) :
    execBitSetLoop ops 0 0#64 (List.replicate 256 false) (List.replicate 256 false) =
      execPrefix ops ops.length :=
  execLoopGen_eq_prefix (List.replicate 256 false, List.replicate 256 false) bsStepPair
    (fun xs oi acc st => execBitSetLoop xs oi acc st.1 st.2)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ops

private theorem numWords_le4_of_le256 {n : Nat} (h : n ≤ 256) : numWords n ≤ 4 := by
  simp [numWords]; omega

private theorem bitSet_at_word_tail_elim {pBs w1 : BitVec 64} {bs : List Bool}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 256)
    (hm : (BitSet.At pBs w1 bs ⋆ region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
      (32 - 8 * numWords bs.length) ⋆ R) m) :
    (region pBs 24 ⋆ region w1 32 ⋆ R) m := by
  have hm' : (BitSet.At pBs w1 bs ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨_, ws, hmatch, hm0⟩ := bitSet_at_elim hm'
  have hnw : ws.length = numWords bs.length := hmatch.2.1
  have hnw4 := numWords_le4_of_le256 hlen
  let hdr : C0BitSet :=
    { words := w1, nbits := BitVec.ofNat 64 bs.length, nwords := BitVec.ofNat 64 ws.length }
  have hreg1 : ∀ f, bytes pBs hdr.toBytes f → region pBs 24 f :=
    fun _ hf => by simpa [hdr, C0BitSet.toBytes_length] using bytes_to_region hf
  have hreg2 : ∀ f, array (t := i64) w1 ws f → region w1 (8 * numWords bs.length) f := by
    intro f hf
    rw [← hnw]
    have hf64 : array64 w1 ws f := by rwa [array64_eq_array]
    exact array64_to_region_len rfl (by omega) hf64
  have hA : (bytes pBs hdr.toBytes ⋆ (array (t := i64) w1 ws ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R))) m := sep_cast hm0 (by ac_rfl)
  have hB1 : (bytes pBs hdr.toBytes ⋆ (region w1 (8 * numWords bs.length) ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R))) m :=
    sep_mono_r (fun _ h => sep_mono hreg2 h) hA
  have hB2 : (region pBs 24 ⋆ (region w1 (8 * numWords bs.length) ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R))) m :=
    sep_mono hreg1 hB1
  have hB : (region pBs 24 ⋆
      ((region w1 (8 * numWords bs.length) ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
          (32 - 8 * numWords bs.length)) ⋆ R)) m := sep_cast hB2 (by ac_rfl)
  rw [region_merge_eq (by omega) (by decide : 32 ≤ 2 ^ 64)] at hB
  exact sep_cast hB (by ac_rfl)

private theorem region32_split_init {pBs w1 : BitVec 64} {nb : Nat} (hnb : nb ≤ 256)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region pBs 24 ⋆ region w1 32 ⋆ R) m) :
    ∃ hdr ws, hdr.length = C0BitSet.sizeof ∧ ws.length = numWords nb ∧
      (bytes pBs hdr ⋆ array (t := i64) w1 ws ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆ R) m := by
  have hnw4 := numWords_le4_of_le256 hnb
  have hsplit : region w1 32 = (region w1 (8 * numWords nb) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb)) :=
    region_split_eq (by omega) (by decide)
  have hm0 : (region pBs 24 ⋆ (region w1 32 ⋆ R)) m := sep_cast hm (by ac_rfl)
  obtain ⟨hdr, hhdr, hm1⟩ := region_to_bytes_frame hm0
  rw [hsplit] at hm1
  have hm2 : (region w1 (8 * numWords nb) ⋆
      (bytes pBs hdr ⋆ region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆
        R)) m := sep_cast hm1 (by ac_rfl)
  obtain ⟨ws, hws, hm3⟩ := region_to_array64_frame (numWords nb) (by omega) hm2
  exact ⟨hdr, ws, hhdr, hws, sep_cast hm3 (by ac_rfl)⟩

/-! ## 2. Driver Step, `c0_bitset_exec`, & `c0_bitset_fi6` WP Proofs -/

private theorem c0_bitset_exec_step_wp (Γ : Env)
    (hInit : Γ.Has "c0_bitset_init" c0BitSetInitSpec)
    (hClear : Γ.Has "c0_bitset_clear" c0BitSetClearSpec)
    (hTest : Γ.Has "c0_bitset_test" c0BitSetTestSpec)
    (hSet : Γ.Has "c0_bitset_set" c0BitSetSetSpec)
    (hClr : Γ.Has "c0_bitset_clr" c0BitSetClrSpec)
    (hCount : Γ.Has "c0_bitset_count" c0BitSetCountSpec)
    (hNext : Γ.Has "c0_bitset_next_set" c0BitSetNextSetSpec)
    (hUnion : Γ.Has "c0_bitset_union" c0BitSetUnionSpec)
    (hInter : Γ.Has "c0_bitset_inter" c0BitSetInterSpec)
    (pBs1 w1 pBs2 w2 code arg : BitVec 64)
    (bs1 bs2 : List Bool) (hbs1 : bs1.length ≤ 256) (hbs2 : bs2.length ≤ 256)
    (R : Mem 64 → Prop) (m : Mem 64) {rs : List Ty} (Q : Post rs) (X : XPost) (J : Cont [i64])
    (hm : (BitSet.At pBs1 w1 bs1 ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length)) (32 - 8 * numWords bs1.length) ⋆
      BitSet.At pBs2 w2 bs2 ⋆
      region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R) m)
    (hQ : ∀ m',
      let st := bitsetExecStep bs1 bs2 code arg
      (BitSet.At pBs1 w1 st.1 ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords st.1.length)) (32 - 8 * numWords st.1.length) ⋆
        BitSet.At pBs2 w2 st.2.1 ⋆
        region (w2 + BitVec.ofNat 64 (8 * numWords st.2.1.length))
          (32 - 8 * numWords st.2.1.length) ⋆ R) m' →
      J (st.2.2, ()) m') :
    wp Γ Q X
      (.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst)
          (.call "c0_bitset_set" (as := [i64, i64]) (bs := [i64])
            (Arg.var pBs1, Arg.var arg, ()) fun r => .jump J (Arg.var r.fst, ()))
          (.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => .jump J (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 1, ())⟩
              fun p =>
              .jnz (Arg.var p.fst)
                (.call "c0_bitset_clr" (as := [i64, i64]) (bs := [i64])
                  (Arg.var pBs1, Arg.var arg, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                (.group (fun _ =>
                    Blocks.cons (fun (p : Tup Val [i64]) => .jump Js.fst (Arg.var p.fst, ()))
                      Blocks.nil) fun Js =>
                  .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp), (Arg.var code, Arg.imm 2, ())⟩
                    fun p =>
                    .jnz (Arg.var p.fst)
                      (.call "c0_bitset_test" (as := [i64, i64]) (bs := [i64])
                        (Arg.var pBs1, Arg.var arg, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                      (.group (fun _ =>
                          Blocks.cons (fun (p : Tup Val [i64]) =>
                            .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                        .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                            (Arg.var code, Arg.imm 3, ())⟩ fun p =>
                          .jnz (Arg.var p.fst)
                            (.call "c0_bitset_count" (as := [i64]) (bs := [i64])
                              (Arg.var pBs1, ()) fun r => .jump Js.fst (Arg.var r.fst, ()))
                            (.group (fun _ =>
                                Blocks.cons (fun (p : Tup Val [i64]) =>
                                  .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                              .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                  (Arg.var code, Arg.imm 4, ())⟩ fun p =>
                                .jnz (Arg.var p.fst)
                                  (.call "c0_bitset_next_set" (as := [i64, i64]) (bs := [i64])
                                    (Arg.var pBs1, Arg.var arg, ()) fun r =>
                                    .jump Js.fst (Arg.var r.fst, ()))
                                  (.group (fun _ =>
                                      Blocks.cons (fun (p : Tup Val [i64]) =>
                                        .jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                    .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                        (Arg.var code, Arg.imm 5, ())⟩ fun p =>
                                      .jnz (Arg.var p.fst)
                                        (.call "c0_bitset_set" (as := [i64, i64]) (bs := [i64])
                                          (Arg.var pBs2, Arg.var arg, ()) fun r =>
                                          .jump Js.fst (Arg.var r.fst, ()))
                                        (.group (fun _ =>
                                            Blocks.cons (fun (p : Tup Val [i64]) =>
                                              .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                            fun Js =>
                                          .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                              (Arg.var code, Arg.imm 6, ())⟩ fun p =>
                                            .jnz (Arg.var p.fst)
                                              (.call "c0_bitset_union" (as := [i64, i64])
                                                (bs := [i64]) (Arg.var pBs1, Arg.var pBs2, ())
                                                fun r => .jump Js.fst (Arg.var r.fst, ()))
                                              (.group (fun _ =>
                                                  Blocks.cons (fun (p : Tup Val [i64]) =>
                                                    .jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                                  fun Js =>
                                                .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool (by simp),
                                                    (Arg.var code, Arg.imm 7, ())⟩ fun p =>
                                                  .jnz (Arg.var p.fst)
                                                    (.call "c0_bitset_inter" (as := [i64, i64])
                                                      (bs := [i64]) (Arg.var pBs1, Arg.var pBs2, ())
                                                      fun r => .jump Js.fst (Arg.var r.fst, ()))
                                                    (.group (fun _ =>
                                                        Blocks.cons (fun (p : Tup Val [i64]) =>
                                                          .jump Js.fst (Arg.var p.fst, ()))
                                                          Blocks.nil) fun Js =>
                                                      .let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool
                                                          (by simp), (Arg.var code, Arg.imm 8, ())⟩
                                                          fun p =>
                                                        .jnz (Arg.var p.fst)
                                                          (.call "c0_bitset_clear" (as := [i64])
                                                            (bs := []) (Arg.var pBs1, ()) fun _ =>
                                                            .jump Js.fst (Arg.imm 1, ()))
                                                          (.let_ ⟨OpCode.and i64,
                                                              (Arg.var arg, Arg.imm 255, ())⟩
                                                              fun pnb =>
                                                            .call "c0_bitset_init"
                                                              (as := [i64, i64, i64]) (bs := [i64])
                                                              (Arg.var pBs1, Arg.var w1,
                                                                Arg.var pnb.fst, ()) fun r =>
                                                              .call "c0_bitset_init"
                                                                (as := [i64, i64, i64])
                                                                (bs := [i64]) (Arg.var pBs2,
                                                                  Arg.var w2, Arg.var pnb.fst, ())
                                                                fun _ => .jump Js.fst
                                                                  (Arg.var r.fst, ())))))))))))
      m := by
  let R1 := region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
      (32 - 8 * numWords bs1.length) ⋆ BitSet.At pBs2 w2 bs2 ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
  let R12 := region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
      (32 - 8 * numWords bs1.length) ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
  have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := sep_cast hm (by dsimp only [R1]; ac_rfl)
  by_cases h0 : code = 0#64
  · subst h0
    simp only [bitsetExecStep, beq_self_eq_true, ↓reduceIte, bsSet_length] at hQ ⊢
    clear hm; sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, c0BitSetSetSpec]
      refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
      rw [wp_jump]; exact hQ m' (sep_cast hm' (by dsimp only [R1]; ac_rfl))
  · by_cases h1 : code = 1#64
    · subst h1
      simp only [bitsetExecStep, show (1#64 == 0#64) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bsClr_length] at hQ ⊢
      clear hm; sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hClr; dsimp only [vals, Arg.val, c0BitSetClrSpec]
        refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
        sym => fsteps; ftactic => exact sep_cast hm' (by dsimp only [R1]; ac_rfl)
    · by_cases h2 : code = 2#64
      · subst h2
        simp only [bitsetExecStep, show (2#64 == 0#64) = false by decide,
          show (2#64 == 1#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte] at hQ ⊢
        clear hm; sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hTest; dsimp only [vals, Arg.val, c0BitSetTestSpec]
          refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
          sym => fsteps; ftactic => exact sep_cast hm' (by dsimp only [R1]; ac_rfl)
      · by_cases h3 : code = 3#64
        · subst h3
          simp only [bitsetExecStep, show (3#64 == 0#64) = false by decide,
            show (3#64 == 1#64) = false by decide, show (3#64 == 2#64) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
          clear hm; sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0BitSetCountSpec]
            refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
            sym => fsteps; ftactic => exact sep_cast hm' (by dsimp only [R1]; ac_rfl)
        · by_cases h4 : code = 4#64
          · subst h4
            simp only [bitsetExecStep, show (4#64 == 0#64) = false by decide,
              show (4#64 == 1#64) = false by decide, show (4#64 == 2#64) = false by decide,
              show (4#64 == 3#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte] at hQ ⊢
            clear hm; sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val, c0BitSetNextSetSpec]
              refine ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
              sym => fsteps; ftactic => exact sep_cast hm' (by dsimp only [R1]; ac_rfl)
          · by_cases h5 : code = 5#64
            · subst h5
              simp only [bitsetExecStep, show (5#64 == 0#64) = false by decide,
                show (5#64 == 1#64) = false by decide, show (5#64 == 2#64) = false by decide,
                show (5#64 == 3#64) = false by decide, show (5#64 == 4#64) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bsSet_length] at hQ ⊢
              let R2 := BitSet.At pBs1 w1 bs1 ⋆
                region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
                  (32 - 8 * numWords bs1.length) ⋆
                region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
                  (32 - 8 * numWords bs2.length) ⋆ R
              have hm2 : (BitSet.At pBs2 w2 bs2 ⋆ R2) m := sep_cast hm (by dsimp only [R2]; ac_rfl)
              clear hm hm1; sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, c0BitSetSetSpec]
                refine ⟨w2, bs2, R2, hm2, fun m' hm' => ?_⟩
                sym => fsteps; ftactic => exact sep_cast hm' (by dsimp only [R2]; ac_rfl)
            · have hm12 : (BitSet.At pBs1 w1 bs1 ⋆ BitSet.At pBs2 w2 bs2 ⋆ R12) m :=
                sep_cast hm (by dsimp only [R12]; ac_rfl)
              by_cases h6 : code = 6#64
              · subst h6
                simp only [bitsetExecStep, show (6#64 == 0#64) = false by decide,
                  show (6#64 == 1#64) = false by decide, show (6#64 == 2#64) = false by decide,
                  show (6#64 == 3#64) = false by decide, show (6#64 == 4#64) = false by decide,
                  show (6#64 == 5#64) = false by decide, beq_self_eq_true, Bool.false_eq_true,
                  ↓reduceIte] at hQ ⊢
                clear hm hm1; sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hUnion; dsimp only [vals, Arg.val, c0BitSetUnionSpec]
                  refine ⟨w1, w2, bs1, bs2, R12, hm12, fun m' hm' => ?_⟩
                  sym => fsteps; ftactic =>
                    try rw [wp_jump]
                    by_cases heql : bs1.length = bs2.length
                    · simp only [beq_iff_eq.mpr heql, ↓reduceIte, bsUnion_length heql] at hm' hQ ⊢
                      exact hQ m' (sep_cast hm' (by dsimp only [R12]; ac_rfl))
                    · simp only [mt beq_iff_eq.mp heql, Bool.false_eq_true, ↓reduceIte] at hm' hQ ⊢
                      exact hQ m' (sep_cast hm' (by dsimp only [R12]; ac_rfl))
              · by_cases h7 : code = 7#64
                · subst h7
                  simp only [bitsetExecStep, show (7#64 == 0#64) = false by decide,
                    show (7#64 == 1#64) = false by decide, show (7#64 == 2#64) = false by decide,
                    show (7#64 == 3#64) = false by decide, show (7#64 == 4#64) = false by decide,
                    show (7#64 == 5#64) = false by decide, show (7#64 == 6#64) = false by decide,
                    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                  clear hm hm1; sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hInter
                    dsimp only [vals, Arg.val, c0BitSetInterSpec]
                    refine ⟨w1, w2, bs1, bs2, R12, hm12, fun m' hm' => ?_⟩
                    sym => fsteps; ftactic =>
                      try rw [wp_jump]
                      by_cases heql : bs1.length = bs2.length
                      · simp only [beq_iff_eq.mpr heql, ↓reduceIte, bsInter_length heql] at hm' hQ ⊢
                        exact hQ m' (sep_cast hm' (by dsimp only [R12]; ac_rfl))
                      · simp only [mt beq_iff_eq.mp heql, Bool.false_eq_true, ↓reduceIte]
                          at hm' hQ ⊢
                        exact hQ m' (sep_cast hm' (by dsimp only [R12]; ac_rfl))
                · clear hm12
                  by_cases h8 : code = 8#64
                  · subst h8
                    simp only [bitsetExecStep, show (8#64 == 0#64) = false by decide,
                      show (8#64 == 1#64) = false by decide, show (8#64 == 2#64) = false by decide,
                      show (8#64 == 3#64) = false by decide, show (8#64 == 4#64) = false by decide,
                      show (8#64 == 5#64) = false by decide, show (8#64 == 6#64) = false by decide,
                      show (8#64 == 7#64) = false by decide, beq_self_eq_true,
                      Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                    clear hm
                    obtain ⟨_, ws1, hmMatch1, hm_sep⟩ := bitSet_at_elim hm1
                    clear hm1
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hClear
                      dsimp only [vals, Arg.val, c0BitSetClearSpec]
                      refine ⟨w1, bs1.length, ws1, R1, by omega, hmMatch1.2.1, hm_sep,
                        fun m' hm' => ?_⟩
                      clear hm_sep; sym => fsteps; ftactic =>
                        simp only [List.length_replicate]
                        exact sep_cast hm' (by dsimp only [R1]; ac_rfl)
                  · clear hm1
                    simp only [bitsetExecStep, mt beq_iff_eq.mp h0, mt beq_iff_eq.mp h1,
                      mt beq_iff_eq.mp h2, mt beq_iff_eq.mp h3, mt beq_iff_eq.mp h4,
                      mt beq_iff_eq.mp h5, mt beq_iff_eq.mp h6, mt beq_iff_eq.mp h7,
                      mt beq_iff_eq.mp h8, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
                    let nb := (arg &&& 255#64).toNat
                    have hnb : nb < 256 := by
                      dsimp [nb]; change (arg.toNat &&& 255) < 256
                      rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
                      exact Nat.mod_lt _ (by decide)
                    have hm_reg1 := bitSet_at_word_tail_elim (pBs := pBs1) (w1 := w1) (bs := bs1)
                      (R := BitSet.At pBs2 w2 bs2 ⋆
                        region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
                          (32 - 8 * numWords bs2.length) ⋆ R)
                      hbs1 (sep_cast hm (by ac_rfl))
                    clear hm
                    have hm_reg2 := bitSet_at_word_tail_elim (pBs := pBs2) (w1 := w2) (bs := bs2)
                      (R := region pBs1 24 ⋆ region w1 32 ⋆ R)
                      hbs2 (sep_cast hm_reg1 (by ac_rfl))
                    clear hm_reg1
                    obtain ⟨hdr1, ws1, hhdr1, hws1, hm_i1⟩ :=
                      region32_split_init (pBs := pBs1) (w1 := w1) (nb := nb)
                        (R := region pBs2 24 ⋆ region w2 32 ⋆ R) (by omega)
                        (sep_cast hm_reg2 (by ac_rfl))
                    clear hm_reg2
                    let Ri1 := region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                        (32 - 8 * numWords nb) ⋆ region pBs2 24 ⋆ region w2 32 ⋆ R
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hInit
                      dsimp only [vals, Arg.val, c0BitSetInitSpec]
                      refine ⟨Nat.lt_trans hnb (by decide), hdr1, ws1, Ri1, hhdr1, hws1,
                        sep_cast hm_i1 (by dsimp only [Ri1]; ac_rfl), fun m1 hm1 => ?_⟩
                      clear hm_i1
                      obtain ⟨hdr2, ws2, hhdr2, hws2, hm_i2⟩ :=
                        region32_split_init (pBs := pBs2) (w1 := w2) (nb := nb)
                          (R := BitSet.At pBs1 w1 (List.replicate nb false) ⋆
                            region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                              (32 - 8 * numWords nb) ⋆ R) (by omega)
                          (sep_cast hm1 (by dsimp only [Ri1]; ac_rfl))
                      clear hm1
                      let Ri2 := region (w2 + BitVec.ofNat 64 (8 * numWords nb))
                          (32 - 8 * numWords nb) ⋆
                        BitSet.At pBs1 w1 (List.replicate nb false) ⋆
                        region (w1 + BitVec.ofNat 64 (8 * numWords nb))
                          (32 - 8 * numWords nb) ⋆ R
                      apply wp_call_of_spec; apply hInit
                      dsimp only [vals, Arg.val, c0BitSetInitSpec]
                      refine ⟨Nat.lt_trans hnb (by decide), hdr2, ws2, Ri2, hhdr2, hws2,
                        sep_cast hm_i2 (by dsimp only [Ri2]; ac_rfl), fun m2 hm2 => ?_⟩
                      clear hm_i2
                      sym => fsteps; ftactic =>
                        simp only [List.length_replicate]
                        exact sep_cast hm2 (by dsimp only [Ri2]; ac_rfl)

/-- WP proof for `c0_bitset_exec`. -/
public theorem c0_bitset_exec_wp (Γ : Env)
    (hInit : Γ.Has "c0_bitset_init" c0BitSetInitSpec)
    (hClear : Γ.Has "c0_bitset_clear" c0BitSetClearSpec)
    (hTest : Γ.Has "c0_bitset_test" c0BitSetTestSpec)
    (hSet : Γ.Has "c0_bitset_set" c0BitSetSetSpec)
    (hClr : Γ.Has "c0_bitset_clr" c0BitSetClrSpec)
    (hCount : Γ.Has "c0_bitset_count" c0BitSetCountSpec)
    (hNext : Γ.Has "c0_bitset_next_set" c0BitSetNextSetSpec)
    (hUnion : Γ.Has "c0_bitset_union" c0BitSetUnionSpec)
    (hInter : Γ.Has "c0_bitset_inter" c0BitSetInterSpec) :
    ∀ (xs : Tup Val c0_bitset_exec.as) (m : Mem 64)
      (Q : Post c0_bitset_exec.rs) (X : XPost),
    c0BitSetExecSpec xs m Q X → Func.wp Γ c0_bitset_exec.body xs m Q X := by
  dsimp only [c0_bitset_exec]
  rintro ⟨opsPtr, opsLen, workPtr, workLen, ⟨⟩⟩ m Q X hSpec
  obtain ⟨h128, opsBytes, opWords, ow0, ow1, Rframe, hnops_bv, hopsLt60, _, hopPair,
    hm_pre, hFinish⟩ := exec_preamble_carve (by decide) (by decide) hSpec
  let ops := decodeOpPairs opsBytes
  rw [show 128 - 16 = 112 from rfl, exec_dual_bitset_split workPtr] at hm_pre
  let Rtail0 : Mem 64 → Prop :=
    array (t := i64) workPtr [ow0, ow1] ⋆ array (t := i64) opsPtr opWords ⋆ Rframe
  obtain ⟨hdr1, ws1, hhdr1, hws1, hm_bs1⟩ :=
    region32_split_init (pBs := workPtr + 16#64) (w1 := workPtr + 64#64)
      (nb := 256) (by decide)
      (R := region (workPtr + 40#64) 24 ⋆ region (workPtr + 96#64) 32 ⋆ Rtail0)
      (sep_cast hm_pre (by dsimp only [Rtail0]; ac_rfl))
  clear hm_pre
  let Rinit1 := region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords 256))
      (32 - 8 * numWords 256) ⋆ region (workPtr + 40#64) 24 ⋆
    region (workPtr + 96#64) 32 ⋆ Rtail0
  unfold Func.wp c0_bitset_exec_body
  sym =>
    fsteps
    · tactic =>
        apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0BitSetInitSpec]
        refine ⟨by decide, hdr1, ws1, Rinit1, hhdr1, hws1,
          by dsimp only [Rinit1, Rtail0] at *; framecalc, fun m1 hm1 => ?_⟩
        clear hm_bs1
        dsimp only [Rinit1] at hm1
        simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide, region_zero] at hm1
        obtain ⟨hdr2, ws2, hhdr2, hws2, hm_bs2⟩ :=
          region32_split_init (pBs := workPtr + 40#64) (w1 := workPtr + 96#64)
            (nb := 256) (by decide) (m := m1)
            (R := BitSet.At (workPtr + 16#64) (workPtr + 64#64) (List.replicate 256 false) ⋆ Rtail0)
            (by dsimp only [Rtail0] at *; framecalc)
        clear hm1
        let Rinit2 := region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords 256))
            (32 - 8 * numWords 256) ⋆
          BitSet.At (workPtr + 16#64) (workPtr + 64#64) (List.replicate 256 false) ⋆ Rtail0
        apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, c0BitSetInitSpec]
        refine ⟨by decide, hdr2, ws2, Rinit2, hhdr2, hws2,
          by dsimp only [Rinit2, Rtail0] at *; framecalc, fun m2 hm2 => ?_⟩
        clear hm_bs2
        refine wp_while_record
          (ts := [i64, i64]) (α := Nat)
          (fun oi => ((execPrefix ops oi).1, BitVec.ofNat 64 oi, ()))
          (fun oi => ops.length - oi)
          (fun oi => oi ≤ ops.length)
          (fun oi =>
            let st := execPrefix ops oi
            BitSet.At (workPtr + 16#64) (workPtr + 64#64) st.2.1 ⋆
            region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords st.2.1.length))
              (32 - 8 * numWords st.2.1.length) ⋆
            BitSet.At (workPtr + 40#64) (workPtr + 96#64) st.2.2 ⋆
            region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords st.2.2.length))
              (32 - 8 * numWords st.2.2.length) ⋆ Rtail0)
          emp
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              rw [show BitVec.toNat (256 : BitVec 64) = 256 from rfl] at hm2
              dsimp only [Rinit2] at hm2
              simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide,
                region_zero] at hm2
              have hj := hJ 0 m2 (Nat.zero_le _) (by
                dsimp only [execPrefix, execPrefixGen, Rtail0] at hm2 ⊢
                rw [List.length_replicate, sep_emp]
                simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide, region_zero]
                framecalc)
              dsimp only [execPrefix, execPrefixGen] at hj
              exact hj
        · intro J oi ml hoi hml ih
          rw [sep_emp] at hml
          by_cases hdone : ops.length ≤ oi
          · have heq : oi = ops.length := by omega
            subst heq
            let stFinal := execPrefix ops ops.length
            let Rcnt := region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.1.length))
                (32 - 8 * numWords stFinal.2.1.length) ⋆
              BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
              region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                (32 - 8 * numWords stFinal.2.2.length) ⋆ Rtail0
            have hml' : (BitSet.At (workPtr + 16#64) (workPtr + 64#64) stFinal.2.1 ⋆ Rcnt) ml :=
              sep_cast hml (by dsimp only [stFinal, Rcnt]; ac_rfl)
            clear hml
            sym =>
              fsteps
              · tactic =>
                  rename_i hc; exact False.elim (exec_loop_done_contra hnops_bv hopsLt60 hc)
              · ftactic =>
                  apply wp_call_of_spec; apply hCount; dsimp only [vals, Arg.val, c0BitSetCountSpec]
                  refine ⟨workPtr + 64#64, stFinal.2.1, Rcnt, hml', fun m3 hm3 => ?_⟩
                  clear hml'
                  have hst_len := execPrefix_length ops ops.length
                  have hm3' : (array (t := i64) workPtr [ow0, ow1] ⋆
                      (BitSet.At (workPtr + 16#64) (workPtr + 64#64) stFinal.2.1 ⋆
                       region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.1.length))
                         (32 - 8 * numWords stFinal.2.1.length) ⋆
                       BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
                       region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                         (32 - 8 * numWords stFinal.2.2.length) ⋆
                       array (t := i64) opsPtr opWords ⋆ Rframe)) m3 :=
                    sep_cast hm3 (by dsimp only [Rcnt, Rtail0]; ac_rfl)
                  clear hm3
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i ms hm_stored
                      clear hm3'
                      have hm_regA := bitSet_at_word_tail_elim
                        (pBs := workPtr + 16#64) (w1 := workPtr + 64#64) (bs := stFinal.2.1)
                        (R := array (t := i64) workPtr
                          [stFinal.1, BitVec.ofNat 64 (bsCount stFinal.2.1)] ⋆
                          BitSet.At (workPtr + 40#64) (workPtr + 96#64) stFinal.2.2 ⋆
                          region (workPtr + 96#64 +
                              BitVec.ofNat 64 (8 * numWords stFinal.2.2.length))
                            (32 - 8 * numWords stFinal.2.2.length) ⋆
                          array (t := i64) opsPtr opWords ⋆ Rframe) (m := ms)
                        hst_len.1 (by dsimp only [stFinal] at *; framecalc)
                      clear hm_stored
                      have hm_regB := bitSet_at_word_tail_elim
                        (pBs := workPtr + 40#64) (w1 := workPtr + 96#64) (bs := stFinal.2.2)
                        (R := region (workPtr + 16#64) 24 ⋆ region (workPtr + 64#64) 32 ⋆
                          array (t := i64) workPtr
                            [stFinal.1, BitVec.ofNat 64 (bsCount stFinal.2.1)] ⋆
                          array (t := i64) opsPtr opWords ⋆ Rframe) (m := ms)
                        hst_len.2 (by dsimp only [stFinal] at *; framecalc)
                      clear hm_regA
                      have hmod_eq : execBitSetModel opsBytes =
                          (stFinal.1, BitVec.ofNat 64 (bsCount stFinal.2.1)) := by
                        dsimp only [execBitSetModel]
                        rw [show execBitSetLoop (decodeOpPairs opsBytes) 0 0#64
                            (List.replicate 256 false) (List.replicate 256 false) = stFinal from
                          execBitSetLoop_eq_prefix ops]
                      have hfin := hFinish ms
                      rw [hmod_eq] at hfin
                      apply hfin
                      rw [show 128 - 16 = 112 from rfl, exec_dual_bitset_split workPtr]
                      exact sep_cast hm_regB (by ac_rfl)
          · have hoi_lt : oi < ops.length := by omega
            have hinv_len := execPrefix_length ops oi
            obtain ⟨h0, h1, hc_eq, ha_eq⟩ := hopPair oi hoi_lt
            let Rstep := array (t := i64) workPtr [ow0, ow1] ⋆ Rframe
            have hm_step : (array (t := i64) opsPtr opWords ⋆
                BitSet.At (workPtr + 16#64) (workPtr + 64#64) (execPrefix ops oi).2.1 ⋆
                region (workPtr + 64#64 +
                    BitVec.ofNat 64 (8 * numWords (execPrefix ops oi).2.1.length))
                  (32 - 8 * numWords (execPrefix ops oi).2.1.length) ⋆
                BitSet.At (workPtr + 40#64) (workPtr + 96#64) (execPrefix ops oi).2.2 ⋆
                region (workPtr + 96#64 +
                    BitVec.ofNat 64 (8 * numWords (execPrefix ops oi).2.2.length))
                  (32 - 8 * numWords (execPrefix ops oi).2.2.length) ⋆ Rstep) ml :=
              sep_cast hml (by dsimp only [Rstep, Rtail0]; ac_rfl)
            clear hml
            set_option framecalc.canonAddr false in
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [wp]; intro Js hJs
                  apply @c0_bitset_exec_step_wp Γ hInit hClear hTest hSet hClr hCount hNext hUnion
                    hInter (workPtr + 16#64) (workPtr + 64#64) (workPtr + 40#64) (workPtr + 96#64)
                    (opWords[(BitVec.ofNat 64 oi <<< 1 * 8#64).toNat / 8]'h0)
                    (opWords[((BitVec.ofNat 64 oi <<< 1 + 1#64) * 8#64).toNat / 8]'h1)
                    (execPrefix ops oi).2.1 (execPrefix ops oi).2.2 hinv_len.1 hinv_len.2
                    (array (t := i64) opsPtr opWords ⋆ Rstep) ml [i64] Q X Js.fst
                    (sep_cast hm_step (by ac_rfl))
                  clear hm_step; dsimp only; intro m' hm'
                  apply hJs.1 ((bitsetExecStep _ _ _ _).2.2, ()) m'; dsimp only
                  rw [hc_eq, ha_eq] at hm' ⊢
                  have hsucc := execPrefixGen_succ_of_lt
                    (List.replicate 256 false, List.replicate 256 false) bsStepPair ops hoi_lt
                  t_wp_unfold
                  dsimp only [vals, Arg.val]
                  rw [bv64_succ_of_lt60 hoi_lt hopsLt60]
                  have hpf : (execPrefix ops (oi + 1)).1 =
                      (execPrefix ops oi).1 * 1315423911 ^^^
                        ((bitsetExecStep (execPrefix ops oi).2.1 (execPrefix ops oi).2.2
                          (ops[oi]'hoi_lt).1 (ops[oi]'hoi_lt).2).2.2 +
                          BitVec.ofNat 64 oi * 17 + 1) := by
                    dsimp only [execPrefix, bsStepPair, execAccStep] at hsucc ⊢
                    rw [hsucc]; rfl
                  rw [← hpf]
                  refine ih (oi + 1) m' (by omega) (by omega) ?_
                  rw [sep_emp, hsucc]; dsimp only [bsStepPair]
                  exact sep_cast hm' (by dsimp only [Rstep, Rtail0]; ac_rfl)
              · tactic =>
                  rename_i hc
                  exact False.elim (exec_loop_active_contra hnops_bv hoi_lt hopsLt60 hc)

/-- WP proof for `c0_bitset_fi6`. -/
public theorem c0_bitset_fi6_wp (Γ : Env) (hExec : Γ.Has "c0_bitset_exec" c0BitSetExecSpec) :
    ∀ (xs : Tup Val c0_bitset_fi6.as) (m : Mem 64)
      (Q : Post c0_bitset_fi6.rs) (X : XPost),
    c0BitSetFi6Spec xs m Q X → Func.wp Γ c0_bitset_fi6.body xs m Q X := by
  dsimp only [c0_bitset_fi6]
  rintro ⟨p1, l1, p2, l2, po, outlen, ⟨⟩⟩ m Q X
    ⟨h128, hl2, h16, _, opsBytes, workRem, outTail, R, hl1, hopsLt, hwRem, _, hm, hQ⟩
  unfold Func.wp c0_bitset_fi6_body
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hExec; dsimp only [vals, Arg.val, c0BitSetExecSpec,
        c0ContainerExecSpec]
      refine ⟨h128, hl2, opsBytes, workRem, region po 16 ⋆ region (po + 16#64) outTail ⋆ R,
        hl1, hopsLt, hwRem, sep_cast hm (by ac_rfl), fun m1 hm1 => ?_⟩
      clear hm
      obtain ⟨ow0, ow1, Rf, hm_go, hOut⟩ :=
        fi6_copy_carve (res := execBitSetModel opsBytes) hm1
      clear hm1
      sym =>
        fsteps
        all_goals ftactic =>
          first
          | (exfalso; omega)
          | (rename_i m' hm_fin; clear hm_go; exact hOut m' (sep_cast hm_fin (by ac_rfl)))

/-! ## 3. Segment Certificate, `ModuleOk`, `NativeProc`, & `Spec6At` -/

/-- Segment certificate for `c0BitSet_fns` (`12` functions). -/
public theorem c0BitSetSegCert : SegCert [] c0BitSet_fns Spec.BitSet.specs := by
  intro Γ _ hSat
  dsimp only [TableImpl, c0BitSet_fns, Spec.BitSet.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_swar_popcnt64_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_clear_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_init_wp Γ (has_c0_bitset_clear hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_test_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_set_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_clr_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_count_wp Γ (has_c0_swar_popcnt64 hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_next_set_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_union_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_inter_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_exec_wp Γ
      (has_c0_bitset_init hSat) (has_c0_bitset_clear hSat) (has_c0_bitset_test hSat)
      (has_c0_bitset_set hSat) (has_c0_bitset_clr hSat) (has_c0_bitset_count hSat)
      (has_c0_bitset_next_set hSat) (has_c0_bitset_union hSat) (has_c0_bitset_inter hSat)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_bitset_fi6_wp Γ (has_c0_bitset_exec hSat)⟩

/-- Canonical `ModuleOk` for `c0BitSetMod`. -/
public theorem c0BitSetMod_moduleOk : ModuleOk (Env.ofTable Spec.BitSet.specs) c0BitSetMod :=
  ModuleOk.ofCanonical c0BitSetMod_checkAcyclic (allFns_wf_of_forall c0BitSetMod_fns_wf) rfl
    (fun Γ hSat => c0BitSetSegCert Γ (fun _ h => nomatch h) hSat)

/-- Verified `QbeUnit` for `C0BitSet`. -/
@[expose] public def c0BitSetUnit : Native.QbeUnit where
  mod := c0BitSetMod
  env := Env.ofTable Spec.BitSet.specs
  modOk := c0BitSetMod_moduleOk

/-- Canonical native ABI for `c0_bitset_exec` (`1` read-only ops input, `128` B scratch). -/
@[expose] public def c0BitSetExecAbi : Native.NativeAbi :=
  Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[128] #[(0, 16)]

/-- Decidable native domain guard for `c0_bitset_exec`. -/
@[expose] public def c0BitSetExecDom : Native.NativeDom :=
  fun ins => decide (ins.size = 1) &&
    Native.nativeArenaDom c0BitSetExecAbi Native.maxNativeArenaBytes ins

/-- Native postcondition for `c0_bitset_exec`. -/
@[expose] public def c0BitSetExecPost : Native.NativePost :=
  fun ins obs =>
    let res := execBitSetModel (ins.getD 0 [])
    obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]

public theorem bitsetExecCallSpec :
    Native.QbeCallSpec c0BitSetUnit "c0_bitset_exec"
      c0BitSetExecAbi c0BitSetExecDom c0BitSetExecPost :=
  containerExecCallSpec 128 (by decide) (by decide) execBitSetModel
    c0BitSetUnit c0_bitset_exec
    (by simp [c0BitSetUnit, c0BitSetMod, c0BitSet_fns]) rfl rfl rfl (fun _ => rfl)
    (fun _ _ => Iff.rfl)
    (has_c0_bitset_exec (Env.Sat.ofTable (tbl := Spec.BitSet.specs)
      (Module.fns_namesNodup_of_checkAcyclic c0BitSetMod_checkAcyclic) (fun _ h => h)))

/-- Verified `NativeProc` for `c0_bitset_exec`. -/
@[expose] public def c0BitSetExecProc : Native.NativeProc where
  unit := c0BitSetUnit
  fn := "c0_bitset_exec"
  abi := c0BitSetExecAbi
  dom := c0BitSetExecDom
  post := c0BitSetExecPost
  spec := bitsetExecCallSpec

/-- Precondition for `base = 0` FastInterp entrypoint `c0_bitset_fi6`. -/
@[expose] public def c0BitSetFi6Pre (_opsBytes workBytes : List UInt8) (_outCap : Nat) : Prop :=
  128 ≤ workBytes.length ∧ 16 ≤ _outCap

/-- Postcondition for `base = 0` FastInterp entrypoint `c0_bitset_fi6`. -/
@[expose] public def c0BitSetFi6Post (opsBytes workBytes : List UInt8) (_outCap : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  let res := execBitSetModel opsBytes
  rc = res.1 ∧
    m'.loadBytes (FastInterp.po opsBytes.length workBytes.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)

/-- Verified fuel-free `Spec6At` contract for `c0_bitset_fi6`. -/
public theorem c0BitSetFi6Spec6 :
    FastInterp.Spec6At (Env.ofTable Spec.BitSet.specs) c0BitSetMod c0_bitset_fi6
      c0BitSetFi6Pre c0BitSetFi6Post := by
  have hNodup : (Spec.BitSet.specs.map SpecEntry.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic c0BitSetMod_checkAcyclic
  have hSat : Env.Sat (Env.ofTable Spec.BitSet.specs) Spec.BitSet.specs :=
    Env.Sat.ofTable hNodup (fun _ h => h)
  have hExecMod :
      (Env.ofModule c0BitSetMod (Env.ofTable Spec.BitSet.specs)).Has
        "c0_bitset_exec" c0BitSetExecSpec :=
    fun xs mx Qx Xx hsp => ⟨by decide, has_c0_bitset_exec hSat xs mx Qx Xx hsp⟩
  exact containerFi6Spec6_of 128 (by decide) execBitSetModel c0_bitset_fi6 rfl rfl
    c0BitSetFi6Pre (fun _ _ _ h => h) c0BitSetFi6Post (fun _ _ _ _ _ h => h)
    (c0_bitset_fi6_wp _ hExecMod)

end LeanQbe.T.Std.Containers.Proofs.BitSet
