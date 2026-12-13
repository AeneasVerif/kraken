/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.BitSet
public import LeanQbe.T.Std.Containers.Spec.BitSet
import LeanQbe.T.Std.Containers.Proofs.BitSetBase
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Std.Containers.Proofs.ExecDispatchKit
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
set_option framecalc.compactSteps true

namespace LeanQbe.T.Std.Containers.Proofs.BitSet

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.Native
open LeanQbe.T.Std.Containers.Src.BitSet
open LeanQbe.T.Std.Containers.Spec.ExecCommon
local macro "u64ToLeBytes" : term => `(LeanQbe.T.Std.Containers.Spec.ExecCommon.u64ToLeBytes)
open LeanQbe.T.Std.Containers.Spec.BitSet
open LeanQbe.T.Std.Containers.Proofs.ExecKit
open LeanQbe.T.Std.Containers.Proofs.ExecDispatchKit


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
  dsimp only [bitsetExecStep]
  repeat' split
  all_goals try simp only [bsSet_length, bsClr_length, List.length_replicate]
  all_goals try exact ⟨h1, h2⟩
  all_goals try (
    rename_i heq; simp only [beq_iff_eq] at heq
    first | exact ⟨by rw [bsUnion_length heq]; exact h1, h2⟩
          | exact ⟨by rw [bsInter_length heq]; exact h1, h2⟩)
  · have h : (arg &&& 255#64).toNat < 256 := by
      rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    exact ⟨by omega, by omega⟩

private theorem execBitSetLoop_eq_prefix (ops : List (BitVec 64 × BitVec 64)) :
    execBitSetLoop ops 0 0#64 (List.replicate 256 false) (List.replicate 256 false) =
      execPrefix ops ops.length :=
  execLoopGen_eq_prefix (List.replicate 256 false, List.replicate 256 false) bsStepPair
    (fun xs oi acc st => execBitSetLoop xs oi acc st.1 st.2)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ops

private theorem execPrefix_length (ops : List (BitVec 64 × BitVec 64)) (k : Nat) :
    (execPrefix ops k).2.1.length ≤ 256 ∧ (execPrefix ops k).2.2.length ≤ 256 :=
  execPrefixGen_inv (fun st => st.1.length ≤ 256 ∧ st.2.length ≤ 256)
    (List.replicate 256 false, List.replicate 256 false) bsStepPair
    (by simp only [List.length_replicate]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ h => bitsetExecStep_length _ _ _ _ h.1 h.2) ops k

private theorem numWords_le4_of_le256 {n : Nat} (h : n ≤ 256) : numWords n ≤ 4 := by
  simp [numWords]; omega

private theorem bitSet_at_word_tail_elim {pBs w1 : BitVec 64} {bs : List Bool}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 256)
    (hm : (BitSet.At pBs w1 bs ⋆ region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
      (32 - 8 * numWords bs.length) ⋆ R) m) :
    (region pBs 24 ⋆ region w1 32 ⋆ R) m := by
  have hm' : (BitSet.At pBs w1 bs ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R)) m := sep_cast hm (by sep_perm)
  obtain ⟨_, ws, hmatch, hm0⟩ := bitSet_at_elim hm'
  have hnw : ws.length = numWords bs.length := hmatch.2.1
  have hnw4 := numWords_le4_of_le256 hlen
  let hdr : C0BitSet :=
    { words := w1, nbits := BitVec.ofNat 64 bs.length, nwords := BitVec.ofNat 64 ws.length }
  have hreg1 : ∀ f, bytes pBs hdr.toBytes f → region pBs 24 f := fun _ hf => by
    simpa [hdr, C0BitSet.toBytes_length] using bytes_to_region hf
  have hreg2 : ∀ f, array (t := i64) w1 ws f → region w1 (8 * numWords bs.length) f := by
    intro f hf; rw [← hnw]; rw [← array64_eq_array] at hf
    exact array64_to_region_len rfl (by omega) hf
  have hm0' : (bytes pBs hdr.toBytes ⋆ (array (t := i64) w1 ws ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ R)) m := by framecalc using hm0
  have hm1 := sep_mono hreg1 hm0'
  have hm1' : (array (t := i64) w1 ws ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length) ⋆ region pBs 24 ⋆ R)) m := by framecalc using hm1
  have hB0 := sep_mono hreg2 hm1'
  have hB : ((region w1 (8 * numWords bs.length) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords bs.length))
        (32 - 8 * numWords bs.length)) ⋆ (region pBs 24 ⋆ R)) m := by framecalc using hB0
  rw [region_merge_eq (by omega) (by decide : 32 ≤ 2 ^ 64)] at hB
  framecalc using hB

private theorem region32_split_init {pBs w1 : BitVec 64} {nb : Nat} (hnb : nb ≤ 256)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region pBs 24 ⋆ region w1 32 ⋆ R) m) :
    ∃ hdr ws, hdr.length = C0BitSet.sizeof ∧ ws.length = numWords nb ∧
      (bytes pBs hdr ⋆ array (t := i64) w1 ws ⋆
        region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆ R) m := by
  have hnw4 := numWords_le4_of_le256 hnb
  have hm0 : (region pBs 24 ⋆ (region w1 32 ⋆ R)) m := sep_cast hm (by sep_perm)
  obtain ⟨hdr, hhdr, hm1⟩ := region_to_bytes_frame hm0
  have hm2 : (region w1 32 ⋆ (bytes pBs hdr ⋆ R)) m := sep_cast hm1 (by sep_perm)
  rw [region_split_eq (a := w1) (n := 32) (n1 := 8 * numWords nb)
    (n2 := 32 - 8 * numWords nb) (by omega) (by decide)] at hm2
  have hm2' : (region w1 (8 * numWords nb) ⋆
      (region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆
        bytes pBs hdr ⋆ R)) m := by framecalc using hm2
  obtain ⟨ws, hws, hm3⟩ := region_to_array64_frame (numWords nb) (by omega) hm2'
  exact ⟨hdr, ws, hhdr, hws, by framecalc using hm3⟩

private theorem wp_initBitset {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hInit : Γ.Has "c0_bitset_init" c0BitSetInitSpec)
    {pBs w1 : BitVec 64} {nb : Nat} (hnb : nb ≤ 256) (nArg : Arg Val i64)
    (hArg : nArg.val = BitVec.ofNat 64 nb) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (region pBs 24 ⋆ region w1 32 ⋆ R) m) (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m1, (BitSet.At pBs w1 (List.replicate nb false) ⋆
      region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆ R) m1 →
      wp Γ Q X (k (BitVec.ofNat 64 (numWords nb), ())) m1) :
    wp Γ Q X (.call "c0_bitset_init" (as := [i64, i64, i64]) (bs := [i64])
      (Arg.var pBs, Arg.var w1, nArg, ()) k) m := by
  obtain ⟨hdr, ws, hhdr, hws, hm_sp⟩ := region32_split_init hnb hm
  apply wp_call_of_spec; apply hInit
  rcases nArg with v | c <;> dsimp only [vals, Arg.val, c0BitSetInitSpec] at hArg ⊢ <;>
    rw [hArg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnb (by decide))] <;>
    exact ⟨Nat.lt_of_le_of_lt hnb (by decide), hdr, ws,
      region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆ R,
      hhdr, hws, (by framecalc using hm_sp), fun m1 hm1 => hk m1 (by framecalc using hm1)⟩

/-! ## 2. Driver Step, `c0_bitset_exec`, & `c0_bitset_fi6` WP Proofs -/

private abbrev bitsetAtPair (pBs1 w1 pBs2 w2 : BitVec 64) (st : List Bool × List Bool) :
    Mem 64 → Prop :=
  BitSet.At pBs1 w1 st.1 ⋆
    region (w1 + BitVec.ofNat 64 (8 * numWords st.1.length)) (32 - 8 * numWords st.1.length) ⋆
  BitSet.At pBs2 w2 st.2 ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords st.2.length)) (32 - 8 * numWords st.2.length)

private noncomputable abbrev bitsetStepExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (bs1 bs2 w1 w2 code arg : V i64) (J : L [i64]) : Expr V L rs :=
  opSwitch code J
    [ (0#64, opCall2 "c0_bitset_set" bs1 arg)
    , (1#64, opCall2 "c0_bitset_clr" bs1 arg)
    , (2#64, opCall2 "c0_bitset_test" bs1 arg)
    , (3#64, opCall1 "c0_bitset_count" bs1)
    , (4#64, opCall2 "c0_bitset_next_set" bs1 arg)
    , (5#64, opCall2 "c0_bitset_set" bs2 arg)
    , (6#64, opCall2 "c0_bitset_union" bs1 bs2)
    , (7#64, opCall2 "c0_bitset_inter" bs1 bs2)
    , (8#64, opVoidCall1Const "c0_bitset_clear" bs1 1#64) ]
    fun J' =>
      .let_ ⟨OpCode.and i64, (Arg.var arg, Arg.imm 255, ())⟩ fun pnb =>
        .call "c0_bitset_init" (as := [i64, i64, i64]) (bs := [i64])
          (Arg.var bs1, Arg.var w1, Arg.var pnb.fst, ()) fun r =>
          .call "c0_bitset_init" (as := [i64, i64, i64]) (bs := [i64])
            (Arg.var bs2, Arg.var w2, Arg.var pnb.fst, ()) fun _ =>
            .jump J' (Arg.var r.fst, ())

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
    (R : Mem 64 → Prop) (m : Mem 64) {rs : List Ty} {Q : Post rs} {X : XPost} (J : Cont [i64])
    (hm : (bitsetAtPair pBs1 w1 pBs2 w2 (bs1, bs2) ⋆ R) m)
    (hQ : ∀ m',
      let st := bitsetExecStep bs1 bs2 code arg
      (bitsetAtPair pBs1 w1 pBs2 w2 (st.1, st.2.1) ⋆ R) m' → J (st.2.2, ()) m') :
    wp Γ Q X (bitsetStepExpr pBs1 pBs2 w1 w2 code arg J) m := by
  let R1 := region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
      (32 - 8 * numWords bs1.length) ⋆ BitSet.At pBs2 w2 bs2 ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
  let R12 := region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
      (32 - 8 * numWords bs1.length) ⋆
    region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
  have hm1 : (BitSet.At pBs1 w1 bs1 ⋆ R1) m := by
    dsimp only [bitsetAtPair] at hm; dsimp only [R1] at hm ⊢; fperm hm
  dsimp only [bitsetStepExpr]
  refine wp_opSwitch _ _ ?_ ?_
  · intro c br hmem hcode J' hJ'
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> subst hcode
    all_goals
      dsimp only [bitsetExecStep, bitsetAtPair] at hm hQ
      repeat (first | rw [ite_eq_left (by decide)] at hQ | rw [ite_eq_right (by decide)] at hQ)
    · refine wp_opCall2 hSet ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
      simp only [bsSet_length] at hQ
      exact hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R1]; sep_perm)))
    · refine wp_opCall2 hClr ⟨w1, bs1, R1, hm1, fun m' hm' => ?_⟩
      simp only [bsClr_length] at hQ
      exact hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R1]; sep_perm)))
    · exact wp_opCall2 hTest ⟨w1, bs1, R1, hm1, fun m' hm' =>
        hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R1]; sep_perm)))⟩
    · exact wp_opCall1 hCount ⟨w1, bs1, R1, hm1, fun m' hm' =>
        hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R1]; sep_perm)))⟩
    · exact wp_opCall2 hNext ⟨w1, bs1, R1, hm1, fun m' hm' =>
        hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R1]; sep_perm)))⟩
    · let R2 := BitSet.At pBs1 w1 bs1 ⋆ region (w1 + BitVec.ofNat 64 (8 * numWords bs1.length))
          (32 - 8 * numWords bs1.length) ⋆
        region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length)) (32 - 8 * numWords bs2.length) ⋆ R
      refine wp_opCall2 hSet ⟨w2, bs2, R2, sep_cast hm (by dsimp only [R2]; sep_perm),
        fun m' hm' => ?_⟩
      simp only [bsSet_length] at hQ
      exact hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R2]; sep_perm)))
    · refine wp_opCall2 hUnion ⟨w1, w2, bs1, bs2, R12,
        sep_cast hm (by dsimp only [R12]; sep_perm), fun m' hm' => ?_⟩
      by_cases heql : bs1.length = bs2.length
      · simp only [beq_iff_eq.mpr heql, ↓reduceIte, bsUnion_length heql] at hm' hQ ⊢
        exact hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R12]; sep_perm)))
      · simp only [mt beq_iff_eq.mp heql, Bool.false_eq_true, ↓reduceIte] at hm' hQ ⊢
        exact hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R12]; sep_perm)))
    · refine wp_opCall2 hInter ⟨w1, w2, bs1, bs2, R12,
        sep_cast hm (by dsimp only [R12]; sep_perm), fun m' hm' => ?_⟩
      by_cases heql : bs1.length = bs2.length
      · simp only [beq_iff_eq.mpr heql, ↓reduceIte, bsInter_length heql] at hm' hQ ⊢
        exact hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R12]; sep_perm)))
      · simp only [mt beq_iff_eq.mp heql, Bool.false_eq_true, ↓reduceIte] at hm' hQ ⊢
        exact hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R12]; sep_perm)))
    · obtain ⟨_, ws1, hmMatch1, hm_sep⟩ := bitSet_at_elim hm1
      refine wp_opVoidCall1Const hClear ⟨w1, bs1.length, ws1, R1, by omega, hmMatch1.2.1, hm_sep,
        fun m' hm' => ?_⟩
      simp only [List.length_replicate] at hQ hm'
      exact hJ' _ _ (hQ m' (sep_cast hm' (by dsimp only [R1]; sep_perm)))
  · intro hne J' hJ'
    dsimp only [bitsetExecStep, bitsetAtPair] at hm hQ
    iterate 9
      rw [ite_eq_right (mt beq_iff_eq.mp
        (hne _ _ (by repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))))]
        at hQ
    let nb := (arg &&& 255#64).toNat
    have hnb : nb < 256 := by
      dsimp [nb]; change (arg.toNat &&& 255) < 256
      rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hm_reg1 :=
      bitSet_at_word_tail_elim (pBs := pBs1) (w1 := w1) (bs := bs1)
        (R := BitSet.At pBs2 w2 bs2 ⋆ region (w2 + BitVec.ofNat 64 (8 * numWords bs2.length))
          (32 - 8 * numWords bs2.length) ⋆ R) (m := m) hbs1
        (by framecalc using hm)
    have hm_reg2 :=
      bitSet_at_word_tail_elim (pBs := pBs2) (w1 := w2) (bs := bs2)
        (R := region pBs1 24 ⋆ region w1 32 ⋆ R) (m := m) hbs2
        (by framecalc using hm_reg1)
    have hnb_bv : (arg &&& (255 : BitVec 64)) = BitVec.ofNat 64 nb := by
      apply BitVec.eq_of_toNat_eq; simp [nb, BitVec.toNat_ofNat]
    sym =>
      fsteps
      ftactic =>
        refine wp_initBitset hInit (pBs := pBs1) (w1 := w1) (Nat.le_of_lt hnb) (Arg.var _)
          hnb_bv (region pBs2 24 ⋆ region w2 32 ⋆ R) (by framecalc using hm_reg2) _
          fun m1 hm1 => ?_
        refine wp_initBitset hInit (pBs := pBs2) (w1 := w2) (Nat.le_of_lt hnb) (Arg.var _)
          hnb_bv (BitSet.At pBs1 w1 (List.replicate nb false) ⋆
            region (w1 + BitVec.ofNat 64 (8 * numWords nb)) (32 - 8 * numWords nb) ⋆ R)
          (by framecalc using hm1) _ fun m2 hm2 => ?_
        sym =>
          fsteps
          ftactic =>
            simp only [List.length_replicate]
            framecalc using hm2

/-- WP proof for `c0_bitset_exec`. -/
private theorem c0_bitset_exec_wp (Γ : Env)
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
  have hBody : c0_bitset_exec_body = fun _ _ p =>
      containerExecPreambleExpr 128 p.snd.snd.fst p.snd.snd.snd.fst
        (.let_ ⟨OpCode.add i64, (Arg.var p.snd.snd.fst, Arg.imm 16, ())⟩ fun bs1 =>
          .let_ ⟨OpCode.add i64, (Arg.var p.snd.snd.fst, Arg.imm 40, ())⟩ fun bs2 =>
            .let_ ⟨OpCode.add i64, (Arg.var p.snd.snd.fst, Arg.imm 64, ())⟩ fun w1 =>
              .let_ ⟨OpCode.add i64, (Arg.var p.snd.snd.fst, Arg.imm 96, ())⟩ fun w2 =>
                .call "c0_bitset_init" (as := [i64, i64, i64]) (bs := [i64])
                  (Arg.var bs1.fst, Arg.var w1.fst, Arg.imm 256, ()) fun _ =>
                  .call "c0_bitset_init" (as := [i64, i64, i64]) (bs := [i64])
                    (Arg.var bs2.fst, Arg.var w2.fst, Arg.imm 256, ()) fun _ =>
                    containerWhileExpr p.fst p.snd.fst
                      (bitsetStepExpr bs1.fst bs2.fst w1.fst w2.fst)
                      (containerExitBeforeExpr "c0_bitset_count" p.snd.snd.fst bs1.fst)) := rfl
  unfold Func.wp; rw [hBody]; dsimp only
  refine wp_containerExecPreamble _
    (by rw [show BitVec.toNat 128 = 128 from rfl]; exact h128) ?_
  sym =>
    fsteps
    ftactic =>
      refine wp_initBitset hInit (pBs := workPtr + 16#64) (w1 := workPtr + 64#64)
        (nb := 256) (by decide) (Arg.imm 256) rfl (region (workPtr + 40#64) 24 ⋆
          region (workPtr + 96#64) 32 ⋆ Rtail0)
        (by dsimp only [Rtail0]; framecalc) _ fun m1 hm1 => ?_
      refine wp_initBitset hInit (pBs := workPtr + 40#64) (w1 := workPtr + 96#64)
        (nb := 256) (by decide) (Arg.imm 256) rfl
        (BitSet.At (workPtr + 16#64) (workPtr + 64#64) (List.replicate 256 false) ⋆
          region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords 256))
            (32 - 8 * numWords 256) ⋆ Rtail0) (by framecalc using hm1) _ fun m2 hm2 => ?_
      simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide, region_zero] at hm2
      have hm2_sp : (bitsetAtPair (workPtr + 16#64) (workPtr + 64#64)
            (workPtr + 40#64) (workPtr + 96#64)
            (List.replicate 256 false, List.replicate 256 false) ⋆
          array (t := i64) opsPtr opWords ⋆
          (array (t := i64) workPtr [ow0, ow1] ⋆ Rframe)) m2 := by
        dsimp only [bitsetAtPair, Rtail0] at hm2 ⊢; rw [List.length_replicate]
        simp only [numWords, show 32 - 8 * ((256 + 63) / 64) = 0 by decide, region_zero]
        framecalc using hm2
      refine wp_containerWhile (List.replicate 256 false, List.replicate 256 false) bsStepPair
        (fun st => st.1.length ≤ 256 ∧ st.2.length ≤ 256)
        (by simp only [List.length_replicate]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
        (fun _ _ _ h => bitsetExecStep_length _ _ _ _ h.1 h.2)
        (bitsetAtPair (workPtr + 16#64) (workPtr + 64#64) (workPtr + 40#64) (workPtr + 96#64))
        hnops_bv hopsLt60 hopPair hm2_sp _ _ ?_ ?_
      · rintro ⟨bs1, bs2⟩ code arg Rstep ms J ⟨h1, h2⟩ hms hJ
        exact c0_bitset_exec_step_wp Γ hInit hClear hTest hSet hClr hCount hNext hUnion hInter
          (workPtr + 16#64) (workPtr + 64#64) (workPtr + 40#64) (workPtr + 96#64)
          code arg bs1 bs2 h1 h2 Rstep ms J hms hJ
      · rintro ⟨bs1F, bs2F⟩ acc ms ⟨h1F, h2F⟩ hpf hms
        dsimp only [bitsetAtPair] at hms
        refine wp_containerExitBefore hCount (ow0 := ow0) (ow1 := ow1)
          (cnt := BitVec.ofNat 64 (bsCount bs1F))
          (Rwork := region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords bs1F.length))
              (32 - 8 * numWords bs1F.length) ⋆
            BitSet.At (workPtr + 40#64) (workPtr + 96#64) bs2F ⋆
            region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords bs2F.length))
              (32 - 8 * numWords bs2F.length) ⋆
            BitSet.At (workPtr + 16#64) (workPtr + 64#64) bs1F)
          (Rrest := array (t := i64) opsPtr opWords ⋆ Rframe) ?_ ?_
        · intro P hP
          dsimp only [vals, Arg.val, c0BitSetCountSpec]
          refine ⟨workPtr + 64#64, bs1F,
            BitSet.At (workPtr + 40#64) (workPtr + 96#64) bs2F ⋆
              region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords bs2F.length))
                (32 - 8 * numWords bs2F.length) ⋆
              region (workPtr + 64#64 + BitVec.ofNat 64 (8 * numWords bs1F.length))
                (32 - 8 * numWords bs1F.length) ⋆
              array (t := i64) opsPtr opWords ⋆ Rframe ⋆ array (t := i64) workPtr [ow0, ow1],
            (by framecalc using hms),
            fun m3 hm3 => hP _ m3 rfl (by framecalc using hm3)⟩
        · intro msFin hmsFin
          have hm_regA := bitSet_at_word_tail_elim
            (pBs := workPtr + 16#64) (w1 := workPtr + 64#64) (bs := bs1F) (m := msFin)
            (R := BitSet.At (workPtr + 40#64) (workPtr + 96#64) bs2F ⋆
              region (workPtr + 96#64 + BitVec.ofNat 64 (8 * numWords bs2F.length))
                (32 - 8 * numWords bs2F.length) ⋆
              array (t := i64) workPtr [acc, BitVec.ofNat 64 (bsCount bs1F)] ⋆
              array (t := i64) opsPtr opWords ⋆ Rframe) h1F (by framecalc using hmsFin)
          have hm_regB := bitSet_at_word_tail_elim
            (pBs := workPtr + 40#64) (w1 := workPtr + 96#64) (bs := bs2F) (m := msFin)
            (R := region (workPtr + 16#64) 24 ⋆ region (workPtr + 64#64) 32 ⋆
              array (t := i64) workPtr [acc, BitVec.ofNat 64 (bsCount bs1F)] ⋆
              array (t := i64) opsPtr opWords ⋆ Rframe) h2F (by framecalc using hm_regA)
          have hmod_eq : execBitSetModel opsBytes = (acc, BitVec.ofNat 64 (bsCount bs1F)) := by
            dsimp only [execBitSetModel]
            have hpf' : (acc, (bs1F, bs2F)) = execPrefix ops ops.length := hpf
            rw [execBitSetLoop_eq_prefix ops, ← hpf']
          have hfin := hFinish msFin; rw [hmod_eq] at hfin; apply hfin
          rw [show 128 - 16 = 112 from rfl, exec_dual_bitset_split workPtr]
          framecalc using hm_regB

/-- WP proof for `c0_bitset_fi6`. -/
private theorem c0_bitset_fi6_wp (Γ : Env) (hExec : Γ.Has "c0_bitset_exec" c0BitSetExecSpec) :
    ∀ (xs : Tup Val c0_bitset_fi6.as) (m : Mem 64)
      (Q : Post c0_bitset_fi6.rs) (X : XPost),
    c0BitSetFi6Spec xs m Q X → Func.wp Γ c0_bitset_fi6.body xs m Q X :=
  wp_containerFi6 128 (by decide) "c0_bitset_exec" execBitSetModel hExec c0_bitset_fi6_body rfl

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

@[expose] public def c0BitSetExecAbi : Native.NativeAbi :=
  Native.NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[128] #[(0, 16)]

@[expose] public def c0BitSetExecDom : Native.NativeDom :=
  fun ins => decide (ins.size = 1) &&
    Native.nativeArenaDom c0BitSetExecAbi Native.maxNativeArenaBytes ins

@[expose] public def c0BitSetExecPost : Native.NativePost :=
  fun ins obs =>
    let res := execBitSetModel (ins.getD 0 [])
    obs.rc = res.1 ∧ obs.outs = #[u64ToLeBytes res.1 ++ u64ToLeBytes res.2]

public theorem bitsetExecCallSpec :
    Native.QbeCallSpec c0BitSetUnit "c0_bitset_exec"
      c0BitSetExecAbi c0BitSetExecDom c0BitSetExecPost :=
  containerExecCallSpec_ofUnit 128 (by decide) (by decide) execBitSetModel c0BitSetUnit
    "c0_bitset_exec" c0_bitset_exec
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.head _)))))))))))
    rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => Iff.rfl)
    (has_c0_bitset_exec (Env.Sat.ofTable (tbl := Spec.BitSet.specs)
      (Module.fns_namesNodup_of_checkAcyclic c0BitSetMod_checkAcyclic) (fun _ h => h)))

@[expose] public def c0BitSetExecProc : Native.NativeProc where
  unit := c0BitSetUnit; fn := "c0_bitset_exec"
  abi := c0BitSetExecAbi; dom := c0BitSetExecDom
  post := c0BitSetExecPost; spec := bitsetExecCallSpec

@[expose] public def c0BitSetFi6Pre (_opsBytes workBytes : List UInt8) (_outCap : Nat) : Prop :=
  128 ≤ workBytes.length ∧ 16 ≤ _outCap

public def c0BitSetFi6Post (opsBytes workBytes : List UInt8) (_outCap : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  let res := execBitSetModel opsBytes
  rc = res.1 ∧
    m'.loadBytes (FastInterp.po opsBytes.length workBytes.length) 16 =
      some (u64ToLeBytes res.1 ++ u64ToLeBytes res.2)

public theorem c0BitSetFi6Spec6 :
    FastInterp.Spec6At (Env.ofTable Spec.BitSet.specs) c0BitSetMod c0_bitset_fi6
      c0BitSetFi6Pre c0BitSetFi6Post :=
  containerFi6Spec6_ofTable 128 (by decide) execBitSetModel (specs := Spec.BitSet.specs)
    "c0_bitset_exec" c0_bitset_fi6
    (Module.fns_namesNodup_of_checkAcyclic c0BitSetMod_checkAcyclic) (by decide)
    has_c0_bitset_exec rfl rfl c0BitSetFi6Pre (fun _ _ _ h => h)
    c0BitSetFi6Post (fun _ _ _ _ _ h => h) c0_bitset_fi6_wp

end LeanQbe.T.Std.Containers.Proofs.BitSet
