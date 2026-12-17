/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.StackHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `mlkem_cbd_eta2_prf`

Proves exact FIPS 203 Algorithm 8 (`SamplePolyCBD_2`) + `PRF_2(seed32, counter) = SHAKE256(...,
128)`
with constant-time signed-wrap masking and full stack scrubbing of `input[33]` & `entropy[128]`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem flatten_const_len_getElem? {α : Type} (l : List (List α)) (w : Nat) (hw : 0 < w)
    (hlen : ∀ xs ∈ l, xs.length = w) :
    ∀ k, l.flatten[k]? = (l[k / w]?).bind (fun xs => xs[k % w]?) := by
  induction l with
  | nil => intro k; simp
  | cons x xs ih =>
    intro k
    have hxL : x.length = w := hlen x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, y.length = w := fun y hy => hlen y (List.mem_cons_of_mem _ hy)
    rw [List.flatten_cons]
    by_cases hk : k < w
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; rfl
    · rw [List.getElem?_append_right (by omega), hxL, ih hrest (k - w)]
      have hdiv : k / w = (k - w) / w + 1 := by
        have := Nat.div_eq_sub_div hw (by omega : w ≤ k); omega
      have hmod : k % w = (k - w) % w := Nat.mod_eq_sub_mod (by omega : w ≤ k)
      rw [hdiv, hmod]; rfl

private theorem cbd2_pair_getElem (bs : List UInt8) (hl : bs.length =
  128) (k : Nat) (hk : k < 128) :
    let b := (bs[k]'(by omega)).toNat
    (samplePolyCBD2 bs).getD (2 * k) 0 =
      ((b % 2 + (b / 2) % 2) + mlkemQ - ((b / 4) % 2 + (b / 8) % 2)) % mlkemQ ∧
    (samplePolyCBD2 bs).getD (2 * k + 1) 0 =
      (((b / 16) % 2 + (b / 32) % 2) + mlkemQ - ((b / 64) % 2 + (b / 128) % 2)) % mlkemQ := by
  have hn : mlkemN = 256 := rfl
  unfold samplePolyCBD2 bytesToBits
  have htk : bs.take 128 = bs := by rw [← hl, List.take_length]
  rw [htk]
  let rows : List (List Nat) := bs.map fun b => (List.range 8).map fun j => (b.toNat / 2 ^ j) % 2
  have hrowsL : ∀ xs ∈ rows, xs.length = 8 := by
    intro xs hxs; simp only [rows, List.mem_map] at hxs
    rcases hxs with ⟨_, _, rfl⟩; simp
  have hbit : ∀ (idx : Nat) (hidx : idx < 1024),
      rows.flatten.getD idx 0 =
        ((bs[idx / 8]'(by rw [hl]; omega)).toNat / 2 ^ (idx % 8)) % 2 := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, flatten_const_len_getElem? rows 8 (by decide) hrowsL]
    have hlt8 : idx / 8 < bs.length := by rw [hl]; omega
    simp [rows, List.getElem?_eq_getElem hlt8, Nat.mod_lt idx (by decide : 0 < 8)]
  constructor
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 2 * k < mlkemN), Option.map_some, Option.getD_some]
    change (rows.flatten.getD (4 * (2 * k)) 0 + rows.flatten.getD (4 * (2 * k) + 1) 0 + mlkemQ -
      (rows.flatten.getD (4 * (2 * k) + 2) 0 + rows.flatten.getD (4 * (2 * k) + 3) 0)) % mlkemQ = _
    simp only [hbit (4 * (2 * k)) (by omega), hbit (4 * (2 * k) + 1) (by omega),
      hbit (4 * (2 * k) + 2) (by omega), hbit (4 * (2 * k) + 3) (by omega),
      show 4 * (2 * k) / 8 = k by omega, show 4 * (2 * k) % 8 = 0 by omega,
      show (4 * (2 * k) + 1) / 8 = k by omega, show (4 * (2 * k) + 1) % 8 = 1 by omega,
      show (4 * (2 * k) + 2) / 8 = k by omega, show (4 * (2 * k) + 2) % 8 = 2 by omega,
      show (4 * (2 * k) + 3) / 8 = k by omega, show (4 * (2 * k) + 3) % 8 = 3 by omega]
    simp
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 2 * k + 1 < mlkemN), Option.map_some, Option.getD_some]
    change (rows.flatten.getD (4 * (2 * k + 1)) 0 + rows.flatten.getD (4 * (2 * k + 1) + 1) 0 +
      mlkemQ -
      (rows.flatten.getD (4 * (2 * k + 1) + 2) 0 + rows.flatten.getD (4 * (2 * k + 1) + 3) 0)) %
      mlkemQ = _
    simp only [hbit (4 * (2 * k + 1)) (by omega), hbit (4 * (2 * k + 1) + 1) (by omega),
      hbit (4 * (2 * k + 1) + 2) (by omega), hbit (4 * (2 * k + 1) + 3) (by omega),
      show 4 * (2 * k + 1) / 8 = k by omega, show 4 * (2 * k + 1) % 8 = 4 by omega,
      show (4 * (2 * k + 1) + 1) / 8 = k by omega, show (4 * (2 * k + 1) + 1) % 8 = 5 by omega,
      show (4 * (2 * k + 1) + 2) / 8 = k by omega, show (4 * (2 * k + 1) + 2) % 8 = 6 by omega,
      show (4 * (2 * k + 1) + 3) / 8 = k by omega, show (4 * (2 * k + 1) + 3) % 8 = 7 by omega]

private def cbdMaskEval (x : BitVec 8) : BitVec 16 :=
  let b32 := BitVec.setWidth 32 x
  let a := BitVec.setWidth 16 ((b32 &&& 1#32) + ((b32.sshiftRight 1) &&& 1#32))
  let v := BitVec.setWidth 16 (BitVec.setWidth 32 a -
    (((b32.sshiftRight 2) &&& 1#32) + ((b32.sshiftRight 3) &&& 1#32)))
  let m := BitVec.setWidth 16 (0#32 - (BitVec.setWidth 32 v).sshiftRight 15)
  BitVec.setWidth 16
    (((BitVec.setWidth 32 v + BitVec.setWidth 32 (BitVec.setWidth 16 3329#32)) &&&
        BitVec.setWidth 32 m) |||
      (BitVec.setWidth 32 v &&& ~~~(BitVec.setWidth 32 m)))

private theorem cbd_bv_lo_hi (b : UInt8) :
    cbdMaskEval b.toBitVec =
      BitVec.ofNat 16
        (((b.toNat % 2 + (b.toNat / 2) % 2) + mlkemQ - ((b.toNat / 4) % 2 + (b.toNat / 8) % 2)) %
          mlkemQ) ∧
    cbdMaskEval (BitVec.setWidth 8 ((BitVec.setWidth 32 b.toBitVec).sshiftRight 4)) =
      BitVec.ofNat 16
        ((((b.toNat / 16) % 2 + (b.toNat / 32) % 2) + mlkemQ -
          ((b.toNat / 64) % 2 + (b.toNat / 128) % 2)) % mlkemQ) := by
  have h : ∀ n : Fin 256,
      cbdMaskEval (UInt8.ofNat n.val).toBitVec =
        BitVec.ofNat 16
          (((n.val % 2 + (n.val / 2) % 2) + mlkemQ - ((n.val / 4) % 2 + (n.val / 8) % 2)) %
            mlkemQ) ∧
      cbdMaskEval (BitVec.setWidth 8
        ((BitVec.setWidth 32 (UInt8.ofNat n.val).toBitVec).sshiftRight 4)) =
        BitVec.ofNat 16
          ((((n.val / 16) % 2 + (n.val / 32) % 2) + mlkemQ -
            ((n.val / 64) % 2 + (n.val / 128) % 2)) % mlkemQ) := by decide +kernel
  have hb : UInt8.ofNat b.toNat = b := by simp
  simpa [hb] using h ⟨b.toNat, b.toBitVec.isLt⟩

private def cbdPrefix (out0 target : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then target.getD i 0 else out0.getD i 0

private theorem cbdPrefix_zero (out0 target : Poly) (hl : out0.length = mlkemN) :
    cbdPrefix out0 target 0 = out0 := by
  unfold cbdPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem cbdPrefix_full (out0 target : Poly) (hl : target.length = mlkemN) :
    cbdPrefix out0 target mlkemN = target := by
  unfold cbdPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, h1, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem cbdPrefix_step2 (out0 target : Poly) (k : Nat) (hk : k + 1 < mlkemN) :
    ((cbdPrefix out0 target k).set k (target.getD k 0)).set (k + 1) (target.getD (k + 1) 0) =
      cbdPrefix out0 target (k + 2) := by
  unfold cbdPrefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases h2 : i = k + 1
    · subst h2; rw [List.getElem_set_self]; simp [show k + 1 < k + 2 by omega]
    · rw [List.getElem_set_ne (Ne.symm h2)]
      by_cases h1' : i = k
      · subst h1'; rw [List.getElem_set_self]; simp [show i < i + 2 by omega]
      · rw [List.getElem_set_ne (Ne.symm h1')]; simp only [List.getElem_map, List.getElem_range]
        by_cases hlt : i < k
        · simp [hlt, show i < k + 2 by omega]
        · simp [hlt, show ¬ (i < k + 2) by omega]

private theorem ptr0_u8 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem ptr32_u8 (p : BitVec 64) :
    p + BitVec.signExtend 64 (32 : BitVec 32) = p + 32#64 := by
  have h : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
  rw [h]

private theorem prfEta2_length (seed32 : List UInt8) (ctr : UInt8) :
    (prfEta2 seed32 ctr).length = 128 := by
  unfold prfEta2 shake256 keccakSponge
  rw [List.length_take]
  have h1 : (128 + 136 - 1) / 136 = 1 := rfl
  rw [h1]
  have hfl8 : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 8) →
      l.flatten.length = 8 * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h; rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
  rw [keccakSqueezeAux, keccakSqueezeAux, List.append_nil,
    hfl8 _ (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl),
    List.length_map, List.length_range]; rfl

/-- WP soundness proof for `mlkem_cbd_eta2_prf` against `mlkemCbdEta2PrfSpec`. -/
public theorem mlkem_cbd_eta2_prf_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHash : Γ.Has "bssl_keccak_oneshot" (bsslKeccakOneshotSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, mlkemCbdEta2PrfSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_cbd_eta2_prf_body xs m Q X := by
  rintro ⟨outPtr, seedPtr, ctr, ⟨⟩⟩ m Q X ⟨seed32, R, hseedL, hro, hd0, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_cbd_eta2_prf_body
  dsimp only
  -- Stackalloc 1: u8 input[33] (align 1), zero-init 4*8 + 1 bytes
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun inPtr bsIn _ hbsInL
    hbsInDisj m_in hm_in doneIn hDoneIn => ?_
  obtain ⟨hm_in0, hd_in0⟩ := stackalloc_region_disj hbsInL hd0 hbsInDisj hm_in
  have hsp33 : region inPtr 33 = (region inPtr 32 ⋆ region (inPtr + 32#64) 1) := by
    rw [show (33 : Nat) = 32 + 1 from rfl, region_split (by decide)]
  rw [hsp33] at hm_in0
  obtain ⟨st4, hm_in4'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array64_len 4 (by decide) h) (by fperm hm_in0 : (region inPtr 32 ⋆
      (region (inPtr + 32#64) 1 ⋆ Eq m)) m_in))
  obtain ⟨hst4L, hm_in4⟩ := sep_pure_l.mp hm_in4'
  refine wpRoInd_zero_slot64_0 4 (by decide) hst4L hm_in4 hd_in0 fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 4 1 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 4 2 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 4 3 (by decide) hL hm hd fun st4' m_in1 hL hm_in1 hd_in1 => ?_
  have hm_in1_reg : (region (inPtr + 32#64) 1 ⋆ (region inPtr 32 ⋆ Eq m)) m_in1 := by
    have hr := sep_mono (fun _ h => by
      have h1 := array64_to_region (by rw [hL]; decide) h; rwa [hL] at h1) hm_in1
    fperm hr
  refine wpRoInd_zero_tail1 32 hm_in1_reg hd_in1 fun m_in2 hm_in2 hd_in2 => ?_
  -- Stackalloc 2: u8 entropy[128] (align 1), zero-init 16*8 bytes
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun entPtr bsEnt _ hbsEntL
    hbsEntDisj m_ent hm_ent doneEnt hDoneEnt => ?_
  obtain ⟨hm_ent0, hd_ent0⟩ := stackalloc_region_disj hbsEntL hd_in2 hbsEntDisj hm_ent
  obtain ⟨st16, hm_e16'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array64_len 16 (by decide) h) hm_ent0)
  obtain ⟨hst16L, hm_e16⟩ := sep_pure_l.mp hm_e16'
  refine wpRoInd_zero_slot64_0 16 (by decide) hst16L hm_e16 hd_ent0 fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 1 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 2 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 3 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 4 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 5 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 6 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 7 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 8 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 9 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 10 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 11 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 12 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 13 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 14 (by decide) hL hm hd fun _ _ hL hm hd => ?_
  refine wpRoInd_zero_slot64 16 15 (by decide) hL hm hd fun st16' m0 hL hm0_a hd0_a => ?_
  have hm0_all : (region entPtr 128 ⋆ region inPtr 32 ⋆ region (inPtr + 32#64) 1 ⋆
      region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆ R) m0 := by
    have h1 : (region entPtr 128 ⋆ Eq m_in2) m0 :=
      sep_mono (fun _ h => by
        have hr := array64_to_region (by rw [hL]; decide) h; rwa [hL] at hr) hm0_a
    rw [sep_iff] at h1
    obtain ⟨me, mi, rfl, hdj, hre, rfl⟩ := h1
    have hm_in2' : (region inPtr 32 ⋆ region (inPtr + 32#64) 1 ⋆
        (region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆ R)) m_in2 := by
      have h2 : (Eq m ⋆ (region inPtr 32 ⋆ region (inPtr + 32#64) 1)) m_in2 := by fperm hm_in2
      rw [sep_iff] at h2
      obtain ⟨mm, min, rfl, hdj2, rfl, hmin⟩ := h2
      have h3 : ((region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆ R) ⋆
          (region inPtr 32 ⋆ region (inPtr + 32#64) 1)) (m.union min) :=
        sep_iff.mpr ⟨m, min, rfl, hdj2, hm0, hmin⟩
      fperm h3
    have h4 : (region entPtr 128 ⋆ (region inPtr 32 ⋆ region (inPtr + 32#64) 1 ⋆
        (region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆ R))) (me.union m_in2) :=
      sep_iff.mpr ⟨me, m_in2, rfl, hdj, hre, hm_in2'⟩
    fperm h4
  -- Step 1: bssl_memcpy_u8(&input[0], seed32, 32)
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  let RestCpy : Mem 64 → Prop :=
    Eq (seed32.At seedPtr) ⋆ region entPtr 128 ⋆ region (inPtr + 32#64) 1 ⋆
    region outPtr bsslMlKemScalarBytes ⋆ R
  have hm0_cpy0 : (region inPtr 32 ⋆ RestCpy) m0 := by dsimp only [RestCpy]; fperm hm0_all
  have hm0_cpy1 : (region inPtr 32 ⋆ (fun mf => RestCpy mf ∧ mf.inter ro.mem = ∅)) m0 :=
    sep_mono (fun _ h => h.1) (sep_inter_empty_split hm0_cpy0 hd0_a)
  refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨seed32, fun mf => RestCpy mf ∧ mf.inter ro.mem = ∅,
    by simpa using hseedL, by dsimp only [Arg.val]; rw [ptr0_u8]; exact hm0_cpy1,
    Or.inl fun mr hmr => ⟨region entPtr 128 ⋆ region (inPtr + 32#64) 1 ⋆
      region outPtr bsslMlKemScalarBytes ⋆ R, by dsimp only [RestCpy] at hmr; fperm hmr.1⟩,
    fun m1 hm1 => ?_⟩))
  dsimp only [Arg.val] at hm1; rw [ptr0_u8] at hm1
  obtain ⟨hm1_plain, hd1⟩ := mlkem_region_update_inter hm0_cpy0 hd0_a
    (fun _ (h : Eq (seed32.At inPtr) _) => ⟨_, hseedL, h.symm⟩) hm1
  -- Step 2: input[32] = counter
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  obtain ⟨b0, hm1_c⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_cell_bits (a := inPtr + 32#64) (b := 1) h)
    (by dsimp only [RestCpy] at hm1_plain; fperm hm1_plain))
  obtain ⟨hstCtr, hm2⟩ := store_cell (t := i8) ctr (by decide) hm1_c
  refine mlkem_wp_store (by dsimp only [Arg.val]; rw [ptr32_u8]; exact hstCtr) ?_
  dsimp only [Arg.val]; rw [ptr32_u8]
  have hd2 : (storeMem m1 i8 (inPtr + 32#64) ctr).inter ro.mem = ∅ :=
    storeMem_inter_eq_empty_of_disjoint hd1 hstCtr
  -- Combine seed32 ++ [UInt8.ofBitVec ctr] at inPtr
  let inBs := seed32 ++ [UInt8.ofBitVec ctr]
  have hinBsL : inBs.length = 33 := by simp [inBs, hseedL]
  have hcellEq : cell (t := i8) (inPtr + 32#64) ctr =
      Eq ([UInt8.ofBitVec ctr].At (inPtr + 32#64)) := by
    have h := (byte_At_eq_cell_i8 (inPtr + 32#64) (UInt8.ofBitVec ctr)).symm
    simpa using h
  rw [hcellEq] at hm2
  have hinAt := Mem.At_append_sep seed32 [UInt8.ofBitVec ctr] inPtr (by simp [hseedL])
  rw [hseedL] at hinAt
  have hm2_in : (region entPtr 128 ⋆ (Eq (inBs.At inPtr) ⋆
      region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆ R))
      (storeMem m1 i8 (inPtr + 32#64) ctr) := by
    have h1 : ((Eq (seed32.At inPtr) ⋆ Eq ([UInt8.ofBitVec ctr].At (inPtr + 32#64))) ⋆
        region entPtr 128 ⋆ region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆ R)
        (storeMem m1 i8 (inPtr + 32#64) ctr) := by fperm hm2
    rw [← hinAt] at h1; fperm h1
  -- Step 3: bssl_keccak_oneshot(&entropy[0], 128, &input[0], 33, BSSL_KECCAK_SHAKE256)
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  refine wpRoInd_call_m hHash ?_
  dsimp only [bsslKeccakOneshotSpec, vals, Arg.val]
  have hcfgOk : ¬ (¬ keccakConfigValid (4 : BitVec 32).toNat = true ∨
      (keccakReqOutLen (4 : BitVec 32).toNat ≠ 0 ∧
        (128 : BitVec 64).toNat ≠ keccakReqOutLen (4 : BitVec 32).toNat)) := by decide
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcfgOk)]
  refine ⟨inBs, Eq (inBs.At inPtr) ⋆ region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆
    R,
    hro, hd2, by simpa using hinBsL, by rw [ptr0_u8]; exact hm2_in,
    Or.inr (Or.inl fun mr hmr => ⟨region outPtr bsslMlKemScalarBytes ⋆ Eq (seed32.At seedPtr) ⋆ R,
      by rw [ptr0_u8]; fperm hmr⟩),
    fun m3 hm3 hd3 => ?_⟩
  rw [ptr0_u8] at hm3
  let entBs := prfEta2 seed32 (UInt8.ofBitVec ctr)
  have hentBsEq : keccakSponge (keccakRateBytes (4 : BitVec 32).toNat)
      (keccakDomainSep (4 : BitVec 32).toNat) (128 : BitVec 64).toNat inBs = entBs := rfl
  rw [hentBsEq] at hm3
  have hentL : entBs.length = 128 := prfEta2_length seed32 (UInt8.ofBitVec ctr)
  -- Step 4: CBD loop i = 0..256 step 2
  obtain ⟨out0, hout0L, hm3_sc⟩ := region512_to_scalar outPtr
    (R := Eq (entBs.At entPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (seed32.At seedPtr) ⋆ R) (by fperm hm3)
  let target := samplePolyCBD2 entBs
  have htargetL : target.length = mlkemN := (samplePolyCBD2_canonical entBs).1
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    i.toNat ≤ 256 ∧ i.toNat % 2 = 0 ∧ ml.inter ro.mem = ∅ ∧
    (ScalarMem outPtr (cbdPrefix out0 target i.toNat) ⋆
      Eq (entBs.At entPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (seed32.At seedPtr) ⋆ R) ml
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 256 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m3 ⟨Nat.zero_le _, rfl, hd3, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, cbdPrefix_zero out0 target hout0L]
      fperm hm3_sc⟩
  · rcases hI with ⟨hile, heven, hdl, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : i < 256#64
    · have hiLt : i.toNat < 256 := hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hkLt : i.toNat / 2 < 128 := by omega
      have h2k : 2 * (i.toNat / 2) = i.toNat := by omega
      have hshr1 : i >>> ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) =
          BitVec.ofNat 64 (i.toNat / 2) := by
        have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
        rw [h1]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : i.toNat / 2 < 2 ^ 64)]
      have hm2_0 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
      have hm2_1 : (i + (1 : BitVec 64)) * (2 : BitVec 64) =
          BitVec.ofNat 64 (2 * (i.toNat + 1)) := by
        have h1n : (1 : BitVec 64).toNat = 1 := rfl
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_add, h1n, h2n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (i.toNat + 1) * 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * (i.toNat + 1) < 2 ^ 64), Nat.mul_comm]
      have hld := load_byte_off_ro ro entPtr entBs 128 (i.toNat / 2)
        (ScalarMem outPtr (cbdPrefix out0 target i.toNat) ⋆ Eq (inBs.At inPtr) ⋆
          Eq (seed32.At seedPtr) ⋆ R) ml hentL hkLt (by decide) (by fperm hml)
      let b := entBs[i.toNat / 2]'(by rw [hentL]; exact hkLt)
      have hpair := cbd2_pair_getElem entBs hentL (i.toNat / 2) hkLt
      rw [h2k] at hpair
      have hbv := cbd_bv_lo_hi b
      rw [← hpair.1, ← hpair.2] at hbv
      have hn : mlkemN = 256 := rfl
      have hcurL : (cbdPrefix out0 target i.toNat).length = mlkemN := by simp [cbdPrefix]
      obtain ⟨hs0, hm4⟩ := store_scalar_at (f := cbdPrefix out0 target i.toNat) i.toNat
        (target.getD i.toNat 0) (by rw [hcurL]; exact hiLt)
        (R := Eq (entBs.At entPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (seed32.At seedPtr) ⋆ R) (by fperm hml)
      obtain ⟨hs1, hm5⟩ := store_scalar_at (i.toNat + 1) (target.getD (i.toNat + 1) 0)
        (by rw [List.length_set, hcurL]; omega) hm4
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hshr1]; exact hld) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_0]; exact hs0) ?_
      dsimp only [Arg.val]; rw [hm2_0]
      change wpRoInd ro Γ Ψ _ _ _
        (storeMem ml i16 (outPtr + BitVec.ofNat 64 (2 * i.toNat)) (cbdMaskEval b.toBitVec))
      rw [hbv.1]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm2_1]; exact hs1) ?_
      dsimp only [Arg.val]; rw [hm2_1]
      change wpRoInd ro Γ Ψ _ _ _
        (storeMem (storeMem ml i16 (outPtr + BitVec.ofNat 64 (2 * i.toNat))
          (BitVec.ofNat 16 (target.getD i.toNat 0))) i16
          (outPtr + BitVec.ofNat 64 (2 * (i.toNat + 1)))
          (cbdMaskEval (BitVec.setWidth 8 ((BitVec.setWidth 32 b.toBitVec).sshiftRight 4))))
      rw [hbv.2]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi2ToNat : (i + (2 : BitVec 64)).toNat = i.toNat + 2 := by
        have h2n : (2 : BitVec 64).toNat = 2 := rfl
        rw [BitVec.toNat_add, h2n]; exact Nat.mod_eq_of_lt (by omega)
      rw [cbdPrefix_step2 out0 target i.toNat (by omega)] at hm5
      exact ih (i + (2 : BitVec 64), ()) _ (by dsimp only; rw [hi2ToNat]; omega)
        ⟨by rw [hi2ToNat]; omega, by rw [hi2ToNat]; omega,
          storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint hdl hs0) hs1,
          by rw [hi2ToNat]; fperm hm5⟩
    · have hiEq : i.toNat = 256 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq, show (256 : Nat) = mlkemN from rfl, cbdPrefix_full out0 target htargetL] at hml
      -- Step 5: bssl_memzero_u8(&input[0], 33) and bssl_memzero_u8(&entropy[0], 128) + reclaim both
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestZ1 : Mem 64 → Prop :=
        Eq (entBs.At entPtr) ⋆ ScalarMem outPtr target ⋆ Eq (seed32.At seedPtr) ⋆ R
      have hml_z1 : (region inPtr 33 ⋆ RestZ1) ml :=
        sep_mono (fun _ (h : Eq (inBs.At inPtr) _) => ⟨inBs, hinBsL, h.symm⟩)
          (by dsimp only [RestZ1]; fperm hml)
      have hspZ1 := sep_inter_empty_split hml_z1 hdl
      refine wpRoInd_call_m hZero ⟨fun mf => RestZ1 mf ∧ mf.inter ro.mem = ∅,
        by dsimp only [Arg.val]; rw [ptr0_u8]; exact sep_mono (fun _ h => h.1) hspZ1,
        fun m6 hm6 => ?_⟩
      dsimp only [Arg.val] at hm6; rw [ptr0_u8] at hm6
      obtain ⟨hm6_plain, hd6⟩ := region_to_At_preserve_inter hml_z1 hdl
        (by rw [List.length_replicate]; rfl :
          (List.replicate (33 : BitVec 64).toNat (0 : UInt8)).length = 33) hm6
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestZ2 : Mem 64 → Prop :=
        Eq ((List.replicate (33 : BitVec 64).toNat (0 : UInt8)).At inPtr) ⋆
        ScalarMem outPtr target ⋆ Eq (seed32.At seedPtr) ⋆ R
      have hm6_z2 : (region entPtr 128 ⋆ RestZ2) m6 :=
        sep_mono (fun _ (h : Eq (entBs.At entPtr) _) => ⟨entBs, hentL, h.symm⟩)
          (by dsimp only [RestZ1, RestZ2] at hm6_plain ⊢; fperm hm6_plain)
      have hspZ2 := sep_inter_empty_split hm6_z2 hd6
      refine wpRoInd_call_m hZero ⟨fun mf => RestZ2 mf ∧ mf.inter ro.mem = ∅,
        by dsimp only [Arg.val]; rw [ptr0_u8]; exact sep_mono (fun _ h => h.1) hspZ2,
        fun m7 hm7 => ?_⟩
      dsimp only [Arg.val] at hm7; rw [ptr0_u8] at hm7
      obtain ⟨hm7_plain, hd7⟩ := region_to_At_preserve_inter hm6_z2 hd6
        (by rw [List.length_replicate]; rfl :
          (List.replicate (128 : BitVec 64).toNat (0 : UInt8)).length = 128) hm7
      -- Reclaim entPtr (128 B), then reclaim inPtr (33 B)
      have hm7_rec : (region entPtr 128 ⋆ (region inPtr 33 ⋆
          (ScalarMem outPtr target ⋆ Eq (seed32.At seedPtr) ⋆ R))) m7 := by
        have h1 : (region entPtr 128 ⋆ RestZ2) m7 :=
          sep_mono (fun _
              (h : Eq ((List.replicate (128 : BitVec 64).toNat (0 : UInt8)).At entPtr) _) =>
            ⟨List.replicate 128 0, List.length_replicate, h.symm⟩) hm7_plain
        have h2 : (region inPtr 33 ⋆ (region entPtr 128 ⋆
            (ScalarMem outPtr target ⋆ Eq (seed32.At seedPtr) ⋆ R))) m7 :=
          sep_mono (fun _
              (h : Eq ((List.replicate (33 : BitVec 64).toNat (0 : UInt8)).At inPtr) _) =>
            ⟨List.replicate 33 0, List.length_replicate, h.symm⟩)
              (by dsimp only [RestZ2] at h1; fperm h1)
        fperm h2
      have hsp7 := sep_inter_empty_split hm7_rec hd7
      rw [sep_iff] at hsp7
      obtain ⟨m_ent', m_rest1, rfl, hdjE, ⟨hregE, _⟩, ⟨hm_rest1, hd_rest1⟩⟩ := hsp7
      have hrecE : (region entPtr 128 ⋆ Eq m_rest1) (m_ent'.union m_rest1) :=
        sep_iff.mpr ⟨m_ent', m_rest1, rfl, hdjE, hregE, rfl⟩
      dsimp only [wpRoInd, vals, Arg.val]
      refine hDoneEnt () (m_ent'.union m_rest1) ⟨m_rest1, by fperm hrecE, ?_⟩
      dsimp only [wpRoInd, vals, Arg.val]
      have hsp8 := sep_inter_empty_split hm_rest1 hd_rest1
      rw [sep_iff] at hsp8
      obtain ⟨m_in', m_out, rfl, hdjI, ⟨hregI, _⟩, ⟨houtM, hd_out⟩⟩ := hsp8
      have hrecI : (region inPtr 33 ⋆ Eq m_out) (m_in'.union m_out) :=
        sep_iff.mpr ⟨m_in', m_out, rfl, hdjI, hregI, rfl⟩
      exact hDoneIn () (m_in'.union m_out) ⟨m_out, by fperm hrecI, hQ m_out houtM hd_out⟩

#assert_std3 mlkem_cbd_eta2_prf_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
