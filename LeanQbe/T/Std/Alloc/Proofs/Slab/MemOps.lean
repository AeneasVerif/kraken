/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
meta import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# WP Soundness Proofs for Bulk Memory Loops (`Proofs/Slab/MemOps.lean`)

Verifies the canonical 8-byte word bulk-zero and word+byte-tail copy helpers
(`framecalc.check true`,
`<= std3`):
1. `c0_zero_words_wp` (`c0ZeroWordsSpec`)
2. `c0_copy_bytes_wp` (`c0CopyBytesSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Proofs.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open scoped LeanQbe.T.FC

private theorem cell64_zero_eq_bytes (a : BitVec 64) :
    cell (t := i64) a 0#64 = bytes a (List.replicate 8 0) := by
  funext m; rfl

private theorem exists_cell_eq_bytes {b : Nat} (hb : b ≤ 2 ^ 64) (bs : List UInt8)
    (hlen : bs.length = b) :
    ∃ v : BitVec (8 * b), ∀ a : BitVec 64,
      bytes a bs = cell (t := .bits (8 * b)) a v := by
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := b) (a := 0#64) (m := bs.At 0#64) ⟨bs, hlen, rfl⟩
  let enc := Int.toBytes (Ty.bits (8 * b)).bytes
    (BitVec.setWidth (8 * (Ty.bits (8 * b)).bytes) (toBits (.bits (8 * b)) v)).toInt
  have henc_len : enc.length = b := by
    dsimp only [enc]; rw [Int.toBytes_length]; simp [Ty.bytes, Ty.size]; omega
  have henc_eq : enc = bs := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < b
    · have h1 := get?_At_idx enc 0#64 i (by omega) (by omega)
      have h2 := get?_At_idx bs 0#64 i (by omega) (by omega)
      have hAt : enc.At 0#64 = bs.At 0#64 := hv
      rw [hAt] at h1
      rw [← h1, h2]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  refine ⟨v, fun a => ?_⟩
  funext m
  change (bs.At a = m) = (enc.At a = m)
  rw [henc_eq]

private theorem bytes_append_eq {a : BitVec 64} {xs ys : List UInt8}
    (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) :=
  Mem.At_append_sep xs ys a hfit

private theorem bytes_take_split {a : BitVec 64} {bs : List UInt8} {k n : Nat}
    (hkn : k + n ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a bs =
      (bytes a (bs.take k) ⋆
       bytes (a + BitVec.ofNat 64 k) ((bs.drop k).take n) ⋆
       bytes (a + BitVec.ofNat 64 (k + n)) (bs.drop (k + n))) := by
  have hdrop : (bs.drop k).drop n = bs.drop (k + n) := by rw [List.drop_drop, Nat.add_comm]
  have h1 : bs = bs.take k ++ ((bs.drop k).take n ++ bs.drop (k + n)) := by
    rw [← hdrop, List.take_append_drop, List.take_append_drop]
  have hlen1 : (bs.take k).length = k := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop k).take n).length = n := by
    rw [List.length_take, List.length_drop]; omega
  conv => lhs; rw [h1]
  rw [bytes_append_eq (by simp [hlen1, hlen2]; omega), hlen1,
    bytes_append_eq (by simp [hlen2]; omega), hlen2, BitVec.add_assoc, ← BitVec.ofNat_add,
    sep_assoc]

private theorem region_pop_chunk (a : BitVec 64) {k step total : Nat}
    (hk : k + step ≤ total) (htot : total ≤ 2 ^ 64) :
    region (a + BitVec.ofNat 64 k) (total - k) =
      (region (a + BitVec.ofNat 64 k) step ⋆
       region (a + BitVec.ofNat 64 (k + step)) (total - (k + step))) := by
  have hadd : a + BitVec.ofNat 64 k + BitVec.ofNat 64 step = a + BitVec.ofNat 64 (k + step) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hadd]
  exact (region_merge_eq (by omega) (by omega)).symm

private theorem list_replicate_add {α : Type} (x : α) (a b : Nat) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem list_take_succ_chunk {α : Type} (xs : List α) {k step : Nat} :
    xs.take (k + step) = xs.take k ++ (xs.drop k).take step := by
  rw [← List.take_append_drop k (xs.take (k + step)), List.take_take,
    Nat.min_eq_left (Nat.le_add_right k step), List.drop_take,
    Nat.add_sub_cancel_left]

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_zero_words`. -/
theorem c0_zero_words_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_zero_words.as) (m : Mem 64) (Q : Post c0_zero_words.rs) (X : XPost),
    c0ZeroWordsSpec xs m Q X → Func.wp Γ c0_zero_words.body xs m Q X := by
  dsimp [c0_zero_words]
  rintro ⟨dst, nbytes, ⟨⟩⟩ m Q X ⟨R, hmod8, hm, hQ⟩
  let nw : Nat := nbytes.toNat / 8
  have hnw_mul : 8 * nw = nbytes.toNat := by omega
  have hnw_bv : nbytes >>> 3 = BitVec.ofNat 64 nw := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
  have htot_le : nbytes.toNat ≤ 2 ^ 64 := Nat.le_of_lt nbytes.isLt
  unfold Func.wp c0_zero_words_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64]) (α := Nat)
        (fun i => (BitVec.ofNat 64 i, ())) (fun i => nw - i)
        (fun i => i ≤ nw)
        (fun i => bytes dst (List.replicate (8 * i) 0) ⋆
          region (dst + BitVec.ofNat 64 (8 * i)) (nbytes.toNat - 8 * i))
        R
        (fun L hL => by
          dsimp only [wp, vals, Arg.val]
          refine hL 0 m (Nat.zero_le _) ?_
          rw [Nat.mul_zero, List.replicate_zero, bytes_nil, Nat.sub_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sep]
          exact hm)
        (fun L i ml hi_le hml ih => by
          dsimp only [Blocks.get] at hml ⊢
          have hi_toNat : (BitVec.ofNat 64 i).toNat = i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
          have hnw_toNat : (nbytes >>> 3).toNat = nw := by
            rw [hnw_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
          by_cases hilt : i < nw
          · have hult : (BitVec.ofNat 64 i).ult (nbytes >>> 3) = true := by
              simp [BitVec.ult, hi_toNat, hnw_toNat, hilt]
            have hmul8 : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, hi_toNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
                BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
            rw [region_pop_chunk dst (k := 8 * i) (step := 8) (total := nbytes.toNat) (by omega)
              htot_le] at hml
            have hml_reg : (region (dst + BitVec.ofNat 64 (8 * i)) 8 ⋆
                (bytes dst (List.replicate (8 * i) 0) ⋆
                 region (dst + BitVec.ofNat 64 (8 * i + 8)) (nbytes.toNat - (8 * i + 8)) ⋆ R)) ml :=
              sep_cast hml (by ac_rfl)
            have hml_cell := sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hml_reg
            rw [sep_ex_l] at hml_cell
            obtain ⟨v0, hml_c⟩ := hml_cell
            clear hml hml_reg
            have hi1_eq : (BitVec.ofNat 64 i).toNat + (1 : BitVec 64).toNat = i + 1 := by
              rw [hi_toNat]; rfl
            sym =>
              fsteps
              · tactic => rw [hi1_eq]; omega
              · tactic => rw [hi1_eq]; omega
              · tactic =>
                  rename_i hm'
                  rw [cell64_zero_eq_bytes] at hm'
                  have hrep : List.replicate (8 * (i + 1)) (0 : UInt8) =
                      List.replicate (8 * i) 0 ++ List.replicate 8 0 := by
                    rw [Nat.mul_succ, list_replicate_add]
                  have h8i1 : 8 * (i + 1) = 8 * i + 8 := by omega
                  rw [hi1_eq, hrep, bytes_append_eq (by simp; omega), List.length_replicate,
                    h8i1]
                  framecalc using hm'
          · have hieq : i = nw := by omega
            subst hieq
            have hult : (BitVec.ofNat 64 nw).ult (nbytes >>> 3) = false := by
              simp [BitVec.ult, hi_toNat, hnw_toNat]
            sym =>
              fsteps
              tactic =>
                rw [hnw_mul, Nat.sub_self, region_zero] at hml
                exact sep_cast hml (by rw [sep_emp]) )

/-- Canonical `Γ`-parametric WP soundness proof for `c0_copy_bytes`. -/
theorem c0_copy_bytes_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_copy_bytes.as) (m : Mem 64) (Q : Post c0_copy_bytes.rs) (X : XPost),
    c0CopyBytesSpec xs m Q X → Func.wp Γ c0_copy_bytes.body xs m Q X := by
  dsimp [c0_copy_bytes]
  rintro ⟨dst, src, nbytes, ⟨⟩⟩ m Q X ⟨bsSrc, capDst, R, hleSrc, hleDst, hsrcFit, hdstFit, hm, hQ⟩
  let nw : Nat := nbytes.toNat / 8
  have hnw_bv : nbytes >>> 3 = BitVec.ofNat 64 nw := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
  have hnw_toNat : (nbytes >>> 3).toNat = nw := by
    rw [hnw_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
  have h8nw_le : 8 * nw ≤ nbytes.toNat := by omega
  unfold Func.wp c0_copy_bytes_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64]) (α := Nat)
        (fun i => (BitVec.ofNat 64 i, ())) (fun i => nw - i)
        (fun i => i ≤ nw)
        (fun i =>
          bytes src bsSrc ⋆
          bytes dst (bsSrc.take (8 * i)) ⋆
          region (dst + BitVec.ofNat 64 (8 * i)) (capDst - 8 * i))
        R
        (fun L hL => by
          dsimp only [wp, vals, Arg.val]
          refine hL 0 m (Nat.zero_le _) ?_
          rw [Nat.mul_zero, List.take_zero, bytes_nil, Nat.sub_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          framecalc using hm)
        (fun L i ml hi_le hml ih => by
          dsimp only [Blocks.get] at hml ⊢
          have hi_toNat : (BitVec.ofNat 64 i).toNat = i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
          by_cases hilt : i < nw
          · have hult : (BitVec.ofNat 64 i).ult (nbytes >>> 3) = true := by
              simp [BitVec.ult, hi_toNat, hnw_toNat, hilt]
            have hmul8 : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, hi_toNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
                BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
            let chunk := (bsSrc.drop (8 * i)).take 8
            have hchunk_len : chunk.length = 8 := by
              dsimp only [chunk]; rw [List.length_take, List.length_drop]; omega
            obtain ⟨wSrc, hwSrc⟩ := exists_cell_eq_bytes (b := 8) (by decide) chunk hchunk_len
            have hsrc_sp := bytes_take_split (a := src) (bs := bsSrc) (k := 8 * i) (n := 8)
              (by omega) hsrcFit
            rw [hsrc_sp, hwSrc (src + BitVec.ofNat 64 (8 * i)),
              region_pop_chunk dst (k := 8 * i) (step := 8) (total := capDst) (by omega) hdstFit]
              at hml
            have hml_reg : (region (dst + BitVec.ofNat 64 (8 * i)) 8 ⋆
                (cell (t := i64) (src + BitVec.ofNat 64 (8 * i)) wSrc ⋆
                 bytes src (bsSrc.take (8 * i)) ⋆
                 bytes (src + BitVec.ofNat 64 (8 * i + 8)) (bsSrc.drop (8 * i + 8)) ⋆
                 bytes dst (bsSrc.take (8 * i)) ⋆
                 region (dst + BitVec.ofNat 64 (8 * i + 8)) (capDst - (8 * i + 8)) ⋆ R)) ml :=
              sep_cast hml (by ac_rfl)
            have hml_cell := sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hml_reg
            rw [sep_ex_l] at hml_cell
            obtain ⟨vDst0, hml_c⟩ := hml_cell
            clear hml hml_reg
            have hi1_eq : (BitVec.ofNat 64 i).toNat + (1 : BitVec 64).toNat = i + 1 := by
              rw [hi_toNat]; rfl
            sym =>
              fsteps
              · tactic => rw [hi1_eq]; omega
              · tactic => rw [hi1_eq]; omega
              · tactic =>
                  rename_i hm'
                  have h8i1 : 8 * (i + 1) = 8 * i + 8 := by omega
                  rw [← hwSrc (dst + BitVec.ofNat 64 (8 * i)),
                    ← hwSrc (src + BitVec.ofNat 64 (8 * i))] at hm'
                  rw [hi1_eq, h8i1, list_take_succ_chunk bsSrc (k := 8 * i) (step := 8),
                    bytes_append_eq (by
                      rw [List.length_take_of_le (by omega)]
                      change 8 * i + chunk.length ≤ 2 ^ 64; rw [hchunk_len]; omega),
                    List.length_take_of_le (by omega), hsrc_sp]
                  framecalc using hm'
          · have hieq : i = nw := by omega
            subst hieq
            have hult : (BitVec.ofNat 64 nw).ult (nbytes >>> 3) = false := by
              simp [BitVec.ult, hi_toNat, hnw_toNat]
            have hshl3 : (nbytes >>> 3) <<< 3 = BitVec.ofNat 64 (8 * nw) := by
              apply BitVec.eq_of_toNat_eq
              rw [hnw_bv, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by have := nbytes.isLt; omega),
                Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mul_comm]
              rw [Nat.mod_eq_of_lt (by have := nbytes.isLt; omega),
                Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_while_record (ts := [i64]) (α := Nat)
                  (fun b => (BitVec.ofNat 64 b, ())) (fun b => nbytes.toNat - b)
                  (fun b => 8 * nw ≤ b ∧ b ≤ nbytes.toNat)
                  (fun b =>
                    bytes src bsSrc ⋆
                    bytes dst (bsSrc.take b) ⋆
                    region (dst + BitVec.ofNat 64 b) (capDst - b))
                  R
                  (fun L2 hL2 => by
                    dsimp only [wp, vals, Arg.val]
                    rw [hshl3]
                    exact hL2 (8 * nw) ml ⟨Nat.le_refl _, h8nw_le⟩ hml)
                  (fun L2 b m2 ⟨hb_lo, hb_hi⟩ hm2 ih2 => by
                    dsimp only [Blocks.get] at hm2 ⊢
                    have hb_toNat : (BitVec.ofNat 64 b).toNat = b := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := nbytes.isLt; omega)]
                    by_cases hblt : b < nbytes.toNat
                    · have hult2 : (BitVec.ofNat 64 b).ult nbytes = true := by
                        simp [BitVec.ult, hb_toNat, hblt]
                      let bChunk := (bsSrc.drop b).take 1
                      have hb_len : bChunk.length = 1 := by
                        dsimp only [bChunk]; rw [List.length_take, List.length_drop]; omega
                      obtain ⟨bVal, hbVal⟩ :=
                        exists_cell_eq_bytes (b := 1) (by decide) bChunk hb_len
                      have hsrc_sp := bytes_take_split (a := src) (bs := bsSrc) (k := b) (n := 1)
                        (by omega) hsrcFit
                      rw [hsrc_sp, hbVal (src + BitVec.ofNat 64 b),
                        region_pop_chunk dst (k := b) (step := 1) (total := capDst) (by omega)
                          hdstFit] at hm2
                      have hm2_reg : (region (dst + BitVec.ofNat 64 b) 1 ⋆
                          (cell (t := i8) (src + BitVec.ofNat 64 b) bVal ⋆
                           bytes src (bsSrc.take b) ⋆
                           bytes (src + BitVec.ofNat 64 (b + 1)) (bsSrc.drop (b + 1)) ⋆
                           bytes dst (bsSrc.take b) ⋆
                           region (dst + BitVec.ofNat 64 (b + 1)) (capDst - (b + 1)) ⋆ R)) m2 :=
                        sep_cast hm2 (by ac_rfl)
                      have hm2_cell :=
                        sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) hm2_reg
                      rw [sep_ex_l] at hm2_cell
                      obtain ⟨vDst0, hm2_c⟩ := hm2_cell
                      clear hm2 hm2_reg
                      have hb1_eq : (BitVec.ofNat 64 b).toNat + (1 : BitVec 64).toNat = b + 1 := by
                        rw [hb_toNat]; rfl
                      sym =>
                        fsteps
                        · tactic => rw [hb1_eq]; omega
                        · tactic => rw [hb1_eq]; omega
                        · tactic =>
                            rename_i hm2'
                            rw [← hbVal (dst + BitVec.ofNat 64 b),
                              ← hbVal (src + BitVec.ofNat 64 b)] at hm2'
                            rw [hb1_eq, list_take_succ_chunk bsSrc (k := b) (step := 1),
                              bytes_append_eq (by
                                rw [List.length_take_of_le (by omega)]
                                change b + bChunk.length ≤ 2 ^ 64; rw [hb_len]; omega),
                              List.length_take_of_le (by omega), hsrc_sp]
                            framecalc using hm2'
                    · have hbeq : b = nbytes.toNat := by omega
                      subst hbeq
                      have hult2 : (BitVec.ofNat 64 nbytes.toNat).ult nbytes = false := by
                        simp [BitVec.ult]
                      sym =>
                        fsteps
                        tactic =>
                          have htail :
                              (region (dst + BitVec.ofNat 64 nbytes.toNat) (capDst - nbytes.toNat) ⋆
                               (bytes src bsSrc ⋆ bytes dst (bsSrc.take nbytes.toNat) ⋆ R)) m2 :=
                            sep_cast hm2 (by ac_rfl)
                          obtain ⟨bsTail, htail_len, hm_t⟩ := region_sep_elim htail
                          let bsDst := bsSrc.take nbytes.toNat ++ bsTail
                          have htake_len : (bsSrc.take nbytes.toNat).length = nbytes.toNat :=
                            List.length_take_of_le hleSrc
                          have hdst_len : bsDst.length = capDst := by
                            dsimp only [bsDst]; rw [List.length_append, htake_len, htail_len]; omega
                          have hdst_take : bsDst.take nbytes.toNat = bsSrc.take nbytes.toNat := by
                            dsimp only [bsDst]
                            rw [List.take_append_of_le_length (by omega),
                              List.take_of_length_le (by omega)]
                          refine hQ bsDst m2 hdst_len hdst_take ?_
                          rw [bytes_append_eq (by rw [htake_len, htail_len]; omega), htake_len]
                          framecalc using hm_t) )

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
