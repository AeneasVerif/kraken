/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.BvaHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FilterHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# WP Soundness Proof for `kissat_factor_filter_row`
(`Proofs.Factor.kissat_factor_filter_row`)

Verifies `Src.Factor.kissat_factor_filter_row_body` against `Spec.Factor.factorFilterRowSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Src.Factor

/-! ## 0. Pure `Nat`, `BitVec`, `FMem` & Direct Memory Micro-Kit -/

private theorem fr_sub_succ_eq {a b rem : Nat} (h : a - b = rem + 1) : rem = a - (b + 1) := by
  rw [Nat.sub_add_eq, h, Nat.add_sub_cancel]
private theorem fr_sub_ne_zero {a b : Nat} (h : a < b) : b - a ≠ 0 :=
  fun hz => Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hz) h
private theorem fr_sub_lt_succ {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem fr_eq_pred_of_lt_not_lt {t s : Nat} (hlt : t < s) (hge : ¬ t < s - 1) :
    t = s - 1 :=
  Nat.le_antisymm (Nat.le_sub_one_of_lt hlt) (Nat.le_of_not_lt hge)
private theorem fr_lt30_of_dimacs {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 30 :=
  Nat.lt_trans h (by decide : 2 * dimacsBound < 2 ^ 30)
private theorem fr_lt32_of_lt30 {n : Nat} (h : n < 2 ^ 30) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide : 2 ^ 30 < 2 ^ 32)
private theorem fr_lt64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide : 2 ^ 32 < 2 ^ 64)
private theorem fr_getElem_getD {α : Type} {xs : List α} {i : Nat} (d : α) (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem fr_two_mul_add1_lt {x n : Nat} (h : x < 2 * n) : 2 * x + 1 < 4 * n := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem fr_bv32_ofNat_toNat_self (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x :=
  BitVec.eq_of_toNat_eq (Common.bv32_ofNat_toNat x.isLt)
private theorem fr_bv32_zext64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, Common.bv64_ofNat_toNat (fr_lt64_of_lt32 x.isLt)])
private theorem fr_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]
private theorem fr_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  rw [← Common.bv64_mul4_eq]
private theorem fr_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (1 * idx.toNat) := by
  rw [Nat.one_mul, fr_bv32_zext64_eq_ofNat]
private theorem fr_addr_u32_add2 (base : BitVec 64) (qw : BitVec 32) :
    base + (qw.setWidth 64 + 2#64) * 4#64 = base + BitVec.ofNat 64 (4 * (qw.toNat + 2)) := by
  rw [← Common.bv64_mul4_eq,
    Common.bv64_add2_toNat (by
      rw [Common.bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add_right qw.isLt 2) (by decide)),
    Common.bv32_setWidth64_toNat]
private theorem fr_addr_u32_add3 (base : BitVec 64) (qw k : BitVec 32) :
    base + (qw.setWidth 64 + 3#64 + k.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (4 * (qw.toNat + 3 + k.toNat)) := by
  have hbd : (qw.setWidth 64).toNat + 3 + k.toNat < 2 ^ 64 := by
    rw [Common.bv32_setWidth64_toNat]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right qw.isLt 3) k.isLt) (by decide)
  rw [← Common.bv64_mul4_eq, Common.bv64_add3_zext_toNat hbd, Common.bv32_setWidth64_toNat]
private theorem fr_shl1_toNat (q : BitVec 32) :
    (q.setWidth 64 <<< (1 : Nat)).toNat = 2 * q.toNat := by
  rw [Common.bv64_shl1_lt63_toNat (by
    rw [Common.bv32_setWidth64_toNat]; exact Nat.lt_trans q.isLt (by decide)),
    Common.bv32_setWidth64_toNat]
private theorem fr_shl1_add1_toNat (q : BitVec 32) :
    (q.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * q.toNat + 1 := by
  rw [Common.bv64_add1_toNat (by
    rw [fr_shl1_toNat]
    exact Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left q.isLt (by decide)) 1)
      (by decide)), fr_shl1_toNat]
private theorem fr_addr_shl1 (base : BitVec 64) (q : BitVec 32) :
    base + (q.setWidth 64 <<< (1 : Nat)) * 4#64 = base + BitVec.ofNat 64 (4 * (2 * q.toNat)) := by
  rw [← Common.bv64_mul4_eq, fr_shl1_toNat]
private theorem fr_addr_shl1_add1 (base : BitVec 64) (q : BitVec 32) :
    base + (q.setWidth 64 <<< (1 : Nat) + 1#64) * 4#64 =
      base + BitVec.ofNat 64 (4 * (2 * q.toNat + 1)) := by
  rw [← Common.bv64_mul4_eq, fr_shl1_add1_toNat]
private theorem fr_bv8_bit0_ne (x : BitVec 8) :
    ((x.setWidth 32 &&& (BitVec.setWidth 8 1#32).setWidth 32) !=
      (BitVec.setWidth 8 0#32).setWidth 32) = decide ((x &&& 1#8) ≠ 0#8) := by revert x; decide
private theorem fr_bv8_or2 (x : BitVec 8) :
    (x.setWidth 32 ||| (BitVec.setWidth 8 2#32).setWidth 32).setWidth 8 = x ||| 2#8 := by
  revert x; decide
private theorem fr_bv8_clr2 (x : BitVec 8) :
    (x.setWidth 32 &&& (BitVec.setWidth 8 253#32).setWidth 32).setWidth 8 = x &&& ~~~2#8 := by
  revert x; decide

private theorem sep_swap2 (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]
private theorem sep_rot2 (A B C D : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ D))) = (C ⋆ (A ⋆ (B ⋆ D))) := by rw [sep_swap2 B C D, sep_swap2 A C]
private theorem sep_rot3 (A B C D E : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) = (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) := by
  rw [sep_swap2 C D E, sep_rot2 A B D]
private theorem sep_rot4 (A B C D E F : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) = (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) := by
  rw [sep_swap2 D E F, sep_rot3 A B C E]
private theorem sep_rot5 (A B C D E F G : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) = (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ G)))))) := by
  rw [sep_swap2 E F G, sep_rot4 A B C D F]
private theorem sep_rot6 (A B C D E F G H : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ H))))))) =
      (G ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ H))))))) := by
  rw [sep_swap2 F G H, sep_rot5 A B C D E G]

private def FMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (lm : List (BitVec 8)) (ar sb : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆
    (array (t := i8) h.lit_mark lm ⋆
      (array (t := i32) h.arena ar ⋆
        (array (t := i32) h.scratch_buf sb ⋆
          (array (t := i32) h.watch_vec vs.watch_vec ⋆
            (array (t := i32) h.repr vs.repr ⋆
              (array (t := i32) h.watch_stk vs.watch_stk ⋆ R))))))) m

private theorem fMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorFilterRowArrs vs ⋆ R) m) :
    FMem hp h vs vs.lit_mark vs.arena vs.scratch_buf R m := by
  simp only [factorFilterRowArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  unfold FMem
  rw [sep_rot2 (array (t := i32) h.watch_vec vs.watch_vec) (array (t := i32) h.repr vs.repr)
      (array (t := i32) h.arena vs.arena),
    sep_rot3 (array (t := i32) h.watch_vec vs.watch_vec) (array (t := i32) h.repr vs.repr)
      (array (t := i32) h.watch_stk vs.watch_stk) (array (t := i32) h.scratch_buf vs.scratch_buf)]
    at hm
  exact hm

private theorem fMem_to_arrSet {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FMem hp (h.set_ant_sz ant') vs vs.lit_mark vs.arena sb R m) :
    (Eq ((h.set_ant_sz ant').At hp) ⋆
      ArrSet (h.set_ant_sz ant') factorFilterRowArrs (vs.set .scratch_buf sb) ⋆ R) m := by
  simp only [factorFilterRowArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  unfold FMem at hm
  rw [sep_rot2 (array (t := i32) (h.set_ant_sz ant').watch_vec vs.watch_vec)
      (array (t := i32) (h.set_ant_sz ant').repr vs.repr)
      (array (t := i32) (h.set_ant_sz ant').arena vs.arena),
    sep_rot3 (array (t := i32) (h.set_ant_sz ant').watch_vec vs.watch_vec)
      (array (t := i32) (h.set_ant_sz ant').repr vs.repr)
      (array (t := i32) (h.set_ant_sz ant').watch_stk vs.watch_stk)
      (array (t := i32) (h.set_ant_sz ant').scratch_buf sb)]
  exact hm

private theorem fMem_to_matchLarge {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FMem hp h vs lm ar sb R m) :
    (Eq (h.At hp) ⋆ ArrSet h factorMatchLargeArrs ((vs.set .lit_mark lm).set .arena ar) ⋆
      (array (t := i32) h.scratch_buf sb ⋆
        (array (t := i32) h.watch_vec vs.watch_vec ⋆
          (array (t := i32) h.repr vs.repr ⋆
            (array (t := i32) h.watch_stk vs.watch_stk ⋆ R))))) m := by
  simp only [factorMatchLargeArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  exact hm

section MemOps
variable {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
  {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem fMem_load_hdr {off : Nat} {val : BitVec 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : FMem hp h vs lm ar sb R m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ _) m := hm
  rw [hsp, sep_assoc] at hm1; exact loadVal_cell64 hm1

private theorem fMem_store_ant (v : BitVec 64) (hm : FMem hp h vs lm ar sb R m) :
    storeOk m i64 (hp + 1136#64) ∧
      FMem hp (h.set_ant_sz v) vs lm ar sb R (storeMem m i64 (hp + 1136#64) v) := by
  have hlen : 1136 + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes 1136 8 hlen hfit
  rw [FullHdr.slice_ant_sz h] at hsp; have hm1 : (bytes hp h.toBytes ⋆ _) m := hm
  rw [hsp, sep_assoc] at hm1
  have hst := store_cell64 v hm1
  refine ⟨hst.1, ?_⟩
  unfold FMem; show (bytes hp (h.set_ant_sz v).toBytes ⋆ _) _
  rw [← FullHdr.set_ant_sz_toBytes h v,
    bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) 1136 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]
  exact hst.2

private theorem fMem_load_lm {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : FMem hp h vs lm ar sb R m) :
    loadVal m i8 (h.lit_mark + l.setWidth 64) = some (lm[l.toNat]'hlt) := by
  unfold FMem at hm; rw [sep_swap2] at hm
  rw [fr_addr_u8]; exact loadVal_array (t := i8) (by decide) hlt hm

private theorem fMem_store_lm {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : FMem hp h vs lm ar sb R m) (v : BitVec 8) :
    storeOk m i8 (h.lit_mark + l.setWidth 64) ∧
      FMem hp h vs (lm.set l.toNat v) ar sb R (storeMem m i8 (h.lit_mark + l.setWidth 64) v) := by
  unfold FMem at hm; rw [sep_swap2] at hm
  rw [fr_addr_u8]; have hst := store_array (t := i8) v (by decide) hlt hm
  exact ⟨hst.1, by unfold FMem; rw [sep_swap2]; exact hst.2⟩

private theorem fMem_store_lm_or2 {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : FMem hp h vs lm ar sb R m) :
    let v := ((lm[l.toNat]'hlt).setWidth 32 ||| (BitVec.setWidth 8 2#32).setWidth 32).setWidth 8
    storeOk m i8 (h.lit_mark + l.setWidth 64) ∧
      FMem hp h vs (lm.set l.toNat ((lm[l.toNat]'hlt) ||| 2#8)) ar sb R
        (storeMem m i8 (h.lit_mark + l.setWidth 64) v) := by
  have hst := fMem_store_lm hlt hm
    (((lm[l.toNat]'hlt).setWidth 32 ||| (BitVec.setWidth 8 2#32).setWidth 32).setWidth 8)
  exact ⟨hst.1, (congrArg (fun v' => FMem hp h vs (lm.set l.toNat v') ar sb R _)
    (fr_bv8_or2 _)).mp hst.2⟩

private theorem fMem_store_lm_clr2 {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : FMem hp h vs lm ar sb R m) :
    let v := ((lm[l.toNat]'hlt).setWidth 32 &&& (BitVec.setWidth 8 253#32).setWidth 32).setWidth 8
    storeOk m i8 (h.lit_mark + l.setWidth 64) ∧
      FMem hp h vs (lm.set l.toNat ((lm[l.toNat]'hlt) &&& ~~~2#8)) ar sb R
        (storeMem m i8 (h.lit_mark + l.setWidth 64) v) := by
  have hst := fMem_store_lm hlt hm
    (((lm[l.toNat]'hlt).setWidth 32 &&& (BitVec.setWidth 8 253#32).setWidth 32).setWidth 8)
  exact ⟨hst.1, (congrArg (fun v' => FMem hp h vs (lm.set l.toNat v') ar sb R _)
    (fr_bv8_clr2 _)).mp hst.2⟩

private theorem fMem_load_ar {ptr : BitVec 64} {n : Nat}
    (heq : ptr = h.arena + BitVec.ofNat 64 (4 * n)) (hlt : n < ar.length)
    (hm : FMem hp h vs lm ar sb R m) : loadVal m i32 ptr = some (ar[n]'hlt) := by
  unfold FMem at hm; rw [sep_rot2] at hm
  rw [heq]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem fMem_store_ar {ptr : BitVec 64} {n : Nat}
    (heq : ptr = h.arena + BitVec.ofNat 64 (4 * n)) (hlt : n < ar.length)
    (hm : FMem hp h vs lm ar sb R m) (v : BitVec 32) :
    storeOk m i32 ptr ∧
      FMem hp h vs lm (ar.set n v) sb R (storeMem m i32 ptr v) := by
  unfold FMem at hm; rw [sep_rot2] at hm
  rw [heq]; have hst := store_array (t := i32) v (by decide) hlt hm
  exact ⟨hst.1, by unfold FMem; rw [sep_rot2]; exact hst.2⟩

private theorem fMem_load_sb {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n)
    (hlt : n < sb.length) (hm : FMem hp h vs lm ar sb R m) :
    loadVal m i32 (h.scratch_buf + idx.setWidth 64 * 4#64) = some (sb[n]'hlt) := by
  unfold FMem at hm; rw [sep_rot3] at hm
  rw [fr_addr_u32, hn]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem fMem_store_sb {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n)
    (hlt : n < sb.length) (hm : FMem hp h vs lm ar sb R m) (v : BitVec 32) :
    storeOk m i32 (h.scratch_buf + idx.setWidth 64 * 4#64) ∧
      FMem hp h vs lm ar (sb.set n v) R
        (storeMem m i32 (h.scratch_buf + idx.setWidth 64 * 4#64) v) := by
  unfold FMem at hm; rw [sep_rot3] at hm
  rw [fr_addr_u32, hn]; have hst := store_array (t := i32) v (by decide) hlt hm
  exact ⟨hst.1, by unfold FMem; rw [sep_rot3]; exact hst.2⟩

private theorem fMem_load_wv {ptr : BitVec 64} {n : Nat}
    (heq : ptr = h.watch_vec + BitVec.ofNat 64 (4 * n)) (hlt : n < vs.watch_vec.length)
    (hm : FMem hp h vs lm ar sb R m) : loadVal m i32 ptr = some (vs.watch_vec[n]'hlt) := by
  unfold FMem at hm; rw [sep_rot4] at hm
  rw [heq]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem fMem_load_rp {l : BitVec 32} (hlt : l.toNat < vs.repr.length)
    (hm : FMem hp h vs lm ar sb R m) :
    loadVal m i32 (h.repr + l.setWidth 64 * 4#64) = some (vs.repr[l.toNat]'hlt) := by
  unfold FMem at hm; rw [sep_rot5] at hm
  rw [fr_addr_u32]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem fMem_load_ws {idx : BitVec 64} (hlt : idx.toNat < vs.watch_stk.length)
    (hm : FMem hp h vs lm ar sb R m) :
    loadVal m i32 (h.watch_stk + idx * 4#64) = some (vs.watch_stk[idx.toNat]'hlt) := by
  unfold FMem at hm; rw [sep_rot6] at hm
  rw [fr_addr_u64]; exact loadVal_array (t := i32) (by decide) hlt hm

end MemOps

/-! ## 1. Shell & Prefix Combinators (Zero-`head_wp`, Curried, Depth-Flattening) -/

section Shells
variable {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}

private theorem fr_prologue
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {nrow_off par_off cur_qn : BitVec 32}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i64] → Expr Val Cont [i32]}
    (hm : FMem hp h vs vs.lit_mark vs.arena vs.scratch_buf R m)
    (hk : ∀ tk0, wp Γ Q X (k h.watch_vec h.watch_stk h.arena h.lit_mark h.scratch_buf h.repr
      (par_off - nrow_off, ()) (tk0, ())) m) :
    wp Γ Q X (
    .let_ (Op.mk (.add i64) (.var hp, .imm 104#64, ())) fun p1 => .load i64 (.var p1.fst) fun ld =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 120#64, ())) fun p2 => .load i64 (.var p2.fst) fun ld1 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 112#64, ())) fun p3 => .load i64 (.var p3.fst) fun ld2 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 808#64, ())) fun p4 => .load i64 (.var p4.fst) fun ld3 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 920#64, ())) fun p5 => .load i64 (.var p5.fst) fun ld4 =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 816#64, ())) fun p6 => .load i64 (.var p6.fst) fun ld5 =>
    .let_ (Op.mk (.sub i32) (.var par_off, .var nrow_off, ())) fun p7 =>
    .let_ (Op.mk (.zext 32 64) (.var cur_qn, ())) fun p8 =>
    .call (as := [i64]) (bs := [i64]) "kissat_factor_clause_lines" (.var p8.fst, ()) fun p9 =>
    .let_ (Op.mk (.add i64) (.imm 1#64, .var p9.fst, ())) fun p10 =>
    k ld ld1 ld2 ld3 ld4 ld5 p7 p10) m :=
  ⟨_, fMem_load_hdr (by decide) (FullHdr.slice_watch_vec h) hm,
   _, fMem_load_hdr (by decide) (FullHdr.slice_watch_stk h) hm,
   _, fMem_load_hdr (by decide) (FullHdr.slice_arena h) hm,
   _, fMem_load_hdr (by decide) (FullHdr.slice_lit_mark h) hm,
   _, fMem_load_hdr (by decide) (FullHdr.slice_scratch_buf h) hm,
   _, fMem_load_hdr (by decide) (FullHdr.slice_repr h) hm,
   wp_call_of_spec _ _ (hClines _ _ _ _ (hk (1#64 + factorClauseLines (cur_qn.setWidth 64))))⟩

private theorem fr_outer_body_step {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    {row_off cur_qn max_new nq qi : BitVec 32} {J : Cont [i32, i32, i64]}
    {eClean : Expr Val Cont [i32]}
    {eBin eLarge : BitVec 32 → Tup Cont [[i32, i64]] → Expr Val Cont [i32]}
    {α : Type _} (proj : α → Tup Val [i32, i64]) (StepInv : α → Mem 64 → Prop)
    (hro_le : row_off.toNat + cur_qn.toNat ≤ sb.length)
    (hro_u32 : row_off.toNat + cur_qn.toNat < 2 ^ 32)
    (hm : FMem hp h vs lm ar sb R m)
    (hClean : ∀ m1, FMem hp h vs lm ar sb R m1 → wp Γ Q X eClean m1)
    (hStep : qi.toNat < cur_qn.toNat → ∀ st m1, StepInv st m1 →
      J ((proj st).1, qi + 1#32, (proj st).2.1, ()) m1)
    (hBin : ∀ (hqi_lt : qi.toNat < cur_qn.toNat), nq.toNat < max_new.toNat →
      ∀ qw, qw = sb[row_off.toNat + qi.toNat]'(Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left hqi_lt _) hro_le) →
      ∀ (Jstep : Cont [i32, i64]), (∀ st m1, StepInv st m1 → Jstep (proj st) m1) →
      (qw &&& 0x80000000#32) ≠ 0#32 → wp Γ Q X (eBin qw (Jstep, ())) m)
    (hLarge : ∀ (hqi_lt : qi.toNat < cur_qn.toNat), nq.toNat < max_new.toNat →
      ∀ qw, qw = sb[row_off.toNat + qi.toNat]'(Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left hqi_lt _) hro_le) →
      ∀ (Jstep : Cont [i32, i64]), (∀ st m1, StepInv st m1 → Jstep (proj st) m1) →
      (qw &&& 0x80000000#32) = 0#32 → wp Γ Q X (eLarge qw (Jstep, ())) m) :
    wp Γ Q X (
      .group (sig := [[]]) (fun _ => .cons (fun _ => eClean) .nil) fun Js1 =>
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var qi, .var cur_qn, ())) fun p12 =>
      .jnz (.var p12.fst)
        (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var nq, .var max_new, ())) fun p13 =>
         .jnz (.var p13.fst)
           (.let_ (Op.mk (.add i32) (.var row_off, .var qi, ())) fun p14 =>
            .let_ (Op.mk (.zext 32 64) (.var p14.fst, ())) fun p15 =>
            .let_ (Op.mk (.mul i64) (.var p15.fst, .imm 4#64, ())) fun p16 =>
            .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var p16.fst, ())) fun p17 =>
            .load i32 (.var p17.fst) fun ld6 =>
            .group (sig := [[i32, i64]])
              (fun _ => .cons (fun p =>
                .let_ (Op.mk (.add i32) (.var qi, .imm 1#32, ())) fun p18 =>
                .jump J (.var p.fst, .var p18.fst, .var p.snd.fst, ())) .nil) fun Js =>
            .let_ (Op.mk (.and i32) (.var ld6, .imm 2147483648#32, ())) fun p18 =>
            .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p18.fst, .imm 0#32, ())) fun p19 =>
            .jnz (.var p19.fst) (eBin ld6 Js) (eLarge ld6 Js))
           (.jump Js1.fst ()))
        (.jump Js1.fst ())) m := by
  refine wp_join0 (FMem hp h vs lm ar sb R) (fun _ m1 hm1 => hClean m1 hm1) fun _ hJcl =>
    ⟨fun h1 => ?_, fun _ => hJcl m hm⟩
  have hqi_lt := of_decide_eq_true h1
  refine ⟨fun h2 => ?_, fun _ => hJcl m hm⟩
  refine ⟨_, fMem_load_sb
    (Common.bv32_add_toNat (Nat.lt_trans (Nat.add_lt_add_left hqi_lt _) hro_u32))
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _) hro_le) hm, ?_⟩
  refine wp_join_state proj StepInv (fun _ st m1 hst => hStep hqi_lt st m1 hst) fun Jstep hJstep =>
    ⟨fun hb => hBin hqi_lt (of_decide_eq_true h2) _ rfl Jstep hJstep (bne_iff_ne.mp hb),
     fun hb => hLarge hqi_lt (of_decide_eq_true h2) _ rfl Jstep hJstep (bne_eq_false_iff_eq.mp hb)⟩

private theorem fr_large_shell {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    {nq qw csz : BitVec 32} {tk : BitVec 64}
    {eClr : BitVec 32 → Tup Val [i32, i64] → Expr Val Cont [i32]}
    {eMatch : Tup Val [i64] → Tup Val [i32, i32, i32, i32] → Tup Cont [[i32, i64]] →
      Expr Val Cont [i32]}
    {eMark : BitVec 32 → Tup Cont [[i32, i32, i32, i32]] → Tup Cont [[i32, i32, i32, i32]] →
      Tup Val [i32, i32, i32, i32] → Expr Val Cont [i32]}
    {βM αM αC : Type _}
    (projBrk : βM → Tup Val [i32, i32, i32, i32]) (BrkPost : βM → Mem 64 → Prop)
    (projLp : αM → Tup Val [i32, i32, i32, i32]) (μ : αM → Nat) (LpInv : αM → Mem 64 → Prop)
    (projC : αC → Tup Val [i32, i64]) (ClrInv : βM → αC → Mem 64 → Prop)
    (hlt : qw.toNat + 2 < ar.length) (hcsz : csz = ar[qw.toNat + 2]'hlt)
    (hm : FMem hp h vs lm ar sb R m)
    (hInit : ∃ st0, projLp st0 = (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, ()) ∧ LpInv st0 m)
    (hMark : ∀ (B L : Cont [i32, i32, i32, i32]) st m1,
      (∀ bst m2, BrkPost bst m2 → B (projBrk bst) m2) →
      (∀ st' m2, μ st' < μ st → LpInv st' m2 → L (projLp st') m2) →
      LpInv st m1 → wp Γ Q X (eMark csz (B, ()) (L, ()) (projLp st)) m1)
    (hClr : ∀ bst m1, BrkPost bst m1 →
      ∀ stc m2, ClrInv bst stc m2 → wp Γ Q X (eClr csz (projC stc)) m2)
    (hSkip : ∀ bst m1, BrkPost bst m1 →
      ∃ stc0, projC stc0 = (nq, tk + 1#64, ()) ∧ ClrInv bst stc0 m1)
    (hMatch : ∀ bst m1, BrkPost bst m1 →
      ∀ (Jclr : Cont [i32, i64]), (∀ stc m2, ClrInv bst stc m2 → Jclr (projC stc) m2) →
        (projBrk bst).2.2.1 = 1#32 → (projBrk bst).1 ≠ 0xFFFFFFFF#32 →
        wp Γ Q X (eMatch (tk + 1#64, ()) (projBrk bst) (Jclr, ())) m1) :
    wp Γ Q X (
      .let_ (Op.mk (.zext 32 64) (.var qw, ())) fun p20 =>
      .let_ (Op.mk (.add i64) (.var p20.fst, .imm 2#64, ())) fun p21 =>
      .let_ (Op.mk (.mul i64) (.var p21.fst, .imm 4#64, ())) fun p22 =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var p22.fst, ())) fun p23 =>
      .load i32 (.var p23.fst) fun ld7 =>
      .let_ (Op.mk (.add i64) (.var tk, .imm 1#64, ())) fun p24 =>
      .group (sig := [[i32, i32, i32, i32]])
        (fun _ => .cons (fun p25 =>
          .group (sig := [[i32, i64]]) (fun _ => .cons (fun p => eClr ld7 p) .nil) fun JsClr =>
          .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p25.snd.snd.fst, .imm 1#32, ())) fun p26 =>
          .jnz (.var p26.fst)
            (.let_ (Op.mk (.cmp .ne i32 .bool rfl)
                (.var p25.fst, .imm 4294967295#32, ())) fun p27 =>
             .jnz (.var p27.fst) (eMatch p24 p25 JsClr)
               (.jump JsClr.fst (.var nq, .var p24.fst, ())))
            (.jump JsClr.fst (.var nq, .var p24.fst, ()))) .nil) fun JsBrk =>
      .group (sig := [[i32, i32, i32, i32]])
        (fun JsLp => .cons (fun p => eMark ld7 JsBrk JsLp p) .nil) fun JsLp =>
      .jump JsLp.fst (.imm 4294967295#32, .imm 4294967295#32, .imm 0#32, .imm 0#32, ())) m := by
  subst hcsz
  refine ⟨_, fMem_load_ar (fr_addr_u32_add2 h.arena qw) hlt hm, ?_⟩
  refine wp_while_break_state projBrk BrkPost projLp μ LpInv ?_ hMark ?_
  · intro _ bst m1 hbst
    refine wp_join_state projC (ClrInv bst)
      (fun _ stc m2 hstc => hClr bst m1 hbst stc m2 hstc) fun Jclr hJclr => ?_
    obtain ⟨stc0, hproj0, hinv0⟩ := hSkip bst m1 hbst
    have hskip : Jclr (nq, tk + 1#64, ()) m1 := hproj0 ▸ hJclr stc0 m1 hinv0
    exact ⟨fun hfc => ⟨fun hml =>
      hMatch bst m1 hbst Jclr hJclr (beq_iff_eq.mp hfc) (bne_iff_ne.mp hml),
      fun _ => hskip⟩, fun _ => hskip⟩
  · intro _ _ _ hL
    obtain ⟨st0, hproj0, hinv0⟩ := hInit
    exact wp_jump_state st0 hproj0.symm (hL st0 m hinv0)

private theorem fr_bin_head
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    {qw : BitVec 32} {tk : BitVec 64}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i32]}
    (h0 : 2 * (qw &&& 2147483647#32).toNat < vs.watch_vec.length)
    (h1 : 2 * (qw &&& 2147483647#32).toNat + 1 < vs.watch_vec.length)
    (hrp : (qw &&& 2147483647#32).toNat < vs.repr.length)
    (hm : FMem hp h vs lm ar sb R m)
    (hk : ∀ qoff qend tk',
      qoff = (vs.watch_vec[2 * (qw &&& 2147483647#32).toNat]'h0).setWidth 64 →
      qend = qoff + (vs.watch_vec[2 * (qw &&& 2147483647#32).toNat + 1]'h1).setWidth 64 →
      wp Γ Q X (k (qoff, ()) (qend, ()) (tk', ())) m) :
    wp Γ Q X (
      .let_ (Op.mk (.and i32) (.var qw, .imm 2147483647#32, ())) fun p20 =>
      .let_ (Op.mk (.zext 32 64) (.var p20.fst, ())) fun p21 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p22 =>
      .let_ (Op.mk (.shl i64) (.var p21.fst, .var p22.fst, ())) fun p23 =>
      .let_ (Op.mk (.mul i64) (.var p23.fst, .imm 4#64, ())) fun p24 =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p24.fst, ())) fun p25 =>
      .load i32 (.var p25.fst) fun ld7 =>
      .let_ (Op.mk (.zext 32 64) (.var ld7, ())) fun p26 =>
      .let_ (Op.mk (.zext 32 64) (.var p20.fst, ())) fun p27 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p28 =>
      .let_ (Op.mk (.shl i64) (.var p27.fst, .var p28.fst, ())) fun p29 =>
      .let_ (Op.mk (.add i64) (.var p29.fst, .imm 1#64, ())) fun p30 =>
      .let_ (Op.mk (.mul i64) (.var p30.fst, .imm 4#64, ())) fun p31 =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p31.fst, ())) fun p32 =>
      .load i32 (.var p32.fst) fun ld =>
      .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p33 =>
      .let_ (Op.mk (.add i64) (.var p26.fst, .var p33.fst, ())) fun p34 =>
      .let_ (Op.mk (.add i64) (.var tk, .imm 1#64, ())) fun p35 =>
      .let_ (Op.mk (.zext 32 64) (.var p20.fst, ())) fun p36 =>
      .let_ (Op.mk (.mul i64) (.var p36.fst, .imm 4#64, ())) fun p37 =>
      .let_ (Op.mk (.add i64) (.var h.repr, .var p37.fst, ())) fun p38 =>
      .load i32 (.var p38.fst) fun ld' =>
      .let_ (Op.mk (.zext 32 64) (.var ld', ())) fun p39 =>
      .call (as := [i64]) (bs := [i64]) "kissat_factor_clause_lines" (.var p39.fst, ()) fun p40 =>
      .let_ (Op.mk (.add i64) (.var p35.fst, .var p40.fst, ())) fun p41 =>
      k p26 p34 p41) m :=
  ⟨_, fMem_load_wv (fr_addr_shl1 h.watch_vec _) h0 hm,
   _, fMem_load_wv (fr_addr_shl1_add1 h.watch_vec _) h1 hm,
   _, fMem_load_rp hrp hm,
   wp_call_of_spec _ _ (hClines _ _ _ _ (hk _ _
     (tk + 1#64 + factorClauseLines ((vs.repr[(qw &&& 2147483647#32).toNat]'hrp).setWidth 64))
     rfl rfl))⟩

private theorem fr_match_head
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    {ml md : BitVec 32} {tk1 : BitVec 64}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i32]}
    (h0 : 2 * ml.toNat < vs.watch_vec.length) (h1 : 2 * ml.toNat + 1 < vs.watch_vec.length)
    (hm : FMem hp h vs lm ar sb R m)
    (hk : ∀ moff mend tk2,
      moff = (vs.watch_vec[2 * ml.toNat]'h0).setWidth 64 →
      mend = moff + (vs.watch_vec[2 * ml.toNat + 1]'h1).setWidth 64 →
      wp Γ Q X (k (moff, ()) (mend, ()) (tk2, ())) m) :
    wp Γ Q X (
      .let_ (Op.mk (.zext 32 64) (.var ml, ())) fun p28 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p29 =>
      .let_ (Op.mk (.shl i64) (.var p28.fst, .var p29.fst, ())) fun p30 =>
      .let_ (Op.mk (.mul i64) (.var p30.fst, .imm 4#64, ())) fun p31 =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p31.fst, ())) fun p32 =>
      .load i32 (.var p32.fst) fun ld8 =>
      .let_ (Op.mk (.zext 32 64) (.var ld8, ())) fun p33 =>
      .let_ (Op.mk (.zext 32 64) (.var ml, ())) fun p34 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p35 =>
      .let_ (Op.mk (.shl i64) (.var p34.fst, .var p35.fst, ())) fun p36 =>
      .let_ (Op.mk (.add i64) (.var p36.fst, .imm 1#64, ())) fun p37 =>
      .let_ (Op.mk (.mul i64) (.var p37.fst, .imm 4#64, ())) fun p38 =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p38.fst, ())) fun p39 =>
      .load i32 (.var p39.fst) fun ld =>
      .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p40 =>
      .let_ (Op.mk (.add i64) (.var p33.fst, .var p40.fst, ())) fun p41 =>
      .let_ (Op.mk (.add i64) (.var tk1, .imm 1#64, ())) fun p42 =>
      .let_ (Op.mk (.zext 32 64) (.var md, ())) fun p43 =>
      .call (as := [i64]) (bs := [i64]) "kissat_factor_clause_lines" (.var p43.fst, ()) fun p44 =>
      .let_ (Op.mk (.add i64) (.var p42.fst, .var p44.fst, ())) fun p45 =>
      k p33 p41 p45) m :=
  ⟨_, fMem_load_wv (fr_addr_shl1 h.watch_vec _) h0 hm,
   _, fMem_load_wv (fr_addr_shl1_add1 h.watch_vec _) h1 hm,
   wp_call_of_spec _ _ (hClines _ _ _ _
     (hk _ _ (tk1 + 1#64 + factorClauseLines (md.setWidth 64)) rfl rfl))⟩

private theorem fr_jnz_lm_bit0 {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : (x &&& 1#8) ≠ 0#8 → wp Γ Q X e₁ m) (hF : (x &&& 1#8) = 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (
      .let_ (Op.mk (.trunc 32 8) (.imm 1#32, ())) fun p2 =>
      .let_ (Op.mk (.zext 8 32) (.var x, ())) fun p3 =>
      .let_ (Op.mk (.zext 8 32) (.var p2.fst, ())) fun p4 =>
      .let_ (Op.mk (.and i32) (.var p3.fst, .var p4.fst, ())) fun p5 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p6 =>
      .let_ (Op.mk (.zext 8 32) (.var p6.fst, ())) fun p7 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p5.fst, .var p7.fst, ())) fun p8 =>
      .jnz (.var p8.fst) e₁ e₂) m :=
  ⟨fun h1 => hT (of_decide_eq_true (fr_bv8_bit0_ne x ▸ h1)),
   fun h0 => hF (Decidable.not_not.mp (of_decide_eq_false (fr_bv8_bit0_ne x ▸ h0)))⟩

end Shells

/-! ## 2. Pure Watch-Slice & Invariant Transition Helpers -/

private def RowStepInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (step : Nat) (row_off nrow_off par_off cur_qn best_lit : BitVec 32)
    (hp : BitVec 64) (R : Mem 64 → Prop) (nq : BitVec 32)
    (lm : List (BitVec 8)) (ar sb : List (BitVec 32)) (m : Mem 64) : Prop :=
  nq.toNat ≤ par_off.toNat - nrow_off.toNat ∧
  FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
    cur_qn.toNat best_lit.toNat nq.toNat sb ∧
  FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar ∧
  FMem hp h vs lm ar sb R m

private def WsLoopInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (lit : Nat) (qend qp : BitVec 64) : Prop :=
  watchOff vs.watch_vec lit ≤ qp.toNat ∧ qp.toNat ≤ qend.toNat ∧
  FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    lit qp.toNat (qend.toNat - qp.toNat)

private theorem filter_ws_init {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lit : Nat} {qoff qend : BitVec 64}
    (ho : qoff.toNat = watchOff vs.watch_vec lit)
    (he : qend.toNat = watchOff vs.watch_vec lit + watchSize vs.watch_vec lit)
    (hsl : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      lit (watchOff vs.watch_vec lit) (watchSize vs.watch_vec lit)) :
    WsLoopInv F_cur h vs lit qend qoff :=
  ⟨ho ▸ Nat.le_refl _, ho ▸ he ▸ Nat.le_add_right _ _,
    by rw [ho, he, Nat.add_sub_cancel_left]; exact hsl⟩

private theorem filter_ws_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lit : Nat} {qend qp : BitVec 64} (hlo : watchOff vs.watch_vec lit ≤ qp.toNat)
    (hlt : qp.toNat < qend.toNat) (hqp1 : (qp + 1#64).toNat = qp.toNat + 1)
    (hnext : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      lit (qp.toNat + 1) (qend.toNat - (qp.toNat + 1))) :
    qend.toNat - (qp + 1#64).toNat < qend.toNat - qp.toNat ∧
      WsLoopInv F_cur h vs lit qend (qp + 1#64) :=
  ⟨hqp1 ▸ fr_sub_lt_succ hlt, hqp1 ▸ Nat.le_trans hlo (Nat.le_succ _),
    hqp1 ▸ Nat.succ_le_of_lt hlt, hqp1 ▸ hnext⟩

private theorem filter_qp_step {h : FullHdr} {vs : ArrVals} {lit : Nat} {qend qp : BitVec 64}
    (hws_len : vs.watch_stk.length = h.wcap.toNat) (hwlen_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hwc_b30 : h.wcap.toNat < 2 ^ 30)
    (hbd : watchOff vs.watch_vec lit + watchSize vs.watch_vec lit ≤ h.wlen.toNat)
    (he : qend.toNat = watchOff vs.watch_vec lit + watchSize vs.watch_vec lit)
    (hlt : qp.toNat < qend.toNat) :
    qp.toNat < vs.watch_stk.length ∧ (qp + 1#64).toNat = qp.toNat + 1 :=
  have hws : qp.toNat < vs.watch_stk.length :=
    hws_len.symm ▸ Nat.lt_of_lt_of_le (he ▸ hlt) (Nat.le_trans hbd hwlen_le)
  ⟨hws, Common.bv64_add1_toNat (fr_lt64_of_lt32 (fr_lt32_of_lt30
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hws_len ▸ hws)) hwc_b30)))⟩

private theorem filter_wv_setup {h : FullHdr} {vs : ArrVals} {q : BitVec 32}
    (hhb : FactorHdrBounds h) (hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (hwc_b30 : h.wcap.toNat < 2 ^ 30) (hq_cv : q.toNat < 2 * h.cur_vars.toNat)
    (hbd : watchOff vs.watch_vec q.toNat + watchSize vs.watch_vec q.toNat ≤ h.wlen.toNat) :
    q.toNat < 2 * h.max_vars.toNat ∧ 2 * q.toNat < vs.watch_vec.length ∧
    2 * q.toNat + 1 < vs.watch_vec.length ∧
    watchOff vs.watch_vec q.toNat + watchSize vs.watch_vec q.toNat < 2 ^ 64 :=
  have hmv : q.toNat < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hq_cv (Nat.mul_le_mul_left 2 hhb.cur_vars_le)
  have h21 : 2 * q.toNat + 1 < vs.watch_vec.length := hwv_len.symm ▸ fr_two_mul_add1_lt hmv
  ⟨hmv, Nat.lt_trans (Nat.lt_succ_self _) h21, h21,
    fr_lt64_of_lt32 (fr_lt32_of_lt30 (Nat.lt_of_le_of_lt (Nat.le_trans hbd hhb.wlen_le) hwc_b30))⟩

private theorem filter_bin_slice_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {qNat p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws qNat p (endNat - p))
    (hp : p < endNat) (hw : p < ws.length) :
    FactorWatchSliceOk F_cur cv al ar ws qNat (p + 1) (endNat - (p + 1)) ∧
    ((ws[p] &&& 0x80000000#32) ≠ 0#32 →
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [qNat, (ws[p] &&& 0x7FFFFFFF#32).toNat])) := by
  generalize hrem : endNat - p = rem at hs
  cases hs with
  | empty => exact absurd hrem (fr_sub_ne_zero hp)
  | bin hw0 hnz _ _ hent hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0; cases hw0
    exact ⟨(fr_sub_succ_eq hrem) ▸ hrest, fun _ => hent⟩
  | occ hw0 hz _ _ hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0; cases hw0
    exact ⟨(fr_sub_succ_eq hrem) ▸ hrest, fun hnz => absurd hz hnz⟩

private theorem filter_occ_slice_info {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {lit p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws lit p (endNat - p))
    (hp : p < endNat) (hw : p < ws.length) (hz : (ws[p] &&& 0x80000000#32) = 0#32) :
    (ws[p]).toNat ∈ arenaClauseRefs ar al ∧
    FactorWatchSliceOk F_cur cv al ar ws lit (p + 1) (endNat - (p + 1)) := by
  generalize hrem : endNat - p = rem at hs
  cases hs with
  | empty => exact absurd hrem (fr_sub_ne_zero hp)
  | bin hw0 hnz _ _ _ _ =>
    rw [List.getElem?_eq_getElem hw] at hw0; cases hw0; exact absurd hz hnz
  | occ hw0 _ _ href hrest =>
    rw [List.getElem?_eq_getElem hw] at hw0; cases hw0
    exact ⟨href, (fr_sub_succ_eq hrem) ▸ hrest⟩

private theorem filter_clr_lm_transfer {h : FullHdr} {ar ar0 ar' : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {qw csz k : Nat}
    (hlm : LmBit2Inv h ar0 lm0 qw 0 k lm) (hk : k ≤ csz)
    (har : ∀ t, t < csz → ar0[qw + 3 + t]? = ar[qw + 3 + t]?)
    (har' : ∀ t, t < csz → ar'[qw + 3 + t]? = ar[qw + 3 + t]?) :
    LmBit2ClrInv h ar' lm0 qw 0 csz lm := by
  have h0 := lmBit2ClrInv_of_lmBit2Inv hlm hk
  refine ⟨h0.1, h0.2.1, fun l hl hb2 => ?_⟩
  obtain ⟨t, ht1, ht2, hteq⟩ := h0.2.2 l hl hb2
  exact ⟨t, ht1, ht2, by rw [← hteq]; congr 2; exact (har' t ht2).trans (har t ht2).symm⟩

private theorem filter_wv_end_toNat {wvec : List (BitVec 32)} {q : BitVec 32}
    (h0 : 2 * q.toNat < wvec.length) (h1 : 2 * q.toNat + 1 < wvec.length)
    (hfit : watchOff wvec q.toNat + watchSize wvec q.toNat < 2 ^ 64) :
    ((wvec[2 * q.toNat]'h0).setWidth 64).toNat = watchOff wvec q.toNat ∧
    ((wvec[2 * q.toNat]'h0).setWidth 64 + (wvec[2 * q.toNat + 1]'h1).setWidth 64).toNat =
      watchOff wvec q.toNat + watchSize wvec q.toNat := by
  have ho : ((wvec[2 * q.toNat]'h0).setWidth 64).toNat = watchOff wvec q.toNat := by
    unfold watchOff; rw [Common.bv32_setWidth64_toNat, fr_getElem_getD 0#32 h0]
  have hs : ((wvec[2 * q.toNat + 1]'h1).setWidth 64).toNat = watchSize wvec q.toNat := by
    unfold watchSize; rw [Common.bv32_setWidth64_toNat, fr_getElem_getD 0#32 h1]
  exact ⟨ho, by rw [Common.bv64_add_toNat (by rw [ho, hs]; exact hfit), ho, hs]⟩

private theorem filter_bin_push_ok {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {step : Nat} {row_off nrow_off par_off cur_qn best_lit nq qi qw nw : BitVec 32}
    {ar sb : List (BitVec 32)}
    (hno_po : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat) (hqi_lt : qi.toNat < cur_qn.toNat)
    (hout : FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat nq.toNat sb)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar)
    (hqw_orig : qw = vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
    (hbin_flg : (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hq_lt : ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat <
      2 * h.cur_vars.toNat)
    (hent_prev : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat ::
        [((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat])))
    (hent_f_q : (cnfOfClauses F_cur).EntailsClause (cnfClause
      [(vs.scratch_buf[step - 1]?.getD 0#32).toNat,
       ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat]))
    (hw_eq : (nw &&& 0x7FFFFFFF#32) = best_lit)
    (hent_q_nw : (cnfOfClauses F_cur).EntailsClause (cnfClause
      [((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat,
       (nw &&& 0x7FFFFFFF#32).toNat])) :
    FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat (nq.toNat + 1)
      ((sb.set (nrow_off.toNat + nq.toNat) qw).set (par_off.toNat + nq.toNat) qi) ∧
    FilterArInv h vs nrow_off.toNat 0 (nq.toNat + 1)
      ((sb.set (nrow_off.toNat + nq.toNat) qw).set (par_off.toNat + nq.toNat) qi) ar := by
  let qNat := ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat
  have hent_best_q : (cnfOfClauses F_cur).EntailsClause (cnfClause [best_lit.toNat, qNat]) :=
    entailsClause_of_perm (List.Perm.swap _ _ [])
      (by rw [← congrArg BitVec.toNat hw_eq]; exact hent_q_nw)
  have hok_new : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena best_lit.toNat
      (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) [qNat] := by
    dsimp only [FactorRowEntryOk]; rw [ite_eq_left hbin_flg]; exact ⟨hq_lt, rfl, hent_best_q⟩
  have hok_old : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      (vs.scratch_buf[step - 1]?.getD 0#32).toNat
      (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) [qNat] := by
    dsimp only [FactorRowEntryOk]; rw [ite_eq_left hbin_flg]; exact ⟨hq_lt, rfl, hent_f_q⟩
  have hres_lt : ∀ x ∈ [qNat], x < 2 * h.cur_vars.toNat := by
    intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ hq_lt
  have hres_nd : (([qNat] : List Nat).map (· / 2)).Nodup := by simp
  have hno_nq1 : nrow_off.toNat + (nq.toNat + 1) ≤ par_off.toNat := by
    have h1 := Nat.add_le_add_left (Nat.succ_le_of_lt hnq_lt) nrow_off.toNat
    rwa [Nat.add_sub_of_le hno_po] at h1
  have hpo_nq1 : par_off.toNat + (nq.toNat + 1) ≤ h.scratch_cap.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hnq_lt) _) hpo_fit
  have ho_push := filterOutInv_push hout hno_po hpo_fit hnq_lt hqi_lt qi.isLt
    (nw := vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
    hres_lt hres_nd hok_old hok_new hent_prev hent_best_q
  have ha_push := filterArInv_push_bin har_inv hno_nq1 hpo_nq1 (par_idx := qi) hbin_flg
  rw [fr_bv32_ofNat_toNat_self qi, ← hqw_orig] at ho_push
  rw [← hqw_orig] at ha_push
  exact ⟨ho_push, ha_push⟩

private theorem filter_match_lm_sub_res {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {step : Nat} {qw csz : BitVec 32} {ar : List (BitVec 32)} {lm : List (BitVec 8)}
    {res : List Nat}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (har_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (har_eq_qw : ∀ j < arenaClauseSize vs.arena qw.toNat,
      ar[qw.toNat + 3 + j]? = vs.arena[qw.toNat + 3 + j]?)
    (hlm_inv : LmBit2Inv h ar vs.lit_mark qw.toNat 0 csz.toNat lm)
    (hlm1_r : (vs.lit_mark[(vs.scratch_buf[step - 1]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8)
    (hres_perm : res.Perm ((arenaClauseLits vs.arena qw.toNat).filter
      (· != (vs.scratch_buf[step - 1]?.getD 0#32).toNat))) :
    ∀ l < 2 * h.cur_vars.toNat,
      (((vs.set .lit_mark lm).set .arena ar).lit_mark[l]?.getD 0#8 &&& 2#8) ≠ 0#8 → l ∈ res := by
  intro l hl hl_b2; dsimp only [ArrVals.set] at hl_b2
  have hl_mv : l < 2 * h.max_vars.toNat := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv_le)
  obtain ⟨k, _, hk_lt, hk_eq, hb0⟩ := (hlm_inv.2.2 l hl_mv).mp hl_b2
  have hk_vs : (vs.arena[qw.toNat + 3 + k]?.getD 0#32).toNat = l := by
    rw [← hk_eq]; congr 2; exact (har_eq_qw k (hcsz_eq ▸ hk_lt)).symm
  have hmem_qw : l ∈ arenaClauseLits vs.arena qw.toNat := by
    rw [← hk_vs]; exact filter_arena_lit_mem har_len har_le ha hqw_ref (hcsz_eq ▸ hk_lt)
  have hne_f : l ≠ (vs.scratch_buf[step - 1]?.getD 0#32).toNat :=
    fun heq => hlm1_r (heq ▸ hb0)
  exact hres_perm.symm.subset (List.mem_filter.mpr ⟨hmem_qw, bne_iff_ne.mpr hne_f⟩)

private def FilterMatchOk (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (qw best_lit dr : BitVec 32) (res : List Nat) : Prop :=
  arenaClauseGarb ar dr.toNat = false ∧
  (ar[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
  arenaClauseSize ar dr.toNat = arenaClauseSize ar qw.toNat ∧
  best_lit.toNat ∈ arenaClauseLits ar dr.toNat ∧
  (arenaClauseLits ar dr.toNat).Perm (best_lit.toNat :: res) ∧
  res.Perm ((arenaClauseLits ar dr.toNat).filter (· != best_lit.toNat)) ∧
  (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit.toNat :: res))

private theorem filter_match_push_ok {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {step : Nat} {row_off nrow_off par_off cur_qn best_lit nq qi qw dr : BitVec 32}
    {ar sb : List (BitVec 32)} {res : List Nat}
    (hno_po : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat) (hqi_lt : qi.toNat < cur_qn.toNat)
    (hout : FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat nq.toNat sb)
    (har_inv : FilterArInv h vs nrow_off.toNat 0 nq.toNat sb ar)
    (hqw_orig : qw = vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32)
    (hqw_sz3 : 3 ≤ arenaClauseSize vs.arena qw.toNat)
    (hqw_sz5 : arenaClauseSize vs.arena qw.toNat ≤ 5)
    (hres_lt : ∀ x ∈ res, x < 2 * h.cur_vars.toNat) (hres_nd : (res.map (· / 2)).Nodup)
    (hok_old : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      (vs.scratch_buf[step - 1]?.getD 0#32).toNat qw res)
    (hent_prev : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res)))
    (hdr_bin0 : (dr &&& 0x80000000#32) = 0#32)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hdr_lt_cap : dr.toNat < h.arena_cap.toNat)
    (hdr_eq_vs : arenaClauseGarb ar dr.toNat = arenaClauseGarb vs.arena dr.toNat ∧
      arenaClauseSize ar dr.toNat = arenaClauseSize vs.arena dr.toNat ∧
      arenaClauseLits ar dr.toNat = arenaClauseLits vs.arena dr.toNat)
    (hqw_sz_eq : arenaClauseSize ar qw.toNat = arenaClauseSize vs.arena qw.toNat)
    (hmatch : FilterMatchOk F_cur ar qw best_lit dr res) :
    FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat (nq.toNat + 1)
      ((sb.set (nrow_off.toNat + nq.toNat) dr).set (par_off.toNat + nq.toNat) qi) ∧
    FilterArInv h vs nrow_off.toNat 0 (nq.toNat + 1)
      ((sb.set (nrow_off.toNat + nq.toNat) dr).set (par_off.toNat + nq.toNat) qi)
      (ar.set dr.toNat ((ar[dr.toNat]'(har_inv.1.symm ▸ hdr_lt_cap)) ||| 0x02000000#32)) := by
  have hok_new : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      best_lit.toNat dr res := by
    dsimp only [FactorRowEntryOk]; rw [ite_eq_right (fun h => h hdr_bin0)]
    refine ⟨hdr_ref, hdr_eq_vs.1 ▸ hmatch.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hdr_eq_vs.2.1, hmatch.2.2.1, hqw_sz_eq]; exact hqw_sz3
    · rw [← hdr_eq_vs.2.1, hmatch.2.2.1, hqw_sz_eq]; exact hqw_sz5
    · rw [← hdr_eq_vs.2.2]; exact hmatch.2.2.2.1
    · rw [← hdr_eq_vs.2.2]; exact hmatch.2.2.2.2.2.1
    · rw [← hdr_eq_vs.2.2]; exact hmatch.2.2.2.2.1
  have hno_nq1 : nrow_off.toNat + (nq.toNat + 1) ≤ par_off.toNat := by
    have h1 := Nat.add_le_add_left (Nat.succ_le_of_lt hnq_lt) nrow_off.toNat
    rwa [Nat.add_sub_of_le hno_po] at h1
  have hpo_nq1 : par_off.toNat + (nq.toNat + 1) ≤ h.scratch_cap.toNat :=
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hnq_lt) _) hpo_fit
  have hho := filterOutInv_push hout hno_po hpo_fit hnq_lt hqi_lt qi.isLt (nw := dr)
    hres_lt hres_nd (hqw_orig ▸ hok_old) hok_new hent_prev hmatch.2.2.2.2.2.2
  have hnb : (ar[dr.toNat]'(har_inv.1.symm ▸ hdr_lt_cap) &&& 0x02000000#32) = 0#32 := by
    rw [fr_getElem_getD 0#32 (har_inv.1.symm ▸ hdr_lt_cap)]; exact hmatch.2.1
  have hha := (filterArInv_push_large har_inv hno_nq1 hpo_nq1 (par_idx := qi)
    hdr_bin0 hdr_ref hdr_lt_cap hnb).2
  rw [fr_bv32_ofNat_toNat_self qi] at hho
  exact ⟨hho, hha⟩

private theorem filter_row_prep {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {step : Nat} {row_off nrow_off par_off cur_qn best_lit nq qi qw : BitVec 32}
    {sb : List (BitVec 32)}
    (hno_po : nrow_off.toNat ≤ par_off.toNat)
    (hpo_fit : par_off.toNat + (par_off.toNat - nrow_off.toNat) ≤ h.scratch_cap.toNat)
    (hro_le_nro : row_off.toNat + cur_qn.toNat ≤ nrow_off.toNat)
    (hsc_b30 : h.scratch_cap.toNat < 2 ^ 30)
    (hout : FilterOutInv F_cur h vs step row_off.toNat nrow_off.toNat par_off.toNat
      cur_qn.toNat best_lit.toNat nq.toNat sb)
    (hqi_lt : qi.toNat < cur_qn.toNat) (hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat)
    (hidx : row_off.toNat + qi.toNat < sb.length)
    (hqw_def : qw = sb[row_off.toNat + qi.toNat]'hidx) :
    qw = vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 ∧
    nrow_off.toNat + nq.toNat < h.scratch_cap.toNat ∧
    par_off.toNat + nq.toNat < h.scratch_cap.toNat ∧
    (nrow_off + nq).toNat = nrow_off.toNat + nq.toNat ∧
    (par_off + nq).toNat = par_off.toNat + nq.toNat ∧
    (nq + 1#32).toNat = nq.toNat + 1 := by
  have hpo_le_sc : par_off.toNat ≤ h.scratch_cap.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) hpo_fit
  have hro_qi_lt_nro : row_off.toNat + qi.toNat < nrow_off.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _) hro_le_nro
  have hro_qi_lt_sc : row_off.toNat + qi.toNat < h.scratch_cap.toNat :=
    Nat.lt_of_lt_of_le hro_qi_lt_nro (Nat.le_trans hno_po hpo_le_sc)
  have hno_nq_lt_po : nrow_off.toNat + nq.toNat < par_off.toNat := by
    have h1 := Nat.add_lt_add_left hnq_lt nrow_off.toNat
    rwa [Nat.add_sub_of_le hno_po] at h1
  have hno_nq_lt_sc : nrow_off.toNat + nq.toNat < h.scratch_cap.toNat :=
    Nat.lt_of_lt_of_le hno_nq_lt_po hpo_le_sc
  have hpo_nq_lt_sc : par_off.toNat + nq.toNat < h.scratch_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hnq_lt _) hpo_fit
  refine ⟨?_, hno_nq_lt_sc, hpo_nq_lt_sc,
    Common.bv32_add_toNat (fr_lt32_of_lt30 (Nat.lt_trans hno_nq_lt_sc hsc_b30)),
    Common.bv32_add_toNat (fr_lt32_of_lt30 (Nat.lt_trans hpo_nq_lt_sc hsc_b30)),
    Common.bv32_add1_toNat (fr_lt32_of_lt30 (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.succ_le_of_lt hnq_lt) (Nat.sub_le _ _))
      (Nat.lt_of_le_of_lt hpo_le_sc hsc_b30)))⟩
  have hp_eq := hout.2.2.1 (row_off.toNat + qi.toNat) hro_qi_lt_sc
    (fun hx => Nat.not_lt.mpr hx.1 hro_qi_lt_nro)
    (fun hx => Nat.not_lt.mpr (Nat.le_trans hno_po hx.1) hro_qi_lt_nro)
  rw [hqw_def, fr_getElem_getD 0#32 hidx, hp_eq]

private theorem filter_match_spec_mk {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hMatch : Γ.Has "kissat_factor_match_large" factorMatchLargeSpec)
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {hp : BitVec 64} {qw best_lit dr : BitVec 32}
    {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {res : List Nat} {m : Mem 64}
    (hhb : FactorHdrBounds h) (hlen_ml : ArrLensOk h factorMatchLargeArrs
      ((vs.set .lit_mark lm).set .arena ar))
    (hcongr : arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
        arenaClauseGarb ar r = arenaClauseGarb vs.arena r ∧
        arenaClauseSize ar r = arenaClauseSize vs.arena r ∧
        arenaClauseLits ar r = arenaClauseLits vs.arena r) ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
      ArenaVarsNodup h.arena_len.toNat ar)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hres_nd : (res.map (· / 2)).Nodup) (hres_lt : ∀ x ∈ res, x < 2 * h.cur_vars.toNat)
    (hqw_sz_ar : arenaClauseSize ar qw.toNat = res.length + 1)
    (hlm_sub_res : ∀ l < 2 * h.cur_vars.toNat,
      (((vs.set .lit_mark lm).set .arena ar).lit_mark[l]?.getD 0#8 &&& 2#8) ≠ 0#8 → l ∈ res)
    (hm : FMem hp h vs lm ar sb R m)
    (hPost : ∀ r : Bool, (r = true → FilterMatchOk F_cur ar qw best_lit dr res) → Q (r, ()) m) :
    Γ "kissat_factor_match_large" [i64, i32, i32, i32] [.bool]
      (hp, qw, best_lit, dr, ()) m Q X :=
  hMatch _ _ _ _ ⟨F_cur, h, (vs.set .lit_mark lm).set .arena ar, res, _,
    hhb.max_vars_lt, hhb.cur_vars_le, hhb.arena_cap_lt, hhb.arena_len_le,
    hlen_ml, hcongr.2.2.1, hcongr.2.2.2, hcongr.1 ▸ hqw_ref,
    (hcongr.2.1 qw.toNat hqw_ref).1 ▸ hqw_garb, hcongr.1 ▸ hdr_ref,
    filter_nodup_of_map hres_nd, hres_lt, hqw_sz_ar, hlm_sub_res,
    fMem_to_matchLarge hm, hPost⟩

private theorem fr_cleanup_bounds {h : FullHdr} {nrow_off par_off nq ci : BitVec 32}
    (hno_po : nrow_off.toNat ≤ par_off.toNat) (hpo_le_sc : par_off.toNat ≤ h.scratch_cap.toNat)
    (hsc_b30 : h.scratch_cap.toNat < 2 ^ 30) (hnq_le : nq.toNat ≤ par_off.toNat - nrow_off.toNat)
    (hci_lt : ci.toNat < nq.toNat) :
    nrow_off.toNat + ci.toNat < h.scratch_cap.toNat ∧
    (nrow_off + ci).toNat = nrow_off.toNat + ci.toNat ∧
    (ci + 1#32).toNat = ci.toNat + 1 := by
  have h1 : nrow_off.toNat + ci.toNat < h.scratch_cap.toNat := by
    have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hci_lt nrow_off.toNat)
      (Nat.add_le_add_left hnq_le nrow_off.toNat)
    rw [Nat.add_sub_of_le hno_po] at hlt; exact Nat.lt_of_lt_of_le hlt hpo_le_sc
  exact ⟨h1, Common.bv32_add_toNat (fr_lt32_of_lt30 (Nat.lt_trans h1 hsc_b30)),
    Common.bv32_add1_toNat (fr_lt32_of_lt30 (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.succ_le_of_lt hci_lt) (Nat.le_trans hnq_le (Nat.sub_le _ _)))
      (Nat.lt_of_le_of_lt hpo_le_sc hsc_b30)))⟩

private theorem fr_cleanup_branch {h : FullHdr} {vs : ArrVals}
    {nrow_off nq ci : BitVec 32} {ar' sb : List (BitVec 32)}
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (har_ci : FilterArInv h vs nrow_off.toNat ci.toNat nq.toNat sb ar')
    (hci_lt : ci.toNat < nq.toNat) (hidx : nrow_off.toNat + ci.toNat < sb.length) :
    let w := sb[nrow_off.toNat + ci.toNat]'hidx
    ((w &&& 0x80000000#32 == 0#32) = true →
      ∃ hidx_ar : w.toNat < ar'.length,
        FilterArInv h vs nrow_off.toNat (ci.toNat + 1) nq.toNat sb
          (ar'.set w.toNat ((ar'[w.toNat]'hidx_ar) &&& ~~~0x02000000#32))) ∧
    ((w &&& 0x80000000#32 == 0#32) = false →
      FilterArInv h vs nrow_off.toNat (ci.toNat + 1) nq.toNat sb ar') := by
  refine ⟨fun hb0_b => ?_, fun hne0_b => ?_⟩
  · have hsb_b0 : (sb[nrow_off.toNat + ci.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
      rw [← fr_getElem_getD 0#32 hidx]; exact beq_iff_eq.mp hb0_b
    have hclr := filterArInv_clear_step har_len har_ci hci_lt hsb_b0
    have hidx_ar : (sb[nrow_off.toNat + ci.toNat]'hidx).toNat < ar'.length := by
      rw [har_ci.1, fr_getElem_getD 0#32 hidx]; exact hclr.1
    exact ⟨hidx_ar, by simpa only [fr_getElem_getD 0#32 hidx] using hclr.2⟩
  · have hsb_ne : (sb[nrow_off.toNat + ci.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
      rw [← fr_getElem_getD 0#32 hidx]; exact beq_eq_false_iff_ne.mp hne0_b
    exact filterArInv_clear_skip har_ci hci_lt hsb_ne

private theorem fr_clr2_step_aux {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {qw csz j : BitVec 32} {ar' : List (BitVec 32)} {lmj : List (BitVec 8)}
    (hhb : FactorHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har'_l : ar'.length = h.arena_cap.toNat)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hqw_end_cap : qw.toNat + 3 + arenaClauseSize vs.arena qw.toNat ≤ h.arena_cap.toNat)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat) (hcsz_b30 : csz.toNat < 2 ^ 30)
    (har'_eq : ∀ t < arenaClauseSize vs.arena qw.toNat,
      ar'[qw.toNat + 3 + t]? = vs.arena[qw.toNat + 3 + t]?)
    (hnodup_qw : ∀ a b, a < b → b < arenaClauseSize vs.arena qw.toNat →
      vs.arena[qw.toNat + 3 + b]?.getD 0#32 ≠ vs.arena[qw.toNat + 3 + a]?.getD 0#32)
    (hlmj : LmBit2ClrInv h ar' vs.lit_mark qw.toNat j.toNat csz.toNat lmj)
    (hj_lt : j.toNat < csz.toNat) :
    ∃ hj_ar : qw.toNat + 3 + j.toNat < ar'.length,
    ∃ hcj_lm : (ar'[qw.toNat + 3 + j.toNat]'hj_ar).toNat < lmj.length,
      (j + 1#32).toNat = j.toNat + 1 ∧
      LmBit2ClrInv h ar' vs.lit_mark qw.toNat (j + 1#32).toNat csz.toNat
        (lmj.set (ar'[qw.toNat + 3 + j.toNat]'hj_ar).toNat
          ((lmj[(ar'[qw.toNat + 3 + j.toNat]'hj_ar).toNat]'hcj_lm) &&& ~~~2#8)) := by
  have hj_ar : qw.toNat + 3 + j.toNat < ar'.length :=
    har'_l.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) (hcsz_eq.symm ▸ hqw_end_cap)
  have hj_lt_vs : j.toNat < arenaClauseSize vs.arena qw.toNat := hcsz_eq ▸ hj_lt
  have hcj_eq : ar'[qw.toNat + 3 + j.toNat]'hj_ar =
      vs.arena[qw.toNat + 3 + j.toNat]?.getD 0#32 := by
    rw [fr_getElem_getD 0#32 hj_ar, har'_eq j.toNat hj_lt_vs]
  have hcj_mv : (ar'[qw.toNat + 3 + j.toNat]'hj_ar).toNat < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le (hcj_eq.symm ▸ ha.lits_lt qw.toNat hqw_ref hqw_garb _
      (filter_arena_lit_mem har_len hhb.arena_len_le ha hqw_ref hj_lt_vs))
      (Nat.mul_le_mul_left 2 hhb.cur_vars_le)
  have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
    Common.bv32_add1_toNat (fr_lt32_of_lt30 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) hcsz_b30))
  have hnj : ∀ t, j.toNat < t → t < csz.toNat →
      ar'[qw.toNat + 3 + t]?.getD 0#32 ≠ ar'[qw.toNat + 3 + j.toNat]?.getD 0#32 := fun t h1 h2 => by
    rw [har'_eq t (hcsz_eq ▸ h2), har'_eq j.toNat hj_lt_vs]
    exact hnodup_qw j.toNat t h1 (hcsz_eq ▸ h2)
  have hstep := lmBit2ClrInv_step hlmj hj_lt
    (by rw [← fr_getElem_getD 0#32 hj_ar]; exact hcj_mv) hnj
  dsimp only at hstep
  rw [← fr_getElem_getD 0#32 hj_ar, ← fr_getElem_getD 0#8 (hlmj.1.symm ▸ hcj_mv)] at hstep
  exact ⟨hj_ar, hlmj.1.symm ▸ hcj_mv, hj1, hj1 ▸ hstep⟩

private theorem fr_mark_step_aux {h : FullHdr} {vs : ArrVals} {qw k : BitVec 32}
    {ar : List (BitVec 32)} {lm : List (BitVec 8)}
    (hlm : LmBit2Inv h ar vs.lit_mark qw.toNat 0 k.toNat lm)
    (hk_ar : qw.toNat + 3 + k.toNat < ar.length)
    (hl_mv : (ar[qw.toNat + 3 + k.toNat]'hk_ar).toNat < 2 * h.max_vars.toNat) :
    let l := ar[qw.toNat + 3 + k.toNat]'hk_ar
    (((lm[l.toNat]'(hlm.1.symm ▸ hl_mv)) &&& 1#8) ≠ 0#8 →
      LmBit2Inv h ar vs.lit_mark qw.toNat 0 (k.toNat + 1) lm) ∧
    (((lm[l.toNat]'(hlm.1.symm ▸ hl_mv)) &&& 1#8) = 0#8 →
      LmBit2Inv h ar vs.lit_mark qw.toNat 0 (k.toNat + 1)
        (lm.set l.toNat ((lm[l.toNat]'(hlm.1.symm ▸ hl_mv)) ||| 2#8))) := by
  refine ⟨fun hb0_ne => lmBit2Inv_skip hlm (by
    rw [← fr_getElem_getD 0#32 hk_ar, ← lmBit2Inv_preserves_bit0 hlm hl_mv,
      ← fr_getElem_getD 0#8 (hlm.1.symm ▸ hl_mv)]; exact hb0_ne), fun hb0_eq => ?_⟩
  have h1 := lmBit2Inv_or2 hlm (by rw [← fr_getElem_getD 0#32 hk_ar]; exact hl_mv) (by
    rw [← fr_getElem_getD 0#32 hk_ar, ← lmBit2Inv_preserves_bit0 hlm hl_mv,
      ← fr_getElem_getD 0#8 (hlm.1.symm ▸ hl_mv)]; exact hb0_eq)
  dsimp only at h1
  rw [← fr_getElem_getD 0#32 hk_ar, ← fr_getElem_getD 0#8 (hlm.1.symm ▸ hl_mv)] at h1; exact h1

/-! ## 3. Main WP Proof (`kissat_factor_filter_row_wp`) -/

public theorem kissat_factor_filter_row_wp {Γ : Env}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    (hMatch : Γ.Has "kissat_factor_match_large" factorMatchLargeSpec) :
    ∀ a m Q X, factorFilterRowSpec a m Q X →
      Func.wp Γ kissat_factor_filter_row_body a m Q X := by
  rintro ⟨hp, row_off, nrow_off, par_off, cur_qn, best_lit, ⟨⟩⟩ m0 Q X
    ⟨F_cur, h, vs, step, bump, R, hPre⟩
  have hhb := hPre.1; have hlen := hPre.2.1; have ha := hPre.2.2.1
  have hw := hPre.2.2.2.1; have hnd := hPre.2.2.2.2.1
  let p8 := hPre.2.2.2.2.2.2.2.2
  have hs1 := p8.1; have hro := p8.2.2.1; have hcqn := p8.2.2.2.1
  have hnro := p8.2.2.2.2.1; have hno_po := p8.2.2.2.2.2.1
  let p14 := p8.2.2.2.2.2.2
  have hpo_fit := p14.1; have hmat := p14.2.2.1; have hlm2 := p14.2.2.2.1
  have hlm1 := p14.2.2.2.2.1; have hm0 := fMem_of_arrSet p14.2.2.2.2.2.1
  have hQ := p14.2.2.2.2.2.2
  clear hPre p8 p14
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hsc_b30 := fr_lt30_of_dimacs hhb.scratch_cap_lt
  have har_b30 := fr_lt30_of_dimacs hhb.arena_cap_lt
  have hwc_b30 := fr_lt30_of_dimacs hhb.wcap_lt
  have hpo_le_sc : par_off.toNat ≤ h.scratch_cap.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) hpo_fit
  have hno_le_sc : nrow_off.toNat ≤ h.scratch_cap.toNat := Nat.le_trans hno_po hpo_le_sc
  have hmax_new : (par_off - nrow_off).toNat = par_off.toNat - nrow_off.toNat :=
    Common.bv32_sub_toNat hno_po
  have hm_r := hmat.2.2.2.2.2 (step - 1) (Nat.sub_lt hs1 Nat.zero_lt_one)
  have hro_le_nro : row_off.toNat + cur_qn.toNat ≤ nrow_off.toNat := by
    have h1 := hm_r.2.2.2.1; rwa [← hro, ← hcqn, ← hnro] at h1
  have hro_le_sc : row_off.toNat + cur_qn.toNat ≤ h.scratch_cap.toNat :=
    Nat.le_trans hro_le_nro hno_le_sc
  have hro_u32 : row_off.toNat + cur_qn.toNat < 2 ^ 32 :=
    fr_lt32_of_lt30 (Nat.lt_of_le_of_lt hro_le_sc hsc_b30)
  have hlm1_step := hlm1 (step - 1) (Nat.sub_lt hs1 Nat.zero_lt_one)
  clear hlen hmat hlm1 hs1 hnro
  refine fr_prologue hClines hm0 fun tk0 => ?_
  refine wp_while_state (ts := [i32, i32, i64])
    (α := BitVec 32 × BitVec 32 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun st => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => cur_qn.toNat - st.2.1.toNat)
    (fun st mp => st.2.1.toNat ≤ cur_qn.toNat ∧
      RowStepInv F_cur h vs step row_off nrow_off par_off cur_qn best_lit hp R
        st.1 vs.lit_mark st.2.2.2.1 st.2.2.2.2 mp) ?_ ?_
  · intro _ hJ
    exact hJ (0#32, 0#32, tk0, vs.arena, vs.scratch_buf) m0
      ⟨Nat.zero_le _, Nat.zero_le _, filterOutInv_init hsb_len,
        filterArInv_init har_len hsb_len hno_le_sc, hm0⟩
  · intro J ost mp hoInv ih
    let nq := ost.1; let qi := ost.2.1; let tk := ost.2.2.1
    let ar := ost.2.2.2.1; let sb := ost.2.2.2.2
    have hnq_le : nq.toNat ≤ par_off.toNat - nrow_off.toNat := hoInv.2.1
    have hout := hoInv.2.2.1; have har_inv := hoInv.2.2.2.1; have hmp := hoInv.2.2.2.2
    have hsb_cur_len : sb.length = h.scratch_cap.toNat := hout.1
    refine fr_outer_body_step
      (α := BitVec 32 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
      (fun st => (st.1, st.2.1, ()))
      (fun st m'' => RowStepInv F_cur h vs step row_off nrow_off par_off cur_qn best_lit hp R
        st.1 vs.lit_mark st.2.2.1 st.2.2.2 m'')
      (hsb_cur_len.symm ▸ hro_le_sc) hro_u32 hmp ?_ ?_ ?_ ?_
    · -- Cleanup loop + `h->ant_sz` epilogue
      intro m1 hm1
      refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
        Prod.fst (fun st => nq.toNat - st.1.toNat)
        (fun st m' => st.1.toNat ≤ nq.toNat ∧
          FilterArInv h vs nrow_off.toNat st.1.toNat nq.toNat sb st.2 ∧
          FMem hp h vs vs.lit_mark st.2 sb R m') ?_ ?_
      · intro _ hJcl; exact hJcl (0#32, ar) m1 ⟨Nat.zero_le _, har_inv, hm1⟩
      · intro _ cst m' hcInv ih_cl
        let ci := cst.1; let ar' := cst.2
        have hci_le : ci.toNat ≤ nq.toNat := hcInv.1
        have har_ci := hcInv.2.1; have hm' := hcInv.2.2
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · have hci_lt : ci.toNat < nq.toNat := of_decide_eq_true hc
          have hcb := fr_cleanup_bounds hno_po hpo_le_sc hsc_b30 hnq_le hci_lt
          have hidx : nrow_off.toNat + ci.toNat < sb.length := hsb_cur_len.symm ▸ hcb.1
          have hbr := fr_cleanup_branch har_len har_ci hci_lt hidx
          refine ⟨_, fMem_load_sb hcb.2.1 hidx hm', wp_join0 (fun m2 => ∃ ar2,
            FilterArInv h vs nrow_off.toNat (ci.toNat + 1) nq.toNat sb ar2 ∧
            FMem hp h vs vs.lit_mark ar2 sb R m2) ?_ ?_⟩
          · intro _ m2 hm2
            obtain ⟨ar2, har2⟩ := hm2
            exact ih_cl (ci + 1#32, ar2) m2 (hcb.2.2 ▸ fr_sub_lt_succ hci_lt)
              ⟨hcb.2.2 ▸ Nat.succ_le_of_lt hci_lt, hcb.2.2 ▸ har2.1, har2.2⟩
          · intro _ hJ0
            refine ⟨fun hb0_b => ?_, fun hne0_b => hJ0 m' ⟨ar', hbr.2 hne0_b, hm'⟩⟩
            obtain ⟨hidx_ar, har2⟩ := hbr.1 hb0_b
            refine ⟨_, fMem_load_ar (fr_addr_u32 h.arena _) hidx_ar hm', ?_⟩
            have hst := fMem_store_ar (fr_addr_u32 h.arena _) hidx_ar hm'
              ((ar'[(sb[nrow_off.toNat + ci.toNat]'hidx).toNat]'hidx_ar) &&& ~~~0x02000000#32)
            exact ⟨hst.1, hJ0 _ ⟨_, har2, hst.2⟩⟩
        · have hci_eq : ci.toNat = nq.toNat :=
            Nat.le_antisymm hci_le (Nat.le_of_not_lt (of_decide_eq_false hc))
          rw [hci_eq] at har_ci; rw [filterArInv_done har_len har_ci] at hm'
          refine wp_join_state1 (t := i64) (α := BitVec 64) id
            (fun _ m2 => FMem hp h vs vs.lit_mark vs.arena sb R m2) ?_ ?_
          · intro _ ant' m2 hm2
            have hst := fMem_store_ant ant' hm2
            exact ⟨hst.1, hQ nq sb ant' _ hout.1 hnq_le hout.2.2.1 hout.2.2.2
              (fMem_to_arrSet hst.2)⟩
          · intro _ hJa
            refine ⟨_, fMem_load_hdr (by decide) (FullHdr.slice_ant_sz h) hm',
              fun _ => ⟨_, fMem_load_hdr (by decide) (FullHdr.slice_ant_sz h) hm', hJa _ m' hm'⟩,
              fun _ => hJa 0#64 m' hm'⟩
    · -- Outer loop continuation step (`qi := qi + 1`)
      intro hqi_lt st' m'' hst
      have hqi1 : (qi + 1#32).toNat = qi.toNat + 1 :=
        Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_of_lt hqi_lt) row_off.toNat)
            hro_u32))
      exact ih (st'.1, qi + 1#32, st'.2.1, st'.2.2.1, st'.2.2.2) m'' (hqi1 ▸ fr_sub_lt_succ hqi_lt)
        ⟨hqi1 ▸ Nat.succ_le_of_lt hqi_lt, hst⟩
    · -- Binary branch
      intro hqi_lt hnq_lt_raw qw hqw_def Jstep hJstep hbin_raw
      have hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat := hmax_new ▸ hnq_lt_raw
      have hp0 := filter_row_prep hno_po hpo_fit hro_le_nro hsc_b30 hout hqi_lt hnq_lt _ hqw_def
      have hqw_orig := hp0.1; have hno_nq_lt_sc := hp0.2.1; have hpo_nq_lt_sc := hp0.2.2.1
      have hno_nq_add := hp0.2.2.2.1; have hpo_nq_add := hp0.2.2.2.2.1
      have hnq1_toNat := hp0.2.2.2.2.2
      obtain ⟨res, hres⟩ := hm_r.2.2.2.2.2 qi.toNat (hcqn ▸ hqi_lt)
      have hok_old := hres.2.2.1; rw [← hro] at hok_old
      have hent_prev := hres.2.2.2.1
      have hbin_flg :
          (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
        rwa [← hqw_orig]
      dsimp only [FactorRowEntryOk] at hok_old; rw [ite_eq_left hbin_flg] at hok_old
      have hq_lt := hok_old.1; have hres_eq := hok_old.2.1; have hent_q := hok_old.2.2
      let q := qw &&& 2147483647#32
      have hq_nat : q.toNat =
          ((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&& 0x7FFFFFFF#32).toNat := by
        dsimp only [q]; rw [hqw_orig]
      have hq_cv : q.toNat < 2 * h.cur_vars.toNat := hq_nat.symm ▸ hq_lt
      have hq_bd := hw.layout.bounds q.toNat hq_cv
      have hqs := filter_wv_setup hhb hwv_len hwc_b30 hq_cv hq_bd
      have hq_wv := filter_wv_end_toNat hqs.2.1 hqs.2.2.1 hqs.2.2.2
      have hent_prev_all : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat ::
            [((vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32) &&&
              0x7FFFFFFF#32).toNat])) := fun t ht => by
        by_cases hts : t < step - 1
        · exact hres_eq ▸ hent_prev t (Nat.le_of_lt hts)
        · have hteq := fr_eq_pred_of_lt_not_lt ht hts; subst hteq; exact hent_q
      refine fr_bin_head hClines hqs.2.1 hqs.2.2.1 (hrp_len.symm ▸ hqs.1) hmp
        fun qoff qend tk' hqoff_def hqend_def => ?_
      have hqoff_nat : qoff.toNat = watchOff vs.watch_vec q.toNat := hqoff_def ▸ hq_wv.1
      have hqend_nat : qend.toNat = watchOff vs.watch_vec q.toNat +
          watchSize vs.watch_vec q.toNat := hqend_def ▸ hqoff_def ▸ hq_wv.2
      refine wp_while_break_state (brkTs := [i32, i64]) (lpTs := [i64])
        (β := BitVec 32 × BitVec 64 × List (BitVec 32)) (α := BitVec 64)
        (fun b => (b.1, b.2.1, ()))
        (fun b m' => RowStepInv F_cur h vs step row_off nrow_off par_off cur_qn best_lit hp R
          b.1 vs.lit_mark ar b.2.2 m')
        (fun qp => (qp, ())) (fun qp => qend.toNat - qp.toNat)
        (fun qp m' => WsLoopInv F_cur h vs q.toNat qend qp ∧
          FMem hp h vs vs.lit_mark ar sb R m') ?_ ?_ ?_
      · intro _ b m' hst; exact hJstep (b.1, tk', ar, b.2.2) m' hst
      · intro _ _ qp m' hB hL hlp
        have hlo := hlp.1.1; have hslice := hlp.1.2.2; have hm' := hlp.2
        refine ⟨fun hc => ?_, fun _ => hB (nq, qp, sb) m'
          ⟨Nat.le_of_lt hnq_lt, hout, har_inv, hm'⟩⟩
        have hqp_lt : qp.toNat < qend.toNat := of_decide_eq_true hc
        have hqps := filter_qp_step hws_len hhb.wlen_le hwc_b30 hq_bd hqend_nat hqp_lt
        have hstep := filter_bin_slice_step hslice hqp_lt hqps.1
        have hwsn := filter_ws_step hlo hqp_lt hqps.2 hstep.1
        refine ⟨_, fMem_load_ws hqps.1 hm', ?_⟩
        refine wp_join_state1 (t := i32) (α := BitVec 32) id
          (fun _ m1 => FMem hp h vs vs.lit_mark ar sb R m1) ?_ ?_
        · intro _ _ m1 hm1; exact hL (qp + 1#64) m1 hwsn.1 ⟨hwsn.2, hm1⟩
        · intro _ hJ3
          refine ⟨fun hbw_b => ⟨fun hweq_b => ?_, fun _ => hJ3 nq m' hm'⟩,
            fun _ => hJ3 nq m' hm'⟩
          have hweq : ((vs.watch_stk[qp.toNat]'hqps.1) &&& 0x7FFFFFFF#32) = best_lit :=
            beq_iff_eq.mp hweq_b
          have hbw : ((vs.watch_stk[qp.toNat]'hqps.1) &&& 0x80000000#32) ≠ 0#32 :=
            bne_iff_ne.mp hbw_b
          have hpush := filter_bin_push_ok hno_po hpo_fit hnq_lt hqi_lt hout har_inv hqw_orig
            hbin_flg hq_lt hent_prev_all hent_q hweq (hq_nat ▸ hstep.2 hbw)
          have hst1 := fMem_store_sb hno_nq_add (hsb_cur_len.symm ▸ hno_nq_lt_sc) hm' qw
          have hst2 := fMem_store_sb hpo_nq_add
            (by rw [List.length_set, hsb_cur_len]; exact hpo_nq_lt_sc) hst1.2 qi
          exact ⟨hst1.1, hst2.1, hB (nq + 1#32, qp + 1#64, _) _
            ⟨hnq1_toNat ▸ Nat.succ_le_of_lt hnq_lt, hnq1_toNat ▸ hpush.1,
              hnq1_toNat ▸ hpush.2, hst2.2⟩⟩
      · intro _ _ _ hL
        exact hL qoff mp ⟨filter_ws_init hqoff_nat hqend_nat (hw.slices q.toNat hq_cv), hmp⟩
    · -- Large branch
      intro hqi_lt hnq_lt_raw qw hqw_def Jstep hJstep hbin_raw0
      have hnq_lt : nq.toNat < par_off.toNat - nrow_off.toNat := hmax_new ▸ hnq_lt_raw
      have hp0 := filter_row_prep hno_po hpo_fit hro_le_nro hsc_b30 hout hqi_lt hnq_lt _ hqw_def
      have hqw_orig := hp0.1; have hno_nq_lt_sc := hp0.2.1; have hpo_nq_lt_sc := hp0.2.2.1
      have hno_nq_add := hp0.2.2.2.1; have hpo_nq_add := hp0.2.2.2.2.1
      have hnq1_toNat := hp0.2.2.2.2.2
      obtain ⟨res, hres⟩ := hm_r.2.2.2.2.2 qi.toNat (hcqn ▸ hqi_lt)
      have hres_lt := hres.1; have hres_nd := hres.2.1
      have hok_old := hres.2.2.1; rw [← hro] at hok_old
      have hent_prev := hres.2.2.2.1
      have hbin0 :
          (vs.scratch_buf[row_off.toNat + qi.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
        rwa [← hqw_orig]
      have hok_old_r : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
          (vs.scratch_buf[step - 1]?.getD 0#32).toNat qw res := hqw_orig.symm ▸ hok_old
      dsimp only [FactorRowEntryOk] at hok_old; rw [ite_eq_right (fun h => h hbin0)] at hok_old
      have hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
        hqw_orig ▸ hok_old.1
      have hqw_garb : arenaClauseGarb vs.arena qw.toNat = false := hqw_orig ▸ hok_old.2.1
      have hsz3 : 3 ≤ arenaClauseSize vs.arena qw.toNat := hqw_orig ▸ hok_old.2.2.1
      have hsz5 : arenaClauseSize vs.arena qw.toNat ≤ 5 := hqw_orig ▸ hok_old.2.2.2.1
      have hres_perm : res.Perm ((arenaClauseLits vs.arena qw.toNat).filter
          (· != (vs.scratch_buf[step - 1]?.getD 0#32).toNat)) := hqw_orig ▸ hok_old.2.2.2.2.2.1
      have hlits_perm : (arenaClauseLits vs.arena qw.toNat).Perm
          ((vs.scratch_buf[step - 1]?.getD 0#32).toNat :: res) := hqw_orig ▸ hok_old.2.2.2.2.2.2
      have hwf := ha.refs_wf qw.toNat hqw_ref
      have har_cur_len : ar.length = h.arena_cap.toNat := har_inv.1
      have hqw_end_cap : qw.toNat + 3 + arenaClauseSize vs.arena qw.toNat ≤
          h.arena_cap.toNat := Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hhb.arena_len_le
      have hqw2_ar : qw.toNat + 2 < ar.length := har_cur_len.symm ▸
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
          (Nat.le_trans (Nat.le_add_right _ _) hqw_end_cap)
      have har_eq := filterArInv_clause_eq ha hhb.arena_len_le har_inv hqw_ref
      have hnodup_qw := filter_arena_nodup har_len hhb.arena_len_le ha hnd hqw_ref hqw_garb
      have hent_prev_full : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
          (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res)) := fun t ht =>
        hent_prev t (Nat.le_sub_one_of_lt ht)
      let csz := ar[qw.toNat + 2]'hqw2_ar
      have hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat := by
        dsimp only [csz]; rw [fr_getElem_getD 0#32 hqw2_ar, har_eq.1]; rfl
      have hcsz_b30 : csz.toNat < 2 ^ 30 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (hcsz_eq.symm ▸ hqw_end_cap)) har_b30
      refine fr_large_shell
        (βM := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
        (αM := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
        (αC := BitVec 32 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
        (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, ()))
        (fun b m1 => b.2.2.2.1.toNat ≤ csz.toNat ∧
          LmBit2Inv h ar vs.lit_mark qw.toNat 0 b.2.2.2.1.toNat b.2.2.2.2 ∧
          (b.2.2.1 = 1#32 → b.2.2.2.1.toNat = csz.toNat) ∧
          (b.1 ≠ 0xFFFFFFFF#32 → b.1.toNat < 2 * h.cur_vars.toNat) ∧
          FMem hp h vs b.2.2.2.2 ar sb R m1)
        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
        (fun s => csz.toNat - s.2.2.2.1.toNat)
        (fun s m1 => s.2.2.2.1.toNat ≤ csz.toNat ∧ s.2.2.1.toNat ≤ 1 ∧
          (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h.cur_vars.toNat) ∧
          LmBit2Inv h ar vs.lit_mark qw.toNat 0 s.2.2.2.1.toNat s.2.2.2.2 ∧
          FMem hp h vs s.2.2.2.2 ar sb R m1)
        (fun st => (st.1, st.2.1, ()))
        (fun b st m2 => LmBit2ClrInv h st.2.2.1 vs.lit_mark qw.toNat 0 csz.toNat b.2.2.2.2 ∧
          RowStepInv F_cur h vs step row_off nrow_off par_off cur_qn best_lit hp R
            st.1 b.2.2.2.2 st.2.2.1 st.2.2.2 m2)
        hqw2_ar rfl hmp ?_ ?_ ?_ ?_ ?_
      · exact ⟨(0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, vs.lit_mark), rfl,
          Nat.zero_le _, Nat.zero_le _, fun hne => absurd rfl hne,
          lmBit2Inv_init hlm_len hlm2, hmp⟩
      · -- Mark loop body
        intro _ _ mst m1 hB hL hmInv
        let ml := mst.1; let md := mst.2.1; let fc := mst.2.2.1
        let k := mst.2.2.2.1; let lm := mst.2.2.2.2
        have hk_le : k.toNat ≤ csz.toNat := hmInv.1
        have hfc_le : fc.toNat ≤ 1 := hmInv.2.1
        have hml_lt := hmInv.2.2.1; have hlm := hmInv.2.2.2.1; have hm1 := hmInv.2.2.2.2
        refine ⟨fun hc => ?_, fun hc => hB (ml, md, fc, k, lm) m1
          ⟨hk_le, hlm, fun _ => Nat.le_antisymm hk_le (Nat.le_of_not_lt (of_decide_eq_false hc)),
            hml_lt, hm1⟩⟩
        have hk_lt : k.toNat < csz.toNat := of_decide_eq_true hc
        have hk_ar : qw.toNat + 3 + k.toNat < ar.length :=
          har_cur_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _)
            (hcsz_eq.symm ▸ hqw_end_cap)
        have hk_lt_vs : k.toNat < arenaClauseSize vs.arena qw.toNat := hcsz_eq ▸ hk_lt
        refine ⟨_, fMem_load_ar (fr_addr_u32_add3 h.arena qw k) hk_ar hm1, ?_⟩
        let l := ar[qw.toNat + 3 + k.toNat]'hk_ar
        have hl_eq : l = vs.arena[qw.toNat + 3 + k.toNat]?.getD 0#32 := by
          dsimp only [l]; rw [fr_getElem_getD 0#32 hk_ar, har_eq.2 k.toNat hk_lt_vs]
        have hl_lt_cv : l.toNat < 2 * h.cur_vars.toNat :=
          hl_eq.symm ▸ ha.lits_lt qw.toNat hqw_ref hqw_garb _
            (filter_arena_lit_mem har_len hhb.arena_len_le ha hqw_ref hk_lt_vs)
        have hl_lt_mv : l.toNat < 2 * h.max_vars.toNat :=
          Nat.lt_of_lt_of_le hl_lt_cv (Nat.mul_le_mul_left 2 hhb.cur_vars_le)
        have hk1 : (k + 1#32).toNat = k.toNat + 1 :=
          Common.bv32_add1_toNat (fr_lt32_of_lt30 (Nat.lt_of_le_of_lt
            (Nat.succ_le_of_lt hk_lt) hcsz_b30))
        refine wp_join_state (ts := [i32, i32, i32])
          (α := BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
          (fun s => (s.1, s.2.1, s.2.2.1, ()))
          (fun s m2 => s.2.2.1.toNat ≤ 1 ∧
            (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h.cur_vars.toNat) ∧
            LmBit2Inv h ar vs.lit_mark qw.toNat 0 (k.toNat + 1) s.2.2.2 ∧
            FMem hp h vs s.2.2.2 ar sb R m2) ?_ ?_
        · intro _ s' m2 hs'
          exact hL (s'.1, s'.2.1, s'.2.2.1, k + 1#32, s'.2.2.2) m2 (hk1 ▸ fr_sub_lt_succ hk_lt)
            ⟨hk1 ▸ Nat.succ_le_of_lt hk_lt, hs'.1, hs'.2.1, hk1 ▸ hs'.2.2.1, hs'.2.2.2⟩
        · intro _ hJ3
          have hma := fr_mark_step_aux hlm hk_ar hl_lt_mv
          refine ⟨_, fMem_load_lm (hlm.1.symm ▸ hl_lt_mv) hm1,
            fr_jnz_lm_bit0 (fun hb0_ne => ⟨fun hgt => hB (ml, md, fc + 1#32, k, lm) m1
                ⟨Nat.le_of_lt hk_lt, hlm, fun h1 => absurd (congrArg BitVec.toNat h1)
                  (Nat.ne_of_gt (of_decide_eq_true hgt)), hml_lt, hm1⟩,
              fun hle => hJ3 (ml, md, fc + 1#32, lm) m1
                ⟨Nat.le_of_not_lt (of_decide_eq_false hle), hml_lt, hma.1 hb0_ne, hm1⟩⟩)
            (fun hb0_eq => ?_)⟩
          refine ⟨_, fMem_load_lm (hlm.1.symm ▸ hl_lt_mv) hm1, ?_⟩
          have hst := fMem_store_lm_or2 (hlm.1.symm ▸ hl_lt_mv) hm1
          refine ⟨hst.1, _, fMem_load_rp (hrp_len.symm ▸ hl_lt_mv) hst.2, ?_⟩
          refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
            (fun s => (s.1, s.2, ()))
            (fun s m2 => (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h.cur_vars.toNat) ∧
              FMem hp h vs (lm.set l.toNat ((lm[l.toNat]'(hlm.1.symm ▸ hl_lt_mv)) ||| 2#8))
                ar sb R m2) ?_ ?_
          · intro _ sm m2 hsm
            exact hJ3 (sm.1, sm.2, fc, _) m2 ⟨hfc_le, hsm.1, hma.2 hb0_eq, hsm.2⟩
          · intro _ hJm
            exact ⟨fun _ => hJm (l, _) _ ⟨fun _ => hl_lt_cv, hst.2⟩,
              fun _ => ⟨fun _ => hJm (l, _) _ ⟨fun _ => hl_lt_cv, hst.2⟩,
                fun _ => hJm (ml, md) _ ⟨hml_lt, hst.2⟩⟩⟩
      · -- Clear lm bit 2 loop
        intro bst _ _ stc m2 hstc
        let lm := bst.2.2.2.2; let nq' := stc.1; let tk' := stc.2.1
        let ar' := stc.2.2.1; let sb' := stc.2.2.2
        have hlm_clr := hstc.1; have hnq' := hstc.2.1; have ho' := hstc.2.2.1
        have ha' := hstc.2.2.2.1; have hm2 := hstc.2.2.2.2
        have har'_eq := filterArInv_clause_eq ha hhb.arena_len_le ha' hqw_ref
        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 8))
          Prod.fst (fun st => csz.toNat - st.1.toNat)
          (fun st mj => st.1.toNat ≤ csz.toNat ∧
            LmBit2ClrInv h ar' vs.lit_mark qw.toNat st.1.toNat csz.toNat st.2 ∧
            FMem hp h vs st.2 ar' sb' R mj) ?_ ?_
        · intro _ hJc; exact hJc (0#32, lm) m2 ⟨Nat.zero_le _, hlm_clr, hm2⟩
        · intro _ jst mj hjInv ih_c
          let j := jst.1; let lmj := jst.2
          have hj_le : j.toNat ≤ csz.toNat := hjInv.1
          have hlmj := hjInv.2.1; have hmj := hjInv.2.2
          refine ⟨fun hc => ?_, fun hc => ?_⟩
          · have hj_lt : j.toNat < csz.toNat := of_decide_eq_true hc
            obtain ⟨hj_ar, hcj_lm, hj1, hclr_nxt⟩ := fr_clr2_step_aux hhb har_len ha ha'.1
              hqw_ref hqw_garb hqw_end_cap hcsz_eq hcsz_b30 har'_eq.2 hnodup_qw hlmj hj_lt
            refine ⟨_, fMem_load_ar (fr_addr_u32_add3 h.arena qw j) hj_ar hmj,
              _, fMem_load_lm hcj_lm hmj, ?_⟩
            have hst := fMem_store_lm_clr2 hcj_lm hmj
            exact ⟨hst.1, ih_c (j + 1#32, _) _ (hj1 ▸ fr_sub_lt_succ hj_lt)
              ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt, hclr_nxt, hst.2⟩⟩
          · have hj_eq : j.toNat = csz.toNat :=
              Nat.le_antisymm hj_le (Nat.le_of_not_lt (of_decide_eq_false hc))
            rw [hj_eq] at hlmj; rw [lmBit2ClrInv_done hlm_len hlm2 hlmj] at hmj
            exact hJstep (nq', tk', ar', sb') mj ⟨hnq', ho', ha', hmj⟩
      · -- Skip match loop
        intro _ m1 hbst
        exact ⟨(nq, tk + 1#64, ar, sb), rfl, lmBit2ClrInv_of_lmBit2Inv hbst.2.1 hbst.1,
          Nat.le_of_lt hnq_lt, hout, har_inv, hbst.2.2.2.2⟩
      · -- Match loop
        intro bst m1 hbst _ hJclr hfc_eq hml_ne
        let ml := bst.1; let md := bst.2.1; let lm := bst.2.2.2.2
        have hk_le := hbst.1; have hlm1_k := hbst.2.1; have hfc1 := hbst.2.2.1
        have hml_ok := hbst.2.2.2.1; have hm1 := hbst.2.2.2.2
        have hml_cv := hml_ok hml_ne
        have hml_bd := hw.layout.bounds ml.toNat hml_cv
        have hms := filter_wv_setup hhb hwv_len hwc_b30 hml_cv hml_bd
        have hm_wv := filter_wv_end_toNat hms.2.1 hms.2.2.1 hms.2.2.2
        have hlm_full : LmBit2Inv h ar vs.lit_mark qw.toNat 0 csz.toNat lm := hfc1 hfc_eq ▸ hlm1_k
        have hcongr := filterArBvaq_congr hhb.arena_len_le har_len ha hnd har_cur_len
          (filterArInv_congr_pt har_inv)
        have hlen_ml : ArrLensOk h factorMatchLargeArrs
            ((vs.set .lit_mark lm).set .arena ar) := fun a ha_m => by
          simp only [factorMatchLargeArrs, List.mem_cons, List.not_mem_nil, or_false] at ha_m
          rcases ha_m with rfl | rfl; exact hlm_full.1; exact har_cur_len
        have hqw_sz_ar : arenaClauseSize ar qw.toNat = res.length + 1 := by
          rw [(hcongr.2.1 qw.toNat hqw_ref).2.1,
            ← arenaClauseLits_length (ar := vs.arena) (r := qw.toNat)
              (har_len.symm ▸ hqw_end_cap),
            hlits_perm.length_eq, List.length_cons]
        have hlm_sub_res := filter_match_lm_sub_res ha har_len hhb.arena_len_le
          hhb.cur_vars_le hqw_ref hcsz_eq har_eq.2 hlm_full hlm1_step hres_perm
        refine fr_match_head hClines hms.2.1 hms.2.2.1 hm1
          fun moff mend tk2 hmoff_def hmend_def => ?_
        have hmoff_nat : moff.toNat = watchOff vs.watch_vec ml.toNat := hmoff_def ▸ hm_wv.1
        have hmend_nat : mend.toNat = watchOff vs.watch_vec ml.toNat +
            watchSize vs.watch_vec ml.toNat := hmend_def ▸ hmoff_def ▸ hm_wv.2
        refine wp_while_break_state (brkTs := [i32, i64, i64]) (lpTs := [i64, i64])
          (β := BitVec 32 × BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
          (α := BitVec 64 × BitVec 64)
          (fun b => (b.1, b.2.1, b.2.2.1, ()))
          (fun b m2 => RowStepInv F_cur h vs step row_off nrow_off par_off cur_qn best_lit hp R
            b.1 lm b.2.2.2.1 b.2.2.2.2 m2)
          (fun s => (s.1, s.2, ())) (fun s => mend.toNat - s.2.toNat)
          (fun s m2 => WsLoopInv F_cur h vs ml.toNat mend s.2 ∧
            FMem hp h vs lm ar sb R m2) ?_ ?_ ?_
        · intro _ b m2 hbInv
          have har'_eq := filterArInv_clause_eq ha hhb.arena_len_le hbInv.2.2.1 hqw_ref
          exact hJclr (b.1, b.2.1, b.2.2.2.1, b.2.2.2.2) m2
            ⟨filter_clr_lm_transfer hlm1_k hk_le
              (fun t ht => har_eq.2 t (hcsz_eq ▸ ht))
              (fun t ht => har'_eq.2 t (hcsz_eq ▸ ht)), hbInv⟩
        · intro _ _ s m2 hB hL hsInv
          let tk_m := s.1; let qp := s.2
          have hlo := hsInv.1.1; have hslice := hsInv.1.2.2; have hm2 := hsInv.2
          refine ⟨fun hc => ?_, fun _ => hB (nq, tk_m, qp, ar, sb) m2
            ⟨Nat.le_of_lt hnq_lt, hout, har_inv, hm2⟩⟩
          have hqp_lt : qp.toNat < mend.toNat := of_decide_eq_true hc
          have hqps := filter_qp_step hws_len hhb.wlen_le hwc_b30 hml_bd hmend_nat hqp_lt
          refine ⟨_, fMem_load_ws hqps.1 hm2,
            fun _ =>
              have hwn := filter_ws_step hlo hqp_lt hqps.2
                (filter_bin_slice_step hslice hqp_lt hqps.1).1
              hL (tk_m, qp + 1#64) m2 hwn.1 ⟨hwn.2, hm2⟩,
            fun hdr_b0 => ?_⟩
          have hdr_bin0 : ((vs.watch_stk[qp.toNat]'hqps.1) &&& 0x80000000#32) = 0#32 :=
            bne_eq_false_iff_eq.mp hdr_b0
          have hocc := filter_occ_slice_info hslice hqp_lt hqps.1 hdr_bin0
          have hwn := filter_ws_step hlo hqp_lt hqps.2 hocc.2
          refine ⟨fun _ => hL (tk_m, qp + 1#64) m2 hwn.1 ⟨hwn.2, hm2⟩,
            fun _ => wp_call_of_spec _ _ (filter_match_spec_mk hMatch hhb hlen_ml hcongr hqw_ref
              hqw_garb hocc.1 hres_nd hres_lt hqw_sz_ar hlm_sub_res hm2 fun r hr =>
              ⟨fun hrT => ?_, fun _ => hL (tk_m + 1#64, qp + 1#64) m2 hwn.1 ⟨hwn.2, hm2⟩⟩)⟩
          have hdr_lt_cap : (vs.watch_stk[qp.toNat]'hqps.1).toNat < h.arena_cap.toNat :=
            Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
              (Nat.le_trans (ha.refs_wf _ hocc.1).1 hhb.arena_len_le)
          have hpush := filter_match_push_ok hno_po hpo_fit hnq_lt hqi_lt hout har_inv
            hqw_orig hsz3 hsz5 hres_lt hres_nd hok_old_r hent_prev_full hdr_bin0 hocc.1
            hdr_lt_cap (hcongr.2.1 _ hocc.1) (hcongr.2.1 qw.toNat hqw_ref).2.1 (hr hrT)
          refine ⟨_, fMem_load_ar (fr_addr_u32 h.arena _) (har_cur_len.symm ▸ hdr_lt_cap) hm2,
            ?_⟩
          have hst0 := fMem_store_ar (fr_addr_u32 h.arena _)
            (har_cur_len.symm ▸ hdr_lt_cap) hm2
            ((ar[(vs.watch_stk[qp.toNat]'hqps.1).toNat]'(har_cur_len.symm ▸ hdr_lt_cap)) |||
              0x02000000#32)
          have hst1 := fMem_store_sb hno_nq_add
            (hsb_cur_len.symm ▸ hno_nq_lt_sc) hst0.2 (vs.watch_stk[qp.toNat]'hqps.1)
          have hst2 := fMem_store_sb hpo_nq_add
            (by rw [List.length_set, hsb_cur_len]; exact hpo_nq_lt_sc) hst1.2 qi
          exact ⟨hst0.1, hst1.1, hst2.1, hB (nq + 1#32, tk_m + 1#64, qp + 1#64, _, _) _
            ⟨hnq1_toNat ▸ Nat.succ_le_of_lt hnq_lt, hnq1_toNat ▸ hpush.1,
              hnq1_toNat ▸ hpush.2, hst2.2⟩⟩
        · intro _ _ _ hL
          exact hL (tk2, moff) m1
            ⟨filter_ws_init hmoff_nat hmend_nat (hw.slices ml.toNat hml_cv), hm1⟩

end LeanQbe.T.Examples.Kissat.Proofs.Factor
