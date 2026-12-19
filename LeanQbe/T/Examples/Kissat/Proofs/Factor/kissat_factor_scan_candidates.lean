/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FilterHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.ScanHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# WP Soundness Proof for `kissat_factor_scan_candidates`
(`Proofs.Factor.kissat_factor_scan_candidates`)

Verifies `Src.Factor.kissat_factor_scan_candidates_body` against
`Spec.Factor.factorScanCandidatesSpec`.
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

/-! ## 0. Pure `Nat`, `BitVec`, `FullHdr`, `SMem` & Direct Memory Micro-Kit -/

private theorem sc_sub_lt_succ {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem sc_lt30_of_dimacs {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 30 :=
  Nat.lt_trans h (by decide : 2 * dimacsBound < 2 ^ 30)
private theorem sc_lt32_of_lt30 {n : Nat} (h : n < 2 ^ 30) : n < 2 ^ 32 :=
  Nat.lt_trans h (by decide : 2 ^ 30 < 2 ^ 32)
private theorem sc_lt62_of_lt30 {n : Nat} (h : n < 2 ^ 30) : n < 2 ^ 62 :=
  Nat.lt_trans h (by decide : 2 ^ 30 < 2 ^ 62)
private theorem sc_lt63_of_lt30 {n : Nat} (h : n < 2 ^ 30) : n < 2 ^ 63 :=
  Nat.lt_trans h (by decide : 2 ^ 30 < 2 ^ 63)
private theorem sc_lt64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide : 2 ^ 32 < 2 ^ 64)
private theorem sc_two_mul_lt32 {n : Nat} (h : n < 2 ^ 30) : 2 * n < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem sc_two_mul_add1_lt {x n : Nat} (h : x < 2 * n) : 2 * x + 1 < 4 * n := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem sc_getElem_getD {α : Type} {xs : List α} {i : Nat} (d : α) (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]
private theorem sc_bv32_zext64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, Common.bv64_ofNat_toNat (sc_lt64_of_lt32 x.isLt)])
private theorem sc_addr_u8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (1 * idx.toNat) := by
  rw [Nat.one_mul, sc_bv32_zext64_eq_ofNat]
private theorem sc_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  rw [← Common.bv64_mul4_eq, Common.bv32_setWidth64_toNat]
private theorem sc_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  rw [← Common.bv64_mul4_eq]
private theorem sc_addr_u32_add2 (base : BitVec 64) (qw : BitVec 32) :
    base + (qw.setWidth 64 + 2#64) * 4#64 = base + BitVec.ofNat 64 (4 * (qw.toNat + 2)) := by
  rw [← Common.bv64_mul4_eq,
    Common.bv64_add2_toNat (by
      rw [Common.bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add_right qw.isLt 2) (by decide)),
    Common.bv32_setWidth64_toNat]
private theorem sc_addr_u32_add3 (base : BitVec 64) (qw k : BitVec 32) :
    base + (qw.setWidth 64 + 3#64 + k.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (4 * (qw.toNat + 3 + k.toNat)) := by
  have hbd : (qw.setWidth 64).toNat + 3 + k.toNat < 2 ^ 64 := by
    rw [Common.bv32_setWidth64_toNat]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right qw.isLt 3) k.isLt) (by decide)
  rw [← Common.bv64_mul4_eq, Common.bv64_add3_zext_toNat hbd, Common.bv32_setWidth64_toNat]
private theorem sc_addr_u64_add_u32 (base a : BitVec 64) (b : BitVec 32)
    (h : a.toNat + b.toNat < 2 ^ 64) :
    base + (a + b.setWidth 64) * 4#64 = base + BitVec.ofNat 64 (4 * (a.toNat + b.toNat)) := by
  rw [← Common.bv64_mul4_eq, Common.bv64_add_u32_toNat h]
private theorem sc_shl1_toNat (q : BitVec 32) :
    (q.setWidth 64 <<< (1 : Nat)).toNat = 2 * q.toNat := by
  rw [Common.bv64_shl1_lt63_toNat (by
    rw [Common.bv32_setWidth64_toNat]; exact Nat.lt_trans q.isLt (by decide)),
    Common.bv32_setWidth64_toNat]
private theorem sc_shl1_add1_toNat (q : BitVec 32) :
    (q.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * q.toNat + 1 := by
  rw [Common.bv64_add1_toNat (by
    rw [sc_shl1_toNat]
    exact Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left q.isLt (by decide)) 1)
      (by decide)), sc_shl1_toNat]
private theorem sc_addr_shl1 (base : BitVec 64) (q : BitVec 32) :
    base + (q.setWidth 64 <<< (1 : Nat)) * 4#64 = base + BitVec.ofNat 64 (4 * (2 * q.toNat)) := by
  rw [← Common.bv64_mul4_eq, sc_shl1_toNat]
private theorem sc_addr_shl1_add1 (base : BitVec 64) (q : BitVec 32) :
    base + (q.setWidth 64 <<< (1 : Nat) + 1#64) * 4#64 =
      base + BitVec.ofNat 64 (4 * (2 * q.toNat + 1)) := by
  rw [← Common.bv64_mul4_eq, sc_shl1_add1_toNat]
private theorem sc_bv8_bit0_ne (x : BitVec 8) :
    ((x.setWidth 32 &&& (BitVec.setWidth 8 1#32).setWidth 32) !=
      (BitVec.setWidth 8 0#32).setWidth 32) = decide ((x &&& 1#8) ≠ 0#8) := by revert x; decide
private theorem sc_bv8_bit0_eq (x : BitVec 8) :
    ((x.setWidth 32 &&& (BitVec.setWidth 8 1#32).setWidth 32) ==
      (BitVec.setWidth 8 0#32).setWidth 32) = decide ((x &&& 1#8) = 0#8) := by revert x; decide
private theorem sc_bv8_bit2_eq (x : BitVec 8) :
    ((x.setWidth 32 &&& (BitVec.setWidth 8 2#32).setWidth 32) ==
      (BitVec.setWidth 8 0#32).setWidth 32) = decide ((x &&& 2#8) = 0#8) := by revert x; decide
private theorem sc_bv8_bit5_ne (x : BitVec 8) :
    ((x.setWidth 32 &&& (BitVec.setWidth 8 5#32).setWidth 32) !=
      (BitVec.setWidth 8 0#32).setWidth 32) = decide ((x &&& 5#8) ≠ 0#8) := by revert x; decide
private theorem sc_bv8_or2 (x : BitVec 8) :
    (x.setWidth 32 ||| (BitVec.setWidth 8 2#32).setWidth 32).setWidth 8 = x ||| 2#8 := by
  revert x; decide
private theorem sc_bv8_clr2 (x : BitVec 8) :
    (x.setWidth 32 &&& (BitVec.setWidth 8 253#32).setWidth 32).setWidth 8 = x &&& ~~~2#8 := by
  revert x; decide
private theorem sc_bv8_or4 (x : BitVec 8) :
    (x.setWidth 32 ||| (BitVec.setWidth 8 4#32).setWidth 32).setWidth 8 = x ||| 4#8 := by
  revert x; decide
private theorem sc_bv8_clr4 (x : BitVec 8) :
    (x.setWidth 32 &&& (BitVec.setWidth 8 251#32).setWidth 32).setWidth 8 = x &&& ~~~4#8 := by
  revert x; decide
private theorem sc_bv8_bit4_of_bit5 {x : BitVec 8} (h : (x &&& 5#8) = 0#8) : (x &&& 4#8) = 0#8 := by
  revert x h; decide
private theorem sc_bv8_bit2_of_fe {x : BitVec 8} (h : (x &&& 0xFE#8) = 0#8) :
    (x &&& 2#8) = 0#8 := by revert x h; decide

private theorem sc_set_ant_sz_self (h : FullHdr) : h.set_ant_sz h.ant_sz = h := by
  apply FullHdr.toBytes_inj
  rw [← FullHdr.set_ant_sz_toBytes, ← FullHdr.slice_ant_sz, List.append_assoc,
    show (1144 : Nat) = 1136 + 8 from rfl, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

private theorem sc_set_ant_sz_idem (h : FullHdr) (a b : BitVec 64) :
    (h.set_ant_sz a).set_ant_sz b = h.set_ant_sz b := by
  apply FullHdr.toBytes_inj
  have hlen : (h.toBytes.take 1136).length = 1136 :=
    List.length_take_of_le ((FullHdr.toBytes_length h).symm ▸ (by decide))
  have hlen2 : (h.toBytes.take 1136 ++ Int.toBytes 8 a.toInt).length = 1144 := by
    rw [List.length_append, hlen, Int.toBytes_length]
  have h1 : (h.set_ant_sz a).toBytes.take 1136 = h.toBytes.take 1136 := by
    rw [← FullHdr.set_ant_sz_toBytes h a, List.append_assoc,
      List.take_append_of_le_length (Nat.le_of_eq hlen.symm), List.take_take, Nat.min_self]
  have h2 : (h.set_ant_sz a).toBytes.drop 1144 = h.toBytes.drop 1144 := by
    rw [← FullHdr.set_ant_sz_toBytes h a, List.drop_append, hlen2, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (Nat.le_of_eq hlen2), List.nil_append]
  rw [← FullHdr.set_ant_sz_toBytes (h.set_ant_sz a) b, ← FullHdr.set_ant_sz_toBytes h b, h1, h2]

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
private theorem sep_rot7 (A B C D E F G H I : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ I)))))))) =
      (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ I)))))))) := by
  rw [sep_swap2 G H I, sep_rot6 A B C D E F H]
private theorem sep_rot8 (A B C D E F G H I J : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ J))))))))) =
      (I ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ J))))))))) := by
  rw [sep_swap2 H I J, sep_rot7 A B C D E F G I]
private theorem sep_rot9 (A B C D E F G H I J K : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ (J ⋆ K)))))))))) =
      (J ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ K)))))))))) := by
  rw [sep_swap2 I J K, sep_rot8 A B C D E F G H J]
private theorem sep_rot10 (A B C D E F G H I J K L : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ (J ⋆ (K ⋆ L))))))))))) =
      (K ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ (J ⋆ L))))))))))) := by
  rw [sep_swap2 J K L, sep_rot9 A B C D E F G H I K]
private theorem sep_rot11 (A B C D E F G H I J K L M : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ (J ⋆ (K ⋆ (L ⋆ M)))))))))))) =
      (L ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ (J ⋆ (K ⋆ M)))))))))))) := by
  rw [sep_swap2 K L M, sep_rot10 A B C D E F G H I J L]

private def SMem (hp ant' : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (lm : List (BitVec 8)) (ar ws ws1 ws2 : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq ((h.set_ant_sz ant').At hp) ⋆
    (array (t := i8) h.values vs.values ⋆
      (array (t := i8) h.lit_mark lm ⋆
        (array (t := i32) h.flags vs.flags ⋆
          (array (t := i32) h.watch_vec vs.watch_vec ⋆
            (array (t := i32) h.repr vs.repr ⋆
              (array (t := i32) h.arena ar ⋆
                (array (t := i32) h.watch_stk vs.watch_stk ⋆
                  (array (t := i32) h.wsort ws ⋆
                    (array (t := i32) h.work_stk1 ws1 ⋆
                      (array (t := i32) h.work_stk2 ws2 ⋆
                        (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)))))))))))) m

private theorem sMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    SMem hp h.ant_sz h vs vs.lit_mark vs.arena vs.wsort vs.work_stk1 vs.work_stk2 R m := by
  simp only [factorScanArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm
  unfold SMem; rw [sc_set_ant_sz_self]; exact hm

private theorem sMem_to_arrSet {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar ws ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SMem hp ant' h vs vs.lit_mark ar ws ws1 ws2 R m) :
    (Eq ((h.set_ant_sz ant').At hp) ⋆
      ArrSet (h.set_ant_sz ant') factorScanArrs
        ((((vs.set .arena ar).set .wsort ws).set .work_stk1 ws1).set .work_stk2 ws2) ⋆ R) m := by
  simp only [factorScanArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  exact hm

private theorem sMem_to_arenaNext {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar ws ws1 ws2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    (Eq ((h.set_ant_sz ant').At hp) ⋆ array (t := i32) (h.set_ant_sz ant').arena ar ⋆
      (array (t := i8) h.values vs.values ⋆
        (array (t := i8) h.lit_mark lm ⋆
          (array (t := i32) h.flags vs.flags ⋆
            (array (t := i32) h.watch_vec vs.watch_vec ⋆
              (array (t := i32) h.repr vs.repr ⋆
                (array (t := i32) h.watch_stk vs.watch_stk ⋆
                  (array (t := i32) h.wsort ws ⋆
                    (array (t := i32) h.work_stk1 ws1 ⋆
                      (array (t := i32) h.work_stk2 ws2 ⋆
                        (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R))))))))))) m := by
  unfold SMem at hm
  rw [sep_rot5 (array (t := i8) h.values vs.values) (array (t := i8) h.lit_mark lm)
      (array (t := i32) h.flags vs.flags) (array (t := i32) h.watch_vec vs.watch_vec)
      (array (t := i32) h.repr vs.repr) (array (t := i32) h.arena ar), ← sep_assoc] at hm
  exact hm

section MemOps
variable {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
  {lm : List (BitVec 8)} {ar ws ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem sMem_load_hdr {off : Nat} {val : BitVec 64} (hoff : off + 8 ≤ 1152)
    (hslice : ((h.set_ant_sz ant').toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length (h.set_ant_sz ant')
  have hsp := bytes_slice hp (h.set_ant_sz ant').toBytes off 8
    (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp (h.set_ant_sz ant').toBytes ⋆ _) m := hm
  rw [hsp, sep_assoc] at hm1; exact loadVal_cell64 hm1

private theorem sMem_store_ant (v : BitVec 64) (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    storeOk m i64 (hp + 1136#64) ∧
      SMem hp v h vs lm ar ws ws1 ws2 R (storeMem m i64 (hp + 1136#64) v) := by
  let ha := h.set_ant_sz ant'
  have hlen : 1136 + 8 ≤ ha.toBytes.length := (FullHdr.toBytes_length ha).symm ▸ (by decide)
  have hfit : ha.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length ha).symm ▸ (by decide)
  have hsp := bytes_slice hp ha.toBytes 1136 8 hlen hfit
  rw [FullHdr.slice_ant_sz ha] at hsp; have hm1 : (bytes hp ha.toBytes ⋆ _) m := hm
  rw [hsp, sep_assoc] at hm1
  have hst := store_cell64 v hm1
  refine ⟨hst.1, ?_⟩
  unfold SMem; show (bytes hp (h.set_ant_sz v).toBytes ⋆ _) _
  rw [← sc_set_ant_sz_idem h ant' v, ← FullHdr.set_ant_sz_toBytes ha v,
    bytes_slice_replace hp ha.toBytes (Int.toBytes 8 v.toInt) 1136 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]
  exact hst.2

private theorem sMem_load_lm {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i8 (h.lit_mark + l.setWidth 64) = some (lm[l.toNat]'hlt) := by
  unfold SMem at hm; rw [sep_rot2] at hm
  rw [sc_addr_u8]; exact loadVal_array (t := i8) (by decide) hlt hm

private theorem sMem_store_lm {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) (v : BitVec 8) :
    storeOk m i8 (h.lit_mark + l.setWidth 64) ∧
      SMem hp ant' h vs (lm.set l.toNat v) ar ws ws1 ws2 R
        (storeMem m i8 (h.lit_mark + l.setWidth 64) v) := by
  unfold SMem at hm; rw [sep_rot2] at hm
  rw [sc_addr_u8]; have hst := store_array (t := i8) v (by decide) hlt hm
  exact ⟨hst.1, by unfold SMem; rw [sep_rot2]; exact hst.2⟩

private theorem sMem_store_lm_or2 {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    let v := ((lm[l.toNat]'hlt).setWidth 32 ||| (BitVec.setWidth 8 2#32).setWidth 32).setWidth 8
    storeOk m i8 (h.lit_mark + l.setWidth 64) ∧
      SMem hp ant' h vs (lm.set l.toNat ((lm[l.toNat]'hlt) ||| 2#8)) ar ws ws1 ws2 R
        (storeMem m i8 (h.lit_mark + l.setWidth 64) v) := by
  have hst := sMem_store_lm hlt hm
    (((lm[l.toNat]'hlt).setWidth 32 ||| (BitVec.setWidth 8 2#32).setWidth 32).setWidth 8)
  exact ⟨hst.1, (congrArg (fun v' => SMem hp ant' h vs (lm.set l.toNat v') ar ws ws1 ws2 R _)
    (sc_bv8_or2 _)).mp hst.2⟩

private theorem sMem_store_lm_clr2 {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    let v := ((lm[l.toNat]'hlt).setWidth 32 &&& (BitVec.setWidth 8 253#32).setWidth 32).setWidth 8
    storeOk m i8 (h.lit_mark + l.setWidth 64) ∧
      SMem hp ant' h vs (lm.set l.toNat ((lm[l.toNat]'hlt) &&& ~~~2#8)) ar ws ws1 ws2 R
        (storeMem m i8 (h.lit_mark + l.setWidth 64) v) := by
  have hst := sMem_store_lm hlt hm
    (((lm[l.toNat]'hlt).setWidth 32 &&& (BitVec.setWidth 8 253#32).setWidth 32).setWidth 8)
  exact ⟨hst.1, (congrArg (fun v' => SMem hp ant' h vs (lm.set l.toNat v') ar ws ws1 ws2 R _)
    (sc_bv8_clr2 _)).mp hst.2⟩

private theorem sMem_store_lm_or4 {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    let v := ((lm[l.toNat]'hlt).setWidth 32 ||| (BitVec.setWidth 8 4#32).setWidth 32).setWidth 8
    storeOk m i8 (h.lit_mark + l.setWidth 64) ∧
      SMem hp ant' h vs (lm.set l.toNat ((lm[l.toNat]'hlt) ||| 4#8)) ar ws ws1 ws2 R
        (storeMem m i8 (h.lit_mark + l.setWidth 64) v) := by
  have hst := sMem_store_lm hlt hm
    (((lm[l.toNat]'hlt).setWidth 32 ||| (BitVec.setWidth 8 4#32).setWidth 32).setWidth 8)
  exact ⟨hst.1, (congrArg (fun v' => SMem hp ant' h vs (lm.set l.toNat v') ar ws ws1 ws2 R _)
    (sc_bv8_or4 _)).mp hst.2⟩

private theorem sMem_store_lm_clr4 {l : BitVec 32} (hlt : l.toNat < lm.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    let v := ((lm[l.toNat]'hlt).setWidth 32 &&& (BitVec.setWidth 8 251#32).setWidth 32).setWidth 8
    storeOk m i8 (h.lit_mark + l.setWidth 64) ∧
      SMem hp ant' h vs (lm.set l.toNat ((lm[l.toNat]'hlt) &&& ~~~4#8)) ar ws ws1 ws2 R
        (storeMem m i8 (h.lit_mark + l.setWidth 64) v) := by
  have hst := sMem_store_lm hlt hm
    (((lm[l.toNat]'hlt).setWidth 32 &&& (BitVec.setWidth 8 251#32).setWidth 32).setWidth 8)
  exact ⟨hst.1, (congrArg (fun v' => SMem hp ant' h vs (lm.set l.toNat v') ar ws ws1 ws2 R _)
    (sc_bv8_clr4 _)).mp hst.2⟩

private theorem sMem_load_fl {v : BitVec 32} (hlt : v.toNat < vs.flags.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i32 (h.flags + v.setWidth 64 * 4#64) = some (vs.flags[v.toNat]'hlt) := by
  unfold SMem at hm; rw [sep_rot3] at hm
  rw [sc_addr_u32]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem sMem_load_wv {ptr : BitVec 64} {n : Nat}
    (heq : ptr = h.watch_vec + BitVec.ofNat 64 (4 * n)) (hlt : n < vs.watch_vec.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i32 ptr = some (vs.watch_vec[n]'hlt) := by
  unfold SMem at hm; rw [sep_rot4] at hm
  rw [heq]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem sMem_load_rp {l : BitVec 32} (hlt : l.toNat < vs.repr.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i32 (h.repr + l.setWidth 64 * 4#64) = some (vs.repr[l.toNat]'hlt) := by
  unfold SMem at hm; rw [sep_rot5] at hm
  rw [sc_addr_u32]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem sMem_load_ar {ptr : BitVec 64} {n : Nat}
    (heq : ptr = h.arena + BitVec.ofNat 64 (4 * n)) (hlt : n < ar.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i32 ptr = some (ar[n]'hlt) := by
  unfold SMem at hm; rw [sep_rot6] at hm
  rw [heq]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem sMem_store_ar {ptr : BitVec 64} {n : Nat}
    (heq : ptr = h.arena + BitVec.ofNat 64 (4 * n)) (hlt : n < ar.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) (v : BitVec 32) :
    storeOk m i32 ptr ∧
      SMem hp ant' h vs lm (ar.set n v) ws ws1 ws2 R (storeMem m i32 ptr v) := by
  unfold SMem at hm; rw [sep_rot6] at hm
  rw [heq]; have hst := store_array (t := i32) v (by decide) hlt hm
  exact ⟨hst.1, by unfold SMem; rw [sep_rot6]; exact hst.2⟩

private theorem sMem_load_wstk {idx : BitVec 64} (hlt : idx.toNat < vs.watch_stk.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i32 (h.watch_stk + idx * 4#64) = some (vs.watch_stk[idx.toNat]'hlt) := by
  unfold SMem at hm; rw [sep_rot7] at hm
  rw [sc_addr_u64]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem sMem_load_ws {l : BitVec 32} (hlt : l.toNat < ws.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i32 (h.wsort + l.setWidth 64 * 4#64) = some (ws[l.toNat]'hlt) := by
  unfold SMem at hm; rw [sep_rot8] at hm
  rw [sc_addr_u32]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem sMem_store_ws {l : BitVec 32} (hlt : l.toNat < ws.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) (v : BitVec 32) :
    storeOk m i32 (h.wsort + l.setWidth 64 * 4#64) ∧
      SMem hp ant' h vs lm ar (ws.set l.toNat v) ws1 ws2 R
        (storeMem m i32 (h.wsort + l.setWidth 64 * 4#64) v) := by
  unfold SMem at hm; rw [sep_rot8] at hm
  rw [sc_addr_u32]; have hst := store_array (t := i32) v (by decide) hlt hm
  exact ⟨hst.1, by unfold SMem; rw [sep_rot8]; exact hst.2⟩

private theorem sMem_store_ws1 {idx : BitVec 32} (hlt : idx.toNat < ws1.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) (v : BitVec 32) :
    storeOk m i32 (h.work_stk1 + idx.setWidth 64 * 4#64) ∧
      SMem hp ant' h vs lm ar ws (ws1.set idx.toNat v) ws2 R
        (storeMem m i32 (h.work_stk1 + idx.setWidth 64 * 4#64) v) := by
  unfold SMem at hm; rw [sep_rot9] at hm
  rw [sc_addr_u32]; have hst := store_array (t := i32) v (by decide) hlt hm
  exact ⟨hst.1, by unfold SMem; rw [sep_rot9]; exact hst.2⟩

private theorem sMem_load_ws2 {ptr : BitVec 64} {n : Nat}
    (heq : ptr = h.work_stk2 + BitVec.ofNat 64 (4 * n)) (hlt : n < ws2.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i32 ptr = some (ws2[n]'hlt) := by
  unfold SMem at hm; rw [sep_rot10] at hm
  rw [heq]; exact loadVal_array (t := i32) (by decide) hlt hm

private theorem sMem_store_ws2 {ptr : BitVec 64} {n : Nat}
    (heq : ptr = h.work_stk2 + BitVec.ofNat 64 (4 * n)) (hlt : n < ws2.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) (v : BitVec 32) :
    storeOk m i32 ptr ∧
      SMem hp ant' h vs lm ar ws ws1 (ws2.set n v) R (storeMem m i32 ptr v) := by
  unfold SMem at hm; rw [sep_rot10] at hm
  rw [heq]; have hst := store_array (t := i32) v (by decide) hlt hm
  exact ⟨hst.1, by unfold SMem; rw [sep_rot10]; exact hst.2⟩

private theorem sMem_load_sb {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n)
    (hlt : n < vs.scratch_buf.length) (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m) :
    loadVal m i32 (h.scratch_buf + idx.setWidth 64 * 4#64) = some (vs.scratch_buf[n]'hlt) := by
  unfold SMem at hm; rw [sep_rot11] at hm
  rw [sc_addr_u32, hn]; exact loadVal_array (t := i32) (by decide) hlt hm

end MemOps

/-! ## 1. Shell & Prefix Combinators (Zero-`head_wp`, Curried, Depth-Flattening) -/

section Shells
variable {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}

private theorem sc_jnz_lm_bit0_ne {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i32]}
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
  ⟨fun h1 => hT (of_decide_eq_true (sc_bv8_bit0_ne x ▸ h1)),
   fun h0 => hF (Decidable.not_not.mp (of_decide_eq_false (sc_bv8_bit0_ne x ▸ h0)))⟩

private theorem sc_jnz_lm_bit0_eq {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : (x &&& 1#8) = 0#8 → wp Γ Q X e₁ m) (hF : (x &&& 1#8) ≠ 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (
      .let_ (Op.mk (.trunc 32 8) (.imm 1#32, ())) fun p2 =>
      .let_ (Op.mk (.zext 8 32) (.var x, ())) fun p3 =>
      .let_ (Op.mk (.zext 8 32) (.var p2.fst, ())) fun p4 =>
      .let_ (Op.mk (.and i32) (.var p3.fst, .var p4.fst, ())) fun p5 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p6 =>
      .let_ (Op.mk (.zext 8 32) (.var p6.fst, ())) fun p7 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p5.fst, .var p7.fst, ())) fun p8 =>
      .jnz (.var p8.fst) e₁ e₂) m :=
  ⟨fun h1 => hT (of_decide_eq_true (sc_bv8_bit0_eq x ▸ h1)),
   fun h0 => hF (of_decide_eq_false (sc_bv8_bit0_eq x ▸ h0))⟩

private theorem sc_jnz_lm_bit2_eq {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : (x &&& 2#8) = 0#8 → wp Γ Q X e₁ m) (hF : (x &&& 2#8) ≠ 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (
      .let_ (Op.mk (.trunc 32 8) (.imm 2#32, ())) fun p2 =>
      .let_ (Op.mk (.zext 8 32) (.var x, ())) fun p3 =>
      .let_ (Op.mk (.zext 8 32) (.var p2.fst, ())) fun p4 =>
      .let_ (Op.mk (.and i32) (.var p3.fst, .var p4.fst, ())) fun p5 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p6 =>
      .let_ (Op.mk (.zext 8 32) (.var p6.fst, ())) fun p7 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p5.fst, .var p7.fst, ())) fun p8 =>
      .jnz (.var p8.fst) e₁ e₂) m :=
  ⟨fun h1 => hT (of_decide_eq_true (sc_bv8_bit2_eq x ▸ h1)),
   fun h0 => hF (of_decide_eq_false (sc_bv8_bit2_eq x ▸ h0))⟩

private theorem sc_jnz_lm_bit5_ne {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : (x &&& 5#8) ≠ 0#8 → wp Γ Q X e₁ m) (hF : (x &&& 5#8) = 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (
      .let_ (Op.mk (.trunc 32 8) (.imm 5#32, ())) fun p2 =>
      .let_ (Op.mk (.zext 8 32) (.var x, ())) fun p3 =>
      .let_ (Op.mk (.zext 8 32) (.var p2.fst, ())) fun p4 =>
      .let_ (Op.mk (.and i32) (.var p3.fst, .var p4.fst, ())) fun p5 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p6 =>
      .let_ (Op.mk (.zext 8 32) (.var p6.fst, ())) fun p7 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p5.fst, .var p7.fst, ())) fun p8 =>
      .jnz (.var p8.fst) e₁ e₂) m :=
  ⟨fun h1 => hT (of_decide_eq_true (sc_bv8_bit5_ne x ▸ h1)),
   fun h0 => hF (Decidable.not_not.mp (of_decide_eq_false (sc_bv8_bit5_ne x ▸ h0)))⟩

private theorem sc_jnz_and1_ne {x : BitVec 32} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (
      .let_ (Op.mk (.and i32) (.var x, .imm 1#32, ())) fun p1 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p1.fst, .imm 0#32, ())) fun p2 =>
      .jnz (.var p2.fst) e₁ e₂) m :=
  ⟨fun _ => hT, fun _ => hF⟩

private theorem sc_prologue
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {cur_qn : BitVec 32}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i32]}
    (hm : SMem hp h.ant_sz h vs vs.lit_mark vs.arena vs.wsort vs.work_stk1 vs.work_stk2 R m)
    (hk : ∀ tk0, wp Γ Q X (k h.values h.watch_vec h.watch_stk h.arena h.lit_mark h.scratch_buf
      h.wsort h.work_stk1 h.flags h.work_stk2 h.repr
      (h.max_vars <<< (1 : Nat), ()) (tk0, ())) m) :
    wp Γ Q X (
      .let_ (Op.mk (.add i64) (.var hp, .imm 64#64, ())) fun p0 =>
      .load i64 (.var p0.fst) fun ld0 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 104#64, ())) fun p1 =>
      .load i64 (.var p1.fst) fun ld1 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 120#64, ())) fun p2 =>
      .load i64 (.var p2.fst) fun ld2 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 112#64, ())) fun p3 =>
      .load i64 (.var p3.fst) fun ld3 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 808#64, ())) fun p4 =>
      .load i64 (.var p4.fst) fun ld4 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 920#64, ())) fun p5 =>
      .load i64 (.var p5.fst) fun ld5 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 408#64, ())) fun p6 =>
      .load i64 (.var p6.fst) fun ld6 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 848#64, ())) fun p7 =>
      .load i64 (.var p7.fst) fun ld7 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 800#64, ())) fun p8 =>
      .load i64 (.var p8.fst) fun ld8 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 856#64, ())) fun p9 =>
      .load i64 (.var p9.fst) fun ld9 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 816#64, ())) fun pa =>
      .load i64 (.var pa.fst) fun lda =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 768#64, ())) fun pb =>
      .load i64 (.var pb.fst) fun ldb =>
      .let_ (Op.mk (.shl i64) (.var ldb, .imm 1#64, ())) fun pc =>
      .let_ (Op.mk (.zext 32 64) (.var cur_qn, ())) fun pd =>
      .call (as := [i64]) (bs := [i64]) "kissat_factor_clause_lines" (.var pd.fst, ()) fun pe =>
      .let_ (Op.mk (.add i64) (.imm 1#64, .var pe.fst, ())) fun pf =>
      k ld0 ld1 ld2 ld3 ld4 ld5 ld6 ld7 ld8 ld9 lda pc pf) m :=
  let ha := h.set_ant_sz h.ant_sz
  ⟨_, sMem_load_hdr (by decide) (FullHdr.slice_values ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_watch_vec ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_watch_stk ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_arena ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_lit_mark ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_scratch_buf ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_wsort ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_work_stk1 ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_flags ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_work_stk2 ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_repr ha) hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_max_vars ha) hm,
   wp_call_of_spec _ _ (hClines _ _ _ _ (hk (1#64 + factorClauseLines (cur_qn.setWidth 64))))⟩

private theorem sc_cand_push {hp ant' init_lits : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar ws ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop}
    {ncntd cand : BitVec 32} {onDone : Tup Val [i32] → Expr Val Cont [i32]}
    (hmv_b30 : h.max_vars.toNat < 2 ^ 30) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hws_l : ws.length = 2 * h.max_vars.toNat)
    (hcands : ScanCandsOk h init_lits ncntd.toNat ws1)
    (hcand_cv : cand.toNat < 2 * h.cur_vars.toNat) (hule : cand.toNat ≤ init_lits.toNat)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m)
    (hDone : ∀ (nc' : BitVec 32) (ws' ws1' : List (BitVec 32)) (m' : Mem 64),
      ScanCandsOk h init_lits nc'.toNat ws1' → ws'.length = 2 * h.max_vars.toNat →
      SMem hp ant' h vs lm ar ws' ws1' ws2 R m' → wp Γ Q X (onDone (nc', ())) m') :
    wp Γ Q X (
      .group (sig := [[i32]]) (fun _ => .cons (fun p_nc =>
        .group (sig := [[]]) (fun _ => .cons (fun _ => onDone p_nc) .nil) fun Js0 =>
        .let_ (Op.mk (.zext 32 64) (.var cand, ())) fun p1 =>
        .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4#64, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var h.wsort, .var p2.fst, ())) fun p3 =>
        .load i32 (.var p3.fst) fun ld =>
        .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var ld, .imm 4294967295#32, ())) fun p4 =>
        .jnz (.var p4.fst)
          (.let_ (Op.mk (.zext 32 64) (.var cand, ())) fun p5 =>
           .let_ (Op.mk (.mul i64) (.var p5.fst, .imm 4#64, ())) fun p6 =>
           .let_ (Op.mk (.add i64) (.var h.wsort, .var p6.fst, ())) fun p7 =>
           .let_ (Op.mk (.zext 32 64) (.var cand, ())) fun p8 =>
           .let_ (Op.mk (.mul i64) (.var p8.fst, .imm 4#64, ())) fun p9 =>
           .let_ (Op.mk (.add i64) (.var h.wsort, .var p9.fst, ())) fun pa =>
           .load i32 (.var pa.fst) fun ld2 =>
           .let_ (Op.mk (.add i32) (.var ld2, .imm 1#32, ())) fun pb =>
           .store (.var pb.fst) (.var p7.fst) (.jump Js0.fst ()))
          (.jump Js0.fst ())) .nil) fun Js_nc =>
      .let_ (Op.mk (.zext 32 64) (.var cand, ())) fun q1 =>
      .let_ (Op.mk (.mul i64) (.var q1.fst, .imm 4#64, ())) fun q2 =>
      .let_ (Op.mk (.add i64) (.var h.wsort, .var q2.fst, ())) fun q3 =>
      .load i32 (.var q3.fst) fun ld0 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ld0, .imm 0#32, ())) fun q4 =>
      .jnz (.var q4.fst)
        (.group (sig := [[i32]]) (fun _ => .cons (fun p =>
          .jump Js_nc.fst (.var p.fst, ())) .nil) fun Js_in =>
         .let_ (Op.mk (.zext 32 64) (.var ncntd, ())) fun q5 =>
         .let_ (Op.mk (.cmp .ult i64 .bool rfl)
           (.var q5.fst, .var (h.max_vars <<< (1 : Nat)), ())) fun q6 =>
         .jnz (.var q6.fst)
           (.let_ (Op.mk (.zext 32 64) (.var ncntd, ())) fun q7 =>
            .let_ (Op.mk (.mul i64) (.var q7.fst, .imm 4#64, ())) fun q8 =>
            .let_ (Op.mk (.add i64) (.var h.work_stk1, .var q8.fst, ())) fun q9 =>
            .store (t := i32) (.var cand) (.var q9.fst)
              (.let_ (Op.mk (.add i32) (.var ncntd, .imm 1#32, ())) fun qa =>
               .jump Js_in.fst (.var qa.fst, ())))
           (.jump Js_in.fst (.var ncntd, ())))
        (.jump Js_nc.fst (.var ncntd, ()))) m := by
  have hcand_mv : cand.toNat < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hcand_cv (Nat.mul_le_mul_left 2 hcv_le)
  have hml : (h.max_vars <<< (1 : Nat)).toNat = 2 * h.max_vars.toNat :=
    Common.bv64_shl1_lt63_toNat (sc_lt63_of_lt30 hmv_b30)
  refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) Prod.fst
    (fun st m2 => ScanCandsOk h init_lits st.1.toNat st.2 ∧
      SMem hp ant' h vs lm ar ws st.2 ws2 R m2) ?_ ?_
  · intro _ st m2 hst
    refine wp_join0 (fun m3 => ∃ ws', ws'.length = 2 * h.max_vars.toNat ∧
      SMem hp ant' h vs lm ar ws' st.2 ws2 R m3) ?_ ?_
    · intro _ m3 hm3
      obtain ⟨ws', hws', hm3'⟩ := hm3
      exact hDone st.1 ws' st.2 m3 hst.1 hws' hm3'
    · intro _ hJ0
      refine ⟨_, sMem_load_ws (hws_l.symm ▸ hcand_mv) hst.2, ?_⟩
      refine ⟨fun _ => ?_, fun _ => hJ0 m2 ⟨ws, hws_l, hst.2⟩⟩
      refine ⟨_, sMem_load_ws (hws_l.symm ▸ hcand_mv) hst.2, ?_⟩
      have hst_w := sMem_store_ws (hws_l.symm ▸ hcand_mv) hst.2
        ((ws[cand.toNat]'(hws_l.symm ▸ hcand_mv)) + 1#32)
      exact ⟨hst_w.1, hJ0 _ ⟨_, by rw [List.length_set, hws_l], hst_w.2⟩⟩
  · intro _ hJnc
    refine ⟨_, sMem_load_ws (hws_l.symm ▸ hcand_mv) hm, ?_⟩
    refine ⟨fun _ => ?_, fun _ => hJnc (ncntd, ws1) m ⟨hcands, hm⟩⟩
    refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) Prod.fst
      (fun st m2 => ScanCandsOk h init_lits st.1.toNat st.2 ∧
        SMem hp ant' h vs lm ar ws st.2 ws2 R m2)
      (fun _ st m2 hst => hJnc st m2 hst) fun _ hJin => ?_
    refine ⟨fun hlt_b => ?_, fun _ => hJin (ncntd, ws1) m ⟨hcands, hm⟩⟩
    have hnc_lt : ncntd.toNat < 2 * h.max_vars.toNat := by
      have h1 : (ncntd.setWidth 64).toNat < (h.max_vars <<< (1 : Nat)).toNat :=
        of_decide_eq_true hlt_b
      rwa [Common.bv32_setWidth64_toNat, hml] at h1
    have hnc1 : (ncntd + 1#32).toNat = ncntd.toNat + 1 :=
      Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hnc_lt)
        (sc_two_mul_lt32 hmv_b30))
    have hst1 := sMem_store_ws1 (hcands.2.1.symm ▸ hnc_lt) hm cand
    exact ⟨hst1.1, hJin (ncntd + 1#32, ws1.set ncntd.toNat cand) _
      ⟨hnc1 ▸ scanCandsOk_push hcands hnc_lt hule hcand_cv, hst1.2⟩⟩

private theorem sc_outer_step {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar ws ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop}
    {row_off cur_qn nql ncntd qi : BitVec 32} {ticks : BitVec 64}
    {J_clean : Cont [i32, i32, i32, i64]}
    {eAnt : Tup Val [i32, i32, i64] → Expr Val Cont [i32]}
    {eBin eLarge : BitVec 32 → Tup Cont [[i32, i32, i64]] → Expr Val Cont [i32]}
    {α : Type _} (proj : α → Tup Val [i32, i32, i64]) (AntInv : α → Mem 64 → Prop)
    (hro_le : row_off.toNat + cur_qn.toNat ≤ vs.scratch_buf.length)
    (hro_u32 : row_off.toNat + cur_qn.toNat < 2 ^ 32)
    (hm : SMem hp ant' h vs vs.lit_mark ar ws ws1 ws2 R m)
    (hDone : J_clean (nql, ncntd, qi, ticks, ()) m)
    (hAnt : qi.toNat < cur_qn.toNat → ∀ st m1, AntInv st m1 → wp Γ Q X (eAnt (proj st)) m1)
    (hBin : ∀ (hqi_lt : qi.toNat < cur_qn.toNat),
      ∀ qw, qw = vs.scratch_buf[row_off.toNat + qi.toNat]'(Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left hqi_lt _) hro_le) →
      ∀ (Jend : Cont [i32, i32, i64]), (∀ st m1, AntInv st m1 → Jend (proj st) m1) →
      (qw &&& 0x80000000#32) ≠ 0#32 → wp Γ Q X (eBin qw (Jend, ())) m)
    (hLarge : ∀ (hqi_lt : qi.toNat < cur_qn.toNat),
      ∀ qw, qw = vs.scratch_buf[row_off.toNat + qi.toNat]'(Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left hqi_lt _) hro_le) →
      ∀ (Jend : Cont [i32, i32, i64]), (∀ st m1, AntInv st m1 → Jend (proj st) m1) →
      (qw &&& 0x80000000#32) = 0#32 → wp Γ Q X (eLarge qw (Jend, ())) m) :
    wp Γ Q X (
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var qi, .var cur_qn, ())) fun p1 =>
      .jnz (.var p1.fst)
        (.let_ (Op.mk (.add i32) (.var row_off, .var qi, ())) fun p2 =>
         .let_ (Op.mk (.zext 32 64) (.var p2.fst, ())) fun p3 =>
         .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4#64, ())) fun p4 =>
         .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var p4.fst, ())) fun p5 =>
         .load i32 (.var p5.fst) fun ld =>
         .group (sig := [[i32, i32, i64]]) (fun _ => .cons eAnt .nil) fun Js =>
         .let_ (Op.mk (.and i32) (.var ld, .imm 2147483648#32, ())) fun p6 =>
         .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p6.fst, .imm 0#32, ())) fun p7 =>
         .jnz (.var p7.fst) (eBin ld Js) (eLarge ld Js))
        (.jump J_clean (.var nql, .var ncntd, .var qi, .var ticks, ()))) m := by
  refine ⟨fun hc => ?_, fun _ => hDone⟩
  have hqi_lt := of_decide_eq_true hc
  refine ⟨_, sMem_load_sb
    (Common.bv32_add_toNat (Nat.lt_trans (Nat.add_lt_add_left hqi_lt _) hro_u32))
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _) hro_le) hm, ?_⟩
  refine wp_join_state proj AntInv (fun _ st m1 hst => hAnt hqi_lt st m1 hst) fun Jend hJend =>
    ⟨fun hb => hBin hqi_lt _ rfl Jend hJend (bne_iff_ne.mp hb),
     fun hb => hLarge hqi_lt _ rfl Jend hJend (bne_eq_false_iff_eq.mp hb)⟩

private theorem sc_bin_head
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar ws ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop}
    {qw : BitVec 32} {tk : BitVec 64}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i32]}
    (h0 : 2 * (qw &&& 2147483647#32).toNat < vs.watch_vec.length)
    (h1 : 2 * (qw &&& 2147483647#32).toNat + 1 < vs.watch_vec.length)
    (hrp : (qw &&& 2147483647#32).toNat < vs.repr.length)
    (hm : SMem hp ant' h vs vs.lit_mark ar ws ws1 ws2 R m)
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
  ⟨_, sMem_load_wv (sc_addr_shl1 h.watch_vec _) h0 hm,
   _, sMem_load_wv (sc_addr_shl1_add1 h.watch_vec _) h1 hm,
   _, sMem_load_rp hrp hm,
   wp_call_of_spec _ _ (hClines _ _ _ _ (hk _ _
     (tk + 1#64 + factorClauseLines ((vs.repr[(qw &&& 2147483647#32).toNat]'hrp).setWidth 64))
     rfl rfl))⟩

private theorem sc_large_shell {hp ant' : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar ws ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop}
    {nql ncntd qw csz : BitVec 32} {tk : BitVec 64}
    {eClr2 : BitVec 32 → Tup Val [i32, i32, i64, i32] → Expr Val Cont [i32]}
    {ePost : BitVec 32 → Tup Val [i64] → Tup Val [i32, i32, i32, i32] →
      Tup Cont [[i32, i32, i64, i32]] → Expr Val Cont [i32]}
    {eMark : BitVec 32 → Tup Cont [[i32, i32, i32, i32]] → Tup Cont [[i32, i32, i32, i32]] →
      Tup Val [i32, i32, i32, i32] → Expr Val Cont [i32]}
    {βM αM αC : Type _}
    (projBrk : βM → Tup Val [i32, i32, i32, i32]) (BrkPost : βM → Mem 64 → Prop)
    (projLp : αM → Tup Val [i32, i32, i32, i32]) (μ : αM → Nat) (LpInv : αM → Mem 64 → Prop)
    (projC : αC → Tup Val [i32, i32, i64, i32]) (ClrInv : βM → αC → Mem 64 → Prop)
    (hlt : qw.toNat + 2 < ar.length) (hcsz : csz = ar[qw.toNat + 2]'hlt)
    (hm : SMem hp ant' h vs vs.lit_mark ar ws ws1 ws2 R m)
    (hInit : ∃ st0, projLp st0 = (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, ()) ∧ LpInv st0 m)
    (hMark : ∀ (B L : Cont [i32, i32, i32, i32]) st m1,
      (∀ bst m2, BrkPost bst m2 → B (projBrk bst) m2) →
      (∀ st' m2, μ st' < μ st → LpInv st' m2 → L (projLp st') m2) →
      LpInv st m1 → wp Γ Q X (eMark csz (B, ()) (L, ()) (projLp st)) m1)
    (hClr2 : ∀ bst m1, BrkPost bst m1 →
      ∀ stc m2, ClrInv bst stc m2 → wp Γ Q X (eClr2 csz (projC stc)) m2)
    (hSkip : ∀ bst m1, BrkPost bst m1 →
      ∃ stc0, projC stc0 = (nql, ncntd, tk + 1#64, (projBrk bst).2.2.2.1, ()) ∧ ClrInv bst stc0 m1)
    (hPost : ∀ bst m1, BrkPost bst m1 →
      ∀ (Jclr2 : Cont [i32, i32, i64, i32]), (∀ stc m2, ClrInv bst stc m2 → Jclr2 (projC stc) m2) →
        (projBrk bst).2.2.1 = 1#32 → (projBrk bst).1 ≠ 0xFFFFFFFF#32 →
        wp Γ Q X (ePost csz (tk + 1#64, ()) (projBrk bst) (Jclr2, ())) m1) :
    wp Γ Q X (
      .let_ (Op.mk (.zext 32 64) (.var qw, ())) fun p8 =>
      .let_ (Op.mk (.add i64) (.var p8.fst, .imm 2#64, ())) fun p9 =>
      .let_ (Op.mk (.mul i64) (.var p9.fst, .imm 4#64, ())) fun pa =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var pa.fst, ())) fun pb =>
      .load i32 (.var pb.fst) fun ld1 =>
      .let_ (Op.mk (.add i64) (.var tk, .imm 1#64, ())) fun p12 =>
      .group (sig := [[i32, i32, i32, i32]])
        (fun _ => .cons (fun p13 =>
          .group (sig := [[i32, i32, i64, i32]])
            (fun _ => .cons (fun p => eClr2 ld1 p) .nil) fun JsClr =>
          .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p13.snd.snd.fst, .imm 1#32, ())) fun p14 =>
          .jnz (.var p14.fst)
            (.let_ (Op.mk (.cmp .ne i32 .bool rfl)
                (.var p13.fst, .imm 4294967295#32, ())) fun p15 =>
             .jnz (.var p15.fst) (ePost ld1 p12 p13 JsClr)
               (.jump JsClr.fst (.var nql, .var ncntd, .var p12.fst, .var p13.snd.snd.snd.fst, ())))
            (.jump JsClr.fst (.var nql, .var ncntd, .var p12.fst, .var p13.snd.snd.snd.fst, ())))
          .nil) fun JsBrk =>
      .group (sig := [[i32, i32, i32, i32]])
        (fun JsLp => .cons (fun p => eMark ld1 JsBrk JsLp p) .nil) fun JsLp =>
      .jump JsLp.fst (.imm 4294967295#32, .imm 4294967295#32, .imm 0#32, .imm 0#32, ())) m := by
  subst hcsz
  refine ⟨_, sMem_load_ar (sc_addr_u32_add2 h.arena qw) hlt hm, ?_⟩
  refine wp_while_break_state projBrk BrkPost projLp μ LpInv ?_ hMark ?_
  · intro _ bst m1 hbst
    refine wp_join_state projC (ClrInv bst)
      (fun _ stc m2 hstc => hClr2 bst m1 hbst stc m2 hstc) fun Jclr hJclr => ?_
    obtain ⟨stc0, hproj0, hinv0⟩ := hSkip bst m1 hbst
    have hskip : Jclr (nql, ncntd, tk + 1#64, (projBrk bst).2.2.2.1, ()) m1 :=
      hproj0 ▸ hJclr stc0 m1 hinv0
    exact ⟨fun hfc => ⟨fun hml =>
      hPost bst m1 hbst Jclr hJclr (beq_iff_eq.mp hfc) (bne_iff_ne.mp hml),
      fun _ => hskip⟩, fun _ => hskip⟩
  · intro _ _ _ hL
    obtain ⟨st0, hproj0, hinv0⟩ := hInit
    exact wp_jump_state st0 hproj0.symm (hL st0 m hinv0)

private theorem sc_post_mark_head
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    {hp ant' tk1 : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar ws ws1 ws2 : List (BitVec 32)} {R : Mem 64 → Prop}
    {ml md : BitVec 32}
    {k : Tup Val [i64] → Tup Val [i64] → Val i64 → Tup Val [i64] → Expr Val Cont [i32]}
    (h0 : 2 * ml.toNat < vs.watch_vec.length) (h1 : 2 * ml.toNat + 1 < vs.watch_vec.length)
    (hm : SMem hp ant' h vs lm ar ws ws1 ws2 R m)
    (hk : ∀ moff mend tk0,
      moff = (vs.watch_vec[2 * ml.toNat]'h0).setWidth 64 →
      mend = moff + (vs.watch_vec[2 * ml.toNat + 1]'h1).setWidth 64 →
      wp Γ Q X (k (moff, ()) (mend, ()) h.max_vars (tk0, ())) m) :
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
      .let_ (Op.mk (.add i64) (.var hp, .imm 768#64, ())) fun p42 =>
      .load i64 (.var p42.fst) fun ld_mv =>
      .let_ (Op.mk (.add i64) (.var tk1, .imm 1#64, ())) fun p43 =>
      .let_ (Op.mk (.zext 32 64) (.var md, ())) fun p44 =>
      .call (as := [i64]) (bs := [i64]) "kissat_factor_clause_lines" (.var p44.fst, ()) fun p45 =>
      .let_ (Op.mk (.add i64) (.var p43.fst, .var p45.fst, ())) fun p46 =>
      k p33 p41 ld_mv p46) m :=
  ⟨_, sMem_load_wv (sc_addr_shl1 h.watch_vec ml) h0 hm,
   _, sMem_load_wv (sc_addr_shl1_add1 h.watch_vec ml) h1 hm,
   _, sMem_load_hdr (by decide) (FullHdr.slice_max_vars (h.set_ant_sz ant')) hm,
   wp_call_of_spec _ _ (hClines _ _ _ _
     (hk _ _ (tk1 + 1#64 + factorClauseLines (md.setWidth 64)) rfl rfl))⟩

end Shells

/-! ## 2. Pure Watch-Slice, Clause-Literal & State-Invariant Helpers -/

private def ScanStateOk (hp init_lits : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (nql ncntd : BitVec 32) (ant' : BitVec 64)
    (lm : List (BitVec 8)) (ar ws ws1 ws2 : List (BitVec 32)) (m : Mem 64) : Prop :=
  ScanArState h vs nql.toNat ws2 ar ∧ ScanCandsOk h init_lits ncntd.toNat ws1 ∧
  ws.length = 2 * h.max_vars.toNat ∧ SMem hp ant' h vs lm ar ws ws1 ws2 R m

private def CleanInv (hp init_lits : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (nql ncntd : BitVec 32) (m : Mem 64) : Prop :=
  ∃ ant' ar ws ws1 ws2, ScanStateOk hp init_lits h vs R nql ncntd ant' vs.lit_mark ar ws ws1 ws2 m

private def Clr2Inv (hp ant' init_lits : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (qw csz : BitVec 32) (lm : List (BitVec 8))
    (nql ncntd : BitVec 32) (m : Mem 64) : Prop :=
  ∃ ar ws ws1 ws2, ScanLmBit2ClrInv h ar vs.lit_mark qw.toNat 0 csz.toNat lm ∧
    ScanStateOk hp init_lits h vs R nql ncntd ant' lm ar ws ws1 ws2 m

private def MpFinInv (hp ant' init_lits : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (lm0 : List (BitVec 8)) (nql ncntd nnou : BitVec 32) (m : Mem 64) : Prop :=
  ∃ ar ws ws1 ws2 lm, ScanArState h vs nql.toNat ws2 ar ∧ ScanCandsOk h init_lits ncntd.toNat ws1 ∧
    ws.length = 2 * h.max_vars.toNat ∧ ScanLmBit4Inv h lm0 ws2 0 nnou.toNat lm ∧
    SMem hp ant' h vs lm ar ws ws1 ws2 R m

private def ScanWsInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (lit : Nat) (qend qp : BitVec 64) : Prop :=
  watchOff vs.watch_vec lit ≤ qp.toNat ∧ qp.toNat ≤ qend.toNat ∧
  FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    lit qp.toNat (qend.toNat - qp.toNat)

private theorem sc_ws_init {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lit : Nat} {qoff qend : BitVec 64}
    (ho : qoff.toNat = watchOff vs.watch_vec lit)
    (he : qend.toNat = watchOff vs.watch_vec lit + watchSize vs.watch_vec lit)
    (hsl : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      lit (watchOff vs.watch_vec lit) (watchSize vs.watch_vec lit)) :
    ScanWsInv F_cur h vs lit qend qoff :=
  ⟨ho ▸ Nat.le_refl _, ho ▸ he ▸ Nat.le_add_right _ _,
    by rw [ho, he, Nat.add_sub_cancel_left]; exact hsl⟩

private theorem sc_ws_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lit : Nat} {qend qp : BitVec 64} (hlo : watchOff vs.watch_vec lit ≤ qp.toNat)
    (hlt : qp.toNat < qend.toNat) (hqp1 : (qp + 1#64).toNat = qp.toNat + 1)
    (hnext : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      lit (qp.toNat + 1) (qend.toNat - (qp.toNat + 1))) :
    qend.toNat - (qp + 1#64).toNat < qend.toNat - qp.toNat ∧
      ScanWsInv F_cur h vs lit qend (qp + 1#64) :=
  ⟨hqp1 ▸ sc_sub_lt_succ hlt, hqp1 ▸ Nat.le_trans hlo (Nat.le_succ _),
    hqp1 ▸ Nat.succ_le_of_lt hlt, hqp1 ▸ hnext⟩

private theorem sc_qp_step {h : FullHdr} {vs : ArrVals} {lit : Nat} {qend qp : BitVec 64}
    (hws_len : vs.watch_stk.length = h.wcap.toNat) (hwlen_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hwc_b30 : h.wcap.toNat < 2 ^ 30)
    (hbd : watchOff vs.watch_vec lit + watchSize vs.watch_vec lit ≤ h.wlen.toNat)
    (he : qend.toNat = watchOff vs.watch_vec lit + watchSize vs.watch_vec lit)
    (hlt : qp.toNat < qend.toNat) :
    qp.toNat < vs.watch_stk.length ∧ (qp + 1#64).toNat = qp.toNat + 1 :=
  have hws : qp.toNat < vs.watch_stk.length :=
    hws_len.symm ▸ Nat.lt_of_lt_of_le (he ▸ hlt) (Nat.le_trans hbd hwlen_le)
  ⟨hws, Common.bv64_add1_toNat (sc_lt64_of_lt32 (sc_lt32_of_lt30
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hws_len ▸ hws)) hwc_b30)))⟩

private theorem sc_wv_setup {h : FullHdr} {vs : ArrVals} {q : BitVec 32}
    (hb : FactorHdrBounds h) (hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (hwc_b30 : h.wcap.toNat < 2 ^ 30) (hq_cv : q.toNat < 2 * h.cur_vars.toNat)
    (hbd : watchOff vs.watch_vec q.toNat + watchSize vs.watch_vec q.toNat ≤ h.wlen.toNat) :
    q.toNat < 2 * h.max_vars.toNat ∧ 2 * q.toNat < vs.watch_vec.length ∧
    2 * q.toNat + 1 < vs.watch_vec.length ∧
    watchOff vs.watch_vec q.toNat + watchSize vs.watch_vec q.toNat < 2 ^ 64 :=
  have hmv : q.toNat < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hq_cv (Nat.mul_le_mul_left 2 hb.cur_vars_le)
  have h21 : 2 * q.toNat + 1 < vs.watch_vec.length := hwv_len.symm ▸ sc_two_mul_add1_lt hmv
  ⟨hmv, Nat.lt_trans (Nat.lt_succ_self _) h21, h21,
    sc_lt64_of_lt32 (sc_lt32_of_lt30 (Nat.lt_of_le_of_lt (Nat.le_trans hbd hb.wlen_le) hwc_b30))⟩

private theorem sc_wv_end_toNat {wvec : List (BitVec 32)} {q : BitVec 32}
    (h0 : 2 * q.toNat < wvec.length) (h1 : 2 * q.toNat + 1 < wvec.length)
    (hfit : watchOff wvec q.toNat + watchSize wvec q.toNat < 2 ^ 64) :
    ((wvec[2 * q.toNat]'h0).setWidth 64).toNat = watchOff wvec q.toNat ∧
    ((wvec[2 * q.toNat]'h0).setWidth 64 + (wvec[2 * q.toNat + 1]'h1).setWidth 64).toNat =
      watchOff wvec q.toNat + watchSize wvec q.toNat := by
  have ho : ((wvec[2 * q.toNat]'h0).setWidth 64).toNat = watchOff wvec q.toNat := by
    unfold watchOff; rw [Common.bv32_setWidth64_toNat, sc_getElem_getD 0#32 h0]
  have hs : ((wvec[2 * q.toNat + 1]'h1).setWidth 64).toNat = watchSize wvec q.toNat := by
    unfold watchSize; rw [Common.bv32_setWidth64_toNat, sc_getElem_getD 0#32 h1]
  exact ⟨ho, by rw [Common.bv64_add_toNat (by rw [ho, hs]; exact hfit), ho, hs]⟩

private theorem sc_clause_lit_bounds {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {qw j csz : BitVec 32}
    (hb : FactorHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har'_l : ar'.length = h.arena_cap.toNat)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_ng : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat)
    (har_ce : ∀ t < arenaClauseSize vs.arena qw.toNat,
      ar'[qw.toNat + 3 + t]? = vs.arena[qw.toNat + 3 + t]?)
    (hj_lt : j.toNat < csz.toNat) :
    ∃ hidx : qw.toNat + 3 + j.toNat < ar'.length,
      (ar'[qw.toNat + 3 + j.toNat]'hidx).toNat < 2 * h.cur_vars.toNat ∧
      (ar'[qw.toNat + 3 + j.toNat]'hidx).toNat < 2 * h.max_vars.toNat ∧
      (j + 1#32).toNat = j.toNat + 1 := by
  have hwf := ha.refs_wf qw.toNat hqw_ref
  have hcap : qw.toNat + 3 + arenaClauseSize vs.arena qw.toNat ≤ h.arena_cap.toNat :=
    Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hb.arena_len_le
  have hj_vs : j.toNat < arenaClauseSize vs.arena qw.toNat := hcsz_eq ▸ hj_lt
  have hidx : qw.toNat + 3 + j.toNat < ar'.length :=
    har'_l.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_vs _) hcap
  have hlt_cv : (ar'[qw.toNat + 3 + j.toNat]'hidx).toNat < 2 * h.cur_vars.toNat := by
    rw [sc_getElem_getD 0#32 hidx, har_ce j.toNat hj_vs]
    exact ha.lits_lt qw.toNat hqw_ref hqw_ng _
      (filter_arena_lit_mem har_len hb.arena_len_le ha hqw_ref hj_vs)
  have hlt_mv : (ar'[qw.toNat + 3 + j.toNat]'hidx).toNat < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hlt_cv (Nat.mul_le_mul_left 2 hb.cur_vars_le)
  have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
    Common.bv32_add1_toNat (sc_lt32_of_lt30 (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.succ_le_of_lt hj_vs) (Nat.le_trans (Nat.le_add_left _ _) hcap))
      (sc_lt30_of_dimacs hb.arena_cap_lt)))
  exact ⟨hidx, hlt_cv, hlt_mv, hj1⟩

private theorem sc_trail_clear_aux {h : FullHdr} {vs : ArrVals} {nql ci : BitVec 32}
    {ws2 ar0 : List (BitVec 32)}
    (har_len : vs.arena.length = h.arena_cap.toNat) (hql_l : ws2.length = 2 * h.max_vars.toNat)
    (hmv_b30 : h.max_vars.toNat < 2 ^ 30) (hnql_le : nql.toNat ≤ h.max_vars.toNat)
    (har_i : ScanArBvaqInv h vs ci.toNat nql.toNat ws2 ar0) (hci_lt : ci.toNat < nql.toNat) :
    ∃ hci_ql : ci.toNat < ws2.length,
    ∃ hw_lt : (ws2[ci.toNat]'hci_ql).toNat < ar0.length,
      (ci + 1#32).toNat = ci.toNat + 1 ∧
      ScanArBvaqInv h vs (ci + 1#32).toNat nql.toNat ws2
        (ar0.set (ws2[ci.toNat]'hci_ql).toNat
          ((ar0[(ws2[ci.toNat]'hci_ql).toNat]'hw_lt) &&& ~~~0x02000000#32)) := by
  have hci_mv : ci.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hci_lt hnql_le
  have hci_ql : ci.toNat < ws2.length :=
    hql_l.symm ▸ Nat.lt_of_lt_of_le hci_mv (Nat.le_mul_of_pos_left _ (by decide))
  have hstep := scanArBvaqInv_clear_step har_len har_i hci_lt
  have hw_lt : (ws2[ci.toNat]'hci_ql).toNat < ar0.length := by
    rw [sc_getElem_getD 0#32 hci_ql]; exact hstep.1
  have hci1 : (ci + 1#32).toNat = ci.toNat + 1 :=
    Common.bv32_add1_toNat (sc_lt32_of_lt30 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hci_mv) hmv_b30))
  have h2 := hstep.2
  rw [← sc_getElem_getD 0#32 hci_ql, ← sc_getElem_getD 0#32 hw_lt] at h2
  exact ⟨hci_ql, hw_lt, hci1, hci1 ▸ h2⟩

private theorem sc_sweep_step_aux {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ant' cp : BitVec 64} {ar0 : List (BitVec 32)}
    (hb : FactorHdrBounds h)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har_b30 : h.arena_cap.toNat < 2 ^ 30) (hsw : ScanBvaqSweepInv h vs cp.toNat ar0)
    (hcp_lt : cp.toNat < h.arena_len.toNat) :
    ∃ hcp_ar : cp.toNat < ar0.length,
      let ar1 := ar0.set cp.toNat ((ar0[cp.toNat]'hcp_ar) &&& ~~~0x02000000#32)
      let nxt := (BitVec.ofNat 32 (arenaNextOff ar1 (h.set_ant_sz ant').arena_len.toNat
        (cp.setWidth 32).toNat)).setWidth 64
      ArenaOk (h.set_ant_sz ant') ar1 ∧ (decide (nxt.toNat ≤ cp.toNat) = true → False) ∧
      h.arena_len.toNat - nxt.toNat < h.arena_len.toNat - cp.toNat ∧
      ScanBvaqSweepInv h vs nxt.toNat ar1 := by
  have hstep := scanBvaqSweepInv_step ha hb.arena_len_le hsw hcp_lt
  have hcp_ar : cp.toNat < ar0.length := hstep.2.1
  have har1_eq : ar0.set cp.toNat ((ar0[cp.toNat]'hcp_ar) &&& ~~~0x02000000#32) =
      ar0.set cp.toNat (ar0[cp.toNat]?.getD 0#32 &&& ~~~0x02000000#32) := by
    rw [sc_getElem_getD 0#32 hcp_ar]
  have hcp32 : (cp.setWidth 32).toNat = cp.toNat :=
    Common.bv64_setWidth32_toNat (sc_lt32_of_lt30 (Nat.lt_trans hstep.1 har_b30))
  have hnxt_lt : arenaNextOff (ar0.set cp.toNat ((ar0[cp.toNat]'hcp_ar) &&& ~~~0x02000000#32))
      h.arena_len.toNat cp.toNat < 2 ^ 32 :=
    sc_lt32_of_lt30 (Nat.lt_of_le_of_lt
      (Nat.le_trans (har1_eq ▸ hstep.2.2.2.1) hb.arena_len_le) har_b30)
  have hnxt_eq : ((BitVec.ofNat 32 (arenaNextOff
      (ar0.set cp.toNat ((ar0[cp.toNat]'hcp_ar) &&& ~~~0x02000000#32))
      (h.set_ant_sz ant').arena_len.toNat (cp.setWidth 32).toNat)).setWidth 64).toNat =
      arenaNextOff (ar0.set cp.toNat ((ar0[cp.toNat]'hcp_ar) &&& ~~~0x02000000#32))
        h.arena_len.toNat cp.toNat := by
    rw [Common.bv32_setWidth64_toNat, hcp32]; exact Common.bv32_ofNat_toNat hnxt_lt
  exact ⟨hcp_ar, ⟨hb.arena_len_le, har1_eq ▸ hstep.2.2.2.2.2.2.1, sc_lt62_of_lt30 har_b30⟩,
    fun hle => absurd (har1_eq ▸ hstep.2.2.1) (Nat.not_lt.mpr (hnxt_eq ▸ of_decide_eq_true hle)),
    hnxt_eq ▸ Nat.sub_lt_sub_left hcp_lt (har1_eq ▸ hstep.2.2.1),
    hnxt_eq ▸ har1_eq ▸ hstep.2.2.2.2⟩

private theorem sc_mark_step_aux {h : FullHdr} {vs : ArrVals} {qw k : BitVec 32}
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
    rw [← sc_getElem_getD 0#32 hk_ar, ← lmBit2Inv_preserves_bit0 hlm hl_mv,
      ← sc_getElem_getD 0#8 (hlm.1.symm ▸ hl_mv)]; exact hb0_ne), fun hb0_eq => ?_⟩
  have h1 := lmBit2Inv_or2 hlm (by rw [← sc_getElem_getD 0#32 hk_ar]; exact hl_mv) (by
    rw [← sc_getElem_getD 0#32 hk_ar, ← lmBit2Inv_preserves_bit0 hlm hl_mv,
      ← sc_getElem_getD 0#8 (hlm.1.symm ▸ hl_mv)]; exact hb0_eq)
  dsimp only at h1
  rw [← sc_getElem_getD 0#32 hk_ar, ← sc_getElem_getD 0#8 (hlm.1.symm ▸ hl_mv)] at h1; exact h1

private theorem sc_mp_hdr_aux {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nql_m dr csz : BitVec 32} {ws2_m ar_m : List (BitVec 32)}
    (hb : FactorHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har_m : ScanArState h vs nql_m.toNat ws2_m ar_m)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    dr.toNat < h.arena_cap.toNat ∧
    ∃ hdr_ar : dr.toNat < ar_m.length,
    ∃ hdr_ar2 : dr.toNat + 2 < ar_m.length,
      ((ar_m[dr.toNat]'hdr_ar &&& 0x02480000#32 != 0#32) = false →
        arenaClauseGarb vs.arena dr.toNat = false ∧
        (ar_m[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32) ∧
      ((ar_m[dr.toNat + 2]'hdr_ar2 != csz) = false →
        csz.toNat = arenaClauseSize vs.arena dr.toNat) := by
  have hwf_d := ha.refs_wf dr.toNat hdr_ref
  have hdr_cap : dr.toNat < h.arena_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_trans hwf_d.1 hb.arena_len_le)
  have hdr_ar : dr.toNat < ar_m.length := har_m.1.symm ▸ hdr_cap
  have hdr_ar2 : dr.toNat + 2 < ar_m.length :=
    har_m.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
      (Nat.le_trans hwf_d.1 hb.arena_len_le)
  have har_d_ce := scanArState_clause_eq ha hb.arena_len_le har_m hdr_ref
  refine ⟨hdr_cap, hdr_ar, hdr_ar2, fun hand0_b =>
    scanArState_garb_false_of_and_0248 har_len hb.arena_len_le ha har_m hdr_ref
      (by rw [← sc_getElem_getD 0#32 hdr_ar]; exact bne_eq_false_iff_eq.mp hand0_b),
    fun hcsz_b => ?_⟩
  unfold arenaClauseSize
  rw [← har_d_ce.1, ← sc_getElem_getD 0#32 hdr_ar2, bne_eq_false_iff_eq.mp hcsz_b]

private theorem sc_mp_bvaq_branch_aux {h : FullHdr} {vs : ArrVals} {nql_m nn' dr : BitVec 32}
    {ar_m ws2_1 : List (BitVec 32)} {lm0 lm1 : List (BitVec 8)}
    (hmv_b30 : h.max_vars.toNat < 2 ^ 30)
    (har_1 : ScanArState h vs nql_m.toNat ws2_1 ar_m)
    (hlm4_1 : ScanLmBit4Inv h lm0 ws2_1 0 nn'.toNat lm1)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hdr_cap : dr.toNat < h.arena_cap.toNat) (hdr_ar : dr.toNat < ar_m.length)
    (hdr_nbvaq : (ar_m[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32) :
    let ar_bvaq := ar_m.set dr.toNat ((ar_m[dr.toNat]'hdr_ar) ||| 0x02000000#32)
    (decide ((nql_m.setWidth 64).toNat < h.max_vars.toNat) = true →
      nql_m.toNat < ws2_1.length ∧
        ScanArState h vs (nql_m + 1#32).toNat (ws2_1.set nql_m.toNat dr) ar_bvaq ∧
        ScanLmBit4Inv h lm0 (ws2_1.set nql_m.toNat dr) 0 nn'.toNat lm1) ∧
    (decide ((nql_m.setWidth 64).toNat < h.max_vars.toNat) = false →
      ScanArState h vs ((h.max_vars + 1#64).setWidth 32).toNat ws2_1 ar_bvaq) := by
  have har_bvaq_eq : ar_m.set dr.toNat ((ar_m[dr.toNat]'hdr_ar) ||| 0x02000000#32) =
      ar_m.set dr.toNat (ar_m[dr.toNat]?.getD 0#32 ||| 0x02000000#32) := by
    rw [sc_getElem_getD 0#32 hdr_ar]
  refine ⟨fun hlt_b => ?_, fun hge_b => ?_⟩
  · have hnq_lt : nql_m.toNat < h.max_vars.toNat := by
      have h1 := of_decide_eq_true hlt_b; rwa [Common.bv32_setWidth64_toNat] at h1
    have hnq_ws2 : nql_m.toNat < ws2_1.length :=
      hlm4_1.2.1.symm ▸ Nat.lt_of_lt_of_le hnq_lt (Nat.le_mul_of_pos_left _ (by decide))
    have hnq1 : (nql_m + 1#32).toNat = nql_m.toNat + 1 :=
      Common.bv32_add1_toNat (sc_lt32_of_lt30
        (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hnq_lt) hmv_b30))
    exact ⟨hnq_ws2, hnq1 ▸ har_bvaq_eq ▸ scanArState_push_lt har_1 hnq_lt hdr_ref hdr_cap hdr_nbvaq,
      scanLmBit4Inv_set_ql_lo hlm4_1 hnq_lt dr⟩
  · have hnq_ge : h.max_vars.toNat ≤ nql_m.toNat := by
      have h1 := of_decide_eq_false hge_b
      rw [Common.bv32_setWidth64_toNat] at h1; exact Nat.le_of_not_lt h1
    have hmv1_lt32 : h.max_vars.toNat + 1 < 2 ^ 32 :=
      Nat.lt_trans (Nat.add_lt_add_right hmv_b30 1) (by decide)
    have hmv1_64 : (h.max_vars + 1#64).toNat = h.max_vars.toNat + 1 :=
      Common.bv64_add1_toNat (sc_lt64_of_lt32 hmv1_lt32)
    have hmv1 : ((h.max_vars + 1#64).setWidth 32).toNat = h.max_vars.toNat + 1 := by
      rw [Common.bv64_setWidth32_toNat (hmv1_64 ▸ hmv1_lt32), hmv1_64]
    exact hmv1 ▸ har_bvaq_eq ▸ scanArState_push_overflow har_1 hnq_ge hdr_ref hdr_cap hdr_nbvaq

private theorem sc_mp_nnou_aux {h : FullHdr} {vs : ArrVals} {nql_m nnou_m cand : BitVec 32}
    {ar_m ws2_m : List (BitVec 32)} {lm0 lm_m : List (BitVec 8)}
    (hmv_b30 : h.max_vars.toNat < 2 ^ 30)
    (har_m : ScanArState h vs nql_m.toNat ws2_m ar_m)
    (hlm4_m : ScanLmBit4Inv h lm0 ws2_m 0 nnou_m.toNat lm_m)
    (hcand_mv : cand.toNat < 2 * h.max_vars.toNat)
    (hcand_b5 : (lm_m[cand.toNat]?.getD 0#8 &&& 5#8) = 0#8)
    (hlt_b : decide ((nnou_m.setWidth 64).toNat < h.max_vars.toNat) = true) :
    ∃ hcand_lm : cand.toNat < lm_m.length,
      h.max_vars.toNat + nnou_m.toNat < ws2_m.length ∧
      h.max_vars.toNat + nnou_m.toNat < 2 ^ 64 ∧
      ScanArState h vs nql_m.toNat (ws2_m.set (h.max_vars.toNat + nnou_m.toNat) cand) ar_m ∧
      ScanLmBit4Inv h lm0 (ws2_m.set (h.max_vars.toNat + nnou_m.toNat) cand) 0 (nnou_m + 1#32).toNat
        (lm_m.set cand.toNat ((lm_m[cand.toNat]'hcand_lm) ||| 4#8)) := by
  have hnn_lt : nnou_m.toNat < h.max_vars.toNat := by
    have h1 := of_decide_eq_true hlt_b; rwa [Common.bv32_setWidth64_toNat] at h1
  have hcand_lm : cand.toNat < lm_m.length := hlm4_m.1.symm ▸ hcand_mv
  have hidx_lt : h.max_vars.toNat + nnou_m.toNat < ws2_m.length := by
    rw [hlm4_m.2.1, Nat.two_mul]; exact Nat.add_lt_add_left hnn_lt _
  have hadd_fit : h.max_vars.toNat + nnou_m.toNat < 2 ^ 64 :=
    sc_lt64_of_lt32 (Nat.lt_trans (hlm4_m.2.1 ▸ hidx_lt) (sc_two_mul_lt32 hmv_b30))
  have hnn1 : (nnou_m + 1#32).toNat = nnou_m.toNat + 1 :=
    Common.bv32_add1_toNat (sc_lt32_of_lt30 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hnn_lt) hmv_b30))
  have hpush := scanLmBit4Inv_push hlm4_m hnn_lt hcand_mv (sc_bv8_bit4_of_bit5 hcand_b5)
  rw [← sc_getElem_getD 0#8 hcand_lm] at hpush
  exact ⟨hcand_lm, hidx_lt, hadd_fit, scanArState_set_ql_hi har_m (Nat.le_add_right _ _) cand,
    hnn1 ▸ hpush⟩

private theorem sc_clr4_step_aux {h : FullHdr} {nnou_m j : BitVec 32}
    {ws2_m : List (BitVec 32)} {lm0 lmj : List (BitVec 8)}
    (hmv_b30 : h.max_vars.toNat < 2 ^ 30) (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_b4 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 4#8) = 0#8)
    (hql_m : ws2_m.length = 2 * h.max_vars.toNat) (hnn_le : nnou_m.toNat ≤ h.max_vars.toNat)
    (hlmj : ScanLmBit4Inv h lm0 ws2_m j.toNat nnou_m.toNat lmj) (hj_lt : j.toNat < nnou_m.toNat) :
    ∃ hidx_lt : h.max_vars.toNat + j.toNat < ws2_m.length,
    ∃ hcl_lt : (ws2_m[h.max_vars.toNat + j.toNat]'hidx_lt).toNat < lmj.length,
      h.max_vars.toNat + j.toNat < 2 ^ 64 ∧ (j + 1#32).toNat = j.toNat + 1 ∧
      ScanLmBit4Inv h lm0 ws2_m (j + 1#32).toNat nnou_m.toNat
        (lmj.set (ws2_m[h.max_vars.toNat + j.toNat]'hidx_lt).toNat
          ((lmj[(ws2_m[h.max_vars.toNat + j.toNat]'hidx_lt).toNat]'hcl_lt) &&& ~~~4#8)) := by
  have hj_mv : j.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hj_lt hnn_le
  have hidx_lt : h.max_vars.toNat + j.toNat < ws2_m.length := by
    rw [hql_m, Nat.two_mul]; exact Nat.add_lt_add_left hj_mv _
  have hadd_fit : h.max_vars.toNat + j.toNat < 2 ^ 64 :=
    sc_lt64_of_lt32 (Nat.lt_trans (hql_m ▸ hidx_lt) (sc_two_mul_lt32 hmv_b30))
  have hstep := scanLmBit4Inv_clear_step hlm0_len hlm0_b4 hlmj hj_lt
  have hcl_lt : (ws2_m[h.max_vars.toNat + j.toNat]'hidx_lt).toNat < lmj.length := by
    rw [sc_getElem_getD 0#32 hidx_lt]; exact hstep.1
  have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
    Common.bv32_add1_toNat (sc_lt32_of_lt30 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_mv) hmv_b30))
  have h2 := hstep.2
  rw [← sc_getElem_getD 0#32 hidx_lt, ← sc_getElem_getD 0#8 hcl_lt] at h2
  exact ⟨hidx_lt, hcl_lt, hadd_fit, hj1, hj1 ▸ h2⟩

private theorem sc_bv32_zext64_le {x : BitVec 32} {y : BitVec 64}
    (h : decide ((x.setWidth 64).toNat ≤ y.toNat) = true) : x.toNat ≤ y.toNat := by
  have h1 := of_decide_eq_true h; rwa [Common.bv32_setWidth64_toNat] at h1

private theorem sc_cleanup_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F_cur : List (List Nat)} {hp init_lits : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {nql ncntd : BitVec 32} {mc : Mem 64}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorScanArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hmv_b30 : h.max_vars.toNat < 2 ^ 30) (har_b30 : h.arena_cap.toNat < 2 ^ 30)
    (hQ : ∀ (ncntd : BitVec 32) (ar' ws' ws1' ws2' : List (BitVec 32))
      (ant_sz' : BitVec 64) (m' : Mem 64),
      let h' := h.set_ant_sz ant_sz'
      let vs' := (((vs.set .arena ar').set .wsort ws').set .work_stk1 ws1').set .work_stk2 ws2'
      ArrLensOk h' factorScanArrs vs' →
      (∀ i < h.arena_cap.toNat, ar'[i]? = vs.arena[i]? ∨
        (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
          ar'[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) →
      ncntd.toNat ≤ 2 * h.max_vars.toNat →
      (∀ j < ncntd.toNat, (ws1'[j]?.getD 0#32).toNat ≤ init_lits.toNat ∧
        (ws1'[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorScanArrs vs' ⋆ R) m' → Q (ncntd, ()) m')
    (hcInv : CleanInv hp init_lits h vs R nql ncntd mc) :
    wp Γ Q X (
      .group (sig := [[]]) (fun _ => .cons (fun _ => .ret (.var ncntd, ())) .nil) fun Js =>
      .let_ (Op.mk (.zext 32 64) (.var nql, ())) fun p18 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 768#64, ())) fun p19 =>
      .load i64 (.var p19.fst) fun ld =>
      .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p18.fst, .var ld, ())) fun p20 =>
      .jnz (.var p20.fst)
        (.group (sig := [[i32]]) (fun Js1 => .cons (fun p =>
           .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.fst, .var nql, ())) fun p21 =>
           .jnz (.var p21.fst)
             (.let_ (Op.mk (.zext 32 64) (.var p.fst, ())) fun p22 =>
              .let_ (Op.mk (.mul i64) (.var p22.fst, .imm 4#64, ())) fun p23 =>
              .let_ (Op.mk (.add i64) (.var h.work_stk2, .var p23.fst, ())) fun p24 =>
              .load i32 (.var p24.fst) fun ld1 =>
              .let_ (Op.mk (.zext 32 64) (.var ld1, ())) fun p25 =>
              .let_ (Op.mk (.mul i64) (.var p25.fst, .imm 4#64, ())) fun p26 =>
              .let_ (Op.mk (.add i64) (.var h.arena, .var p26.fst, ())) fun p27 =>
              .let_ (Op.mk (.zext 32 64) (.var p.fst, ())) fun p28 =>
              .let_ (Op.mk (.mul i64) (.var p28.fst, .imm 4#64, ())) fun p29 =>
              .let_ (Op.mk (.add i64) (.var h.work_stk2, .var p29.fst, ())) fun p30 =>
              .load i32 (.var p30.fst) fun ld2 =>
              .let_ (Op.mk (.zext 32 64) (.var ld2, ())) fun p31 =>
              .let_ (Op.mk (.mul i64) (.var p31.fst, .imm 4#64, ())) fun p32 =>
              .let_ (Op.mk (.add i64) (.var h.arena, .var p32.fst, ())) fun p33 =>
              .load i32 (.var p33.fst) fun ld3 =>
              .let_ (Op.mk (.not i32) (.imm 33554432#32, ())) fun p34 =>
              .let_ (Op.mk (.and i32) (.var ld3, .var p34.fst, ())) fun p35 =>
              .store (.var p35.fst) (.var p27.fst)
                (.let_ (Op.mk (.add i32) (.var p.fst, .imm 1#32, ())) fun p36 =>
                 .jump Js1.fst (.var p36.fst, ())))
             (.jump Js.fst ())) .nil) fun Js2 =>
         .jump Js2.fst (.imm 0#32, ()))
        (.group (sig := [[i64]]) (fun _ => .cons (fun _ => .jump Js.fst ()) .nil) fun JsB =>
         .group (sig := [[i64]]) (fun JsL => .cons (fun p21 =>
           .let_ (Op.mk (.add i64) (.var hp, .imm 48#64, ())) fun p22 =>
           .load i64 (.var p22.fst) fun ld =>
           .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p21.fst, .var ld, ())) fun p23 =>
           .jnz (.var p23.fst)
             (.let_ (Op.mk (.mul i64) (.var p21.fst, .imm 4#64, ())) fun p24 =>
              .let_ (Op.mk (.add i64) (.var h.arena, .var p24.fst, ())) fun p25 =>
              .let_ (Op.mk (.mul i64) (.var p21.fst, .imm 4#64, ())) fun p26 =>
              .let_ (Op.mk (.add i64) (.var h.arena, .var p26.fst, ())) fun p27 =>
              .load i32 (.var p27.fst) fun ld1 =>
              .let_ (Op.mk (.not i32) (.imm 33554432#32, ())) fun p28 =>
              .let_ (Op.mk (.and i32) (.var ld1, .var p28.fst, ())) fun p29 =>
              .store (.var p29.fst) (.var p25.fst)
                (.let_ (Op.mk (.trunc 64 32) (.var p21.fst, ())) fun p30 =>
                 .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                   (.var hp, .var p30.fst, ()) fun p31 =>
                 .let_ (Op.mk (.zext 32 64) (.var p31.fst, ())) fun p32 =>
                 .let_ (Op.mk (.cmp .ule i64 .bool rfl)
                   (.var p32.fst, .var p21.fst, ())) fun p33 =>
                 .jnz (.var p33.fst) (.jump JsB.fst (.var p21.fst, ()))
                   (.jump JsL.fst (.var p32.fst, ()))))
             (.jump JsB.fst (.var p21.fst, ()))) .nil) fun JsL =>
         .jump JsL.fst (.imm 0#64, ()))) mc := by
  obtain ⟨ant', ar, ws, ws1, ws2, har, hcands, hws_l, hmc⟩ := hcInv
  let Post : Mem 64 → Prop := fun m' => ∃ ar_f, ar_f.length = h.arena_cap.toNat ∧
    (∀ i < h.arena_cap.toNat, ar_f[i]? = vs.arena[i]? ∨
      (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        ar_f[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32))) ∧
    SMem hp ant' h vs vs.lit_mark ar_f ws ws1 ws2 R m'
  refine wp_join0 Post (fun _ m' hm' => by
    obtain ⟨ar_f, h1, h2, h3⟩ := hm'
    exact hQ ncntd ar_f ws ws1 ws2 ant' m'
      (scan_arrLensOk_set_ar hlen h1 hws_l hcands.2.1 har.2.1)
      h2 hcands.1 hcands.2.2 (sMem_to_arrSet h3)) fun _ hJret =>
    ⟨_, sMem_load_hdr (by decide) (FullHdr.slice_max_vars (h.set_ant_sz ant')) hmc,
      fun hle_b => ?_, fun _ => ?_⟩
  · have hnql_le : nql.toNat ≤ h.max_vars.toNat := sc_bv32_zext64_le hle_b
    refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) Prod.fst
      (fun st => nql.toNat - st.1.toNat)
      (fun st m' => st.1.toNat ≤ nql.toNat ∧ ScanArBvaqInv h vs st.1.toNat nql.toNat ws2 st.2 ∧
        SMem hp ant' h vs vs.lit_mark st.2 ws ws1 ws2 R m')
      (fun _ hJ => hJ (0#32, ar) mc ⟨Nat.zero_le _, har.2.2.2.1 hnql_le, hmc⟩)
      fun _ st m' hInv ih => ⟨fun hc => ?_, fun hc => ?_⟩
    · have hci_lt : st.1.toNat < nql.toNat := of_decide_eq_true hc
      obtain ⟨hci_ql, hw_lt, hci1, hnxt⟩ :=
        sc_trail_clear_aux har_len har.2.1 hmv_b30 hnql_le hInv.2.1 hci_lt
      refine ⟨_, sMem_load_ws2 (sc_addr_u32 h.work_stk2 st.1) hci_ql hInv.2.2,
        _, sMem_load_ws2 (sc_addr_u32 h.work_stk2 st.1) hci_ql hInv.2.2,
        _, sMem_load_ar (sc_addr_u32 h.arena _) hw_lt hInv.2.2, ?_⟩
      have hst := sMem_store_ar (sc_addr_u32 h.arena _) hw_lt hInv.2.2
        ((st.2[(ws2[st.1.toNat]'hci_ql).toNat]'hw_lt) &&& ~~~0x02000000#32)
      exact ⟨hst.1, ih (st.1 + 1#32, _) _ (hci1 ▸ sc_sub_lt_succ hci_lt)
        ⟨hci1 ▸ Nat.succ_le_of_lt hci_lt, hnxt, hst.2⟩⟩
    · have hci_eq : st.1.toNat = nql.toNat :=
        Nat.le_antisymm hInv.1 (Nat.le_of_not_lt (of_decide_eq_false hc))
      have har_d := hInv.2.1; rw [hci_eq] at har_d
      exact hJret m' ⟨vs.arena, har_len, fun _ _ => Or.inl rfl,
        scanArBvaqInv_done har_len har_d ▸ hInv.2.2⟩
  · refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64])
      (β := BitVec 64) (α := BitVec 64 × List (BitVec 32))
      (fun x => (x, ())) (fun _ m' => Post m')
      (fun st => (st.1, ())) (fun st => h.arena_len.toNat - st.1.toNat)
      (fun st m' => ScanBvaqSweepInv h vs st.1.toNat st.2 ∧
        SMem hp ant' h vs vs.lit_mark st.2 ws ws1 ws2 R m')
      (fun _ _ m' hPost => hJret m' hPost) (fun _ _ st m' hB hL hInv =>
        ⟨_, sMem_load_hdr (by decide) (FullHdr.slice_arena_len (h.set_ant_sz ant')) hInv.2,
          fun hc => ?_, fun hc => hB st.1 m' ⟨st.2, hInv.1.2.2.1,
            scanBvaqSweepInv_done hInv.1 (Nat.le_antisymm hInv.1.1
              (Nat.le_of_not_lt (of_decide_eq_false hc))), hInv.2⟩⟩)
      (fun _ _ _ hL => hL (0#64, ar) mc ⟨scanBvaqSweepInv_init ha har, hmc⟩)
    obtain ⟨hcp_ar, hok, hnot_le, hdec, hsw_nxt⟩ :=
      sc_sweep_step_aux hb ha har_b30 hInv.1 (of_decide_eq_true hc)
    refine ⟨_, sMem_load_ar (sc_addr_u64 h.arena st.1) hcp_ar hInv.2, ?_⟩
    have hst := sMem_store_ar (sc_addr_u64 h.arena st.1) hcp_ar hInv.2
      ((st.2[st.1.toNat]'hcp_ar) &&& ~~~0x02000000#32)
    exact ⟨hst.1, wp_call_of_spec _ _ (hNext (hp, st.1.setWidth 32, ()) _ _ _
      ⟨h.set_ant_sz ant', _, _, hok, sMem_to_arenaNext hst.2,
        fun hle => absurd hle hnot_le, fun _ => hL (_, _) _ hdec ⟨hsw_nxt, hst.2⟩⟩)⟩

private theorem sc_ant_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp init_lits : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {row_off cur_qn qi nql' ncntd' : BitVec 32} {tk' : BitVec 64} {m_e : Mem 64}
    {Jclean Jqi : Cont [i32, i32, i32, i64]}
    (hro_u32 : row_off.toNat + cur_qn.toNat < 2 ^ 32)
    (hqi_lt : qi.toNat < cur_qn.toNat)
    (haInv : CleanInv hp init_lits h vs R nql' ncntd' m_e)
    (hJclean : ∀ s m', CleanInv hp init_lits h vs R s.1 s.2.1 m' → Jclean s m')
    (ih_qi : ∀ s m', cur_qn.toNat - s.2.2.1.toNat < cur_qn.toNat - qi.toNat →
      s.2.2.1.toNat ≤ cur_qn.toNat ∧ CleanInv hp init_lits h vs R s.1 s.2.1 m' → Jqi s m') :
    wp Γ Q X (
      .group (sig := [[i64]]) (fun _ => .cons (fun p24 =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p25 =>
        .store (.var p24.fst) (.var p25.fst)
          (.let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p26 =>
           .load i64 (.var p26.fst) fun ld =>
           .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 0#64, ())) fun p27 =>
           .jnz (.var p27.fst)
             (.jump Jclean (.var nql', .var ncntd', .var qi, .imm 0#64, ()))
             (.let_ (Op.mk (.add i32) (.var qi, .imm 1#32, ())) fun p28 =>
              .jump Jqi (.var nql', .var ncntd', .var p28.fst, .imm 0#64, ())))) .nil) fun Js =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p24 =>
      .load i64 (.var p24.fst) fun ld =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld, .var tk', ())) fun p25 =>
      .jnz (.var p25.fst)
        (.let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p26 =>
         .load i64 (.var p26.fst) fun ld1 =>
         .let_ (Op.mk (.sub i64) (.var ld1, .var tk', ())) fun p27 =>
         .jump Js.fst (.var p27.fst, ()))
        (.jump Js.fst (.imm 0#64, ()))) m_e := by
  obtain ⟨ant1, ar1, ws_1, ws1_1, ws2_1, har1, hc1, hws1, hm_e⟩ := haInv
  have hqi1 : (qi + 1#32).toNat = qi.toNat + 1 :=
    Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_of_lt hqi_lt) row_off.toNat) hro_u32))
  refine wp_join_state1 (t := i64) (α := BitVec 64) id
    (fun _ m1 => SMem hp ant1 h vs vs.lit_mark ar1 ws_1 ws1_1 ws2_1 R m1) ?_ ?_
  · intro _ ant2 m1 hm1
    have hst := sMem_store_ant ant2 hm1
    refine ⟨hst.1, _,
      sMem_load_hdr (by decide) (FullHdr.slice_ant_sz (h.set_ant_sz ant2)) hst.2,
      fun _ => hJclean (nql', ncntd', qi, 0#64, ()) _
        ⟨ant2, ar1, ws_1, ws1_1, ws2_1, har1, hc1, hws1, hst.2⟩,
      fun _ => ih_qi (nql', ncntd', qi + 1#32, 0#64, ()) _
        (hqi1 ▸ sc_sub_lt_succ hqi_lt)
        ⟨hqi1 ▸ Nat.succ_le_of_lt hqi_lt, ant2, ar1, ws_1, ws1_1, ws2_1,
          har1, hc1, hws1, hst.2⟩⟩
  · intro _ hJ
    refine ⟨_, sMem_load_hdr (by decide) (FullHdr.slice_ant_sz (h.set_ant_sz ant1)) hm_e,
      fun _ => ⟨_, sMem_load_hdr (by decide) (FullHdr.slice_ant_sz (h.set_ant_sz ant1)) hm_e,
        hJ _ m_e hm_e⟩,
      fun _ => hJ 0#64 m_e hm_e⟩

/-! ## 3. Main WP Proof (`kissat_factor_scan_candidates_wp`) -/

public theorem kissat_factor_scan_candidates_wp {Γ : Env}
    (hClines : Γ.Has "kissat_factor_clause_lines" factorClauseLinesSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, factorScanCandidatesSpec a m Q X →
      Func.wp Γ kissat_factor_scan_candidates_body a m Q X := by
  rintro ⟨hp, row_off, cur_qn, init_lits, ⟨⟩⟩ m0 Q X ⟨F_cur, h, vs, R, hPre⟩
  have hb := hPre.1; have hlen := hPre.2.1; have ha := hPre.2.2.1; have hw := hPre.2.2.2.1
  let p6 := hPre.2.2.2.2.2.2
  have hlm0 := p6.1; have hsc_bd := p6.2.1; have hsc_ok := p6.2.2.1
  have hm0 := sMem_of_arrSet p6.2.2.2.1; have hQ := p6.2.2.2.2
  clear hPre p6
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwsk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hws_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  have hws1_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmv_b30 := sc_lt30_of_dimacs hb.max_vars_lt
  have har_b30 := sc_lt30_of_dimacs hb.arena_cap_lt
  have hsc_b30 := sc_lt30_of_dimacs hb.scratch_cap_lt; have hwc_b30 := sc_lt30_of_dimacs hb.wcap_lt
  have hro_u32 : row_off.toNat + cur_qn.toNat < 2 ^ 32 :=
    sc_lt32_of_lt30 (Nat.lt_of_le_of_lt hsc_bd hsc_b30)
  have hhlm2 : ∀ l < 2 * h.max_vars.toNat, (vs.lit_mark[l]?.getD 0#8 &&& 2#8) = 0#8 :=
    fun l hl => sc_bv8_bit2_of_fe (hlm0 l hl)
  refine sc_prologue hClines hm0 fun tk0 =>
    wp_join_group (fun s m' => CleanInv hp init_lits h vs R s.1 s.2.1 m')
      (fun _ cs mc hcInv => sc_cleanup_wp hNext hb hlen ha har_len hmv_b30 har_b30 hQ hcInv) ?_
  -- Outer `qi` loop
  intro _ hJclean
  clear hlen hQ har_b30
  refine wp_while_state (ts := [i32, i32, i32, i64]) (fun s : Tup Val [i32, i32, i32, i64] => s)
    (fun s => cur_qn.toNat - s.2.2.1.toNat)
    (fun s m' => s.2.2.1.toNat ≤ cur_qn.toNat ∧ CleanInv hp init_lits h vs R s.1 s.2.1 m') ?_ ?_
  · intro _ hJqi
    exact hJqi (0#32, 0#32, 0#32, tk0, ()) m0 ⟨Nat.zero_le _, h.ant_sz, vs.arena, vs.wsort,
      vs.work_stk1, vs.work_stk2, scanArState_init har_len hws2_len,
      scanCandsOk_init hws1_len, hws_len, hm0⟩
  · intro _ ost m_qi hoInv ih_qi
    let nql := ost.1; let ncntd := ost.2.1; let qi := ost.2.2.1; let tk := ost.2.2.2.1
    obtain ⟨ant', ar, ws, ws1, ws2, har, hcands, hws_l, hm_qi⟩ := hoInv.2
    refine sc_outer_step (fun s : Tup Val [i32, i32, i64] => s)
      (fun s m' => CleanInv hp init_lits h vs R s.1 s.2.1 m')
      (hsb_len.symm ▸ hsc_bd) hro_u32 hm_qi
      (hJclean ost m_qi ⟨ant', ar, ws, ws1, ws2, har, hcands, hws_l, hm_qi⟩)
      (fun hqi_lt _ _ haInv => sc_ant_tail_wp hro_u32 hqi_lt haInv hJclean ih_qi) ?_ ?_
    · -- Binary branch
      intro hqi_lt qw hqw_def _ hJend hbin_ne
      have hqw_ok := hsc_ok qi.toNat hqi_lt
      rw [← sc_getElem_getD 0#32 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _)
        (hsb_len.symm ▸ hsc_bd)), ← hqw_def] at hqw_ok
      have hq_cv : (qw &&& 2147483647#32).toNat < 2 * h.cur_vars.toNat :=
        scan_entry_bin hqw_ok hbin_ne
      let q := qw &&& 2147483647#32
      have hq_bd := hw.layout.bounds q.toNat hq_cv
      have hqs := sc_wv_setup hb hwv_len hwc_b30 hq_cv hq_bd
      have hq_wv := sc_wv_end_toNat hqs.2.1 hqs.2.2.1 hqs.2.2.2
      refine sc_bin_head hClines hqs.2.1 hqs.2.2.1 (hrp_len.symm ▸ hqs.1) hm_qi
        fun qoff qend tk' hqoff_def hqend_def => ?_
      have hqoff_nat : qoff.toNat = watchOff vs.watch_vec q.toNat := hqoff_def ▸ hq_wv.1
      have hqend_nat : qend.toNat = watchOff vs.watch_vec q.toNat +
          watchSize vs.watch_vec q.toNat := hqend_def ▸ hqoff_def ▸ hq_wv.2
      refine wp_while_state (ts := [i32, i64])
        (α := BitVec 32 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
        (fun st => (st.1, st.2.1, ())) (fun st => qend.toNat - st.2.1.toNat)
        (fun st m1 => ScanWsInv F_cur h vs q.toNat qend st.2.1 ∧
          ScanCandsOk h init_lits st.1.toNat st.2.2.2 ∧
          st.2.2.1.length = 2 * h.max_vars.toNat ∧
          SMem hp ant' h vs vs.lit_mark ar st.2.2.1 st.2.2.2 ws2 R m1) ?_ ?_
      · intro _ hJ
        exact hJ (ncntd, qoff, ws, ws1) m_qi
          ⟨sc_ws_init hqoff_nat hqend_nat (hw.slices q.toNat hq_cv), hcands, hws_l, hm_qi⟩
      · intro _ st m1 hInv ih
        let nc := st.1; let qp := st.2.1; let ws_c := st.2.2.1; let ws1_c := st.2.2.2
        have hlo := hInv.1.1; have hslice := hInv.1.2.2
        have hc_c := hInv.2.1; have hws_c := hInv.2.2.1; have hm1 := hInv.2.2.2
        refine ⟨fun hc => ?_,
          fun _ => hJend (nql, nc, tk', ()) m1
            ⟨ant', ar, ws_c, ws1_c, ws2, har, hc_c, hws_c, hm1⟩⟩
        have hqp_lt : qp.toNat < qend.toNat := of_decide_eq_true hc
        have hqps := sc_qp_step hwsk_len hb.wlen_le hwc_b30 hq_bd hqend_nat hqp_lt
        have hstep := scan_bin_slice_step hslice hqp_lt hqps.1
        have hwsn := sc_ws_step hlo hqp_lt hqps.2 hstep.1
        refine ⟨_, sMem_load_wstk hqps.1 hm1, ?_⟩
        refine wp_join_state1 (t := i32)
          (α := BitVec 32 × List (BitVec 32) × List (BitVec 32)) Prod.fst
          (fun s m2 => ScanCandsOk h init_lits s.1.toNat s.2.2 ∧
            s.2.1.length = 2 * h.max_vars.toNat ∧
            SMem hp ant' h vs vs.lit_mark ar s.2.1 s.2.2 ws2 R m2) ?_ ?_
        · intro _ s m2 hs
          exact ih (s.1, qp + 1#64, s.2.1, s.2.2) m2 hwsn.1 ⟨hwsn.2, hs.1, hs.2.1, hs.2.2⟩
        · intro _ hJnext
          refine ⟨fun hbw_b => ?_, fun _ => hJnext (nc, ws_c, ws1_c) m1 ⟨hc_c, hws_c, hm1⟩⟩
          have hother_cv : ((vs.watch_stk[qp.toNat]'hqps.1) &&& 0x7FFFFFFF#32).toNat <
              2 * h.cur_vars.toNat := (hstep.2 (bne_iff_ne.mp hbw_b)).2
          have hother_mv : ((vs.watch_stk[qp.toNat]'hqps.1) &&& 0x7FFFFFFF#32).toNat <
              2 * h.max_vars.toNat :=
            Nat.lt_of_lt_of_le hother_cv (Nat.mul_le_mul_left 2 hb.cur_vars_le)
          refine wp_join_state1 (t := i32)
            (α := BitVec 32 × List (BitVec 32) × List (BitVec 32)) Prod.fst
            (fun s m2 => ScanCandsOk h init_lits s.1.toNat s.2.2 ∧
              s.2.1.length = 2 * h.max_vars.toNat ∧
              SMem hp ant' h vs vs.lit_mark ar s.2.1 s.2.2 ws2 R m2)
            (fun _ s m2 hs => hJnext s m2 hs) fun _ hJsin => ?_
          refine ⟨fun hule_b => ?_, fun _ => hJsin (nc, ws_c, ws1_c) m1 ⟨hc_c, hws_c, hm1⟩⟩
          have hule := sc_bv32_zext64_le hule_b
          refine ⟨_, sMem_load_lm (hlm_len.symm ▸ hother_mv) hm1,
            sc_jnz_lm_bit0_eq (fun _ => ⟨_, sMem_load_fl (hfl_len.symm ▸ scan_bv32_shr1_lt
              hother_mv) hm1, sc_jnz_and1_ne (sc_cand_push hmv_b30 hb.cur_vars_le hws_c hc_c
                hother_cv hule hm1 (fun nc' ws' ws1' m2 hc' hws' hm2 =>
                  hJsin (nc', ws', ws1') m2 ⟨hc', hws', hm2⟩))
                (hJsin (nc, ws_c, ws1_c) m1 ⟨hc_c, hws_c, hm1⟩)⟩)
              (fun _ => hJsin (nc, ws_c, ws1_c) m1 ⟨hc_c, hws_c, hm1⟩)⟩
    · -- Large branch
      intro hqi_lt qw hqw_def _ hJend hbin_z
      have hqw_ok := hsc_ok qi.toNat hqi_lt
      rw [← sc_getElem_getD 0#32 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _)
        (hsb_len.symm ▸ hsc_bd)), ← hqw_def] at hqw_ok
      have ⟨hqw_ref, hqw_ng⟩ := scan_entry_occ hqw_ok hbin_z
      have hwf := ha.refs_wf qw.toNat hqw_ref
      have har_ce := scanArState_clause_eq ha hb.arena_len_le har hqw_ref
      have hqw2_ar : qw.toNat + 2 < ar.length :=
        har.1.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
          (Nat.le_trans hwf.1 hb.arena_len_le)
      let csz := ar[qw.toNat + 2]'hqw2_ar
      have hcsz_eq : csz.toNat = arenaClauseSize vs.arena qw.toNat := by
        dsimp only [csz]; rw [sc_getElem_getD 0#32 hqw2_ar, har_ce.1]; rfl
      have hclr2_base : ∀ t < csz.toNat, ar[qw.toNat + 3 + t]? = vs.arena[qw.toNat + 3 + t]? :=
        fun t ht => har_ce.2 t (hcsz_eq ▸ ht)
      clear hqw_ok hwf hqi_lt hqw_def hbin_z hJclean ih_qi
      refine sc_large_shell
        (βM := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
        (αM := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
        (αC := Tup Val [i32, i32, i64, i32])
        (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2.1, ()))
        (fun b m1 => b.2.2.2.1.toNat ≤ csz.toNat ∧
          LmBit2Inv h ar vs.lit_mark qw.toNat 0 b.2.2.2.1.toNat b.2.2.2.2 ∧
          (b.2.2.1 = 1#32 → b.2.2.2.1.toNat = csz.toNat) ∧
          (b.1 ≠ 0xFFFFFFFF#32 → b.1.toNat < 2 * h.cur_vars.toNat) ∧
          SMem hp ant' h vs b.2.2.2.2 ar ws ws1 ws2 R m1)
        (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
        (fun s => csz.toNat - s.2.2.2.1.toNat)
        (fun s m1 => s.2.2.2.1.toNat ≤ csz.toNat ∧ s.2.2.1.toNat ≤ 1 ∧
          (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h.cur_vars.toNat) ∧
          LmBit2Inv h ar vs.lit_mark qw.toNat 0 s.2.2.2.1.toNat s.2.2.2.2 ∧
          SMem hp ant' h vs s.2.2.2.2 ar ws ws1 ws2 R m1)
        (fun s => s)
        (fun b s m2 => Clr2Inv hp ant' init_lits h vs R qw csz b.2.2.2.2 s.1 s.2.1 m2)
        hqw2_ar rfl hm_qi ?_ ?_ ?_ ?_ ?_
      · exact ⟨(0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, vs.lit_mark), rfl,
          Nat.zero_le _, Nat.zero_le _, fun hne => absurd rfl hne,
          lmBit2Inv_init hlm_len hhlm2, hm_qi⟩
      · -- Mark loop
        intro _ _ mst m1 hB hL hmInv
        let ml := mst.1; let md := mst.2.1; let fc := mst.2.2.1
        let k := mst.2.2.2.1; let lm := mst.2.2.2.2
        have hk_le := hmInv.1; have hfc_le := hmInv.2.1
        have hml_lt := hmInv.2.2.1; have hlm := hmInv.2.2.2.1; have hm1 := hmInv.2.2.2.2
        refine ⟨fun hc => ?_, fun hc => hB (ml, md, fc, k, lm) m1
          ⟨hk_le, hlm, fun _ => Nat.le_antisymm hk_le (Nat.le_of_not_lt (of_decide_eq_false hc)),
            hml_lt, hm1⟩⟩
        have hk_lt : k.toNat < csz.toNat := of_decide_eq_true hc
        obtain ⟨hk_ar, hl_cv, hl_mv, hk1⟩ :=
          sc_clause_lit_bounds hb har_len ha har.1 hqw_ref hqw_ng hcsz_eq har_ce.2 hk_lt
        refine ⟨_, sMem_load_ar (sc_addr_u32_add3 h.arena qw k) hk_ar hm1, ?_⟩
        let l := ar[qw.toNat + 3 + k.toNat]'hk_ar
        refine wp_join_state (ts := [i32, i32, i32])
          (α := BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8))
          (fun s => (s.1, s.2.1, s.2.2.1, ()))
          (fun s m2 => s.2.2.1.toNat ≤ 1 ∧
            (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h.cur_vars.toNat) ∧
            LmBit2Inv h ar vs.lit_mark qw.toNat 0 (k.toNat + 1) s.2.2.2 ∧
            SMem hp ant' h vs s.2.2.2 ar ws ws1 ws2 R m2) ?_ ?_
        · intro _ s' m2 hs'
          exact hL (s'.1, s'.2.1, s'.2.2.1, k + 1#32, s'.2.2.2) m2 (hk1 ▸ sc_sub_lt_succ hk_lt)
            ⟨hk1 ▸ Nat.succ_le_of_lt hk_lt, hs'.1, hs'.2.1, hk1 ▸ hs'.2.2.1, hs'.2.2.2⟩
        · intro _ hJinc
          have hma := sc_mark_step_aux hlm hk_ar hl_mv
          refine ⟨_, sMem_load_lm (hlm.1.symm ▸ hl_mv) hm1,
            sc_jnz_lm_bit0_ne (fun hb0_ne => ⟨fun hgt => hB (ml, md, fc + 1#32, k, lm) m1
                ⟨Nat.le_of_lt hk_lt, hlm, fun h1 => absurd (congrArg BitVec.toNat h1)
                  (Nat.ne_of_gt (of_decide_eq_true hgt)), hml_lt, hm1⟩,
              fun hle => hJinc (ml, md, fc + 1#32, lm) m1
                ⟨Nat.le_of_not_lt (of_decide_eq_false hle), hml_lt, hma.1 hb0_ne, hm1⟩⟩)
            (fun hb0_eq => ?_)⟩
          refine ⟨_, sMem_load_lm (hlm.1.symm ▸ hl_mv) hm1, ?_⟩
          have hst := sMem_store_lm_or2 (hlm.1.symm ▸ hl_mv) hm1
          refine ⟨hst.1, _, sMem_load_rp (hrp_len.symm ▸ hl_mv) hst.2,
            wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
              (fun s => (s.1, s.2, ()))
              (fun s m2 => (s.1 ≠ 0xFFFFFFFF#32 → s.1.toNat < 2 * h.cur_vars.toNat) ∧
                SMem hp ant' h vs (lm.set l.toNat ((lm[l.toNat]'(hlm.1.symm ▸ hl_mv)) ||| 2#8))
                  ar ws ws1 ws2 R m2)
              (fun _ sm m2 hsm =>
                hJinc (sm.1, sm.2, fc, _) m2 ⟨hfc_le, hsm.1, hma.2 hb0_eq, hsm.2⟩)
              fun _ hJm => ⟨fun _ => hJm (l, _) _ ⟨fun _ => hl_cv, hst.2⟩,
                fun _ => ⟨fun _ => hJm (l, _) _ ⟨fun _ => hl_cv, hst.2⟩,
                  fun _ => hJm (ml, md) _ ⟨hml_lt, hst.2⟩⟩⟩⟩
      · -- Clear lm bit 2 loop
        intro bst _ _ stc m2 hstc
        let lm := bst.2.2.2.2
        obtain ⟨ar1, ws_1, ws1_1, ws2_1, hlmc, har1, hc1, hws1, hm2⟩ := hstc
        have har1_ce := scanArState_clause_eq ha hb.arena_len_le har1 hqw_ref
        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 8)) Prod.fst
          (fun st => csz.toNat - st.1.toNat)
          (fun st mj => st.1.toNat ≤ csz.toNat ∧
            ScanLmBit2ClrInv h ar1 vs.lit_mark qw.toNat st.1.toNat csz.toNat st.2 ∧
            SMem hp ant' h vs st.2 ar1 ws_1 ws1_1 ws2_1 R mj) ?_ ?_
        · intro _ hJ; exact hJ (0#32, lm) m2 ⟨Nat.zero_le _, hlmc, hm2⟩
        · intro _ jst mj hjInv ih
          let j := jst.1; let lmj := jst.2
          have hj_le := hjInv.1; have hlmj := hjInv.2.1; have hmj := hjInv.2.2
          refine ⟨fun hc => ?_, fun hc => ?_⟩
          · have hj_lt : j.toNat < csz.toNat := of_decide_eq_true hc
            obtain ⟨hj_ar, _, hcj_mv, hj1⟩ :=
              sc_clause_lit_bounds hb har_len ha har1.1 hqw_ref hqw_ng hcsz_eq har1_ce.2 hj_lt
            refine ⟨_, sMem_load_ar (sc_addr_u32_add3 h.arena qw j) hj_ar hmj,
              _, sMem_load_lm (hlmj.1.symm ▸ hcj_mv) hmj, ?_⟩
            have hst := sMem_store_lm_clr2 (hlmj.1.symm ▸ hcj_mv) hmj
            refine ⟨hst.1, ih (j + 1#32, _) _ (hj1 ▸ sc_sub_lt_succ hj_lt)
              ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt, ?_, hst.2⟩⟩
            have hstep := scanLmBit2ClrInv_step hlmj hj_lt
              (by rw [← sc_getElem_getD 0#32 hj_ar]; exact hcj_mv)
            dsimp only at hstep
            rw [← sc_getElem_getD 0#32 hj_ar, ← sc_getElem_getD 0#8 (hlmj.1.symm ▸ hcj_mv)]
              at hstep
            rw [hj1]; exact hstep
          · have hj_eq : j.toNat = csz.toNat :=
              Nat.le_antisymm hj_le (Nat.le_of_not_lt (of_decide_eq_false hc))
            rw [hj_eq] at hlmj; rw [scanLmBit2ClrInv_done hlm_len hhlm2 hlmj] at hmj
            exact hJend (stc.1, stc.2.1, stc.2.2.1, ()) mj
              ⟨ant', ar1, ws_1, ws1_1, ws2_1, har1, hc1, hws1, hmj⟩
      · -- Skip post-mark
        intro bst _ hbst
        exact ⟨(nql, ncntd, tk + 1#64, bst.2.2.2.1, ()), rfl, ar, ws, ws1, ws2,
          scanLmBit2ClrInv_of_lmBit2Inv hbst.2.1 hbst.1 hclr2_base hclr2_base,
          har, hcands, hws_l, hbst.2.2.2.2⟩
      · -- Post-mark & MP loop
        intro bst m1 hbst _ hJclr2 _ hml_ne
        let ml := bst.1; let lm0 := bst.2.2.2.2
        have hml_cv := hbst.2.2.2.1 hml_ne
        have hml_bd := hw.layout.bounds ml.toNat hml_cv
        have hms := sc_wv_setup hb hwv_len hwc_b30 hml_cv hml_bd
        have hm_wv := sc_wv_end_toNat hms.2.1 hms.2.2.1 hms.2.2.2
        have hlm0_len : lm0.length = 2 * h.max_vars.toNat := hbst.2.1.1
        have hlm0_b4 := scan_lm_bit4_zero_of_bit2 hlm0 hbst.2.1
        refine sc_post_mark_head hClines hms.2.1 hms.2.2.1 hbst.2.2.2.2
          fun moff mend tk0 hmoff_def hmend_def => ?_
        have hmoff_nat : moff.toNat = watchOff vs.watch_vec ml.toNat := hmoff_def ▸ hm_wv.1
        have hmend_nat : mend.toNat = watchOff vs.watch_vec ml.toNat +
            watchSize vs.watch_vec ml.toNat := hmend_def ▸ hmoff_def ▸ hm_wv.2
        refine wp_while_state (ts := [i32, i32, i64, i64, i32])
          (fun s : Tup Val [i32, i32, i64, i64, i32] => s)
          (fun s => mend.toNat - s.2.2.2.1.toNat)
          (fun s mj => ScanWsInv F_cur h vs ml.toNat mend s.2.2.2.1 ∧
            MpFinInv hp ant' init_lits h vs R lm0 s.1 s.2.1 s.2.2.2.2.1 mj) ?_ ?_
        · intro _ hJ
          exact hJ (nql, ncntd, tk0, moff, 0#32, ()) m1
            ⟨sc_ws_init hmoff_nat hmend_nat (hw.slices ml.toNat hml_cv),
              ar, ws, ws1, ws2, lm0, har, hcands, hws_l,
              scanLmBit4Inv_init hlm0_len har.2.1, hbst.2.2.2.2⟩
        · intro Jmp s mj hInv ih_mp
          let nql_m := s.1; let ncntd_m := s.2.1; let tk_m := s.2.2.1
          let mp_m := s.2.2.2.1; let nnou_m := s.2.2.2.2.1
          have hlo := hInv.1.1; have hslice := hInv.1.2.2
          obtain ⟨ar_m, ws_m, ws1_m, ws2_m, lm_m, har_m, hcands_m, hws_m, hlm4_m, hm_m⟩ := hInv.2
          refine ⟨fun hc => ?_, fun _ => ?_⟩
          · have hmp_lt : mp_m.toNat < mend.toNat := of_decide_eq_true hc
            have hqps := sc_qp_step hwsk_len hb.wlen_le hwc_b30 hml_bd hmend_nat hmp_lt
            refine ⟨_, sMem_load_wstk hqps.1 hm_m, ?_⟩
            let dr := vs.watch_stk[mp_m.toNat]'hqps.1
            refine ⟨fun hbin_b => ?_, fun hbin0_b => ?_⟩
            · have hwn := sc_ws_step hlo hmp_lt hqps.2
                (scan_bin_slice_next hslice hmp_lt hqps.1 (bne_iff_ne.mp hbin_b))
              exact ih_mp (nql_m, ncntd_m, tk_m, mp_m + 1#64, nnou_m, ()) mj hwn.1
                ⟨hwn.2, ar_m, ws_m, ws1_m, ws2_m, lm_m, har_m, hcands_m, hws_m, hlm4_m, hm_m⟩
            · have ⟨hdr_ref, hs_nxt⟩ := scan_occ_slice_info hslice hmp_lt hqps.1
                (bne_eq_false_iff_eq.mp hbin0_b)
              have hwn := sc_ws_step hlo hmp_lt hqps.2 hs_nxt
              have hskip : ∀ tk', Jmp (nql_m, ncntd_m, tk', mp_m + 1#64, nnou_m, ()) mj :=
                fun tk' => ih_mp (nql_m, ncntd_m, tk', mp_m + 1#64, nnou_m, ()) mj hwn.1
                  ⟨hwn.2, ar_m, ws_m, ws1_m, ws2_m, lm_m, har_m, hcands_m, hws_m, hlm4_m, hm_m⟩
              refine ⟨fun _ => hskip tk_m, fun _ => ?_⟩
              obtain ⟨hdr_cap, hdr_ar, hdr_ar2, hgarb_f, hcsz_f⟩ :=
                sc_mp_hdr_aux hb har_len ha har_m hdr_ref
              refine ⟨_, sMem_load_ar (sc_addr_u32 h.arena dr) hdr_ar hm_m,
                fun _ => hskip (tk_m + 1#64), fun hand0_b => ?_⟩
              have ⟨hdr_ng, hdr_nbvaq⟩ := hgarb_f hand0_b
              refine ⟨_, sMem_load_ar (sc_addr_u32_add2 h.arena dr) hdr_ar2 hm_m,
                fun _ => hskip (tk_m + 1#64), fun hcsz_b => ?_⟩
              have har_d_ce := scanArState_clause_eq ha hb.arena_len_le har_m hdr_ref
              have hcsz_dr := hcsz_f hcsz_b
              refine wp_join_state_pure (ts := [i32, .bool, i32])
                (fun s : Tup Val [i32, .bool, i32] => s)
                (fun x => x.2.1 = true → x.1 ≠ 0xFFFFFFFF#32 →
                  x.1.toNat < 2 * h.cur_vars.toNat ∧
                  (lm_m[x.1.toNat]?.getD 0#8 &&& 5#8) = 0#8) ?_ ?_
              · intro _ x hx
                let cand := x.1
                refine wp_join_group
                  (fun u m' => MpFinInv hp ant' init_lits h vs R lm0 u.1 u.2.1 u.2.2.1 m')
                  (fun _ u m' hu => ih_mp (u.1, u.2.1, tk_m + 1#64, mp_m + 1#64, u.2.2.1, ()) m'
                    hwn.1 ⟨hwn.2, hu⟩) fun Jfin hJfin => ?_
                have hsk : Jfin (nql_m, ncntd_m, nnou_m, ()) mj :=
                  hJfin (nql_m, ncntd_m, nnou_m, ()) mj
                    ⟨ar_m, ws_m, ws1_m, ws2_m, lm_m, har_m, hcands_m, hws_m, hlm4_m, hm_m⟩
                refine ⟨fun hok => ⟨fun hne => ⟨fun hule_b => ?_, fun _ => hsk⟩, fun _ => hsk⟩,
                  fun _ => hsk⟩
                have ⟨hcand_cv, hcand_b5⟩ := hx hok (bne_iff_ne.mp hne)
                have hcand_mv : cand.toNat < 2 * h.max_vars.toNat :=
                  Nat.lt_of_lt_of_le hcand_cv (Nat.mul_le_mul_left 2 hb.cur_vars_le)
                have hule := sc_bv32_zext64_le hule_b
                refine ⟨_, sMem_load_fl (hfl_len.symm ▸ scan_bv32_shr1_lt hcand_mv) hm_m,
                  sc_jnz_and1_ne ?_ hsk⟩
                refine wp_join_state1 (t := i32)
                  (α := BitVec 32 × List (BitVec 32) × List (BitVec 8)) Prod.fst
                  (fun u m3 => ScanArState h vs nql_m.toNat u.2.1 ar_m ∧
                    ScanLmBit4Inv h lm0 u.2.1 0 u.1.toNat u.2.2 ∧
                    SMem hp ant' h vs u.2.2 ar_m ws_m ws1_m u.2.1 R m3) ?_ ?_
                · intro _ s1 m3 hs1
                  refine ⟨_, sMem_load_ar (sc_addr_u32 h.arena dr) hdr_ar hs1.2.2, ?_⟩
                  have hst_ar := sMem_store_ar (sc_addr_u32 h.arena dr) hdr_ar hs1.2.2
                    ((ar_m[dr.toNat]'hdr_ar) ||| 0x02000000#32)
                  have hbr := sc_mp_bvaq_branch_aux hmv_b30 hs1.1 hs1.2.1 hdr_ref hdr_cap
                    hdr_ar hdr_nbvaq
                  refine ⟨hst_ar.1, wp_join_state1 (t := i32)
                    (α := BitVec 32 × List (BitVec 32) × List (BitVec 32)) Prod.fst
                    (fun u m4 => ScanArState h vs u.1.toNat u.2.2 u.2.1 ∧
                      ScanLmBit4Inv h lm0 u.2.2 0 s1.1.toNat s1.2.2 ∧
                      SMem hp ant' h vs s1.2.2 u.2.1 ws_m ws1_m u.2.2 R m4)
                    (fun _ s2 m4 hs2 => sc_cand_push hmv_b30 hb.cur_vars_le hws_m hcands_m
                      hcand_cv hule hs2.2.2 (fun nc' ws' ws1' m5 hc' hws' hm5 =>
                        hJfin (s2.1, nc', s1.1, ()) m5
                          ⟨s2.2.1, ws', ws1', s2.2.2, s1.2.2, hs2.1, hc', hws', hs2.2.1, hm5⟩))
                    fun _ hJnq => ⟨fun hlt_b => ?_, fun hge_b => hJnq
                      ((h.max_vars + 1#64).setWidth 32, _, s1.2.1) _
                      ⟨hbr.2 hge_b, hs1.2.1, hst_ar.2⟩⟩⟩
                  obtain ⟨hnq_ws2, har_n, hlm_n⟩ := hbr.1 hlt_b
                  have hst2 := sMem_store_ws2 (sc_addr_u32 h.work_stk2 nql_m) hnq_ws2 hst_ar.2 dr
                  exact ⟨hst2.1, hJnq (nql_m + 1#32, _, s1.2.1.set nql_m.toNat dr) _
                    ⟨har_n, hlm_n, hst2.2⟩⟩
                · intro _ hJnn
                  refine ⟨fun hlt_b => ?_,
                    fun _ => hJnn (nnou_m, ws2_m, lm_m) mj ⟨har_m, hlm4_m, hm_m⟩⟩
                  obtain ⟨hcand_lm, hidx_lt, hadd_fit, har_n, hlm_n⟩ :=
                    sc_mp_nnou_aux hmv_b30 har_m hlm4_m hcand_mv hcand_b5 hlt_b
                  refine ⟨_, sMem_load_lm hcand_lm hm_m, ?_⟩
                  have hst_lm := sMem_store_lm_or4 hcand_lm hm_m
                  have hst_w2 := sMem_store_ws2
                    (sc_addr_u64_add_u32 h.work_stk2 h.max_vars nnou_m hadd_fit)
                    hidx_lt hst_lm.2 cand
                  exact ⟨hst_lm.1, hst_w2.1,
                    hJnn (nnou_m + 1#32, _, _) _ ⟨har_n, hlm_n, hst_w2.2⟩⟩
              · intro _ hJdj
                refine wp_while_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
                  (fun st => (st.1, st.2, ())) (fun st => csz.toNat - st.2.toNat)
                  (fun st => st.2.toNat ≤ csz.toNat ∧
                    (st.1 ≠ 0xFFFFFFFF#32 → st.1.toNat < 2 * h.cur_vars.toNat ∧
                      (lm_m[st.1.toNat]?.getD 0#8 &&& 5#8) = 0#8))
                  (fun _ hJ => hJ (0xFFFFFFFF#32, 0#32)
                    ⟨Nat.zero_le _, fun hne => absurd rfl hne⟩)
                  fun _ st hdjInv ih_dj => ⟨fun hdj_b => ?_,
                    fun _ => hJdj (st.1, true, st.2, ()) (fun _ => hdjInv.2)⟩
                have hdj_lt : st.2.toNat < csz.toNat := of_decide_eq_true hdj_b
                obtain ⟨hdj_ar, hdl_cv, hdl_mv, hdj1⟩ := sc_clause_lit_bounds hb har_len ha
                  har_m.1 hdr_ref hdr_ng hcsz_dr har_d_ce.2 hdj_lt
                refine ⟨_, sMem_load_ar (sc_addr_u32_add3 h.arena dr st.2) hdj_ar hm_m,
                  _, sMem_load_lm (hlm4_m.1.symm ▸ hdl_mv) hm_m,
                  wp_join_state_pure (ts := [i32, .bool]) (α := BitVec 32 × Bool)
                    (fun u => (u.1, u.2, ()))
                    (fun u => u.1 ≠ 0xFFFFFFFF#32 → u.1.toNat < 2 * h.cur_vars.toNat ∧
                      (lm_m[u.1.toNat]?.getD 0#8 &&& 5#8) = 0#8)
                    (fun _ u hu => ih_dj (u.1, st.2 + 1#32) (hdj1 ▸ sc_sub_lt_succ hdj_lt)
                      ⟨hdj1 ▸ Nat.succ_le_of_lt hdj_lt, hu⟩)
                    fun _ hJnext => sc_jnz_lm_bit2_eq
                      (fun _ => sc_jnz_lm_bit5_ne
                        (fun _ => hJdj (st.1, false, st.2, ()) (fun hf => Bool.noConfusion hf))
                        fun hb5 => ⟨fun _ =>
                            hJdj (st.1, false, st.2, ()) (fun hf => Bool.noConfusion hf),
                          fun _ => hJnext (_, true) (fun _ => ⟨hdl_cv, by
                            rw [← sc_getElem_getD 0#8 (hlm4_m.1.symm ▸ hdl_mv)]; exact hb5⟩)⟩)
                      fun _ => hJnext (st.1, true) hdjInv.2⟩
          · refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 8)) Prod.fst
              (fun st => nnou_m.toNat - st.1.toNat)
              (fun st m2 => st.1.toNat ≤ nnou_m.toNat ∧
                ScanLmBit4Inv h lm0 ws2_m st.1.toNat nnou_m.toNat st.2 ∧
                SMem hp ant' h vs st.2 ar_m ws_m ws1_m ws2_m R m2)
              (fun _ hJ => hJ (0#32, lm_m) mj ⟨Nat.zero_le _, hlm4_m, hm_m⟩)
              fun _ jst m2 hjInv ih_c4 => ⟨fun hc4 => ?_, fun hc4 => ?_⟩
            · have hj_lt : jst.1.toNat < nnou_m.toNat := of_decide_eq_true hc4
              obtain ⟨hidx_lt, hcl_lt, hadd_fit, hj1, hlm_n⟩ :=
                sc_clr4_step_aux hmv_b30 hlm0_len hlm0_b4 hlm4_m.2.1
                  hlm4_m.2.2.2.1 hjInv.2.1 hj_lt
              refine ⟨_, sMem_load_ws2 (sc_addr_u64_add_u32 h.work_stk2 h.max_vars jst.1 hadd_fit)
                  hidx_lt hjInv.2.2, _, sMem_load_lm hcl_lt hjInv.2.2, ?_⟩
              have hst := sMem_store_lm_clr4 hcl_lt hjInv.2.2
              exact ⟨hst.1, ih_c4 (jst.1 + 1#32, _) _ (hj1 ▸ sc_sub_lt_succ hj_lt)
                ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt, hlm_n, hst.2⟩⟩
            · have hj_eq : jst.1.toNat = nnou_m.toNat :=
                Nat.le_antisymm hjInv.1 (Nat.le_of_not_lt (of_decide_eq_false hc4))
              have hlm_d := hjInv.2.1; rw [hj_eq] at hlm_d
              have har_m_ce := scanArState_clause_eq ha hb.arena_len_le har_m hqw_ref
              have hlm_eq : jst.2 = bst.2.2.2.2 := scanLmBit4Inv_done hlm0_len hlm_d
              exact hJclr2 (nql_m, ncntd_m, tk_m, jst.1, ()) m2
                ⟨ar_m, ws_m, ws1_m, ws2_m, scanLmBit2ClrInv_of_lmBit2Inv hbst.2.1 hbst.1
                  hclr2_base (fun t ht => har_m_ce.2 t (hcsz_eq ▸ ht)),
                  har_m, hcands_m, hws_m, hlm_eq ▸ hjInv.2.2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Factor
