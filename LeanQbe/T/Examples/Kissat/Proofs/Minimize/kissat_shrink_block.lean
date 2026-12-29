/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Minimize
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.ShrinkBlkHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.ShrinkBlkLoops
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_shrink_block` (`Proofs.Minimize.kissat_shrink_block`)

Proves `public theorem kissat_shrink_block_wp` against `Spec.Minimize.kissatShrinkBlockSpec` via
pure `FC.Head`, `ControlComb`, and `MemLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Src.Minimize

/-! ## 0. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem sb_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 b ▸ h)
private theorem sb_z64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem sb_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, sb_z64_toNat, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))])
private theorem sb_shr1 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem sb_sub {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem sb_add1_64 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]
private theorem sb_addk_32_64 (x : BitVec 32) (k : Nat) (hk : k < 2 ^ 32) :
    (x.setWidth 64 + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  rw [BitVec.toNat_add, sb_z64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add x.isLt hk) (by decide))]
private theorem sb_ar_add3_sz (r s : BitVec 32) :
    (r.setWidth 64 + 3#64 + s.setWidth 64).toNat = r.toNat + 3 + s.toNat := by
  have h1 := sb_addk_32_64 r 3 (by decide)
  rw [BitVec.toNat_add, h1, sb_z64_toNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add
      (Nat.add_lt_add_right r.isLt 3) s.isLt) (by decide))]
private theorem sb_addr4_64 (b : BitVec 64) {x : BitVec 64} {i : Nat} (hi : x.toNat = i) :
    b + x * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]; rfl
private theorem sb_addr1_32 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * i) := by
  subst hi; congr 1; rw [← sb_z64_eq]; exact congrArg (BitVec.ofNat 64) (Nat.one_mul _).symm
private theorem sb_and8_ne0 (a : BitVec 8) :
    ((a.setWidth 32 &&& (BitVec.setWidth 8 8#32).setWidth 32) !=
      (BitVec.setWidth 8 0#32).setWidth 32) = true ↔ (a &&& 8#8) ≠ 0#8 := by revert a; decide
private theorem sb_and8_eq0 (a : BitVec 8) :
    ((a.setWidth 32 &&& (BitVec.setWidth 8 8#32).setWidth 32) !=
      (BitVec.setWidth 8 0#32).setWidth 32) = false ↔ (a &&& 8#8) = 0#8 := by revert a; decide
private theorem sb_or8 (a : BitVec 8) :
    (a.setWidth 32 ||| (BitVec.setWidth 8 8#32).setWidth 32).setWidth 8 = a ||| 8#8 := by
  revert a; decide
private theorem sb_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]

private def SbMem11 (h : FullHdr) (hp : BitVec 64)
    (tmp : List (BitVec 32)) (mrk : List (BitVec 8))
    (lvl rsns trl sstk ws2 ar wsort mclr : List (BitVec 32))
    (mcl mcf ticks : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq ((minDfsHdrUpd h mcl mcf ticks).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
   array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
   array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
   array (t := i32) h.shrink_stk sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
   array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort ⋆
   array (t := i32) h.min_clr mclr ⋆ R) m

private def SbBrkInv (h : FullHdr) (hp : BitVec 64) (vals mrk : List (BitVec 8))
    (tmp mclr lvl rsns sstk ws2 wsort ar trl : List (BitVec 32))
    (blvl : BitVec 32) (beg end_b : BitVec 64) (keepLen : Nat)
    (R : Mem 64 → Prop) (r : Tup Val [i64, i64, .bool, i32, i64]) (m : Mem 64) : Prop :=
  ∃ mrk_b mclr_b sstk_b wsort_b mcl_b mcf_b ticks_b t_uip,
    ShrinkBaseInv h vals mrk mrk_b tmp mclr mclr_b lvl rsns sstk sstk_b wsort wsort_b
      ar trl mcl_b mcf_b r.2.1.toNat keepLen ∧
    (r.2.2.1 = false → ShrinkStk8 mrk_b sstk_b r.2.1.toNat ∧
      r.2.2.2.1 ≠ 0xFFFFFFFF#32 ∧ t_uip < h.trail_end.toNat ∧
      (trl[t_uip]?.getD 0#32).toNat = r.2.2.2.1.toNat ∧
      (mrk_b[r.2.2.2.1.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
      (lvl[r.2.2.2.1.toNat / 2]?.getD 0#32).toNat = blvl.toNat ∧
      ShrinkBlk8 tmp mrk_b beg.toNat end_b.toNat ∧
      (∀ w < h.cur_vars.toNat, (mrk_b[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
        w = r.2.2.2.1.toNat / 2 ∨ ∃ idx < h.trail_end.toNat, t_uip < idx ∧
          (trl[idx]?.getD 0#32).toNat / 2 = w ∧
          ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals
            trl lvl rsns ar mrk_b idx)) ∧
    SbMem11 h hp tmp mrk_b lvl rsns trl sstk_b ws2 ar wsort_b mclr_b mcl_b mcf_b ticks_b R m

private def SbOuterInv (h : FullHdr) (hp : BitVec 64) (vals mrk : List (BitVec 8))
    (tmp mclr lvl rsns sstk ws2 wsort ar trl : List (BitVec 32))
    (blvl : BitVec 32) (beg end_b : BitVec 64) (keepLen : Nat)
    (R : Mem 64 → Prop) (s : Tup Val [i64, i64, .bool, i32, i64]) (m : Mem 64) : Prop :=
  ∃ mrk_i mclr_i sstk_i wsort_i mcl_i mcf_i ticks_i,
    ShrinkBaseInv h vals mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i
      ar trl mcl_i mcf_i s.2.1.toNat keepLen ∧
    (s.2.2.1 = false → ShrinkStk8 mrk_i sstk_i s.2.1.toNat ∧ 1 ≤ s.1.toNat ∧
      s.1.toNat ≤ (end_b.toNat - beg.toNat) + s.2.1.toNat ∧
      ShrinkBlk8 tmp mrk_i beg.toNat end_b.toNat ∧
      ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
        h.trail_end.toNat h.arena_len.toNat mrk_i s.2.2.2.2.1.toNat h.trail_end.toNat ∧
      trailCount8 trl mrk_i (min (s.2.2.2.2.1.toNat + 1) h.trail_end.toNat) ≤ s.1.toNat) ∧
    SbMem11 h hp tmp mrk_i lvl rsns trl sstk_i ws2 ar wsort_i mclr_i mcl_i mcf_i ticks_i R m

private theorem sep_rot {A B C : Mem 64 → Prop} : ((A ⋆ B) ⋆ C) = ((A ⋆ C) ⋆ B) := by
  rw [sep_assoc, sep_comm B C, ← sep_assoc]

private theorem sb11_to_10_eq {A W2 B C D R : Mem 64 → Prop} :
    (((((A ⋆ W2) ⋆ B) ⋆ C) ⋆ D) ⋆ R) = ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ (W2 ⋆ R)) := by
  rw [sep_rot (A := A) (B := W2) (C := B), sep_rot (A := A ⋆ B) (B := W2) (C := C),
    sep_rot (A := (A ⋆ B) ⋆ C) (B := W2) (C := D), sep_assoc]

private theorem sb11_to_10 {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    (Eq ((minDfsHdrUpd h mcl mcf ticks).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
     array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
     array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
     array (t := i32) h.shrink_stk sstk ⋆ array (t := i32) h.arena ar ⋆
     array (t := i32) h.wsort wsort ⋆ array (t := i32) h.min_clr mclr ⋆
     (array (t := i32) h.work_stk2 ws2 ⋆ R)) m := by
  unfold SbMem11 at hm; exact sb11_to_10_eq ▸ hm

private theorem sb10_to_11 {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    (hm : (Eq ((minDfsHdrUpd h mcl mcf ticks).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
     array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
     array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
     array (t := i32) h.shrink_stk sstk ⋆ array (t := i32) h.arena ar ⋆
     array (t := i32) h.wsort wsort ⋆ array (t := i32) h.min_clr mclr ⋆
     (array (t := i32) h.work_stk2 ws2 ⋆ R)) m) :
    SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m := by
  unfold SbMem11; exact sb11_to_10_eq.symm ▸ hm

private theorem sb11_hdr_assoc {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 R : Mem 64 → Prop} :
    (((((((((((H ⋆ A1) ⋆ A2) ⋆ A3) ⋆ A4) ⋆ A5) ⋆ A6) ⋆ A7) ⋆ A8) ⋆ A9) ⋆ A10) ⋆ R) =
    (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ R))))))))))) := by
  simp only [sep_assoc]

private theorem sb_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem sb_ld_l4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) m)
    (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  sb_ld_l h fun h => sb_ld_l h fun h => sb_ld_l h fun h => sb_ld_l h hl
private theorem sb_ld_arr {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ h)
private theorem sb_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem sb_st_l4 {A A' B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : ((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ ((((A' ⋆ B) ⋆ C) ⋆ D) ⋆ E) (storeMem m t a v) :=
  sb_st_l h fun h => sb_st_l h fun h => sb_st_l h fun h => sb_st_l h hs
private theorem sb_st_arr {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ h); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem sb_hdr_ld_base {h : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hsp := FC.bytes_slice hp h.toBytes off 8 ((FullHdr.toBytes_length h).symm ▸ hoff)
    ((FullHdr.toBytes_length h).symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h.toBytes m := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem sb11_ld_hdr {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {val : BitVec 64} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hs : ((minDfsHdrUpd h mcl mcf ticks).toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i64 (hp + BitVec.ofNat 64 off) = some val :=
  sb_ld_l4 hm fun a => sb_ld_l4 a fun a => sb_ld_l a fun a => sb_ld_l a fun a =>
    sb_ld_l a (sb_hdr_ld_base hoff hs)
private theorem sb11_ld_tmp {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < tmp.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) = some (tmp[i]'hi) :=
  sb_ld_l4 hm fun a => sb_ld_l4 a fun a => sb_ld_l a fun a => sb_ld_l a (sb_ld_arr (by decide) hi)
private theorem sb11_ld_mrk {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < mrk.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) = some (mrk[i]'hi) :=
  sb_ld_l4 hm fun a => sb_ld_l4 a fun a => sb_ld_l a (sb_ld_arr (by decide) hi)
private theorem sb11_st_mrk {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (v : BitVec 8) (hi : i < mrk.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    storeOk m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
    SbMem11 h hp tmp (mrk.set i v) lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R
      (storeMem m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  sb_st_l4 hm fun a => sb_st_l4 a fun a => sb_st_l a fun a => sb_st_arr v (by decide) hi a
private theorem sb11_ld_rsns {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < rsns.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i32 (h.reason + BitVec.ofNat 64 (i32.bytes * i)) = some (rsns[i]'hi) :=
  sb_ld_l4 hm fun a => sb_ld_l a fun a => sb_ld_l a fun a => sb_ld_l a fun a =>
    sb_ld_arr (by decide) hi a
private theorem sb11_ld_trl {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < trl.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i32 (h.trail + BitVec.ofNat 64 (i32.bytes * i)) = some (trl[i]'hi) :=
  sb_ld_l4 hm fun a => sb_ld_l a fun a => sb_ld_l a fun a => sb_ld_arr (by decide) hi a
private theorem sb11_st_sstk {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (v : BitVec 32) (hi : i < sstk.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    storeOk m i32 (h.shrink_stk + BitVec.ofNat 64 (i32.bytes * i)) ∧
    SbMem11 h hp tmp mrk lvl rsns trl (sstk.set i v) ws2 ar wsort mclr mcl mcf ticks R
      (storeMem m i32 (h.shrink_stk + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  sb_st_l4 hm fun a => sb_st_l a fun a => sb_st_arr v (by decide) hi a
private theorem sb11_ld_ar {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < ar.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (ar[i]'hi) :=
  sb_ld_l hm fun a => sb_ld_l a fun a => sb_ld_l a fun a => sb_ld_arr (by decide) hi a

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem sb_wp_st_ticks {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R}
    {v : Arg Val i64} {t' : BitVec 64} {k : Expr Val Cont rs} (hv : v.val = t')
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m)
    (hk : ∀ m', SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf t' R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 600), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := head_wp_add rfl rfl (by
  subst hv
  let hd := minDfsHdrUpd h mcl mcf ticks
  have hlen : 600 + 8 ≤ hd.toBytes.length := (FullHdr.toBytes_length hd).symm ▸ (by decide)
  have hfit : hd.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length hd).symm ▸ (by decide)
  have hsp := FC.bytes_slice hp hd.toBytes 600 8 hlen hfit
  rw [FullHdr.slice_search_ticks hd] at hsp
  unfold SbMem11 at hm
  let Rest := array (t := i32) h.tmp_lits tmp ⋆ (array (t := i8) h.mark mrk ⋆
    (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
    (array (t := i32) h.trail trl ⋆ (array (t := i32) h.shrink_stk sstk ⋆
    (array (t := i32) h.work_stk2 ws2 ⋆ (array (t := i32) h.arena ar ⋆
    (array (t := i32) h.wsort wsort ⋆ (array (t := i32) h.min_clr mclr ⋆ R)))))))))
  have hm1 : (bytes hp hd.toBytes ⋆ Rest) m := sb11_hdr_assoc ▸ hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  have hupd := FullHdr.set_search_ticks_toBytes hd v.val
  rw [minDfsHdrUpd_set_ticks] at hupd
  have hm2 : (bytes hp (minDfsHdrUpd h mcl mcf v.val).toBytes ⋆ Rest) m' := by
    rw [← hupd, FC.bytes_slice_replace hp hd.toBytes (Int.toBytes 8 v.val.toInt) 600 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
  unfold SbMem11; exact sb11_hdr_assoc.symm ▸ hm2)

private theorem sb_wp_hdr {hp val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont rs}
    (hl : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := head_wp_add rfl rfl (head_wp_load rfl hl hk)
private theorem sb_wp_ld32_64 {base idx : BitVec 64} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v) (hi : idx.toNat = i)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .load i32 (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load (sb_addr4_64 base hi) hl hk
private theorem sb_wp_st32_64 {base idx : BitVec 64} {val : Arg Val i32} {i : Nat} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs} (hv : val.val = vv) (hi : idx.toNat = i)
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .store val (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨sb_addr4_64 base hi ▸ hs.1, hk _ (hv ▸ sb_addr4_64 base hi ▸ hs.2)⟩
private theorem sb_wp_bit8_set {pMark : BitVec 64} {sv : BitVec 32} {i : Nat} {v : BitVec 8}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs} (hi : sv.toNat = i)
    (hl : loadVal m i8 (pMark + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hs : storeOk m i8 (pMark + BitVec.ofNat 64 (i8.bytes * i)) ∧
      P (storeMem m i8 (pMark + BitVec.ofNat 64 (i8.bytes * i)) (v ||| 8#8)))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (shrinkBit8SetExpr pMark sv k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_load (sb_addr1_32 pMark hi) hl <|
    head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_or rfl rfl <| head_wp_trunc rfl (by decide) <|
    ⟨sb_addr1_32 pMark hi ▸ hs.1, hk _ (sb_or8 v ▸ sb_addr1_32 pMark hi ▸ hs.2)⟩

end HeadComb

/-! ## 1. Pure Reason-Clause & UIP Helpers -/

private theorem shrink_open1_uip_ne {uip : BitVec 32} {trl : List (BitVec 32)} {t mv : Nat}
    (hlt : (trl[t]?.getD 0#32).toNat < 2 * mv) (hmv : mv < 2 ^ 31)
    (hueq : (trl[t]?.getD 0#32).toNat = uip.toNat) : uip ≠ 0xFFFFFFFF#32 := fun he => by
  have h1 : uip.toNat < 2 ^ 32 - 1 := by
    rw [← hueq]
    exact Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt hmv))) (by decide)
  exact Nat.not_lt.mpr (by rw [he]; decide : 2 ^ 32 - 1 ≤ uip.toNat) h1

private theorem shrink_blk_reason_facts {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar : List (BitVec 32)}
    {blvl uip rsn : BitVec 32} {t_uip : Nat}
    (har_len : h.arena_len.toNat ≤ ar.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) (hblvl_lt : blvl.toNat < h.cur_level.toNat)
    (ht_te : t_uip < h.trail_end.toNat)
    (hueq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (hulvl : (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hrsn_eq : rsn = rsns[(trl[t_uip]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    {is_bin : Bool} (his_bin : (is_bin = true) ↔ (rsn &&& 0x80000000#32) ≠ 0#32) :
    (is_bin = false → rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      arenaClauseGarb ar rsn.toNat = false ∧
      rsn.toNat + 3 ≤ h.arena_len.toNat ∧ 3 ≤ arenaClauseSize ar rsn.toNat ∧
      rsn.toNat + 3 + arenaClauseSize ar rsn.toNat ≤ h.arena_len.toNat) ∧
    (∀ k < (if is_bin then 1 else arenaClauseSize ar rsn.toNat),
      let q := shrinkRsnLit ar rsn is_bin k
      q < 2 * h.cur_vars.toNat ∧
      (q = uip.toNat ∨ ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (lvl[q / 2]?.getD 0#32).toNat ≤ blvl.toNat)) := by
  have hr := htr.reason_inv_below t_uip ht_te
  dsimp only at hr; rw [← hrsn_eq, hueq, hulvl] at hr
  have hri' := hr hblvl_lt hrsn_ne
  by_cases hbin : (rsn &&& 0x80000000#32) ≠ 0#32
  · have hibt : is_bin = true := his_bin.mpr hbin
    simp [hbin] at hri'
    refine ⟨fun hf => Bool.noConfusion (hibt.symm.trans hf), fun k hk => ?_⟩
    simp only [hibt, ↓reduceIte, shrinkRsnLit] at hk ⊢
    obtain ⟨hot_lt, _, h0 | ⟨m, hm, hmeq, hmlvl⟩⟩ := hri'
    · exact ⟨hot_lt, Or.inr (Or.inl h0)⟩
    · exact ⟨hot_lt, Or.inr (Or.inr ⟨m, hm, hmeq, hmlvl⟩)⟩
  · have hibf : is_bin = false := Bool.eq_false_iff.mpr fun ht => hbin (his_bin.mp ht)
    simp [hbin] at hri'
    obtain ⟨href, hgarb, hcl⟩ := hri'
    obtain ⟨ha3, ha2, hacsz, _⟩ := htr.arena.refs_wf rsn.toNat href
    refine ⟨fun _ => ⟨href, hgarb, ha3, ha2, hacsz⟩, fun k hk => ?_⟩
    simp only [hibf, Bool.false_eq_true, ↓reduceIte, shrinkRsnLit] at hk ⊢
    have hmem : (ar[rsn.toNat + 3 + k]?.getD 0#32).toNat ∈ arenaClauseLits ar rsn.toNat := by
      unfold arenaClauseLits
      have har_le : rsn.toNat + 3 + arenaClauseSize ar rsn.toNat ≤ ar.length :=
        Nat.le_trans hacsz har_len
      have hdrop : arenaClauseSize ar rsn.toNat ≤ (ar.drop (rsn.toNat + 3)).length := by
        rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ har_le)
      have htake : k < ((ar.drop (rsn.toNat + 3)).take (arenaClauseSize ar rsn.toNat)).length := by
        rw [List.length_take, Nat.min_eq_left hdrop]; exact hk
      have har_bd : rsn.toNat + 3 + k < ar.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) har_le
      rw [List.mem_map]
      refine ⟨ar[rsn.toNat + 3 + k]?.getD 0#32, ?_, rfl⟩
      rw [← sb_getD har_bd,
        ← show ((ar.drop (rsn.toNat + 3)).take (arenaClauseSize ar rsn.toNat))[k]'htake =
          ar[rsn.toNat + 3 + k]'har_bd by rw [List.getElem_take, List.getElem_drop]]
      exact List.getElem_mem htake
    refine ⟨htr.arena.lits_lt rsn.toNat href hgarb _ hmem, ?_⟩
    rcases hcl _ hmem with heq | h0 | ⟨m, hm, hmeq, hmlvl⟩
    · exact Or.inl heq
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨m, hm, hmeq, hmlvl⟩)

/-! ## 2. Factored Reason Step (`shrink_blk_reason_step_wp`) -/

private theorem shrink_blk_reason_step_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk_i : List (BitVec 8)}
    {tmp mclr mclr_i lvl rsns ws2 sstk sstk_i wsort wsort_i ar trl : List (BitVec 32)}
    {blvl uip_a : BitVec 32} {beg end_b open_i slen_i t_a mcl_i mcf_i ticks_i : BitVec 64}
    {keepLen : Nat} {R : Mem 64 → Prop} {m_i : Mem 64} {Q : Post [.bool]} {X : XPost}
    {B L : Cont [i64, i64, .bool, i32, i64]}
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (hend_le : end_b.toNat ≤ h.cur_vars.toNat)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hb_i : ShrinkBaseInv h vals mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i ar trl
      mcl_i mcf_i slen_i.toNat keepLen)
    (hstk_i : ShrinkStk8 mrk_i sstk_i slen_i.toNat)
    (hblk_i : ShrinkBlk8 tmp mrk_i beg.toNat end_b.toNat)
    (hop2 : 2 ≤ open_i.toNat) (hopl : open_i.toNat ≤ (end_b.toNat - beg.toNat) + slen_i.toNat)
    (hte : t_a.toNat < h.trail_end.toNat) (ht_pos' : 0 < t_a.toNat)
    (hueq : (trl[t_a.toNat]?.getD 0#32).toNat = uip_a.toNat)
    (hulvl : (lvl[uip_a.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hcnt_a : trailCount8 trl mrk_i t_a.toNat ≤ open_i.toNat - 1)
    (h8_a : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_i (t_a.toNat - 1) t_a.toNat)
    (hm_i : SbMem11 h hp tmp mrk_i lvl rsns trl sstk_i ws2 ar wsort_i mclr_i mcl_i mcf_i ticks_i R
      m_i)
    (hB : ∀ r m', SbBrkInv h hp vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl blvl beg end_b
      keepLen R r m' → B r m')
    (hL : ∀ ys m', ys.2.2.2.2.1.toNat < t_a.toNat →
      SbOuterInv h hp vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl blvl beg end_b
        keepLen R ys m' → L ys m') :
    wp Γ Q X (shrinkReasonSub hp blvl h.mark h.level h.shrink_stk h.arena h.cur_vars
      h.arena_len (B, ()) (L, ()) open_i slen_i false uip_a (t_a - 1#64)
      (h.reason + (uip_a >>> 1).setWidth 64 * 4#64)) m_i := by
  have htm1 : (t_a - 1#64).toNat = t_a.toNat - 1 := sb_sub ht_pos'
  have huip_lt2v : uip_a.toNat < 2 * h.cur_vars.toNat := hueq ▸ htr.trail_lits_lt t_a.toNat hte
  have hur_bd : uip_a.toNat / 2 < rsns.length :=
    Nat.lt_of_lt_of_le (sb_div2_lt huip_lt2v) (Nat.le_trans hbds.cv_le hbds.rsns_len)
  dsimp only [shrinkReasonSub]
  refine head_wp_load (sb_addr4_64 h.reason (by rw [sb_z64_toNat, sb_shr1]))
      (sb11_ld_rsns hur_bd hm_i) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl <| hB (open_i, slen_i, true, uip_a, t_a - 1#64, ()) m_i
        ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, 0, hb_i,
          fun h' => Bool.noConfusion h', hm_i⟩) fun hrsn_b => ?_
  let rsn := rsns[uip_a.toNat / 2]'hur_bd
  have hrsn_ne : rsn ≠ 0xFFFFFFFF#32 := beq_eq_false_iff_ne.mp hrsn_b
  have hrsn_eq : rsn = rsns[(trl[t_a.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
    rw [hueq]; exact sb_getD hur_bd
  let is_bin := ((rsn &&& 0x80000000#32) != 0#32)
  have his_bin : (is_bin = true) ↔ (rsn &&& 0x80000000#32) ≠ 0#32 := by
    dsimp only [is_bin]; simp
  obtain ⟨hbig_f, hq_inv⟩ := shrink_blk_reason_facts hbds.ar_len htr hblvl_lt hte hueq hulvl
    hrsn_eq hrsn_ne his_bin
  refine head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <|
    wp_join_group (ts := [i64, i64, .bool])
      (fun p m_c => ∃ mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c ticks_c,
        ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
          blvl uip_a rsn beg.toNat end_b.toNat keepLen t_a.toNat is_bin
          p.1.toNat p.2.1.toNat (if is_bin then 1 else arenaClauseSize ar rsn.toNat) p.2.2.1
          mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c ∧
        SbMem11 h hp tmp mrk_c lvl rsns trl sstk_c ws2 ar wsort_c mclr_c mcl_c mcf_c ticks_c R m_c)
      ?_ ?_
  · rintro _ ⟨op_c, sl_c, f_c, ⟨⟩⟩ m_c
      ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c, hinv_c, hm_c⟩
    rw [Blocks.get_here]
    exact shrink_jreason_after_wp hbds htr hblvl_lt hte ht_pos' htm1 hueq hulvl hrsn_ne
      hrsn_eq his_bin hinv_c hm_c hL
  · intro Jr hJr
    refine head_wp_jnz rfl (fun hibt => ?_) (fun hibf => ?_)
    · have hibt' : is_bin = true := hibt
      exact shrink_cl_bin_wp hSL hbds hsstk_len htr hblvl_lt hte hend_le hueq hblk_lt
        (by simpa only [hibt', ↓reduceIte] using hq_inv) hb_i hblk_i hstk_i h8_a hcnt_a
        hop2 hopl hm_i fun op_1 sl_1 f_1 m_1 h_in =>
        hJr (op_1, sl_1, f_1, ()) m_1 (by simpa only [hibt', ↓reduceIte, SbMem11] using h_in)
    · have hibf' : is_bin = false := hibf
      obtain ⟨_, _, ha3, hcsz3, hacsz⟩ := hbig_f hibf'
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_cmp_ugt rfl rfl <|
        head_wp_jnz rfl (fun hbad => ?_) fun _ => ?_
      · have hgt : h.arena_len.toNat < (rsn.setWidth 64 + 3#64).toNat := of_decide_eq_true hbad
        rw [sb_addk_32_64 rsn 3 (by decide)] at hgt
        exact absurd hgt (Nat.not_lt_of_ge ha3)
      · have har2_bd : rsn.toNat + 2 < ar.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
            (Nat.le_trans ha3 hbds.ar_len)
        let csz := ar[rsn.toNat + 2]'har2_bd
        have hcsz_eq : csz.toNat = arenaClauseSize ar rsn.toNat := by
          unfold arenaClauseSize; exact congrArg BitVec.toNat (sb_getD har2_bd)
        refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          sb_wp_ld32_64 (sb11_ld_ar har2_bd hm_i) (sb_addk_32_64 rsn 2 (by decide)) <|
          head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
            (fun hlt3 => absurd (of_decide_eq_true hlt3) (Nat.not_lt_of_ge (hcsz_eq.symm ▸ hcsz3)))
            fun _ => head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
            head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_cmp_ugt rfl rfl <|
            head_wp_jnz rfl (fun hbad2 => ?_) fun _ => ?_
        · have hgt : h.arena_len.toNat < (rsn.setWidth 64 + 3#64 + csz.setWidth 64).toNat :=
            of_decide_eq_true hbad2
          rw [sb_ar_add3_sz, hcsz_eq] at hgt
          exact absurd hgt (Nat.not_lt_of_ge hacsz)
        · refine wp_join0 (fun m_tk => ∃ ticks_h,
              SbMem11 h hp tmp mrk_i lvl rsns trl sstk_i ws2 ar wsort_i mclr_i
                mcl_i mcf_i ticks_h R m_tk) ?_ ?_
          · intro _ m_tk ⟨ticks_h, hm_tk⟩
            rw [Blocks.get_here]
            exact shrink_cl_loop_wp hSL hbds hsstk_len htr hblvl_lt hte hend_le hueq hblk_lt hacsz
              (by simpa only [hibf', Bool.false_eq_true, ↓reduceIte] using hq_inv)
              hcsz_eq hb_i hblk_i hstk_i h8_a hcnt_a hop2 hopl hm_tk fun op_c sl_c f_c m_c h_in =>
              hJr (op_c, sl_c, f_c, ()) m_c
                (by simpa only [hibf', Bool.false_eq_true, ↓reduceIte, SbMem11] using h_in)
          · intro Jtk hJtk
            exact sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_probing _) hm_i) <|
              head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
                (fun _ => sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_search_ticks _) hm_i) <|
                  head_wp_add rfl rfl <| sb_wp_st_ticks rfl hm_i fun m' hm' =>
                  head_wp_jump rfl rfl <| hJtk m' ⟨ticks_i + 1#64, hm'⟩)
                (fun _ => head_wp_jump rfl rfl <| hJtk m_i ⟨ticks_i, hm_i⟩)

/-! ## 3. Factored Outer Loop, Init Loop & Main WP Theorem (`kissat_shrink_block_wp`) -/

private theorem shrink_blk_outer_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr lvl rsns ws2 sstk sstk1 wsort ar trl : List (BitVec 32)}
    {blvl : BitVec 32} {beg end_b max_tr slen : BitVec 64} {keepLen : Nat}
    {R : Mem 64 → Prop} {m_1 : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat)
    (hbeg_end : beg.toNat < end_b.toNat) (hend_kl : end_b.toNat ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hblk_lvl : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hkeep : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hb1 : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr lvl rsns sstk sstk1 wsort wsort ar trl
      h.min_clr_len h.min_clr_full slen.toNat keepLen)
    (hstk8 : ShrinkStk8 mrk1 sstk1 slen.toNat)
    (hbp : ShrinkBlk8 tmp mrk1 beg.toNat end_b.toNat)
    (h8_0 : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk1 max_tr.toNat h.trail_end.toNat)
    (hcnt1 : trailCount8 trl mrk1 (min (max_tr.toNat + 1) h.trail_end.toNat) ≤ slen.toNat)
    (hsl_eq : slen.toNat = end_b.toNat - beg.toNat)
    (hsub0 : (end_b - beg).toNat = end_b.toNat - beg.toNat)
    (hm1 : SbMem11 h hp tmp mrk1 lvl rsns trl sstk1 ws2 ar wsort mclr
      h.min_clr_len h.min_clr_full h.search_ticks R m_1)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8))
      (tmp' mclr' sstk' wsort' : List (BitVec 32)) (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
        vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
      SbMem11 h hp tmp' mrk' lvl rsns trl sstk' ws2 ar wsort' mclr' mcl' mcf' ticks' R m' →
      Q (ok, ()) m') :
    wp Γ Q X (.group (sig := [i64 :: [i64, .bool, i32, i64]]) (fun _B => .cons (fun b =>
        shrinkAfterExpr hp h.tmp_lits h.mark h.shrink_stk beg end_b b.2.1 b.2.2.1 b.2.2.2.1) .nil)
      fun B =>
      .group (sig := [[i64, i64, .bool, i32, i64]]) (fun L => .cons (fun s =>
        let open_i := s.1; let slen_i := s.2.1; let failed_i := s.2.2.1
        let uip_i := s.2.2.2.1; let t_i := s.2.2.2.2.1
        .jnz (.var failed_i)
          (.jump B.1 (.var open_i, .var slen_i, .var failed_i, .var uip_i, .var t_i, ()))
          (.group (sig := [.bool :: [i32, i64]]) (fun _Ba => .cons (fun ba =>
            let f_a := ba.1; let uip_a := ba.2.1; let t_a := ba.2.2.1
            .group (sig := [[]]) (fun _Jt => .cons (fun _ =>
              .group (sig := [[.bool]]) (fun _J2 => .cons (fun f_j =>
                .jump B.1 (.var open_i, .var slen_i, .var f_j.1, .var uip_a, .var t_a, ()))
                .nil) fun J2 =>
              .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var open_i, .imm 1, ())) fun hne =>
              .jnz (.var hne.1) (.jump J2.1 (.imm true, ())) (.jump J2.1 (.var f_a, ())))
              .nil) fun Jt =>
            .jnz (.var f_a) (.jump Jt.1 ())
              (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var open_i, .imm 1, ())) fun ho1b =>
               .jnz (.var ho1b.1) (.jump Jt.1 ())
                 (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var t_a, .imm 0, ())) fun ht0 =>
                  .jnz (.var ht0.1) (.jump Jt.1 ())
                    (.let_ (Op.mk (.sub i64) (.var t_a, .imm 1, ())) fun t1 =>
                     .let_ (Op.mk (.lshr i32) (.var uip_a, .imm 1, ())) fun uv =>
                     .let_ (Op.mk (.zext 32 64) (.var uv.1, ())) fun uv64 =>
                     .let_ (Op.mk (.mul i64) (.var uv64.1, .imm 4, ())) fun uoff =>
                     .let_ (Op.mk (.add i64) (.var h.reason, .var uoff.1, ())) fun uaddr =>
                     shrinkReasonSub hp blvl h.mark h.level h.shrink_stk h.arena
                       h.cur_vars h.arena_len (B.1, ()) (L.1, ()) open_i slen_i f_a uip_a
                       t1.1 uaddr.1)))) .nil) fun Ba =>
            .group (sig := [[i64]]) (fun La => .cons (fun ta =>
              let t_c := ta.1
              .jnz (.imm true)
                (.let_ (Op.mk (.add i64) (.var hp, .imm 144, ())) fun pte =>
                 .load i64 (.var pte.1) fun te =>
                 .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var t_c, .var te, ())) fun hge =>
                 .jnz (.var hge.1) (.jump Ba.1 (.imm true, .var uip_i, .var t_c, ()))
                   (.let_ (Op.mk (.mul i64) (.var t_c, .imm 4, ())) fun off =>
                    .let_ (Op.mk (.add i64) (.var h.trail, .var off.1, ())) fun addr =>
                    .load i32 (.var addr.1) fun lit =>
                    .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun lv =>
                    .let_ (Op.mk (.zext 32 64) (.var lv.1, ())) fun lv64 =>
                    .let_ (Op.mk (.add i64) (.var h.mark, .var lv64.1, ())) fun maddr =>
                    .load i8 (.var maddr.1) fun mv =>
                    .let_ (Op.mk (.trunc 32 8) (.imm 8, ())) fun c8 =>
                    .let_ (Op.mk (.zext 8 32) (.var mv, ())) fun mv32 =>
                    .let_ (Op.mk (.zext 8 32) (.var c8.1, ())) fun c832 =>
                    .let_ (Op.mk (.and i32) (.var mv32.1, .var c832.1, ())) fun mand =>
                    .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun z8 =>
                    .let_ (Op.mk (.zext 8 32) (.var z8.1, ())) fun z832 =>
                    .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var mand.1, .var z832.1, ())) fun hnz =>
                    .jnz (.var hnz.1) (.jump Ba.1 (.var failed_i, .var lit, .var t_c, ()))
                      (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var t_c, .imm 0, ())) fun hz =>
                       .jnz (.var hz.1) (.jump Ba.1 (.imm true, .var uip_i, .var t_c, ()))
                         (.let_ (Op.mk (.sub i64) (.var t_c, .imm 1, ())) fun tm1 =>
                          .jump La.1 (.var tm1.1, ())))))
                (.jump Ba.1 (.var failed_i, .var uip_i, .var t_c, ()))) .nil)
              (fun La => .jump La.1 (.var t_i, ())))) .nil)
        (fun L => .jump L.1 (.var (end_b - beg), .var slen, .imm false,
          .imm (4294967295 : BitVec 32), .var max_tr, ()))) m_1 := by
  have hend_le : end_b.toNat ≤ h.cur_vars.toNat := Nat.le_trans hend_kl hkl_cv
  refine wp_loop_break_group (brkTs := [i64, i64, .bool, i32, i64])
    (lpTs := [i64, i64, .bool, i32, i64])
    (SbBrkInv h hp vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl blvl beg end_b keepLen R)
    (fun n s m_i => n = s.2.2.2.2.1.toNat ∧
      SbOuterInv h hp vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl blvl beg end_b keepLen R
        s m_i) ?_ ?_ ?_
  · rintro _B ⟨open_b, slen_b, failed_b, uip_b, t_b, ⟨⟩⟩ m_b
      ⟨mrk_b, mclr_b, sstk_b, wsort_b, mcl_b, mcf_b, ticks_b, t_uip, hb_b, hok_b, hm_b⟩
    rw [Blocks.get_here]
    exact shrink_after_wp (R := array (t := i32) h.work_stk2 ws2 ⋆ R) hMm hbds hsstk_len
      htmp_len0 htr hbeg_end hend_kl hkl_cv hblk_lvl hkeep rfl hb_b hok_b (sb11_to_10 hm_b)
      fun ok mrk' tmp' mclr' sstk' wsort' mcl' mcf' ticks' m' hpost hm' =>
        hQ ok mrk' tmp' mclr' sstk' wsort' mcl' mcf' ticks' m' hpost (sb10_to_11 hm')
  · rintro B L _n ⟨open_i, slen_i, failed_i, uip_i, t_i, ⟨⟩⟩ m_i hB hL
      ⟨rfl, mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, hb_i, hok_i, hm_i⟩
    rw [Blocks.get_here]
    refine head_wp_jnz rfl (fun hfi => head_wp_jump rfl rfl <|
        hB (open_i, slen_i, failed_i, uip_i, t_i, ()) m_i
          ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, 0, hb_i,
            fun h' => Bool.noConfusion (hfi.symm.trans h'), hm_i⟩) fun hff => ?_
    have hff' : failed_i = false := hff; subst hff'
    obtain ⟨hstk_i, hop1, hopl, hblk_i, h8_i, hcnt_i⟩ := hok_i rfl
    refine wp_loop_break_group (brkTs := [.bool, i32, i64]) (lpTs := [i64])
      (fun r m_a => m_a = m_i ∧
        (r.1 = false → r.2.2.1.toNat ≤ t_i.toNat ∧ r.2.2.1.toNat < h.trail_end.toNat ∧
          (trl[r.2.2.1.toNat]?.getD 0#32).toNat = r.2.1.toNat ∧
          (mrk_i[r.2.1.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
          (lvl[r.2.1.toNat / 2]?.getD 0#32).toNat = blvl.toNat ∧
          trailCount8 trl mrk_i r.2.2.1.toNat ≤ open_i.toNat - 1 ∧
          ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
            h.trail_end.toNat h.arena_len.toNat mrk_i (r.2.2.1.toNat - 1) r.2.2.1.toNat))
      (fun n_t s m_c => n_t = s.1.toNat ∧ s.1.toNat ≤ t_i.toNat ∧ m_c = m_i ∧
        ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
          h.trail_end.toNat h.arena_len.toNat mrk_i s.1.toNat h.trail_end.toNat ∧
        trailCount8 trl mrk_i (min (s.1.toNat + 1) h.trail_end.toNat) ≤ open_i.toNat) ?_ ?_ ?_
    · rintro _ ⟨f_a, uip_a, t_a, ⟨⟩⟩ m_a ⟨hm_a, hok_a⟩
      subst m_a; rw [Blocks.get_here]
      refine wp_join0 (fun m_j => m_j = m_i) ?_ ?_
      · intro _ m_j hm_j; subst m_j; rw [Blocks.get_here]
        refine wp_join_group (ts := [.bool])
          (fun p m_j2 => m_j2 = m_i ∧ (p.1 = false → open_i = 1#64 ∧ f_a = false)) ?_ ?_
        · rintro _ ⟨f_j, ⟨⟩⟩ m_j2 ⟨hm_j2, hok_j⟩; subst m_j2; rw [Blocks.get_here]
          by_cases hf_j : f_j = true
          · subst hf_j
            exact head_wp_jump rfl rfl <| hB (open_i, slen_i, true, uip_a, t_a, ()) m_i
              ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, 0, hb_i,
                fun h' => Bool.noConfusion h', hm_i⟩
          · have hfj : f_j = false := Bool.eq_false_iff.mpr hf_j; subst hfj
            obtain ⟨ho1, hfa⟩ := hok_j rfl
            obtain ⟨_, hte, hueq, hu8, hulvl, hcnt_a, h8_a⟩ := hok_a hfa
            have hcnt0 : trailCount8 trl mrk_i t_a.toNat = 0 :=
              Nat.le_zero.mp (by rw [ho1] at hcnt_a; exact hcnt_a)
            have hne_ff : uip_a ≠ 0xFFFFFFFF#32 :=
              shrink_open1_uip_ne (Nat.lt_of_lt_of_le (htr.trail_lits_lt t_a.toNat hte)
                (Nat.mul_le_mul_left 2 hbds.cv_le)) hbds.mv_lt hueq
            exact head_wp_jump rfl rfl <| hB (open_i, slen_i, false, uip_a, t_a, ()) m_i
              ⟨mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_i, t_a.toNat, hb_i,
                fun _ => ⟨hstk_i, hne_ff, hte, hueq, hu8, hulvl, hblk_i,
                  shrink_open1_done hueq h8_a hcnt0⟩, hm_i⟩
        · intro J2 hJ2
          exact head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl <| hJ2 (true, ()) m_i
              ⟨rfl, fun h' => Bool.noConfusion h'⟩)
            fun hne => head_wp_jump rfl rfl <| hJ2 (f_a, ()) m_i
              ⟨rfl, fun hfa => ⟨bne_eq_false_iff_eq.mp hne, hfa⟩⟩
      · intro Jt hJt
        refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <| hJt m_i rfl) fun hfa =>
          head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl <| hJt m_i rfl)
          fun hne1 => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl <| hJt m_i rfl) fun hne0 => ?_
        have hfa' : f_a = false := hfa; subst hfa'
        have ht_pos' : 0 < t_a.toNat := Nat.pos_of_ne_zero fun h0 =>
          beq_eq_false_iff_ne.mp hne0 (BitVec.eq_of_toNat_eq h0)
        have hop2 : 2 ≤ open_i.toNat := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hop1 fun h1 =>
          beq_eq_false_iff_ne.mp hne1 (BitVec.eq_of_toNat_eq h1.symm))
        obtain ⟨ht_le, hte, hueq, _, hulvl, hcnt_a, h8_a⟩ := hok_a rfl
        refine head_wp_sub rfl rfl <| head_wp_lshr_imm (c := 1) rfl rfl <|
          head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          shrink_blk_reason_step_wp hSL hbds hsstk_len htr hblvl_lt hend_le hblk_lt hb_i hstk_i
            hblk_i hop2 hopl hte ht_pos' hueq hulvl hcnt_a h8_a hm_i hB
            fun ys m' hlt hy => hL _ ys m' (Nat.lt_of_lt_of_le hlt ht_le) ⟨rfl, hy⟩
    · rintro Ba La _na ⟨t_c, ⟨⟩⟩ m_c hBa hLa ⟨rfl, htc_le, hm_c, h8_c, hcnt_c⟩
      subst m_c; rw [Blocks.get_here]
      refine head_wp_jnz rfl (fun _ => ?_) (fun hf => Bool.noConfusion hf)
      refine sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_trail_end _) hm_i) <|
        head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl <| hBa (true, uip_i, t_c, ()) m_i
            ⟨rfl, fun h' => Bool.noConfusion h'⟩) fun hlt_b => ?_
      have htc_te : t_c.toNat < h.trail_end.toNat := by
        have hnb := of_decide_eq_false hlt_b
        rw [minDfsHdrUpd_trail_end] at hnb; exact Nat.lt_of_not_le hnb
      have htc_arr : t_c.toNat < trl.length := Nat.lt_of_lt_of_le htc_te hbds.trl_len
      let lit := trl[t_c.toNat]'htc_arr
      have hlit_eq : lit = trl[t_c.toNat]?.getD 0#32 := sb_getD htc_arr
      have hlt2v : lit.toNat < 2 * h.cur_vars.toNat := hlit_eq ▸ htr.trail_lits_lt t_c.toNat htc_te
      have hmrk_bd : lit.toNat / 2 < mrk_i.length :=
        hb_i.mrk_len ▸ Nat.lt_of_lt_of_le (sb_div2_lt hlt2v) (Nat.le_trans hbds.cv_le hbds.mrk_len)
      refine sb_wp_ld32_64 (sb11_ld_trl htc_arr hm_i) rfl <|
        head_wp_lshr_imm (c := 1) rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_load (sb_addr1_32 h.mark (sb_shr1 lit)) (sb11_ld_mrk hmrk_bd hm_i) <|
        head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
        head_wp_zext rfl (by decide) <| head_wp_and rfl rfl <|
        head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
        head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun hnz => ?_) (fun hz_m => ?_)
      · have h8_lit : (mrk_i[(lit >>> (1 : Nat)).toNat]?.getD 0#8 &&& 8#8) ≠ 0#8 := by
          rw [sb_shr1, ← sb_getD hmrk_bd]; exact (sb_and8_ne0 _).mp hnz
        obtain ⟨hcnt', h8', _, hbl⟩ := shrink_trail_found htr h8_c hcnt_c (Nat.le_refl _) htc_te
          hlit_eq (fun _ h1 h2 => False.elim
            (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.min_le_left _ _)))))
          h8_lit
        exact head_wp_jump rfl rfl <| hBa (false, lit, t_c, ()) m_i ⟨rfl, fun _ =>
          ⟨htc_le, htc_te, (congrArg BitVec.toNat hlit_eq).symm,
            by rwa [← sb_shr1], hbl, hcnt', h8'⟩⟩
      · have hz_lit : (mrk_i[(trl[t_c.toNat]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) = 0#8 := by
          rw [← hlit_eq, ← sb_getD hmrk_bd]; exact (sb_and8_eq0 _).mp hz_m
        refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl <| hBa (true, uip_i, t_c, ()) m_i
            ⟨rfl, fun h' => Bool.noConfusion h'⟩) fun hne0 => ?_
        have htc_pos : 0 < t_c.toNat := Nat.pos_of_ne_zero fun h0 =>
          beq_eq_false_iff_ne.mp hne0 (BitVec.eq_of_toNat_eq h0)
        have htm1 : (t_c - 1#64).toNat = t_c.toNat - 1 := sb_sub htc_pos
        have hcnt_step :
            trailCount8 trl mrk_i (min ((t_c - 1#64).toNat + 1) h.trail_end.toNat) ≤
              open_i.toNat := by
          rw [htm1, Nat.sub_add_cancel htc_pos, Nat.min_eq_left (Nat.le_of_lt htc_te)]
          have hcnt_c' := hcnt_c
          rw [Nat.min_eq_left (Nat.succ_le_of_lt htc_te), trailCount8_step_zero hz_lit] at hcnt_c'
          exact hcnt_c'
        have h8_step : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar
            h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat mrk_i
            (t_c - 1#64).toNat h.trail_end.toNat := fun w hw hw8 => by
          obtain ⟨hl, idx, hi, hv, hdisj⟩ := h8_c w hw hw8
          refine ⟨hl, idx, hi, hv, ?_⟩
          rcases hdisj with hle | hres | heq
          · by_cases hit : idx = t_c.toNat
            · subst hit; exact absurd (hv ▸ hz_lit) hw8
            · exact Or.inl (htm1.symm ▸ Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne hle hit))
          · exact Or.inr (Or.inl hres)
          · exact Or.inr (Or.inr heq)
        exact head_wp_sub rfl rfl <| head_wp_jump rfl rfl <|
          hLa (t_c - 1#64).toNat (t_c - 1#64, ()) m_i
            (htm1.symm ▸ Nat.sub_lt htc_pos Nat.zero_lt_one)
            ⟨rfl, Nat.le_trans (htm1.symm ▸ Nat.sub_le _ _) htc_le, rfl, h8_step, hcnt_step⟩
    · intro _Ba La _hBa hLa
      exact head_wp_jump rfl rfl <|
        hLa t_i.toNat (t_i, ()) m_i ⟨rfl, Nat.le_refl _, rfl, h8_i, hcnt_i⟩
  · intro _B L _hB hL
    have h1 : 1 ≤ end_b.toNat - beg.toNat := Nat.sub_pos_of_lt hbeg_end
    exact head_wp_jump rfl rfl <|
      hL max_tr.toNat (end_b - beg, slen, false, 0xFFFFFFFF#32, max_tr, ()) m_1
        ⟨rfl, mrk1, mclr, sstk1, wsort, h.min_clr_len, h.min_clr_full, h.search_ticks, hb1,
          fun _ => ⟨hstk8, hsub0.symm ▸ h1, hsub0.symm ▸ Nat.le_add_right _ _, hbp, h8_0,
            by rw [hsub0, ← hsl_eq]; exact hcnt1⟩, hm1⟩

private theorem shrink_blk_init_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk : List (BitVec 8)}
    {tmp mclr lvl rsns ws2 sstk wsort ar trl tpos : List (BitVec 32)}
    {blvl : BitVec 32} {beg end_b max_tr : BitVec 64} {keepLen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {kAfter : Val i64 → Expr Val Cont [.bool]}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htpos_inv : ∀ i < h.trail_end.toNat,
      (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i)
    (hmin0 : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      h.min_clr_len.toNat h.min_clr_full vals mrk mclr trl lvl rsns ar
      (activeTmpLits tmp keepLen))
    (hno8 : ∀ w < h.cur_vars.toNat, (mrk[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hbeg_end : beg.toNat < end_b.toNat) (hend_kl : end_b.toNat ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat) (hblvl_pos : 0 < blvl.toNat)
    (hblk : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (lvl[l / 2]?.getD 0#32).toNat = blvl.toNat ∧ (tpos[l / 2]?.getD 0#32).toNat ≤ max_tr.toNat)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr
      h.min_clr_len h.min_clr_full h.search_ticks R m)
    (hkAfter : ∀ slen mrk1 sstk1 m_1,
      slen.toNat = end_b.toNat - beg.toNat →
      ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr lvl rsns sstk sstk1 wsort wsort ar trl
        h.min_clr_len h.min_clr_full slen.toNat keepLen →
      ShrinkStk8 mrk1 sstk1 slen.toNat → ShrinkBlk8 tmp mrk1 beg.toNat end_b.toNat →
      ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
        h.trail_end.toNat h.arena_len.toNat mrk1 max_tr.toNat h.trail_end.toNat →
      trailCount8 trl mrk1 (min (max_tr.toNat + 1) h.trail_end.toNat) ≤ slen.toNat →
      SbMem11 h hp tmp mrk1 lvl rsns trl sstk1 ws2 ar wsort mclr
        h.min_clr_len h.min_clr_full h.search_ticks R m_1 →
      wp Γ Q X (kAfter slen) m_1) :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun L1 => .cons (fun s =>
      let slen := s.1; let k := s.2.1
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var k, .var end_b, ())) fun hlt =>
      .jnz (.var hlt.1)
        (.let_ (Op.mk (.mul i64) (.var k, .imm 4, ())) fun off =>
         .let_ (Op.mk (.add i64) (.var h.tmp_lits, .var off.1, ())) fun addr =>
         .load i32 (.var addr.1) fun lit =>
         .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun v =>
         shrinkBit8SetExpr h.mark v.1
           (.let_ (Op.mk (.mul i64) (.var slen, .imm 4, ())) fun soff =>
            .let_ (Op.mk (.add i64) (.var h.shrink_stk, .var soff.1, ())) fun saddr =>
            .store (.var v.1) (.var saddr.1)
              (.let_ (Op.mk (.add i64) (.var slen, .imm 1, ())) fun sl1 =>
               .let_ (Op.mk (.add i64) (.var k, .imm 1, ())) fun k1 =>
               .jump L1.1 (.var sl1.1, .var k1.1, ()))))
        (kAfter slen)) .nil) fun L1 => .jump L1.1 (.imm 0, .var beg, ())) m := by
  have hend_mv : end_b.toNat ≤ h.max_vars.toNat :=
    Nat.le_trans hend_kl (Nat.le_trans hkl_cv hbds.cv_le)
  have hend_64 : end_b.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hend_mv hbds.mv_lt) (by decide)
  have hb0 : ShrinkBaseInv h vals mrk mrk tmp mclr mclr lvl rsns sstk sstk wsort wsort ar trl
      h.min_clr_len h.min_clr_full 0 keepLen :=
    ⟨rfl, rfl, hbds.mcl_le, rfl, rfl, Nat.zero_le _, fun _ _ => rfl, hmin0, fun _ _ h' => h',
      fun w hw h8w => absurd (hno8 w hw) h8w, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  refine wp_loop_group (ts := [i64, i64]) (fun n s m_1 =>
      n = end_b.toNat - s.2.1.toNat ∧ beg.toNat ≤ s.2.1.toNat ∧ s.2.1.toNat ≤ end_b.toNat ∧
      s.1.toNat = s.2.1.toNat - beg.toNat ∧
      ∃ mrk1 sstk1, ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr lvl rsns sstk sstk1 wsort wsort
        ar trl h.min_clr_len h.min_clr_full s.1.toNat keepLen ∧
        ShrinkStk8 mrk1 sstk1 s.1.toNat ∧
        (∀ j, beg.toNat ≤ j → j < s.2.1.toNat →
          (mrk1[(tmp[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8) ∧
        trailCount8 trl mrk1 (min (max_tr.toNat + 1) h.trail_end.toNat) ≤ s.1.toNat ∧
        (∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
          ∃ j, beg.toNat ≤ j ∧ j < s.2.1.toNat ∧ (tmp[j]?.getD 0#32).toNat / 2 = w) ∧
        SbMem11 h hp tmp mrk1 lvl rsns trl sstk1 ws2 ar wsort mclr
          h.min_clr_len h.min_clr_full h.search_ticks R m_1) ?_ ?_
  · rintro L1 _n1 ⟨slen, k, ⟨⟩⟩ m_1 hL1 ⟨rfl, hbk, hke, hsl_k, mrk1, sstk1, hb1, hstk8, hbp,
        hcnt1, hno8o, hm1⟩
    rw [Blocks.get_here]
    refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun hk_b => ?_) (fun hk_nb => ?_)
    · have hk_lt : k.toNat < end_b.toNat := of_decide_eq_true hk_b
      have hk_bd : k.toNat < tmp.length := Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hend_mv htmp_len0)
      let v0 := (tmp[k.toNat]'hk_bd) >>> (1 : Nat)
      have hv_lt : v0.toNat < h.cur_vars.toNat := by
        rw [sb_shr1, sb_getD hk_bd]; exact sb_div2_lt (hblk k.toNat hbk hk_lt).1
      have hvm : v0.toNat < mrk1.length :=
        hb1.mrk_len ▸ Nat.lt_of_lt_of_le hv_lt (Nat.le_trans hbds.cv_le hbds.mrk_len)
      have hsl_lt_end : slen.toNat < end_b.toNat :=
        hsl_k.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk_lt
      have hsl_bd : slen.toNat < sstk1.length :=
        hb1.sstk_len ▸ Nat.lt_of_lt_of_le hsl_lt_end (Nat.le_trans hend_mv hsstk_len)
      obtain ⟨_, _, _, hb2, hstk2, hbp2, hcnt2, hno8o2⟩ := shrink_init_step hbds htr hsstk_len
        hbk hk_lt hend_kl hkl_cv hblk hb1 hstk8 hbp hcnt1 hno8o hsl_k hk_bd
      have hst_m := sb11_st_mrk (mrk1[v0.toNat]'hvm ||| 8#8) hvm hm1
      have hm_eq : mrk1.set v0.toNat (mrk1[v0.toNat]'hvm ||| 8#8) =
          mrk1.set v0.toNat (mrk1[v0.toNat]?.getD 0#8 ||| 8#8) := by rw [sb_getD hvm]
      have hsl1 : (slen + 1#64).toNat = slen.toNat + 1 := sb_add1_64 hsl_lt_end hend_64
      have hk1 : (k + 1#64).toNat = k.toNat + 1 := sb_add1_64 hk_lt hend_64
      refine sb_wp_ld32_64 (sb11_ld_tmp hk_bd hm1) rfl <|
        head_wp_lshr_imm (c := 1) rfl rfl <|
        sb_wp_bit8_set rfl (sb11_ld_mrk hvm hm1) hst_m fun m_2 hm_2 =>
        sb_wp_st32_64 rfl rfl (sb11_st_sstk v0 hsl_bd hm_2) fun m_3 hm_3 =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL1 (end_b.toNat - (k + 1#64).toNat) (slen + 1#64, k + 1#64, ()) m_3
          (hk1.symm ▸ Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
          ⟨rfl, hk1.symm ▸ Nat.le_succ_of_le hbk, hk1.symm ▸ Nat.succ_le_of_lt hk_lt,
            by rw [hsl1, hk1, hsl_k, ← Nat.sub_add_comm hbk],
            _, sstk1.set slen.toNat v0, hsl1.symm ▸ hb2, hsl1.symm ▸ hstk2, hk1.symm ▸ hbp2,
            hsl1.symm ▸ hcnt2, hk1.symm ▸ hno8o2, hm_eq ▸ hm_3⟩
    · have hk_eq : k.toNat = end_b.toNat :=
        Nat.le_antisymm hke (Nat.le_of_not_lt (of_decide_eq_false hk_nb))
      rw [hk_eq] at hbp hno8o
      exact hkAfter slen mrk1 sstk1 m_1 (hk_eq ▸ hsl_k) hb1 hstk8 hbp
        (shrink_init_all8 htr htpos_inv hblvl_pos hblk hno8o) hcnt1 hm1
  · intro _ hL1
    exact head_wp_jump rfl rfl <| hL1 (end_b.toNat - beg.toNat) (0#64, beg, ()) m
      ⟨rfl, Nat.le_refl _, Nat.le_of_lt hbeg_end, by simp, mrk, sstk, hb0,
        fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1),
        by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]
           exact Nat.le_of_eq (trailCount8_zero_of_all_zero (fun i hi =>
             sb_div2_lt (htr.trail_lits_lt i (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))))
             hno8 _ (Nat.le_refl _)),
        fun w hw h8 => absurd (hno8 w hw) h8, hm⟩

public theorem kissat_shrink_block_wp (Γ : Env)
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec) :
    ∀ args m Q X, kissatShrinkBlockSpec args m Q X →
      Func.wp Γ kissat_shrink_block_body args m Q X := by
  rintro ⟨hp, beg, end_b, blvl, max_tr, ⟨⟩⟩ m Q X
    ⟨F_cur, h, keepLen, vals, mrk, tmp, mclr, lvl, rsns, sstk, ws2, wsort, ar, trl, tpos, R,
      hpre, hm, hQ⟩
  obtain ⟨hbds, hsstk_len, htmp_len0, _htpos_len0, htr, htpos_inv, hmin0, hno8, _hbeg1,
    hbeg_end, hend_kl, hkl_cv, ⟨hblvl_pos, hblvl_lt⟩, hblk, hkeep⟩ := hpre
  have hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := fun j hj1 hj2 =>
    sb_div2_lt (hblk j hj1 hj2).1
  have hm0 : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr
      h.min_clr_len h.min_clr_full h.search_ticks R m := by
    unfold SbMem11; rwa [minDfsHdrUpd_self]
  change wp Γ Q X (@kissat_shrink_block_body Val Cont (hp, beg, end_b, blvl, max_tr, ())) m
  dsimp only [kissat_shrink_block_body]
  refine sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_tmp_lits _) hm0) <|
    sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_mark _) hm0) <|
    sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_level _) hm0) <|
    sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_reason _) hm0) <|
    sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_trail _) hm0) <|
    sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_shrink_stk _) hm0) <|
    sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_arena _) hm0) <|
    sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_cur_vars _) hm0) <|
    sb_wp_hdr (sb11_ld_hdr (by decide) (FullHdr.slice_arena_len _) hm0) <|
    head_wp_sub rfl rfl <|
    shrink_blk_init_wp hbds hsstk_len htmp_len0 htr htpos_inv hmin0 hno8 hbeg_end hend_kl hkl_cv
      hblvl_pos hblk hm0 fun slen mrk1 sstk1 m_1 hsl_eq hb1 hstk8 hbp h8_0 hcnt1 hm1 =>
    shrink_blk_outer_wp hMm hSL hbds hsstk_len htmp_len0 htr hblvl_lt hbeg_end hend_kl hkl_cv
      (fun k hk1 hk2 => (hblk k hk1 hk2).2.2.1) hkeep hblk_lt hb1 hstk8 hbp h8_0 hcnt1
      hsl_eq (sb_sub (Nat.le_of_lt hbeg_end)) hm1 hQ

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
