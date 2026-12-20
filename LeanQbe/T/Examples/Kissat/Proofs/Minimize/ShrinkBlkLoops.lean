/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize
public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.ShrinkBlkHelpers
import LeanQbe.T.Examples.Kissat.Src.Minimize
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Factored Sub-Expression WP Proofs for `kissat_shrink_block` (`Proofs.Minimize.ShrinkBlkLoops`)

Proves `shrink_after_wp`, `shrink_cl_bin_wp`, `shrink_cl_loop_wp`, and
`shrink_jreason_after_wp` via `FC.Head`, `ControlComb`, and `MemLemmas`.
(`0` `Proof.*` imports, `0` `public section`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T FC.Head LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Src.Minimize

c0_subexpr! shrinkReasonSub from kissat_shrink_block_body at
  [to_group, body 0, to_jnz, jnzF, to_group, entry, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_load]
c0_subexpr! shrinkClBinSub from shrinkReasonSub at
  [to_jnz, jnzF, to_group, entry, to_jnz, jnzT]
private c0_subexpr! shrinkClCheckSub from shrinkClBinSub at
  [to_group, entry]
c0_subexpr! shrinkClLoopSub from shrinkReasonSub at
  [to_jnz, jnzF, to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0]

/-! ## 1. Pure `Nat`, `BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem sb_z64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem sb_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, sb_z64_toNat, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem sb_shr1 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem sb_addr4_64 (b : BitVec 64) {x : BitVec 64} {i : Nat} (hi : x.toNat = i) :
    b + x * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]; rfl

private theorem sb_addr1_32 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * i) := by
  subst hi; congr 1; rw [← sb_z64_eq]; exact congrArg (BitVec.ofNat 64) (Nat.one_mul _).symm

private theorem sb_add1_64 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]

private theorem sb_add1_32 {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn)]

private theorem sb_sub1_64 {x : BitVec 64} (hx : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hx)

private theorem sb_ar_idx {rsn j : BitVec 32} :
    (rsn.setWidth 64 + 3#64 + j.setWidth 64).toNat = rsn.toNat + 3 + j.toNat := by
  have h1 : rsn.toNat + 3 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right rsn.isLt 3) (by decide)
  have h2 : (rsn.setWidth 64 + 3#64).toNat = rsn.toNat + 3 := by
    rw [BitVec.toNat_add, sb_z64_toNat, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt h1]
  have h3 : rsn.toNat + 3 + j.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right rsn.isLt 3) j.isLt) (by decide)
  rw [BitVec.toNat_add, h2, sb_z64_toNat, Nat.mod_eq_of_lt h3]

private theorem sb_and8_eq0 (a : BitVec 8) :
    ((a.setWidth 32 &&& (BitVec.setWidth 8 8#32).setWidth 32) ==
      (BitVec.setWidth 8 0#32).setWidth 32) = true ↔ (a &&& 8#8) = 0#8 := by
  revert a; decide

private theorem sb_and2_eq0 (a : BitVec 8) :
    ((a.setWidth 32 &&& (BitVec.setWidth 8 2#32).setWidth 32) ==
      (BitVec.setWidth 8 0#32).setWidth 32) = true ↔ (a &&& 2#8) = 0#8 := by
  revert a; decide

private theorem sb_and247 (a : BitVec 8) :
    (a.setWidth 32 &&& (BitVec.setWidth 8 247#32).setWidth 32).setWidth 8 = a &&& 0xF7#8 := by
  revert a; decide

private theorem sb_or8 (a : BitVec 8) :
    (a.setWidth 32 ||| (BitVec.setWidth 8 8#32).setWidth 32).setWidth 8 = a ||| 8#8 := by
  revert a; decide

private theorem sb_getD {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs[i]'hi = xs[i]?.getD d := by rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem sb_cv_lt32 {cv mv : Nat} (hcv : cv ≤ mv) (hmv : mv < 2 ^ 31) : cv < 2 ^ 32 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt hcv hmv) (by decide)

private theorem sb_lt64 {a b : Nat} (ha : a ≤ b) (hb : b < 2 ^ 31) : a < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt ha hb) (by decide)

private def SbMem10 (h : FullHdr) (hp : BitVec 64)
    (tmp : List (BitVec 32)) (mrk : List (BitVec 8))
    (lvl rsns trl sstk ar wsort mclr : List (BitVec 32))
    (mcl mcf ticks : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq ((minDfsHdrUpd h mcl mcf ticks).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
   array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
   array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
   array (t := i32) h.shrink_stk sstk ⋆ array (t := i32) h.arena ar ⋆
   array (t := i32) h.wsort wsort ⋆ array (t := i32) h.min_clr mclr ⋆ R) m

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

private def ShrinkClPost (h : FullHdr) (hp : BitVec 64) (vals mrk mrk0 : List (BitVec 8))
    (tmp mclr lvl rsns sstk ws2 wsort ar trl : List (BitVec 32))
    (blvl uip rsn : BitVec 32) (beg end_b keepLen t_uip : Nat) (is_bin : Bool) (j_n : Nat)
    (R : Mem 64 → Prop) (xs : Tup Val [i64, i64, .bool]) (m : Mem 64) : Prop :=
  ∃ mrk1 mclr1 sstk1 wsort1 mcl1 mcf1 ticks1,
    ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl blvl uip rsn beg end_b
      keepLen t_uip is_bin xs.1.toNat xs.2.1.toNat j_n xs.2.2.1 mrk1 mclr1 sstk1 wsort1 mcl1
      mcf1 ∧
    SbMem11 h hp tmp mrk1 lvl rsns trl sstk1 ws2 ar wsort1 mclr1 mcl1 mcf1 ticks1 R m

private theorem minDfsHdr_trailInv {F_cur} {h : FullHdr} {vals} {lvl rsns trl ar}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) (a b c : BitVec 64) :
    MinTrailInv F_cur (minDfsHdrUpd h a b c) vals lvl rsns trl ar :=
  ⟨htr.arena, htr.cur_level_le, htr.trail_lits_lt, htr.trail_vars_nodup, htr.vals_neg_iff,
   htr.trail_vals_true, htr.vals_pos_on_trail, htr.vals_lvl_le, htr.vals_level0_sound,
   htr.reason_inv_below⟩

private theorem sep_rot {A B C : Mem 64 → Prop} : ((A ⋆ B) ⋆ C) = ((A ⋆ C) ⋆ B) := by
  rw [sep_assoc, sep_comm B C, ← sep_assoc]

private theorem sep_pack_mm {H T M L Rs Tr S A Ws Mc R : Mem 64 → Prop} :
    ((((((((((H ⋆ T) ⋆ M) ⋆ L) ⋆ Rs) ⋆ Tr) ⋆ S) ⋆ A) ⋆ Ws) ⋆ Mc) ⋆ R) =
    (((H ⋆ M) ⋆ Mc) ⋆ (((((((T ⋆ L) ⋆ Rs) ⋆ Tr) ⋆ S) ⋆ A) ⋆ Ws) ⋆ R)) := by
  rw [sep_rot (A := H) (B := T) (C := M), sep_assoc (H ⋆ M) T L, sep_assoc (H ⋆ M) (T ⋆ L) Rs,
    sep_assoc (H ⋆ M) _ Tr, sep_assoc (H ⋆ M) _ S, sep_assoc (H ⋆ M) _ A,
    sep_assoc (H ⋆ M) _ Ws, sep_rot (A := H ⋆ M) (C := Mc), sep_assoc ((H ⋆ M) ⋆ Mc)]

private theorem sb10_to_mm {h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m}
    (hm : SbMem10 h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m) :
    let h' := minDfsHdrUpd h mcl mcf ticks
    (Eq (h'.At hp) ⋆ array (t := i8) h'.mark mrk ⋆ array (t := i32) h'.min_clr mclr ⋆
      ((((((array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl) ⋆
        array (t := i32) h.reason rsns) ⋆ array (t := i32) h.trail trl) ⋆
        array (t := i32) h.shrink_stk sstk) ⋆ array (t := i32) h.arena ar) ⋆
        array (t := i32) h.wsort wsort ⋆ R)) m := by
  unfold SbMem10 at hm; rwa [sep_pack_mm] at hm

private theorem sb10_of_mm {h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m}
    (hm : (Eq ((minDfsHdrUpd h mcl mcf ticks).At hp) ⋆ array (t := i8) h.mark mrk ⋆
      array (t := i32) h.min_clr mclr ⋆
      ((((((array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.level lvl) ⋆
        array (t := i32) h.reason rsns) ⋆ array (t := i32) h.trail trl) ⋆
        array (t := i32) h.shrink_stk sstk) ⋆ array (t := i32) h.arena ar) ⋆
        array (t := i32) h.wsort wsort ⋆ R)) m) :
    SbMem10 h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m := by
  unfold SbMem10; rwa [sep_pack_mm]

private theorem sep_pack_sl {H T M L Rs Tr S W2 A Ws Mc R : Mem 64 → Prop} :
    (((((((((((H ⋆ T) ⋆ M) ⋆ L) ⋆ Rs) ⋆ Tr) ⋆ S) ⋆ W2) ⋆ A) ⋆ Ws) ⋆ Mc) ⋆ R) =
    ((((((((H ⋆ Rs) ⋆ M) ⋆ L) ⋆ A) ⋆ Ws) ⋆ W2) ⋆ Mc) ⋆ ((T ⋆ (Tr ⋆ S)) ⋆ R)) := by
  rw [sep_rot (A := H) (B := T) (C := M), sep_rot (A := H ⋆ M) (B := T) (C := L),
    sep_rot (A := (H ⋆ M) ⋆ L) (B := T) (C := Rs), sep_rot (A := H ⋆ M) (B := L) (C := Rs),
    sep_rot (A := H) (B := M) (C := Rs), sep_assoc (((H ⋆ Rs) ⋆ M) ⋆ L) T Tr,
    sep_assoc (((H ⋆ Rs) ⋆ M) ⋆ L) (T ⋆ Tr) S, sep_assoc T Tr S,
    sep_rot (A := ((H ⋆ Rs) ⋆ M) ⋆ L) (B := T ⋆ (Tr ⋆ S)) (C := W2),
    sep_rot (A := (((H ⋆ Rs) ⋆ M) ⋆ L) ⋆ W2) (B := T ⋆ (Tr ⋆ S)) (C := A),
    sep_rot (A := ((((H ⋆ Rs) ⋆ M) ⋆ L) ⋆ W2) ⋆ A) (B := T ⋆ (Tr ⋆ S)) (C := Ws),
    sep_rot (A := (((((H ⋆ Rs) ⋆ M) ⋆ L) ⋆ W2) ⋆ A) ⋆ Ws) (B := T ⋆ (Tr ⋆ S)) (C := Mc),
    sep_rot (A := ((H ⋆ Rs) ⋆ M) ⋆ L) (B := W2) (C := A),
    sep_rot (A := (((H ⋆ Rs) ⋆ M) ⋆ L) ⋆ A) (B := W2) (C := Ws),
    sep_assoc (((((((H ⋆ Rs) ⋆ M) ⋆ L) ⋆ A) ⋆ Ws) ⋆ W2) ⋆ Mc)]

private theorem sb11_to_sl {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    let h' := minDfsHdrUpd h mcl mcf ticks
    (Eq (h'.At hp) ⋆ array (t := i32) h'.reason rsns ⋆ array (t := i8) h'.mark mrk ⋆
      array (t := i32) h'.level lvl ⋆ array (t := i32) h'.arena ar ⋆
      array (t := i32) h'.wsort wsort ⋆ array (t := i32) h'.work_stk2 ws2 ⋆
      array (t := i32) h'.min_clr mclr ⋆
      ((array (t := i32) h.tmp_lits tmp ⋆
        (array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk)) ⋆ R)) m := by
  unfold SbMem11 at hm; rwa [sep_pack_sl] at hm

private theorem sb11_of_sl {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    (hm : (Eq ((minDfsHdrUpd h mcl mcf ticks).At hp) ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i8) h.mark mrk ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort ⋆
      array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.min_clr mclr ⋆
      ((array (t := i32) h.tmp_lits tmp ⋆
        (array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk)) ⋆ R)) m) :
    SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m := by
  unfold SbMem11; rwa [sep_pack_sl]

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

private theorem sb10_ld_sstk {h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < sstk.length)
    (hm : SbMem10 h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m) :
    loadVal m i32 (h.shrink_stk + BitVec.ofNat 64 (i32.bytes * i)) = some (sstk[i]'hi) :=
  sb_ld_l4 hm fun h => sb_ld_arr (by decide) hi h

private theorem sb10_ld_mrk {h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < mrk.length)
    (hm : SbMem10 h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m) :
    loadVal m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) = some (mrk[i]'hi) :=
  sb_ld_l4 hm fun h => sb_ld_l4 h fun h => sb_ld_arr (by decide) hi h

private theorem sb10_st_mrk {h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (v : BitVec 8) (hi : i < mrk.length)
    (hm : SbMem10 h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m) :
    storeOk m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
    SbMem10 h hp tmp (mrk.set i v) lvl rsns trl sstk ar wsort mclr mcl mcf ticks R
      (storeMem m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  sb_st_l4 hm fun h => sb_st_l4 h fun h => sb_st_arr v (by decide) hi h

private theorem sb10_st_tmp {h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (v : BitVec 32) (hi : i < tmp.length)
    (hm : SbMem10 h hp tmp mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R m) :
    storeOk m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) ∧
    SbMem10 h hp (tmp.set i v) mrk lvl rsns trl sstk ar wsort mclr mcl mcf ticks R
      (storeMem m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  sb_st_l4 hm fun h => sb_st_l4 h fun h => sb_st_l h fun h => sb_st_arr v (by decide) hi h

private theorem sb11_ld_ar {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < ar.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (ar[i]'hi) :=
  sb_ld_l hm fun h => sb_ld_l h fun h => sb_ld_l h fun h => sb_ld_arr (by decide) hi h

private theorem sb11_ld_lvl {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < lvl.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i32 (h.level + BitVec.ofNat 64 (i32.bytes * i)) = some (lvl[i]'hi) :=
  sb_ld_l4 hm fun h => sb_ld_l4 h fun h => sb_ld_arr (by decide) hi h

private theorem sb11_ld_mrk {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (hi : i < mrk.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    loadVal m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) = some (mrk[i]'hi) :=
  sb_ld_l4 hm fun h => sb_ld_l4 h fun h => sb_ld_l h fun h => sb_ld_arr (by decide) hi h

private theorem sb11_st_mrk {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (v : BitVec 8) (hi : i < mrk.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    storeOk m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
    SbMem11 h hp tmp (mrk.set i v) lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R
      (storeMem m i8 (h.mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  sb_st_l4 hm fun h => sb_st_l4 h fun h => sb_st_l h fun h => sb_st_arr v (by decide) hi h

private theorem sb11_st_sstk {h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m}
    {i : Nat} (v : BitVec 32) (hi : i < sstk.length)
    (hm : SbMem11 h hp tmp mrk lvl rsns trl sstk ws2 ar wsort mclr mcl mcf ticks R m) :
    storeOk m i32 (h.shrink_stk + BitVec.ofNat 64 (i32.bytes * i)) ∧
    SbMem11 h hp tmp mrk lvl rsns trl (sstk.set i v) ws2 ar wsort mclr mcl mcf ticks R
      (storeMem m i32 (h.shrink_stk + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  sb_st_l4 hm fun h => sb_st_l h fun h => sb_st_arr v (by decide) hi h

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem sb_wp_ld32_64 {base idx : BitVec 64} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .load i32 (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load (sb_addr4_64 base hi) hl hk

private theorem sb_wp_ld32_32 {base : BitVec 64} {idx : BitVec 32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.1, ())) fun p3 =>
      .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| sb_wp_ld32_64 hl (by rw [sb_z64_toNat]; exact hi) hk

private theorem sb_wp_st32_64 {base idx : BitVec 64} {val : Arg Val i32} {i : Nat} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .store (t := i32) val (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨sb_addr4_64 base hi ▸ hs.1, hk _ (hv ▸ sb_addr4_64 base hi ▸ hs.2)⟩

private theorem sb_wp_ld8_32 {base : BitVec 64} {idx : BitVec 32} {i : Nat} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont rs}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hi : idx.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .load i8 (.var p2.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_load (sb_addr1_32 base hi) hl hk

private theorem sb_wp_st8_or8 {base : BitVec 64} {idx : BitVec 32} {i : Nat} {cur : BitVec 8}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) ∧
      P (storeMem m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) (cur ||| 8#8)))
    (hi : idx.toNat = i) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 8, ())) fun p3 =>
      .let_ (Op.mk (.zext 8 32) (.var cur, ())) fun p4 =>
      .let_ (Op.mk (.zext 8 32) (.var p3.1, ())) fun p5 =>
      .let_ (Op.mk (.or i32) (.var p4.1, .var p5.1, ())) fun p6 =>
      .let_ (Op.mk (.trunc 32 8) (.var p6.1, ())) fun p7 =>
      .store (t := i8) (.var p7.1) (.var p2.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_or rfl rfl <|
    head_wp_trunc rfl (by decide) <|
    ⟨sb_addr1_32 base hi ▸ hs.1, hk _ (sb_or8 cur ▸ sb_addr1_32 base hi ▸ hs.2)⟩

private theorem sb_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem sb_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem sb_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem sb_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem sb_jnz_and8_eq0 {a : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hT : (a &&& 8#8) = 0#8 → wp Γ Q X e₁ m) (hF : (a &&& 8#8) ≠ 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 8, ())) fun p1 =>
      .let_ (Op.mk (.zext 8 32) (.var a, ())) fun p2 =>
      .let_ (Op.mk (.zext 8 32) (.var p1.1, ())) fun p3 =>
      .let_ (Op.mk (.and i32) (.var p2.1, .var p3.1, ())) fun p4 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p5 =>
      .let_ (Op.mk (.zext 8 32) (.var p5.1, ())) fun p6 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p4.1, .var p6.1, ())) fun p7 =>
      .jnz (.var p7.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun ht => hT ((sb_and8_eq0 a).mp ht))
      (fun hf => hF fun h0 => Bool.false_ne_true (hf.symm.trans ((sb_and8_eq0 a).mpr h0)))

private theorem sb_jnz_and2_eq0 {a : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hT : (a &&& 2#8) = 0#8 → wp Γ Q X e₁ m) (hF : (a &&& 2#8) ≠ 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun p1 =>
      .let_ (Op.mk (.zext 8 32) (.var a, ())) fun p2 =>
      .let_ (Op.mk (.zext 8 32) (.var p1.1, ())) fun p3 =>
      .let_ (Op.mk (.and i32) (.var p2.1, .var p3.1, ())) fun p4 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p5 =>
      .let_ (Op.mk (.zext 8 32) (.var p5.1, ())) fun p6 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p4.1, .var p6.1, ())) fun p7 =>
      .jnz (.var p7.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun ht => hT ((sb_and2_eq0 a).mp ht))
      (fun hf => hF fun h0 => Bool.false_ne_true (hf.symm.trans ((sb_and2_eq0 a).mpr h0)))

private theorem sb_pass_join3 {J : Cont [i64, i64, .bool]}
    {entry : Tup Cont [[i64, i64, .bool]] → Expr Val Cont rs}
    (he : ∀ Js : Cont [i64, i64, .bool], (∀ xs m', J xs m' → Js xs m') →
      wp Γ Q X (entry (Js, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, .bool]])
      (fun _ => .cons (fun p => .jump J (.var p.1, .var p.2.1, .var p.2.2.1, ())) .nil)
      entry) m :=
  wp_join_group J (fun _ p _ h => by
    rcases p with ⟨a, b, c, ⟨⟩⟩; rw [Blocks.get_here]; exact h) he

private theorem sb_pass_join1_of3 {J : Cont [i64, i64, .bool]} {op sl : BitVec 64}
    {entry : Tup Cont [[.bool]] → Expr Val Cont rs}
    (he : ∀ Js : Cont [.bool], (∀ p m', J (op, sl, p.1, ()) m' → Js p m') →
      wp Γ Q X (entry (Js, ())) m) :
    wp Γ Q X (.group (sig := [[.bool]])
      (fun _ => .cons (fun p => .jump J (.var op, .var sl, .var p.1, ())) .nil)
      entry) m :=
  wp_join_group (fun p m' => J (op, sl, p.1, ()) m')
    (fun _ p _ h => by rcases p with ⟨b, ⟨⟩⟩; rw [Blocks.get_here]; exact h) he

private theorem sb_pass_join1 {J : Cont [.bool]}
    {entry : Tup Cont [[.bool]] → Expr Val Cont rs}
    (he : ∀ Js : Cont [.bool], (∀ p m', J p m' → Js p m') → wp Γ Q X (entry (Js, ())) m) :
    wp Γ Q X (.group (sig := [[.bool]])
      (fun _ => .cons (fun p => .jump J (.var p.1, ())) .nil) entry) m :=
  wp_join_group J (fun _ p _ h => by rcases p with ⟨b, ⟨⟩⟩; rw [Blocks.get_here]; exact h) he

end HeadComb

/-! ## 2. Factored Tail Expr & WP Proof (`if (failed || uip == 0xFFFFFFFFu) ...`) -/

public noncomputable abbrev shrinkBit8Core {V : Ty → Type} {C : List Ty → Type} {rs : List Ty}
    (pMark : V i64) (sv : V i32) (imm32 : BitVec 32) (op : OpCode [i32, i32] [i32])
    (k : Expr V C rs) : Expr V C rs :=
  .let_ (Op.mk (.zext 32 64) (.var sv, ())) fun pa_idx =>
  .let_ (Op.mk (.add i64) (.var pMark, .var pa_idx.fst, ())) fun pa_l =>
  .let_ (Op.mk (.zext 32 64) (.var sv, ())) fun pr_idx =>
  .let_ (Op.mk (.add i64) (.var pMark, .var pr_idx.fst, ())) fun pa_r =>
  .load i8 (.var pa_r.fst) fun ld =>
  .let_ (Op.mk (.trunc 32 8) (.imm imm32, ())) fun m8 =>
  .let_ (Op.mk (.zext 8 32) (.var ld, ())) fun l32 =>
  .let_ (Op.mk (.zext 8 32) (.var m8.fst, ())) fun m32 =>
  .let_ (Op.mk op (.var l32.fst, .var m32.fst, ())) fun a32 =>
  .let_ (Op.mk (.trunc 32 8) (.var a32.fst, ())) fun a8 =>
  .store (.var a8.fst) (.var pa_l.fst) k

public noncomputable abbrev shrinkBit8ClearExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (pMark : V i64) (sv : V i32) (k : Expr V C rs) : Expr V C rs :=
  shrinkBit8Core pMark sv 247 (.and i32) k

public noncomputable abbrev shrinkBit8SetExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (pMark : V i64) (sv : V i32) (k : Expr V C rs) : Expr V C rs :=
  shrinkBit8Core pMark sv 8 (.or i32) k

public noncomputable abbrev shrinkAfterExpr {V : Ty → Type} {C : List Ty → Type}
    (h pTmp pMark pShrinkStk beg end_b slen : V i64) (failed : V .bool) (uip : V i32) :
    Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  let failBody : Expr V C [.bool] :=
    .group (sig := [[i64]]) (fun Ls => .cons (fun i =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var slen, ())) fun cmp =>
      .jnz (.var cmp.fst)
        (.let_ (op64 (.mul i64) (.var i.fst) (.imm 4)) fun off =>
         .let_ (op64 (.add i64) (.var pShrinkStk) (.var off.fst)) fun addr =>
         .load i32 (.var addr.fst) fun sv =>
         shrinkBit8ClearExpr pMark sv
           (.let_ (op64 (.add i64) (.var i.fst) (.imm 1)) fun i1 =>
            .jump Ls.fst (.var i1.fst, ())))
        (.ret (.imm false, ()))) .nil)
      (fun Ls => .jump Ls.fst (.imm 0, ()))
  let succBody : Expr V C [.bool] :=
    .group (sig := [[i64]]) (fun Lk => .cons (fun k =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var k.fst, .var end_b, ())) fun cmp =>
      .jnz (.var cmp.fst)
        (.let_ (op64 (.mul i64) (.var k.fst) (.imm 4)) fun off =>
         .let_ (op64 (.add i64) (.var pTmp) (.var off.fst)) fun addr =>
         .store (@Arg.imm V i32 (4294967295 : BitVec 32)) (.var addr.fst)
           (.let_ (op64 (.add i64) (.var k.fst) (.imm 1)) fun k1 =>
            .jump Lk.fst (.var k1.fst, ())))
        (.let_ (op64 (.mul i64) (.var beg) (.imm 4)) fun boff =>
         .let_ (op64 (.add i64) (.var pTmp) (.var boff.fst)) fun baddr =>
         .let_ (Op.mk (.xor i32) (.var uip, .imm 1, ())) fun xlit =>
         .store (.var xlit.fst) (.var baddr.fst)
           (.group (sig := [[i64]]) (fun Li => .cons (fun i =>
             .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var slen, ())) fun cmpi =>
             .jnz (.var cmpi.fst)
               (.let_ (op64 (.mul i64) (.var i.fst) (.imm 4)) fun offi =>
                .let_ (op64 (.add i64) (.var pShrinkStk) (.var offi.fst)) fun addri =>
                .load i32 (.var addri.fst) fun sv =>
                shrinkBit8ClearExpr pMark sv
                  (.let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
                   .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
                     (.var h, .var sv, .var t2.fst, ()) fun _ =>
                   .let_ (op64 (.add i64) (.var i.fst) (.imm 1)) fun i1 =>
                   .jump Li.fst (.var i1.fst, ())))
               (.ret (.imm true, ()))) .nil)
             (fun Li => .jump Li.fst (.imm 0, ()))))) .nil)
      (fun Lk => .jump Lk.fst (.var beg, ()))
  .group (sig := [[]]) (fun _Jt => .cons (fun _ => failBody) .nil) fun Jt =>
    .jnz (.var failed) (.jump Jt.fst ())
      (.let_ (Op.mk (.cmp .eq i32 .bool rfl)
          (.var uip, .imm (4294967295 : BitVec 32), ())) fun cmpu =>
       .jnz (.var cmpu.fst) (.jump Jt.fst ()) succBody)

private theorem sb_wp_bit8_clear {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {sv : BitVec 32} {i : Nat} {cur : BitVec 8}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some cur)
    (hs : storeOk m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) ∧
      P (storeMem m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) (cur &&& 0xF7#8)))
    (hi : sv.toNat = i) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (shrinkBit8ClearExpr base sv k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load (sb_addr1_32 base hi) hl <| head_wp_trunc rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_and rfl rfl <|
    head_wp_trunc rfl (by decide) <|
    ⟨sb_addr1_32 base hi ▸ hs.1, hk _ (sb_and247 cur ▸ sb_addr1_32 base hi ▸ hs.2)⟩

private theorem shrink_after_fail_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    {blvl : BitVec 32} {beg end_b mcl1 mcf1 ticks1 slen_bv : BitVec 64} {keepLen slen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblk_lvl : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hkeep : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hsl_bv : slen_bv.toNat = slen)
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen)
    (hm : SbMem10 h hp tmp mrk1 lvl rsns trl sstk1 ar wsort1 mclr1 mcl1 mcf1 ticks1 R m)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8))
      (tmp' mclr' sstk' wsort' : List (BitVec 32))
      (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
        vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
      SbMem10 h hp tmp' mrk' lvl rsns trl sstk' ar wsort' mclr' mcl' mcf' ticks' R m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Ls => .cons (fun i =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var slen_bv, ())) fun cmp =>
        .jnz (.var cmp.fst)
          (.let_ (Op.mk (.mul i64) (.var i.fst, .imm 4, ())) fun off =>
           .let_ (Op.mk (.add i64) (.var h.shrink_stk, .var off.fst, ())) fun addr =>
           .load i32 (.var addr.fst) fun sv =>
           shrinkBit8ClearExpr h.mark sv
             (.let_ (Op.mk (.add i64) (.var i.fst, .imm 1, ())) fun i1 =>
              .jump Ls.fst (.var i1.fst, ())))
          (.ret (.imm false, ()))) .nil)
        (fun Ls => .jump Ls.fst (.imm 0, ()))) m := by
  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 8) => st.1)
    (fun st => slen - st.1.toNat)
    (fun st m_i => st.1.toNat ≤ slen ∧
      ShrinkBaseInv h vals mrk st.2 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
        mcl1 mcf1 slen keepLen ∧
      (∀ w < h.cur_vars.toNat, (st.2[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
        ∃ j, st.1.toNat ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w) ∧
      SbMem10 h hp tmp st.2 lvl rsns trl sstk1 ar wsort1 mclr1 mcl1 mcf1 ticks1 R m_i)
    (fun _ hL => head_wp_jump rfl rfl <| hL (0#64, mrk1) m ⟨Nat.zero_le _, hb,
      fun w hw h8 => let ⟨j, hj, hje⟩ := hb.bit8_sstk w hw h8; ⟨j, Nat.zero_le _, hj, hje⟩, hm⟩)
    ?_
  rintro L ⟨i_bv, mrk_i⟩ m_i ⟨hi_le, hb_i, hrem_i, hm_i⟩ ih
  rw [Blocks.get_here]
  refine sb_jnz_ult (fun hi_lt' => ?_) (fun hi_ge => ?_)
  · have hi_lt : i_bv.toNat < slen := hsl_bv ▸ hi_lt'
    have hsi_len : i_bv.toNat < sstk1.length := hb_i.sstk_len.symm ▸
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi_lt hb_i.slen_le) (Nat.le_trans hbds.cv_le hsstk_len)
    obtain ⟨_, hsv_arr, hb2, _, hrem2⟩ := shrink_clear_step hbds htr hsstk_len hb_i hi_lt hrem_i
    have hi1 : (i_bv + 1#64).toNat = i_bv.toNat + 1 :=
      sb_add1_64 hi_lt (sb_lt64 (Nat.le_trans hb_i.slen_le hbds.cv_le) hbds.mv_lt)
    refine sb_wp_ld32_64 (sb10_ld_sstk hsi_len hm_i) rfl <|
      sb_wp_bit8_clear (sb10_ld_mrk hsv_arr hm_i)
        (sb10_st_mrk _ hsv_arr hm_i) rfl fun m1 hm1 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih (i_bv + 1#64, _) m1 (hi1 ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
        ⟨hi1 ▸ hi_lt, by rw [sb_getD hsv_arr]; exact hb2,
         hi1 ▸ by rw [sb_getD hsv_arr]; exact hrem2, hm1⟩
  · have hi_eq : i_bv.toNat = slen := Nat.le_antisymm hi_le (hsl_bv ▸ hi_ge)
    have hno8_f : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) = 0#8 := fun w hw =>
      Classical.byContradiction fun hnz =>
        let ⟨_, hj1, hj2, _⟩ := hrem_i w hw hnz; Nat.not_lt_of_ge (hi_eq ▸ hj1) hj2
    exact head_wp_ret rfl <| hQ false mrk_i tmp mclr1 sstk1 wsort1 mcl1 mcf1 ticks1 m_i
      ⟨rfl, hb_i.mrk_len, hb_i.mclr_len, hb_i.sstk_len, hb_i.wsort_len, hb_i.mcl_le,
        hb_i.min_inv, hb_i.mrk_above, hno8_f, hb_i.mono2, fun _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun k hk1 hk2 _ => hblk_lvl k hk1 hk2, fun hnd _ => hnd, id,
        fun k hk hne => ⟨(hkeep k hk hne).1, (hkeep k hk hne).2.1,
          hb_i.mono2 _ (Nat.div_lt_of_lt_mul (hkeep k hk hne).1) (hkeep k hk hne).2.2⟩⟩ hm_i

private def ShrinkSuccMarkInv (h : FullHdr) (hp : BitVec 64) (mrk1 : List (BitVec 8))
    (tmp_f mclr lvl rsns trl sstk1 ar wsort1 : List (BitVec 32)) (ticks1 : BitVec 64)
    (slen : Nat) (R : Mem 64 → Prop)
    (st : BitVec 64 × List (BitVec 8) × List (BitVec 32) × BitVec 64 × BitVec 64)
    (m_i : Mem 64) : Prop :=
  let i_bv := st.1; let mrk_i := st.2.1; let mclr_i := st.2.2.1
  let mcl_i := st.2.2.2.1; let mcf_i := st.2.2.2.2
  i_bv.toNat ≤ slen ∧ mrk_i.length = mrk1.length ∧ mclr_i.length = mclr.length ∧
  mcl_i.toNat ≤ h.max_vars.toNat ∧
  (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 0xF1#8) = 0#8) ∧
  (mcf_i = 0#64 → ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 6#8) ≠ 0#8 →
    ∃ k < mcl_i.toNat, (mclr_i[k]?.getD 0#32).toNat = w) ∧
  (∀ w, h.cur_vars.toNat ≤ w → mrk_i[w]? = mrk1[w]?) ∧
  (∀ w < h.cur_vars.toNat,
    (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
  (∀ k < i_bv.toNat, (mrk_i[(sstk1[k]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) ≠ 0#8) ∧
  (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
    ∃ j, i_bv.toNat ≤ j ∧ j < slen ∧ (sstk1[j]?.getD 0#32).toNat = w) ∧
  (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8 →
    (mrk1[w]?.getD 0#8 &&& 2#8) ≠ 0#8 ∨ (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8) ∧
  (∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
    (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8) ∧
  SbMem10 h hp tmp_f mrk_i lvl rsns trl sstk1 ar wsort1 mclr_i mcl_i mcf_i ticks1 R m_i

private theorem shrink_after_succ_mark_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk1 : List (BitVec 8)}
    {tmp tmp_f mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    {blvl uip : BitVec 32} {beg end_b mcl1 mcf1 ticks1 slen_bv : BitVec 64}
    {keepLen slen t_uip : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hbeg_end : beg.toNat < end_b.toNat) (hend_kl : end_b.toNat ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hkeep : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hsl_bv : slen_bv.toNat = slen)
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen)
    (hstk1 : ShrinkStk8 mrk1 sstk1 slen)
    (huip_te : t_uip < h.trail_end.toNat) (huip_eq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (huip_8 : (mrk1[uip.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8)
    (huip_lvl : (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hblk1 : ShrinkBlk8 tmp mrk1 beg.toNat end_b.toNat)
    (hres1 : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
      w = uip.toNat / 2 ∨ ∃ idx < h.trail_end.toNat, t_uip < idx ∧
        (trl[idx]?.getD 0#32).toNat / 2 = w ∧
        ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
          mrk1 idx)
    (htf_len : tmp_f.length = tmp.length)
    (htf_out : ∀ k < keepLen, (k < beg.toNat ∨ end_b.toNat ≤ k) → tmp_f[k]? = tmp[k]?)
    (htf_tail : ∀ k, keepLen ≤ k → tmp_f[k]? = tmp[k]?)
    (htf_beg : tmp_f[beg.toNat]? = some (uip ^^^ 1#32))
    (htf_rest : ∀ k, beg.toNat < k → k < end_b.toNat → tmp_f[k]? = some 0xFFFFFFFF#32)
    (hm : SbMem10 h hp tmp_f mrk1 lvl rsns trl sstk1 ar wsort1 mclr1 mcl1 mcf1 ticks1 R m)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8))
      (tmp' mclr' sstk' wsort' : List (BitVec 32))
      (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
        vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
      SbMem10 h hp tmp' mrk' lvl rsns trl sstk' ar wsort' mclr' mcl' mcf' ticks' R m' →
      Q (ok, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun Li => .cons (fun i =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var slen_bv, ())) fun cmpi =>
        .jnz (.var cmpi.fst)
          (.let_ (Op.mk (.mul i64) (.var i.fst, .imm 4, ())) fun offi =>
           .let_ (Op.mk (.add i64) (.var h.shrink_stk, .var offi.fst, ())) fun addri =>
           .load i32 (.var addri.fst) fun sv =>
           shrinkBit8ClearExpr h.mark sv
             (.let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
              .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
                (.var hp, .var sv, .var t2.fst, ()) fun _ =>
              .let_ (Op.mk (.add i64) (.var i.fst, .imm 1, ())) fun i1 =>
              .jump Li.fst (.var i1.fst, ())))
          (.ret (.imm true, ()))) .nil)
        (fun Li => .jump Li.fst (.imm 0, ()))) m := by
  have hcv32 : h.cur_vars.toNat < 2 ^ 32 := sb_cv_lt32 hbds.cv_le hbds.mv_lt
  have hmrk1_cv : h.cur_vars.toNat ≤ mrk1.length :=
    hb.mrk_len.symm ▸ Nat.le_trans hbds.cv_le hbds.mrk_len
  have hmclr_cv : h.cur_vars.toNat ≤ mclr.length := Nat.le_trans hbds.cv_le hbds.mclr_len
  have hsstk1_cv : h.cur_vars.toNat ≤ sstk1.length :=
    hb.sstk_len.symm ▸ Nat.le_trans hbds.cv_le hsstk_len
  let St := BitVec 64 × List (BitVec 8) × List (BitVec 32) × BitVec 64 × BitVec 64
  refine wp_while_state1 (fun st : St => st.1) (fun st => slen - st.1.toNat)
    (ShrinkSuccMarkInv h hp mrk1 tmp_f mclr lvl rsns trl sstk1 ar wsort1 ticks1 slen R)
    (fun _ hLi => head_wp_jump rfl rfl <| hLi (0#64, mrk1, mclr1, mcl1, mcf1) m
      ⟨Nat.zero_le _, rfl, hb.mclr_len, hb.mcl_le, hb.min_inv.mrk_dom, hb.min_inv.clr_cov,
        fun _ _ => rfl, fun _ _ h => h, fun _ hk => absurd hk (Nat.not_lt_zero _),
        fun w hw h8 => let ⟨j, hj, hje⟩ := hb.bit8_sstk w hw h8; ⟨j, Nat.zero_le _, hj, hje⟩,
        fun _ _ h => Or.inl h, fun _ _ h => h, hm⟩) ?_
  rintro Li ⟨i_bv, mrk_i, mclr_i, mcl_i, mcf_i⟩ m_i ⟨hi_le, hmrki, hmclri, hmcli, hdom_i,
    hcov_i, hm_ab, hm2_i, hdone_2, hrem8, hnew2, h8orig, hm_i⟩ ih
  rw [Blocks.get_here]
  refine sb_jnz_ult (fun hi_lt' => ?_) (fun hi_ge => ?_)
  · have hi_lt : i_bv.toNat < slen := hsl_bv ▸ hi_lt'
    have hsi_len : i_bv.toNat < sstk1.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi_lt hb.slen_le) hsstk1_cv
    let sv := sstk1[i_bv.toNat]'hsi_len
    obtain ⟨_, hsv_arr, _, _, _, hmf_len, hcf_len, hml_le, hdomf, hcovf, hfab, hm2f, hdone2f,
      hrem8f, hnew2f, h8of⟩ :=
      shrink_succ_mark_step hcv32 hbds.cv_le hmrk1_cv hmclr_cv hsstk1_cv hb.slen_le hb.sstk_lt
        hstk1 hi_lt hmrki hmclri hmcli hdom_i hcov_i hm_ab hm2_i hdone_2 hrem8 hnew2 h8orig
        (ticks1 := ticks1)
    let h_mid := minDfsHdrUpd h mcl_i mcf_i ticks1
    let mrk_mid := mrk_i.set sv.toNat (mrk_i[sv.toNat]?.getD 0#8 &&& 0xF7#8)
    have hhi1 : (i_bv + 1#64).toNat = i_bv.toNat + 1 :=
      sb_add1_64 hi_lt (sb_lt64 (Nat.le_trans hb.slen_le hbds.cv_le) hbds.mv_lt)
    refine sb_wp_ld32_64 (sb10_ld_sstk hsi_len hm_i) rfl <|
      sb_wp_bit8_clear (sb10_ld_mrk hsv_arr hm_i)
        (sb10_st_mrk _ hsv_arr hm_i) rfl fun m1 hm1 =>
      head_wp_trunc rfl (by decide) <| head_wp_call rfl <| hMm _ _ _ _ ?_
    have hm1' : SbMem10 h hp tmp_f mrk_mid lvl rsns trl sstk1 ar wsort1 mclr_i mcl_i mcf_i
        ticks1 R m1 := by dsimp only [mrk_mid]; rw [← sb_getD hsv_arr]; exact hm1
    refine ⟨h_mid, mrk_mid, mclr_i, _, hcv32,
      by dsimp only [mrk_mid]; rw [List.length_set, hmrki]; exact hmrk1_cv,
      hmclri.symm ▸ hmclr_cv, sb10_to_mm hm1', fun m_fin hm_fin =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih (i_bv + 1#64,
        minMarkMrk h_mid mrk_mid sv.toNat 2#8, minMarkMclr h_mid mrk_mid mclr_i sv.toNat 2#8,
        (minMarkHdr h_mid mrk_mid sv.toNat 2#8).min_clr_len,
        (minMarkHdr h_mid mrk_mid sv.toNat 2#8).min_clr_full) m_fin
        (hhi1 ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
        ⟨hhi1 ▸ hi_lt, hmf_len, hcf_len, hml_le, hdomf, hcovf, hfab, hm2f,
          hhi1 ▸ hdone2f, hhi1 ▸ hrem8f, hnew2f, h8of, ?_⟩⟩
    have h_fin_eq := minDfsHdrUpd_minMarkHdr h mcf_i ticks1 mcl_i mrk_mid sv.toNat 2#8
    exact sb10_of_mm (h_fin_eq ▸ hm_fin)
  · have hi_eq : i_bv.toNat = slen := Nat.le_antisymm hi_le (hsl_bv ▸ hi_ge)
    have hno8_f : ∀ w < h.cur_vars.toNat, (mrk_i[w]?.getD 0#8 &&& 8#8) = 0#8 := fun w hw =>
      Classical.byContradiction fun hnz =>
        let ⟨_, hj1, hj2, _⟩ := hrem8 w hw hnz; Nat.not_lt_of_ge (hi_eq ▸ hj1) hj2
    have h8_to_2 : ∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
        (mrk_i[w]?.getD 0#8 &&& 2#8) ≠ 0#8 := fun w hw h8 =>
      let ⟨j, hj, hjeq⟩ := hb.bit8_sstk w hw h8; hjeq ▸ hdone_2 j (hi_eq ▸ hj)
    obtain ⟨hmin_f, hEnt_f, hlvl_f, hkeep_f⟩ := shrink_blk_success_finish hbds htmp_len0 htr
      hbeg_end hend_kl hkl_cv hkeep hb htf_len hdom_i hcov_i hm2_i h8_to_2 hnew2 huip_te huip_eq
      huip_8 huip_lvl hres1 hblk1 htf_out htf_beg htf_rest
    have hkl_tmp : keepLen ≤ tmp.length := Nat.le_trans hkl_cv (Nat.le_trans hbds.cv_le htmp_len0)
    exact head_wp_ret rfl <| hQ true mrk_i tmp_f mclr_i sstk1 wsort1 mcl_i mcf_i ticks1 m_i
      ⟨htf_len, hmrki.trans hb.mrk_len, hmclri, hb.sstk_len, hb.wsort_len, hmcli, hmin_f,
        fun w hw => (hm_ab w hw).trans (hb.mrk_above w hw), hno8_f,
        fun w hw h2 => hm2_i w hw (hb.mono2 w hw h2), fun hf' => Bool.noConfusion hf',
        htf_out, htf_tail, hlvl_f,
        fun hnd hout => shrink_tmp_nodup hkl_tmp (htf_len.symm ▸ hkl_tmp) huip_lvl htf_out
          htf_beg htf_rest hnd hout,
        hEnt_f, hkeep_f⟩ hm_i

public theorem shrink_after_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr} {hp : Val i64}
    {vals mrk mrk1 : List (BitVec 8)}
    {tmp mclr mclr1 lvl rsns ws2 sstk sstk1 wsort wsort1 ar trl : List (BitVec 32)}
    {blvl uip : BitVec 32} {beg end_b mcl1 mcf1 ticks1 slen_bv : BitVec 64}
    {keepLen slen t_uip : Nat} {failed : Bool}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htmp_len0 : h.max_vars.toNat ≤ tmp.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hbeg_end : beg.toNat < end_b.toNat) (hend_kl : end_b.toNat ≤ keepLen)
    (hkl_cv : keepLen ≤ h.cur_vars.toNat)
    (hblk_lvl : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hkeep : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      let l := (tmp[k]?.getD 0#32).toNat
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
      (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)
    (hsl_bv : slen_bv.toNat = slen)
    (hb : ShrinkBaseInv h vals mrk mrk1 tmp mclr mclr1 lvl rsns sstk sstk1 wsort wsort1 ar trl
      mcl1 mcf1 slen keepLen)
    (hok : failed = false → ShrinkStk8 mrk1 sstk1 slen ∧ uip ≠ 0xFFFFFFFF#32 ∧
      t_uip < h.trail_end.toNat ∧ (trl[t_uip]?.getD 0#32).toNat = uip.toNat ∧
      (mrk1[uip.toNat / 2]?.getD 0#8 &&& 8#8) ≠ 0#8 ∧
      (lvl[uip.toNat / 2]?.getD 0#32).toNat = blvl.toNat ∧
      ShrinkBlk8 tmp mrk1 beg.toNat end_b.toNat ∧
      (∀ w < h.cur_vars.toNat, (mrk1[w]?.getD 0#8 &&& 8#8) ≠ 0#8 →
        w = uip.toNat / 2 ∨ ∃ idx < h.trail_end.toNat, t_uip < idx ∧
          (trl[idx]?.getD 0#32).toNat / 2 = w ∧
          ShrinkResolved h.cur_vars.toNat h.cur_level.toNat h.arena_len.toNat vals trl lvl rsns ar
            mrk1 idx))
    (hm : (Eq ((minDfsHdrUpd h mcl1 mcf1 ticks1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk1 ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk1 ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort1 ⋆ array (t := i32) h.min_clr mclr1 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8))
      (tmp' mclr' sstk' wsort' : List (BitVec 32))
      (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      let h' := minDfsHdrUpd h mcl' mcf' ticks'
      ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
        vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
      (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk' ⋆
       array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort wsort' ⋆
       array (t := i32) h.min_clr mclr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (shrinkAfterExpr hp h.tmp_lits h.mark h.shrink_stk beg end_b slen_bv failed uip)
      m := by
  have hend_tmp : end_b.toNat ≤ tmp.length :=
    Nat.le_trans hend_kl (Nat.le_trans hkl_cv (Nat.le_trans hbds.cv_le htmp_len0))
  dsimp only [shrinkAfterExpr]
  refine wp_join0 (fun m_fail => m_fail = m)
    (fun _ m_f hm_f => by
      subst hm_f; rw [Blocks.get_here]
      exact shrink_after_fail_wp hbds hsstk_len htr hblk_lvl hkeep hsl_bv hb hm hQ) ?_
  intro Jt hJt
  refine head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJt m rfl)) fun hf =>
    sb_jnz_eq (fun _ => head_wp_jump rfl rfl (hJt m rfl)) fun _ => ?_
  obtain ⟨hstk1, _, huip_te, huip_eq, huip_8, huip_lvl, hblk1, hres1⟩ := hok hf
  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 32) => st.1)
    (fun st => end_b.toNat - st.1.toNat)
    (fun st m_k => beg.toNat ≤ st.1.toNat ∧ st.1.toNat ≤ end_b.toNat ∧
      st.2.length = tmp.length ∧
      (∀ j < keepLen, (j < beg.toNat ∨ st.1.toNat ≤ j) → st.2[j]? = tmp[j]?) ∧
      (∀ j, keepLen ≤ j → st.2[j]? = tmp[j]?) ∧
      (∀ j, beg.toNat ≤ j → j < st.1.toNat → st.2[j]? = some 0xFFFFFFFF#32) ∧
      SbMem10 h hp st.2 mrk1 lvl rsns trl sstk1 ar wsort1 mclr1 mcl1 mcf1 ticks1 R m_k)
    (fun _ hLk => head_wp_jump rfl rfl <| hLk (beg, tmp) m
      ⟨Nat.le_refl _, Nat.le_of_lt hbeg_end, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
        fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1), hm⟩) ?_
  rintro Lk ⟨k_bv, tmp_k⟩ m_k ⟨hk_beg, hk_end, htk_len, htk_out, htk_tail, htk_ff, hm_k⟩ ih
  rw [Blocks.get_here]
  refine sb_jnz_ult (fun hkl => ?_) (fun hge => ?_)
  · obtain ⟨hk_arr, htk2_len, htk2_ff⟩ := shrink_succ_tmp_step htk_len hkl hend_tmp htk_ff
    have hk1 : (k_bv + 1#64).toNat = k_bv.toNat + 1 :=
      sb_add1_64 hkl (sb_lt64 (Nat.le_trans hend_kl (Nat.le_trans hkl_cv hbds.cv_le)) hbds.mv_lt)
    refine sb_wp_st32_64 (sb10_st_tmp 0xFFFFFFFF#32 hk_arr hm_k) rfl rfl fun m1 hm1 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ih (k_bv + 1#64, _) m1 (hk1 ▸ Nat.sub_lt_sub_left hkl (Nat.lt_succ_self _))
        ⟨hk1 ▸ Nat.le_trans hk_beg (Nat.le_succ _), hk1 ▸ hkl, htk2_len,
          fun j hj hjb => by
            rw [hk1] at hjb
            have hne : k_bv.toNat ≠ j := hjb.elim
              (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hk_beg))
              (fun h1 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1))
            dsimp only [Arg.val]; rw [List.getElem?_set_ne hne]
            exact htk_out j hj (hjb.imp id fun h' => Nat.le_trans (Nat.le_succ _) h'),
          fun j hj => by
            dsimp only [Arg.val]
            have hne : k_bv.toNat ≠ j :=
              Nat.ne_of_lt (Nat.lt_of_lt_of_le hkl (Nat.le_trans hend_kl hj))
            rw [List.getElem?_set_ne hne]
            exact htk_tail j hj,
          hk1 ▸ htk2_ff, hm1⟩
  · have hk_eq : k_bv.toNat = end_b.toNat := Nat.le_antisymm hk_end hge
    have hbeg_arr : beg.toNat < tmp_k.length := htk_len.symm ▸ Nat.lt_of_lt_of_le hbeg_end hend_tmp
    let tmp_f := tmp_k.set beg.toNat (uip ^^^ 1#32)
    have htf_len : tmp_f.length = tmp.length := by rw [List.length_set, htk_len]
    have htf_out : ∀ k < keepLen, (k < beg.toNat ∨ end_b.toNat ≤ k) → tmp_f[k]? = tmp[k]? :=
      fun k hk hkb => by
        have hne : beg.toNat ≠ k := hkb.elim Nat.ne_of_gt
          (fun h1 => Nat.ne_of_lt (Nat.lt_of_lt_of_le hbeg_end h1))
        dsimp only [tmp_f]; rw [List.getElem?_set_ne hne]
        exact htk_out k hk (hk_eq.symm ▸ hkb)
    have htf_tail : ∀ k, keepLen ≤ k → tmp_f[k]? = tmp[k]? := fun k hk => by
      dsimp only [tmp_f]
      rw [List.getElem?_set_ne
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hbeg_end (Nat.le_trans hend_kl hk)))]
      exact htk_tail k hk
    have htf_beg : tmp_f[beg.toNat]? = some (uip ^^^ 1#32) := List.getElem?_set_self hbeg_arr
    have htf_rest : ∀ k, beg.toNat < k → k < end_b.toNat → tmp_f[k]? = some 0xFFFFFFFF#32 :=
      fun k hk1 hk2 => by
        dsimp only [tmp_f]; rw [List.getElem?_set_ne (Nat.ne_of_lt hk1)]
        exact htk_ff k (Nat.le_of_lt hk1) (hk_eq.symm ▸ hk2)
    refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_xor rfl rfl ?_
    have hst := sb10_st_tmp (uip ^^^ 1#32) hbeg_arr hm_k
    exact ⟨sb_addr4_64 h.tmp_lits (x := beg) rfl ▸ hst.1,
      shrink_after_succ_mark_wp (ticks1 := ticks1) hMm hbds hsstk_len htmp_len0 htr hbeg_end
        hend_kl hkl_cv hkeep hsl_bv hb hstk1 huip_te huip_eq huip_8 huip_lvl hblk1 hres1 htf_len
        htf_out htf_tail htf_beg htf_rest (sb_addr4_64 h.tmp_lits (x := beg) rfl ▸ hst.2) hQ⟩

/-! ## 3. Factored Reason-Literal Check, Binary Branch & Non-Binary Loop -/

private theorem shrink_cl_check_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr} {hp : Val i64}
    {vals mrk mrk0 mrk_c : List (BitVec 8)}
    {tmp mclr mclr_c lvl rsns ws2 sstk sstk_c wsort wsort_c ar trl : List (BitVec 32)}
    {blvl uip rsn ot : BitVec 32} {beg end_b op_c sl_c mcl_c mcf_c ticks_c : BitVec 64}
    {keepLen t_uip j_n : Nat} {is_bin : Bool}
    {R : Mem 64 → Prop} {m_c : Mem 64} {Q : Post [.bool]} {X : XPost}
    {J1 : Cont [i64, i64, .bool]}
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (ht_te : t_uip < h.trail_end.toNat)
    (hend_le : end_b.toNat ≤ h.cur_vars.toNat)
    (hueq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hot_eq : ot.toNat = shrinkRsnLit ar rsn is_bin j_n)
    (hq_lt2v : shrinkRsnLit ar rsn is_bin j_n < 2 * h.cur_vars.toNat)
    (hq_src : shrinkRsnLit ar rsn is_bin j_n = uip.toNat ∨
      ((lvl[shrinkRsnLit ar rsn is_bin j_n / 2]?.getD 0#32).toNat = 0 ∧
        vals[shrinkRsnLit ar rsn is_bin j_n]?.getD 0#8 = 0xFF#8) ∨
      ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = shrinkRsnLit ar rsn is_bin j_n ^^^ 1 ∧
        (lvl[shrinkRsnLit ar rsn is_bin j_n / 2]?.getD 0#32).toNat ≤ blvl.toNat)
    (hinv_c : ShrinkClInv h vals mrk mrk0 tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg.toNat end_b.toNat keepLen t_uip is_bin op_c.toNat sl_c.toNat j_n false
      mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c)
    (h8_c : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_c (t_uip - 1) t_uip)
    (hm_c : SbMem11 h hp tmp mrk_c lvl rsns trl sstk_c ws2 ar wsort_c mclr_c mcl_c mcf_c
      ticks_c R m_c)
    (hJ1 : ∀ xs m_1, ShrinkClPost h hp vals mrk mrk0 tmp mclr lvl rsns sstk ws2 wsort ar trl
      blvl uip rsn beg.toNat end_b.toNat keepLen t_uip is_bin (j_n + 1) R xs m_1 → J1 xs m_1) :
    wp Γ Q X (shrinkClCheckSub hp blvl h.mark h.level h.shrink_stk h.cur_vars
      op_c sl_c false uip ot (ot >>> 1) (J1, ())) m_c := by
  have hov_nat : (ot >>> 1).toNat = ot.toNat / 2 := sb_shr1 ot
  have hne_lt : ot.toNat < 2 * h.cur_vars.toNat := hot_eq ▸ hq_lt2v
  have hov_lt : (ot >>> 1).toNat < h.cur_vars.toNat := hov_nat ▸ Nat.div_lt_of_lt_mul hne_lt
  have hlvl_bd : (ot >>> 1).toNat < lvl.length :=
    Nat.lt_of_lt_of_le hov_lt (Nat.le_trans hbds.cv_le hbds.lvl_len)
  have hmrk_bd : (ot >>> 1).toNat < mrk_c.length := hinv_c.base.mrk_len.symm ▸
    Nat.lt_of_lt_of_le hov_lt (Nat.le_trans hbds.cv_le hbds.mrk_len)
  dsimp only [shrinkClCheckSub]
  refine sb_jnz_ne (fun hne_u => ?_) (fun heq_u => head_wp_jump rfl rfl <|
    hJ1 (op_c, sl_c, false, ()) m_c ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
      shrink_cl_step_skip htr ht_te hinv_c hot_eq (Or.inl (congrArg BitVec.toNat heq_u)) hueq,
      hm_c⟩)
  refine head_wp_zext rfl (by decide) <| sb_jnz_ult (fun _ => ?_) (fun hge =>
    absurd hov_lt (Nat.not_lt_of_ge (sb_z64_toNat _ ▸ hge)))
  refine sb_wp_ld32_32 (sb11_ld_lvl hlvl_bd hm_c) rfl <|
    sb_wp_ld8_32 (sb11_ld_mrk hmrk_bd hm_c) rfl <|
    sb_pass_join3 fun Jp hJp => sb_jnz_ugt (fun hlov_pos' => ?_) (fun hlov_le0 => ?_)
  · have hlov_pos : 0 < (lvl[ot.toNat / 2]?.getD 0#32).toNat := by
      rw [← hov_nat, ← sb_getD hlvl_bd]; exact hlov_pos'
    have hq_not_uip :=
      hq_src.resolve_left fun heq => hne_u (BitVec.eq_of_toNat_eq (hot_eq.trans heq))
    obtain ⟨m_s, hm_s, hmeq_s, _⟩ := hq_not_uip.resolve_left fun h0 =>
      Nat.ne_of_gt hlov_pos (hot_eq ▸ h0.1)
    refine sb_jnz_and8_eq0 (fun _ => ?_) (fun h8nz' => head_wp_jump rfl rfl <|
      hJp _ _ <| hJ1 (op_c, sl_c, false, ()) m_c
        ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
          shrink_cl_step_skip htr ht_te hinv_c hot_eq
            (Or.inr (Or.inr ⟨m_s, hm_s, hot_eq ▸ hmeq_s,
              Or.inr (by rw [← hov_nat, ← sb_getD hmrk_bd]; exact h8nz')⟩)) hueq, hm_c⟩)
    refine sb_pass_join3 fun J2 hJ2 => sb_jnz_ult (fun hlt_b' => ?_) (fun _ => ?_)
    · have hlt_b : (lvl[ot.toNat / 2]?.getD 0#32).toNat < blvl.toNat := by
        rw [← hov_nat, ← sb_getD hlvl_bd]; exact hlt_b'
      have hov_lvl_lt : (lvl[(ot >>> 1).toNat]?.getD 0#32).toNat < h.cur_level.toNat :=
        hov_nat ▸ Nat.lt_trans hlt_b hblvl_lt
      have hval_ot : vals[ot.toNat]?.getD 0#8 = 0xFF#8 :=
        (htr.vals_neg_iff ot.toNat hne_lt).mpr
          (hot_eq.symm ▸ hmeq_s ▸ htr.trail_vals_true m_s (Nat.lt_trans hm_s ht_te))
      have hno8_ov := shrinkOkInv_lvl_lt_no8 (ov := (ot >>> 1).toNat)
        (fun w hw h8 => (h8_c w hw h8).1) (hov_nat ▸ hlt_b)
      let h_c := minDfsHdrUpd h mcl_c mcf_c ticks_c
      have hbds_c : MinBaseBounds h_c mrk_c mclr_c lvl rsns ws2 wsort_c ar trl vals :=
        ⟨hbds.mv_lt, hbds.cv_le, hbds.alen_lt, hbds.trl_end_le, hinv_c.base.mcl_le,
          hinv_c.base.mrk_len.symm ▸ hbds.mrk_len, hinv_c.base.mclr_len.symm ▸ hbds.mclr_len,
          hbds.lvl_len, hbds.rsns_len, hbds.ws2_len,
          hinv_c.base.wsort_len.symm ▸ hbds.wsort_len, hbds.ar_len, hbds.trl_len, hbds.vals_len⟩
      refine sb_pass_join1_of3 fun J2a hJ2a => sb_jnz_and2_eq0 (fun _ => ?_) (fun h2nz' => ?_)
      · refine sb_pass_join1 fun J2b hJ2b => head_wp_call rfl <| hSL _ _ _ _
          ⟨F_cur, h_c, vals, mrk_c, mclr_c, lvl, rsns, ws2, wsort_c, ar, trl,
            activeTmpLits tmp keepLen, _, hov_nat,
            ⟨hbds_c, minDfsHdr_trailInv htr _ _ _, hinv_c.base.min_inv, hne_lt, hval_ot,
              hov_lvl_lt, hno8_ov⟩,
            hlov_pos, sb11_to_sl hm_c,
            fun ok_l mrk2 mclr2 wsort2 mcl2 mcf2 ticks2 m2 hpost2 hgot2 hm2 => ?_⟩
        rw [minDfsHdrUpd_compose] at hm2
        have hm2' : SbMem11 h hp tmp mrk2 lvl rsns trl sstk_c ws2 ar wsort2 mclr2 mcl2 mcf2
            ticks2 R m2 := sb11_of_sl hm2
        refine head_wp_jnz rfl (fun hot_t => head_wp_jump rfl rfl <| hJ2b _ _ <| hJ2a _ _ <|
          hJ2 _ _ <| hJp _ _ <| hJ1 (op_c, sl_c, false, ()) m2
            ⟨mrk2, mclr2, sstk_c, wsort2, mcl2, mcf2, ticks2,
              shrink_cl_step_lower_ok htr ht_te hblk_lt hinv_c hot_eq ⟨m_s, hm_s, hot_eq ▸ hmeq_s⟩
                hpost2.mrk_len hpost2.mclr_len hpost2.wsort_len hpost2.mcl_le hpost2.mrk_hi_pres
                hpost2.bit2_mono hpost2.bit8_pres hpost2.min_inv (hgot2 hot_t), hm2'⟩)
          (fun _ => head_wp_jump rfl rfl <| hJ2b _ _ <| hJ2a _ _ <| hJ2 _ _ <| hJp _ _ <|
            hJ1 (op_c, sl_c, true, ()) m2
              ⟨mrk2, mclr2, sstk_c, wsort2, mcl2, mcf2, ticks2,
                shrink_cl_step_fail hinv_c hpost2.mrk_len hpost2.mclr_len hpost2.wsort_len
                  hpost2.mcl_le hpost2.mrk_hi_pres hpost2.bit2_mono hpost2.bit8_pres
                  hpost2.min_inv, hm2'⟩)
      · exact head_wp_jump rfl rfl <| hJ2a _ _ <| hJ2 _ _ <| hJp _ _ <|
          hJ1 (op_c, sl_c, false, ()) m_c
            ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
              shrink_cl_step_lower_ok htr ht_te hblk_lt hinv_c hot_eq ⟨m_s, hm_s, hot_eq ▸ hmeq_s⟩
                rfl rfl rfl hinv_c.base.mcl_le (fun _ _ => rfl) (fun _ _ h2 => h2) (fun _ _ => rfl)
                hinv_c.base.min_inv (by rw [← sb_getD hmrk_bd]; exact h2nz'), hm_c⟩
    · refine sb_pass_join3 fun J2e hJ2e => sb_jnz_eq (fun heq_b' => ?_)
        (fun _ => head_wp_jump rfl rfl <| hJ2e _ _ <| hJ2 _ _ <| hJp _ _ <|
          hJ1 (op_c, sl_c, true, ()) m_c ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
            ⟨hinv_c.base, hinv_c.mono2_prev, fun hf => Bool.noConfusion hf⟩, hm_c⟩)
      refine sb_jnz_ult (fun hcv_sl => ?_)
        (fun _ => head_wp_jump rfl rfl <| hJ2e _ _ <| hJ2 _ _ <| hJp _ _ <|
          hJ1 (op_c, sl_c, true, ()) m_c ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
            ⟨hinv_c.base, hinv_c.mono2_prev, fun hf => Bool.noConfusion hf⟩, hm_c⟩)
      have heq_b : (lvl[ot.toNat / 2]?.getD 0#32).toNat = blvl.toNat := by
        rw [← hov_nat, ← sb_getD hlvl_bd]; exact congrArg BitVec.toNat heq_b'
      have hsl_bd : sl_c.toNat < sstk_c.length := hinv_c.base.sstk_len.symm ▸
        Nat.lt_of_lt_of_le hcv_sl (Nat.le_trans hbds.cv_le hsstk_len)
      have hop_lt : op_c.toNat + 1 < 2 ^ 64 := by
        have h1 := (hinv_c.ok rfl).2.2.2.2.2.1
        have h2 := Nat.le_trans (Nat.sub_le end_b.toNat beg.toNat) hend_le
        have h3 := Nat.le_trans h1 (Nat.add_le_add h2 hinv_c.base.slen_le)
        have h4 := Nat.le_trans h3 (Nat.add_le_add hbds.cv_le hbds.cv_le)
        exact Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt h4
          (Nat.add_lt_add hbds.mv_lt hbds.mv_lt))) (by decide)
      have hop1' : (op_c + 1#64).toNat = op_c.toNat + 1 :=
        sb_add1_64 (Nat.lt_succ_self _) hop_lt
      have hsl1' : (sl_c + 1#64).toNat = sl_c.toNat + 1 :=
        sb_add1_64 hcv_sl (sb_lt64 hbds.cv_le hbds.mv_lt)
      refine sb_wp_st8_or8 (sb11_st_mrk _ hmrk_bd hm_c) rfl fun m1 hm1 =>
        sb_wp_st32_64 (sb11_st_sstk (ot >>> 1) hsl_bd hm1) rfl rfl fun m2 hm2 =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ2e _ _ <| hJ2 _ _ <| hJp _ _ <| hJ1 (op_c + 1#64, sl_c + 1#64, false, ()) m2
          ⟨mrk_c.set (ot >>> 1).toNat (mrk_c[(ot >>> 1).toNat]'hmrk_bd ||| 8#8), mclr_c,
            sstk_c.set sl_c.toNat (ot >>> 1), wsort_c, mcl_c, mcf_c, ticks_c, ?_, hm2⟩
      rw [hop1', hsl1', sb_getD hmrk_bd]
      exact shrink_cl_step_push hbds htr hsstk_len ht_te hblk_lt hinv_c hot_eq hne_lt
        ⟨m_s, hm_s, hot_eq ▸ hmeq_s⟩ heq_b hcv_sl
  · have hl0 : (lvl[ot.toNat / 2]?.getD 0#32).toNat = 0 := by
      rw [← hov_nat, ← sb_getD hlvl_bd]; exact Nat.eq_zero_of_le_zero hlov_le0
    obtain h0_ff | ⟨m_s, hm_s, hmeq_s, _⟩ :=
      hq_src.resolve_left fun heq => hne_u (BitVec.eq_of_toNat_eq (hot_eq.trans heq))
    · exact head_wp_jump rfl rfl <| hJp _ _ <| hJ1 (op_c, sl_c, false, ()) m_c
        ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
          shrink_cl_step_skip htr ht_te hinv_c hot_eq (Or.inr (Or.inl (hot_eq.symm ▸ h0_ff))) hueq,
          hm_c⟩
    · exact head_wp_jump rfl rfl <| hJp _ _ <| hJ1 (op_c, sl_c, false, ()) m_c
        ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
          shrink_cl_step_skip htr ht_te hinv_c hot_eq
            (Or.inr (Or.inr ⟨m_s, hm_s, hot_eq ▸ hmeq_s, Or.inl hl0⟩)) hueq, hm_c⟩

public theorem shrink_cl_bin_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr} {hp : Val i64}
    {vals mrk mrk_i : List (BitVec 8)}
    {tmp mclr mclr_i lvl rsns ws2 sstk sstk_i wsort wsort_i ar trl : List (BitVec 32)}
    {blvl uip rsn : BitVec 32} {beg end_b open_i slen_i mcl_i mcf_i ticks_i : BitVec 64}
    {keepLen t_uip : Nat}
    {R : Mem 64 → Prop} {m_i : Mem 64} {Q : Post [.bool]} {X : XPost}
    {Jr : Cont [i64, i64, .bool]}
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (ht_te : t_uip < h.trail_end.toNat)
    (hend_le : end_b.toNat ≤ h.cur_vars.toNat)
    (hueq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hq_inv : ∀ k < 1,
      let q := shrinkRsnLit ar rsn true k
      q < 2 * h.cur_vars.toNat ∧
      (q = uip.toNat ∨
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (lvl[q / 2]?.getD 0#32).toNat ≤ blvl.toNat))
    (hb_i : ShrinkBaseInv h vals mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i
      ar trl mcl_i mcf_i slen_i.toNat keepLen)
    (hblk_i : ShrinkBlk8 tmp mrk_i beg.toNat end_b.toNat)
    (hstk_i : ShrinkStk8 mrk_i sstk_i slen_i.toNat)
    (h8_a : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_i (t_uip - 1) t_uip)
    (hcnt_a : trailCount8 trl mrk_i t_uip ≤ open_i.toNat - 1)
    (hop2 : 2 ≤ open_i.toNat) (hopl : open_i.toNat ≤ (end_b.toNat - beg.toNat) + slen_i.toNat)
    (hm_i : (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_i).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_i ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_i ⋆ array (t := i32) h.min_clr mclr_i ⋆ R) m_i)
    (hJr : ∀ op_1 sl_1 f_1 m_1,
      (∃ mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ticks_1,
        ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
          blvl uip rsn beg.toNat end_b.toNat keepLen t_uip true op_1.toNat sl_1.toNat 1 f_1
          mrk_1 mclr_1 sstk_1 wsort_1 mcl_1 mcf_1 ∧
        (Eq ((minDfsHdrUpd h mcl_1 mcf_1 ticks_1).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_1 ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_1 ⋆ array (t := i32) h.min_clr mclr_1 ⋆ R) m_1) →
      Jr (op_1, sl_1, f_1, ()) m_1) :
    wp Γ Q X (shrinkClBinSub hp blvl h.mark h.level h.shrink_stk h.cur_vars
      open_i slen_i false uip rsn (Jr, ())) m_i := by
  dsimp only [shrinkClBinSub]
  obtain ⟨hq_lt2v, hq_src⟩ := hq_inv 0 Nat.zero_lt_one
  have hinv_0 : ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
      blvl uip rsn beg.toNat end_b.toNat keepLen t_uip true open_i.toNat slen_i.toNat 0 false
      mrk_i mclr_i sstk_i wsort_i mcl_i mcf_i :=
    ⟨hb_i, fun _ _ h' => h', fun _ => ⟨hblk_i, hstk_i, h8_a, hcnt_a, hop2, hopl,
      fun _ hk' => absurd hk' (Nat.not_lt_zero _)⟩⟩
  refine head_wp_and rfl rfl <| head_wp_lshr_imm rfl (by decide) <| sb_pass_join3 fun J1 hJ1 =>
    shrink_cl_check_wp hSL hbds hsstk_len htr hblvl_lt ht_te hend_le hueq hblk_lt rfl hq_lt2v
      hq_src hinv_0 h8_a hm_i fun xs m_1 h_in => hJ1 xs m_1 (by
        rcases xs with ⟨op_1, sl_1, f_1, ⟨⟩⟩; exact hJr op_1 sl_1 f_1 m_1 h_in)

public theorem shrink_cl_loop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr} {hp : Val i64}
    {vals mrk mrk_i : List (BitVec 8)}
    {tmp mclr mclr_i lvl rsns ws2 sstk sstk_i wsort wsort_i ar trl : List (BitVec 32)}
    {blvl uip rsn csz_h : BitVec 32} {beg end_b open_i slen_i mcl_i mcf_i ticks_h : BitVec 64}
    {keepLen t_uip : Nat}
    {R : Mem 64 → Prop} {m_hdr : Mem 64} {Q : Post [.bool]} {X : XPost}
    {Jr : Cont [i64, i64, .bool]}
    (hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec)
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (hsstk_len : h.max_vars.toNat ≤ sstk.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (ht_te : t_uip < h.trail_end.toNat)
    (hend_le : end_b.toNat ≤ h.cur_vars.toNat)
    (hueq : (trl[t_uip]?.getD 0#32).toNat = uip.toNat)
    (hblk_lt : ∀ j, beg.toNat ≤ j → j < end_b.toNat →
      (tmp[j]?.getD 0#32).toNat / 2 < h.cur_vars.toNat)
    (hbig : rsn.toNat + 3 + arenaClauseSize ar rsn.toNat ≤ h.arena_len.toNat)
    (hq_inv : ∀ k < arenaClauseSize ar rsn.toNat,
      let q := shrinkRsnLit ar rsn false k
      q < 2 * h.cur_vars.toNat ∧
      (q = uip.toNat ∨
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < t_uip, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (lvl[q / 2]?.getD 0#32).toNat ≤ blvl.toNat))
    (hcsz_eq : csz_h.toNat = arenaClauseSize ar rsn.toNat)
    (hb_i : ShrinkBaseInv h vals mrk mrk_i tmp mclr mclr_i lvl rsns sstk sstk_i wsort wsort_i
      ar trl mcl_i mcf_i slen_i.toNat keepLen)
    (hblk_i : ShrinkBlk8 tmp mrk_i beg.toNat end_b.toNat)
    (hstk_i : ShrinkStk8 mrk_i sstk_i slen_i.toNat)
    (h8_a : ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
      h.trail_end.toNat h.arena_len.toNat mrk_i (t_uip - 1) t_uip)
    (hcnt_a : trailCount8 trl mrk_i t_uip ≤ open_i.toNat - 1)
    (hop2 : 2 ≤ open_i.toNat) (hopl : open_i.toNat ≤ (end_b.toNat - beg.toNat) + slen_i.toNat)
    (hm_hdr : (Eq ((minDfsHdrUpd h mcl_i mcf_i ticks_h).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_i ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_i ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_i ⋆ array (t := i32) h.min_clr mclr_i ⋆ R) m_hdr)
    (hJr : ∀ op_c sl_c f_c m_c,
      (∃ mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c ticks_c,
        ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
          blvl uip rsn beg.toNat end_b.toNat keepLen t_uip false op_c.toNat sl_c.toNat
          (arenaClauseSize ar rsn.toNat) f_c mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c ∧
        (Eq ((minDfsHdrUpd h mcl_c mcf_c ticks_c).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_c ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_c ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_c ⋆ array (t := i32) h.min_clr mclr_c ⋆ R) m_c) →
      Jr (op_c, sl_c, f_c, ()) m_c) :
    wp Γ Q X (shrinkClLoopSub hp blvl h.mark h.level h.shrink_stk h.arena h.cur_vars
      open_i slen_i false uip rsn (Jr, ()) csz_h) m_hdr := by
  dsimp only [shrinkClLoopSub]
  let St := BitVec 64 × BitVec 64 × Bool × BitVec 32
  refine wp_while_state (ts := [i64, i64, .bool, i32]) (α := St)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
    (fun st => csz_h.toNat - st.2.2.2.toNat)
    (fun st m_c => st.2.2.2.toNat ≤ csz_h.toNat ∧
      ShrinkClPost h hp vals mrk mrk_i tmp mclr lvl rsns sstk ws2 wsort ar trl blvl uip rsn
        beg.toNat end_b.toNat keepLen t_uip false st.2.2.2.toNat R (st.1, st.2.1, st.2.2.1, ()) m_c)
    (fun _ hLc => head_wp_jump rfl rfl <| hLc (open_i, slen_i, false, 0#32) m_hdr
      ⟨Nat.zero_le _, mrk_i, mclr_i, sstk_i, wsort_i, mcl_i, mcf_i, ticks_h,
        ⟨hb_i, fun _ _ h' => h', fun _ => ⟨hblk_i, hstk_i, h8_a, hcnt_a, hop2, hopl,
          fun _ hk' => absurd hk' (Nat.not_lt_zero _)⟩⟩, hm_hdr⟩) ?_
  rintro Lc ⟨op_c, sl_c, f_c, j_c⟩ m_c
    ⟨hj_le, mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c, hinv_c, hm_c⟩ ih
  rw [Blocks.get_here]
  refine sb_jnz_ult (fun hj_lt => ?_) (fun hj_ge => head_wp_jump rfl rfl <|
    hJr op_c sl_c f_c m_c ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
      (Nat.le_antisymm hj_le hj_ge).trans hcsz_eq ▸ hinv_c, hm_c⟩)
  refine head_wp_jnz rfl (fun hft => by
    subst hft
    exact head_wp_jump rfl rfl <| hJr op_c sl_c true m_c
      ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c,
        ⟨hinv_c.base, hinv_c.mono2_prev, fun h' => Bool.noConfusion h'⟩, hm_c⟩) fun hf => ?_
  subst hf
  have hcsz_e : j_c.toNat < arenaClauseSize ar rsn.toNat := hcsz_eq ▸ hj_lt
  obtain ⟨hq_lt2v, hq_src⟩ := hq_inv j_c.toNat hcsz_e
  have har_bd : rsn.toNat + 3 + j_c.toNat < ar.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcsz_e _) (Nat.le_trans hbig hbds.ar_len)
  have hj1 : (j_c + 1#32).toNat = j_c.toNat + 1 :=
    sb_add1_32 hcsz_e (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hbig) hbds.alen_lt)
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| sb_wp_ld32_64 (sb11_ld_ar har_bd hm_c) sb_ar_idx <|
    head_wp_lshr_imm rfl rfl ?_
  refine wp_join_group (ts := [i64, i64, .bool])
    (ShrinkClPost h hp vals mrk mrk_i tmp mclr lvl rsns sstk ws2 wsort ar trl blvl uip rsn
      beg.toNat end_b.toNat keepLen t_uip false (j_c.toNat + 1) R)
    (fun _ p m_1 h_in => by
      rcases p with ⟨op_1, sl_1, f_1, ⟨⟩⟩; rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih (op_1, sl_1, f_1, j_c + 1#32) m_1
        (hj1 ▸ Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _)) ⟨hj1 ▸ hj_lt, hj1 ▸ h_in⟩) ?_
  intro J1 hJ1
  have hot_eq :
      (ar[rsn.toNat + 3 + j_c.toNat]'har_bd).toNat = shrinkRsnLit ar rsn false j_c.toNat :=
    congrArg BitVec.toNat (sb_getD har_bd)
  exact shrink_cl_check_wp hSL hbds hsstk_len htr hblvl_lt ht_te hend_le hueq hblk_lt hot_eq
    hq_lt2v hq_src hinv_c (hinv_c.ok rfl).2.2.1 hm_c hJ1

public theorem shrink_jreason_after_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk mrk_i mrk_c : List (BitVec 8)}
    {tmp mclr mclr_c lvl rsns ws2 sstk sstk_c wsort wsort_c ar trl : List (BitVec 32)}
    {blvl uip_a rsn : BitVec 32}
    {beg end_b op_c sl_c t_a t1_v mcl_c mcf_c ticks_c : BitVec 64}
    {keepLen : Nat} {is_bin f_c : Bool}
    {R : Mem 64 → Prop} {m_c : Mem 64} {Q : Post [.bool]} {X : XPost}
    {L : Cont [i64, i64, .bool, i32, i64]}
    (hbds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hblvl_lt : blvl.toNat < h.cur_level.toNat) (hte : t_a.toNat < h.trail_end.toNat)
    (ht_pos' : 0 < t_a.toNat) (htm1 : t1_v.toNat = t_a.toNat - 1)
    (hueq : (trl[t_a.toNat]?.getD 0#32).toNat = uip_a.toNat)
    (hulvl : (lvl[uip_a.toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_eq : rsn = rsns[(trl[t_a.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (his_bin : (is_bin = true) ↔ (rsn &&& 0x80000000#32) ≠ 0#32)
    (hinv : ShrinkClInv h vals mrk mrk_i tmp mclr lvl rsns sstk wsort ar trl
      blvl uip_a rsn beg.toNat end_b.toNat keepLen t_a.toNat is_bin op_c.toNat sl_c.toNat
      (if is_bin then 1 else arenaClauseSize ar rsn.toNat) f_c
      mrk_c mclr_c sstk_c wsort_c mcl_c mcf_c)
    (hm_c : (Eq ((minDfsHdrUpd h mcl_c mcf_c ticks_c).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
      array (t := i8) h.mark mrk_c ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk sstk_c ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.arena ar ⋆
      array (t := i32) h.wsort wsort_c ⋆ array (t := i32) h.min_clr mclr_c ⋆ R) m_c)
    (hL : ∀ ys m', ys.2.2.2.2.1.toNat < t_a.toNat →
      (∃ mrk_n mclr_n sstk_n wsort_n mcl_n mcf_n ticks_n,
        ShrinkBaseInv h vals mrk mrk_n tmp mclr mclr_n lvl rsns sstk sstk_n wsort wsort_n
          ar trl mcl_n mcf_n ys.2.1.toNat keepLen ∧
        (ys.2.2.1 = false → ShrinkStk8 mrk_n sstk_n ys.2.1.toNat ∧ 1 ≤ ys.1.toNat ∧
          ys.1.toNat ≤ (end_b.toNat - beg.toNat) + ys.2.1.toNat ∧
          ShrinkBlk8 tmp mrk_n beg.toNat end_b.toNat ∧
          ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
            h.trail_end.toNat h.arena_len.toNat mrk_n ys.2.2.2.2.1.toNat h.trail_end.toNat ∧
          trailCount8 trl mrk_n (min (ys.2.2.2.2.1.toNat + 1) h.trail_end.toNat) ≤ ys.1.toNat) ∧
        (Eq ((minDfsHdrUpd h mcl_n mcf_n ticks_n).At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
         array (t := i8) h.mark mrk_n ⋆ array (t := i32) h.level lvl ⋆
         array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
         array (t := i32) h.shrink_stk sstk_n ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort_n ⋆ array (t := i32) h.min_clr mclr_n ⋆ R) m') →
      L ys m') :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _Jo => .cons (fun op_d =>
        .jump L (.var op_d.fst, .var sl_c, .var f_c, .var uip_a, .var t1_v, ())) .nil)
        fun Jo =>
        .jnz (.var f_c) (.jump Jo.fst (.var op_c, ()))
          (.let_ (Op.mk (.sub i64) (.var op_c, .imm 1, ())) fun op1 =>
           .jump Jo.fst (.var op1.fst, ()))) m_c := by
  refine wp_join_group (ts := [i64])
    (fun p m_d => m_d = m_c ∧
      (f_c = false → ShrinkStk8 mrk_c sstk_c sl_c.toNat ∧
        1 ≤ p.1.toNat ∧ p.1.toNat ≤ (end_b.toNat - beg.toNat) + sl_c.toNat ∧
        ShrinkBlk8 tmp mrk_c beg.toNat end_b.toNat ∧
        ShrinkAll8 h.cur_vars.toNat blvl vals trl lvl rsns ar h.cur_level.toNat
          h.trail_end.toNat h.arena_len.toNat mrk_c t1_v.toNat h.trail_end.toNat ∧
        trailCount8 trl mrk_c (min (t1_v.toNat + 1) h.trail_end.toNat) ≤ p.1.toNat))
    (fun _ p m_d hp_d => by
      rcases p with ⟨op_d, ⟨⟩⟩; rcases hp_d with ⟨hm_d, hok_d⟩; subst m_d; rw [Blocks.get_here]
      exact head_wp_jump rfl rfl <| hL (op_d, sl_c, f_c, uip_a, t1_v, ()) m_c
        (htm1 ▸ Nat.sub_lt ht_pos' Nat.zero_lt_one)
        ⟨mrk_c, mclr_c, sstk_c, wsort_c, mcl_c, mcf_c, ticks_c, hinv.base, hok_d, hm_c⟩) ?_
  intro Jo hJo
  refine head_wp_jnz rfl (fun hft => head_wp_jump rfl rfl <|
    hJo (op_c, ()) m_c ⟨rfl, fun hf => Bool.noConfusion (hft.symm.trans hf)⟩) fun hfc => ?_
  obtain ⟨hblk_c, hstk_c, h8_c, hcnt_c, hop2_c, hopl_c, hcov_c⟩ := hinv.ok hfc
  have hop1 : (op_c - 1#64).toNat = op_c.toNat - 1 :=
    sb_sub1_64 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hop2_c)
  obtain ⟨h8_aft, hcnt_aft⟩ := shrink_cl_after_step hbds.ar_len htr hte ht_pos' hueq hulvl
    hblvl_lt hrsn_ne hrsn_eq his_bin hcov_c h8_c hcnt_c
  exact head_wp_sub rfl rfl <| head_wp_jump rfl rfl <|
    hJo (op_c - 1#64, ()) m_c ⟨rfl, fun _ =>
      ⟨hstk_c, hop1 ▸ Nat.le_sub_of_add_le hop2_c, hop1 ▸ Nat.le_trans (Nat.sub_le _ 1) hopl_c,
        hblk_c, htm1 ▸ h8_aft, htm1 ▸ hop1 ▸ hcnt_aft⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
