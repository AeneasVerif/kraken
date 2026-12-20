/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumePhases
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Forward Subsumption Sub-Loop WP Lemmas, Part 2 (`Proofs.Congruence.FwdSubsumePhases2`)

`O(1)` `FC.Head` WP proofs for `fs_sub_dj`, `fs_subsumption`, and `fs_flush`.
Zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure Helpers, Separation Abstractions & `O(1)` `FC.Head` Micro-Kit -/

private def SubPre6 (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
  array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
  array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values

private def SubArrs (h : FullHdr) (vs : ArrVals) (rp : List (BitVec 32)) : Mem 64 → Prop :=
  SubPre6 h vs ⋆ array (t := i32) h.repr rp ⋆ array (t := i8) h.lit_mark vs.lit_mark

private def SubMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (rp : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ SubArrs h vs rp ⋆ R

private def FlArrs (h : FullHdr) (w2 wv ws : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h.work_stk2 w2 ⋆ array (t := i32) h.watch_vec wv ⋆
  array (t := i32) h.watch_stk ws

private def FlMem (hp : BitVec 64) (h : FullHdr) (w2 wv ws : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ FlArrs h w2 wv ws ⋆ R

section Kit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem fs_sub_ngarb {ar : List (BitVec 32)} {p : Nat} (hp : p < ar.length)
    (h : ((ar[p]'hp) &&& 0x00080000#32) = 0#32) : arenaClauseGarb ar p = false := by
  unfold arenaClauseGarb arenaHdr
  rw [List.getElem?_eq_getElem hp, Option.getD_some, h]; rfl

private theorem fs_z32_64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem fs_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem fs_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem fs_add64_1 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 :=
  fs_add64 (b := 1#64) h

private theorem fs_add64_2 {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 :=
  fs_add64 (b := 2#64) h

private theorem fs_shl1_64 {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem fs_shl1_add1 {a : BitVec 64} (h : 2 * a.toNat + 1 < 2 ^ 64) :
    ((a <<< (1 : Nat)) + 1#64).toNat = 2 * a.toNat + 1 := by
  have h0 := fs_shl1_64 (a := a) (Nat.lt_of_succ_lt h)
  rw [fs_add64_1 (h0.symm ▸ h), h0]

private theorem fs_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)

private theorem fs_sub_add2 {n k : Nat} (hk : k + 2 ≤ n) : n - (k + 2) < n - k :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hk)
    (Nat.lt_add_of_pos_right (by decide : 0 < 2))

private theorem fs_add2_le {a b : Nat} (hab : a ≤ b) (h : 2 ≤ b - a) : a + 2 ≤ b :=
  Nat.add_comm 2 a ▸ Nat.add_le_of_le_sub hab h

private theorem fs_2l1_lt_4mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2
    (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1

private theorem fs_lit_lt_2mv {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) : l < 2 * mv :=
  Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)

private theorem fs_lt29_lt64 {a n : Nat} (ha : a ≤ n) (hn : n < 2 * 2 ^ 28) : a < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt ha hn) (by decide)

private theorem fs_sub64_trunc32 {a b : BitVec 64} (hle : b.toNat ≤ a.toNat)
    (hlt : a.toNat - b.toNat < 2 ^ 32) :
    (a - b).setWidth 32 = BitVec.ofNat 32 (a.toNat - b.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])

private theorem fs_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl)

private theorem fs_addr_i8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [fs_z32_64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))])

private theorem fs_clit_idx {a k : BitVec 32} (h : a.toNat + 3 + k.toNat < 2 ^ 64) :
    (a.setWidth 64 + 3#64 + k.setWidth 64).toNat = a.toNat + 3 + k.toNat := by
  have h1 : (a.setWidth 64 + 3#64).toNat = a.toNat + 3 :=
    fs_add64 (b := 3#64) (by rw [fs_z32_64]; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  rw [fs_add64 (by rw [h1, fs_z32_64]; exact h), h1, fs_z32_64]

private theorem fs_dw_of_core {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hc : CongDenseCore F0 F_cur h vs) :
    DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hw := hc.witness.watches
  unfold ModeWatchesInv at hw; rwa [ite_eq_right hc.dense_nonzero] at hw

private theorem fs_wvec_off {wvec : List (BitVec 32)} {l : Nat} (hl : 2 * l < wvec.length) :
    ((wvec[2 * l]'hl).setWidth 64).toNat = watchOff wvec l := by
  rw [fs_z32_64]; unfold watchOff; rw [List.getElem?_eq_getElem hl, Option.getD_some]

private theorem fs_wvec_sz {wvec : List (BitVec 32)} {l : Nat} (hl : 2 * l + 1 < wvec.length) :
    ((wvec[2 * l + 1]'hl).setWidth 64).toNat = watchSize wvec l := by
  rw [fs_z32_64]; unfold watchSize; rw [List.getElem?_eq_getElem hl, Option.getD_some]

private theorem fs_unpack {A B C D : Mem 64 → Prop} (h : ((A ⋆ (B ⋆ C)) ⋆ D) m) :
    ((A ⋆ B) ⋆ (C ⋆ D)) m := by
  rw [← sep_assoc A B C, sep_assoc (A ⋆ B) C D] at h; exact h

private theorem fs_pack {A B C D : Mem 64 → Prop} (h : ((A ⋆ B) ⋆ (C ⋆ D)) m) :
    ((A ⋆ (B ⋆ C)) ⋆ D) m := by
  rw [← sep_assoc (A ⋆ B) C D, sep_assoc A B C] at h; exact h

private theorem fs_sub_pull_repr {A B C D E : Mem 64 → Prop}
    (h : ((A ⋆ ((B ⋆ C) ⋆ D)) ⋆ E) m) : (C ⋆ ((A ⋆ (B ⋆ D)) ⋆ E)) m := by
  rw [sep_assoc B C D, sep_comm C D, ← sep_assoc B D C, ← sep_assoc A (B ⋆ D) C,
    sep_comm (A ⋆ (B ⋆ D)) C, sep_assoc C (A ⋆ (B ⋆ D)) E] at h
  exact h

private theorem fs_sub_push_repr {A B C D E : Mem 64 → Prop}
    (h : (C ⋆ ((A ⋆ (B ⋆ D)) ⋆ E)) m) : ((A ⋆ ((B ⋆ C) ⋆ D)) ⋆ E) m := by
  rw [← sep_assoc C (A ⋆ (B ⋆ D)) E, sep_comm C (A ⋆ (B ⋆ D)), sep_assoc A (B ⋆ D) C,
    sep_assoc B D C, sep_comm D C, ← sep_assoc B C D] at h
  exact h

private theorem fs_ld_l {P R : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ R) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)

private theorem fs_st_l {P P' R : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ R) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ R) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩

private theorem fs_mid_ld {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  fs_ld_l h fun h1 => fs_ld_l (sep_comm A B ▸ h1) hl

private theorem fs_mid_st {A B B' C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C) m) (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B' ⋆ C) (storeMem m t a v) :=
  fs_st_l h fun h1 =>
    let ⟨hok, h'⟩ := fs_st_l (sep_comm A B ▸ h1) hs; ⟨hok, sep_comm B' A ▸ h'⟩

private theorem fs_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ h)

private theorem fs_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ h); ⟨h1, sep_comm _ P ▸ h2⟩

private theorem sub_ld_lm {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {rp : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : SubMem hp h vs rp R m) (hi : i < vs.lit_mark.length) :
    loadVal m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.lit_mark[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_r (by decide) hi h

private theorem sub_ld_vals {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {rp : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : SubMem hp h vs rp R m) (hi : i < vs.values.length) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_l h fun h => fs_ld_l h fun h => fs_ld_r (by decide) hi h

private theorem sub_ld_arena {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {rp : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : SubMem hp h vs rp R m) (hi : i < vs.arena.length) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_l h fun h => fs_ld_l h fun h => fs_ld_l h fun h =>
    fs_ld_r (by decide) hi h

private theorem sub_ld_wstk {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {rp : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : SubMem hp h vs rp R m) (hi : i < vs.watch_stk.length) :
    loadVal m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_stk[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_l h fun h => fs_ld_l h fun h => fs_ld_l h fun h =>
    fs_ld_l h fun h => fs_ld_r (by decide) hi h

private theorem sub_ld_wvec {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {rp : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : SubMem hp h vs rp R m) (hi : i < vs.watch_vec.length) :
    loadVal m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_vec[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_l h fun h => fs_ld_l h fun h => fs_ld_l h fun h =>
    fs_ld_l h fun h => fs_ld_l h fun h => fs_ld_r (by decide) hi h

private theorem sub_ld_w2 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {rp : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : SubMem hp h vs rp R m) (hi : i < vs.work_stk2.length) :
    loadVal m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.work_stk2[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_l h fun h => fs_ld_l h fun h => fs_ld_l h fun h =>
    fs_ld_l h fun h => fs_ld_l h fun h => fs_ld_l h fun h => fs_ld_r (by decide) hi h

private theorem fl_ld_w2 {hp : BitVec 64} {h : FullHdr} {w2 wv ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : FlMem hp h w2 wv ws R m) (hi : i < w2.length) :
    loadVal m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) = some (w2[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_l h fun h => loadVal_array (by decide) hi h

private theorem fl_ld_wvec {hp : BitVec 64} {h : FullHdr} {w2 wv ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : FlMem hp h w2 wv ws R m) (hi : i < wv.length) :
    loadVal m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (wv[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_l h fun h => fs_ld_r (by decide) hi h

private theorem fl_st_wvec {hp : BitVec 64} {h : FullHdr} {w2 wv ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (v : BitVec 32) (hm : FlMem hp h w2 wv ws R m)
    (hi : i < wv.length) :
    storeOk m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) ∧
    FlMem hp h w2 (wv.set i v) ws R
      (storeMem m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  fs_mid_st hm fun h => fs_st_l h fun h => fs_st_r v (by decide) hi h

private theorem fl_ld_wstk {hp : BitVec 64} {h : FullHdr} {w2 wv ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (hm : FlMem hp h w2 wv ws R m) (hi : i < ws.length) :
    loadVal m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) = some (ws[i]'hi) :=
  fs_mid_ld hm fun h => fs_ld_r (by decide) hi h

private theorem fl_st_wstk {hp : BitVec 64} {h : FullHdr} {w2 wv ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {i : Nat} (v : BitVec 32) (hm : FlMem hp h w2 wv ws R m)
    (hi : i < ws.length) :
    storeOk m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) ∧
    FlMem hp h w2 wv (ws.set i v) R
      (storeMem m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  fs_mid_st hm fun h => fs_st_r v (by decide) hi h

private theorem fl_ld_wusable {hp : BitVec 64} {h : FullHdr} {w2 wv ws : List (BitVec 32)}
    {R : Mem 64 → Prop} (hm : FlMem hp h w2 wv ws R m) :
    loadVal m i64 (hp + 464#64) = some h.wusable :=
  fs_ld_l hm fun h1 => fs_ld_l h1 fun hh => by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes 464 8 (hbl.symm ▸ (by decide)) (hbl.symm ▸ (by decide))
    rw [FullHdr.slice_wusable h] at hsp
    have hm1 : bytes hp h.toBytes _ := hh
    rw [hsp] at hm1; exact loadVal_cell64 hm1

private theorem fl_st_wusable {hp : BitVec 64} {h : FullHdr} {w2 wv ws : List (BitVec 32)}
    {R : Mem 64 → Prop} (v : BitVec 64) (hm : FlMem hp h w2 wv ws R m) :
    storeOk m i64 (hp + 464#64) ∧
    FlMem hp (h.set_wusable v) w2 wv ws R (storeMem m i64 (hp + 464#64) v) :=
  fs_st_l hm fun h1 => fs_st_l h1 fun hh => by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes 464 8 (hbl.symm ▸ (by decide)) (hbl.symm ▸ (by decide))
    rw [FullHdr.slice_wusable h] at hsp
    have hm1 : bytes hp h.toBytes _ := hh
    rw [hsp] at hm1; have hr := store_cell64 v hm1
    refine ⟨hr.1, ?_⟩; show bytes hp (h.set_wusable v).toBytes _
    rw [← FullHdr.set_wusable_toBytes h v,
      bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) 464 8
        (hbl.symm ▸ (by decide)) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
    exact hr.2

private theorem fs_wp_ld32 {arr idx : BitVec 64} {i : Nat} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]} (hi : idx.toNat = i)
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
      .let_ ⟨.add i64, (.var arr, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (addr := arr + idx * 4#64) rfl (by rw [fs_addr_u64, hi]; exact hl) hk

private theorem fs_wp_ld32u {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, (.imm 4, ()))⟩ fun a =>
      .let_ ⟨.add i64, (.var arr, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| fs_wp_ld32 (fs_z32_64 idx) hl hk

private theorem fs_wp_st32 {arr idx : BitVec 64} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [i64]} {P : Mem 64 → Prop} (hv : v.val = val)
    (hs : storeOk m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) val))
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
      .let_ ⟨.add i64, (.var arr, (.var a.1, ()))⟩ fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨(fs_addr_u64 arr idx).symm ▸ hs.1, hk _ (hv ▸ (fs_addr_u64 arr idx).symm ▸ hs.2)⟩

private theorem fs_wp_ld8u {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : BitVec 8 → Expr Val Cont [i64]}
    (hl : loadVal m i8 (arr + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
      .let_ ⟨.add i64, (.var arr, (.var z.1, ()))⟩ fun p => .load i8 (.var p.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (fs_addr_i8 arr idx ▸ hl) hk

private theorem fs_wp_cmp0 {op : CmpOp} {v : BitVec 8} {t e : Expr Val Cont [i64]}
    (hT : wp Γ Q X t m) (hF : wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z =>
      .let_ ⟨.sext 8 32, (.var v, ())⟩ fun sv =>
      .let_ ⟨.sext 8 32, (.var z.1, ())⟩ fun sz =>
      .let_ ⟨.cmp op i32, (.var sv.1, (.var sz.1, ()))⟩ fun c => .jnz (.var c.1) t e) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem fs_wp_lm0 {v : BitVec 8} {t e : Expr Val Cont [i64]}
    (hT : wp Γ Q X t m) (hF : wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z =>
      .let_ ⟨.zext 8 32, (.var v, ())⟩ fun sv =>
      .let_ ⟨.zext 8 32, (.var z.1, ())⟩ fun sz =>
      .let_ ⟨.cmp .eq i32, (.var sv.1, (.var sz.1, ()))⟩ fun c => .jnz (.var c.1) t e) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_cmp_eq rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem fs_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem fs_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem fs_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem fs_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem fs_jnz_and_ne0 {v mask : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : (v &&& mask) ≠ 0#32 → wp Γ Q X e₁ m) (hF : (v &&& mask) = 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.and i32, (.var v, (.imm mask, ()))⟩ fun a =>
      .let_ ⟨.cmp .ne i32, (.var a.1, (.imm 0, ()))⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem fs_sub_find_wp (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs vs_j : ArrVals}
    {R' : Mem 64 → Prop} {hp : BitVec 64} {l : Val i32} {k : Val i32 → Expr Val Cont [i64]}
    (hst_j : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j)
    (hne_j : ∀ b, b ≠ .repr → vs_j b = vs b)
    (hl_lt : l.toNat < 2 * h.cur_vars.toNat) (hm_j : SubMem hp h vs vs_j.repr R' m)
    (hk : ∀ (r : Val i32) (vs_r : ArrVals) (mr : Mem 64),
      r.toNat < 2 * h.cur_vars.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_r →
      (∀ b, b ≠ .repr → vs_r b = vs b) → SubMem hp h vs vs_r.repr R' mr →
      wp Γ Q X (k r) mr) :
    wp Γ Q X (fs_find_fast_expr h.repr l k) m := by
  have hrp_j : vs_j.repr.length = 2 * h.max_vars.toNat := hst_j.arr_lens .repr (by decide)
  refine fs_find_fast_wp Γ hFind hst_j.repr_inv hl_lt (fs_sub_pull_repr hm_j)
    fun r repr_r mr hrl_r hrepr_r hr_lt _ hmr => ?_
  let vs_r := vs_j.set .repr repr_r
  have hst_r := fs_coreState_set_repr hst_j (hrl_r.trans hrp_j) hrepr_r
  have hne_r : ∀ b, b ≠ .repr → vs_r b = vs b := fun b hb =>
    (ArrVals.get_set_ne vs_j hb repr_r).trans (hne_j b hb)
  have hmr' : SubMem hp h vs vs_r.repr R' mr := by
    have hself : vs_r.repr = repr_r := ArrVals.get_set_self vs_j .repr repr_r
    rw [hself]; exact fs_sub_push_repr hmr
  exact hk r vs_r mr hr_lt hst_r hne_r hmr'

end Kit

/-! ## 2. Inner Candidate Literal-Check Loop (`fs_sub_dj_wp`) -/

@[expose] public noncomputable def fs_sub_dj_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark : V i64) (dref dsz : V i32)
    (Jdj_ex : L [.bool, i32]) : Expr V L [i64] :=
  let ldVal (lit : V i32) (k : V i8 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var lit, ())⟩ fun z =>
    .let_ ⟨.add i64, (.var pVals, (.var z.1, ()))⟩ fun p => .load i8 (.var p.1) k
  let cmp0 (op : CmpOp) (v : V i8) (t e : Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun z => .let_ ⟨.sext 8 32, (.var v, ())⟩ fun sv =>
    .let_ ⟨.sext 8 32, (.var z.1, ())⟩ fun sz =>
    .let_ ⟨.cmp op i32, (.var sv.1, (.var sz.1, ()))⟩ fun c => .jnz (.var c.1) t e
  .group (sig := [[i32]]) (fun Jdj => .cons (fun dj =>
    .let_ ⟨.cmp .ult i32, (.var dj.1, (.var dsz, ()))⟩ fun pj1 =>
    .jnz (.var pj1.1)
      (.let_ ⟨.zext 32 64, (.var dref, ())⟩ fun pj2 =>
       .let_ ⟨.add i64, (.var pj2.1, (.imm 3, ()))⟩ fun pj3 =>
       .let_ ⟨.zext 32 64, (.var dj.1, ())⟩ fun pj4 =>
       .let_ ⟨.add i64, (.var pj3.1, (.var pj4.1, ()))⟩ fun pj5 =>
       .let_ ⟨.mul i64, (.var pj5.1, (.imm 4, ()))⟩ fun pja =>
       .let_ ⟨.add i64, (.var pArena, (.var pja.1, ()))⟩ fun pjb =>
       .load i32 (.var pjb.1) fun ol => ldVal ol fun ov =>
       cmp0 .sgt ov (.jump Jdj_ex (.imm false, (.var dj.1, ())))
         (.group (sig := [[.bool]]) (fun Jdo => .cons (fun _ =>
            .let_ ⟨.add i32, (.var dj.1, (.imm 1, ()))⟩ fun pdj1 =>
            .jump Jdj.1 (.var pdj1.1, ())) .nil) fun Jdo =>
          cmp0 .eq ov
            (fs_find_fast_expr pRepr ol fun ro =>
             ldVal ro fun rov => cmp0 .sgt rov (.jump Jdj_ex (.imm false, (.var dj.1, ())))
               (cmp0 .eq rov
                 (.let_ ⟨.zext 32 64, (.var ro, ())⟩ fun pj28 =>
                  .let_ ⟨.add i64, (.var pLitMark, (.var pj28.1, ()))⟩ fun pj29 =>
                  .load i8 (.var pj29.1) fun rlm =>
                  .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun pj30 =>
                  .let_ ⟨.zext 8 32, (.var rlm, ())⟩ fun pj31 =>
                  .let_ ⟨.zext 8 32, (.var pj30.1, ())⟩ fun pj32 =>
                  .let_ ⟨.cmp .eq i32, (.var pj31.1, (.var pj32.1, ()))⟩ fun pj33 =>
                  .jnz (.var pj33.1) (.jump Jdj_ex (.imm false, (.var dj.1, ())))
                    (.jump Jdo.1 (.imm true, ())))
                 (.jump Jdo.1 (.imm true, ()))))
            (.jump Jdo.1 (.imm true, ()))))
      (.jump Jdj_ex (.imm true, (.var dj.1, ())))) .nil) fun Jdj => .jump Jdj.1 (.imm 0, ())

private theorem fs_sub_dj_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs vs_d : ArrVals}
    {R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {md_in : Mem 64} {hp : BitVec 64}
    {dref dsz : Val i32} {Jdj_ex : Cont [.bool, i32]}
    (hst_d : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_d)
    (hne_d : ∀ b, b ≠ .repr → vs_d b = vs b)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hvl_len : vs.values.length = 2 * h.max_vars.toNat)
    (hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hdref_ref : dref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng_d : arenaClauseGarb vs.arena dref.toNat = false)
    (hdsz_eq : arenaClauseSize vs.arena dref.toNat = dsz.toNat)
    (hm_in : SubMem hp h vs vs_d.repr R' md_in)
    (hJ : ∀ (dok : Bool) (dj : Val i32) (vs' : ArrVals) (md' : Mem 64),
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs' →
      (∀ b, b ≠ .repr → vs' b = vs b) → SubMem hp h vs vs'.repr R' md' →
      Jdj_ex (dok, dj, ()) md') :
    wp Γ Q X (fs_sub_dj_expr h.repr h.arena h.values h.lit_mark dref dsz Jdj_ex) md_in := by
  have hac : h.arena_cap.toNat < 2 * 2 ^ 28 := hst_d.core.bounds.arena_cap_lt
  have hcv_le := hst_d.core.bounds.cur_vars_le
  have hdr_z : (dref.setWidth 64).toNat = dref.toNat := fs_z32_64 dref
  unfold fs_sub_dj_expr
  refine wp_loop_inv (ts := [i32])
    (fun (dj, ()) md => ∃ vs_j : ArrVals, dj.toNat ≤ dsz.toNat ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j ∧
      (∀ b, b ≠ .repr → vs_j b = vs b) ∧ SubMem hp h vs vs_j.repr R' md)
    (fun (dj, ()) _ => dsz.toNat - dj.toNat)
    (fun Jd hJd => head_wp_jump rfl rfl <|
      hJd (0#32, ()) md_in ⟨vs_d, Nat.zero_le _, hst_d, hne_d, hm_in⟩)
    (fun Jd (dj, ()) md ⟨vs_j, _, hst_j, hne_j, hm_j⟩ ihd => ?_)
  dsimp only [Blocks.get]
  refine fs_jnz_ult rfl rfl (fun (hdj_lt : dj.toNat < dsz.toNat) => ?_) (fun _ =>
    head_wp_jump rfl rfl <| hJ true dj vs_j md hst_j hne_j hm_j)
  have hdj1 : (dj + 1#32).toNat = dj.toNat + 1 :=
    fs_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hdj_lt) dsz.isLt)
  have har_j : vs_j.arena = vs.arena := hne_j .arena (by decide)
  obtain ⟨hol_arr, hol_lt⟩ := fs_k_lit_lt (p := dref.setWidth 64)
    (har_j.symm ▸ har_len) hst_j.core
    (by rw [hdr_z, har_j]; exact hdref_ref)
    (by rw [hdr_z, har_j]; exact hng_d)
    (by rw [hdr_z, har_j]; exact hdsz_eq) hdj_lt
  have hol_arr' : dref.toNat + 3 + dj.toNat < vs.arena.length := by
    rw [har_j, hdr_z] at hol_arr; exact hol_arr
  have hol_lt' : (vs.arena[dref.toNat + 3 + dj.toNat]'hol_arr').toNat < 2 * h.cur_vars.toNat := by
    simpa only [har_j, hdr_z] using hol_lt
  have hidx_n := fs_clit_idx (a := dref) (k := dj)
    (fs_lt29_lt64 (Nat.le_of_lt (har_len ▸ hol_arr')) hac)
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    fs_wp_ld32 hidx_n (sub_ld_arena hm_j hol_arr') <|
    fs_wp_ld8u (sub_ld_vals hm_j (hvl_len.symm ▸ fs_lit_lt_2mv hol_lt' hcv_le)) <|
    fs_wp_cmp0 (head_wp_jump rfl rfl <| hJ false dj vs_j md hst_j hne_j hm_j) ?_
  refine wp_join_group (ts := [.bool])
    (fun _ m1 => ∃ vs_1 : ArrVals, CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_1 ∧
      (∀ b, b ≠ .repr → vs_1 b = vs b) ∧ SubMem hp h vs vs_1.repr R' m1)
    (fun _ _ m1 ⟨vs_1, hst_1, hne_1, hm_1⟩ =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihd (dj + 1#32, ()) m1 (by dsimp only; rw [hdj1]; exact fs_sub_succ hdj_lt)
          ⟨vs_1, hdj1.symm ▸ Nat.succ_le_of_lt hdj_lt, hst_1, hne_1, hm_1⟩)
    (fun Jdo hJdo => fs_wp_cmp0
      (fs_sub_find_wp hFind hst_j hne_j hol_lt' hm_j fun ro vs_r mr hro_lt hst_r hne_r hmr' =>
        fs_wp_ld8u (sub_ld_vals hmr' (hvl_len.symm ▸ fs_lit_lt_2mv hro_lt hcv_le)) <|
        fs_wp_cmp0 (head_wp_jump rfl rfl <| hJ false dj vs_r mr hst_r hne_r hmr') <|
        fs_wp_cmp0
          (fs_wp_ld8u (sub_ld_lm hmr' (hlm_len.symm ▸ fs_lit_lt_2mv hro_lt hcv_le)) <|
           fs_wp_lm0 (head_wp_jump rfl rfl <| hJ false dj vs_r mr hst_r hne_r hmr')
             (head_wp_jump rfl rfl <| hJdo (true, ()) mr ⟨vs_r, hst_r, hne_r, hmr'⟩))
          (head_wp_jump rfl rfl <| hJdo (true, ()) mr ⟨vs_r, hst_r, hne_r, hmr'⟩))
      (head_wp_jump rfl rfl <| hJdo (true, ()) md ⟨vs_j, hst_j, hne_j, hm_j⟩))

/-! ## 3. Candidate Subsumption Loop (`fs_subsumption_wp`) -/

@[expose] public noncomputable def fs_sub_occ_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark : V i64) (dref msz cref : V i32) (cRed dRed : V .bool)
    (dMsz : V i32) (skipWp exTrue : Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  let ld32u (b : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z => ld32 b z.1 k
  let ld32o (b : V i64) (idx : V i32) (off : Nat) (k : V i32 → Expr V L [i64]) :
      Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z =>
    .let_ ⟨.add i64, (.var z.1, (.imm (BitVec.ofNat 64 off), ()))⟩ fun p => ld32 b p.1 k
  let body :=
    ld32u pArena dref fun dhdr =>
    .let_ ⟨.and i32, (.var dhdr, (.imm 524288, ()))⟩ fun pg1 =>
    .let_ ⟨.cmp .ne i32, (.var pg1.1, (.imm 0, ()))⟩ fun pg2 =>
    .jnz (.var pg2.1) skipWp
      (ld32o pArena dref 2 fun dsz =>
       .group (sig := [[.bool, i32]])
         (fun Jdj_ex => .cons (fun pdj => .jnz (.var pdj.1) exTrue skipWp) .nil)
         fun Jdj_ex =>
       fs_sub_dj_expr pRepr pArena pVals pLitMark dref dsz Jdj_ex.1)
  .let_ ⟨.cmp .ugt i32, (.var dMsz, (.var msz, ()))⟩ fun pc5 =>
  .jnz (.var pc5.1) skipWp
    (.group (sig := [[]]) (fun Jscf => .cons (fun _ =>
       .let_ ⟨.cmp .eq i32, (.var dref, (.var cref, ()))⟩ fun pc6 =>
       .jnz (.var pc6.1) skipWp body) .nil) fun Jscf =>
     .jnz (.var cRed) (.jump Jscf.1 ()) (.jnz (.var dRed) skipWp (.jump Jscf.1 ())))

private theorem fs_sub_occ_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs vs_nd : ArrVals}
    {R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mnd : Mem 64} {hp : BitVec 64}
    {dref msz cref dMsz : Val i32} {cRed dRed : Bool}
    {skipWp exTrue : Expr Val Cont [i64]}
    (hst_nd : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_nd)
    (hne_nd : ∀ b, b ≠ .repr → vs_nd b = vs b)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hvl_len : vs.values.length = 2 * h.max_vars.toNat)
    (hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (hdref_ref : dref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm_nd : SubMem hp h vs vs_nd.repr R' mnd)
    (hskip : ∀ vs_j m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j →
      (∀ b, b ≠ .repr → vs_j b = vs b) → SubMem hp h vs vs_j.repr R' m' → wp Γ Q X skipWp m')
    (hex : ∀ vs_j m', CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j →
      (∀ b, b ≠ .repr → vs_j b = vs b) → SubMem hp h vs vs_j.repr R' m' → wp Γ Q X exTrue m') :
    wp Γ Q X (fs_sub_occ_expr h.repr h.arena h.values h.lit_mark dref msz cref cRed dRed dMsz
      skipWp exTrue) mnd := by
  have har_nd : vs_nd.arena = vs.arena := hne_nd .arena (by decide)
  have hwf := hst_nd.core.witness.arena.refs_wf dref.toNat (har_nd.symm ▸ hdref_ref)
  have hd3_cap : dref.toNat + 3 ≤ h.arena_cap.toNat :=
    Nat.le_trans hwf.1 hst_nd.core.bounds.arena_len_le
  have hd_lt : dref.toNat < vs.arena.length :=
    har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hd3_cap
  have hd2_lt : dref.toNat + 2 < vs.arena.length :=
    har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hd3_cap
  have hd2_n : (dref.setWidth 64 + 2#64).toNat = dref.toNat + 2 :=
    fs_add64_2 (by
      rw [fs_z32_64]; exact fs_lt29_lt64 (Nat.le_of_lt (har_len ▸ hd2_lt))
        hst_nd.core.bounds.arena_cap_lt)
  unfold fs_sub_occ_expr
  refine fs_jnz_ugt rfl rfl (fun _ => hskip vs_nd mnd hst_nd hne_nd hm_nd) fun _ => ?_
  refine wp_join0 (fun md => md = mnd) ?_ fun Jscf hJscf =>
    head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJscf mnd rfl)) fun _ =>
      head_wp_jnz rfl (fun _ => hskip vs_nd mnd hst_nd hne_nd hm_nd)
        (fun _ => head_wp_jump rfl rfl (hJscf mnd rfl))
  rintro _ md hmd; subst md
  refine fs_jnz_eq rfl rfl (fun _ => hskip vs_nd mnd hst_nd hne_nd hm_nd) fun _ =>
    fs_wp_ld32u (sub_ld_arena hm_nd hd_lt) <|
    fs_jnz_and_ne0 (fun _ => hskip vs_nd mnd hst_nd hne_nd hm_nd) fun hgarb0 => ?_
  have hng_d : arenaClauseGarb vs.arena dref.toNat = false := fs_sub_ngarb hd_lt hgarb0
  have hdsz_eq : arenaClauseSize vs.arena dref.toNat = (vs.arena[dref.toNat + 2]'hd2_lt).toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hd2_lt, Option.getD_some]
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    fs_wp_ld32 hd2_n (sub_ld_arena hm_nd hd2_lt) ?_
  refine wp_join_group (ts := [.bool, i32])
    (fun _ mdj => ∃ vs_j : ArrVals, CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_j ∧
      (∀ b, b ≠ .repr → vs_j b = vs b) ∧ SubMem hp h vs vs_j.repr R' mdj)
    (fun _ (dok, _, ()) mdj ⟨vs_j, hst_j, hne_j, hm_j⟩ =>
      head_wp_jnz rfl (fun _ => hex vs_j mdj hst_j hne_j hm_j)
        (fun _ => hskip vs_j mdj hst_j hne_j hm_j))
    fun Jdj_ex hJdj_ex =>
      fs_sub_dj_wp Γ hFind hst_nd hne_nd har_len hvl_len hlm_len hdref_ref hng_d hdsz_eq hm_nd
        fun dok dj vs' md' hst' hne' hm' => hJdj_ex (dok, dj, ()) md' ⟨vs', hst', hne', hm'⟩

@[expose] public noncomputable def fs_sub_wp_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark pWstk tl woff wend : V i64)
    (msz cref : V i32) (cRed : V .bool) (tkInit : V i64) (subInit : V .bool)
    (Jwp_ex : L [i64, .bool, i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64, i64]]) (fun Jwp => .cons (fun pwp =>
     let exFalse := .jump Jwp_ex (.var pwp.1, (.var subInit, (.var pwp.2.1, ())))
     .let_ ⟨.cmp .ult i64, (.var pwp.2.1, (.var wend, ()))⟩ fun pn1 =>
     .jnz (.var pn1.1)
       (.let_ ⟨.cmp .ult i64, (.var pwp.1, (.var tl, ()))⟩ fun pn2 =>
        .jnz (.var pn2.1)
          (ld32 pWstk pwp.2.1 fun w0 =>
           .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pb1 =>
           .let_ ⟨.cmp .ne i32, (.var pb1.1, (.imm 0, ()))⟩ fun pb2 =>
           .jnz (.var pb2.1)
             (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1 =>
              .jump Jwp.1 (.var pwp.1, (.var pwp1.1, ())))
             (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1 =>
              .let_ ⟨.cmp .uge i64, (.var pwp1.1, (.var wend, ()))⟩ fun pb3 =>
              .jnz (.var pb3.1) exFalse
                (.let_ ⟨.add i64, (.var pwp.2.1, (.imm 1, ()))⟩ fun pwp1b =>
                 ld32 pWstk pwp1b.1 fun dref =>
                 .let_ ⟨.add i64, (.var pwp.2.1, (.imm 2, ()))⟩ fun pwp2 =>
                 .let_ ⟨.add i64, (.var pwp.1, (.imm 1, ()))⟩ fun ptk1 =>
                 .let_ ⟨.and i32, (.var w0, (.imm 1073741824, ()))⟩ fun pr1 =>
                 .let_ ⟨.cmp .ne i32, (.var pr1.1, (.imm 0, ()))⟩ fun d_red =>
                 .let_ ⟨.and i32, (.var w0, (.imm 536870911, ()))⟩ fun d_msz =>
                 fs_sub_occ_expr pRepr pArena pVals pLitMark dref msz cref cRed d_red.1 d_msz.1
                   (.jump Jwp.1 (.var ptk1.1, (.var pwp2.1, ())))
                   (.jump Jwp_ex (.var ptk1.1, (.imm true, (.var pwp2.1, ())))))))
          exFalse) exFalse) .nil)
  fun Jwp => .jump Jwp.1 (.var tkInit, (.var woff, ()))

private theorem fs_sub_wp_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs vs_s : ArrVals}
    {R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {ms : Mem 64} {hp : BitVec 64}
    {tl woff wend tkInit : Val i64} {rk msz cref : Val i32} {cRed subInit : Bool}
    {Jwp_ex : Cont [i64, .bool, i64]}
    (hst_s : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_s)
    (hne_s : ∀ b, b ≠ .repr → vs_s b = vs b)
    (hws_len : vs.watch_stk.length = h.wcap.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hvl_len : vs.values.length = 2 * h.max_vars.toNat)
    (hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat)
    (_hrk_lt : rk.toNat < 2 * h.cur_vars.toNat)
    (htk_le : tkInit.toNat ≤ tl.toNat)
    (hwoff_le : woff.toNat ≤ wend.toNat)
    (hwend_le : wend.toNat ≤ h.wcap.toNat)
    (hsl0 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      rk.toNat woff.toNat (wend.toNat - woff.toNat))
    (hm_s : SubMem hp h vs vs_s.repr R' ms)
    (hJwp_ex : ∀ (tk_n' : Val i64) (sub_n' : Bool) (wp' : Val i64) (vs_ne : ArrVals)
      (m' : Mem 64), tk_n'.toNat ≤ tl.toNat →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_ne →
      (∀ b, b ≠ .repr → vs_ne b = vs b) → SubMem hp h vs vs_ne.repr R' m' →
      Jwp_ex (tk_n', sub_n', wp', ()) m') :
    wp Γ Q X (fs_sub_wp_expr h.repr h.arena h.values h.lit_mark h.watch_stk tl woff wend
      msz cref cRed tkInit subInit Jwp_ex) ms := by
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hst_s.core.bounds.wcap_lt
  unfold fs_sub_wp_expr
  refine wp_loop_inv (ts := [i64, i64])
    (fun (tk_n, wp, ()) mnd => ∃ vs_nd : ArrVals,
      tk_n.toNat ≤ tl.toNat ∧ woff.toNat ≤ wp.toNat ∧ wp.toNat ≤ wend.toNat ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        rk.toNat wp.toNat (wend.toNat - wp.toNat) ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_nd ∧
      (∀ b, b ≠ .repr → vs_nd b = vs b) ∧ SubMem hp h vs vs_nd.repr R' mnd)
    (fun (_, wp, ()) _ => wend.toNat - wp.toNat)
    (fun Jwp hJwp => head_wp_jump rfl rfl <| hJwp (tkInit, woff, ()) ms
      ⟨vs_s, htk_le, Nat.le_refl _, hwoff_le, hsl0, hst_s, hne_s, hm_s⟩)
    (fun Jwp (tk_n, wp, ()) mnd
      ⟨vs_nd, htkn_le, hwp_lo, hwp_le, hsl_nd, hst_nd, hne_nd, hm_nd⟩ ihnd => ?_)
  dsimp only [Blocks.get]
  refine fs_jnz_ult rfl rfl (fun (hwp_lt : wp.toNat < wend.toNat) => ?_) (fun _ =>
    head_wp_jump rfl rfl <| hJwp_ex tk_n subInit wp vs_nd mnd htkn_le hst_nd hne_nd hm_nd)
  refine fs_jnz_ult rfl rfl (fun (htkn_lt : tk_n.toNat < tl.toNat) => ?_) (fun _ =>
    head_wp_jump rfl rfl <| hJwp_ex tk_n subInit wp vs_nd mnd htkn_le hst_nd hne_nd hm_nd)
  have htkn1 : (tk_n + 1#64).toNat = tk_n.toNat + 1 :=
    fs_add64_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htkn_lt) tl.isLt)
  have hwp_ws : wp.toNat < vs.watch_stk.length := hws_len.symm ▸ Nat.lt_of_lt_of_le hwp_lt hwend_le
  have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 :=
    fs_add64_1 (fs_lt29_lt64 (Nat.le_trans (Nat.succ_le_of_lt hwp_lt) hwend_le) hwc)
  refine fs_wp_ld32 rfl (sub_ld_wstk hm_nd hwp_ws) <|
    fs_jnz_and_ne0 (fun hmsb => ?_) (fun hw0_z => ?_)
  · have hrest := (denseSlice_step_bin hsl_nd (Nat.sub_pos_of_lt hwp_lt)
      (List.getElem?_eq_getElem hwp_ws) hmsb).2.2.2
    rw [Nat.sub_sub] at hrest
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihnd (tk_n, wp + 1#64, ()) mnd (by dsimp only; rw [hwp1]; exact fs_sub_succ hwp_lt)
        ⟨vs_nd, htkn_le, hwp1.symm ▸ Nat.le_succ_of_le hwp_lo, hwp1.symm ▸ Nat.succ_le_of_lt hwp_lt,
          hwp1.symm ▸ hrest, hst_nd, hne_nd, hm_nd⟩
  · obtain ⟨dref', h2le, hdref', _, _, hdref_ref, hsl_rest⟩ :=
      denseSlice_step_occ hsl_nd (Nat.sub_pos_of_lt hwp_lt) (List.getElem?_eq_getElem hwp_ws) hw0_z
    have hwp2_le : wp.toNat + 2 ≤ wend.toNat := fs_add2_le hwp_le h2le
    have hwp1_ws : wp.toNat + 1 < vs.watch_stk.length :=
      hws_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hwp2_le hwend_le)
    have hwp2 : (wp + 2#64).toNat = wp.toNat + 2 :=
      fs_add64_2 (fs_lt29_lt64 (Nat.le_trans hwp2_le hwend_le) hwc)
    have hdref_eq : dref' = vs.watch_stk[wp.toNat + 1]'hwp1_ws :=
      Option.some.inj (hdref'.symm.trans (List.getElem?_eq_getElem hwp1_ws))
    rw [Nat.sub_sub] at hsl_rest
    refine head_wp_add rfl rfl <| fs_jnz_uge rfl rfl
      (fun _ => head_wp_jump rfl rfl <|
        hJwp_ex tk_n subInit wp vs_nd mnd htkn_le hst_nd hne_nd hm_nd)
      fun _ => head_wp_add rfl rfl <|
        fs_wp_ld32 hwp1 (sub_ld_wstk hm_nd hwp1_ws) <|
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_and rfl rfl <|
        head_wp_cmp_ne rfl rfl <| head_wp_and rfl rfl ?_
    refine fs_sub_occ_wp Γ hFind hst_nd hne_nd har_len hvl_len hlm_len
      (hdref_eq ▸ hdref_ref) hm_nd ?_ ?_
    · intro vs_j m' hst_j hne_j hm'
      exact head_wp_jump rfl rfl <| ihnd (tk_n + 1#64, wp + 2#64, ()) m'
        (by dsimp only; rw [hwp2]; exact fs_sub_add2 hwp2_le)
        ⟨vs_j, htkn1.symm ▸ Nat.succ_le_of_lt htkn_lt,
          hwp2.symm ▸ Nat.le_trans hwp_lo (Nat.le_add_right _ _), hwp2.symm ▸ hwp2_le,
          hwp2.symm ▸ hsl_rest, hst_j, hne_j, hm'⟩
    · intro vs_j m' hst_j hne_j hm'
      exact head_wp_jump rfl rfl <| hJwp_ex (tk_n + 1#64) true (wp + 2#64) vs_j m'
        (htkn1.symm ▸ Nat.succ_le_of_lt htkn_lt) hst_j hne_j hm'

@[expose] public noncomputable def fs_subsumption_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark _pTmp pW2 pWvec pWstk tl tk2p1 : V i64)
    (msz cref csz : V i32) (cRed : V .bool)
    (kExit : Tup V [i64, i32, i32, i32, .bool] → Expr V L [i64]) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  let ld32u (b : V i64) (idx : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun z => ld32 b z.1 k
  .group (sig := [[i64, i32, i32, i32, .bool]]) (fun Js5 => .cons (fun p72 =>
    .group (sig := [[]]) (fun Js6 => .cons (fun _ => kExit p72) .nil) fun Js6 =>
    .let_ ⟨.cmp .ult i32, (.var p72.2.1, (.var csz, ()))⟩ fun pc1 => .jnz (.var pc1.1)
      (.jnz (.var p72.2.2.2.2.1) (.jump Js6.1 ())
        (.let_ ⟨.cmp .ult i64, (.var p72.1, (.var tl, ()))⟩ fun pc2 => .jnz (.var pc2.1)
           (.let_ ⟨.zext 32 64, (.var cref, ())⟩ fun pj2 =>
            .let_ ⟨.add i64, (.var pj2.1, (.imm 3, ()))⟩ fun pj3 =>
            .let_ ⟨.zext 32 64, (.var p72.2.1, ())⟩ fun pj4 =>
            .let_ ⟨.add i64, (.var pj3.1, (.var pj4.1, ()))⟩ fun pj5 =>
            ld32 pArena pj5.1 fun lk =>
            fs_find_fast_expr pRepr lk fun rk =>
            ld32u pW2 rk fun cnt =>
            .group (sig := [[i32, i32]]) (fun Jlr => .cons (fun plr =>
               .group (sig := [[i64, .bool]]) (fun Jcnt => .cons (fun pcnt =>
                  .let_ ⟨.add i32, (.var p72.2.1, (.imm 1, ()))⟩ fun pki1 =>
                  .jump Js5.1 (.var pcnt.1, (.var pki1.1, (.var plr.1, (.var plr.2.1,
                    (.var pcnt.2.1, ())))))) .nil) fun Jcnt =>
               .let_ ⟨.cmp .ugt i32, (.var cnt, (.imm 0, ()))⟩ fun pgz => .jnz (.var pgz.1)
                 (.let_ ⟨.zext 32 64, (.var rk, ())⟩ fun pw1 =>
                  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun pw2 =>
                  .let_ ⟨.shl i64, (.var pw1.1, (.var pw2.1, ()))⟩ fun pw3 =>
                  ld32 pWvec pw3.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
                  .let_ ⟨.zext 32 64, (.var rk, ())⟩ fun pw4 =>
                  .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun pw5 =>
                  .let_ ⟨.shl i64, (.var pw4.1, (.var pw5.1, ()))⟩ fun pw6 =>
                  .let_ ⟨.add i64, (.var pw6.1, (.imm 1, ()))⟩ fun pw7 =>
                  ld32 pWvec pw7.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
                  .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
                  .group (sig := [[i64, .bool, i64]]) (fun Jwp_ex => .cons (fun pex =>
                     .jump Jcnt.1 (.var pex.1, (.var pex.2.1, ()))) .nil) fun Jwp_ex =>
                  fs_sub_wp_expr pRepr pArena pVals pLitMark pWstk tl woff.1 wend.1
                    msz cref cRed p72.1 p72.2.2.2.2.1 Jwp_ex.1)
                 (.jump Jcnt.1 (.var p72.1, (.var p72.2.2.2.2.1, ())))) .nil)
            fun Jlr => .let_ ⟨.cmp .ult i32, (.var cnt, (.var p72.2.2.2.1, ()))⟩ fun pl1 =>
              .jnz (.var pl1.1) (.jump Jlr.1 (.var rk, (.var cnt, ())))
                (.jump Jlr.1 (.var p72.2.2.1, (.var p72.2.2.2.1, ()))))
           (.jump Js6.1 ())))
      (.jump Js6.1 ())) .nil)
  fun Js5 =>
    .jump Js5.1 (.var tk2p1, (.imm 0, (.imm 4294967295, (.imm 4294967295, (.imm false, ())))))

public theorem fs_subsumption_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mk : Mem 64} {hp : BitVec 64}
    {tl tk2p1 : Val i64} {msz cref csz : Val i32} {cRed : Val .bool}
    {kExit : Tup Val [i64, i32, i32, i32, .bool] → Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htkk_le : tk2p1.toNat ≤ tl.toNat)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng_c : arenaClauseGarb vs.arena cref.toNat = false)
    (hcsz_eq : arenaClauseSize vs.arena cref.toNat = csz.toNat)
    (hm_k : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mk)
    (hk : ∀ (tk_k : Val i64) (ki lr lcnt : Val i32) (sub_k : Bool) (vs_cl : ArrVals)
      (m_cl : Mem 64), tk_k.toNat ≤ tl.toNat →
      (lr = 0xFFFFFFFF#32 ∨ lr.toNat < 2 * h.cur_vars.toNat) →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_cl →
      (∀ b, b ≠ .repr → vs_cl b = vs b) →
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs_cl ⋆ R) m_cl →
      wp Γ Q X (kExit (tk_k, ki, lr, lcnt, sub_k, ())) m_cl) :
    wp Γ Q X (fs_subsumption_expr h.repr h.arena h.values h.lit_mark h.tmp_lits h.work_stk2
      h.watch_vec h.watch_stk tl tk2p1 msz cref csz cRed kExit) mk := by
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hst.core.bounds.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hst.core.bounds.wcap_lt
  have hac : h.arena_cap.toNat < 2 * 2 ^ 28 := hst.core.bounds.arena_cap_lt
  have hcv_le := hst.core.bounds.cur_vars_le
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hst.arr_lens .work_stk2 (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hst.arr_lens .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hst.arr_lens .watch_stk (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hst.arr_lens .values (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst.arr_lens .lit_mark (by decide)
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := fs_z32_64 cref
  have hdw := fs_dw_of_core hst.core
  rw [fs_carve_subsumption] at hm_k
  let R' := ArrSet h (congFwdSubsumeArrs.filter
    (· ∉ [.tmp_lits, .work_stk2, .watch_vec, .watch_stk,
          .arena, .values, .repr, .lit_mark])) vs ⋆ R
  have hm_k' : SubMem hp h vs vs.repr R' mk := fs_unpack hm_k
  clear hm_k
  have packMem : ∀ (vs_x : ArrVals) (mx : Mem 64), (∀ b, b ≠ .repr → vs_x b = vs b) →
      SubMem hp h vs vs_x.repr R' mx →
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs_x ⋆ R) mx := by
    intro vs_x mx hne hmx_p
    have hrest : ArrSet h (congFwdSubsumeArrs.filter
        (· ∉ [.tmp_lits, .work_stk2, .watch_vec, .watch_stk,
              .arena, .values, .repr, .lit_mark])) vs_x =
        ArrSet h (congFwdSubsumeArrs.filter
          (· ∉ [.tmp_lits, .work_stk2, .watch_vec, .watch_stk,
                .arena, .values, .repr, .lit_mark])) vs :=
      ArrSet.congr_vals fun a ha => by
        have hf := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf
        exact hne a fun he => hf (by subst he; decide)
    rw [fs_carve_subsumption, hrest]
    have ht : vs_x.tmp_lits = vs.tmp_lits := hne .tmp_lits (by decide)
    have hw2 : vs_x.work_stk2 = vs.work_stk2 := hne .work_stk2 (by decide)
    have hwv : vs_x.watch_vec = vs.watch_vec := hne .watch_vec (by decide)
    have hws : vs_x.watch_stk = vs.watch_stk := hne .watch_stk (by decide)
    have har : vs_x.arena = vs.arena := hne .arena (by decide)
    have hvl : vs_x.values = vs.values := hne .values (by decide)
    have hlm : vs_x.lit_mark = vs.lit_mark := hne .lit_mark (by decide)
    rw [ht, hw2, hwv, hws, har, hvl, hlm]
    exact fs_pack hmx_p
  unfold fs_subsumption_expr
  refine wp_loop_inv (ts := [i64, i32, i32, i32, .bool])
    (fun (tk_k, ki, lr, _lcnt, _sub_k, ()) mk_s => ∃ vs_s : ArrVals, ki.toNat ≤ csz.toNat ∧
      tk_k.toNat ≤ tl.toNat ∧ (lr = 0xFFFFFFFF#32 ∨ lr.toNat < 2 * h.cur_vars.toNat) ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_s ∧
      (∀ b, b ≠ .repr → vs_s b = vs b) ∧ SubMem hp h vs vs_s.repr R' mk_s)
    (fun (_, ki, _, _, _, ()) _ => csz.toNat - ki.toNat)
    (fun Js5 hJs5 => head_wp_jump rfl rfl <|
      hJs5 (tk2p1, 0#32, 4294967295#32, 4294967295#32, false, ()) mk
        ⟨vs, Nat.zero_le _, htkk_le, Or.inl rfl, hst, fun _ _ => rfl, hm_k'⟩)
    (fun Js5 (tk_k, ki, lr, lcnt, sub_k, ()) mk_s
      ⟨vs_s, _, htkk_le, hlr_ok, hst_s, hne_s, hm_s⟩ ihsub => ?_)
  dsimp only [Blocks.get]
  refine wp_join0 (fun m_cl => ∃ vs_cl : ArrVals, tk_k.toNat ≤ tl.toNat ∧
      (lr = 0xFFFFFFFF#32 ∨ lr.toNat < 2 * h.cur_vars.toNat) ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_cl ∧
      (∀ b, b ≠ .repr → vs_cl b = vs b) ∧ SubMem hp h vs vs_cl.repr R' m_cl)
    (fun _ m_cl ⟨vs_cl, ht1, ht2, hst_cl, hne_cl, hm_cl⟩ =>
      hk tk_k ki lr lcnt sub_k vs_cl m_cl ht1 ht2 hst_cl hne_cl (packMem vs_cl m_cl hne_cl hm_cl))
    fun Js6 hJs6 => ?_
  have exS : wp Γ Q X (.jump Js6 ()) mk_s :=
    head_wp_jump rfl rfl <| hJs6 mk_s ⟨vs_s, htkk_le, hlr_ok, hst_s, hne_s, hm_s⟩
  refine fs_jnz_ult rfl rfl (fun (hki_lt : ki.toNat < csz.toNat) => ?_) (fun _ => exS)
  refine head_wp_jnz rfl (fun _ => exS) fun _ => fs_jnz_ult rfl rfl (fun _ => ?_) (fun _ => exS)
  have hki1 : (ki + 1#32).toNat = ki.toNat + 1 :=
    fs_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hki_lt) csz.isLt)
  have har_s : vs_s.arena = vs.arena := hne_s .arena (by decide)
  obtain ⟨hlk_arr, hlk_lt⟩ := fs_k_lit_lt (p := cref.setWidth 64)
    (har_s.symm ▸ har_len) hst_s.core
    (by rw [hcr_z, har_s]; exact hcr_ref)
    (by rw [hcr_z, har_s]; exact hng_c)
    (by rw [hcr_z, har_s]; exact hcsz_eq) hki_lt
  have hlk_arr' : cref.toNat + 3 + ki.toNat < vs.arena.length := by
    rw [har_s, hcr_z] at hlk_arr; exact hlk_arr
  have hlk_lt' : (vs.arena[cref.toNat + 3 + ki.toNat]'hlk_arr').toNat < 2 * h.cur_vars.toNat := by
    simpa only [har_s, hcr_z] using hlk_lt
  have hidx_n := fs_clit_idx (a := cref) (k := ki)
    (fs_lt29_lt64 (Nat.le_of_lt (har_len ▸ hlk_arr')) hac)
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    fs_wp_ld32 hidx_n (sub_ld_arena hm_s hlk_arr') <|
    fs_sub_find_wp hFind hst_s hne_s hlk_lt' hm_s fun rk vs_r mr hrk_lt hst_r hne_r hmr' =>
    fs_wp_ld32u (sub_ld_w2 hmr' (hw2_len.symm ▸ fs_lit_lt_2mv hrk_lt hcv_le)) ?_
  refine wp_join_group (ts := [i32, i32])
    (fun (lr', _, ()) mlr => mlr = mr ∧ (lr' = 0xFFFFFFFF#32 ∨ lr'.toNat < 2 * h.cur_vars.toNat))
    (fun _ (lr', lcnt', ()) mlr ⟨hmlr, hlr'_ok⟩ => by
      subst mlr
      refine wp_join_group (ts := [i64, .bool])
        (fun (tk_n', _, ()) mcnt => ∃ vs_ne : ArrVals, tk_n'.toNat ≤ tl.toNat ∧
          CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_ne ∧
          (∀ b, b ≠ .repr → vs_ne b = vs b) ∧ SubMem hp h vs vs_ne.repr R' mcnt)
        (fun _ (tk_n', sub_n', ()) mcnt ⟨vs_ne, htkn', hst_ne, hne_ne, hm_ne⟩ =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ihsub (tk_n', ki + 1#32, lr', lcnt', sub_n', ()) mcnt
              (by dsimp only; rw [hki1]; exact fs_sub_succ hki_lt)
              ⟨vs_ne, hki1.symm ▸ Nat.succ_le_of_lt hki_lt, htkn', hlr'_ok, hst_ne, hne_ne, hm_ne⟩)
        fun Jcnt hJcnt => fs_jnz_ugt rfl rfl (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl <| hJcnt (tk_k, sub_k, ()) mr
            ⟨vs_r, htkk_le, hst_r, hne_r, hmr'⟩)
      have hbd_r := hdw.layout.bounds rk.toNat hrk_lt
      have hwv1 : 2 * rk.toNat + 1 < vs.watch_vec.length :=
        hwv_len.symm ▸ fs_2l1_lt_4mv hrk_lt hcv_le
      have hwv0 : 2 * rk.toNat < vs.watch_vec.length := Nat.lt_of_succ_lt hwv1
      have h4mv_64 : 4 * h.max_vars.toNat < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide)
      have hrk_wv0 : ((rk.setWidth 64) <<< (1 : Nat)).toNat = 2 * rk.toNat := by
        rw [fs_shl1_64 (by rw [fs_z32_64]; exact Nat.lt_trans (hwv_len ▸ hwv0) h4mv_64), fs_z32_64]
      have hrk_wv1 : (((rk.setWidth 64) <<< (1 : Nat)) + 1#64).toNat = 2 * rk.toNat + 1 := by
        rw [fs_shl1_add1 (by rw [fs_z32_64]; exact Nat.lt_trans (hwv_len ▸ hwv1) h4mv_64),
          fs_z32_64]
      have hwoff_n := fs_wvec_off hwv0
      have hwsz_n := fs_wvec_sz hwv1
      have hsum_wcap : watchOff vs.watch_vec rk.toNat + watchSize vs.watch_vec rk.toNat ≤
          h.wcap.toNat := Nat.le_trans hbd_r hst_r.core.bounds.wlen_le
      have hwend_n : ((vs.watch_vec[2 * rk.toNat]'hwv0).setWidth 64 +
          (vs.watch_vec[2 * rk.toNat + 1]'hwv1).setWidth 64).toNat =
          watchOff vs.watch_vec rk.toNat + watchSize vs.watch_vec rk.toNat := by
        rw [fs_add64 (by rw [hwoff_n, hwsz_n]; exact fs_lt29_lt64 hsum_wcap hwc), hwoff_n, hwsz_n]
      refine head_wp_zext rfl (by decide) <| head_wp_sext_lit (by decide) rfl <|
        head_wp_shl_imm rfl rfl <|
        fs_wp_ld32 hrk_wv0 (sub_ld_wvec hmr' hwv0) <|
        head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
        head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm rfl rfl <| head_wp_add rfl rfl <|
        fs_wp_ld32 hrk_wv1 (sub_ld_wvec hmr' hwv1) <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
      refine wp_join_group (ts := [i64, .bool, i64])
        (fun (tk_n', _, _, ()) mwp_e => ∃ vs_ne : ArrVals, tk_n'.toNat ≤ tl.toNat ∧
          CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs_ne ∧
          (∀ b, b ≠ .repr → vs_ne b = vs b) ∧ SubMem hp h vs vs_ne.repr R' mwp_e)
        (fun _ (tk_n', sub_n', _, ()) mwp_e h =>
          head_wp_jump rfl rfl <| hJcnt (tk_n', sub_n', ()) mwp_e h)
        fun Jwp_ex hJwp_ex =>
          fs_sub_wp_wp Γ hFind hst_r hne_r hws_len har_len hvl_len hlm_len hrk_lt htkk_le
            (by dsimp only [Arg.val]; rw [hwend_n, hwoff_n]; exact Nat.le_add_right _ _)
            (hwend_n.symm ▸ hsum_wcap)
            (by dsimp only [Arg.val]; rw [hwend_n, hwoff_n, Nat.add_sub_cancel_left]
                exact hdw.slices rk.toNat hrk_lt)
            hmr' fun tk_n' sub_n' wp' vs_ne m' htk' hst' hne' hm' =>
              hJwp_ex (tk_n', sub_n', wp', ()) m' ⟨vs_ne, htk', hst', hne', hm'⟩)
    fun Jlr hJlr => fs_jnz_ult rfl rfl
      (fun _ => head_wp_jump rfl rfl <| hJlr (rk, _, ()) mr ⟨rfl, Or.inr hrk_lt⟩)
      (fun _ => head_wp_jump rfl rfl <| hJlr (lr, lcnt, ()) mr ⟨rfl, hlr_ok⟩)

/-! ## 4. Temporary Occ-Watch Flush (`fs_flush_wp`) -/

@[expose] public noncomputable def fs_flush_expr {V : Ty → Type} {L : List Ty → Type}
    (h nlits pW2 pWvec pWstk iInit : V i64) (any_pushed : V .bool) : Expr V L [i64] :=
  let ld32 (b idx : V i64) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
    .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
    .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
  .group (sig := [[i64]]) (fun Jany => .cons (fun _ => fs_finish_dense_prop_expr h) .nil)
    fun Jany =>
  .jnz (.var any_pushed)
    (.group (sig := [[i64]]) (fun Ji => .cons (fun pi =>
       .let_ ⟨.cmp .ult i64, (.var pi.1, (.var nlits, ()))⟩ fun pc1 => .jnz (.var pc1.1)
         (.group (sig := [[]]) (fun Jocc => .cons (fun _ =>
            .let_ ⟨.add i64, (.var pi.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ()))
            .nil) fun Jocc =>
          ld32 pW2 pi.1 fun cnt =>
          .let_ ⟨.cmp .ugt i32, (.var cnt, (.imm 0, ()))⟩ fun pc2 => .jnz (.var pc2.1)
            (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
             .let_ ⟨.shl i64, (.var pi.1, (.var ps1.1, ()))⟩ fun pw1 =>
             ld32 pWvec pw1.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
             .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps2 =>
             .let_ ⟨.shl i64, (.var pi.1, (.var ps2.1, ()))⟩ fun pw2 =>
             .let_ ⟨.add i64, (.var pw2.1, (.imm 1, ()))⟩ fun pw3 =>
             ld32 pWvec pw3.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
             .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
             .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
               .let_ ⟨.cmp .ult i64, (.var pw.1, (.var wend.1, ()))⟩ fun pwc => .jnz (.var pwc.1)
                 (ld32 pWstk pw.1 fun w0 =>
                  .group (sig := [[i64, i64]]) (fun Jwif => .cons (fun pwif =>
                     .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
                  .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
                  .let_ ⟨.cmp .ne i32, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 => .jnz (.var pm2.1)
                    (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
                     .let_ ⟨.add i64, (.var pWstk, (.var pq1.1, ()))⟩ fun pq2 =>
                     .store (t := i32) (.var w0) (.var pq2.1)
                       (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                        .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                        .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
                    (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
                     .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
                 (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun qs1 =>
                  .let_ ⟨.shl i64, (.var pi.1, (.var qs1.1, ()))⟩ fun q1 =>
                  .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
                  .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
                  .let_ ⟨.add i64, (.var pWvec, (.var q3.1, ()))⟩ fun q4 =>
                  .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
                  .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
                  .store (t := i32) (.var q6.1) (.var q4.1)
                    (.group (sig := [[i64]]) (fun Jwu => .cons (fun _ => .jump Jocc.1 ()) .nil)
                     fun Jwu =>
                     .let_ ⟨.cmp .ult i64, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc =>
                     .jnz (.var qc.1)
                       (.let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu1 =>
                        .load i64 (.var pu1.1) fun wus =>
                        .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                        .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                        .let_ ⟨.add i64, (.var h, (.imm 464, ()))⟩ fun pu4 =>
                        .store (t := i64) (.var pu3.1) (.var pu4.1)
                          (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                             .let_ ⟨.cmp .ult i64, (.var pf.1, (.var wend.1, ()))⟩ fun pfc =>
                             .jnz (.var pfc.1)
                               (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                                .let_ ⟨.add i64, (.var pWstk, (.var pf1.1, ()))⟩ fun pf2 =>
                                .store (t := i32) (.imm 4294967295) (.var pf2.1)
                                  (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                                   .jump Jf.1 (.var pf3.1, ())))
                               (.jump Jwu.1 (.var pf.1, ()))) .nil)
                           fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                       (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
             fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ()))) (.jump Jocc.1 ()))
         (.jump Jany.1 (.var pi.1, ()))) .nil) fun Ji => .jump Ji.1 (.imm 0, ()))
    (.jump Jany.1 (.var iInit, ()))

private theorem fs_flush_lit_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R' : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    {li : Val i64} {Jocc : Cont []}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hli_lt : li.toNat < 2 * h.cur_vars.toNat)
    (hm : FlMem hp h vs.work_stk2 vs.watch_vec vs.watch_stk R' m)
    (hJocc : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.CfgEq h → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vs' b = vs b) →
      FlMem hp h' vs'.work_stk2 vs'.watch_vec vs'.watch_stk R' m' → Jocc () m')
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark) :
    let ld32 := fun (b idx : Val i64) (k : Val i32 → Expr Val Cont [i64]) =>
      .let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun a =>
      .let_ ⟨.add i64, (.var b, (.var a.1, ()))⟩ fun p => .load i32 (.var p.1) k
    wp Γ Q X
      (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps1 =>
       .let_ ⟨.shl i64, (.var li, (.var ps1.1, ()))⟩ fun pw1 =>
       ld32 h.watch_vec pw1.1 fun woff32 => .let_ ⟨.zext 32 64, (.var woff32, ())⟩ fun woff =>
       .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun ps2 =>
       .let_ ⟨.shl i64, (.var li, (.var ps2.1, ()))⟩ fun pw2 =>
       .let_ ⟨.add i64, (.var pw2.1, (.imm 1, ()))⟩ fun pw3 =>
       ld32 h.watch_vec pw3.1 fun wsz32 => .let_ ⟨.zext 32 64, (.var wsz32, ())⟩ fun wsz =>
       .let_ ⟨.add i64, (.var woff.1, (.var wsz.1, ()))⟩ fun wend =>
       .group (sig := [[i64, i64]]) (fun Jw => .cons (fun pw =>
         .let_ ⟨.cmp .ult i64, (.var pw.1, (.var wend.1, ()))⟩ fun pwc => .jnz (.var pwc.1)
           (ld32 h.watch_stk pw.1 fun w0 =>
            .group (sig := [[i64, i64]]) (fun _Jwif => .cons (fun pwif =>
               .jump Jw.1 (.var pwif.1, (.var pwif.2.1, ()))) .nil) fun Jwif =>
            .let_ ⟨.and i32, (.var w0, (.imm 2147483648, ()))⟩ fun pm1 =>
            .let_ ⟨.cmp .ne i32, (.var pm1.1, (.imm 0, ()))⟩ fun pm2 => .jnz (.var pm2.1)
              (.let_ ⟨.mul i64, (.var pw.2.1, (.imm 4, ()))⟩ fun pq1 =>
               .let_ ⟨.add i64, (.var h.watch_stk, (.var pq1.1, ()))⟩ fun pq2 =>
               .store (t := i32) (.var w0) (.var pq2.1)
                 (.let_ ⟨.add i64, (.var pw.2.1, (.imm 1, ()))⟩ fun wq1 =>
                  .let_ ⟨.add i64, (.var pw.1, (.imm 1, ()))⟩ fun wp1 =>
                  .jump Jwif.1 (.var wp1.1, (.var wq1.1, ()))))
              (.let_ ⟨.add i64, (.var pw.1, (.imm 2, ()))⟩ fun wp2 =>
               .jump Jwif.1 (.var wp2.1, (.var pw.2.1, ()))))
           (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun qs1 =>
            .let_ ⟨.shl i64, (.var li, (.var qs1.1, ()))⟩ fun q1 =>
            .let_ ⟨.add i64, (.var q1.1, (.imm 1, ()))⟩ fun q2 =>
            .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
            .let_ ⟨.add i64, (.var h.watch_vec, (.var q3.1, ()))⟩ fun q4 =>
            .let_ ⟨.sub i64, (.var pw.2.1, (.var woff.1, ()))⟩ fun q5 =>
            .let_ ⟨.trunc 64 32, (.var q5.1, ())⟩ fun q6 =>
            .store (t := i32) (.var q6.1) (.var q4.1)
              (.group (sig := [[i64]]) (fun _Jwu => .cons (fun _ => .jump Jocc ()) .nil)
               fun Jwu =>
               .let_ ⟨.cmp .ult i64, (.var pw.2.1, (.var wend.1, ()))⟩ fun qc =>
               .jnz (.var qc.1)
                 (.let_ ⟨.add i64, (.var hp, (.imm 464, ()))⟩ fun pu1 =>
                  .load i64 (.var pu1.1) fun wus =>
                  .let_ ⟨.sub i64, (.var wend.1, (.var pw.2.1, ()))⟩ fun pu2 =>
                  .let_ ⟨.add i64, (.var wus, (.var pu2.1, ()))⟩ fun pu3 =>
                  .let_ ⟨.add i64, (.var hp, (.imm 464, ()))⟩ fun pu4 =>
                  .store (t := i64) (.var pu3.1) (.var pu4.1)
                    (.group (sig := [[i64]]) (fun Jf => .cons (fun pf =>
                       .let_ ⟨.cmp .ult i64, (.var pf.1, (.var wend.1, ()))⟩ fun pfc =>
                       .jnz (.var pfc.1)
                         (.let_ ⟨.mul i64, (.var pf.1, (.imm 4, ()))⟩ fun pf1 =>
                          .let_ ⟨.add i64, (.var h.watch_stk, (.var pf1.1, ()))⟩ fun pf2 =>
                          .store (t := i32) (.imm 4294967295) (.var pf2.1)
                            (.let_ ⟨.add i64, (.var pf.1, (.imm 1, ()))⟩ fun pf3 =>
                             .jump Jf.1 (.var pf3.1, ())))
                         (.jump Jwu.1 (.var pf.1, ()))) .nil)
                     fun Jf => .jump Jf.1 (.var pw.2.1, ())))
                 (.jump Jwu.1 (.var pw.2.1, ()))))) .nil)
       fun Jw => .jump Jw.1 (.var woff.1, (.var woff.1, ()))) m := by
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hst.core.bounds.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hst.core.bounds.wcap_lt
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hst.arr_lens .watch_vec (by decide)
  have hws_len : vs.watch_stk.length = h.wcap.toNat := hst.arr_lens .watch_stk (by decide)
  have hdw := fs_dw_of_core hst.core
  have hbd := hdw.layout.bounds li.toNat hli_lt
  have hwv1 : 2 * li.toNat + 1 < vs.watch_vec.length :=
    hwv_len.symm ▸ fs_2l1_lt_4mv hli_lt hst.core.bounds.cur_vars_le
  have hwv0 : 2 * li.toNat < vs.watch_vec.length := Nat.lt_of_succ_lt hwv1
  have h4mv_64 : 4 * h.max_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide)
  have hli_wv0 : (li <<< (1 : Nat)).toNat = 2 * li.toNat :=
    fs_shl1_64 (Nat.lt_trans (hwv_len ▸ hwv0) h4mv_64)
  have hli_wv1 : ((li <<< (1 : Nat)) + 1#64).toNat = 2 * li.toNat + 1 :=
    fs_shl1_add1 (Nat.lt_trans (hwv_len ▸ hwv1) h4mv_64)
  let woff := (vs.watch_vec[2 * li.toNat]'hwv0).setWidth 64
  let wsz := (vs.watch_vec[2 * li.toNat + 1]'hwv1).setWidth 64
  have hwoff_n : woff.toNat = watchOff vs.watch_vec li.toNat := fs_wvec_off hwv0
  have hwsz_n : wsz.toNat = watchSize vs.watch_vec li.toNat := fs_wvec_sz hwv1
  let wend := woff + wsz
  have hsum_wcap : watchOff vs.watch_vec li.toNat + watchSize vs.watch_vec li.toNat ≤
      h.wcap.toNat := Nat.le_trans hbd hst.core.bounds.wlen_le
  have hwend_n : wend.toNat = woff.toNat + wsz.toNat :=
    fs_add64 (by rw [hwoff_n, hwsz_n]; exact fs_lt29_lt64 hsum_wcap hwc)
  have hwend_le : wend.toNat ≤ h.wcap.toNat := by rw [hwend_n, hwoff_n, hwsz_n]; exact hsum_wcap
  dsimp only
  refine head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm rfl rfl <|
    fs_wp_ld32 hli_wv0 (fl_ld_wvec hm hwv0) <| head_wp_zext rfl (by decide) <|
    head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm rfl rfl <| head_wp_add rfl rfl <|
    fs_wp_ld32 hli_wv1 (fl_ld_wvec hm hwv1) <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl ?_
  let FlushInv (wp wq : Val i64) (mw : Mem 64) : Prop :=
    ∃ wstk1 : List (BitVec 32), woff.toNat ≤ wq.toNat ∧ wq.toNat ≤ wp.toNat ∧
      wp.toNat ≤ wend.toNat ∧ wstk1.length = h.wcap.toNat ∧
      (∀ idx, idx < woff.toNat ∨ wp.toNat ≤ idx → wstk1[idx]? = vs.watch_stk[idx]?) ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        li.toNat wp.toNat (wend.toNat - wp.toNat) ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk1
        li.toNat woff.toNat (wq.toNat - woff.toNat) ∧
      FlMem hp h vs.work_stk2 vs.watch_vec wstk1 R' mw
  refine wp_loop_inv (ts := [i64, i64]) (fun (wp, wq, ()) mw => FlushInv wp wq mw)
    (fun (wp, _, ()) _ => wend.toNat - wp.toNat)
    (fun Jw hJw => head_wp_jump rfl rfl <| hJw (woff, woff, ()) m
      ⟨vs.watch_stk, Nat.le_refl _, Nat.le_refl _,
        hwend_n.symm ▸ Nat.le_add_right _ _, hws_len, fun _ _ => rfl,
        by rw [hwend_n, Nat.add_sub_cancel_left, hwoff_n, hwsz_n]; exact hdw.slices li.toNat hli_lt,
        by rw [Nat.sub_self]; exact .empty, hm⟩) ?_
  rintro Jw ⟨wp, wq, ⟨⟩⟩ mw
    ⟨wstk1, hwq_lo, hwq_wp, hwp_end, hwl1, hkeep1, hsl_rem, hsl_pre, hmw⟩ ihw
  dsimp only [Blocks.get]
  refine fs_jnz_ult rfl rfl (fun (hwp_lt : wp.toNat < wend.toNat) => ?_)
    (fun (hwp_ge : wend.toNat ≤ wp.toNat) => ?_)
  · have hwp_ws : wp.toNat < wstk1.length := hwl1.symm ▸ Nat.lt_of_lt_of_le hwp_lt hwend_le
    have hwp1 : (wp + 1#64).toNat = wp.toNat + 1 :=
      fs_add64_1 (fs_lt29_lt64 (Nat.le_trans (Nat.succ_le_of_lt hwp_lt) hwend_le) hwc)
    refine fs_wp_ld32 rfl (fl_ld_wstk hmw hwp_ws) ?_
    refine wp_join_group (ts := [i64, i64])
      (fun (wp', wq', ()) mw' => wp.toNat < wp'.toNat ∧ FlushInv wp' wq' mw')
      (fun _ (wp', wq', ()) mw' ⟨hlt, hinv⟩ =>
        head_wp_jump rfl rfl <| ihw (wp', wq', ()) mw' (Nat.sub_lt_sub_left hwp_lt hlt) hinv)
      fun Jwif hJwif => fs_jnz_and_ne0 (fun hmsb => ?_) (fun hw0_z => ?_)
    · have hwq_lt : wq.toNat < wstk1.length :=
        hwl1.symm ▸ Nat.lt_of_le_of_lt hwq_wp (Nat.lt_of_lt_of_le hwp_lt hwend_le)
      have hwq1 : (wq + 1#64).toNat = wq.toNat + 1 :=
        fs_add64_1 (fs_lt29_lt64 (Nat.le_trans
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hwq_wp hwp_lt)) hwend_le) hwc)
      have hstep := fs_flush_bin_step hwl1 (hwoff_n ▸ hwq_lo) hwq_wp hwp_lt hwend_le
        (by simpa only [hwoff_n] using hkeep1) hsl_rem (by simpa only [hwoff_n] using hsl_pre)
        (List.getElem?_eq_getElem hwp_ws) hmsb
      exact fs_wp_st32 rfl (fl_st_wstk _ hmw hwq_lt) fun m1 hm1 =>
        head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJwif (wp + 1#64, wq + 1#64, ()) m1
            ⟨hwp1.symm ▸ Nat.lt_succ_self _, _, hwq1.symm ▸ Nat.le_succ_of_le hwq_lo,
              hwp1.symm ▸ hwq1.symm ▸ Nat.succ_le_succ hwq_wp, hwp1.symm ▸ Nat.succ_le_of_lt hwp_lt,
              hstep.1, by rw [hwp1]; simpa only [hwoff_n] using hstep.2.1,
              hwp1.symm ▸ hstep.2.2.1, by rw [hwq1]; simpa only [hwoff_n] using hstep.2.2.2, hm1⟩
    · have hw0_s : vs.watch_stk[wp.toNat]? = some (wstk1[wp.toNat]'hwp_ws) := by
        rw [← List.getElem?_eq_getElem hwp_ws]
        exact (hkeep1 wp.toNat (Or.inr (Nat.le_refl _))).symm
      obtain ⟨_, h2le, _, _, _, _, hrest⟩ :=
        denseSlice_step_occ hsl_rem (Nat.sub_pos_of_lt hwp_lt) hw0_s hw0_z
      have hwp2_le : wp.toNat + 2 ≤ wend.toNat := fs_add2_le hwp_end h2le
      have hwp2 : (wp + 2#64).toNat = wp.toNat + 2 :=
        fs_add64_2 (fs_lt29_lt64 (Nat.le_trans hwp2_le hwend_le) hwc)
      rw [Nat.sub_sub] at hrest
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJwif (wp + 2#64, wq, ()) mw
        ⟨hwp2.symm ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2), wstk1, hwq_lo,
          hwp2.symm ▸ Nat.le_trans hwq_wp (Nat.le_add_right _ _), hwp2.symm ▸ hwp2_le, hwl1,
          fun idx hidx => hkeep1 idx (hidx.imp id fun h2 =>
            Nat.le_trans (Nat.le_add_right _ 2) (hwp2 ▸ h2)),
          hwp2.symm ▸ hrest, hsl_pre, hmw⟩
  · have hwp_eq : wp.toNat = wend.toNat := Nat.le_antisymm hwp_end hwp_ge
    clear Jw ihw hsl_rem
    let new_sz : Nat := wq.toNat - woff.toNat
    have hwq_end : wq.toNat ≤ wend.toNat := Nat.le_trans hwq_wp hwp_end
    have hnsz_le : new_sz ≤ watchSize vs.watch_vec li.toNat := by
      have h1 : wq.toNat - woff.toNat ≤ wend.toNat - woff.toNat := Nat.sub_le_sub_right hwq_end _
      rwa [hwend_n, Nat.add_sub_cancel_left, hwsz_n] at h1
    have hsz_lt : new_sz < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hnsz_le (hwsz_n ▸ (vs.watch_vec[2 * li.toNat + 1]'hwv1).isLt)
    have hidx_w1 : (wq - woff).setWidth 32 = BitVec.ofNat 32 new_sz :=
      fs_sub64_trunc32 hwq_lo hsz_lt
    let wvec' := vs.watch_vec.set (2 * li.toNat + 1) (BitVec.ofNat 32 new_sz)
    refine head_wp_sext_lit (by decide) rfl <| head_wp_shl_imm rfl rfl <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
      head_wp_trunc rfl (by decide) ?_
    have haddr_wv : h.watch_vec + ((li <<< (1 : Nat)) + 1#64) * 4#64 =
        h.watch_vec + BitVec.ofNat 64 (i32.bytes * (2 * li.toNat + 1)) := by
      rw [fs_addr_u64, hli_wv1]
    have hst_wv := fl_st_wvec (BitVec.ofNat 32 new_sz) hmw hwv1
    refine ⟨haddr_wv.symm ▸ hst_wv.1, ?_⟩
    have hmw1 : FlMem hp h vs.work_stk2 wvec' wstk1 R'
        (storeMem mw i32 (h.watch_vec + ((li <<< (1 : Nat)) + 1#64) * 4#64)
          ((wq - woff).setWidth 32)) := by
      rw [haddr_wv, hidx_w1]; exact hst_wv.2
    refine wp_join_group (ts := [i64])
      (fun _ mw2 => ∃ (wu' : BitVec 64) (wstk2 : List (BitVec 32)),
        wstk2.length = h.wcap.toNat ∧
        (∀ idx, idx < woff.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = vs.watch_stk[idx]?) ∧
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk2
          li.toNat woff.toNat new_sz ∧
        FlMem hp (h.set_wusable wu') vs.work_stk2 wvec' wstk2 R' mw2)
      (fun _ _ mw2 ⟨wu', wstk2, hwl2, hout2, hsl2, hmw2⟩ => by
        have hst2 := fs_coreState_shrink_slice hst hli_lt hnsz_le hwl2 wu'
          (by simpa only [hwoff_n, hwend_n, hwsz_n] using hout2)
          (by simpa only [hwoff_n] using hsl2)
        refine head_wp_jump rfl rfl <| hJocc (h.set_wusable wu') _ mw2 rfl rfl hst2 hlm
          (fun b hb => ?_) hmw2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        have hnb1 : b ≠ .watch_stk := fun he => hb (Or.inr (Or.inr he))
        have hnb2 : b ≠ .watch_vec := fun he => hb (Or.inr (Or.inl he))
        exact (ArrVals.get_set_ne _ hnb1 _).trans (ArrVals.get_set_ne _ hnb2 _))
      fun Jwu hJwu => fs_jnz_ult rfl rfl (fun _ => ?_) (fun _ =>
        head_wp_jump rfl rfl <| hJwu (wq, ()) _
          ⟨h.wusable, wstk1, hwl1, fun idx hidx => hkeep1 idx (hwp_eq.symm ▸ hidx), hsl_pre,
            by rw [show h.set_wusable h.wusable = h by cases h; rfl]; exact hmw1⟩)
    refine head_wp_add rfl rfl <| head_wp_load rfl (fl_ld_wusable hmw1) <|
      head_wp_sub rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
    have hst_wu := fl_st_wusable (h.wusable + (wend - wq)) hmw1
    refine ⟨hst_wu.1, ?_⟩
    refine wp_loop_inv (ts := [i64])
      (fun (wq2, ()) mw2 => ∃ wstk2 : List (BitVec 32),
        wq.toNat ≤ wq2.toNat ∧ wq2.toNat ≤ wend.toNat ∧ wstk2.length = h.wcap.toNat ∧
        (∀ idx, idx < wq.toNat ∨ wend.toNat ≤ idx → wstk2[idx]? = wstk1[idx]?) ∧
        FlMem hp (h.set_wusable (h.wusable + (wend - wq))) vs.work_stk2 wvec' wstk2 R' mw2)
      (fun (wq2, ()) _ => wend.toNat - wq2.toNat)
      (fun Jf hJf => head_wp_jump rfl rfl <| hJf (wq, ()) _
        ⟨wstk1, Nat.le_refl _, hwq_end, hwl1, fun _ _ => rfl, hst_wu.2⟩) ?_
    rintro Jf ⟨wq2, ⟨⟩⟩ mw2 ⟨wstk2, hq2_lo, hq2_end, hwl2, hkeep2, hmw2⟩ ihf
    dsimp only [Blocks.get]
    refine fs_jnz_ult rfl rfl (fun (hq2_lt : wq2.toNat < wend.toNat) => ?_) (fun _ => ?_)
    · have hq2_ws : wq2.toNat < wstk2.length := hwl2.symm ▸ Nat.lt_of_lt_of_le hq2_lt hwend_le
      have hq21 : (wq2 + 1#64).toNat = wq2.toNat + 1 :=
        fs_add64_1 (fs_lt29_lt64 (Nat.le_trans (Nat.succ_le_of_lt hq2_lt) hwend_le) hwc)
      refine fs_wp_st32 rfl
        (fl_st_wstk (h := h.set_wusable (h.wusable + (wend - wq))) 4294967295#32 hmw2 hq2_ws)
        fun m3 hm3 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihf (wq2 + 1#64, ()) m3 (by dsimp only; rw [hq21]; exact fs_sub_succ hq2_lt)
            ⟨wstk2.set wq2.toNat 4294967295#32, hq21.symm ▸ Nat.le_succ_of_le hq2_lo,
              hq21.symm ▸ Nat.succ_le_of_lt hq2_lt, List.length_set.trans hwl2,
              fun idx hidx => by
                have hne : wq2.toNat ≠ idx := hidx.elim
                  (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hq2_lo))
                  (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le hq2_lt h2))
                rw [List.getElem?_set_ne hne]; exact hkeep2 idx hidx, hm3⟩
    · have hsl2 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk2
          li.toNat woff.toNat new_sz :=
        Dense.denseWatchSliceOk_relocate (fun idx hidx =>
          hkeep2 (woff.toNat + idx) (Or.inl (Nat.add_comm idx woff.toNat ▸
            Nat.add_lt_of_lt_sub hidx))) hsl_pre
      exact head_wp_jump rfl rfl <| hJwu (wq2, ()) mw2
        ⟨h.wusable + (wend - wq), wstk2, hwl2,
          fun idx hidx => by
            rw [hkeep2 idx (hidx.imp (fun h1 => Nat.lt_of_lt_of_le h1 hwq_lo) id),
              hkeep1 idx (hwp_eq.symm ▸ hidx)], hsl2, hmw2⟩

public theorem fs_flush_wp (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
    {iInit : Val i64} {any_pushed : Bool}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (htail : FwdArenaTail h0 vs0 vs)
    (hlm : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs' →
      FwdArenaTail h0 vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (fs_flush_expr hp (h.cur_vars <<< (1 : Nat)) h.work_stk2 h.watch_vec
      h.watch_stk iInit any_pushed) m := by
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hst.core.bounds.max_vars_lt
  have hcv_le := hst.core.bounds.cur_vars_le
  have h2mv_64 : 2 * h.max_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide)
  have hnlits_n : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    fs_shl1_64 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le) h2mv_64)
  rw [fs_carve_flush] at hm
  let R' := ArrSet h (congFwdSubsumeArrs.filter
    (· ∉ [.work_stk2, .watch_vec, .watch_stk])) vs ⋆ R
  have hm' : FlMem hp h vs.work_stk2 vs.watch_vec vs.watch_stk R' m := fs_unpack hm
  clear hm
  have packMem : ∀ (hf : FullHdr) (vsf : ArrVals) (mf : Mem 64),
      hf.CfgEq h → (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vsf b = vs b) →
      FlMem hp hf vsf.work_stk2 vsf.watch_vec vsf.watch_stk R' mf →
      (Eq (hf.At hp) ⋆ ArrSet hf congFwdSubsumeArrs vsf ⋆ R) mf := by
    intro hf vsf mf hcfg hne hmf
    have hrest : ArrSet hf (congFwdSubsumeArrs.filter
        (· ∉ [.work_stk2, .watch_vec, .watch_stk])) vsf =
        ArrSet h (congFwdSubsumeArrs.filter
          (· ∉ [.work_stk2, .watch_vec, .watch_stk])) vs :=
      (ArrSet.congr_vals fun a ha => by
        have hf_m := (List.mem_filter.mp ha).2; simp only [decide_eq_true_eq] at hf_m
        exact hne a hf_m).trans (ArrSet.congr_hdr hcfg)
    rw [fs_carve_flush, hrest]; exact fs_pack hmf
  unfold fs_flush_expr
  dsimp only
  refine wp_join_group (ts := [i64])
    (fun _ mf => ∃ hf vsf, hf.CfgEq h ∧ hf.cur_vars = h.cur_vars ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 hf vs0 vsf ∧
      CongLitMarksClear hf.max_vars.toNat vsf.lit_mark ∧
      (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vsf b = vs b) ∧
      FlMem hp hf vsf.work_stk2 vsf.watch_vec vsf.watch_stk R' mf)
    (fun _ _ mf ⟨hf, vsf, hcfg, _, hstf, hlmf, hnef, hmf⟩ =>
      fs_finish_dense_prop_wp Γ hDenseProp hstf
        (fun idx hidx => by
          rw [show vsf.arena = vs.arena from hnef .arena (by decide)]; exact htail idx hidx)
        hlmf (packMem hf vsf mf hcfg hnef hmf) hQ)
    fun Jany hJany => head_wp_jnz rfl (fun _ => ?_) (fun _ =>
      head_wp_jump rfl rfl <| hJany (iInit, ()) m ⟨h, vs, rfl, rfl, hst, hlm, fun _ _ => rfl, hm'⟩)
  refine wp_loop_inv (ts := [i64])
    (fun (li, ()) mf => ∃ h_f vs_f, li.toNat ≤ 2 * h.cur_vars.toNat ∧
      h_f.CfgEq h ∧ h_f.cur_vars = h.cur_vars ∧
      h_f.work_stk2 = h.work_stk2 ∧ h_f.watch_vec = h.watch_vec ∧ h_f.watch_stk = h.watch_stk ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h_f vs0 vs_f ∧
      CongLitMarksClear h_f.max_vars.toNat vs_f.lit_mark ∧
      (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vs_f b = vs b) ∧
      FlMem hp h_f vs_f.work_stk2 vs_f.watch_vec vs_f.watch_stk R' mf)
    (fun (li, ()) _ => 2 * h.cur_vars.toNat - li.toNat)
    (fun Ji hJi => head_wp_jump rfl rfl <| hJi (0#64, ()) m
      ⟨h, vs, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl, hst, hlm, fun _ _ => rfl, hm'⟩)
    (fun Ji (li, ()) mf ⟨h_f, vs_f, _, hcfg_f, hcv_f, hw2p, hwvp, hwsp,
      hst_f, hlm_f, hne_f, hmf⟩ ihi => ?_)
  dsimp only [Blocks.get]
  refine fs_jnz_ult rfl rfl
    (fun (hli_lt : li.toNat < (h.cur_vars <<< (1 : Nat)).toNat) => ?_) (fun _ =>
    head_wp_jump rfl rfl <| hJany (li, ()) mf ⟨h_f, vs_f, hcfg_f, hcv_f, hst_f, hlm_f, hne_f, hmf⟩)
  rw [hnlits_n] at hli_lt
  have hli1 : (li + 1#64).toNat = li.toNat + 1 :=
    fs_add64_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hli_lt)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le) h2mv_64))
  have hw2_f : vs_f.work_stk2.length = 2 * h_f.max_vars.toNat :=
    hst_f.arr_lens .work_stk2 (by decide)
  have hmv_f : h_f.max_vars = h.max_vars := (congrArg FullHdrCfg.max_vars hcfg_f).symm
  refine wp_join0 (fun mf2 => ∃ hf2 vs2, hf2.CfgEq h ∧ hf2.cur_vars = h.cur_vars ∧
      hf2.work_stk2 = h.work_stk2 ∧ hf2.watch_vec = h.watch_vec ∧ hf2.watch_stk = h.watch_stk ∧
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 hf2 vs0 vs2 ∧
      CongLitMarksClear hf2.max_vars.toNat vs2.lit_mark ∧
      (∀ b, b ∉ [.work_stk2, .watch_vec, .watch_stk] → vs2 b = vs b) ∧
      FlMem hp hf2 vs2.work_stk2 vs2.watch_vec vs2.watch_stk R' mf2)
    (fun _ mf2 ⟨hf2, vs2, hcfg2, hcv2, hw2_2, hwv_2, hws_2, hst2, hlm2, hne2, hmf2⟩ =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihi (li + 1#64, ()) mf2 (by dsimp only; rw [hli1]; exact fs_sub_succ hli_lt)
          ⟨hf2, vs2, hli1.symm ▸ Nat.succ_le_of_lt hli_lt, hcfg2, hcv2, hw2_2, hwv_2, hws_2,
            hst2, hlm2, hne2, hmf2⟩)
    fun Jocc hJocc => by
      rw [← hw2p, ← hwvp, ← hwsp]
      have hli_w2 : li.toNat < vs_f.work_stk2.length := by
        rw [hw2_f, hmv_f]; exact fs_lit_lt_2mv hli_lt hcv_le
      exact fs_wp_ld32 rfl (fl_ld_w2 hmf hli_w2) <| fs_jnz_ugt rfl rfl
        (fun _ => fs_flush_lit_wp Γ hst_f (hcv_f.symm ▸ hli_lt) hmf
          (fun h' vs' m' hcfg' hcv' hst' hlm' hne' hm' =>
            hJocc m' ⟨h', vs', hcfg'.trans hcfg_f, hcv'.trans hcv_f,
              (congrArg FullHdrCfg.work_stk2 hcfg').symm.trans hw2p,
              (congrArg FullHdrCfg.watch_vec hcfg').symm.trans hwvp,
              (congrArg FullHdrCfg.watch_stk hcfg').symm.trans hwsp,
              hst', hlm', fun b hb => (hne' b hb).trans (hne_f b hb), hm'⟩) hlm_f)
        (fun _ => head_wp_jump rfl rfl <| hJocc mf
          ⟨h_f, vs_f, hcfg_f, hcv_f, hw2p, hwvp, hwsp, hst_f, hlm_f, hne_f, hmf⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
