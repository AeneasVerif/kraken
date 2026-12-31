/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_dense_propagate_literal`
(`Proofs.Dense.kissat_dense_propagate_literal`)

Direct `O(1)` head-step proofs (zero `FullMem`, zero `c0_subexpr!`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Src.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common hiding bv32_setWidth64_toNat

/-! ## 0. Canonical Memory Layout, Pure Bounds & `O(1)` Head-Step Micro-Kit -/

private def DplRest : List ArrayFieldTag :=
  [.flags, .level, .reason, .trail, .trail_pos, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

private def DplRestNoFlags : List ArrayFieldTag :=
  [.level, .reason, .trail, .trail_pos, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score]

private def DplMem (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hp : BitVec 64)
    (h hL : FullHdr) (vsL : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
    array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
    array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R

private theorem dpl_mem_carve {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL densePropArrs vsL ⋆ F hp hL ⋆ R) m) :
    DplMem F hp h hL vsL R m := by
  dsimp only [DplMem, DplRest]
  rw [← ArrSet.congr_hdr hcfg, arrSet_carve_denseProp_scan] at hm
  simpa only [sep_assoc] using hm

private theorem dpl_mem_uncarve {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq hL) (hm : DplMem F hp h hL vsL R m) :
    (Eq (hL.At hp) ⋆ ArrSet hL densePropArrs vsL ⋆ F hp hL ⋆ R) m := by
  dsimp only [DplMem, DplRest] at hm
  rw [← ArrSet.congr_hdr hcfg, arrSet_carve_denseProp_scan]
  simpa only [sep_assoc] using hm

private theorem dplMem_hdr_sep {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hp : BitVec 64) (h hL hC : FullHdr) (vsL : ArrVals) (R : Mem 64 → Prop) :
    (Eq (hC.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) =
      (Eq (hC.At hp) ⋆ (array (t := i8) h.values vsL.values ⋆
        array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
        array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R)) := by
  simp only [sep_assoc]

private theorem dplMem_hdr_open {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : DplMem F hp h hL vsL R m) :
    (Eq (hL.At hp) ⋆ (array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R)) m :=
  dplMem_hdr_sep hp h hL hL vsL R ▸ hm

private theorem dpl_lt29 {n : Nat} (h : n < 2 * dimacsBound) : n < 2 ^ 29 :=
  Nat.lt_of_lt_of_eq h (by decide)
private theorem dpl_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem dpl_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem dpl_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem dpl_shl1 {a : BitVec 64} (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< (1 : Nat)).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem dpl_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem dpl_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])

section Kit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
  {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}

private theorem dpl_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem dpl_ld_r {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  dpl_ld_l (sep_comm P S ▸ hm) hl
private theorem dpl_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem dpl_st_r {P S S' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, S m1 → storeOk m1 t a ∧ S' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ S') (storeMem m t a v) :=
  let ⟨hok, hm'⟩ := dpl_st_l (sep_comm P S ▸ hm) hs; ⟨hok, sep_comm S' P ▸ hm'⟩
private theorem dpl_ld_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := dpl_ld_l hm fun h1 => dpl_ld_l h1 fun h2 => dpl_ld_l h2 hl
private theorem dpl_st_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  dpl_st_l hm fun h1 => dpl_st_l h1 fun h2 => dpl_st_l h2 hs
private theorem dpl_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem dpl_st_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)}
    {i : Nat} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem dpl_hdr_ld_base {h0 : FullHdr} {val : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem dpl_hdr_st_base {h0 h1 : FullHdr} {v0 v : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh
  rw [hsp] at hm1; have hr := store_cell64 v hm1
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2

private theorem dpl_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hs : (hL.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : DplMem F hp h hL vsL R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl <| head_wp_load rfl
    (dpl_ld_l3 hm fun h1 => dpl_ld_l3 h1 fun h2 => dpl_ld_l h2 fun h3 =>
      dpl_hdr_ld_base hoff hs h3) hk

private theorem dpl_st_hdr {off : Nat} {h1 hL0 : FullHdr} {v0 v : BitVec 64}
    {va : Arg Val i64} {k : Expr Val Cont [.bool]}
    (hv : va.val = v) (hoff : off + 8 ≤ 1152)
    (hs : (hL0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : hL0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ hL0.toBytes.drop (off + 8) =
      h1.toBytes)
    (hm : (Eq (hL0.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) m)
    (hk : ∀ m', (Eq (h1.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) va (.var p.1) k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl <|
    head_wp_store hv rfl (dpl_st_l3 hm fun h1 => dpl_st_l3 h1 fun h2 =>
      dpl_st_l h2 fun h3 => dpl_hdr_st_base hoff hs hupd h3) hk

private theorem dpl_ld_vals {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont [.bool]}
    (hm : DplMem F hp h hL vsL R m) (hn : idx.toNat = n) (hi : n < vsL.values.length)
    (hk : wp Γ Q X (k (vsL.values[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.values, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add (va := h.values) (vb := idx) rfl rfl <| head_wp_load rfl
    (dpl_addr1 hn ▸ dpl_ld_l3 hm fun h1 => dpl_ld_l3 h1 fun h2 =>
      dpl_arr_r (by decide) hi h2) hk

private theorem dpl_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hm : DplMem F hp h hL vsL R m) (hn : idx.toNat = n) (hi : n < vsL.watch_vec.length)
    (hk : wp Γ Q X (k (vsL.watch_vec[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (dpl_addr4 hn ▸ dpl_ld_l3 hm fun h1 => dpl_ld_l h1 fun h2 => dpl_ld_l h2 fun h3 =>
      dpl_arr_r (by decide) hi h3) hk

private theorem dpl_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hm : DplMem F hp h hL vsL R m) (hn : idx.toNat = n) (hi : n < vsL.watch_stk.length)
    (hk : wp Γ Q X (k (vsL.watch_stk[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (dpl_addr4 hn ▸ dpl_ld_l3 hm fun h1 => dpl_ld_l h1 fun h2 =>
      dpl_arr_r (by decide) hi h2) hk

private theorem dpl_ld_arena {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hm : DplMem F hp h hL vsL R m) (hn : idx.toNat = n) (hi : n < vsL.arena.length)
    (hk : wp Γ Q X (k (vsL.arena[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (dpl_addr4 hn ▸ dpl_ld_l3 hm fun h1 => dpl_arr_r (by decide) hi h1) hk

private theorem dpl_st_arena_or {idx : BitVec 64} {n : Nat} {v mask : BitVec 32}
    {k : Expr Val Cont [.bool]} (hm : DplMem F hp h hL vsL R m) (hn : idx.toNat = n)
    (hi : n < vsL.arena.length)
    (hk : ∀ m', (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena (vsL.arena.set n (v ||| mask)) ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R)
      m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p =>
      .let_ (Op.mk (.or i32) (.var v, .imm mask, ())) fun q =>
      .store (t := i32) (.var q.1) (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_or (va := v) (vb := mask) rfl rfl <|
    head_wp_store rfl (dpl_addr4 hn)
      (dpl_st_l3 hm fun h1 => dpl_st_arr_r (t := i32) (v ||| mask) (by decide) hi h1) hk

private theorem dpl_ld_flags {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hm : DplMem F hp h hL vsL R m) (hn : idx.toNat = n) (hi : n < vsL.flags.length)
    (hk : wp Γ Q X (k (vsL.flags[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.flags, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (dpl_addr4 hn ▸ dpl_ld_l hm fun h1 => dpl_ld_l h1 fun h2 => dpl_ld_r h2 fun h3 =>
      loadVal_array (t := i32) (by decide) hi h3) hk

private theorem dpl_flags_or_st {v : BitVec 32} {mask : BitVec 32} {k : Expr Val Cont [.bool]}
    (hm : DplMem F hp h hL vsL R m) (hi : v.toNat < vsL.flags.length)
    (hk : ∀ m', DplMem F hp h hL
      { vsL with flags := vsL.flags.set v.toNat ((vsL.flags[v.toNat]'hi) ||| mask) } R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun z1 =>
      .let_ (Op.mk (.mul i64) (.var z1.1, .imm 4#64, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (.var h.flags, .var o1.1, ())) fun p1 =>
      .let_ (Op.mk (.zext 32 64) (.var v, ())) fun z2 =>
      .let_ (Op.mk (.mul i64) (.var z2.1, .imm 4#64, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (.var h.flags, .var o2.1, ())) fun p2 =>
      .load i32 (.var p2.1) fun ld =>
      .let_ (Op.mk (.or i32) (.var ld, .imm mask, ())) fun q =>
      .store (t := i32) (.var q.1) (.var p1.1) k) m := by
  refine head_wp_zext (va := v) rfl (by decide) <| head_wp_mul (vb := 4#64) rfl rfl <|
    head_wp_add rfl rfl <| head_wp_zext (va := v) rfl (by decide) <|
    head_wp_mul (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (dpl_addr4 (dpl_z64 v) ▸ dpl_ld_l hm fun h1 => dpl_ld_l h1 fun h2 =>
      dpl_ld_r h2 fun h3 => loadVal_array (t := i32) (by decide) hi h3) <|
    head_wp_or (vb := mask) rfl rfl <|
    head_wp_store rfl (dpl_addr4 (dpl_z64 v))
      (dpl_st_l hm fun h1 => dpl_st_l h1 fun h2 => dpl_st_r h2 fun h3 =>
        store_array (t := i32) ((vsL.flags[v.toNat]'hi) ||| mask) (by decide) hi h3)
      fun m' hm' => hk m' ?_
  have hrest : ArrSet h DplRestNoFlags
      { vsL with flags := vsL.flags.set v.toNat ((vsL.flags[v.toNat]'hi) ||| mask) } =
      ArrSet h DplRestNoFlags vsL :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  show (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
    array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
    array (t := i32) h.arena vsL.arena ⋆
    (array (t := i32) h.flags (vsL.flags.set v.toNat ((vsL.flags[v.toNat]'hi) ||| mask)) ⋆
      ArrSet h DplRestNoFlags _) ⋆ F hp hL ⋆ R) m'
  rw [hrest]; exact hm'

private theorem dpl_zext32 {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (a.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var a, ())) k) m :=
  head_wp_zext (va := a) rfl (by decide) hk
private theorem dpl_add64_v {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl hk
private theorem dpl_add64_i {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm b, ())) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl hk
private theorem dpl_add32_i {a b : BitVec 32} {k : Tup Val [i32] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (.var a, .imm b, ())) k) m :=
  head_wp_add (va := a) (vb := b) rfl rfl hk
private theorem dpl_shl1_64 {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (a <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var a, .var s.1, ())) k) m :=
  head_wp_sext_lit (v := 1#64) (by decide) rfl <| head_wp_shl_imm (va := a) (c := 1) rfl rfl hk

private theorem dpl_jnz_ult64 {a b : BitVec 64} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem dpl_jnz_uge64 {a b : BitVec 64} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : b.toNat ≤ a.toNat → wp Γ Q X e1 m) (h2 : a.toNat < b.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_uge (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ule] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.lt_of_not_ge (by rw [BitVec.ule] at h; exact of_decide_eq_false h)))
private theorem dpl_jnz_ugt64 {a b : BitVec 64} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : b.toNat < a.toNat → wp Γ Q X e1 m) (h2 : a.toNat ≤ b.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ugt (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem dpl_jnz_ult32 {a b : BitVec 32} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem dpl_jnz_ult32_i {a b : BitVec 32} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var a, .imm b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem dpl_jnz_ugt32_i {a b : BitVec 32} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : b.toNat < a.toNat → wp Γ Q X e1 m) (h2 : a.toNat ≤ b.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var a, .imm b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ugt (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))
private theorem dpl_jnz_eq32_i {a b : BitVec 32} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : a = b → wp Γ Q X e1 m) (h2 : a ≠ b → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var a, .imm b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_eq (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by simpa using h)) (fun h => h2 (by simpa using h))
private theorem dpl_jnz_and32_ne0 {a mask : BitVec 32} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : (a &&& mask) ≠ 0#32 → wp Γ Q X e1 m) (h2 : (a &&& mask) = 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var a, .imm mask, ())) fun p =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p.1, .imm 0#32, ())) fun q =>
      .jnz (.var q.1) e1 e2) m :=
  head_wp_and (va := a) (vb := mask) rfl rfl <| head_wp_cmp_ne (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun h => h1 (by simpa using h)) (fun h => h2 (by simpa using h))
private theorem dpl_jnz_and32_eq0 {a mask : BitVec 32} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : (a &&& mask) = 0#32 → wp Γ Q X e1 m) (h2 : (a &&& mask) ≠ 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var a, .imm mask, ())) fun p =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p.1, .imm 0#32, ())) fun q =>
      .jnz (.var q.1) e1 e2) m :=
  head_wp_and (va := a) (vb := mask) rfl rfl <| head_wp_cmp_eq (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun h => h1 (by simpa using h)) (fun h => h2 (by simpa using h))
private theorem dpl_jnz_i8_sge0 {v : BitVec 8} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : (0#32).sle (v.signExtend 32) = true → wp Γ Q X e1 m)
    (h2 : (0#32).sle (v.signExtend 32) = false → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun t =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var t.1, ())) fun st =>
      .let_ (Op.mk (.cmp .sge i32 .bool rfl) (.var sv.1, .var st.1, ())) fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_trunc_lit (v := 0#8) (by decide) rfl <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_sge (va := v.signExtend 32) (vb := 0#32) rfl rfl <| head_wp_jnz rfl h1 h2
private theorem dpl_jnz_i8_sgt0 {v : BitVec 8} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : (0#32).slt (v.signExtend 32) = true → wp Γ Q X e1 m)
    (h2 : (0#32).slt (v.signExtend 32) = false → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun t =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var t.1, ())) fun st =>
      .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var sv.1, .var st.1, ())) fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_trunc_lit (v := 0#8) (by decide) rfl <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_sgt (va := v.signExtend 32) (vb := 0#32) rfl rfl <| head_wp_jnz rfl h1 h2
private theorem dpl_jnz_i8_slt0 {v : BitVec 8} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : (v.signExtend 32).slt 0#32 = true → wp Γ Q X e1 m)
    (h2 : (v.signExtend 32).slt 0#32 = false → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun t =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var t.1, ())) fun st =>
      .let_ (Op.mk (.cmp .slt i32 .bool rfl) (.var sv.1, .var st.1, ())) fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_trunc_lit (v := 0#8) (by decide) rfl <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_slt (va := v.signExtend 32) (vb := 0#32) rfl rfl <| head_wp_jnz rfl h1 h2
private theorem dpl_jnz_i8_eq0 {v : BitVec 8} {e1 e2 : Expr Val Cont [.bool]}
    (h1 : v.signExtend 32 = 0#32 → wp Γ Q X e1 m)
    (h2 : v.signExtend 32 ≠ 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun t =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var t.1, ())) fun st =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var sv.1, .var st.1, ())) fun c =>
      .jnz (.var c.1) e1 e2) m :=
  head_wp_trunc_lit (v := 0#8) (by decide) rfl <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_eq (va := v.signExtend 32) (vb := 0#32) rfl rfl <|
    head_wp_jnz rfl (fun h => h1 (by simpa using h)) (fun h => h2 (by simpa using h))

end Kit

/-! ## 1. Pure Frame, Clause-Scan, Garbage & Conflict Helpers -/

private def DplScanInv (cv cr csz : Nat) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (sat : Bool) (nf u ii : BitVec 32) : Prop :=
  ii.toNat ≤ csz ∧ nf.toNat ≤ 1 ∧
  (sat = false → nf.toNat = 0 → ∀ k < ii.toNat,
    vals[(ar[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
  (sat = false → nf.toNat = 1 →
    u.toNat < 2 * cv ∧ vals[u.toNat]?.getD 0#8 = 0#8 ∧
    ∀ k < ii.toNat, (ar[cr + 3 + k]?.getD 0#32).toNat ≠ u.toNat →
      vals[(ar[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)

private def DplStateOk (F : BitVec 64 → FullHdr → Mem 64 → Prop) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (hL : FullHdr) (vsL : ArrVals) (ml : Mem 64) : Prop :=
  DensePropFrame h hL vs vsL ∧ DenseHdrBounds hL ∧ ArrLensOk hL densePropArrs vsL ∧
  Level0WitnessInv F0 F_cur hL vsL ∧ ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
  hL.propagated = h.propagated ∧ h.trail_end.toNat ≤ hL.trail_end.toNat ∧
  hL.inconsistent = h.inconsistent ∧ DplMem F hp h hL vsL R ml

private theorem dpl_slice_trans {F_cur : List (List Nat)} {h hL h1 : FullHdr}
    {vs vsL vs1 : ArrVals} {nl p rem : Nat}
    (hfrL : DensePropFrame h hL vs vsL) (hfr1 : DensePropFrame h h1 vs vs1)
    (hs : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      nl p rem) :
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
      nl p rem := by
  have hrefs : arenaClauseRefs vs1.arena h.arena_len.toNat =
      arenaClauseRefs vsL.arena h.arena_len.toNat :=
    (hfr1.arena_len ▸ hfr1.arena_refs).trans (hfrL.arena_len ▸ hfrL.arena_refs).symm
  exact denseWatchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ p => p)
    (Nat.le_refl _) (fun r hr => hrefs.symm ▸ hr) (fun _ _ => rfl) hs

private theorem dpl_conflict_exit {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL hC : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {mC : Mem 64} {Q : Post [.bool]}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (huns : (cnfOfClauses F_cur).Unsat)
    (hmC : (Eq (hC.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) mC)
    (hC_eq : hC.CfgEq hL ∧ hC.cur_vars = hL.cur_vars ∧ hC.tmp_len = hL.tmp_len ∧
      hC.min_clr_len = hL.min_clr_len ∧ hC.extend_len = hL.extend_len ∧
      hC.delayed_len = hL.delayed_len ∧ hC.d.cur = hL.d.cur ∧ hC.d.val = hL.d.val ∧
      hC.arena_len = hL.arena_len ∧ hC.first_reducible = hL.first_reducible ∧
      hC.wlen = hL.wlen ∧ hC.fuel = hL.fuel ∧ hC.dense_mode = hL.dense_mode ∧
      hC.cur_level = hL.cur_level ∧ hC.trail_end = hL.trail_end ∧
      hC.propagated = hL.propagated ∧ hC.inconsistent = 1#64)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
      Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.propagated = h.propagated → h.trail_end.toNat ≤ h'.trail_end.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (ok = true → h'.inconsistent = h.inconsistent) →
      (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    Q (false, ()) mC := by
  obtain ⟨hcfgC, hcv, htl, hmcl, hel, hdl, hdc, hdv, hal, hfred, hwl, hfl, hdm, hcl, hte, hpr,
    hinc⟩ := hC_eq
  have hcfgHC : h.CfgEq hC := hfrL.hdr.cfg.trans hcfgC.symm
  have hfrC : DensePropFrame h hC vs vsL :=
    ⟨⟨hcfgHC, hcv.trans hfrL.hdr.cur_vars, htl.trans hfrL.hdr.tmp_len,
      hmcl.trans hfrL.hdr.min_clr_len, hel.trans hfrL.hdr.extend_len,
      hdl.trans hfrL.hdr.delayed_len, hdc.trans hfrL.hdr.d_cur, hdv.trans hfrL.hdr.d_val⟩,
     hal.trans hfrL.arena_len, hfred.trans hfrL.first_reducible, hwl.trans hfrL.wlen,
     hfl.trans hfrL.fuel, hdm.trans hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk,
     hal.symm ▸ hfrL.arena_refs, hfrL.arena_tail⟩
  have hmv : hC.max_vars = hL.max_vars := congrArg FullHdrCfg.max_vars hcfgC.symm
  have hac : hC.arena_cap = hL.arena_cap := congrArg FullHdrCfg.arena_cap hcfgC.symm
  have hwc : hC.wcap = hL.wcap := congrArg FullHdrCfg.wcap hcfgC.symm
  have hbC : DenseHdrBounds hC :=
    ⟨hmv.symm ▸ hbL.max_vars_lt, hac.symm ▸ hbL.arena_cap_lt, hwc.symm ▸ hbL.wcap_lt,
     hcv.symm ▸ hmv.symm ▸ hbL.cur_vars_le, hal.symm ▸ hac.symm ▸ hbL.arena_len_le,
     hwl.symm ▸ hwc.symm ▸ hbL.wlen_le, hte.symm ▸ hcv.symm ▸ hbL.trail_end_le,
     hpr.symm ▸ hte.symm ▸ hbL.propagated_le⟩
  have hlenC : ArrLensOk hC densePropArrs vsL := fun a ha => by
    rw [expectedArrLen_congr_hdr hcfgC.symm]; exact hlenL a ha
  have hwC : Level0WitnessInv F0 F_cur hC vsL :=
    ⟨hcl.trans hwL.cur_level_zero, hcv.symm ▸ hwL.ext_sound, fun _ => huns,
     hcv.symm ▸ hal.symm ▸ hwL.arena, hcv.symm ▸ hal.symm ▸ hwl.symm ▸ hdm.symm ▸ hwL.watches,
     hte.symm ▸ hcv.symm ▸ hwL.trail_lits_lt, hte.symm ▸ hwL.trail_vars_nodup,
     hcv.symm ▸ hwL.vals_domain, hcv.symm ▸ hwL.vals_neg_iff, hte.symm ▸ hwL.trail_vals_true,
     hcv.symm ▸ hwL.vals_lvl_zero, hcv.symm ▸ hwL.vals_level0_sound,
     hte.symm ▸ hwL.trail_pos_inv, hcv.symm ▸ hwL.vals_level0_rsn_none, hal.symm ▸ hwL.srch_ok⟩
  refine hQ false hC vsL mC hfrC hbC hlenC hwC (hal.symm ▸ hndL) (hpr.trans hprL) (hte.symm ▸ hteL)
    (fun _ => ⟨hwL.ext_sound.2 huns, by rw [hinc]; decide⟩) (fun hf => Bool.noConfusion hf) ?_
  rw [hF hp hL hC ⟨hcfgC.symm, hcv, htl, hmcl, hel, hdl, hdc, hdv⟩ hte] at hmC
  exact dpl_mem_uncarve hcfgHC hmC

private theorem dpl_assign_pre {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {u : BitVec 32} {Q : Post []} {X : XPost}
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (hincL : hL.inconsistent = h.inconsistent)
    (hu_lt : u.toNat < 2 * hL.cur_vars.toNat) (hu0 : vsL.values[u.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hm : DplMem F hp h hL vsL R m)
    (hK : ∀ (h1 : FullHdr) (vs1 : ArrVals) (m1 : Mem 64),
      DplStateOk F F0 F_cur hp h vs R h1 vs1 m1 → Q () m1) :
    assignAtLevelSpecWith F (hp, u, 0xFFFFFFFF#32, 0#32, ()) m Q X := by
  have hte_lt : hL.trail_end.toNat < hL.cur_vars.toNat :=
    level0WitnessInv_trail_end_lt_of_unassigned hwL hu_lt hu0
  refine ⟨hL, vsL, R, hbL, hlenL, hu_lt, hte_lt, hu0, rfl, dpl_mem_uncarve hfrL.hdr.cfg hm, ?_⟩
  intro flags' phases' unass' unfl' qsi' qss' qf' ql' hl' qp' qn' hp' ps' m1
    hfl_len hph_len hqp_len hqn_len hhp_len hps_len v h1 vs1 hm1
  obtain ⟨hb1, hlen1, hw1⟩ := level0WitnessInv_assignLvl0_deact hbL hlenL hwL hu_lt hu0 hent
    hfl_len hph_len hqp_len hqn_len hhp_len hps_len unass' unfl' qsi' qss' qf' ql' hl'
  have hte_inc : (hL.trail_end + 1#64).toNat = hL.trail_end.toNat + 1 :=
    dpl_add64 (Nat.lt_trans (Nat.add_lt_add_right
      (Nat.lt_trans (Nat.lt_of_lt_of_le hte_lt hbL.cur_vars_le) (dpl_lt29 hbL.max_vars_lt)) 1)
      (by decide))
  have hfr1 : DensePropFrame h h1 vs vs1 :=
    ⟨{ hfrL.hdr with cfg := hfrL.hdr.cfg }, hfrL.arena_len, hfrL.first_reducible, hfrL.wlen,
     hfrL.fuel, hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk, hfrL.arena_refs, hfrL.arena_tail⟩
  exact hK h1 vs1 m1 ⟨hfr1, hb1, hlen1, hw1, hndL, hprL,
    Nat.le_trans hteL (hte_inc.symm ▸ Nat.le_succ _), hincL, dpl_mem_carve hfr1.hdr.cfg hm1⟩

private theorem dpl_mark_garb_step {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {cr : BitVec 32} {ag' : BitVec 64} {m' : Mem 64}
    {Goal : Mem 64 → Prop}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (hincL : hL.inconsistent = h.inconsistent)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hcr_lt : cr.toNat < vsL.arena.length)
    (hm' : (Eq ((hL.set_arena_garbage ag').At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena (vsL.arena.set cr.toNat (vsL.arena[cr.toNat]'hcr_lt |||
        0x00080000#32)) ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) m')
    (hK : ∀ (h1 : FullHdr) (vs1 : ArrVals), DplStateOk F F0 F_cur hp h vs R h1 vs1 m' → Goal m') :
    Goal m' := by
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have halen : hL.arena_len.toNat ≤ vsL.arena.length := har_len.symm ▸ hbL.arena_len_le
  obtain ⟨hrefs, hw1, hnd1⟩ := level0WitnessInv_markGarb halen hwL hcr_mem ag'
  have hhdr : arenaHdr vsL.arena cr.toNat = vsL.arena[cr.toNat]'hcr_lt := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
  let h1 := hL.set_arena_garbage ag'
  let vs1 :=
    { vsL with arena := vsL.arena.set cr.toNat (arenaHdr vsL.arena cr.toNat ||| 0x00080000#32) }
  refine hK h1 vs1
    ⟨⟨{ hfrL.hdr with cfg := hfrL.hdr.cfg }, hfrL.arena_len, hfrL.first_reducible, hfrL.wlen,
      hfrL.fuel, hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk, hrefs.trans hfrL.arena_refs,
      fun idx hi => (List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
          (hfrL.arena_len ▸ (arenaScanRefs_mem_bounds hcr_mem).2)) hi))).trans
        (hfrL.arena_tail idx hi)⟩,
     { hbL with }, fun a ha => by
       cases a with
       | arena =>
         change (vsL.arena.set _ _).length = hL.arena_cap.toNat
         rw [List.length_set]; exact har_len
       | _ => exact hlenL _ ha,
     hw1, hnd1 hndL, hprL, hteL, hincL, ?_⟩
  have hrest : ArrSet h DplRest vs1 = ArrSet h DplRest vsL :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
  dsimp only [DplMem]
  rw [hrest, ← hF hp hL h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl]
  simpa only [hhdr, h1, vs1] using hm'

private theorem dpl_bin_prep {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstkL : List (BitVec 32)} {nl : BitVec 32} {p end64 : BitVec 64}
    (hwstk_eq : wstkL = wstk) (hend_le : end64.toNat ≤ wstk.length)
    (hwstk_bd : wstk.length < 2 ^ 61)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk nl.toNat p.toNat (end64.toNat - p.toNat))
    (hnl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [nl.toNat ^^^ 1]))
    (hp_lt : p.toNat < end64.toNat)
    (hbin : (wstkL[p.toNat]'(hwstk_eq.symm ▸ Nat.lt_of_lt_of_le hp_lt hend_le) &&&
      0x80000000#32) ≠ 0#32) :
    let w0 := wstkL[p.toNat]'(hwstk_eq.symm ▸ Nat.lt_of_lt_of_le hp_lt hend_le)
    (p + 1#64).toNat = p.toNat + 1 ∧
    end64.toNat - (p + 1#64).toNat < end64.toNat - p.toNat ∧
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    DenseWatchSliceOk F_cur cv al ar wstk nl.toNat (p + 1#64).toNat
      (end64.toNat - (p + 1#64).toNat) := by
  have hp_stk : p.toNat < wstkL.length := hwstk_eq.symm ▸ Nat.lt_of_lt_of_le hp_lt hend_le
  have hw0_at : wstk[p.toNat]? = some (wstkL[p.toNat]'hp_stk) := by
    rw [← hwstk_eq, List.getElem?_eq_getElem hp_stk]
  obtain ⟨_, hot_lt, hbin_ent, hslice1⟩ :=
    denseSlice_step_bin hslice (Nat.sub_pos_of_lt hp_lt) hw0_at hbin
  have hot_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [((wstkL[p.toNat]'hp_stk) &&& 0x7FFFFFFF#32).toNat]) := by
    simpa only [↓reduceIte] using dense_resolve_bin_unit hbin_ent (Or.inl rfl) hnl_ent
  have hp1_eq : (p + 1#64).toNat = p.toNat + 1 :=
    dpl_add64 (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans (Nat.lt_of_lt_of_le hp_lt hend_le)
      hwstk_bd) 1) (by decide))
  exact ⟨hp1_eq, hp1_eq.symm ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self _), hot_lt, hot_ent,
    denseSlice_congr hp1_eq.symm (by rw [hp1_eq, Nat.sub_sub]) hslice1⟩

private theorem dpl_occ_skip {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstkL : List (BitVec 32)} {nl : BitVec 32} {p end64 : BitVec 64}
    (hwstk_eq : wstkL = wstk) (hend_le : end64.toNat ≤ wstk.length)
    (hwstk_bd : wstk.length < 2 ^ 61)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk nl.toNat p.toNat (end64.toNat - p.toNat))
    (hp_lt : p.toNat < end64.toNat)
    (hocc : (wstkL[p.toNat]'(hwstk_eq.symm ▸ Nat.lt_of_lt_of_le hp_lt hend_le) &&&
      0x80000000#32) = 0#32) :
    (p + 1#64 + 1#64).toNat ≤ end64.toNat ∧
    end64.toNat - (p + 1#64 + 1#64).toNat < end64.toNat - p.toNat ∧
    DenseWatchSliceOk F_cur cv al ar wstk nl.toNat (p + 1#64 + 1#64).toNat
      (end64.toNat - (p + 1#64 + 1#64).toNat) := by
  have hp_stk : p.toNat < wstkL.length := hwstk_eq.symm ▸ Nat.lt_of_lt_of_le hp_lt hend_le
  have hw0_at : wstk[p.toNat]? = some (wstkL[p.toNat]'hp_stk) := by
    rw [← hwstk_eq, List.getElem?_eq_getElem hp_stk]
  obtain ⟨_, h2rem, _, _, _, _, hslice2⟩ :=
    denseSlice_step_occ hslice (Nat.sub_pos_of_lt hp_lt) hw0_at hocc
  have hp_bd : p.toNat < 2 ^ 61 := Nat.lt_trans (Nat.lt_of_lt_of_le hp_lt hend_le) hwstk_bd
  have hp1_eq : (p + 1#64).toNat = p.toNat + 1 :=
    dpl_add64 (Nat.lt_trans (Nat.add_lt_add_right hp_bd 1) (by decide))
  have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
    rw [dpl_add64 (b := 1#64) (by
      rw [hp1_eq, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.add_assoc]
      exact Nat.lt_trans (Nat.add_lt_add_right hp_bd 2) (by decide)), hp1_eq]
    rfl
  have hp2_le : p.toNat + 2 ≤ end64.toNat :=
    Nat.add_comm 2 p.toNat ▸ Nat.add_le_of_le_sub (Nat.le_of_lt hp_lt) h2rem
  exact ⟨hp2_eq.symm ▸ hp2_le,
    hp2_eq.symm ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)),
    denseSlice_congr hp2_eq.symm (by rw [hp2_eq, Nat.sub_sub]) hslice2⟩

private theorem dpl_all_false_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hL : FullHdr} {vsL : ArrVals} {cr : Nat}
    (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hcr_mem : cr ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr = false)
    (hbd : cr + 3 + arenaClauseSize vsL.arena cr ≤ vsL.arena.length)
    (hall : ∀ k < arenaClauseSize vsL.arena cr,
      vsL.values[(vsL.arena[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).Unsat :=
  dense_clause_all_false_unsat hwL (hwL.arena.entails cr hcr_mem hng)
    (hwL.arena.lits_lt cr hcr_mem hng) fun l hl => by
      obtain ⟨k, hk, heq⟩ := (arenaClauseLits_mem_iff hbd).mp hl; rw [← heq]; exact hall k hk

private theorem dpl_one_unass_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hL : FullHdr} {vsL : ArrVals} {cr u : Nat}
    (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hcr_mem : cr ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr = false)
    (hbd : cr + 3 + arenaClauseSize vsL.arena cr ≤ vsL.arena.length)
    (hoth : ∀ k < arenaClauseSize vsL.arena cr,
      (vsL.arena[cr + 3 + k]?.getD 0#32).toNat ≠ u →
      vsL.values[(vsL.arena[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [u]) :=
  dense_clause_one_unass_entails hwL (hwL.arena.entails cr hcr_mem hng)
    (hwL.arena.lits_lt cr hcr_mem hng) fun l hl hne => by
      obtain ⟨k, hk, heq⟩ := (arenaClauseLits_mem_iff hbd).mp hl
      rw [← heq] at hne ⊢; exact hoth k hk hne

private theorem dpl_scan_step_zero {cv cr csz : Nat} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)} {nf u ii cl : BitVec 32}
    (hinv : DplScanInv cv cr csz ar vals false nf u ii)
    (hii_lt : ii.toNat < csz) (hni : (ii + 1#32).toNat = ii.toNat + 1)
    (hnf_le1 : (nf + 1#32).toNat ≤ 1)
    (hcl_eq : ar[cr + 3 + ii.toNat]?.getD 0#32 = cl)
    (hcl_lt : cl.toNat < 2 * cv) (hcl0 : vals[cl.toNat]?.getD 0#8 = 0#8) :
    DplScanInv cv cr csz ar vals false (nf + 1#32) cl (ii + 1#32) := by
  have hnf1 : (nf + 1#32).toNat = nf.toNat + 1 :=
    dpl_add32 (Nat.lt_of_le_of_lt (Nat.add_le_add_right hinv.2.1 1) (by decide))
  have hnf_z : nf.toNat = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (show nf.toNat + 1 ≤ 1 from hnf1 ▸ hnf_le1))
  refine ⟨hni.symm ▸ Nat.succ_le_of_lt hii_lt, hnf_le1,
    fun _ h0 => absurd (hnf1.symm.trans h0) (Nat.succ_ne_zero _),
    fun _ _ => ⟨hcl_lt, hcl0, fun k hk hne => ?_⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (hni ▸ hk) with hki | rfl
  · exact hinv.2.2.1 rfl hnf_z k hki
  · rw [hcl_eq] at hne; exact absurd rfl hne

private theorem dpl_scan_step_neg {cv cr csz : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {nf u ii cl : BitVec 32}
    (hinv : DplScanInv cv cr csz ar vals false nf u ii)
    (hii_lt : ii.toNat < csz) (hni : (ii + 1#32).toNat = ii.toNat + 1)
    (hcl_eq : ar[cr + 3 + ii.toNat]?.getD 0#32 = cl) (hcl_neg : vals[cl.toNat]?.getD 0#8 = 0xFF#8) :
    DplScanInv cv cr csz ar vals false nf u (ii + 1#32) := by
  refine ⟨hni.symm ▸ Nat.succ_le_of_lt hii_lt, hinv.2.1, fun _ h0 k hk => ?_, fun _ h1 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (hni ▸ hk) with hki | rfl
    · exact hinv.2.2.1 rfl h0 k hki
    · rw [hcl_eq]; exact hcl_neg
  · obtain ⟨hu, hvu, hoth⟩ := hinv.2.2.2 rfl h1
    refine ⟨hu, hvu, fun k hk hne => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hni ▸ hk) with hki | rfl
    · exact hoth k hki hne
    · rw [hcl_eq]; exact hcl_neg

private theorem dpl_dec_clause_count_pres {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {hdr0 : BitVec 32} {mD : Mem 64}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (hincL : hL.inconsistent = h.inconsistent)
    (hmD : (Eq ((decClauseCountHdr hL hdr0).At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) mD) :
    DplStateOk F F0 F_cur hp h vs R (decClauseCountHdr hL hdr0) vsL mD := by
  have hmk : ∀ (hD : FullHdr), DenseHdrFrame hL hD →
      hD.arena_len = hL.arena_len → hD.first_reducible = hL.first_reducible →
      hD.wlen = hL.wlen → hD.fuel = hL.fuel → hD.dense_mode = hL.dense_mode →
      hD.cur_level = hL.cur_level → hD.trail_end = hL.trail_end →
      hD.propagated = hL.propagated → hD.inconsistent = hL.inconsistent →
      (Eq (hD.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
        array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
        array (t := i32) h.arena vsL.arena ⋆ ArrSet h DplRest vsL ⋆ F hp hL ⋆ R) mD →
      DplStateOk F F0 F_cur hp h vs R hD vsL mD :=
    fun hD hhd hal hfr hwl hfl hdm hcl hte hpr hinc hm => by
      have hmv : hD.max_vars = hL.max_vars := congrArg FullHdrCfg.max_vars hhd.cfg
      have hac : hD.arena_cap = hL.arena_cap := congrArg FullHdrCfg.arena_cap hhd.cfg
      have hwc : hD.wcap = hL.wcap := congrArg FullHdrCfg.wcap hhd.cfg
      refine ⟨⟨hfrL.hdr.trans hhd, hal.trans hfrL.arena_len, hfr.trans hfrL.first_reducible,
          hwl.trans hfrL.wlen, hfl.trans hfrL.fuel, hdm.trans hfrL.dense_mode, hfrL.watch_vec,
          hfrL.watch_stk, hal.symm ▸ hfrL.arena_refs, hfrL.arena_tail⟩,
        ⟨hmv.symm ▸ hbL.max_vars_lt, hac.symm ▸ hbL.arena_cap_lt, hwc.symm ▸ hbL.wcap_lt,
          hhd.cur_vars.symm ▸ hmv.symm ▸ hbL.cur_vars_le, hal.symm ▸ hac.symm ▸ hbL.arena_len_le,
          hwl.symm ▸ hwc.symm ▸ hbL.wlen_le, hte.symm ▸ hhd.cur_vars.symm ▸ hbL.trail_end_le,
          hpr.symm ▸ hte.symm ▸ hbL.propagated_le⟩,
        fun a ha => by rw [expectedArrLen_congr_hdr hhd.cfg]; exact hlenL a ha,
        ⟨hcl.trans hwL.cur_level_zero, hhd.cur_vars.symm ▸ hwL.ext_sound,
          fun hn => hwL.inconsistent_sound (hinc.symm ▸ hn),
          hhd.cur_vars.symm ▸ hal.symm ▸ hwL.arena,
          hhd.cur_vars.symm ▸ hal.symm ▸ hwl.symm ▸ hdm.symm ▸ hwL.watches,
          hte.symm ▸ hhd.cur_vars.symm ▸ hwL.trail_lits_lt, hte.symm ▸ hwL.trail_vars_nodup,
          hhd.cur_vars.symm ▸ hwL.vals_domain, hhd.cur_vars.symm ▸ hwL.vals_neg_iff,
          hte.symm ▸ hwL.trail_vals_true, hhd.cur_vars.symm ▸ hwL.vals_lvl_zero,
          hhd.cur_vars.symm ▸ hwL.vals_level0_sound, hte.symm ▸ hwL.trail_pos_inv,
          hhd.cur_vars.symm ▸ hwL.vals_level0_rsn_none, hal.symm ▸ hwL.srch_ok⟩,
        hal.symm ▸ hndL, hpr.trans hprL, hte.symm ▸ hteL, hinc.trans hincL,
        by dsimp only [DplMem]; rw [← hF hp hL hD hhd hte]; exact hm⟩
  unfold decClauseCountHdr at hmD ⊢
  by_cases h1 : (hdr0 &&& 0x00080000#32) ≠ 0#32
  · rw [ite_eq_left h1] at hmD ⊢
    exact hmk hL (DenseHdrFrame.refl hL) rfl rfl rfl rfl rfl rfl rfl rfl rfl hmD
  · rw [ite_eq_right h1] at hmD ⊢
    by_cases h2 : (hdr0 &&& 0x00400000#32) ≠ 0#32
    · rw [ite_eq_left h2] at hmD ⊢
      by_cases h3 : 0#64 < hL.num_redundant
      · rw [ite_eq_left h3] at hmD ⊢
        exact hmk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl hmD
      · rw [ite_eq_right h3] at hmD ⊢
        exact hmk hL (DenseHdrFrame.refl hL) rfl rfl rfl rfl rfl rfl rfl rfl rfl hmD
    · rw [ite_eq_right h2] at hmD ⊢
      by_cases h3 : 0#64 < hL.num_irred
      · rw [ite_eq_left h3] at hmD ⊢
        exact hmk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl hmD
      · rw [ite_eq_right h3] at hmD ⊢
        exact hmk hL (DenseHdrFrame.refl hL) rfl rfl rfl rfl rfl rfl rfl rfl rfl hmD

private theorem dpl_bin_confl_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {ml : Mem 64} {nl32 ot : BitVec 32} {Q : Post [.bool]} {X : XPost}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (huns : (cnfOfClauses F_cur).Unsat) (hmL : DplMem F hp h hL vsL R ml)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
      Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.propagated = h.propagated → h.trail_end.toNat ≤ h'.trail_end.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (ok = true → h'.inconsistent = h.inconsistent) →
      (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var hp, .imm 1024#64, ())) fun p1 =>
       .store (t := i64) (.imm 1#64) (.var p1.1)
         (.let_ (Op.mk (.add i64) (.var hp, .imm 528#64, ())) fun p2 =>
          .store (t := i64) (.imm 1#64) (.var p2.1)
            (.let_ (Op.mk (.zext 32 64) (.var nl32, ())) fun z1 =>
             .let_ (Op.mk (.add i64) (.var hp, .imm 536#64, ())) fun p3 =>
             .store (t := i64) (.var z1.1) (.var p3.1)
               (.let_ (Op.mk (.zext 32 64) (.var ot, ())) fun z2 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 544#64, ())) fun p4 =>
                .store (t := i64) (.var z2.1) (.var p4.1) (.ret (.imm false, ())))))) ml := by
  let hL1 := hL.set_inconsistent 1#64
  let hL2 := hL1.set_confl_type 1#64
  let hL3 := hL2.set_confl_lit0 (nl32.setWidth 64)
  exact dpl_st_hdr rfl (by decide) hL.slice_inconsistent (hL.set_inconsistent_toBytes 1#64) hmL
    fun _ hm1 => dpl_st_hdr rfl (by decide) hL1.slice_confl_type (hL1.set_confl_type_toBytes 1#64)
      hm1 fun _ hm2 => dpl_zext32 <|
    dpl_st_hdr rfl (by decide) hL2.slice_confl_lit0 (hL2.set_confl_lit0_toBytes _) hm2
      fun _ hm3 => dpl_zext32 <|
    dpl_st_hdr rfl (by decide) hL3.slice_confl_lit1 (hL3.set_confl_lit1_toBytes _) hm3
      fun _ hm4 => head_wp_ret rfl <| dpl_conflict_exit hF hfrL hbL hlenL hwL hndL hprL hteL huns
        hm4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hQ

private theorem dpl_cl_confl_wp {Γ : Env} {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr} {vs vsL : ArrVals}
    {R : Mem 64 → Prop} {ml : Mem 64} {cr : BitVec 32} {Q : Post [.bool]} {X : XPost}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL densePropArrs vsL) (hwL : Level0WitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hprL : hL.propagated = h.propagated) (hteL : h.trail_end.toNat ≤ hL.trail_end.toNat)
    (huns : (cnfOfClauses F_cur).Unsat) (hmL : DplMem F hp h hL vsL R ml)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' densePropArrs vs' →
      Level0WitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.propagated = h.propagated → h.trail_end.toNat ≤ h'.trail_end.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (ok = true → h'.inconsistent = h.inconsistent) →
      (Eq (h'.At hp) ⋆ ArrSet h' densePropArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var hp, .imm 1024#64, ())) fun p1 =>
       .store (t := i64) (.imm 1#64) (.var p1.1)
         (.let_ (Op.mk (.add i64) (.var hp, .imm 528#64, ())) fun p2 =>
          .store (t := i64) (.imm 2#64) (.var p2.1)
            (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun z1 =>
             .let_ (Op.mk (.add i64) (.var hp, .imm 176#64, ())) fun p3 =>
             .store (t := i64) (.var z1.1) (.var p3.1) (.ret (.imm false, ()))))) ml := by
  let hL1 := hL.set_inconsistent 1#64
  let hL2 := hL1.set_confl_type 2#64
  exact dpl_st_hdr rfl (by decide) hL.slice_inconsistent (hL.set_inconsistent_toBytes 1#64) hmL
    fun _ hm1 => dpl_st_hdr rfl (by decide) hL1.slice_confl_type (hL1.set_confl_type_toBytes 2#64)
      hm1 fun _ hm2 => dpl_zext32 <|
    dpl_st_hdr rfl (by decide) hL2.slice_confl_ref (hL2.set_confl_ref_toBytes _) hm2
      fun _ hm3 => head_wp_ret rfl <| dpl_conflict_exit hF hfrL hbL hlenL hwL hndL hprL hteL huns
        hm3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hQ

private theorem dpl_rest_set_arena (h : FullHdr) (vsE : ArrVals) (ar : List (BitVec 32)) :
    ArrSet h DplRest { vsE with arena := ar } = ArrSet h DplRest vsE :=
  ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)

/-! ## 2. Framed & Unframed `kissat_dense_propagate_literal` WP Soundness Proofs -/

/-- Framed WP soundness proof for `kissat_dense_propagate_literal`. -/
public theorem kissat_dense_propagate_literal_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, densePropLitSpecWith F a m Q X →
      Func.wp Γ kissat_dense_propagate_literal_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb0, hlen0, hw0, hnd0, hdm0, hm0, hQ⟩
  have hmv29 : h.max_vars.toNat < 2 ^ 29 := dpl_lt29 hb0.max_vars_lt
  have hac29 : h.arena_cap.toNat < 2 ^ 29 := dpl_lt29 hb0.arena_cap_lt
  have hwc29 : h.wcap.toNat < 2 ^ 29 := dpl_lt29 hb0.wcap_lt
  have hvals0_len : vs.values.length = 2 * h.max_vars.toNat := hlen0 .values (by decide)
  have hwvec0_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen0 .watch_vec (by decide)
  have hwstk0_len : vs.watch_stk.length = h.wcap.toNat := hlen0 .watch_stk (by decide)
  have hnlits : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    dpl_shl1 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_le_of_lt hb0.cur_vars_le hmv29) (by decide)) (by decide))
  replace hm0 := dpl_mem_carve rfl hm0
  let nl32 := lit ^^^ 1#32
  have hret_tr : ∀ hE vsE mE, DplStateOk F F0 F_cur hp h vs R hE vsE mE →
      wp Γ Q X (.ret (.imm true, ())) mE :=
    fun hE vsE mE ⟨hfrE, hbE, hlenE, hwE, hndE, hprE, hteE, hincE, hmE⟩ =>
      head_wp_ret rfl <| hQ true hE vsE mE hfrE hbE hlenE hwE hndE hprE hteE
        (fun hf => Bool.noConfusion hf) (fun _ => hincE) (dpl_mem_uncarve hfrE.hdr.cfg hmE)
  show wp Γ Q X (@kissat_dense_propagate_literal_body Val Cont (hp, lit, ())) m
  refine head_wp_xor (va := lit) (vb := 1#32) rfl rfl <|
    dpl_ld_hdr (by decide) h.slice_cur_vars hm0 <| dpl_shl1_64 <| dpl_zext32 <|
    dpl_jnz_uge64 (fun _ => hret_tr h vs m
      ⟨DensePropFrame.refl h vs, hb0, hlen0, hw0, hnd0, rfl, Nat.le_refl _, rfl, hm0⟩)
      fun hnl_lt => ?_
  rw [dpl_z64, hnlits] at hnl_lt
  have hnl_v : nl32.toNat < vs.values.length :=
    hvals0_len.symm ▸ Nat.lt_of_lt_of_le hnl_lt (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
  refine dpl_ld_hdr (by decide) h.slice_values hm0 <| dpl_zext32 <|
    dpl_ld_vals hm0 (dpl_z64 nl32) hnl_v <|
    dpl_jnz_i8_sge0 (fun _ => hret_tr h vs m
      ⟨DensePropFrame.refl h vs, hb0, hlen0, hw0, hnd0, rfl, Nat.le_refl _, rfl, hm0⟩)
      fun hnot => ?_
  have hnl_val : vs.values[nl32.toNat]?.getD 0#8 = 0xFF#8 := by
    have hdom := hw0.vals_domain nl32.toNat hnl_lt
    rw [List.getElem?_eq_getElem hnl_v, Option.getD_some] at hdom ⊢
    rcases hdom with h0 | h1 | hff
    · rw [h0] at hnot; cases hnot
    · rw [h1] at hnot; cases hnot
    · exact hff
  have hnl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [nl32.toNat ^^^ 1]) :=
    dense_vals_false_entails hw0 hnl_lt hnl_val
  have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw0.watches; unfold ModeWatchesInv at hm; simpa [hdm0] using hm
  have hmul4 : 2 * (2 * h.max_vars.toNat) = 4 * h.max_vars.toNat := by
    rw [← Nat.mul_assoc]
  have hnl2_lt : 2 * nl32.toNat < vs.watch_vec.length :=
    hwvec0_len.symm ▸ hmul4 ▸ Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hnl_lt (by decide))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hb0.cur_vars_le))
  have hnl21_lt : 2 * nl32.toNat + 1 < vs.watch_vec.length := by
    have h1 : 2 * (nl32.toNat + 1) ≤ 4 * h.max_vars.toNat :=
      hmul4 ▸ Nat.mul_le_mul_left 2
        (Nat.le_trans (Nat.succ_le_of_lt hnl_lt) (Nat.mul_le_mul_left 2 hb0.cur_vars_le))
    rw [hwvec0_len]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
  have hshl_nl : (nl32.setWidth 64 <<< (1 : Nat)).toNat = 2 * nl32.toNat := by
    rw [dpl_shl1 (by
      rw [dpl_z64]
      exact Nat.lt_trans (hwvec0_len ▸ hnl2_lt)
        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv29 (by decide)) (by decide))), dpl_z64]
  have hshl_nl1 : (nl32.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * nl32.toNat + 1 :=
    (dpl_add64 (b := 1#64) (by
      rw [hshl_nl]
      exact Nat.lt_trans (hwvec0_len ▸ hnl21_lt)
        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv29 (by decide)) (by decide)))).trans
      (congrArg (· + 1) hshl_nl)
  refine dpl_ld_hdr (by decide) h.slice_watch_vec hm0 <|
    dpl_ld_hdr (by decide) h.slice_watch_stk hm0 <| dpl_ld_hdr (by decide) h.slice_arena hm0 <|
    dpl_zext32 <| dpl_shl1_64 <| dpl_ld_wvec hm0 hshl_nl hnl2_lt <| dpl_zext32 <|
    dpl_zext32 <| dpl_shl1_64 <| dpl_add64_i <| dpl_ld_wvec hm0 hshl_nl1 hnl21_lt <|
    dpl_zext32 <| dpl_add64_v ?_
  let off64 := (vs.watch_vec[2 * nl32.toNat]'hnl2_lt).setWidth 64
  let sz64 := (vs.watch_vec[2 * nl32.toNat + 1]'hnl21_lt).setWidth 64
  let end64 := off64 + sz64
  have hoff_eq : off64.toNat = watchOff vs.watch_vec nl32.toNat := by
    dsimp only [off64]; unfold watchOff
    rw [dpl_z64, List.getElem?_eq_getElem hnl2_lt, Option.getD_some]
  have hsz_eq : sz64.toNat = watchSize vs.watch_vec nl32.toNat := by
    dsimp only [sz64]; unfold watchSize
    rw [dpl_z64, List.getElem?_eq_getElem hnl21_lt, Option.getD_some]
  have hbd_nl := hdw0.layout.bounds nl32.toNat hnl_lt
  have hend_eq : end64.toNat = off64.toNat + sz64.toNat :=
    dpl_add64 (Nat.lt_of_le_of_lt (Nat.le_trans (hoff_eq.symm ▸ hsz_eq.symm ▸ hbd_nl) hb0.wlen_le)
      (Nat.lt_trans hwc29 (by decide)))
  have hend_le_stk : end64.toNat ≤ vs.watch_stk.length :=
    hwstk0_len.symm ▸ Nat.le_trans (hend_eq.symm ▸ hoff_eq.symm ▸ hsz_eq.symm ▸ hbd_nl) hb0.wlen_le
  have hwstk_bd61 : vs.watch_stk.length < 2 ^ 61 := hwstk0_len.symm ▸ Nat.lt_trans hwc29 (by decide)
  refine wp_join_group (ts := [i64])
    (fun _ mE => ∃ hE vsE, DplStateOk F F0 F_cur hp h vs R hE vsE mE)
    (fun _ _ mE ⟨hE, vsE, hstE⟩ => by rw [Blocks.get_here]; exact hret_tr hE vsE mE hstE)
    fun _ hExit => ?_
  let St := BitVec 64 × FullHdr × ArrVals
  refine wp_while_state1 (α := St) (fun st => st.1) (fun st => end64.toNat - st.1.toNat)
    (fun st ml => st.1.toNat ≤ end64.toNat ∧ DplStateOk F F0 F_cur hp h vs R st.2.1 st.2.2 ml ∧
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat st.2.2.arena vs.watch_stk
        nl32.toNat st.1.toNat (end64.toNat - st.1.toNat))
    (fun _ hLoop => head_wp_jump rfl rfl <| hLoop (off64, h, vs) m
      ⟨hend_eq.symm ▸ Nat.le_add_right _ _,
        ⟨DensePropFrame.refl h vs, hb0, hlen0, hw0, hnd0, rfl, Nat.le_refl _, rfl, hm0⟩,
        denseSlice_congr hoff_eq.symm (by rw [hend_eq, Nat.add_sub_cancel_left, hsz_eq])
          (hdw0.slices nl32.toNat hnl_lt)⟩)
    fun Jloop ⟨p, hL, vsL⟩ ml
      ⟨_, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hsliceL⟩ hLoop => ?_
  rw [Blocks.get_here]; dsimp only
  have hcvL : hL.cur_vars = h.cur_vars := hfrL.hdr.cur_vars
  have halL : hL.arena_len = h.arena_len := hfrL.arena_len
  have hmvL : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrL.hdr.cfg
  have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrL.hdr.cfg
  have hflL : hL.flags = h.flags := congrArg FullHdrCfg.flags hfrL.hdr.cfg
  have hvalsL_len : vsL.values.length = 2 * h.max_vars.toNat := hmvL ▸ hlenL .values (by decide)
  have harL_len : vsL.arena.length = h.arena_cap.toNat := hacL ▸ hlenL .arena (by decide)
  have hflL_len : vsL.flags.length = h.max_vars.toNat := hmvL ▸ hlenL .flags (by decide)
  have hwstkL_eq : vsL.watch_stk = vs.watch_stk := hfrL.watch_stk
  refine dpl_jnz_ult64 (fun hp_lt => ?_) fun _ =>
    head_wp_jump rfl rfl <| hExit (p, ()) ml
      ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩
  have hp_stk : p.toNat < vsL.watch_stk.length :=
    hwstkL_eq.symm ▸ Nat.lt_of_lt_of_le hp_lt hend_le_stk
  refine dpl_ld_wstk hmL rfl hp_stk <| dpl_add64_i ?_
  let w0 := vsL.watch_stk[p.toNat]'hp_stk
  refine dpl_jnz_and32_ne0 (fun hbin => ?_) fun hocc => ?_
  · obtain ⟨hp1, hlt1, hot_lt, hot_ent, hslice1⟩ :=
      dpl_bin_prep hwstkL_eq hend_le_stk hwstk_bd61 hsliceL hnl_ent hp_lt hbin
    let ot := w0 &&& 0x7FFFFFFF#32
    have hcont1 : wp Γ Q X (.jump Jloop (.var (p + 1#64), ())) ml :=
      head_wp_jump rfl rfl <| hLoop (p + 1#64, hL, vsL) ml hlt1
        ⟨hp1.symm ▸ Nat.succ_le_of_lt hp_lt,
          ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hslice1⟩
    refine head_wp_and (va := w0) (vb := 0x7FFFFFFF#32) rfl rfl <| dpl_zext32 <|
      dpl_jnz_uge64 (fun _ => hcont1) fun _ => ?_
    have hot_bd : ot.toNat < vsL.values.length :=
      hvalsL_len.symm ▸ Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
    refine dpl_zext32 <| dpl_ld_vals hmL (dpl_z64 ot) hot_bd <|
      dpl_jnz_i8_sgt0 (fun _ => hcont1) fun hnp => ?_
    have hdom_ot := hwL.vals_domain ot.toNat (hcvL.symm ▸ hot_lt)
    rw [List.getElem?_eq_getElem hot_bd, Option.getD_some] at hdom_ot
    refine dpl_zext32 <| dpl_ld_vals hmL (dpl_z64 ot) hot_bd <|
      dpl_jnz_i8_slt0 (fun hlt0 => ?_) fun hnn => ?_
    · have hneg : vsL.values[ot.toNat]?.getD 0#8 = 0xFF#8 := by
        rw [List.getElem?_eq_getElem hot_bd, Option.getD_some]
        exact (bv8_sext32_slt0_iff hdom_ot).mp hlt0
      have huns := dense_unsat_of_lit_neg hot_ent
        (dense_vals_false_entails hwL (hcvL.symm ▸ hot_lt) hneg)
      exact dpl_bin_confl_wp hF hfrL hbL hlenL hwL hndL hprL hteL huns hmL hQ
    · have hot0 : vsL.values[ot.toNat]?.getD 0#8 = 0#8 := by
        rw [List.getElem?_eq_getElem hot_bd, Option.getD_some]
        exact bv8_dom_zero_of_not_pos_neg hdom_ot (by rw [hnp]; decide) (by rw [hnn]; decide)
      refine dpl_ld_hdr (by decide) hL.slice_flags hmL <|
        wp_join_group (ts := []) (fun _ mN => ∃ h1 vs1, DplStateOk F F0 F_cur hp h vs R h1 vs1 mN ∧
          DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
            nl32.toNat (p + 1#64).toNat (end64.toNat - (p + 1#64).toNat))
          (fun _ _ mN ⟨h1, vs1, hst1, hsl1⟩ => by
            rw [Blocks.get_here]
            exact head_wp_jump rfl rfl <| hLoop (p + 1#64, h1, vs1) mN hlt1
              ⟨hp1.symm ▸ Nat.succ_le_of_lt hp_lt, hst1, hsl1⟩)
          fun J hJ => ?_
      have hskip1 : wp Γ Q X (.jump J ()) ml := head_wp_jump rfl rfl <| hJ () ml
        ⟨hL, vsL, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hslice1⟩
      have hotv_lt : (ot >>> (1 : Nat)).toNat < vsL.flags.length := by
        have hdiv : (ot >>> (1 : Nat)).toNat < h.cur_vars.toNat := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 _ ▸ hot_lt)
        exact hflL_len.symm ▸ Nat.lt_of_lt_of_le hdiv hb0.cur_vars_le
      refine head_wp_lshr_imm (va := ot) (c := 1) rfl rfl <| dpl_zext32 <|
        dpl_ld_hdr (by decide) hL.slice_cur_vars hmL <|
        dpl_jnz_ult64 (fun _ => ?_) (fun _ => hskip1)
      rw [hflL]
      refine head_wp_lshr_imm (va := ot) (c := 1) rfl rfl <| dpl_zext32 <|
        dpl_ld_flags hmL (dpl_z64 _) hotv_lt <|
        dpl_jnz_and32_eq0 (fun _ => ?_) (fun _ => hskip1)
      refine head_wp_call rfl <| hAssign (hp, ot, 0xFFFFFFFF#32, 0#32, ()) ml _ X <|
        dpl_assign_pre hfrL hbL hlenL hwL hndL hprL hteL hincL (hcvL.symm ▸ hot_lt) hot0 hot_ent hmL
          fun h1 vs1 m1 hst1 => head_wp_jump rfl rfl <| hJ () m1
            ⟨h1, vs1, hst1, dpl_slice_trans hfrL hst1.1 hslice1⟩
  · have hskip_occ := dpl_occ_skip hwstkL_eq hend_le_stk hwstk_bd61 hsliceL hp_lt hocc
    have hp1_eq : (p + 1#64).toNat = p.toNat + 1 :=
      dpl_add64 (Nat.lt_trans (Nat.add_lt_add_right
        (Nat.lt_trans (Nat.lt_of_lt_of_le hp_lt hend_le_stk) hwstk_bd61) 1) (by decide))
    refine dpl_jnz_uge64 (fun _ => head_wp_jump rfl rfl <| hExit (p + 1#64, ()) ml
      ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩) fun hp1_lt => ?_
    have hp1_stk : p.toNat + 1 < vsL.watch_stk.length :=
      hwstkL_eq.symm ▸ Nat.lt_of_lt_of_le (hp1_eq ▸ hp1_lt) hend_le_stk
    have hcont2 : wp Γ Q X (.jump Jloop (.var (p + 1#64 + 1#64), ())) ml :=
      head_wp_jump rfl rfl <| hLoop (p + 1#64 + 1#64, hL, vsL) ml hskip_occ.2.1
        ⟨hskip_occ.1, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hskip_occ.2.2⟩
    refine dpl_ld_wstk hmL hp1_eq hp1_stk <| dpl_add64_i ?_
    have hw0_at : vs.watch_stk[p.toNat]? = some w0 := by
      rw [← hwstkL_eq, List.getElem?_eq_getElem hp_stk]
    obtain ⟨cr, _, hp1_at, _, _, hcr_mem, _⟩ :=
      denseSlice_step_occ hsliceL (Nat.sub_pos_of_lt hp_lt) hw0_at hocc
    have hcr_eq : vsL.watch_stk[p.toNat + 1]'hp1_stk = cr := by
      rw [← hwstkL_eq, List.getElem?_eq_getElem hp1_stk] at hp1_at; exact Option.some.inj hp1_at
    rw [hcr_eq]
    refine dpl_zext32 <| dpl_add64_i <| dpl_ld_hdr (by decide) hL.slice_arena_len hmL <|
      dpl_jnz_ugt64 (fun _ => hcont2) fun _ => ?_
    have hcr_wf := hwL.arena.refs_wf cr.toNat (halL.symm ▸ hcr_mem)
    rw [halL] at hcr_wf
    have hcr_bd : cr.toNat + 3 + arenaClauseSize vsL.arena cr.toNat ≤ vsL.arena.length :=
      harL_len.symm ▸ Nat.le_trans (Nat.le_trans hcr_wf.2.2.1 hcr_wf.2.2.2.1) hb0.arena_len_le
    have hcr_ar : cr.toNat < vsL.arena.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide : 0 < 3) _))
        (Nat.add_assoc _ _ _ ▸ hcr_bd)
    have hcr2_ar : cr.toNat + 2 < vsL.arena.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _)
        (Nat.le_add_right _ _)) hcr_bd
    have hcr2_eq : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 :=
      dpl_add64 (by
        rw [dpl_z64]; exact Nat.lt_trans (Nat.lt_trans (harL_len ▸ hcr2_ar) hac29) (by decide))
    refine dpl_zext32 <| dpl_ld_arena hmL (dpl_z64 cr) hcr_ar <|
      dpl_zext32 <| dpl_add64_i <| dpl_ld_arena hmL hcr2_eq hcr2_ar ?_
    let hdr0 := vsL.arena[cr.toNat]'hcr_ar
    let csz := vsL.arena[cr.toNat + 2]'hcr2_ar
    refine dpl_jnz_and32_ne0 (fun _ => hcont2) fun hg0 =>
      dpl_jnz_ult32_i (fun _ => hcont2) fun _ =>
      dpl_zext32 <| dpl_add64_i <| dpl_zext32 <| dpl_add64_v <|
      dpl_ld_hdr (by decide) hL.slice_arena_len hmL <|
      dpl_jnz_ugt64 (fun _ => hcont2) fun _ => ?_
    have hng : arenaClauseGarb vsL.arena cr.toNat = false := by
      unfold arenaClauseGarb arenaHdr
      rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some, bne_eq_false_iff_eq]; exact hg0
    have hcsz_eq : csz.toNat = arenaClauseSize vsL.arena cr.toNat := by
      dsimp only [csz]; unfold arenaClauseSize
      rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
    have hbd_cr : cr.toNat + 3 + csz.toNat ≤ vsL.arena.length := hcsz_eq.symm ▸ hcr_bd
    have hlits_lt : ∀ k (hk : k < csz.toNat),
        (vsL.arena[cr.toNat + 3 + k]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbd_cr)).toNat <
          2 * h.cur_vars.toNat := fun k hk => by
      have hkr := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbd_cr
      have hm := (arenaClauseLits_mem_iff hcr_bd).mpr
        ⟨k, hcsz_eq ▸ hk, by rw [List.getElem?_eq_getElem hkr, Option.getD_some]⟩
      exact hcvL ▸ hwL.arena.lits_lt cr.toNat (halL.symm ▸ hcr_mem) hng _ hm
    refine wp_join_group (ts := [.bool, i32, i32, i32])
      (fun xs mS => mS = ml ∧ (xs.1 = false → xs.2.1.toNat ≤ 1 →
        DplScanInv h.cur_vars.toNat cr.toNat csz.toNat vsL.arena vsL.values
          xs.1 xs.2.1 xs.2.2.1 csz))
      ?_ fun _ hScanDone => ?_
    · rintro _ ⟨sat, nf, u, _, ⟨⟩⟩ mS ⟨rfl, hscan⟩
      rw [Blocks.get_here]; dsimp only
      refine head_wp_jnz (vc := sat) rfl (fun _ => ?_) fun hsf => ?_
      · refine head_wp_call rfl <| hDec (hp, hdr0, ()) mS _ X ⟨hL, _,
          dplMem_hdr_open hmL, fun mD hmD => ?_⟩
        have hstD := dpl_dec_clause_count_pres hF hfrL hbL hlenL hwL hndL hprL hteL hincL
          ((dplMem_hdr_sep (F := F) hp h hL _ vsL R).symm ▸ hmD)
        let hD := decClauseCountHdr hL hdr0
        obtain ⟨hfrD, hbD, hlenD, hwD, hndD, hprD, hteD, hincD, hmD'⟩ := hstD
        have hflD : hD.flags = h.flags := congrArg FullHdrCfg.flags hfrD.hdr.cfg
        have halD : hD.arena_len = h.arena_len := hfrD.arena_len
        have hcvD : hD.cur_vars = h.cur_vars := hfrD.hdr.cur_vars
        have hmvD : hD.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrD.hdr.cfg
        refine wp_join_group (ts := []) (fun _ mE => ∃ vsE,
            vsE.arena = vsL.arena ∧ DplStateOk F F0 F_cur hp h vs R hD vsE mE)
          (fun _ _ mE ⟨vsE, harE, hfrE, hbE, hlenE, hwE, hndE, hprE, hteE, hincE, hmE⟩ => by
            rw [Blocks.get_here]
            refine dpl_zext32 <| dpl_st_arena_or hmE (dpl_z64 cr) (harE.symm ▸ hcr_ar) fun m1 hm1 =>
              let ar1 := vsE.arena.set cr.toNat (hdr0 ||| 0x00080000#32)
              have hm1' : DplMem F hp h hD { vsE with arena := ar1 } R m1 := by
                dsimp only [DplMem]; rw [dpl_rest_set_arena]; exact hm1
              dpl_ld_hdr (by decide) hD.slice_arena_garbage hm1' <|
              dpl_add64_i <| dpl_zext32 <| dpl_add64_v <|
              dpl_st_hdr rfl (by decide) hD.slice_arena_garbage (hD.set_arena_garbage_toBytes _)
                hm1' fun m2 hm2 =>
              head_wp_jump rfl rfl <| dpl_mark_garb_step hF hfrE hbE hlenE hwE hndE hprE hteE hincE
                (halD.symm ▸ harE.symm ▸ hcr_mem) (harE.symm ▸ hcr_ar)
                (by rw [dpl_rest_set_arena] at hm2; simpa only [ar1, harE, hdr0] using hm2)
                fun h1 vs1 hst1 => hLoop (p + 1#64 + 1#64, h1, vs1) m2 hskip_occ.2.1
                  ⟨hskip_occ.1, hst1, dpl_slice_trans hfrL hst1.1 hskip_occ.2.2⟩)
          fun _ hJs => dpl_jnz_and32_eq0 (fun _ => ?_)
            (fun _ => head_wp_jump rfl rfl <| hJs () mD
              ⟨vsL, rfl, hfrD, hbD, hlenD, hwD, hndD, hprD, hteD, hincD, hmD'⟩)
        refine dpl_ld_hdr (by decide) hD.slice_flags hmD' ?_
        rw [hflD]
        refine wp_while_state1 (α := BitVec 32 × ArrVals) (t := i32) (fun s => s.1)
          (fun s => csz.toNat - s.1.toNat)
          (fun s mS => s.1.toNat ≤ csz.toNat ∧ s.2.arena = vsL.arena ∧ s.2.values = vsL.values ∧
            DplStateOk F F0 F_cur hp h vs R hD s.2 mS)
          (fun _ hIn => head_wp_jump rfl rfl <| hIn (0#32, vsL) mD
            ⟨Nat.zero_le _, rfl, rfl, hfrD, hbD, hlenD, hwD, hndD, hprD, hteD, hincD, hmD'⟩)
          fun _ ⟨mi, vsS⟩ mS ⟨_, harS, hvsS, hfrS, hbS, hlenS, hwS, hndS, hprS, hteS, hincS, hmS⟩
            hMeLoop => ?_
        rw [Blocks.get_here]; dsimp only
        refine dpl_jnz_ult32 (fun hmi_lt => ?_) fun _ => head_wp_jump rfl rfl <| hJs () mS
          ⟨vsS, harS, hfrS, hbS, hlenS, hwS, hndS, hprS, hteS, hincS, hmS⟩
        have hmi_ar : cr.toNat + 3 + mi.toNat < vsS.arena.length :=
          harS.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmi_lt _) hbd_cr
        have hidx_sum :
            (cr.setWidth 64 + 3#64 + mi.setWidth 64).toNat = cr.toNat + 3 + mi.toNat := by
          have hcr3_lt : cr.toNat + 3 < 2 ^ 64 :=
            Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hcr_bd)
              (harL_len.symm ▸ hac29)) (by decide)
          have hcr3 : (cr.setWidth 64 + 3#64).toNat = cr.toNat + 3 :=
            dpl_add64 (by rw [dpl_z64]; exact hcr3_lt)
          rw [dpl_add64 (by
            rw [hcr3, dpl_z64]
            exact Nat.lt_trans (Nat.lt_trans (harL_len ▸ harS ▸ hmi_ar) hac29) (by decide)),
            hcr3, dpl_z64]
        have hmi_inc : (mi + 1#32).toNat = mi.toNat + 1 :=
          dpl_add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hmi_lt) csz.isLt)
        refine dpl_zext32 <| dpl_add64_i <| dpl_zext32 <| dpl_add64_v <|
          dpl_ld_arena hmS hidx_sum hmi_ar <|
          head_wp_lshr_imm (va := vsS.arena[cr.toNat + 3 + mi.toNat]'hmi_ar) (c := 1) rfl rfl ?_
        let mv := (vsS.arena[cr.toNat + 3 + mi.toNat]'hmi_ar) >>> (1 : Nat)
        refine wp_join_group (ts := []) (fun _ mN => ∃ vsN, vsN.arena = vsL.arena ∧
            vsN.values = vsL.values ∧ DplStateOk F F0 F_cur hp h vs R hD vsN mN)
          (fun _ _ mN ⟨vsN, harN, hvsN, hstN⟩ => by
            rw [Blocks.get_here]
            exact dpl_add32_i <| head_wp_jump rfl rfl <| hMeLoop (mi + 1#32, vsN) mN
              (hmi_inc.symm ▸ Nat.sub_lt_sub_left hmi_lt (Nat.lt_succ_self _))
              ⟨hmi_inc.symm ▸ Nat.succ_le_of_lt hmi_lt, harN, hvsN, hstN⟩)
          fun Jnext hNext => ?_
        have hskip_me : wp Γ Q X (.jump Jnext ()) mS := head_wp_jump rfl rfl <| hNext () mS
          ⟨vsS, harS, hvsS, hfrS, hbS, hlenS, hwS, hndS, hprS, hteS, hincS, hmS⟩
        refine dpl_zext32 <| dpl_ld_hdr (by decide) hD.slice_cur_vars hmS <|
          dpl_jnz_ult64 (fun hmv_lt => ?_) (fun _ => hskip_me)
        rw [dpl_z64, hcvD] at hmv_lt
        have hmv2_bd : 2 * mv.toNat < vsS.values.length :=
          hvsS.symm ▸ hvalsL_len.symm ▸ Nat.mul_lt_mul_of_pos_left
            (Nat.lt_of_lt_of_le hmv_lt hb0.cur_vars_le) (by decide)
        have hshl_mv : (mv.setWidth 64 <<< (1 : Nat)).toNat = 2 * mv.toNat :=
          (dpl_shl1 (by
            rw [dpl_z64]
            exact Nat.lt_trans (hvalsL_len ▸ hvsS ▸ hmv2_bd)
              (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv29 (by decide)) (by decide)))).trans
            (congrArg (2 * ·) (dpl_z64 mv))
        have hflS_len : vsS.flags.length = h.max_vars.toNat :=
          hmvD ▸ (show vsS.flags.length = hD.max_vars.toNat from hlenS .flags (by decide))
        have hmv_fl : mv.toNat < vsS.flags.length :=
          hflS_len.symm ▸ Nat.lt_of_lt_of_le hmv_lt hb0.cur_vars_le
        refine dpl_zext32 <| dpl_shl1_64 <| dpl_ld_vals hmS hshl_mv hmv2_bd <|
          dpl_jnz_i8_eq0 (fun _ => ?_) (fun _ => hskip_me)
        refine dpl_flags_or_st hmS hmv_fl fun m1 hm1 =>
          head_wp_jump rfl rfl <| hNext () m1
            ⟨{ vsS with flags := vsS.flags.set mv.toNat ((vsS.flags[mv.toNat]'hmv_fl) ||| 16#32) },
              harS, hvsS, ⟨hfrS.hdr, hfrS.arena_len, hfrS.first_reducible, hfrS.wlen, hfrS.fuel,
                hfrS.dense_mode, hfrS.watch_vec, hfrS.watch_stk, hfrS.arena_refs, hfrS.arena_tail⟩,
              hbS, fun a ha => by
                cases a with
                | flags =>
                  show (vsS.flags.set mv.toNat _).length = hD.max_vars.toNat
                  rw [List.length_set]; exact hlenS .flags (by decide)
                | _ => exact hlenS _ ha,
              { hwS with cur_level_zero := hwS.cur_level_zero }, hndS, hprS, hteS, hincS, hm1⟩
      · refine dpl_jnz_eq32_i (fun hnf0 => ?_) fun _ => ?_
        · have hnf0' : nf.toNat = 0 := by rw [hnf0]; rfl
          have huns := dpl_all_false_unsat hwL (halL.symm ▸ hcr_mem) hng hcr_bd fun k hk =>
            (hscan hsf (hnf0'.symm ▸ Nat.zero_le 1)).2.2.1 hsf hnf0' k (hcsz_eq.symm ▸ hk)
          exact dpl_cl_confl_wp hF hfrL hbL hlenL hwL hndL hprL hteL huns hmL hQ
        · refine wp_join_group (ts := []) (fun _ mN => ∃ h1 vs1,
              DplStateOk F F0 F_cur hp h vs R h1 vs1 mN ∧
              DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
                nl32.toNat (p + 1#64 + 1#64).toNat (end64.toNat - (p + 1#64 + 1#64).toNat))
            (fun _ _ mN ⟨h1, vs1, hst1, hsl1⟩ => by
              rw [Blocks.get_here]
              exact head_wp_jump rfl rfl <| hLoop (p + 1#64 + 1#64, h1, vs1) mN hskip_occ.2.1
                ⟨hskip_occ.1, hst1, hsl1⟩) fun J2 hJ => ?_
          have hskip2 : wp Γ Q X (.jump J2 ()) mS := head_wp_jump rfl rfl <| hJ () mS
            ⟨hL, vsL, ⟨hfrL, hbL, hlenL, hwL, hndL, hprL, hteL, hincL, hmL⟩, hskip_occ.2.2⟩
          refine dpl_jnz_eq32_i (fun hnf1 => ?_) (fun _ => hskip2)
          have hnf1' : nf.toNat = 1 := by rw [hnf1]; rfl
          obtain ⟨hu_lt, hu0, hoth⟩ :=
            (hscan hsf (hnf1'.symm ▸ Nat.le_refl 1)).2.2.2 hsf hnf1'
          have hu_bd : u.toNat < vsL.values.length :=
            hvalsL_len.symm ▸ Nat.lt_of_lt_of_le hu_lt (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
          refine dpl_zext32 <| dpl_ld_vals hmL (dpl_z64 u) hu_bd <|
            dpl_jnz_i8_eq0 (fun _ => ?_) (fun _ => hskip2)
          have hu_ent := dpl_one_unass_entails hwL (halL.symm ▸ hcr_mem) hng hcr_bd
            fun k hk hne => hoth k (hcsz_eq.symm ▸ hk) hne
          refine head_wp_call rfl <| hAssign (hp, u, 0xFFFFFFFF#32, 0#32, ()) mS _ X <|
            dpl_assign_pre hfrL hbL hlenL hwL hndL hprL hteL hincL (hcvL.symm ▸ hu_lt) hu0 hu_ent
              hmL fun h1 vs1 m1 hst1 => head_wp_jump rfl rfl <| hJ () m1
                ⟨h1, vs1, hst1, dpl_slice_trans hfrL hst1.1 hskip_occ.2.2⟩
    · refine wp_loop_inv (ts := [i32, i32, i32])
        (fun x m1 => m1 = ml ∧ DplScanInv h.cur_vars.toNat cr.toNat csz.toNat vsL.arena vsL.values
          false x.1 x.2.1 x.2.2.1)
        (fun x _ => csz.toNat - x.2.2.1.toNat)
        (fun _ hIn => head_wp_jump rfl rfl <| hIn (0#32, 0xFFFFFFFF#32, 0#32, ()) ml
          ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ _ hk => absurd hk (Nat.not_lt_zero _),
            fun _ h1 => by cases h1⟩)
        fun _ ⟨nf, u, ii, ⟨⟩⟩ m1 ⟨rfl, hinv⟩ hIn => ?_
      rw [Blocks.get_here]; dsimp only
      refine dpl_jnz_ult32 (fun hii_lt => ?_) fun hge =>
        head_wp_jump rfl rfl <| hScanDone (false, nf, u, ii, ()) m1
          ⟨rfl, fun _ _ => BitVec.eq_of_toNat_eq (Nat.le_antisymm hinv.1 hge) ▸ hinv⟩
      have hii_ar : cr.toNat + 3 + ii.toNat < vsL.arena.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hii_lt _) hbd_cr
      have hidx_sum : (cr.setWidth 64 + 3#64 + ii.setWidth 64).toNat = cr.toNat + 3 + ii.toNat := by
        have hcr3 : (cr.setWidth 64 + 3#64).toNat = cr.toNat + 3 :=
          dpl_add64 (by
            rw [dpl_z64]
            exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hcr_bd)
              (harL_len.symm ▸ hac29)) (by decide))
        rw [dpl_add64 (by
          rw [hcr3, dpl_z64]
          exact Nat.lt_trans (Nat.lt_trans (harL_len ▸ hii_ar) hac29) (by decide)),
          hcr3, dpl_z64]
      let cl := vsL.arena[cr.toNat + 3 + ii.toNat]'hii_ar
      have hcl_get : vsL.arena[cr.toNat + 3 + ii.toNat]?.getD 0#32 = cl := by
        rw [List.getElem?_eq_getElem hii_ar, Option.getD_some]
      have hcl_lt : cl.toNat < 2 * h.cur_vars.toNat := hlits_lt ii.toNat hii_lt
      have hcl_bd : cl.toNat < vsL.values.length :=
        hvalsL_len.symm ▸ Nat.lt_of_lt_of_le hcl_lt (Nat.mul_le_mul_left 2 hb0.cur_vars_le)
      have hni : (ii + 1#32).toNat = ii.toNat + 1 :=
        dpl_add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hii_lt) csz.isLt)
      have hdom_cl := hwL.vals_domain cl.toNat (hcvL.symm ▸ hcl_lt)
      rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some] at hdom_cl
      refine dpl_zext32 <| dpl_add64_i <| dpl_zext32 <| dpl_add64_v <|
        dpl_ld_arena hmL hidx_sum hii_ar <|
        wp_join_group (ts := [.bool, i32, i32])
          (fun x m2 => m2 = m1 ∧ DplScanInv h.cur_vars.toNat cr.toNat csz.toNat vsL.arena vsL.values
            false x.2.1 x.2.2.1 (ii + 1#32))
          (fun _ ⟨_, nf', u', ⟨⟩⟩ m2 ⟨rfl, hinv'⟩ => by
            rw [Blocks.get_here]
            exact dpl_add32_i <| head_wp_jump rfl rfl <| hIn (nf', u', ii + 1#32, ()) m2
              (hni.symm ▸ Nat.sub_lt_sub_left hii_lt (Nat.lt_succ_self _)) ⟨rfl, hinv'⟩)
          fun _ hNext => dpl_zext32 <|
            dpl_jnz_ult64 (fun _ => ?_) fun hge =>
              absurd (dpl_z64 cl ▸ hnlits ▸ hcl_lt) (Nat.not_lt_of_ge hge)
      refine dpl_zext32 <| dpl_ld_vals hmL (dpl_z64 cl) hcl_bd <|
        dpl_jnz_i8_sgt0 (fun _ => head_wp_jump rfl rfl <| hScanDone (true, nf, u, ii, ()) m1
          ⟨rfl, fun hf => Bool.noConfusion hf⟩) fun hnp =>
        wp_join_group (ts := [i32, i32])
          (fun x m3 => m3 = m1 ∧ DplScanInv h.cur_vars.toNat cr.toNat csz.toNat vsL.arena vsL.values
            false x.1 x.2.1 (ii + 1#32))
          (fun _ ⟨nf', u', ⟨⟩⟩ m3 ⟨rfl, hinv'⟩ => by
            rw [Blocks.get_here]
            exact head_wp_jump rfl rfl <| hNext (false, nf', u', ()) m3 ⟨rfl, hinv'⟩)
          fun _ hNext3 => dpl_jnz_i8_eq0 (fun h0 =>
            dpl_add32_i <| dpl_jnz_ugt32_i
              (fun hgt => head_wp_jump rfl rfl <| hScanDone (false, nf + 1#32, cl, ii, ()) m1
                ⟨rfl, fun _ hle => absurd hgt (Nat.not_lt_of_ge hle)⟩)
              fun hle => head_wp_jump rfl rfl <| hNext3 (nf + 1#32, cl, ()) m1
                ⟨rfl, dpl_scan_step_zero hinv hii_lt hni hle hcl_get hcl_lt (by
                  rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some]
                  exact (bv8_sext32_eq0_iff hdom_cl).mp h0)⟩)
            fun hne0 => head_wp_jump rfl rfl <| hNext3 (nf, u, ()) m1
              ⟨rfl, dpl_scan_step_neg hinv hii_lt hni hcl_get (by
                rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some]
                exact bv8_dom_neg_of_not_pos_ne0 hdom_cl (by rw [hnp]; decide) hne0)⟩

/-- Unframed small-footprint WP soundness proof for `kissat_dense_propagate_literal`. -/
public theorem kissat_dense_propagate_literal_wp (Γ : Env)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, densePropagateLiteralSpec a m Q X →
      Func.wp Γ kissat_dense_propagate_literal_body a m Q X :=
  fun a m Q X hs =>
    kissat_dense_propagate_literal_wp_framed Γ denseEmpFrame
      (fun hp h h' hf _ => denseEmpFrame_cfgEq hp h h' hf.cfg) hAssign hDec
      a m Q X (densePropLitSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
