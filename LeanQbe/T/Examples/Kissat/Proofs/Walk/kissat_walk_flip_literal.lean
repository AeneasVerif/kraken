/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_walk_flip_literal`
(`Proofs.Walk.kissat_walk_flip_literal`)

Pure-kernel `FC.Head` soundness proof with zero `public section` and zero legacy tactic imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem fl_zext64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem fl_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem fl_sub64 {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem fl_add1_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  fl_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)

private theorem fl_shl1_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]

private theorem fl_mul4_eq (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])

private theorem fl_zext64_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 (1 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [fl_zext64, BitVec.toNat_ofNat, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))])

private theorem fl_sub_lt_sub {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab

private theorem fl_bv32_xor1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]
  have hdiv : (x.toNat ^^^ 1) / 2 = x.toNat / 2 := by
    rw [show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
      show (1 : Nat) >>> 1 = 0 from rfl, Nat.xor_zero]
  have hlt : (x.toNat ^^^ 1) / 2 < n := hdiv ▸ Nat.div_lt_of_lt_mul hx
  have h2 : 2 * ((x.toNat ^^^ 1) / 2) + (x.toNat ^^^ 1) % 2 < 2 * ((x.toNat ^^^ 1) / 2) + 2 :=
    Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _
  rw [Nat.div_add_mod] at h2
  exact Nat.lt_of_lt_of_le h2 (Nat.mul_succ 2 _ ▸ Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt))

private theorem fl_add_zext {base : BitVec 64} {c : BitVec 32} {cap : Nat}
    (hlt : base.toNat + c.toNat < cap) (hcap : cap < 2 ^ 64) :
    (base + c.setWidth 64).toNat = base.toNat + c.toNat := by
  rw [fl_add64 (by rw [fl_zext64]; exact Nat.lt_trans hlt hcap), fl_zext64]

private theorem fl_occ_idx_lt {occ off k len cap : Nat} (hocc : occ ≤ cap)
    (hoff : off ≤ cap - occ) (hlen : len ≤ cap - occ - off) (hk : k < len) :
    occ + off + k < cap := by
  have h1 : occ + off ≤ cap := Nat.add_comm off occ ▸ Nat.add_le_of_le_sub hocc hoff
  have h2 : occ + off + len ≤ cap := by
    rw [Nat.sub_sub] at hlen; exact Nat.add_comm len (occ + off) ▸ Nat.add_le_of_le_sub h1 hlen
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (occ + off)) h2

private theorem fl_occ_idx_toNat {occ off k : BitVec 64} {cap : Nat}
    (hlt : occ.toNat + off.toNat + k.toNat < cap) (hcap : cap < 2 ^ 64) :
    (occ + off + k).toNat = occ.toNat + off.toNat + k.toNat := by
  have hbo : (occ + off).toNat = occ.toNat + off.toNat :=
    fl_add64 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans hlt hcap))
  rw [fl_add64 (hbo ▸ Nat.lt_trans hlt hcap), hbo]

private theorem fl_pres_refl (scr : List (BitVec 32)) : WalkScrPrefixPres scr scr := fun _ _ => rfl

private theorem fl_pres_trans {s1 s2 s3 : List (BitVec 32)}
    (h12 : WalkScrPrefixPres s1 s2) (h23 : WalkScrPrefixPres s2 s3) :
    WalkScrPrefixPres s1 s3 := fun j hj => (h23 j hj).trans (h12 j hj)

private theorem fl_pres_set {scr : List (BitVec 32)} {k : Nat} {v : BitVec 32} (hk : 2200 ≤ k) :
    WalkScrPrefixPres scr (scr.set k v) :=
  fun _ hj => List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj hk))

private theorem fl_pack_lo_le {clp cur_u ncl : BitVec 64} (hcur : cur_u.toNat ≤ ncl.toNat) :
    (((clp <<< (32 : Nat)) ||| (cur_u &&& 4294967295#64)) &&& 4294967295#64).toNat ≤
      ncl.toNat := by
  have hzero : (clp <<< (32 : Nat)) &&& 4294967295#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩]
    exact Nat.mul_mod_left _ _
  rw [BitVec.and_or_distrib_right, hzero, BitVec.zero_or, BitVec.and_assoc, BitVec.and_self,
    BitVec.toNat_and]
  exact Nat.le_trans Nat.and_le_left hcur

private theorem fl_add_ncl {x ncl : BitVec 64} {k cap : Nat}
    (hx : x.toNat = 2200 + k * ncl.toNat) (hle : 2200 + (k + 1) * ncl.toNat ≤ cap)
    (hcap : cap < 2 ^ 64) : (x + ncl).toNat = 2200 + (k + 1) * ncl.toNat := by
  have hs : x.toNat + ncl.toNat = 2200 + (k + 1) * ncl.toNat := by
    rw [hx, Nat.add_assoc, ← Nat.succ_mul]
  rw [fl_add64 (hs ▸ Nat.lt_of_le_of_lt hle hcap), hs]

private theorem fl_bases_ok {ncl scap : BitVec 64}
    (h5 : 2200 + 5 * ncl.toNat ≤ scap.toNat) (hsc : scap.toNat < dimacsBound) :
    let sat_b := 2200#64 + (ncl <<< (1 : Nat))
    let upos_b := sat_b + ncl
    let unsat_b := upos_b + ncl
    let occ_b := unsat_b + ncl
    (2200 ≤ sat_b.toNat ∧ sat_b.toNat + ncl.toNat ≤ scap.toNat) ∧
    (2200 ≤ upos_b.toNat ∧ upos_b.toNat + ncl.toNat ≤ scap.toNat) ∧
    (2200 ≤ unsat_b.toNat ∧ unsat_b.toNat + ncl.toNat ≤ scap.toNat) ∧
    (2200 ≤ occ_b.toNat ∧ occ_b.toNat ≤ scap.toNat) := by
  have hsc64 : scap.toNat < 2 ^ 64 := Nat.lt_trans hsc (by decide : dimacsBound < 2 ^ 64)
  have hle : ∀ k, k ≤ 5 → 2200 + k * ncl.toNat ≤ scap.toNat := fun k hk =>
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) 2200) h5
  have h1 : 2200 + ncl.toNat ≤ scap.toNat := Nat.one_mul ncl.toNat ▸ hle 1 (by decide)
  have hsh : (ncl <<< (1 : Nat)).toNat = 2 * ncl.toNat :=
    fl_shl1_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ 2200) h1) hsc)
      (by decide : dimacsBound < 2 ^ 63))
  have hsat : (2200#64 + (ncl <<< (1 : Nat))).toNat = 2200 + 2 * ncl.toNat := by
    rw [fl_add64 (by
      rw [hsh, show (2200#64 : BitVec 64).toNat = 2200 from rfl]
      exact Nat.lt_of_le_of_lt (hle 2 (by decide)) hsc64), hsh]; rfl
  have hup := fl_add_ncl hsat (hle 3 (by decide)) hsc64
  have hun := fl_add_ncl hup (hle 4 (by decide)) hsc64
  have hoc := fl_add_ncl hun h5 hsc64
  refine ⟨⟨hsat ▸ Nat.le_add_right 2200 _, ?_⟩, ⟨hup ▸ Nat.le_add_right 2200 _, ?_⟩,
    ⟨hun ▸ Nat.le_add_right 2200 _, ?_⟩, ⟨hoc ▸ Nat.le_add_right 2200 _, hoc ▸ h5⟩⟩
  · rw [hsat, Nat.add_assoc, ← Nat.succ_mul]; exact hle 3 (by decide)
  · rw [hup, Nat.add_assoc, ← Nat.succ_mul]; exact hle 4 (by decide)
  · rw [hun, Nat.add_assoc, ← Nat.succ_mul]; exact h5

private theorem sep_mr {P Q Q' : Mem 64 → Prop} (h : ∀ m, Q m → Q' m) {m : Mem 64}
    (hm : (P ⋆ Q) m) : (P ⋆ Q') m := Std.ExtHashMap.sep_mono (fun _ hx => hx) h hm

private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h

private theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h

private theorem sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ R)) m) :
    (B ⋆ (A ⋆ R)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_rot3 {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ R))) m) :
    (C ⋆ (A ⋆ (B ⋆ R))) m := sep_rot2 (sep_mr (fun _ => sep_rot2) h)

private theorem sep_rot4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_rot2 (sep_mr (fun _ => sep_rot3) h)

private theorem sep_rot5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m :=
  sep_rot2 (sep_mr (fun _ => sep_rot4) h)

private theorem sep_unrot5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m :=
  sep_mr (fun _ h1 => sep_mr (fun _ h2 => sep_mr (fun _ => sep_rot2) (sep_rot2 h2)) (sep_rot2 h1))
    (sep_rot2 h)

private def FlipMemR (h : FullHdr) (hp : BitVec 64) (vs : ArrVals) (R : Mem 64 → Prop)
    (wv : List (BitVec 8)) (scr : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i8) h.walk_vals wv ⋆
    (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
      (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        (array (t := i32) h.scratch_buf scr ⋆ R))))

private def FlipScrInv (p_scr : BitVec 64) (scr0 : List (BitVec 32))
    (R_scr : Mem 64 → Prop) (ncl cu : BitVec 64) (scrL : List (BitVec 32)) (m : Mem 64) : Prop :=
  cu.toNat ≤ ncl.toNat ∧ scrL.length = scr0.length ∧ WalkScrPrefixPres scr0 scrL ∧
    (array (t := i32) p_scr scrL ⋆ R_scr) m

private theorem sep_flat4 {H A B C D R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ emp)))) ⋆ R) m) : (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m := by
  rw [sep_emp] at hm
  exact sep_mr (fun _ => sep_mr (fun _ => sep_mr (fun _ => sep_assoc_r)))
    (sep_mr (fun _ => sep_mr (fun _ => sep_assoc_r))
      (sep_mr (fun _ => sep_assoc_r) (sep_assoc_r hm)))

private theorem sep_unflat4 {H A B C D R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m) : (H ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ emp)))) ⋆ R) m := by
  rw [sep_emp]
  exact sep_assoc_l (sep_mr (fun _ => sep_assoc_l)
    (sep_mr (fun _ => sep_mr (fun _ => sep_assoc_l))
      (sep_mr (fun _ => sep_mr (fun _ => sep_mr (fun _ => sep_assoc_l))) hm)))

private theorem flipMemR_of_spec {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h walkFlipArrs vs ⋆ R) m) :
    FlipMemR h hp vs R vs.walk_vals vs.scratch_buf m := sep_flat4 hm

private theorem flipMemR_to_spec {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {wv : List (BitVec 8)} {scr : List (BitVec 32)} {m : Mem 64}
    (hm : FlipMemR h hp vs R wv scr m) :
    (Eq (h.At hp) ⋆
      ArrSet h walkFlipArrs ((vs.set .walk_vals wv).set .scratch_buf scr) ⋆ R) m := sep_unflat4 hm

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem fl_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem fl_ld_ar {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : BitVec 32 → Expr Val Cont [i64]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [fl_mul4_eq, hn])
      hlt hm hk

private theorem fl_zext_addr {p_scr base : BitVec 64} {c : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (p_scr + (base + c.setWidth 64) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var p_scr, .var p3.fst, ())) k) m :=
  head_wp_zext (va := c) rfl (by decide) <|
    head_wp_add (va := base) (vb := c.setWidth 64) rfl rfl <|
    head_wp_mul (va := base + c.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := p_scr) (vb := (base + c.setWidth 64) * 4#64) rfl rfl hk

private theorem fl_st_scr_at {R : Mem 64 → Prop} {p_scr idx : BitVec 64} {n : Nat}
    {scr0 xs : List (BitVec 32)} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hn : idx.toNat = n) (hge : 2200 ≤ n) (hlt : n < xs.length)
    (hlen : xs.length = scr0.length) (hpres : WalkScrPrefixPres scr0 xs)
    (hm : (array (t := i32) p_scr xs ⋆ R) m)
    (hk : ∀ xs' m', xs'.length = scr0.length → WalkScrPrefixPres scr0 xs' →
      (array (t := i32) p_scr xs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (p_scr + idx * 4#64)) k) m :=
  wp_store_array (t := i32) (by decide)
    (show p_scr + idx * 4#64 = p_scr + BitVec.ofNat 64 (4 * n) by rw [fl_mul4_eq, hn])
    hlt hm fun m' hm' =>
      hk _ m' (List.length_set.trans hlen) (fl_pres_trans hpres (fl_pres_set hge)) hm'

private theorem fl_ld_u32_zext {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ v : BitVec 64, wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) fun p3 =>
      .load i32 (.var p3.fst) fun ld =>
      .let_ (Op.mk (.zext 32 64) (.var ld, ())) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| fl_ld_ar (fl_zext64 idx) hlt hm <|
    head_wp_zext (va := xs[idx.toNat]'hlt) rfl (by decide) (hk _)

private theorem fl_ld_occ {R : Mem 64 → Prop} {p_scr occ off kL : BitVec 64}
    {xs : List (BitVec 32)} {k : BitVec 32 → Expr Val Cont [i64]}
    (hlt : occ.toNat + off.toNat + kL.toNat < xs.length) (hfit : xs.length < 2 ^ 64)
    (hm : (array (t := i32) p_scr xs ⋆ R) m)
    (hk : ∀ c : BitVec 32, wp Γ Q X (k c) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var occ, .var off, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var p1.fst, .var kL, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var p_scr, .var p3.fst, ())) fun p4 =>
      .load i32 (.var p4.fst) k) m :=
  head_wp_add (va := occ) (vb := off) rfl rfl <|
    head_wp_add (va := occ + off) (vb := kL) rfl rfl <|
    fl_ld_ar (fl_occ_idx_toNat hlt hfit) hlt hm (hk _)

private theorem fl_ld_scr_zext {R : Mem 64 → Prop} {p_scr base : BitVec 64} {c : BitVec 32}
    {xs : List (BitVec 32)} {k : BitVec 32 → Expr Val Cont [i64]}
    (hlt : base.toNat + c.toNat < xs.length) (hfit : xs.length < 2 ^ 64)
    (hm : (array (t := i32) p_scr xs ⋆ R) m)
    (hk : ∀ v : BitVec 32, wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var p_scr, .var p3.fst, ())) fun p4 =>
      .load i32 (.var p4.fst) k) m :=
  fl_zext_addr <| wp_load_array (t := i32) (by decide)
    (show p_scr + (base + c.setWidth 64) * 4#64 =
        p_scr + BitVec.ofNat 64 (4 * (base.toNat + c.toNat))
      by rw [fl_mul4_eq, fl_add_zext hlt hfit]) hlt hm (hk _)

private theorem fl_st_scr_zext {R : Mem 64 → Prop} {p_scr base : BitVec 64} {c : BitVec 32}
    {scr0 xs : List (BitVec 32)} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hge : 2200 ≤ base.toNat) (hlt : base.toNat + c.toNat < xs.length) (hfit : xs.length < 2 ^ 64)
    (hlen : xs.length = scr0.length) (hpres : WalkScrPrefixPres scr0 xs)
    (hm : (array (t := i32) p_scr xs ⋆ R) m)
    (hk : ∀ xs' m', xs'.length = scr0.length → WalkScrPrefixPres scr0 xs' →
      (array (t := i32) p_scr xs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var c, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var p_scr, .var p3.fst, ())) fun p4 =>
      .store (t := i32) v (.var p4.fst) k) m :=
  fl_zext_addr <| fl_st_scr_at (fl_add_zext hlt hfit)
    (Nat.le_trans hge (Nat.le_add_right _ _)) hlt hlen hpres hm hk

private theorem fl_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem fl_jnz_zext_ult {x : BitVec 32} {lim : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : x.toNat < lim.toNat → wp Γ Q X e₁ m) (hF : lim.toNat ≤ x.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p.fst, .var lim, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_zext (va := x) rfl (by decide) <|
    fl_jnz_ult (fun h => hT (fl_zext64 x ▸ h)) (fun h => hF (fl_zext64 x ▸ h))

private theorem fl_jnz_ule {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem fl_jnz_ugt {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem fl_jnz_ugt_imm {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem fl_jnz_eq_imm {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq (va := va) (vb := vb) rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem fl_clamp_ulen_wp {ulen ncl : BitVec 64}
    {body : Tup Val [i64] → Expr Val Cont [i64]}
    (hbody : ∀ r : BitVec 64, r.toNat ≤ ncl.toNat → wp Γ Q X (body (r, ())) m) :
    wp Γ Q X (.group (fun _ => Blocks.cons body Blocks.nil) fun Js =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ulen, .var ncl, ())) fun p =>
      .jnz (.var p.fst) (.jump Js.fst (.var ncl, ())) (.jump Js.fst (.var ulen, ()))) m :=
  wp_join_state_pure (α := BitVec 64) (fun r => (r, ())) (fun r => r.toNat ≤ ncl.toNat)
    (fun _ r hr => hbody r hr)
    (fun _ hJ => fl_jnz_ugt (fun _ => head_wp_jump rfl rfl (hJ ncl (Nat.le_refl _)))
      (fun hle => head_wp_jump rfl rfl (hJ ulen hle)))

private theorem fl_occ_range_wp {scap occ_b off len : BitVec 64}
    {body : Tup Val [i64] → Expr Val Cont [i64]} {eSkip : Expr Val Cont [i64]}
    (hocc : occ_b.toNat ≤ scap.toNat) (hSkip : wp Γ Q X eSkip m)
    (hbody : ∀ len' : BitVec 64, off.toNat ≤ scap.toNat - occ_b.toNat →
      len'.toNat ≤ scap.toNat - occ_b.toNat - off.toNat → wp Γ Q X (body (len', ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.sub i64) (.var scap, .var occ_b, ())) fun p1 =>
      .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var off, .var p1.fst, ())) fun p2 =>
      .jnz (.var p2.fst)
        (.group (fun _ => Blocks.cons body Blocks.nil) fun Js =>
          .let_ (Op.mk (.sub i64) (.var scap, .var occ_b, ())) fun p =>
          .let_ (Op.mk (.sub i64) (.var p.fst, .var off, ())) fun p =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var len, .var p.fst, ())) fun p =>
          .jnz (.var p.fst)
            (.let_ (Op.mk (.sub i64) (.var scap, .var occ_b, ())) fun p =>
             .let_ (Op.mk (.sub i64) (.var p.fst, .var off, ())) fun p =>
             .jump Js.fst (.var p.fst, ()))
            (.jump Js.fst (.var len, ())))
        eSkip) m := by
  have hs1 : (scap - occ_b).toNat = scap.toNat - occ_b.toNat := fl_sub64 hocc
  refine head_wp_sub (va := scap) (vb := occ_b) rfl rfl <|
    fl_jnz_ule (fun hle => ?_) (fun _ => hSkip)
  have hoff : off.toNat ≤ scap.toNat - occ_b.toNat := hs1 ▸ hle
  have hs2 : (scap - occ_b - off).toNat = scap.toNat - occ_b.toNat - off.toNat := by
    rw [fl_sub64 (hs1.symm ▸ hoff), hs1]
  exact wp_join_state_pure (α := BitVec 64) (fun r => (r, ()))
    (fun r => r.toNat ≤ scap.toNat - occ_b.toNat - off.toNat)
    (fun _ r hr => hbody r hoff hr)
    (fun _ hJ => head_wp_sub (va := scap) (vb := occ_b) rfl rfl <|
      head_wp_sub (va := scap - occ_b) (vb := off) rfl rfl <| fl_jnz_ugt
      (fun _ => head_wp_sub (va := scap) (vb := occ_b) rfl rfl <|
        head_wp_sub (va := scap - occ_b) (vb := off) rfl rfl <|
        head_wp_jump rfl rfl (hJ (scap - occ_b - off) (Nat.le_of_eq hs2)))
      (fun hle' => head_wp_jump rfl rfl (hJ len (hs2 ▸ hle'))))

end HeadKit

/-! ## 1. Factored Prologue (`fl_prologue_wp`) & Main WP Proof (`kissat_walk_flip_literal_wp`) -/

private theorem fl_prologue_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp ncl ulen : BitVec 64} {flip_lit : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Tup Val [i32] →
      Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
      Expr Val Cont [i64]}
    (hbd : WalkHdrBounds h) (hlen : ArrLensOk h walkFlipArrs vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h walkFlipArrs vs ⋆ R) m)
    (hQ : ∀ (wvals' : List (BitVec 8)) (scr' : List (BitVec 32)) (r : BitVec 64) (m' : Mem 64),
      wvals'.length = vs.walk_vals.length → scr'.length = vs.scratch_buf.length →
      WalkScrPrefixPres vs.scratch_buf scr' → (r &&& 0xFFFFFFFF#64).toNat ≤ ncl.toNat →
      (Eq (h.At hp) ⋆
        ArrSet h walkFlipArrs ((vs.set .walk_vals wvals').set .scratch_buf scr') ⋆ R) m' →
      Q (r, ()) m')
    (hCont : ∀ (not_lit : BitVec 32) (sat_b upos_b unsat_b occ_b cur_u0 : BitVec 64)
      (wv2 : List (BitVec 8)) (m1 : Mem 64),
      flip_lit.toNat < 2 * h.max_vars.toNat → not_lit.toNat < 2 * h.max_vars.toNat →
      (2200 ≤ sat_b.toNat ∧ sat_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat) →
      (2200 ≤ upos_b.toNat ∧ upos_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat) →
      (2200 ≤ unsat_b.toNat ∧ unsat_b.toNat + ncl.toNat ≤ h.scratch_cap.toNat) →
      (2200 ≤ occ_b.toNat ∧ occ_b.toNat ≤ h.scratch_cap.toNat) →
      wv2.length = vs.walk_vals.length → cur_u0.toNat ≤ ncl.toNat →
      FlipMemR h hp vs R wv2 vs.scratch_buf m1 →
      wp Γ Q X (k h.scratch_cap h.scratch_buf h.tarjan_mark h.tarjan_reach (not_lit, ())
        (sat_b, ()) (upos_b, ()) (unsat_b, ()) (occ_b, ()) (cur_u0, ())) m1) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var hp, .imm 776, ())) fun p_1 =>
      .load i64 (.var p_1.fst) fun ld =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 928, ())) fun p_2 =>
      .load i64 (.var p_2.fst) fun ld_1 =>
      .group (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          .group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .ret (.var p.fst, ()))
            Blocks.nil) fun Js =>
          .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ulen, .var ncl, ())) fun p_4 =>
          .jnz (.var p_4.fst) (.jump Js.fst (.var ncl, ())) (.jump Js.fst (.var ulen, ())))
        Blocks.nil) fun Js =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld, .imm 0, ())) fun p_3 =>
      .jnz (.var p_3.fst) (.jump Js.fst ())
        (.let_ (Op.mk (.add i64) (.var hp, .imm 768, ())) fun p_4 =>
        .load i64 (.var p_4.fst) fun ld_2 =>
        .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld, .var ld_2, ())) fun p_5 =>
        .jnz (.var p_5.fst) (.jump Js.fst ())
          (.let_ (Op.mk (.zext 32 64) (.var flip_lit, ())) fun p_6 =>
          .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p_7 =>
          .let_ (Op.mk (.shl i64) (.var ld, .var p_7.fst, ())) fun p_8 =>
          .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p_6.fst, .var p_8.fst, ())) fun p_9 =>
          .jnz (.var p_9.fst) (.jump Js.fst ())
            (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ncl, .imm 0, ())) fun p_10 =>
            .jnz (.var p_10.fst) (.jump Js.fst ())
              (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ncl, .var ld_1, ())) fun p_11 =>
              .jnz (.var p_11.fst) (.jump Js.fst ())
                (.let_ (Op.mk (.mul i64) (.imm 5, .var ncl, ())) fun p_12 =>
                .let_ (Op.mk (.add i64) (.imm 2200, .var p_12.fst, ())) fun p_13 =>
                .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p_13.fst, .var ld_1, ())) fun p_14 =>
                .jnz (.var p_14.fst) (.jump Js.fst ())
                  (.let_ (Op.mk (.add i64) (.var hp, .imm 880, ())) fun p_15 =>
                  .load i64 (.var p_15.fst) fun ld =>
                  .let_ (Op.mk (.add i64) (.var hp, .imm 920, ())) fun p_16 =>
                  .load i64 (.var p_16.fst) fun ld_3 =>
                  .let_ (Op.mk (.add i64) (.var hp, .imm 864, ())) fun p_17 =>
                  .load i64 (.var p_17.fst) fun ld_4 =>
                  .let_ (Op.mk (.add i64) (.var hp, .imm 872, ())) fun p_18 =>
                  .load i64 (.var p_18.fst) fun ld_5 =>
                  .let_ (Op.mk (.xor i32) (.var flip_lit, .imm 1, ())) fun p_19 =>
                  .let_ (Op.mk (.zext 32 64) (.var flip_lit, ())) fun p_20 =>
                  .let_ (Op.mk (.add i64) (.var ld, .var p_20.fst, ())) fun p_21 =>
                  .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun p_22 =>
                  .store (.var p_22.fst) (.var p_21.fst)
                    (.let_ (Op.mk (.zext 32 64) (.var p_19.fst, ())) fun p_23 =>
                    .let_ (Op.mk (.add i64) (.var ld, .var p_23.fst, ())) fun p_24 =>
                    .let_ (Op.mk (.neg i32) (.imm 1, ())) fun p_25 =>
                    .let_ (Op.mk (.trunc 32 8) (.var p_25.fst, ())) fun p_26 =>
                    .store (.var p_26.fst) (.var p_24.fst)
                      (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p_27 =>
                      .let_ (Op.mk (.shl i64) (.var ncl, .var p_27.fst, ())) fun p_28 =>
                      .let_ (Op.mk (.add i64) (.imm 2200, .var p_28.fst, ())) fun p_29 =>
                      .let_ (Op.mk (.add i64) (.var p_29.fst, .var ncl, ())) fun p_30 =>
                      .let_ (Op.mk (.add i64) (.var p_30.fst, .var ncl, ())) fun p_31 =>
                      .let_ (Op.mk (.add i64) (.var p_31.fst, .var ncl, ())) fun p_32 =>
                      .group (fun _ => Blocks.cons
                        (fun (p_33 : Tup Val [i64]) =>
                          k ld_1 ld_3 ld_4 ld_5 p_19 p_29 p_30 p_31 p_32 p_33)
                        Blocks.nil) fun Js =>
                      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ulen, .var ncl, ())) fun p_33 =>
                      .jnz (.var p_33.fst)
                        (.jump Js.fst (.var ncl, ()))
                        (.jump Js.fst (.var ulen, ()))))))))))) m := by
  have hmR : FlipMemR h hp vs R vs.walk_vals vs.scratch_buf m := flipMemR_of_spec hm
  refine fl_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hmR <|
    fl_ld_hdr (by decide) (FullHdr.slice_scratch_cap h) hmR ?_
  refine wp_join0 (fun m' => m' = m)
    (fun _ m' hm' => hm' ▸ fl_clamp_ulen_wp fun r hr => head_wp_ret rfl
      (hQ vs.walk_vals vs.scratch_buf r m rfl rfl (fl_pres_refl _)
        (by rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_left hr) (flipMemR_to_spec hmR)))
    (fun _ hEarly => ?_)
  refine fl_jnz_eq_imm (fun _ => head_wp_jump rfl rfl (hEarly m rfl)) fun _ =>
    fl_ld_hdr (by decide) (FullHdr.slice_max_vars h) hmR <|
    fl_jnz_ugt (fun _ => head_wp_jump rfl rfl (hEarly m rfl)) fun hcv_le =>
    head_wp_zext (va := flip_lit) rfl (by decide) <|
    head_wp_sext_lit (v := 1#64) (by decide) rfl <|
    head_wp_shl_imm (va := h.cur_vars) (c := 1) rfl (by decide) <|
    head_wp_cmp_uge (va := flip_lit.setWidth 64) (vb := h.cur_vars <<< (1 : Nat)) rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hEarly m rfl)) fun hfl_f =>
    fl_jnz_eq_imm (fun _ => head_wp_jump rfl rfl (hEarly m rfl)) fun _ =>
    fl_jnz_ugt (fun _ => head_wp_jump rfl rfl (hEarly m rfl)) fun hncl_le =>
    head_wp_mul (va := 5#64) (vb := ncl) rfl rfl <|
    head_wp_add (va := 2200#64) (vb := 5#64 * ncl) rfl rfl <|
    fl_jnz_ugt (fun _ => head_wp_jump rfl rfl (hEarly m rfl)) fun h5_bv => ?_
  have hcv_lt63 : h.cur_vars.toNat < 2 ^ 63 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hcv_le hbd.dense.max_vars_lt)
      (by decide : 2 * dimacsBound < 2 ^ 63)
  have hflip_cv : flip_lit.toNat < 2 * h.cur_vars.toNat := by
    have hfl_64 := Nat.lt_of_not_le (of_decide_eq_false hfl_f)
    rw [fl_zext64, fl_shl1_lt hcv_lt63] at hfl_64; exact hfl_64
  have hflip_mx : flip_lit.toNat < 2 * h.max_vars.toNat :=
    Nat.lt_of_lt_of_le hflip_cv (Nat.mul_le_mul_left 2 hcv_le)
  have hnot_mx : (flip_lit ^^^ 1#32).toNat < 2 * h.max_vars.toNat := fl_bv32_xor1_lt hflip_mx
  have hncl_lt : ncl.toNat < dimacsBound := Nat.lt_of_le_of_lt hncl_le hbd.scratch_cap_lt
  have h5_mul : (5#64 * ncl).toNat = 5 * ncl.toNat := by
    rw [BitVec.toNat_mul, show (5#64 : BitVec 64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hncl_lt (by decide))
        (by decide : 5 * dimacsBound < 2 ^ 64))]
  have h5 : 2200 + 5 * ncl.toNat ≤ h.scratch_cap.toNat := by
    rw [fl_add64 (by
      rw [h5_mul, show (2200#64 : BitVec 64).toNat = 2200 from rfl]
      exact Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hncl_lt (by decide)) 2200)
        (by decide : 2200 + 5 * dimacsBound < 2 ^ 64)),
      show (2200#64 : BitVec 64).toNat = 2200 from rfl, h5_mul] at h5_bv
    exact h5_bv
  have hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat := hlen .walk_vals (by decide)
  have hwv_f : flip_lit.toNat < vs.walk_vals.length := hwv_len.symm ▸ hflip_mx
  refine fl_ld_hdr (by decide) (FullHdr.slice_walk_vals h) hmR <|
    fl_ld_hdr (by decide) (FullHdr.slice_scratch_buf h) hmR <|
    fl_ld_hdr (by decide) (FullHdr.slice_tarjan_mark h) hmR <|
    fl_ld_hdr (by decide) (FullHdr.slice_tarjan_reach h) hmR <|
    head_wp_xor (va := flip_lit) (vb := 1#32) rfl rfl <|
    head_wp_zext (va := flip_lit) rfl (by decide) <|
    head_wp_add (va := h.walk_vals) (vb := flip_lit.setWidth 64) rfl rfl <|
    head_wp_trunc (va := 1#32) rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (congrArg (h.walk_vals + ·) (fl_zext64_ofNat flip_lit))
      hwv_f (sep_rot2 hmR) fun m_w1 hm_w1 => ?_
  have hwv1_n : (flip_lit ^^^ 1#32).toNat <
      (vs.walk_vals.set flip_lit.toNat ((1#32).setWidth 8)).length :=
    (List.length_set.trans hwv_len).symm ▸ hnot_mx
  refine head_wp_zext (va := flip_lit ^^^ 1#32) rfl (by decide) <|
    head_wp_add (va := h.walk_vals) (vb := (flip_lit ^^^ 1#32).setWidth 64) rfl rfl <|
    head_wp_neg (va := 1#32) rfl <| head_wp_trunc (va := -1#32) rfl (by decide) <|
    wp_store_array (t := i8) (by decide)
      (congrArg (h.walk_vals + ·) (fl_zext64_ofNat (flip_lit ^^^ 1#32))) hwv1_n hm_w1
      fun m1 hm_w2 => ?_
  obtain ⟨hsat, hupos, hunsat, hocc⟩ := fl_bases_ok h5 hbd.scratch_cap_lt
  refine head_wp_sext_lit (v := 1#64) (by decide) rfl <|
    head_wp_shl_imm (va := ncl) (c := 1) rfl (by decide) <|
    head_wp_add (va := 2200#64) (vb := ncl <<< (1 : Nat)) rfl rfl <|
    head_wp_add (va := 2200#64 + (ncl <<< (1 : Nat))) (vb := ncl) rfl rfl <|
    head_wp_add (va := 2200#64 + (ncl <<< (1 : Nat)) + ncl) (vb := ncl) rfl rfl <|
    head_wp_add (va := 2200#64 + (ncl <<< (1 : Nat)) + ncl + ncl) (vb := ncl) rfl rfl <|
    fl_clamp_ulen_wp fun cur_u0 hcu0 =>
      hCont _ _ _ _ _ cur_u0 _ m1 hflip_mx hnot_mx hsat hupos hunsat hocc
        (List.length_set.trans List.length_set) hcu0 (sep_rot2 hm_w2)

public theorem kissat_walk_flip_literal_wp (Γ : Env) :
    ∀ a m Q X, walkFlipLiteralSpec a m Q X → Func.wp Γ kissat_walk_flip_literal_body a m Q X := by
  rintro ⟨hp, flip_lit, ncl, ulen, ⟨⟩⟩ m Q X ⟨h, vs, R, hbd, hlen, hm, hQ⟩
  have hsc64 : h.scratch_cap.toNat < 2 ^ 64 :=
    Nat.lt_trans hbd.scratch_cap_lt (by decide : dimacsBound < 2 ^ 64)
  have htmk_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  dsimp only [Func.wp, kissat_walk_flip_literal_body]
  refine fl_prologue_wp hbd hlen hm hQ fun not_lit sat_b upos_b unsat_b occ_b cur_u0 wv2 m1
    hflip_mx hnot_mx hsat hupos hunsat hocc hwv2 hcu0 hm1 => ?_
  have htmk_f : flip_lit.toNat < vs.tarjan_mark.length := htmk_len.symm ▸ hflip_mx
  have htrc_f : flip_lit.toNat < vs.tarjan_reach.length := htrc_len.symm ▸ hflip_mx
  have htmk_n : not_lit.toNat < vs.tarjan_mark.length := htmk_len.symm ▸ hnot_mx
  have htrc_n : not_lit.toNat < vs.tarjan_reach.length := htrc_len.symm ▸ hnot_mx
  let R_scr : Mem 64 → Prop :=
    Eq (h.At hp) ⋆ (array (t := i8) h.walk_vals wv2 ⋆
      (array (t := i32) h.tarjan_mark vs.tarjan_mark ⋆
        (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R)))
  refine fl_ld_u32_zext htmk_f (sep_rot3 hm1) fun off_m =>
    fl_ld_u32_zext htrc_f (sep_rot4 hm1) fun len_m => ?_
  refine wp_join_state (α := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32))
    (fun st => (st.1, st.2.1, st.2.2.1, ()))
    (fun st m2 => st.1.toNat ≤ ncl.toNat ∧ st.2.2.2.length = vs.scratch_buf.length ∧
      WalkScrPrefixPres vs.scratch_buf st.2.2.2 ∧ FlipMemR h hp vs R wv2 st.2.2.2 m2) ?_ ?_
  · intro _ st1 m2 h2
    clear hm1; dsimp only [Blocks.get]
    refine fl_ld_u32_zext htmk_n (sep_rot3 h2.2.2.2) fun off_b =>
      fl_ld_u32_zext htrc_n (sep_rot4 h2.2.2.2) fun len_b => ?_
    refine wp_join_state (α := BitVec 64 × BitVec 64 × List (BitVec 32))
      (fun st => (st.1, st.2.1, ()))
      (fun st m3 => st.1.toNat ≤ ncl.toNat ∧ st.2.2.length = vs.scratch_buf.length ∧
        WalkScrPrefixPres vs.scratch_buf st.2.2 ∧ FlipMemR h hp vs R wv2 st.2.2 m3) ?_ ?_
    · intro _ st2 m3 h3
      dsimp only [Blocks.get]
      exact fl_ld_u32_zext htrc_f (sep_rot4 h3.2.2.2) fun tf =>
        head_wp_add (va := 2#64) (vb := tf) rfl rfl <|
        fl_ld_u32_zext htrc_n (sep_rot4 h3.2.2.2) fun tn =>
        head_wp_add (va := 2#64 + tf) (vb := tn) rfl rfl <|
        head_wp_add (va := 2#64 + tf + tn) (vb := st1.2.1) rfl rfl <|
        wp_join_state_pure (α := BitVec 64) (fun clp => (clp, ())) (fun _ => True)
          (fun _ clp _ => head_wp_sext_lit (v := 32#64) (by decide) rfl <|
            head_wp_shl_imm (va := clp) (c := 32) rfl (by decide) <|
            head_wp_and (va := st2.1) (vb := 4294967295#64) rfl rfl <|
            head_wp_or (va := clp <<< (32 : Nat)) (vb := st2.1 &&& 4294967295#64) rfl rfl <|
            head_wp_ret rfl (hQ wv2 st2.2.2 _ m3 hwv2 h3.2.1 h3.2.2.1
              (fl_pack_lo_le h3.1) (flipMemR_to_spec h3.2.2.2)))
          (fun _ hJ => fl_jnz_ugt_imm
            (fun _ => head_wp_jump rfl rfl (hJ 4294967295#64 trivial))
            (fun _ => head_wp_jump rfl rfl (hJ _ trivial)))
    · intro _ hJ2
      refine fl_occ_range_wp hocc.2
        (head_wp_jump rfl rfl (hJ2 (st1.1, len_b, st1.2.2.2) m2 h2))
        fun len_b' hoff_b hlb => ?_
      dsimp only [Blocks.get]
      refine wp_while_state (α := BitVec 64 × BitVec 64 × List (BitVec 32))
        (fun st => (st.1, st.2.1, ())) (fun st => len_b'.toNat - st.2.1.toNat)
        (fun st mL => st.2.1.toNat ≤ len_b'.toNat ∧
          FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl st.1 st.2.2 mL) ?_ ?_
      · intro _ hLoop
        exact head_wp_jump rfl rfl (hLoop (st1.1, 0#64, st1.2.2.2) m2
          ⟨Nat.zero_le _, h2.1, h2.2.1, h2.2.2.1, sep_rot5 h2.2.2.2⟩)
      · intro _ stL mL hL hLoop
        dsimp only [Blocks.get]
        refine fl_jnz_ult (fun hk_lt => ?_)
          (fun _ => head_wp_jump rfl rfl (hJ2 (stL.1, len_b', stL.2.2) mL
            ⟨hL.2.1, hL.2.2.1, hL.2.2.2.1, sep_unrot5 hL.2.2.2.2⟩))
        have hL_cap : stL.2.2.length = h.scratch_cap.toNat := hL.2.2.1.trans hscr_len
        have hocc_lt : occ_b.toNat + off_b.toNat + stL.2.1.toNat < stL.2.2.length :=
          hL_cap.symm ▸ fl_occ_idx_lt hocc.2 hoff_b hlb hk_lt
        refine fl_ld_occ hocc_lt (hL_cap.symm ▸ hsc64) hL.2.2.2.2 fun c2 => ?_
        refine wp_join_state1 (α := BitVec 64 × List (BitVec 32)) Prod.fst
          (fun q mN => FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl q.1 q.2 mN) ?_ ?_
        · intro _ q mN hinvN
          dsimp only [Blocks.get]
          have hk1 : (stL.2.1 + 1#64).toNat = stL.2.1.toNat + 1 := fl_add1_lt hk_lt
          exact head_wp_add (va := stL.2.1) (vb := 1#64) rfl rfl <|
            head_wp_jump rfl rfl (hLoop (q.1, stL.2.1 + 1#64, q.2) mN
              (hk1 ▸ fl_sub_lt_sub (Nat.lt_succ_self stL.2.1.toNat) (Nat.succ_le_of_lt hk_lt))
              ⟨hk1 ▸ Nat.succ_le_of_lt hk_lt, hinvN⟩)
        · intro _ hJn
          refine fl_jnz_zext_ult (fun hc2_lt => ?_)
            (fun _ => head_wp_jump rfl rfl (hJn (stL.1, stL.2.2) mL hL.2))
          have hsat_ar : sat_b.toNat + c2.toNat < stL.2.2.length :=
            hL_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc2_lt _) hsat.2
          refine fl_ld_scr_zext hsat_ar (hL_cap.symm ▸ hsc64) hL.2.2.2.2 fun sc => ?_
          refine wp_join_state (α := BitVec 64 × BitVec 32 × List (BitVec 32))
            (fun q => (q.1, q.2.1, ()))
            (fun q mM => FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl q.1 q.2.2 mM)
            (fun _ q mM hinvM => head_wp_jump rfl rfl (hJn (q.1, q.2.2) mM hinvM))
            (fun _ hJm => fl_jnz_ugt_imm (fun _ => ?_)
              (fun _ => head_wp_jump rfl rfl (hJm (stL.1, sc, stL.2.2) mL hL.2)))
          refine head_wp_sub (va := sc) (vb := 1#32) rfl rfl <|
            fl_st_scr_zext hsat.1 hsat_ar (hL_cap.symm ▸ hsc64) hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2
              fun pk_s m_s hlen_s hpres_s hm_s => ?_
          have hinv_s : FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl stL.1 pk_s m_s :=
            ⟨hL.2.1, hlen_s, hpres_s, hm_s⟩
          refine wp_join_state1 (α := BitVec 64 × List (BitVec 32)) Prod.fst
            (fun q mW => FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl q.1 q.2 mW)
            (fun _ q mW hinvW => head_wp_jump rfl rfl (hJm (q.1, sc - 1#32, q.2) mW hinvW))
            (fun _ hJw => fl_jnz_eq_imm (fun _ => fl_jnz_ult (fun hcu_lt => ?_)
              (fun _ => head_wp_jump rfl rfl (hJw (stL.1, pk_s) m_s hinv_s)))
              (fun _ => head_wp_jump rfl rfl (hJw (stL.1, pk_s) m_s hinv_s)))
          have hps_cap : pk_s.length = h.scratch_cap.toNat := hlen_s.trans hscr_len
          have hup_ar : upos_b.toNat + c2.toNat < pk_s.length :=
            hps_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc2_lt _) hupos.2
          refine fl_zext_addr <| head_wp_trunc (va := stL.1) rfl (by decide) <|
            fl_st_scr_at (fl_add_zext hup_ar (hps_cap.symm ▸ hsc64))
              (Nat.le_trans hupos.1 (Nat.le_add_right _ _)) hup_ar hlen_s hpres_s hm_s
              fun pk_u m_u hlen_u hpres_u hm_u => ?_
          have hpu_cap : pk_u.length = h.scratch_cap.toNat := hlen_u.trans hscr_len
          have hun_ar : unsat_b.toNat + stL.1.toNat < pk_u.length :=
            hpu_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcu_lt _) hunsat.2
          exact head_wp_add (va := unsat_b) (vb := stL.1) rfl rfl <|
            head_wp_mul (va := unsat_b + stL.1) (vb := 4#64) rfl rfl <|
            head_wp_add (va := h.scratch_buf) (vb := (unsat_b + stL.1) * 4#64) rfl rfl <|
            fl_st_scr_at (fl_add64 (Nat.lt_trans hun_ar (hpu_cap.symm ▸ hsc64)))
              (Nat.le_trans hunsat.1 (Nat.le_add_right _ _)) hun_ar hlen_u hpres_u hm_u
              fun pk_n m_n hlen_n hpres_n hm_n =>
              head_wp_add (va := stL.1) (vb := 1#64) rfl rfl <| head_wp_jump rfl rfl
                (hJw (stL.1 + 1#64, pk_n) m_n
                  ⟨fl_add1_lt hcu_lt ▸ Nat.succ_le_of_lt hcu_lt, hlen_n, hpres_n, hm_n⟩)
  · intro _ hJ1
    refine fl_occ_range_wp hocc.2
      (head_wp_jump rfl rfl
        (hJ1 (cur_u0, 0#64, len_m, vs.scratch_buf) m1 ⟨hcu0, rfl, fl_pres_refl _, hm1⟩))
      fun len_m' hoff_m hlm => ?_
    dsimp only [Blocks.get]
    refine wp_while_state (α := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32))
      (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => len_m'.toNat - st.2.2.1.toNat)
      (fun st mL => st.2.2.1.toNat ≤ len_m'.toNat ∧
        FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl st.1 st.2.2.2 mL) ?_ ?_
    · intro _ hLoop
      exact head_wp_jump rfl rfl (hLoop (cur_u0, 0#64, 0#64, vs.scratch_buf) m1
        ⟨Nat.zero_le _, hcu0, rfl, fl_pres_refl _, sep_rot5 hm1⟩)
    · intro _ stL mL hL hLoop
      dsimp only [Blocks.get]
      refine fl_jnz_ult (fun hk_lt => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ1 (stL.1, stL.2.1, len_m', stL.2.2.2) mL
          ⟨hL.2.1, hL.2.2.1, hL.2.2.2.1, sep_unrot5 hL.2.2.2.2⟩))
      have hL_cap : stL.2.2.2.length = h.scratch_cap.toNat := hL.2.2.1.trans hscr_len
      have hocc_lt : occ_b.toNat + off_m.toNat + stL.2.2.1.toNat < stL.2.2.2.length :=
        hL_cap.symm ▸ fl_occ_idx_lt hocc.2 hoff_m hlm hk_lt
      refine fl_ld_occ hocc_lt (hL_cap.symm ▸ hsc64) hL.2.2.2.2 fun c1 => ?_
      refine wp_join_state (α := BitVec 64 × BitVec 64 × List (BitVec 32))
        (fun q => (q.1, q.2.1, ()))
        (fun q mN => FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl q.1 q.2.2 mN) ?_ ?_
      · intro _ q mN hinvN
        dsimp only [Blocks.get]
        have hk1 : (stL.2.2.1 + 1#64).toNat = stL.2.2.1.toNat + 1 := fl_add1_lt hk_lt
        exact head_wp_add (va := stL.2.2.1) (vb := 1#64) rfl rfl <|
          head_wp_jump rfl rfl (hLoop (q.1, q.2.1, stL.2.2.1 + 1#64, q.2.2) mN
            (hk1 ▸ fl_sub_lt_sub (Nat.lt_succ_self stL.2.2.1.toNat) (Nat.succ_le_of_lt hk_lt))
            ⟨hk1 ▸ Nat.succ_le_of_lt hk_lt, hinvN⟩)
      · intro _ hJn
        refine fl_jnz_zext_ult (fun hc1_lt => ?_)
          (fun _ => head_wp_jump rfl rfl (hJn (stL.1, stL.2.1, stL.2.2.2) mL hL.2))
        have hsat_ar : sat_b.toNat + c1.toNat < stL.2.2.2.length :=
          hL_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc1_lt _) hsat.2
        refine fl_ld_scr_zext hsat_ar (hL_cap.symm ▸ hsc64) hL.2.2.2.2 fun sc =>
          fl_zext_addr <| head_wp_add (va := sc) (vb := 1#32) rfl rfl <|
          fl_st_scr_at (fl_add_zext hsat_ar (hL_cap.symm ▸ hsc64))
            (Nat.le_trans hsat.1 (Nat.le_add_right _ _)) hsat_ar hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2
            fun pk_s m_s hlen_s hpres_s hm_s => ?_
        have hinv_s : FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl stL.1 pk_s m_s :=
          ⟨hL.2.1, hlen_s, hpres_s, hm_s⟩
        refine wp_join_state (α := BitVec 64 × BitVec 64 × List (BitVec 32))
          (fun q => (q.1, q.2.1, ()))
          (fun q mS => FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl q.1 q.2.2 mS)
          (fun _ q mS hinvS => head_wp_jump rfl rfl (hJn q mS hinvS))
          (fun _ hJs => fl_jnz_eq_imm (fun _ => fl_jnz_ugt_imm (fun hcu_pos =>
            fl_jnz_ule (fun hcu_le => ?_)
              (fun _ => head_wp_jump rfl rfl (hJs (stL.1, stL.2.1, pk_s) m_s hinv_s)))
            (fun _ => head_wp_jump rfl rfl (hJs (stL.1, stL.2.1, pk_s) m_s hinv_s)))
            (fun _ => head_wp_jump rfl rfl (hJs (stL.1, stL.2.1, pk_s) m_s hinv_s)))
        have hps_cap : pk_s.length = h.scratch_cap.toNat := hlen_s.trans hscr_len
        have hup_ar : upos_b.toNat + c1.toNat < pk_s.length :=
          hps_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc1_lt _) hupos.2
        refine fl_ld_scr_zext hup_ar (hps_cap.symm ▸ hsc64) hm_s fun pos => ?_
        refine wp_join_state (α := BitVec 64 × BitVec 64 × List (BitVec 32))
          (fun q => (q.1, q.2.1, ()))
          (fun q mP => FlipScrInv h.scratch_buf vs.scratch_buf R_scr ncl q.1 q.2.2 mP)
          (fun _ q mP hinvP => head_wp_jump rfl rfl (hJs q mP hinvP))
          (fun _ hJsw => fl_jnz_zext_ult (fun hpos_lt => ?_)
            (fun _ => head_wp_jump rfl rfl (hJsw (stL.1, stL.2.1, pk_s) m_s hinv_s)))
        have huc_le : unsat_b.toNat + stL.1.toNat ≤ pk_s.length :=
          hps_cap.symm ▸ Nat.le_trans (Nat.add_le_add_left hcu_le _) hunsat.2
        have ha1 : (unsat_b + stL.1).toNat = unsat_b.toNat + stL.1.toNat :=
          fl_add64 (Nat.lt_of_le_of_lt huc_le (hps_cap.symm ▸ hsc64))
        have h1_le : 1 ≤ unsat_b.toNat + stL.1.toNat := Nat.le_trans hcu_pos (Nat.le_add_left _ _)
        have hs1u : (unsat_b + stL.1 - 1#64).toNat = unsat_b.toNat + stL.1.toNat - 1 := by
          have h1' : (1#64 : BitVec 64).toNat ≤ (unsat_b + stL.1).toNat := ha1.symm ▸ h1_le
          rw [fl_sub64 h1', ha1]; rfl
        have hlast_lt : unsat_b.toNat + stL.1.toNat - 1 < pk_s.length :=
          Nat.lt_of_lt_of_le (Nat.sub_lt h1_le (by decide)) huc_le
        refine head_wp_add (va := unsat_b) (vb := stL.1) rfl rfl <|
          head_wp_sub (va := unsat_b + stL.1) (vb := 1#64) rfl rfl <|
          fl_ld_ar hs1u hlast_lt hm_s ?_
        generalize pk_s[unsat_b.toNat + stL.1.toNat - 1]'hlast_lt = last_c
        refine wp_join_state_pure (α := BitVec 64) (fun sw => (sw, ())) (fun _ => True)
          (fun _ sw' _ => ?_)
          (fun _ hJ => head_wp_cmp_ne (va := last_c) (vb := c1) rfl rfl <| head_wp_jnz rfl
            (fun _ => head_wp_add (va := stL.2.1) (vb := 1#64) rfl rfl <|
              head_wp_jump rfl rfl (hJ (stL.2.1 + 1#64) trivial))
            (fun _ => head_wp_jump rfl rfl (hJ stL.2.1 trivial)))
        dsimp only [Blocks.get]
        have hpos_ar : unsat_b.toNat + pos.toNat < pk_s.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos_lt _) huc_le
        refine fl_st_scr_zext hunsat.1 hpos_ar (hps_cap.symm ▸ hsc64) hlen_s hpres_s hm_s
          fun pk_l m_l hlen_l hpres_l hm_l => ?_
        have hlen_l_cap : pk_l.length = h.scratch_cap.toNat := hlen_l.trans hscr_len
        refine wp_join_state0 (α := List (BitVec 32))
          (fun scrY mY => scrY.length = vs.scratch_buf.length ∧
            WalkScrPrefixPres vs.scratch_buf scrY ∧
            (array (t := i32) h.scratch_buf scrY ⋆ R_scr) mY)
          (fun _ scrY mY hY => ?_) (fun _ hJi => ?_)
        · dsimp only [Blocks.get]
          have hY_cap : scrY.length = h.scratch_cap.toNat := hY.1.trans hscr_len
          have hc1_ar : upos_b.toNat + c1.toNat < scrY.length :=
            hY_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc1_lt _) hupos.2
          refine fl_st_scr_zext hupos.1 hc1_ar (hY_cap.symm ▸ hsc64) hY.1 hY.2.1 hY.2.2
            fun pk_f m_f hlen_f hpres_f hm_f =>
            head_wp_sub (va := stL.1) (vb := 1#64) rfl rfl <| head_wp_jump rfl rfl ?_
          have hcu1 : (stL.1 - 1#64).toNat ≤ ncl.toNat := by
            rw [fl_sub64 (b := 1#64) hcu_pos]; exact Nat.le_trans (Nat.sub_le _ _) hcu_le
          exact hJsw (stL.1 - 1#64, sw', pk_f) m_f ⟨hcu1, hlen_f, hpres_f, hm_f⟩
        · refine fl_jnz_zext_ult (fun hlc_lt => ?_)
            (fun _ => head_wp_jump rfl rfl (hJi pk_l m_l ⟨hlen_l, hpres_l, hm_l⟩))
          have hlc_ar : upos_b.toNat + last_c.toNat < pk_l.length :=
            hlen_l_cap.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlc_lt _) hupos.2
          exact fl_st_scr_zext hupos.1 hlc_ar (hlen_l_cap.symm ▸ hsc64) hlen_l hpres_l hm_l
            fun pk_p m_p hlen_p hpres_p hm_p =>
            head_wp_jump rfl rfl (hJi pk_p m_p ⟨hlen_p, hpres_p, hm_p⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
