/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Basic
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack.Deps
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_backtrack_without_updating_phases`
(`Proofs/Backtrack/kissat_backtrack_without_updating_phases.lean`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Src.Backtrack
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec`, `FullHdr`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem bt_lt_two_mul_of_div2 {a n : Nat} (h : a / 2 < n) : a < 2 * n := by
  have h1 : 2 * (a / 2 + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 h
  have h2 : a < 2 * (a / 2) + 2 :=
    @Eq.subst Nat (fun x => x < 2 * (a / 2) + 2) _ _ (Nat.div_add_mod a 2)
      (Nat.add_lt_add_left (Nat.mod_lt a (by decide : 0 < 2)) (2 * (a / 2)))
  exact Nat.lt_of_lt_of_le h2 (Nat.mul_succ 2 (a / 2) ▸ h1)

private theorem bt_mul4_eq (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])

private theorem bt_addr8_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]

private theorem bt_addr32_u64 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  congr 1; rw [bt_mul4_eq, hn]; rfl

private theorem bt_addr32_u32 (base : BitVec 64) (idx : BitVec 32) {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  bt_addr32_u64 base (idx.setWidth 64) ((Common.bv32_setWidth64_toNat idx).trans hn)

private theorem bt_hdr_post_eq (h : FullHdr) (hl unass' qsi' qss' te' prop' cl' : BitVec 64) :
    ((((((h.set_heap_len hl).set_q_search_idx qsi').set_q_search_stamp qss').set_unassigned
      unass').set_trail_end te').set_propagated prop').set_cur_level cl' =
      backtrackRawHdrSet h hl unass' qsi' qss' te' prop' cl' := rfl

private theorem bt_hdr_self_hl (h : FullHdr) : h.set_heap_len h.heap_len = h := rfl

private theorem bt_hdr_self_qsi_qss (h : FullHdr) (hl : BitVec 64) :
    ((h.set_heap_len hl).set_q_search_idx h.q_search_idx).set_q_search_stamp h.q_search_stamp =
      h.set_heap_len hl := rfl

private theorem bt_hdr_self_prop (h : FullHdr) : h.set_propagated h.propagated = h := rfl

private theorem bt_hdr_prop_idem (h : FullHdr) (a b : BitVec 64) :
    (h.set_propagated a).set_propagated b = h.set_propagated b := rfl

private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h

private theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h

private theorem sep_left_comm (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by rw [sep_left_comm A B] at h; exact h

private theorem sep_rot3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)

private theorem sep_unrot3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => sep_rot2) (sep_rot2 h)

private def BtArrA (h : FullHdr) (trl lvl tpos : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h.trail trl ⋆ (array (t := i32) h.level lvl ⋆ array (t := i32) h.trail_pos tpos)

private def BtArrB (h : FullHdr) (vals : List (BitVec 8)) (rsns fl : List (BitVec 32)) :
    Mem 64 → Prop :=
  array (t := i8) h.values vals ⋆ (array (t := i32) h.reason rsns ⋆ array (t := i32) h.flags fl)

private def BtArrC (h : FullHdr) (qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.q_stamp qs ⋆ (array (t := i32) h.frame_trail ftrl ⋆
    (array (t := i32) h.heap hp ⋆ (array (t := i32) h.pos ps ⋆ (array64 h.score sc ⋆ R))))

private abbrev BtMem (p0 : BitVec 64) (h1 h2 : FullHdr) (vals : List (BitVec 8))
    (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)) (sc : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h1.At p0) ⋆ (BtArrA h2 trl lvl tpos ⋆ (BtArrB h2 vals rsns fl ⋆ BtArrC h2 qs ftrl hp ps sc R))

private theorem btRawMem_cfg_eq {p0 : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    (vals : List (BitVec 8)) (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) :
    BacktrackRawMem p0 h1 vals fl lvl rsns trl tpos qs ftrl hp ps sc =
      (Eq (h1.At p0) ⋆ array (t := i8) h2.values vals ⋆ array (t := i32) h2.flags fl ⋆
        array (t := i32) h2.level lvl ⋆ array (t := i32) h2.reason rsns ⋆
        array (t := i32) h2.trail trl ⋆ array (t := i32) h2.trail_pos tpos ⋆
        array (t := i32) h2.q_stamp qs ⋆ array (t := i32) h2.frame_trail ftrl ⋆
        array (t := i32) h2.heap hp ⋆ array (t := i32) h2.pos ps ⋆ array64 h2.score sc) := by
  unfold BacktrackRawMem
  rw [show h1.values = h2.values from congrArg FullHdrCfg.values hcfg,
    show h1.flags = h2.flags from congrArg FullHdrCfg.flags hcfg,
    show h1.level = h2.level from congrArg FullHdrCfg.level hcfg,
    show h1.reason = h2.reason from congrArg FullHdrCfg.reason hcfg,
    show h1.trail = h2.trail from congrArg FullHdrCfg.trail hcfg,
    show h1.trail_pos = h2.trail_pos from congrArg FullHdrCfg.trail_pos hcfg,
    show h1.q_stamp = h2.q_stamp from congrArg FullHdrCfg.q_stamp hcfg,
    show h1.frame_trail = h2.frame_trail from congrArg FullHdrCfg.frame_trail hcfg,
    show h1.heap = h2.heap from congrArg FullHdrCfg.heap hcfg,
    show h1.pos = h2.pos from congrArg FullHdrCfg.pos hcfg,
    show h1.score = h2.score from congrArg FullHdrCfg.score hcfg]

private theorem btMem_of_raw {p0 : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals : List (BitVec 8)} {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BacktrackRawMem p0 h1 vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m) :
    BtMem p0 h1 h2 vals fl lvl rsns trl tpos qs ftrl hp ps sc R m := by
  rw [btRawMem_cfg_eq hcfg] at hm
  unfold BtMem BtArrA BtArrB BtArrC
  simp only [sep_assoc] at hm ⊢
  rw [sep_left_comm (array (t := i32) h2.reason rsns) (array (t := i32) h2.trail trl),
    sep_left_comm (array (t := i32) h2.level lvl) (array (t := i32) h2.trail trl),
    sep_left_comm (array (t := i32) h2.flags fl) (array (t := i32) h2.trail trl),
    sep_left_comm (array (t := i8) h2.values vals) (array (t := i32) h2.trail trl),
    sep_left_comm (array (t := i32) h2.flags fl) (array (t := i32) h2.level lvl),
    sep_left_comm (array (t := i8) h2.values vals) (array (t := i32) h2.level lvl),
    sep_left_comm (array (t := i32) h2.reason rsns) (array (t := i32) h2.trail_pos tpos),
    sep_left_comm (array (t := i32) h2.flags fl) (array (t := i32) h2.trail_pos tpos),
    sep_left_comm (array (t := i8) h2.values vals) (array (t := i32) h2.trail_pos tpos),
    sep_left_comm (array (t := i32) h2.flags fl) (array (t := i32) h2.reason rsns)] at hm
  exact hm

private theorem btMem_to_raw {p0 : BitVec 64} {h1 h2 : FullHdr} (hcfg : h1.cfg = h2.cfg)
    {vals : List (BitVec 8)} {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : BtMem p0 h1 h2 vals fl lvl rsns trl tpos qs ftrl hp ps sc R m) :
    (BacktrackRawMem p0 h1 vals fl lvl rsns trl tpos qs ftrl hp ps sc ⋆ R) m := by
  rw [btRawMem_cfg_eq hcfg]
  unfold BtMem BtArrA BtArrB BtArrC at hm
  simp only [sep_assoc] at hm ⊢
  rw [sep_left_comm (array (t := i32) h2.reason rsns) (array (t := i32) h2.flags fl),
    sep_left_comm (array (t := i32) h2.trail_pos tpos) (array (t := i8) h2.values vals),
    sep_left_comm (array (t := i32) h2.trail_pos tpos) (array (t := i32) h2.flags fl),
    sep_left_comm (array (t := i32) h2.trail_pos tpos) (array (t := i32) h2.reason rsns),
    sep_left_comm (array (t := i32) h2.level lvl) (array (t := i8) h2.values vals),
    sep_left_comm (array (t := i32) h2.level lvl) (array (t := i32) h2.flags fl),
    sep_left_comm (array (t := i32) h2.trail trl) (array (t := i8) h2.values vals),
    sep_left_comm (array (t := i32) h2.trail trl) (array (t := i32) h2.flags fl),
    sep_left_comm (array (t := i32) h2.trail trl) (array (t := i32) h2.level lvl),
    sep_left_comm (array (t := i32) h2.trail trl) (array (t := i32) h2.reason rsns)] at hm
  exact hm

private theorem bt_focus_a1 {H A1 A2 A3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ R)) m) : (A1 ⋆ ((A2 ⋆ A3) ⋆ (H ⋆ R))) m :=
  sep_assoc_r (sep_rot2 h)

private theorem bt_unfocus_a1 {H A1 A2 A3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ ((A2 ⋆ A3) ⋆ (H ⋆ R))) m) : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ R)) m :=
  sep_rot2 (sep_assoc_l h)

private theorem bt_focus_a2 {H A1 A2 A3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ R)) m) : (A2 ⋆ (A1 ⋆ (A3 ⋆ (H ⋆ R)))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_assoc_r) (sep_assoc_r (sep_rot2 h)))

private theorem bt_unfocus_a2 {H A1 A2 A3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ (A1 ⋆ (A3 ⋆ (H ⋆ R)))) m) : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ R)) m :=
  sep_rot2 (sep_assoc_l (sep_mono_r (fun _ => sep_assoc_l) (sep_rot2 h)))

private theorem bt_focus_a3 {H A1 A2 A3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ R)) m) : (A3 ⋆ (A1 ⋆ (A2 ⋆ (H ⋆ R)))) m :=
  sep_rot3 (sep_mono_r (fun _ => sep_assoc_r) (sep_assoc_r (sep_rot2 h)))

private theorem bt_unfocus_a3 {H A1 A2 A3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A3 ⋆ (A1 ⋆ (A2 ⋆ (H ⋆ R)))) m) : (H ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ R)) m :=
  sep_rot2 (sep_assoc_l (sep_mono_r (fun _ => sep_assoc_l) (sep_unrot3 h)))

private theorem bt_focus_b1 {H A B1 B2 B3 C : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ ((B1 ⋆ (B2 ⋆ B3)) ⋆ C))) m) : (B1 ⋆ ((B2 ⋆ B3) ⋆ (H ⋆ (A ⋆ C)))) m :=
  sep_assoc_r (sep_rot3 h)

private theorem bt_unfocus_b1 {H A B1 B2 B3 C : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ ((B2 ⋆ B3) ⋆ (H ⋆ (A ⋆ C)))) m) : (H ⋆ (A ⋆ ((B1 ⋆ (B2 ⋆ B3)) ⋆ C))) m :=
  sep_unrot3 (sep_assoc_l h)

private theorem bt_focus_b2 {H A B1 B2 B3 C : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ ((B1 ⋆ (B2 ⋆ B3)) ⋆ C))) m) : (B2 ⋆ (B1 ⋆ (B3 ⋆ (H ⋆ (A ⋆ C))))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_assoc_r) (sep_assoc_r (sep_rot3 h)))

private theorem bt_unfocus_b2 {H A B1 B2 B3 C : Mem 64 → Prop} {m : Mem 64}
    (h : (B2 ⋆ (B1 ⋆ (B3 ⋆ (H ⋆ (A ⋆ C))))) m) : (H ⋆ (A ⋆ ((B1 ⋆ (B2 ⋆ B3)) ⋆ C))) m :=
  sep_unrot3 (sep_assoc_l (sep_mono_r (fun _ => sep_assoc_l) (sep_rot2 h)))

private theorem bt_focus_b3 {H A B1 B2 B3 C : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ ((B1 ⋆ (B2 ⋆ B3)) ⋆ C))) m) : (B3 ⋆ (B1 ⋆ (B2 ⋆ (H ⋆ (A ⋆ C))))) m :=
  sep_rot3 (sep_mono_r (fun _ => sep_assoc_r) (sep_assoc_r (sep_rot3 h)))

private theorem bt_focus_c1 {H A B C1 C2 : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ (B ⋆ (C1 ⋆ C2)))) m) : (C1 ⋆ (H ⋆ (A ⋆ (B ⋆ C2)))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot3) h)

private theorem bt_focus_c2 {H A B C1 C2 C3 : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ (B ⋆ (C1 ⋆ (C2 ⋆ C3))))) m) : (C2 ⋆ (H ⋆ (A ⋆ (B ⋆ (C1 ⋆ C3))))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot3) (sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_rot2))) h))

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}

private theorem bt_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem bt_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem bt_ld_ar32_u64 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : BitVec 32 → Expr Val Cont []} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p => .load i32 (.var p.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (bt_addr32_u64 base idx hn) hlt hm hk

private theorem bt_st_ar32_u64 {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : Arg Val i32} {val : BitVec 32} {k : Expr Val Cont []} (hn : idx.toNat = n)
    (hv : v.val = val) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .store (t := i32) v (.var p.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (bt_addr32_u64 base idx hn) hlt hm
      (fun m' hm' => hk m' (hv ▸ hm'))

private theorem bt_ld_ar32_u32 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : BitVec 32 → Expr Val Cont []} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.fst, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p => .load i32 (.var p.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (bt_addr32_u32 base idx hn) hlt hm hk

private theorem bt_st_ar32_u32 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {v : Arg Val i32} {val : BitVec 32} {k : Expr Val Cont []}
    (hn : idx.toNat = n) (hv : v.val = val) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.fst, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .store (t := i32) v (.var p.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (bt_addr32_u32 base idx hn) hlt hm
      (fun m' hm' => hk m' (hv ▸ hm'))

private theorem bt_st_ar8_u32_0 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 8)} {k : Expr Val Cont []} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base (xs.set idx.toNat 0#8) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var base, .var z.fst, ())) fun p =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun zero =>
      .store (t := i8) (.var zero.fst) (.var p.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc_lit (by decide) rfl <|
    wp_store_array (t := i8) (by decide) (bt_addr8_u32 base idx) hlt hm hk

private theorem bt_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem bt_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem bt_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem bt_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

/-! ## 1. Batched Header-Load, Prologue, Post-Loop & Shared Loop-Body Combinators -/

private theorem bt_prologue_wp {p0 target_lvl : BitVec 64} {h : FullHdr}
    {vals : List (BitVec 8)} {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop}
    {qBodies : BitVec 64 → Tup Cont [[i64]] → Blocks Val Cont [] [[i64]]}
    (htl : target_lvl.toNat < h.cur_level.toNat → target_lvl.toNat + 1 < ftrl.length)
    (hm : BtMem p0 h h vals fl lvl rsns trl tpos qs ftrl hp ps sc R m)
    (hRet : h.cur_level.toNat ≤ target_lvl.toNat → Q () m)
    (hBody : target_lvl.toNat < h.cur_level.toNat → ∀ (Jq : Cont [i64]) (q0 : BitVec 64),
      q0.toNat = min (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat h.trail_end.toNat →
      wp Γ Q X (Blocks.get (qBodies h.trail_end (Jq, ())) .here (q0, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var p0, .imm 160#64, ())) fun p1 =>
       .load i64 (.var p1.fst) fun cl =>
       .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var cl, .var target_lvl, ())) fun c1 =>
       .jnz (.var c1.fst) (.ret ())
         (.let_ (Op.mk (.add i64) (.var p0, .imm 832#64, ())) fun p2 =>
          .load i64 (.var p2.fst) fun pFtrl =>
          .let_ (Op.mk (.add i64) (.var p0, .imm 144#64, ())) fun p3 =>
          .load i64 (.var p3.fst) fun tend =>
          .let_ (Op.mk (.add i64) (.var target_lvl, .imm 1#64, ())) fun p4 =>
          .let_ (Op.mk (.mul i64) (.var p4.fst, .imm 4#64, ())) fun p5 =>
          .let_ (Op.mk (.add i64) (.var pFtrl, .var p5.fst, ())) fun p6 =>
          .load i32 (.var p6.fst) fun f0 =>
          .let_ (Op.mk (.zext 32 64) (.var f0, ())) fun qraw =>
          .group (sig := [[i64]]) (qBodies tend) fun Js =>
            .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var qraw.fst, .var tend, ())) fun c2 =>
            .jnz (.var c2.fst) (.jump Js.fst (.var tend, ()))
              (.jump Js.fst (.var qraw.fst, ())))) m := by
  refine bt_ld_hdr (by decide) (FullHdr.slice_cur_level h) hm <|
    bt_jnz_ule (va := h.cur_level) (vb := target_lvl) rfl rfl
      (fun hle => head_wp_ret rfl (hRet hle)) (fun hlt_cl => ?_)
  have hftrl_len : target_lvl.toNat + 1 < ftrl.length := htl hlt_cl
  have htl1 : (target_lvl + 1#64).toNat = target_lvl.toNat + 1 :=
    Common.bv64_add1_toNat_lt hlt_cl
  refine bt_ld_hdr (by decide) (FullHdr.slice_frame_trail h) hm <|
    bt_ld_hdr (by decide) (FullHdr.slice_trail_end h) hm <| head_wp_add rfl rfl <|
    bt_ld_ar32_u64 htl1 hftrl_len (bt_focus_c2 hm) <| head_wp_zext rfl (by decide) ?_
  let qraw := (ftrl[target_lvl.toNat + 1]'hftrl_len).setWidth 64
  have hqraw_nat : qraw.toNat = (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat := by
    rw [Common.bv32_setWidth64_toNat, list_getD_eq_getElem hftrl_len]
  exact wp_join_state1 (α := BitVec 64) id
    (fun q0 mq => m = mq ∧
      q0.toNat = min (ftrl[target_lvl.toNat + 1]?.getD 0#32).toNat h.trail_end.toNat)
    (fun Jq q0 _ ⟨heq, hq0_nat⟩ => heq ▸ hBody hlt_cl Jq q0 hq0_nat)
    (fun _ hJq => bt_jnz_ugt rfl rfl
      (fun hgt => head_wp_jump rfl rfl <| hJq h.trail_end m
        ⟨rfl, (Nat.min_eq_right (Nat.le_of_lt (hqraw_nat ▸ hgt))).symm⟩)
      (fun hle => head_wp_jump rfl rfl <| hJq qraw m
        ⟨rfl, hqraw_nat.trans (Nat.min_eq_left (hqraw_nat ▸ hle)).symm⟩))

private theorem bt_ld_stable_hdrs {p0 : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont []} (hm : (Eq (h.At p0) ⋆ R) m)
    (hk : wp Γ Q X (k h.values h.level h.reason h.trail h.trail_pos h.flags h.cur_vars) m) :
    wp Γ Q X
    (.let_ (Op.mk (.add i64) (.var p0, .imm 64#64, ())) fun p1 => .load i64 (.var p1.fst) fun x1 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 80#64, ())) fun p2 => .load i64 (.var p2.fst) fun x2 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 88#64, ())) fun p3 => .load i64 (.var p3.fst) fun x3 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 96#64, ())) fun p4 => .load i64 (.var p4.fst) fun x4 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 360#64, ())) fun p5 => .load i64 (.var p5.fst) fun x5 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 800#64, ())) fun p6 => .load i64 (.var p6.fst) fun x6 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 776#64, ())) fun p7 => .load i64 (.var p7.fst) fun x7 =>
     k x1 x2 x3 x4 x5 x6 x7) m :=
  bt_ld_hdr (by decide) (FullHdr.slice_values h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_level h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_reason h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_trail h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_trail_pos h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_flags h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm hk

private theorem bt_ld_focused_hdrs {p0 : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont []} (hm : (Eq (h.At p0) ⋆ R) m)
    (hk : wp Γ Q X (k h.values h.level h.reason h.trail h.trail_pos h.q_stamp h.flags h.cur_vars
      h.q_search_stamp h.q_search_idx) m) :
    wp Γ Q X
    (.let_ (Op.mk (.add i64) (.var p0, .imm 64#64, ())) fun p1 => .load i64 (.var p1.fst) fun x1 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 80#64, ())) fun p2 => .load i64 (.var p2.fst) fun x2 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 88#64, ())) fun p3 => .load i64 (.var p3.fst) fun x3 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 96#64, ())) fun p4 => .load i64 (.var p4.fst) fun x4 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 360#64, ())) fun p5 => .load i64 (.var p5.fst) fun x5 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 384#64, ())) fun p6 => .load i64 (.var p6.fst) fun x6 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 800#64, ())) fun p7 => .load i64 (.var p7.fst) fun x7 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 776#64, ())) fun p8 => .load i64 (.var p8.fst) fun x8 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 632#64, ())) fun p9 => .load i64 (.var p9.fst) fun x9 =>
     .let_ (Op.mk (.add i64) (.var p0, .imm 624#64, ())) fun pA => .load i64 (.var pA.fst) fun xA =>
     k x1 x2 x3 x4 x5 x6 x7 x8 x9 xA) m :=
  bt_ld_hdr (by decide) (FullHdr.slice_values h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_level h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_reason h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_trail h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_trail_pos h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_q_stamp h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_flags h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_q_search_stamp h) hm <|
  bt_ld_hdr (by decide) (FullHdr.slice_q_search_idx h) hm hk

private theorem bt_ld_lit_v_wp {R : Mem 64 → Prop} {base p : BitVec 64} {trl : List (BitVec 32)}
    {k : BitVec 32 → Tup Val [i32] → Expr Val Cont []} (hp : p.toNat < trl.length)
    (hm : (array (t := i32) base trl ⋆ R) m)
    (hk : wp Γ Q X (k (trl[p.toNat]'hp) ((trl[p.toNat]'hp) >>> (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var p, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun a =>
      .load i32 (.var a.fst) fun lit =>
      .let_ (Op.mk (.lshr i32) (.var lit, .imm 1#32, ())) fun v => k lit v) m :=
  bt_ld_ar32_u64 rfl hp hm <| head_wp_lshr_imm (c := 1) rfl (by decide) hk

private theorem bt_clamp_prop_wp {p0 x : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {bodies : Tup Cont [[]] → Blocks Val Cont [] [[]]} (hm : (Eq (h.At p0) ⋆ R) m)
    (hk : ∀ (J : Cont []) (prop' : BitVec 64) (m' : Mem 64), prop'.toNat ≤ x.toNat →
      (Eq ((h.set_propagated prop').At p0) ⋆ R) m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m') :
    wp Γ Q X (.group (sig := [[]]) bodies fun Js =>
      .let_ (Op.mk (.add i64) (.var p0, .imm 152#64, ())) fun p1 =>
      .load i64 (.var p1.fst) fun ld =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld, .var x, ())) fun c =>
      .jnz (.var c.fst)
        (.let_ (Op.mk (.add i64) (.var p0, .imm 152#64, ())) fun p2 =>
         .store (t := i64) (.var x) (.var p2.fst) (.jump Js.fst ()))
        (.jump Js.fst ())) m :=
  wp_join0 (fun m' => ∃ prop' : BitVec 64, prop'.toNat ≤ x.toNat ∧
      (Eq ((h.set_propagated prop').At p0) ⋆ R) m')
    (fun J m' ⟨prop', hle, hm'⟩ => hk J prop' m' hle hm')
    (fun _ hJ =>
      bt_ld_hdr (by decide) (FullHdr.slice_propagated h) hm <|
      bt_jnz_ugt rfl rfl
        (fun _ => bt_st_hdr (by decide) (FullHdr.slice_propagated h)
          (FullHdr.set_propagated_toBytes h x) hm fun m' hm' =>
          head_wp_jump rfl rfl (hJ m' ⟨x, Nat.le_refl _, hm'⟩))
        (fun hle => head_wp_jump rfl rfl (hJ m ⟨h.propagated, hle,
          (bt_hdr_self_prop h).symm ▸ hm⟩)))

private theorem bt_post_wp {p0 q0 q target_lvl uadd hl qsi qss : BitVec 64} {h : FullHdr}
    {R : Mem 64 → Prop}
    (hm : (Eq ((((h.set_heap_len hl).set_q_search_idx qsi).set_q_search_stamp qss).At p0) ⋆ R) m)
    (hPost : ∀ (prop' : BitVec 64) (m' : Mem 64), prop'.toNat ≤ q.toNat →
      (Eq ((backtrackRawHdrSet h hl (h.unassigned + uadd) qsi qss q prop' target_lvl).At p0) ⋆ R)
        m' → Q () m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p0, .imm 792#64, ())) fun p1 =>
      .load i64 (.var p1.fst) fun ld =>
      .let_ (Op.mk (.add i64) (.var ld, .var uadd, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var p0, .imm 792#64, ())) fun p3 =>
      .store (t := i64) (.var p2.fst) (.var p3.fst)
        (.let_ (Op.mk (.add i64) (.var p0, .imm 144#64, ())) fun p4 =>
         .store (t := i64) (.var q) (.var p4.fst)
           (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               .let_ (Op.mk (.add i64) (.var p0, .imm 160#64, ())) fun p5 =>
               .store (t := i64) (.var target_lvl) (.var p5.fst) (.ret ())) Blocks.nil)
               fun Js2 =>
               .let_ (Op.mk (.add i64) (.var p0, .imm 152#64, ())) fun p6 =>
               .load i64 (.var p6.fst) fun ld2 =>
               .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld2, .var q, ())) fun c2 =>
               .jnz (.var c2.fst)
                 (.let_ (Op.mk (.add i64) (.var p0, .imm 152#64, ())) fun p7 =>
                  .store (t := i64) (.var q) (.var p7.fst) (.jump Js2.fst ()))
                 (.jump Js2.fst ())) Blocks.nil)
             fun Js1 =>
             .let_ (Op.mk (.add i64) (.var p0, .imm 152#64, ())) fun p8 =>
             .load i64 (.var p8.fst) fun ld1 =>
             .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld1, .var q0, ())) fun c1 =>
             .jnz (.var c1.fst)
               (.let_ (Op.mk (.add i64) (.var p0, .imm 152#64, ())) fun p9 =>
                .store (t := i64) (.var q0) (.var p9.fst) (.jump Js1.fst ()))
               (.jump Js1.fst ())))) m := by
  let h0 := ((h.set_heap_len hl).set_q_search_idx qsi).set_q_search_stamp qss
  refine bt_ld_hdr (by decide) (FullHdr.slice_unassigned h0) hm <| head_wp_add rfl rfl <|
    bt_st_hdr (by decide) (FullHdr.slice_unassigned h0)
      (FullHdr.set_unassigned_toBytes h0 (h0.unassigned + uadd)) hm fun m1 hm1 =>
    bt_st_hdr (by decide) (FullHdr.slice_trail_end (h0.set_unassigned (h0.unassigned + uadd)))
      (FullHdr.set_trail_end_toBytes _ q) hm1 fun m2 hm2 =>
    bt_clamp_prop_wp hm2 fun _ prop1 m3 _ hm3 =>
    bt_clamp_prop_wp hm3 fun _ prop2 m4 hle2 hm4 =>
    bt_st_hdr (by decide) (FullHdr.slice_cur_level _) (FullHdr.set_cur_level_toBytes _ target_lvl)
      hm4 fun m5 hm5 => head_wp_ret rfl (hPost prop2 m5 hle2 (by
        rw [bt_hdr_prop_idem, bt_hdr_post_eq] at hm5; exact hm5))

private theorem bt_keep_branch_wp {p0 target_lvl q : BitVec 64} {h1 h : FullHdr}
    {lit : BitVec 32} {vals : List (BitVec 8)}
    {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)} {sc : List (BitVec 64)}
    {R : Mem 64 → Prop} {kKeep : Tup Val [i64] → Expr Val Cont []} {eElse : Expr Val Cont []}
    (hlvl : h.cur_vars.toNat ≤ lvl.length) (htpos : h.cur_vars.toNat ≤ tpos.length)
    (hq_trl : q.toNat < trl.length)
    (hm : BtMem p0 h1 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R m)
    (hKeep : lit.toNat / 2 < h.cur_vars.toNat →
      (lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat →
      ∀ m', BtMem p0 h1 h vals fl lvl rsns (trl.set q.toNat lit)
          (tpos.set (lit.toNat / 2) (q.setWidth 32)) qs ftrl hp ps sc R m' →
        wp Γ Q X (kKeep (q + 1#64, ())) m')
    (hElse : (lit.toNat / 2 < h.cur_vars.toNat →
        target_lvl.toNat < (lvl[lit.toNat / 2]?.getD 0#32).toNat) →
      wp Γ Q X eElse m) :
    let v := lit >>> (1 : Nat)
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p1 =>
       .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p1.fst, .var h.cur_vars, ())) fun p2 =>
       .jnz (.var p2.fst)
         (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p3 =>
          .let_ (Op.mk (.mul i64) (.var p3.fst, .imm 4#64, ())) fun p4 =>
          .let_ (Op.mk (.add i64) (.var h.level, .var p4.fst, ())) fun p5 =>
          .load i32 (.var p5.fst) fun ld =>
          .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p6 =>
          .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var p6.fst, .var target_lvl, ())) fun p7 =>
          .jnz (.var p7.fst)
            (.let_ (Op.mk (.mul i64) (.var q, .imm 4#64, ())) fun p8 =>
             .let_ (Op.mk (.add i64) (.var h.trail, .var p8.fst, ())) fun p9 =>
             .store (t := i32) (.var lit) (.var p9.fst)
               (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p10 =>
                .let_ (Op.mk (.mul i64) (.var p10.fst, .imm 4#64, ())) fun p11 =>
                .let_ (Op.mk (.add i64) (.var h.trail_pos, .var p11.fst, ())) fun p12 =>
                .let_ (Op.mk (.trunc 64 32) (.var q, ())) fun p13 =>
                .store (t := i32) (.var p13.fst) (.var p12.fst)
                  (.let_ (Op.mk (.add i64) (.var q, .imm 1#64, ())) kKeep)))
            eElse)
         eElse) m := by
  intro v
  have hv_nat : v.toNat = lit.toNat / 2 := Common.bv32_shr1_toNat lit
  have hv_z : (v.setWidth 64).toNat = lit.toNat / 2 :=
    (Common.bv32_setWidth64_toNat v).trans hv_nat
  refine head_wp_zext rfl (by decide) <| bt_jnz_ult rfl rfl (fun hv_raw => ?_)
    (fun hge => hElse fun hlt => absurd hlt (Nat.not_lt.mpr (hv_z ▸ hge)))
  have hv_lt : lit.toNat / 2 < h.cur_vars.toNat := hv_z ▸ hv_raw
  have hv_lvl : lit.toNat / 2 < lvl.length := Nat.lt_of_lt_of_le hv_lt hlvl
  have hv_tpos : lit.toNat / 2 < tpos.length := Nat.lt_of_lt_of_le hv_lt htpos
  refine bt_ld_ar32_u32 hv_nat hv_lvl (bt_focus_a2 hm) <| head_wp_zext rfl (by decide) <|
    bt_jnz_ule rfl rfl (fun hle_raw => ?_) (fun hgt_raw => hElse fun _ => by
      rw [list_getD_eq_getElem hv_lvl]; exact Common.bv32_setWidth64_toNat _ ▸ hgt_raw)
  have hle : (lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
    rw [list_getD_eq_getElem hv_lvl]; exact Common.bv32_setWidth64_toNat _ ▸ hle_raw
  refine bt_st_ar32_u64 rfl rfl hq_trl (bt_focus_a1 hm) fun m1 hm1 =>
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i32) (by decide) (bt_addr32_u32 h.trail_pos v hv_nat) hv_tpos
      (bt_focus_a3 (bt_unfocus_a1 hm1)) fun m2 hm2 =>
    head_wp_add rfl rfl <| hKeep hv_lt hle m2 (bt_unfocus_a3 hm2)

private theorem bt_unassign_branch_wp {p0 uadd : BitVec 64} {h1 h : FullHdr} {lit : BitVec 32}
    {vals : List (BitVec 8)} {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop}
    {flBodies : Tup Cont [[i64]] → Blocks Val Cont [] [[i64]]} {eOob : Expr Val Cont []}
    (hvals : 2 * h.cur_vars.toNat ≤ vals.length) (hlvl : h.cur_vars.toNat ≤ lvl.length)
    (hrsns : h.cur_vars.toNat ≤ rsns.length) (hfl : h.cur_vars.toNat ≤ fl.length)
    (hm : BtMem p0 h1 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R m)
    (hUnass : lit.toNat / 2 < h.cur_vars.toNat →
      ∀ (Jfl : Cont [i64]) (uadd' : BitVec 64) (m' : Mem 64),
        BtMem p0 h1 h ((vals.set lit.toNat 0#8).set (lit.toNat ^^^ 1) 0#8) fl
          (lvl.set (lit.toNat / 2) 0#32) (rsns.set (lit.toNat / 2) 0xFFFFFFFF#32)
          trl tpos qs ftrl hp ps sc R m' →
        wp Γ Q X (Blocks.get (flBodies (Jfl, ())) .here (uadd', ())) m')
    (hOob : h.cur_vars.toNat ≤ lit.toNat / 2 → wp Γ Q X eOob m) :
    let v := lit >>> (1 : Nat)
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p1 =>
       .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p1.fst, .var h.cur_vars, ())) fun p2 =>
       .jnz (.var p2.fst)
         (.let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p3 =>
          .let_ (Op.mk (.add i64) (.var h.values, .var p3.fst, ())) fun p4 =>
          .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p5 =>
          .store (t := i8) (.var p5.fst) (.var p4.fst)
            (.let_ (Op.mk (.xor i32) (.var lit, .imm 1#32, ())) fun p6 =>
             .let_ (Op.mk (.zext 32 64) (.var p6.fst, ())) fun p7 =>
             .let_ (Op.mk (.add i64) (.var h.values, .var p7.fst, ())) fun p8 =>
             .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p9 =>
             .store (t := i8) (.var p9.fst) (.var p8.fst)
               (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p10 =>
                .let_ (Op.mk (.mul i64) (.var p10.fst, .imm 4#64, ())) fun p11 =>
                .let_ (Op.mk (.add i64) (.var h.level, .var p11.fst, ())) fun p12 =>
                .store (t := i32) (.imm 0#32) (.var p12.fst)
                  (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p13 =>
                   .let_ (Op.mk (.mul i64) (.var p13.fst, .imm 4#64, ())) fun p14 =>
                   .let_ (Op.mk (.add i64) (.var h.reason, .var p14.fst, ())) fun p15 =>
                   .store (t := i32) (.imm 4294967295#32) (.var p15.fst)
                     (.group (sig := [[i64]]) flBodies fun Js_fl =>
                      .let_ (Op.mk (.zext 32 64) (.var v, ())) fun p16 =>
                      .let_ (Op.mk (.mul i64) (.var p16.fst, .imm 4#64, ())) fun p17 =>
                      .let_ (Op.mk (.add i64) (.var h.flags, .var p17.fst, ())) fun p18 =>
                      .load i32 (.var p18.fst) fun ld =>
                      .let_ (Op.mk (.and i32) (.var ld, .imm 1#32, ())) fun p19 =>
                      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p19.fst, .imm 0#32, ()))
                        fun p20 =>
                      .jnz (.var p20.fst)
                        (.let_ (Op.mk (.add i64) (.var uadd, .imm 1#64, ())) fun p21 =>
                         .jump Js_fl.fst (.var p21.fst, ()))
                        (.jump Js_fl.fst (.var uadd, ())))))))
         eOob) m := by
  intro v
  have hv_nat : v.toNat = lit.toNat / 2 := Common.bv32_shr1_toNat lit
  have hv_z : (v.setWidth 64).toNat = lit.toNat / 2 :=
    (Common.bv32_setWidth64_toNat v).trans hv_nat
  refine head_wp_zext rfl (by decide) <| bt_jnz_ult rfl rfl (fun hv_raw => ?_)
    (fun hge => hOob (hv_z ▸ hge))
  have hv_lt : lit.toNat / 2 < h.cur_vars.toNat := hv_z ▸ hv_raw
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := bt_lt_two_mul_of_div2 hv_lt
  have hlit_v : lit.toNat < vals.length := Nat.lt_of_lt_of_le hlit_lt hvals
  have hxor_v : (lit ^^^ 1#32).toNat < (vals.set lit.toNat 0#8).length := by
    rw [List.length_set, Common.bv32_xor1_toNat]
    exact Nat.lt_of_lt_of_le (Common.nat_xor1_lt hlit_lt) hvals
  have hv_lvl : lit.toNat / 2 < lvl.length := Nat.lt_of_lt_of_le hv_lt hlvl
  have hv_rsns : lit.toNat / 2 < rsns.length := Nat.lt_of_lt_of_le hv_lt hrsns
  have hv_fl : lit.toNat / 2 < fl.length := Nat.lt_of_lt_of_le hv_lt hfl
  refine bt_st_ar8_u32_0 hlit_v (bt_focus_b1 hm) fun m1 hm1 =>
    head_wp_xor (va := lit) (vb := 1#32) rfl rfl <| bt_st_ar8_u32_0 hxor_v hm1 fun m2 hm2 =>
    bt_st_ar32_u32 hv_nat rfl hv_lvl (bt_focus_a2 (bt_unfocus_b1 hm2)) fun m3 hm3 =>
    bt_st_ar32_u32 hv_nat rfl hv_rsns (bt_focus_b2 (bt_unfocus_a2 hm3)) fun m4 hm4 => ?_
  have hm4' : BtMem p0 h1 h ((vals.set lit.toNat 0#8).set (lit.toNat ^^^ 1) 0#8) fl
      (lvl.set (lit.toNat / 2) 0#32) (rsns.set (lit.toNat / 2) 0xFFFFFFFF#32)
      trl tpos qs ftrl hp ps sc R m4 := by
    have h4 := bt_unfocus_b2 hm4
    rwa [Common.bv32_xor1_toNat] at h4
  exact wp_join_state1 (α := BitVec 64) id (fun _ m' => m' = m4)
    (fun Jfl ua _ hmeq => hmeq ▸ hUnass hv_lt Jfl ua m4 hm4')
    (fun _ hJfl =>
      bt_ld_ar32_u32 hv_nat hv_fl (bt_focus_b3 hm4') <| head_wp_and rfl rfl <|
      bt_jnz_ne rfl rfl
        (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJfl (uadd + 1#64) m4 rfl))
        (fun _ => head_wp_jump rfl rfl (hJfl uadd m4 rfl)))

private theorem bt_qs_update_wp {p0 qss qsi : BitVec 64} {h : FullHdr} {v : BitVec 32}
    {vals : List (BitVec 8)} {fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop}
    {bodies : Tup Cont [[i64, i64]] → Blocks Val Cont [] [[i64, i64]]}
    {vn : Nat} (hvn : v.toNat = vn) (hqs : vn < qs.length)
    (hm : BtMem p0 h h vals fl lvl rsns trl tpos qs ftrl hp ps sc R m)
    (hk : ∀ (Jqs : Cont [i64, i64]) (qss' qsi' : BitVec 64),
      wp Γ Q X (Blocks.get (bodies (Jqs, ())) .here (qss', qsi', ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4#64, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (.var h.q_stamp, .var p2.fst, ())) fun p3 =>
       .load i32 (.var p3.fst) fun ld =>
       .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun sv =>
       .group (sig := [[i64, i64]]) bodies fun Js_qs =>
         .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var sv.fst, .var qss, ())) fun c =>
         .jnz (.var c.fst)
           (.let_ (Op.mk (.zext 32 64) (.var v, ())) fun p4 =>
            .jump Js_qs.fst (.var sv.fst, .var p4.fst, ()))
           (.jump Js_qs.fst (.var qss, .var qsi, ()))) m :=
  bt_ld_ar32_u32 hvn hqs (bt_focus_c1 hm) <| head_wp_zext rfl (by decide) <|
    wp_join_state (α := BitVec 64 × BitVec 64) (fun s => (s.1, s.2, ())) (fun _ m' => m' = m)
      (fun Jqs s _ hmeq => hmeq ▸ hk Jqs s.1 s.2)
      (fun _ hJqs => bt_jnz_ugt rfl rfl
        (fun _ => head_wp_zext rfl (by decide) <|
          head_wp_jump rfl rfl (hJqs ((qs[vn]'hqs).setWidth 64, v.setWidth 64) m rfl))
        (fun _ => head_wp_jump rfl rfl (hJqs (qss, qsi) m rfl)))

end HeadKit

/-! ## 2. Loop State Abbreviations, Invariants & Main WP Soundness Proof -/

private abbrev BtArrs :=
  List (BitVec 8) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)

private abbrev BtOutSt :=
  (BitVec 64 × BitVec 64 × BitVec 64) × (BitVec 64 × BitVec 64 × BitVec 64) ×
    BtArrs × List (BitVec 32) × List (BitVec 32)

private abbrev BtStabSt :=
  (BitVec 64 × BitVec 64 × BitVec 64) × BitVec 64 × BtArrs × List (BitVec 32) × List (BitVec 32)

private abbrev BtFocSt :=
  (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) × BtArrs

private def BtOutInv (p0 target_lvl q0 : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (R : Mem 64 → Prop)
    (q p hl qsi qss : BitVec 64) (vals' : List (BitVec 8))
    (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) (m : Mem 64) : Prop :=
  p.toNat = h.trail_end.toNat ∧
  BtRawLoopInv h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl
    (h.set_heap_len hl) p q qsi qss vals' lvl' rsns' trl' tpos' hp' ps' ∧
  BtMem p0 (((h.set_heap_len hl).set_q_search_idx qsi).set_q_search_stamp qss) h
    vals' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc R m

private def BtStabInv (p0 target_lvl q0 : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (R : Mem 64 → Prop)
    (q p hl : BitVec 64) (vals' : List (BitVec 8))
    (lvl' rsns' trl' tpos' hp' ps' : List (BitVec 32)) (m : Mem 64) : Prop :=
  BtRawLoopInv h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl
    (h.set_heap_len hl) p q h.q_search_idx h.q_search_stamp vals' lvl' rsns' trl' tpos' hp' ps' ∧
  BtMem p0 (h.set_heap_len hl) h vals' fl lvl' rsns' trl' tpos' qs ftrl hp' ps' sc R m

private def BtFocInv (p0 target_lvl q0 : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl lvl rsns trl tpos qs ftrl hp ps : List (BitVec 32))
    (sc : List (BitVec 64)) (R : Mem 64 → Prop)
    (q p qss qsi : BitVec 64) (vals' : List (BitVec 8))
    (lvl' rsns' trl' tpos' : List (BitVec 32)) (m : Mem 64) : Prop :=
  BtRawLoopInv h vals lvl rsns trl tpos ftrl hp ps q0.toNat target_lvl
    h p q qsi qss vals' lvl' rsns' trl' tpos' hp ps ∧
  BtMem p0 h h vals' fl lvl' rsns' trl' tpos' qs ftrl hp ps sc R m

/-- WP soundness proof for `kissat_backtrack_without_updating_phases`. -/
public theorem kissat_backtrack_without_updating_phases_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, backtrackWithoutUpdatingPhasesSpec a m Q X →
      Func.wp Γ kissat_backtrack_without_updating_phases_body a m Q X := by
  rintro ⟨p0, target_lvl, ⟨⟩⟩ m Q X
    ⟨h, vals, fl, lvl, rsns, trl, tpos, qs, ftrl, hp, ps, sc, R, hok, hm, hPost⟩
  dsimp only [Func.wp, kissat_backtrack_without_updating_phases_body]
  have hm0 := btMem_of_raw rfl hm
  refine bt_prologue_wp (fun hlt => (hok.target_lvl_lt hlt).2) hm0
    (fun hle => by rw [ite_eq_left hle] at hPost; exact hPost) fun hlt_cl _ q0 hq0_nat => ?_
  rw [ite_eq_right (Nat.not_le_of_lt hlt_cl)] at hPost
  rw [Blocks.get_here]
  have hinv0 := btRaw_inv_base hok hq0_nat hlt_cl
  refine wp_join_state (α := BtOutSt) (fun s => (s.1.1, s.1.2.1, s.1.2.2, ()))
    (fun s mo => BtOutInv p0 target_lvl q0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R
      s.1.1 s.1.2.1 s.2.1.1 s.2.1.2.1 s.2.1.2.2 s.2.2.1.1 s.2.2.1.2.1 s.2.2.1.2.2.1
      s.2.2.1.2.2.2.1 s.2.2.1.2.2.2.2 s.2.2.2.1 s.2.2.2.2 mo) ?_ ?_
  · rintro _ ⟨⟨qf, pf, uaf⟩, ⟨hlf, qsif, qssf⟩, ⟨vsf, lvf, rsf, trf, tpf⟩, hpf, psf⟩ mo
      ⟨hp_eq, hinv_o, hmo⟩
    dsimp only [Blocks.get]
    refine bt_post_wp hmo fun prop' m' hprop' hm_fin =>
      hPost hlf (h.unassigned + uaf) qsif qssf qf prop' vsf lvf rsf trf tpf hpf psf m'
        (btRaw_inv_finish hok hlt_cl hq0_nat.symm hinv_o hp_eq hprop')
        (btMem_to_raw (FullHdr.cfg_backtrackRawHdrSet h _ _ _ _ _ _ _) hm_fin)
  · intro _ hJout
    refine bt_ld_hdr (by decide) (FullHdr.slice_stable h) hm0 <|
      bt_jnz_ne rfl rfl (fun hstab_ne => ?_) (fun hstab0 => ?_)
    · refine bt_ld_stable_hdrs hm0 <|
        wp_while_state (α := BtStabSt) (fun s => (s.1.1, s.1.2.1, s.1.2.2, ()))
          (fun s => h.trail_end.toNat - s.1.2.1.toNat)
          (fun s mw => BtStabInv p0 target_lvl q0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R
            s.1.1 s.1.2.1 s.2.1 s.2.2.1.1 s.2.2.1.2.1 s.2.2.1.2.2.1 s.2.2.1.2.2.2.1
            s.2.2.1.2.2.2.2 s.2.2.2.1 s.2.2.2.2 mw) ?_ ?_
      · intro _ hJw
        exact head_wp_jump rfl rfl <|
          hJw ((q0, q0, 0#64), h.heap_len, (vals, lvl, rsns, trl, tpos), hp, ps) m
            ⟨by rw [bt_hdr_self_hl]; exact hinv0, by rw [bt_hdr_self_hl]; exact hm0⟩
      · rintro _ ⟨⟨q1, p1, ua1⟩, hl1, ⟨vs1, lv1, rs1, tr1, tp1⟩, hp1, ps1⟩ mw1 ⟨hinv1, hmw1⟩ hstep
        dsimp only [Blocks.get]
        have hst_vals : 2 * h.cur_vars.toNat ≤ vs1.length := hinv1.vals_len.symm ▸ hok.vals_len
        have hst_lvl : h.cur_vars.toNat ≤ lv1.length := hinv1.lvl_len.symm ▸ hok.lvl_len
        have hst_rsns : h.cur_vars.toNat ≤ rs1.length := hinv1.rsns_len.symm ▸ hok.rsns_len
        have hst_trl : h.cur_vars.toNat ≤ tr1.length := hinv1.trl_len.symm ▸ hok.trl_len
        have hst_tpos : h.cur_vars.toNat ≤ tp1.length := hinv1.tpos_len.symm ▸ hok.tpos_len
        have hst_hp : h.cur_vars.toNat ≤ hp1.length := hinv1.hp_len.symm ▸ hok.hp_len
        have hst_ps : h.cur_vars.toNat ≤ ps1.length := hinv1.ps_len.symm ▸ hok.ps_len
        refine bt_jnz_ult rfl rfl (fun hp_lt => ?_) (fun hge => head_wp_jump rfl rfl <|
          hJout ((q1, p1, ua1), (hl1, h.q_search_idx, h.q_search_stamp),
            (vs1, lv1, rs1, tr1, tp1), hp1, ps1) mw1
            ⟨Nat.le_antisymm hinv1.p_le hge, hinv1, by rw [bt_hdr_self_qsi_qss]; exact hmw1⟩)
        have hp_trl : p1.toNat < tr1.length :=
          Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hok.trail_end_le hst_trl)
        have hq_trl : q1.toNat < tr1.length := Nat.lt_of_le_of_lt hinv1.qp hp_trl
        have hdec : h.trail_end.toNat - (p1 + 1#64).toNat < h.trail_end.toNat - p1.toNat :=
          Common.bv64_add1_toNat_lt hp_lt ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self p1.toNat)
        refine bt_ld_lit_v_wp hp_trl (bt_focus_a1 hmw1) ?_
        let lit := tr1[p1.toNat]'hp_trl
        have hlit_getD : tr1[p1.toNat]?.getD 0#32 = lit := list_getD_eq_getElem hp_trl
        refine wp_join_state (α := BtStabSt) (fun s => (s.1.1, s.1.2.2, ()))
          (fun s m_lp => s.1.2.1 = p1 + 1#64 ∧
            BtStabInv p0 target_lvl q0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R
              s.1.1 s.1.2.1 s.2.1 s.2.2.1.1 s.2.2.1.2.1 s.2.2.1.2.2.1 s.2.2.1.2.2.2.1
              s.2.2.1.2.2.2.2 s.2.2.2.1 s.2.2.2.2 m_lp) ?_ ?_
        · intro _ st2 m_lp ⟨hp2, hinv2⟩
          dsimp only [Blocks.get]
          exact head_wp_add rfl rfl <| head_wp_jump rfl (by rw [hp2]; rfl) <|
            hstep st2 m_lp (hp2.symm ▸ hdec) hinv2
        · intro _ hJs
          refine wp_join0 (fun m_el => mw1 = m_el ∧
            (lit.toNat / 2 < h.cur_vars.toNat →
              target_lvl.toNat < (lv1[lit.toNat / 2]?.getD 0#32).toNat)) ?_ ?_
          · intro _ _ ⟨rfl, hnotkeep⟩
            dsimp only [Blocks.get]
            refine wp_join_state (α := BtStabSt) (fun s => (s.1.2.2, ()))
              (fun s m_u => s.1.1 = q1 ∧ s.1.2.1 = p1 + 1#64 ∧
                BtStabInv p0 target_lvl q0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R
                  s.1.1 s.1.2.1 s.2.1 s.2.2.1.1 s.2.2.1.2.1 s.2.2.1.2.2.1 s.2.2.1.2.2.2.1
                  s.2.2.1.2.2.2.2 s.2.2.2.1 s.2.2.2.2 m_u) ?_ ?_
            · intro _ st2 m_u ⟨hq2, hp2, hinv2⟩
              exact head_wp_jump rfl (by rw [hq2]; rfl) (hJs st2 m_u ⟨hp2, hinv2⟩)
            · intro _ hJua
              refine bt_unassign_branch_wp hst_vals hst_lvl hst_rsns hok.fl_len hmw1
                (fun hv_lt _ uadd' m_fl hm_fl => ?_)
                (fun hoob => head_wp_jump rfl rfl <|
                  hJua ((q1, p1 + 1#64, ua1), hl1, (vs1, lv1, rs1, tr1, tp1), hp1, ps1) mw1
                    ⟨rfl, rfl, btRaw_inv_oob hok hinv1 hp_lt (hlit_getD.symm ▸ hoob), hmw1⟩)
              dsimp only [Blocks.get]
              have hgt_lvl := hnotkeep hv_lt
              let vs' := (vs1.set lit.toNat 0#8).set (lit.toNat ^^^ 1) 0#8
              let lv' := lv1.set (lit.toNat / 2) 0#32
              let rs' := rs1.set (lit.toNat / 2) 0xFFFFFFFF#32
              have hm_hp : (HeapMem p0 (h.set_heap_len hl1) hp1 ps1 sc ⋆
                  (btRawFixedHeap (h.set_heap_len hl1) vs' fl lv' rs' tr1 tp1 qs ftrl ⋆ R))
                  m_fl := by
                rw [← btRawMem_eq_heap]
                exact btMem_to_raw (FullHdr.cfg_set_heap_len h hl1) hm_fl
              refine head_wp_call rfl (hPush (p0, lit >>> (1 : Nat), ()) m_fl _ X
                ⟨h.set_heap_len hl1, hp1, ps1, sc, _,
                  ⟨Nat.lt_of_le_of_lt hok.cur_vars_le (Nat.lt_trans hok.max_vars_lt (by decide)),
                    hst_hp, hst_ps, hok.sc_len⟩, hm_hp, fun hl' hp2 ps2 m' lhp2 lps2 hm' => ?_⟩)
              have hm'' : BtMem p0 (h.set_heap_len hl') h vs' fl lv' rs' tr1 tp1 qs ftrl
                  hp2 ps2 sc R m' := by
                rw [← btRawFixedHeap_congr (FullHdr.cfg_set_heap_len (h.set_heap_len hl1) hl'),
                  ← btRawMem_eq_heap, FullHdr.set_heap_len_idem] at hm'
                exact btMem_of_raw (FullHdr.cfg_set_heap_len h hl') hm'
              have hinv_u := btRaw_inv_unassign hok hinv1 hp_lt (hlit_getD.symm ▸ hv_lt)
                (hlit_getD.symm ▸ hgt_lvl) ⟨hl', rfl⟩ (fun _ => hinv1.stable_unch hstab_ne)
                (fun hb => absurd hb hstab_ne) lhp2 lps2
              rw [hlit_getD] at hinv_u
              exact head_wp_jump rfl rfl <|
                hJua ((q1, p1 + 1#64, uadd'), hl', (vs', lv', rs', tr1, tp1), hp2, ps2) m'
                  ⟨rfl, rfl, hinv_u, hm''⟩
          · intro _ hJs2
            refine bt_keep_branch_wp hst_lvl hst_tpos hq_trl hmw1
              (fun hv_lt hle m' hm' => ?_)
              (fun hnotkeep => head_wp_jump rfl rfl (hJs2 mw1 ⟨rfl, hnotkeep⟩))
            have hinv_k := btRaw_inv_keep hok hinv1 hp_lt
              (hlit_getD.symm ▸ hv_lt) (hlit_getD.symm ▸ hle)
            rw [hlit_getD] at hinv_k
            exact head_wp_jump rfl rfl <|
              hJs ((q1 + 1#64, p1 + 1#64, ua1), hl1,
                (vs1, lv1, rs1, tr1.set q1.toNat lit, tp1.set (lit.toNat / 2) (q1.setWidth 32)),
                hp1, ps1) m' ⟨rfl, hinv_k, hm'⟩
    · refine bt_ld_focused_hdrs hm0 <|
        wp_while_state (α := BtFocSt)
          (fun s => (s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2, ()))
          (fun s => h.trail_end.toNat - s.1.2.1.toNat)
          (fun s mw => BtFocInv p0 target_lvl q0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R
            s.1.1 s.1.2.1 s.1.2.2.2.1 s.1.2.2.2.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
            s.2.2.2.2.2 mw) ?_ ?_
      · intro _ hJw
        exact head_wp_jump rfl rfl <|
          hJw ((q0, q0, 0#64, h.q_search_stamp, h.q_search_idx), (vals, lvl, rsns, trl, tpos))
            m ⟨hinv0, hm0⟩
      · rintro _ ⟨⟨q1, p1, ua1, qss1, qsi1⟩, ⟨vs1, lv1, rs1, tr1, tp1⟩⟩ mw1 ⟨hinv1, hmw1⟩ hstep
        dsimp only [Blocks.get]
        have hst_vals : 2 * h.cur_vars.toNat ≤ vs1.length := hinv1.vals_len.symm ▸ hok.vals_len
        have hst_lvl : h.cur_vars.toNat ≤ lv1.length := hinv1.lvl_len.symm ▸ hok.lvl_len
        have hst_rsns : h.cur_vars.toNat ≤ rs1.length := hinv1.rsns_len.symm ▸ hok.rsns_len
        have hst_trl : h.cur_vars.toNat ≤ tr1.length := hinv1.trl_len.symm ▸ hok.trl_len
        have hst_tpos : h.cur_vars.toNat ≤ tp1.length := hinv1.tpos_len.symm ▸ hok.tpos_len
        refine bt_jnz_ult rfl rfl (fun hp_lt => ?_) (fun hge =>
          bt_st_hdr (by decide) (FullHdr.slice_q_search_idx h)
            (FullHdr.set_q_search_idx_toBytes h qsi1) hmw1 fun m1 hm1 =>
          bt_st_hdr (by decide) (FullHdr.slice_q_search_stamp (h.set_q_search_idx _))
            (FullHdr.set_q_search_stamp_toBytes _ qss1) hm1 fun m2 hm2 =>
          head_wp_jump rfl rfl <|
          hJout ((q1, p1, ua1), (h.heap_len, qsi1, qss1), (vs1, lv1, rs1, tr1, tp1), hp, ps) m2
            ⟨Nat.le_antisymm hinv1.p_le hge, by rw [bt_hdr_self_hl]; exact hinv1,
              by rw [bt_hdr_self_hl]; exact hm2⟩)
        have hp_trl : p1.toNat < tr1.length :=
          Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hok.trail_end_le hst_trl)
        have hq_trl : q1.toNat < tr1.length := Nat.lt_of_le_of_lt hinv1.qp hp_trl
        have hdec : h.trail_end.toNat - (p1 + 1#64).toNat < h.trail_end.toNat - p1.toNat :=
          Common.bv64_add1_toNat_lt hp_lt ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_succ_self p1.toNat)
        refine bt_ld_lit_v_wp hp_trl (bt_focus_a1 hmw1) ?_
        let lit := tr1[p1.toNat]'hp_trl
        have hlit_getD : tr1[p1.toNat]?.getD 0#32 = lit := list_getD_eq_getElem hp_trl
        refine wp_join_state (α := BtFocSt)
          (fun s => (s.1.1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2, ()))
          (fun s m_lp => s.1.2.1 = p1 + 1#64 ∧
            BtFocInv p0 target_lvl q0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R
              s.1.1 s.1.2.1 s.1.2.2.2.1 s.1.2.2.2.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
              s.2.2.2.2.2 m_lp) ?_ ?_
        · intro _ st2 m_lp ⟨hp2, hinv2⟩
          dsimp only [Blocks.get]
          exact head_wp_add rfl rfl <| head_wp_jump rfl (by rw [hp2]; rfl) <|
            hstep st2 m_lp (hp2.symm ▸ hdec) hinv2
        · intro _ hJs
          refine wp_join0 (fun m_el => mw1 = m_el ∧
            (lit.toNat / 2 < h.cur_vars.toNat →
              target_lvl.toNat < (lv1[lit.toNat / 2]?.getD 0#32).toNat)) ?_ ?_
          · intro _ _ ⟨rfl, hnotkeep⟩
            dsimp only [Blocks.get]
            refine wp_join_state (α := BtFocSt)
              (fun s => (s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2, ()))
              (fun s m_u => s.1.1 = q1 ∧ s.1.2.1 = p1 + 1#64 ∧
                BtFocInv p0 target_lvl q0 h vals fl lvl rsns trl tpos qs ftrl hp ps sc R
                  s.1.1 s.1.2.1 s.1.2.2.2.1 s.1.2.2.2.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
                  s.2.2.2.2.2 m_u) ?_ ?_
            · intro _ st2 m_u ⟨hq2, hp2, hinv2⟩
              exact head_wp_jump rfl (by rw [hq2]; rfl) (hJs st2 m_u ⟨hp2, hinv2⟩)
            · intro _ hJua
              refine bt_unassign_branch_wp hst_vals hst_lvl hst_rsns hok.fl_len hmw1
                (fun hv_lt _ uadd' m_fl hm_fl => ?_)
                (fun hoob => head_wp_jump rfl rfl <|
                  hJua ((q1, p1 + 1#64, ua1, qss1, qsi1), (vs1, lv1, rs1, tr1, tp1)) mw1
                    ⟨rfl, rfl, btRaw_inv_oob hok hinv1 hp_lt (hlit_getD.symm ▸ hoob), hmw1⟩)
              dsimp only [Blocks.get]
              have hgt_lvl := hnotkeep hv_lt
              refine bt_qs_update_wp (Common.bv32_shr1_toNat lit)
                (Nat.lt_of_lt_of_le hv_lt hok.qs_len) hm_fl fun _ qss2 qsi2 => ?_
              dsimp only [Blocks.get]
              have hinv_u := btRaw_inv_unassign (hcur1 := h) (q_idx' := qsi2) (q_stamp' := qss2)
                hok hinv1 hp_lt (hlit_getD.symm ▸ hv_lt) (hlit_getD.symm ▸ hgt_lvl)
                ⟨h.heap_len, (bt_hdr_self_hl h).symm⟩ (fun hne => absurd hstab0 hne)
                (fun _ => rfl) rfl rfl
              rw [hlit_getD] at hinv_u
              exact head_wp_jump rfl rfl <|
                hJua ((q1, p1 + 1#64, uadd', qss2, qsi2),
                  (((vs1.set lit.toNat 0#8).set (lit.toNat ^^^ 1) 0#8),
                   lv1.set (lit.toNat / 2) 0#32, rs1.set (lit.toNat / 2) 0xFFFFFFFF#32, tr1, tp1))
                  m_fl ⟨rfl, rfl, hinv_u, hm_fl⟩
          · intro _ hJs2
            refine bt_keep_branch_wp hst_lvl hst_tpos hq_trl hmw1
              (fun hv_lt hle m' hm' => ?_)
              (fun hnotkeep => head_wp_jump rfl rfl (hJs2 mw1 ⟨rfl, hnotkeep⟩))
            have hinv_k := btRaw_inv_keep hok hinv1 hp_lt
              (hlit_getD.symm ▸ hv_lt) (hlit_getD.symm ▸ hle)
            rw [hlit_getD] at hinv_k
            exact head_wp_jump rfl rfl <|
              hJs ((q1 + 1#64, p1 + 1#64, ua1, qss1, qsi1),
                (vs1, lv1, rs1, tr1.set q1.toNat lit, tp1.set (lit.toNat / 2) (q1.setWidth 32)))
                m' ⟨rfl, hinv_k, hm'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
