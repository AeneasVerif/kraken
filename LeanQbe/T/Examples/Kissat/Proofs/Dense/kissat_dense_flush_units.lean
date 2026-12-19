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
import LeanQbe.T.Examples.Kissat.Proofs.Dense.DenseUnitsHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_dense_flush_units` (`Proofs.Dense.kissat_dense_flush_units`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Src.Dense

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem dfu_zext64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem dfu_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem dfu_add1_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  dfu_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)

private theorem dfu_shl1_lt63 {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]

private theorem dfu_mul4_eq (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])

private theorem dfu_sub_lt_sub {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab

private theorem dfu_2u1_lt {u cv mv : Nat} (hu : u < 2 * cv) (hcv : cv ≤ mv) :
    2 * u + 1 < 4 * mv := by
  have h1 : 2 * (u + 1) ≤ 2 * (2 * mv) :=
    Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.succ_le_of_lt hu) (Nat.mul_le_mul_left 2 hcv))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * u + 1)) h1

private theorem dfu_shl1_u32 (u : BitVec 32) :
    ((u.setWidth 64) <<< (1 : Nat)).toNat = 2 * u.toNat := by
  rw [dfu_shl1_lt63 (dfu_zext64 u ▸ Nat.lt_trans u.isLt (by decide)), dfu_zext64]

private theorem dfu_shl1_u32_add1 (u : BitVec 32) :
    ((u.setWidth 64 <<< (1 : Nat)) + 1#64).toNat = 2 * u.toNat + 1 := by
  rw [dfu_add64 (by
    rw [dfu_shl1_u32]
    exact Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left u.isLt (by decide)) 1)
      (by decide)), dfu_shl1_u32]
  rfl

private theorem dfu_arrLensOk_set {hL : FullHdr} {as : List ArrayFieldTag} {vsL : ArrVals}
    {tag : ArrayFieldTag} {xs : List (Val tag.elemTy)}
    (hlen : ArrLensOk hL as vsL) (hxs : xs.length = expectedArrLen hL tag) :
    ArrLensOk hL as (vsL.set tag xs) := fun a ha => by
  by_cases heq : a = tag
  · subst heq; rw [ArrVals.get_set_self]; exact hxs
  · rw [ArrVals.get_set_ne vsL heq]; exact hlen a ha

private def DfuMemR (hp : BitVec 64) (h hL : FullHdr) (vsL : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ (array (t := i32) h.trail vsL.trail ⋆
    (array (t := i32) h.watch_vec vsL.watch_vec ⋆
      (array (t := i32) h.watch_stk vsL.watch_stk ⋆
        (array (t := i32) h.arena vsL.arena ⋆
          (array (t := i32) h.flags vsL.flags ⋆
            (array (t := i8) h.values vsL.values ⋆ (ArrSet h DfuRest vsL ⋆ R)))))))

private theorem dfuMem_toR {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) m) :
    DfuMemR hp h hL vsL R m := by simpa only [DfuMemR, sep_assoc] using hm

private theorem dfuMem_toL {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : DfuMemR hp h hL vsL R m) :
    (Eq (hL.At hp) ⋆ array (t := i32) h.trail vsL.trail ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ array (t := i32) h.flags vsL.flags ⋆
      array (t := i8) h.values vsL.values ⋆ ArrSet h DfuRest vsL ⋆ R) m := by
  simpa only [DfuMemR, sep_assoc] using hm

private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h

private theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h

private theorem sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem sep_rot3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot2) h)

private theorem sep_unrot3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => sep_rot2) (sep_rot2 h)

private theorem sep_rot4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot3) h)

private theorem sep_unrot4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m :=
  sep_mono_r (fun _ => sep_unrot3) (sep_rot2 h)

private theorem sep_rot5 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) m :=
  sep_rot2 (sep_mono_r (fun _ => sep_rot4) h)

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem dfu_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem dfu_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem dfu_ld_ar {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {k : BitVec 32 → Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [dfu_mul4_eq, hn])
      hlt hm hk

private theorem dfu_st_ar {R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : Arg Val i32} {val : BitVec 32} {k : Expr Val Cont [.bool]} (hn : idx.toNat = n)
    (hv : v.val = val) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .store (t := i32) v (.var p.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    wp_store_array (t := i32) (by decide)
      (show base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) by rw [dfu_mul4_eq, hn])
      hlt hm (fun m' hm' => hk m' (hv ▸ hm'))

private theorem dfu_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem dfu_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem dfu_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem dfu_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

end HeadKit

/-! ## 1. Balanced Invariants & Pure Preservation Lemmas -/

private def DfuOuterInv (hp : BitVec 64) (h h1 : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs : ArrVals) (tr0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (ui : BitVec 64) (hL : FullHdr) (vsL : ArrVals) (ml : Mem 64) : Prop :=
  DfuMemR hp h hL vsL R ml ∧
  ((ui.toNat ≤ h1.trail_end.toNat ∧ DenseFlushFrame h hL vs vsL ∧ DenseHdrBounds hL) ∧
   (ArrLensOk hL denseUnitArrs vsL ∧ CoreWitnessInv F0 F_cur hL vsL ∧
    ArenaVarsNodup hL.arena_len.toNat vsL.arena)) ∧
  ((hL.trail_end = h1.trail_end ∧ hL.cur_level = 0#64 ∧ hL.wlen = h1.wlen) ∧
   (hL.dense_mode ≠ 0#64 ∧ vsL.trail = tr0))

private def DfuCompactDone (hp : BitVec 64) (h h0 : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs vs0 : ArrVals) (R : Mem 64 → Prop)
    (unit32 : BitVec 32) (off64 end64 q : BitVec 64) (h1 : FullHdr) (vs1 : ArrVals)
    (m1 : Mem 64) : Prop :=
  DfuMemR hp h h1 vs1 R m1 ∧
  ((off64.toNat ≤ q.toNat ∧ q.toNat ≤ end64.toNat) ∧
   (DenseFlushFrame h h1 vs vs1 ∧ DenseHdrBounds h1 ∧ ArrLensOk h1 denseUnitArrs vs1)) ∧
  ((CoreWitnessInv F0 F_cur h1 (vs1.set .watch_stk vs0.watch_stk) ∧
    ArenaVarsNodup h1.arena_len.toNat vs1.arena) ∧
   (h1.trail_end = h0.trail_end ∧ h1.cur_level = 0#64 ∧ h1.wlen = h0.wlen ∧
    vs1.trail = vs0.trail ∧ vs1.watch_vec = vs0.watch_vec)) ∧
  (BinOnlyWatchSliceOk F_cur h1.cur_vars.toNat vs1.watch_stk unit32.toNat
      off64.toNat (q.toNat - off64.toNat) ∧
   (∀ i, (i < off64.toNat ∨ end64.toNat ≤ i) → vs1.watch_stk[i]? = vs0.watch_stk[i]?) ∧
   arenaClauseRefs vs1.arena h1.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat)

private def DfuCompactInv (hp : BitVec 64) (h h0 : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs vs0 : ArrVals) (R : Mem 64 → Prop)
    (unit32 : BitVec 32) (off64 end64 p q : BitVec 64) (hL : FullHdr) (vsL : ArrVals)
    (ml : Mem 64) : Prop :=
  DfuCompactDone hp h h0 F0 F_cur vs vs0 R unit32 off64 end64 q hL vsL ml ∧
  q.toNat ≤ p.toNat ∧ p.toNat ≤ end64.toNat ∧
  DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
    unit32.toNat p.toNat (end64.toNat - p.toNat)

private def DfuOccJoin (hp : BitVec 64) (h h0 hL : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs vs0 vsL : ArrVals) (R : Mem 64 → Prop)
    (hJ : FullHdr) (vsJ : ArrVals) (mJ : Mem 64) : Prop :=
  DfuMemR hp h hJ vsJ R mJ ∧
  (DenseFlushFrame h hJ vs vsJ ∧ DenseHdrBounds hJ ∧ ArrLensOk hJ denseUnitArrs vsJ) ∧
  (CoreWitnessInv F0 F_cur hJ (vsJ.set .watch_stk vs0.watch_stk) ∧
    ArenaVarsNodup hJ.arena_len.toNat vsJ.arena) ∧
  (hJ.trail_end = h0.trail_end ∧ hJ.cur_level = 0#64 ∧ hJ.wlen = h0.wlen ∧
    vsJ.trail = vs0.trail ∧ vsJ.watch_vec = vs0.watch_vec ∧ vsJ.watch_stk = vsL.watch_stk ∧
    arenaClauseRefs vsJ.arena hJ.arena_len.toNat = arenaClauseRefs vsL.arena hL.arena_len.toNat)

private theorem dfu_occ_step_info {F_cur : List (List Nat)} {cv al p rem : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} {hp : p < wstk.length}
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hocc : ((wstk[p]'hp) &&& 0x80000000#32) = 0#32) :
    2 ≤ rem ∧ ∀ (hp1 : p + 1 < wstk.length),
      (wstk[p + 1]'hp1).toNat ∈ arenaClauseRefs ar al ∧
      DenseWatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2) := by
  obtain ⟨cr, h2, hp1_at, _, _, hcr_mem, hslice2⟩ :=
    denseSlice_step_occ hslice hpos (List.getElem?_eq_getElem hp) hocc
  refine ⟨h2, fun hp1 => ?_⟩
  have heq : wstk[p + 1]'hp1 = cr :=
    Option.some.inj ((List.getElem?_eq_getElem hp1).symm.trans hp1_at)
  exact ⟨heq ▸ hcr_mem, hslice2⟩

private theorem dfu_compact_bin_inv {hp : BitVec 64} {h h0 hL : FullHdr} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {vs vs0 vsL : ArrVals} {R : Mem 64 → Prop}
    {unit32 : BitVec 32} {off64 end64 p q : BitVec 64} {ml m1 : Mem 64}
    (hinv : DfuCompactInv hp h h0 F0 F_cur vs vs0 R unit32 off64 end64 p q hL vsL ml)
    (hp_lt : p.toNat < end64.toNat) (hp_stk : p.toNat < vsL.watch_stk.length)
    (hq_stk : q.toNat < vsL.watch_stk.length)
    (hbin_w0 : ((vsL.watch_stk[p.toNat]'hp_stk) &&& 0x80000000#32) ≠ 0#32)
    (hm1 : (array (t := i32) h.watch_stk
      (vsL.watch_stk.set q.toNat (vsL.watch_stk[p.toNat]'hp_stk)) ⋆
      (Eq (hL.At hp) ⋆ (array (t := i32) h.trail vsL.trail ⋆
        (array (t := i32) h.watch_vec vsL.watch_vec ⋆ (array (t := i32) h.arena vsL.arena ⋆
          (array (t := i32) h.flags vsL.flags ⋆ (array (t := i8) h.values vsL.values ⋆
            (ArrSet h DfuRest vsL ⋆ R)))))))) m1) :
    DfuCompactInv hp h h0 F0 F_cur vs vs0 R unit32 off64 end64 (p + 1#64) (q + 1#64) hL
      (vsL.set .watch_stk (vsL.watch_stk.set q.toNat (vsL.watch_stk[p.toNat]'hp_stk))) m1 := by
  rcases hinv with ⟨⟨_, ⟨⟨hq_ge, _⟩, hfrL, hbL, hlenL⟩, ⟨⟨hwL, hndL⟩, hteL, hl0L, hwlL_eq,
    htrL, hwvL⟩, hbinL, houtL, hrefsL⟩, hqp, _, hsliceL⟩
  let w0 := vsL.watch_stk[p.toNat]'hp_stk
  let pk1 := vsL.watch_stk.set q.toNat w0; let vs1 := vsL.set .watch_stk pk1
  have hp1_eq := dfu_add1_lt hp_lt; have hq1_eq := dfu_add1_lt (Nat.lt_of_le_of_lt hqp hp_lt)
  obtain ⟨_, hot_lt, hent_w0, hslice1⟩ :=
    denseSlice_step_bin hsliceL (Nat.sub_pos_of_lt hp_lt) (List.getElem?_eq_getElem hp_stk) hbin_w0
  have hw0_ne : w0 ≠ 0xFFFFFFFF#32 := fun heq => by
    have hlt : (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat < 2 * hL.cur_vars.toNat := by
      rwa [show vsL.watch_stk[p.toNat]'hp_stk = 0xFFFFFFFF#32 from heq] at hot_lt
    exact absurd (Nat.lt_trans hlt (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_le_of_lt hbL.cur_vars_le hbL.max_vars_lt) (by decide))) (by decide)
  have hbin1 : BinOnlyWatchSliceOk F_cur hL.cur_vars.toNat pk1 unit32.toNat
      off64.toNat ((q + 1#64).toNat - off64.toNat) := by
    rw [hq1_eq, Nat.succ_sub hq_ge]
    exact dfu_binOnly_snoc (dfu_binOnly_congr (fun k hk => List.getElem?_set_ne
      (Nat.ne_of_gt (Nat.add_sub_of_le hq_ge ▸ Nat.add_lt_add_left hk off64.toNat))) hbinL)
      (by rw [Nat.add_sub_of_le hq_ge, List.getElem?_set_self hq_stk])
      hbin_w0 hw0_ne hot_lt hent_w0
  have hslice1' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      pk1 unit32.toNat (p + 1#64).toNat (end64.toNat - (p + 1#64).toNat) := by
    rw [hp1_eq, ← Nat.sub_sub]
    exact dfu_denseSlice_congr_wstk (fun _ _ => List.getElem?_set_ne (Nat.ne_of_lt
      (Nat.lt_of_le_of_lt hqp (Nat.lt_of_lt_of_le (Nat.lt_succ_self p.toNat)
        (Nat.le_add_right _ _))))) hslice1
  have hm1' : DfuMemR hp h hL vs1 R m1 := by
    dsimp only [DfuMemR, vs1]; rw [ArrSet.set_of_not_mem (a := .watch_stk) (by decide) pk1]
    exact sep_unrot4 hm1
  exact ⟨⟨hm1', ⟨⟨hq1_eq ▸ Nat.le_succ_of_le hq_ge,
    hq1_eq ▸ Nat.le_trans (Nat.add_le_add_right hqp 1) (Nat.succ_le_of_lt hp_lt)⟩,
    ⟨hfrL.hdr, hfrL.arena_len, hfrL.first_reducible, hfrL.wlen, hfrL.fuel,
      hfrL.dense_mode, hfrL.arena_refs⟩,
    hbL, dfu_arrLensOk_set hlenL (List.length_set.trans (hlenL .watch_stk (by decide)))⟩,
    ⟨⟨hwL, hndL⟩, hteL, hl0L, hwlL_eq, htrL, hwvL⟩, hbin1,
    fun i hi => by
      change pk1[i]? = vs0.watch_stk[i]?
      rw [List.getElem?_set_ne (hi.elim
        (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hq_ge))
        (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hqp hp_lt) h2)))]
      exact houtL i hi,
    hrefsL⟩,
    hq1_eq ▸ hp1_eq ▸ Nat.add_le_add_right hqp 1, hp1_eq ▸ Nat.succ_le_of_lt hp_lt, hslice1'⟩

private theorem dfu_compact_occ_inv {hp : BitVec 64} {h h0 hL hJ : FullHdr} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {vs vs0 vsL vsJ : ArrVals} {R : Mem 64 → Prop}
    {unit32 : BitVec 32} {off64 end64 p q : BitVec 64} {ml mJ : Mem 64}
    (hinv : DfuCompactInv hp h h0 F0 F_cur vs vs0 R unit32 off64 end64 p q hL vsL ml)
    (hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2) (hp2_le : p.toNat + 2 ≤ end64.toNat)
    (hslice2 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      unit32.toNat (p.toNat + 2) (end64.toNat - p.toNat - 2))
    (hj : DfuOccJoin hp h h0 hL F0 F_cur vs vs0 vsL R hJ vsJ mJ) :
    DfuCompactInv hp h h0 F0 F_cur vs vs0 R unit32 off64 end64 (p + 1#64 + 1#64) q hJ vsJ mJ := by
  rcases hinv with ⟨⟨_, ⟨⟨hq_ge, hq_le⟩, hfrL, _, _⟩, _, hbinL, houtL, hrefsL⟩, hqp, _, _⟩
  rcases hj with ⟨hmJ, ⟨hfrJ, hbJ, hlenJ⟩, ⟨hwJ, hndJ⟩, hteJ, hl0J, hwlJ, htrJ, hwvJ, hwsJ, hrefsJ⟩
  have hcvJ : hJ.cur_vars = hL.cur_vars := hfrJ.hdr.cur_vars.trans hfrL.hdr.cur_vars.symm
  have hslice2' := denseSlice_congr (rem' := end64.toNat - (p + 1#64 + 1#64).toNat)
    hp2_eq.symm (by rw [hp2_eq, Nat.sub_sub]) hslice2
  exact ⟨⟨hmJ, ⟨⟨hq_ge, hq_le⟩, hfrJ, hbJ, hlenJ⟩,
    ⟨⟨hwJ, hndJ⟩, hteJ, hl0J, hwlJ, htrJ, hwvJ⟩, hwsJ.symm ▸ hcvJ.symm ▸ hbinL,
    fun i hi => by rw [hwsJ]; exact houtL i hi, hrefsJ.trans hrefsL⟩,
    hp2_eq ▸ Nat.le_trans hqp (Nat.le_add_right _ 2), hp2_eq ▸ hp2_le,
    hwsJ.symm ▸ dfu_denseSlice_mono_arena (by rw [hcvJ]) (fun _ hr => hrefsJ ▸ hr) hslice2'⟩

private theorem dfu_compact_to_watches {hp ui offBv qE endBv : BitVec 64} {h h1 hL hC : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {vs vsL vsC : ArrVals} {tr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {unit32 : BitVec 32} {ml mC : Mem 64}
    (hinvL : DfuOuterInv hp h h1 F0 F_cur vs tr0 R ui hL vsL ml)
    (hsz_u : watchSize vsL.watch_vec unit32.toNat > 0)
    (hend_toNat : endBv.toNat =
      watchOff vsL.watch_vec unit32.toNat + watchSize vsL.watch_vec unit32.toNat)
    (hd : DfuCompactDone hp h hL F0 F_cur vs vsL R unit32 offBv endBv qE hC vsC mC) :
    hC.cur_vars = hL.cur_vars ∧ hC.dense_mode ≠ 0#64 ∧
    DenseWatchesInv F_cur hC.cur_vars.toNat hC.arena_len.toNat hC.wlen.toNat
      vsC.arena vsC.watch_vec vsL.watch_stk ∧
    watchOff vsC.watch_vec unit32.toNat < endBv.toNat := by
  have hfrL := hinvL.2.1.1.2.1; have hdmL := hinvL.2.2.2.1
  have hfrC := hd.2.1.2.1; have hwvC := hd.2.2.1.2.2.2.2.2
  have hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena vsL.watch_vec vsL.watch_stk := by
    have hm := hinvL.2.1.2.2.1.watches; unfold ModeWatchesInv at hm; rwa [ite_eq_right hdmL] at hm
  have hcv : hC.cur_vars = hL.cur_vars := hfrC.hdr.cur_vars.trans hfrL.hdr.cur_vars.symm
  refine ⟨hcv, (hfrC.dense_mode.trans hfrL.dense_mode.symm).symm ▸ hdmL, ?_,
    by rw [hwvC, hend_toNat]; exact Nat.lt_add_of_pos_right hsz_u⟩
  rw [hwvC, hd.2.2.1.2.2.2.1, hcv]; exact dfu_denseWatches_mono_arena hd.2.2.2.2.2 hdwL

private theorem dfu_post_zero_inv {hp ui ui1 offBv qE endBv : BitVec 64} {h h1 hL hC : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {vs vsL vsC : ArrVals} {tr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {unit32 : BitVec 32} {wstkZ : List (BitVec 32)} {ml mC mN : Mem 64}
    (hinvL : DfuOuterInv hp h h1 F0 F_cur vs tr0 R ui hL vsL ml)
    (hui1_le : ui1.toNat ≤ h1.trail_end.toNat) (hsz_u : watchSize vsL.watch_vec unit32.toNat > 0)
    (hu_lt : unit32.toNat < 2 * hL.cur_vars.toNat)
    (hoff_toNat : offBv.toNat = watchOff vsL.watch_vec unit32.toNat)
    (hend_toNat : endBv.toNat =
      watchOff vsL.watch_vec unit32.toNat + watchSize vsL.watch_vec unit32.toNat)
    (hd : DfuCompactDone hp h hL F0 F_cur vs vsL R unit32 offBv endBv qE hC vsC mC)
    (hwsZ : wstkZ.length = vsC.watch_stk.length)
    (hprefZ : ∀ idx < qE.toNat - offBv.toNat, wstkZ[offBv.toNat + idx]? =
      vsC.watch_stk[offBv.toNat + idx]?)
    (houtZ : ∀ i, (i < offBv.toNat ∨ endBv.toNat ≤ i) → wstkZ[i]? = vsL.watch_stk[i]?)
    (hmN : (Eq ((hC.set_wusable (hC.wusable + (endBv - qE))).At hp) ⋆
      (array (t := i32) h.trail vsC.trail ⋆
        (array (t := i32) h.watch_vec (vsC.watch_vec.set (2 * unit32.toNat + 1)
          ((qE - offBv).setWidth 32)) ⋆
          (array (t := i32) h.watch_stk wstkZ ⋆ (array (t := i32) h.arena vsC.arena ⋆
            (array (t := i32) h.flags vsC.flags ⋆ (array (t := i8) h.values vsC.values ⋆
              (ArrSet h DfuRest vsC ⋆ R)))))))) mN) :
    let hN := hC.set_wusable (hC.wusable + (endBv - qE))
    let wvecN := vsC.watch_vec.set (2 * unit32.toNat + 1)
      (BitVec.ofNat 32 (qE.toNat - watchOff vsC.watch_vec unit32.toNat))
    DfuOuterInv hp h h1 F0 F_cur vs tr0 R ui1 hN
      ((vsC.set .watch_vec wvecN).set .watch_stk wstkZ) mN := by
  obtain ⟨hcvC_eq, hdmC, hdwC, hoff_lt_end⟩ := dfu_compact_to_watches hinvL hsz_u hend_toNat hd
  rcases hd with ⟨_, ⟨⟨hq_ge, hqp⟩, hfrC, hbC, hlenC⟩, ⟨⟨hwC, hndC⟩, hteC, hl0C, hwlC,
    htrC, hwvC⟩, hbinC, _, _⟩
  have hwvC_len : vsC.watch_vec.length = 4 * hC.max_vars.toNat := hlenC .watch_vec (by decide)
  have hwsC_len : vsC.watch_stk.length = hC.wcap.toNat := hlenC .watch_stk (by decide)
  have hq_sub32 : (qE - offBv).setWidth 32 =
      BitVec.ofNat 32 (qE.toNat - watchOff vsC.watch_vec unit32.toNat) := by
    have hsub : (qE - offBv).toNat = qE.toNat - watchOff vsC.watch_vec unit32.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hq_ge), hoff_toNat, hwvC]
    have hle := Nat.add_sub_cancel_left (watchOff vsC.watch_vec unit32.toNat)
      (watchSize vsC.watch_vec unit32.toNat) ▸
      Nat.sub_le_sub_right (hwvC.symm ▸ hend_toNat ▸ hqp) (watchOff vsC.watch_vec unit32.toNat)
    exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        hle (BitVec.isLt (vsC.watch_vec[2 * unit32.toNat + 1]?.getD 0#32)))])
  let hN := hC.set_wusable (hC.wusable + (endBv - qE))
  let wvecN := vsC.watch_vec.set (2 * unit32.toNat + 1)
    (BitVec.ofNat 32 (qE.toNat - watchOff vsC.watch_vec unit32.toNat))
  let vsN := (vsC.set .watch_vec wvecN).set .watch_stk wstkZ
  have hdwN := dfu_post_zero_watches hwvC_len hbC.cur_vars_le (hcvC_eq.symm ▸ hu_lt) rfl
    (hwvC.symm ▸ hend_toNat) hoff_lt_end (hwvC.symm ▸ hoff_toNat ▸ hq_ge) hqp hdwC
    (hwvC.symm ▸ hoff_toNat ▸ dfu_binOnly_congr hprefZ hbinC)
    (fun i hi => houtZ i (hi.imp (fun h1 => hoff_toNat.symm ▸ hwvC ▸ h1) id))
  have hrestN : ArrSet h DfuRest vsN = ArrSet h DfuRest vsC :=
    (ArrSet.set_of_not_mem (a := .watch_stk) (by decide) wstkZ).trans
      (ArrSet.set_of_not_mem (a := .watch_vec) (by decide) wvecN)
  refine ⟨?_, ⟨⟨hui1_le,
    ⟨⟨hfrC.hdr.cfg, hfrC.hdr.cur_vars, hfrC.hdr.tmp_len, hfrC.hdr.min_clr_len,
      hfrC.hdr.extend_len, hfrC.hdr.delayed_len, hfrC.hdr.d_cur, hfrC.hdr.d_val⟩,
      hfrC.arena_len, hfrC.first_reducible, hfrC.wlen, hfrC.fuel,
      hfrC.dense_mode, hfrC.arena_refs⟩,
    ⟨hbC.max_vars_lt, hbC.arena_cap_lt, hbC.wcap_lt, hbC.cur_vars_le, hbC.arena_len_le,
      hbC.wlen_le, hbC.trail_end_le, hbC.propagated_le⟩⟩,
    dfu_arrLensOk_set (dfu_arrLensOk_set hlenC (List.length_set.trans hwvC_len))
      (hwsZ.trans hwsC_len),
    ({ hwC with watches := (by
        change ModeWatchesInv F_cur hC.cur_vars.toNat hC.arena_len.toNat hC.wlen.toNat
          hC.dense_mode vsC.arena wvecN wstkZ
        unfold ModeWatchesInv; rw [ite_eq_right hdmC]; exact hdwN) } :
      CoreWitnessInv F0 F_cur hN vsN), hndC⟩,
    ⟨hteC.trans hinvL.2.2.1.1, hl0C, hwlC.trans hinvL.2.2.1.2.2⟩, hdmC, htrC.trans hinvL.2.2.2.2⟩
  change (Eq (hN.At hp) ⋆ (array (t := i32) h.trail vsC.trail ⋆
    (array (t := i32) h.watch_vec wvecN ⋆ (array (t := i32) h.watch_stk wstkZ ⋆
      (array (t := i32) h.arena vsC.arena ⋆ (array (t := i32) h.flags vsC.flags ⋆
        (array (t := i8) h.values vsC.values ⋆ (ArrSet h DfuRest vsN ⋆ R)))))))) mN
  rw [hrestN]; dsimp only [wvecN]; rw [← hq_sub32]; exact hmN

private theorem dfu_post_keep_inv {hp ui ui1 offBv qE endBv : BitVec 64} {h h1 hL hC : FullHdr}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {vs vsL vsC : ArrVals} {tr0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {unit32 : BitVec 32} {ml mC : Mem 64}
    (hinvL : DfuOuterInv hp h h1 F0 F_cur vs tr0 R ui hL vsL ml)
    (hui1_le : ui1.toNat ≤ h1.trail_end.toNat) (hsz_u : watchSize vsL.watch_vec unit32.toNat > 0)
    (hu_lt : unit32.toNat < 2 * hL.cur_vars.toNat)
    (hoff_toNat : offBv.toNat = watchOff vsL.watch_vec unit32.toNat)
    (hend_toNat : endBv.toNat =
      watchOff vsL.watch_vec unit32.toNat + watchSize vsL.watch_vec unit32.toNat)
    (hq_eq : qE = endBv)
    (hd : DfuCompactDone hp h hL F0 F_cur vs vsL R unit32 offBv endBv qE hC vsC mC) :
    DfuOuterInv hp h h1 F0 F_cur vs tr0 R ui1 hC vsC mC := by
  obtain ⟨hcvC_eq, hdmC, hdwC, hoff_lt_end⟩ := dfu_compact_to_watches hinvL hsz_u hend_toNat hd
  rcases hd with ⟨hmC, ⟨_, hfrC, hbC, hlenC⟩, ⟨⟨hwC, hndC⟩, hteC, hl0C, hwlC, htrC, hwvC⟩,
    hbinC, houtC, _⟩
  have hdwC' := dfu_no_zero_watches (end64 := endBv.toNat) (hcvC_eq.symm ▸ hu_lt) rfl
    (hwvC.symm ▸ hend_toNat) hoff_lt_end hdwC (hq_eq ▸ hwvC.symm ▸ hoff_toNat ▸ hbinC)
    (fun i hi => houtC i (hi.imp (fun h1 => hoff_toNat.symm ▸ hwvC ▸ h1) id))
  exact ⟨hmC, ⟨⟨hui1_le, hfrC, hbC⟩, hlenC,
    ({ hwC with watches := (by
        change ModeWatchesInv F_cur hC.cur_vars.toNat hC.arena_len.toNat hC.wlen.toNat
          hC.dense_mode vsC.arena vsC.watch_vec vsC.watch_stk
        unfold ModeWatchesInv; rw [ite_eq_right hdmC]; exact hdwC') } :
      CoreWitnessInv F0 F_cur hC vsC), hndC⟩,
    ⟨hteC.trans hinvL.2.2.1.1, hl0C, hwlC.trans hinvL.2.2.1.2.2⟩, hdmC, htrC.trans hinvL.2.2.2.2⟩

/-! ## 2. Inner Compaction Loop (`dfu_compact_wp`) -/

private theorem dfu_compact_wp (Γ : Env)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [.bool]) (X : XPost) (hp ui cvPtr : BitVec 64) (h h1 h0 : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs vs0 : ArrVals) (tr0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (unit32 : BitVec 32) (off64 end64 : BitVec 64) (Jdone : Cont [i64, i64]) (m0 : Mem 64)
    (hinv0 : DfuOuterInv hp h h1 F0 F_cur vs tr0 R ui h0 vs0 m0)
    (hcv_ptr : h0.cur_vars = cvPtr) (hu_lt : unit32.toNat < 2 * h0.cur_vars.toNat)
    (hoff_eq : off64.toNat = watchOff vs0.watch_vec unit32.toNat)
    (hend_eq : end64.toNat = off64.toNat + watchSize vs0.watch_vec unit32.toNat)
    (hend_le : end64.toNat ≤ h0.wlen.toNat)
    (hDone : ∀ q h1 vs1 m1,
      DfuCompactDone hp h h0 F0 F_cur vs vs0 R unit32 off64 end64 q h1 vs1 m1 →
      Jdone (end64, q, ()) m1) :
    wp Γ Q X (Expr.group (fun (Js_1 : Tup Cont [[i64, i64]]) => Blocks.cons
      (fun (p_37 : Tup Val [i64, i64]) =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_37.fst, .var end64, ())) fun p_38 =>
        .jnz (.var p_38.fst)
          (.let_ (Op.mk (.mul i64) (.var p_37.fst, .imm 4, ())) fun p_39 =>
          .let_ (Op.mk (.add i64) (.var h.watch_stk, .var p_39.fst, ())) fun p_40 =>
          .load i32 (.var p_40.fst) fun ld_12 =>
          .let_ (Op.mk (.add i64) (.var p_37.fst, .imm 1, ())) fun p_41 =>
          .let_ (Op.mk (.and i32) (.var ld_12, .imm 2147483648, ())) fun p_42 =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p_42.fst, .imm 0, ())) fun p_43 =>
          .jnz (.var p_43.fst)
            (.let_ (Op.mk (.mul i64) (.var p_37.snd.fst, .imm 4, ())) fun p =>
            .let_ (Op.mk (.add i64) (.var h.watch_stk, .var p.fst, ())) fun p =>
            .store (.var ld_12) (.var p.fst)
              (.let_ (Op.mk (.add i64) (.var p_37.snd.fst, .imm 1, ())) fun p =>
              .jump Js_1.fst (.var p_41.fst, .var p.fst, ())))
            (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p_41.fst, .var end64, ())) fun p_44 =>
            .jnz (.var p_44.fst) (.jump Jdone (.var p_41.fst, .var p_37.snd.fst, ()))
              (.let_ (Op.mk (.mul i64) (.var p_41.fst, .imm 4, ())) fun p_45 =>
              .let_ (Op.mk (.add i64) (.var h.watch_stk, .var p_45.fst, ())) fun p_46 =>
              .load i32 (.var p_46.fst) fun ld_13 =>
              .let_ (Op.mk (.add i64) (.var p_41.fst, .imm 1, ())) fun p_47 =>
              .let_ (Op.mk (.zext 32 64) (.var ld_13, ())) fun p_48 =>
              .let_ (Op.mk (.mul i64) (.var p_48.fst, .imm 4, ())) fun p_49 =>
              .let_ (Op.mk (.add i64) (.var h.arena, .var p_49.fst, ())) fun p_50 =>
              .load i32 (.var p_50.fst) fun ld_14 =>
              .group (fun _ => Blocks.cons
                  (fun _ => .jump Js_1.fst (.var p_47.fst, .var p_37.snd.fst, ())) Blocks.nil)
                fun Js =>
              .let_ (Op.mk (.and i32) (.var ld_14, .imm 524288, ())) fun p_51 =>
              .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p_51.fst, .imm 0, ())) fun p_52 =>
              .jnz (.var p_52.fst)
                (.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
                  (.var hp, .var ld_14, ()) fun _ =>
                .let_ (Op.mk (.zext 32 64) (.var ld_13, ())) fun p_54 =>
                .let_ (Op.mk (.add i64) (.var p_54.fst, .imm 2, ())) fun p_55 =>
                .let_ (Op.mk (.mul i64) (.var p_55.fst, .imm 4, ())) fun p_56 =>
                .let_ (Op.mk (.add i64) (.var h.arena, .var p_56.fst, ())) fun p_57 =>
                .load i32 (.var p_57.fst) fun ld_15 =>
                .group (fun _ => Blocks.cons
                    (fun _ => dfuMarkGarbBodyAst hp h.arena ld_13 ld_14 ld_15 Js.fst) Blocks.nil)
                  fun Js =>
                .let_ (Op.mk (.and i32) (.var ld_14, .imm 4194304, ())) fun p =>
                .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p.fst, .imm 0, ())) fun p =>
                .jnz (.var p.fst)
                  (dfuMarkElimAst hp h.flags h.arena h.values cvPtr unit32 ld_13 ld_15 Js.fst)
                  (.jump Js.fst ()))
                (.jump Js.fst ()))))
          (.jump Jdone (.var p_37.fst, .var p_37.snd.fst, ()))) Blocks.nil)
      fun Js_1 => .jump Js_1.fst (.var off64, .var off64, ())) m0 := by
  have hfr0 := hinv0.2.1.1.2.1; have hb0 := hinv0.2.1.1.2.2
  have hdw0 : DenseWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk := by
    have hm := hinv0.2.1.2.2.1.watches; unfold ModeWatchesInv at hm
    rwa [ite_eq_right hinv0.2.2.2.1] at hm
  refine wp_while_state (α := BitVec 64 × BitVec 64 × FullHdr × ArrVals)
    (fun st => (st.1, st.2.1, ())) (fun st => end64.toNat - st.1.toNat)
    (fun st ml => DfuCompactInv hp h h0 F0 F_cur vs vs0 R unit32 off64 end64
      st.1 st.2.1 st.2.2.1 st.2.2.2 ml) ?_ ?_
  · intro _ hLoop
    refine head_wp_jump rfl rfl (hLoop (off64, off64, h0, vs0) m0
      ⟨⟨hinv0.1, ⟨⟨Nat.le_refl _, hend_eq ▸ Nat.le_add_right _ _⟩, hfr0, hb0, hinv0.2.1.2.1⟩,
        ⟨⟨hinv0.2.1.2.2.1, hinv0.2.1.2.2.2⟩, rfl, hinv0.2.2.1.2.1, rfl, rfl, rfl⟩,
        Nat.sub_self _ ▸ .empty, fun _ _ => rfl, rfl⟩,
        Nat.le_refl _, hend_eq ▸ Nat.le_add_right _ _,
        denseSlice_congr hoff_eq.symm (by rw [hend_eq, Nat.add_sub_cancel_left])
          (hdw0.slices unit32.toNat hu_lt)⟩)
  · intro _ st ml hinv hLoop
    dsimp only [Blocks.get]
    refine dfu_jnz_ult rfl rfl (fun hp_lt => ?_) (fun hp_ge =>
      head_wp_jump rfl (by
        dsimp only [vals, Arg.val]
        rw [BitVec.eq_of_toNat_eq (Nat.le_antisymm hinv.2.2.1 hp_ge)])
        (hDone st.2.1 st.2.2.1 st.2.2.2 ml hinv.1))
    have hwcL : st.2.2.1.wcap = h0.wcap :=
      (congrArg FullHdrCfg.wcap hinv.1.2.1.2.1.hdr.cfg).trans
        (congrArg FullHdrCfg.wcap hfr0.hdr.cfg).symm
    have hwsL_len : st.2.2.2.watch_stk.length = h0.wcap.toNat :=
      hwcL ▸ hinv.1.2.1.2.2.2 .watch_stk (by decide)
    have hp_stk : st.1.toNat < st.2.2.2.watch_stk.length :=
      hwsL_len.symm ▸ Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hend_le hb0.wlen_le)
    have hq_stk : st.2.1.toNat < st.2.2.2.watch_stk.length := Nat.lt_of_le_of_lt hinv.2.1 hp_stk
    have hp1_eq : (st.1 + 1#64).toNat = st.1.toNat + 1 := dfu_add1_lt hp_lt
    refine dfu_ld_ar rfl hp_stk (sep_rot4 hinv.1.1) <| head_wp_add rfl rfl <|
      head_wp_and rfl rfl <| dfu_jnz_ne rfl rfl (fun hbin_w0 => ?_) (fun hocc_w0 => ?_)
    · refine dfu_st_ar rfl rfl hq_stk (sep_rot4 hinv.1.1) fun m1 hm1 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hLoop (st.1 + 1#64, st.2.1 + 1#64, st.2.2.1,
            st.2.2.2.set .watch_stk
              (st.2.2.2.watch_stk.set st.2.1.toNat (st.2.2.2.watch_stk[st.1.toNat]'hp_stk))) m1
            (hp1_eq ▸ dfu_sub_lt_sub (Nat.lt_succ_self _) (Nat.succ_le_of_lt hp_lt))
            (dfu_compact_bin_inv hinv hp_lt hp_stk hq_stk hbin_w0 hm1)
    · have hocc := dfu_occ_step_info hinv.2.2.2 (Nat.sub_pos_of_lt hp_lt) hocc_w0
      have hp2_le : st.1.toNat + 2 ≤ end64.toNat := by
        have h1 := Nat.add_le_add_left hocc.1 st.1.toNat
        rwa [Nat.add_sub_of_le hinv.2.2.1] at h1
      have hp1_lt : (st.1 + 1#64).toNat < end64.toNat := hp1_eq ▸ Nat.lt_of_succ_le hp2_le
      have hp1_stk : (st.1 + 1#64).toNat < st.2.2.2.watch_stk.length :=
        hwsL_len.symm ▸ Nat.lt_of_lt_of_le hp1_lt (Nat.le_trans hend_le hb0.wlen_le)
      have hcr_info := hocc.2 (hp1_eq ▸ hp1_stk)
      have hcr_mem : (st.2.2.2.watch_stk[(st.1 + 1#64).toNat]'hp1_stk).toNat ∈
          arenaClauseRefs st.2.2.2.arena st.2.2.1.arena_len.toNat := by
        simpa only [hp1_eq] using hcr_info.1
      let cr := st.2.2.2.watch_stk[(st.1 + 1#64).toNat]'hp1_stk
      have harL_len : st.2.2.2.arena.length = st.2.2.1.arena_cap.toNat :=
        hinv.1.2.1.2.2.2 .arena (by decide)
      have hcr_wf := hinv.1.2.2.1.1.1.arena.refs_wf cr.toNat hcr_mem
      have hcr_ar : cr.toNat < st.2.2.2.arena.length := harL_len.symm ▸
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
          hcr_wf.1) hinv.1.2.1.2.2.1.arena_len_le
      have hcr2_ar : cr.toNat + 2 < st.2.2.2.arena.length := harL_len.symm ▸
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cr.toNat)
          hcr_wf.1) hinv.1.2.1.2.2.1.arena_len_le
      have hp2_eq : (st.1 + 1#64 + 1#64).toNat = st.1.toNat + 2 :=
        (dfu_add1_lt hp1_lt).trans (congrArg (· + 1) hp1_eq)
      refine dfu_jnz_uge rfl rfl (fun hge => absurd hge (Nat.not_le.mpr hp1_lt)) fun _ =>
        dfu_ld_ar rfl hp1_stk (sep_rot4 hinv.1.1) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| dfu_ld_ar (dfu_zext64 _) hcr_ar (sep_rot5 hinv.1.1) ?_
      refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
        (fun jst mJ => DfuOccJoin hp h h0 st.2.2.1 F0 F_cur vs vs0 st.2.2.2 R jst.1 jst.2 mJ)
        ?_ ?_
      · intro _ jst mJ hj
        dsimp only [Blocks.get]
        exact head_wp_jump rfl rfl (hLoop (st.1 + 1#64 + 1#64, st.2.1, jst.1, jst.2) mJ
          (hp2_eq ▸ dfu_sub_lt_sub (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp2_le)
          (dfu_compact_occ_inv hinv hp2_eq hp2_le hcr_info.2 hj))
      · intro _ hCont
        refine head_wp_and rfl rfl <| dfu_jnz_eq rfl rfl (fun hg0 => ?_)
          (fun _ => head_wp_jump rfl rfl (hCont (st.2.2.1, st.2.2.2) ml
            ⟨hinv.1.1, hinv.1.2.1.2, hinv.1.2.2.1.1, hinv.1.2.2.1.2.1, hinv.1.2.2.1.2.2.1,
              hinv.1.2.2.1.2.2.2.1, hinv.1.2.2.1.2.2.2.2.1, hinv.1.2.2.1.2.2.2.2.2, rfl, rfl⟩))
        have hng : arenaClauseGarb st.2.2.2.arena cr.toNat = false := by
          unfold arenaClauseGarb arenaHdr
          rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some, bne_eq_false_iff_eq]; exact hg0
        refine head_wp_call rfl (hDec _ ml _ X ⟨st.2.2.1, _, hinv.1.1, fun mD hmD => ?_⟩)
        have hD := dfu_dec_clause_count_pres hinv.1.2.1.2.1 hinv.1.2.1.2.2.1 hinv.1.2.1.2.2.2
          hinv.1.2.2.1.1.1 (dfuMem_toL hmD)
        have hcr2_toNat : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
          rw [dfu_add64 (dfu_zext64 cr ▸
            Nat.lt_trans (Nat.add_lt_add_right cr.isLt 2) (by decide)), dfu_zext64]; rfl
        refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          dfu_ld_ar hcr2_toNat hcr2_ar (sep_rot5 hmD) ?_
        have hsz_eq : (st.2.2.2.arena[cr.toNat + 2]'hcr2_ar).toNat =
            arenaClauseSize st.2.2.2.arena cr.toNat := by
          unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
        have hflD_ptr :
            (decClauseCountHdr st.2.2.1 (st.2.2.2.arena[cr.toNat]'hcr_ar)).flags = h.flags :=
          congrArg FullHdrCfg.flags hD.1.hdr.cfg
        have hcvD_eq :
            (decClauseCountHdr st.2.2.1 (st.2.2.2.arena[cr.toNat]'hcr_ar)).cur_vars = cvPtr :=
          hD.1.hdr.cur_vars.trans (hfr0.hdr.cur_vars.symm.trans hcv_ptr)
        rw [← hflD_ptr, ← hcvD_eq]
        exact dfu_mark_garb_sat_wp Γ Q X hp h _ F0 F_cur vs st.2.2.2 R unit32 cr
          (st.2.2.2.arena[cr.toNat]'hcr_ar) (st.2.2.2.arena[cr.toNat + 2]'hcr2_ar) _ mD
          hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 (hD.2.2.2.2.1.symm ▸ hinv.1.2.2.1.1.2)
          (hD.2.2.2.2.2.2.1.trans hinv.1.2.2.1.2.2.1) hcr_ar
          (hD.2.2.2.2.1.symm ▸ hcr_mem) hng hsz_eq rfl hD.2.2.2.2.2.2.2
          fun h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hte1 hl01 htr1 hwv1 hws1 hrefs1 hm1 =>
            hCont (h1, vs1) m1 ⟨dfuMem_toR hm1, ⟨hfr1, hb1, hlen1⟩, ⟨hw1, hnd1⟩,
              hte1.trans (hD.2.2.2.2.2.1.trans hinv.1.2.2.1.2.1),
              hl01.trans (hD.2.2.2.2.2.2.1.trans hinv.1.2.2.1.2.2.1),
              hfr1.wlen.trans hfr0.wlen.symm,
              htr1.trans hinv.1.2.2.1.2.2.2.2.1, hwv1.trans hinv.1.2.2.1.2.2.2.2.2,
              hws1, hD.2.2.2.2.1 ▸ hrefs1⟩

/-! ## 3. Trailing Sentinel-Zeroing & Watch-Size Update (`dfu_post_compact_wp`) -/

private def DfuZeroInv (hp : BitVec 64) (h hC : FullHdr) (vsL vsC : ArrVals)
    (R : Mem 64 → Prop) (off64 q64 end64 z : BitVec 64) (wstkZ : List (BitVec 32))
    (mz : Mem 64) : Prop :=
  (array (t := i32) h.watch_stk wstkZ ⋆ (Eq (hC.At hp) ⋆ (array (t := i32) h.trail vsC.trail ⋆
    (array (t := i32) h.watch_vec vsC.watch_vec ⋆ (array (t := i32) h.arena vsC.arena ⋆
      (array (t := i32) h.flags vsC.flags ⋆ (array (t := i8) h.values vsC.values ⋆
        (ArrSet h DfuRest vsC ⋆ R)))))))) mz ∧
  (q64.toNat ≤ z.toNat ∧ z.toNat ≤ end64.toNat ∧ wstkZ.length = vsC.watch_stk.length) ∧
  ((∀ idx < q64.toNat - off64.toNat,
      wstkZ[off64.toNat + idx]? = vsC.watch_stk[off64.toNat + idx]?) ∧
   (∀ idx < q64.toNat - off64.toNat, wstkZ[off64.toNat + idx]? ≠ some 0xFFFFFFFF#32) ∧
   (∀ i, (i < off64.toNat ∨ end64.toNat ≤ i) → wstkZ[i]? = vsL.watch_stk[i]?))

private theorem dfu_post_compact_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (hp ui ui1 offBv qE endBv : BitVec 64) (h h1 hL hC : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs vsL vsC : ArrVals) (tr0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (unit32 : BitVec 32) (Jnext : Cont []) (ml mC : Mem 64)
    (hinvL : DfuOuterInv hp h h1 F0 F_cur vs tr0 R ui hL vsL ml)
    (hui1_le : ui1.toNat ≤ h1.trail_end.toNat) (hsz_u : watchSize vsL.watch_vec unit32.toNat > 0)
    (hu_lt : unit32.toNat < 2 * hL.cur_vars.toNat)
    (hoff_toNat : offBv.toNat = watchOff vsL.watch_vec unit32.toNat)
    (hend_toNat : endBv.toNat =
      watchOff vsL.watch_vec unit32.toNat + watchSize vsL.watch_vec unit32.toNat)
    (hend_le : endBv.toNat ≤ hL.wlen.toNat)
    (hd : DfuCompactDone hp h hL F0 F_cur vs vsL R unit32 offBv endBv qE hC vsC mC)
    (hNext : ∀ hN vsN mN, DfuOuterInv hp h h1 F0 F_cur vs tr0 R ui1 hN vsN mN → Jnext () mN) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var qE, .var endBv, ())) fun p =>
      .jnz (.var p.fst) (Expr.group (fun (Js_2 : Tup Cont [[i64]]) => Blocks.cons
        (fun (p_39 : Tup Val [i64]) =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_39.fst, .var endBv, ())) fun p_40 =>
          .jnz (.var p_40.fst)
            (.let_ (Op.mk (.mul i64) (.var p_39.fst, .imm 4, ())) fun p =>
            .let_ (Op.mk (.add i64) (.var h.watch_stk, .var p.fst, ())) fun p =>
            .store (t := i32) (.imm 4294967295) (.var p.fst)
              (.let_ (Op.mk (.add i64) (.var p_39.fst, .imm 1, ())) fun p =>
              .jump Js_2.fst (.var p.fst, ())))
            (.let_ (Op.mk (.zext 32 64) (.var unit32, ())) fun p =>
            .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p_2 =>
            .let_ (Op.mk (.shl i64) (.var p.fst, .var p_2.fst, ())) fun p =>
            .let_ (Op.mk (.add i64) (.var p.fst, .imm 1, ())) fun p =>
            .let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun p =>
            .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p.fst, ())) fun p =>
            .let_ (Op.mk (.sub i64) (.var qE, .var offBv, ())) fun p_3 =>
            .let_ (Op.mk (.trunc 64 32) (.var p_3.fst, ())) fun p_4 =>
            .store (t := i32) (.var p_4.fst) (.var p.fst)
              (.let_ (Op.mk (.add i64) (.var hp, .imm 464, ())) fun p =>
              .load i64 (.var p.fst) fun ld =>
              .let_ (Op.mk (.sub i64) (.var endBv, .var qE, ())) fun p =>
              .let_ (Op.mk (.add i64) (.var ld, .var p.fst, ())) fun p =>
              .let_ (Op.mk (.add i64) (.var hp, .imm 464, ())) fun p_5 =>
              .store (t := i64) (.var p.fst) (.var p_5.fst) (.jump Jnext ())))) Blocks.nil)
        fun Js_2 => .jump Js_2.fst (.var qE, ())) (.jump Jnext ())) mC := by
  refine dfu_jnz_ne rfl rfl (fun _ => ?_) (fun hq_eq =>
    head_wp_jump rfl rfl (hNext hC vsC mC (dfu_post_keep_inv hinvL hui1_le hsz_u hu_lt
      hoff_toNat hend_toNat hq_eq hd)))
  have hwsC_len : vsC.watch_stk.length = hC.wcap.toNat := hd.2.1.2.2.2 .watch_stk (by decide)
  have hwlC_eq : hL.wlen.toNat = hC.wlen.toNat := congrArg BitVec.toNat hd.2.2.1.2.2.2.1.symm
  have hbdC_stk : endBv.toNat ≤ vsC.watch_stk.length :=
    hwsC_len.symm ▸ Nat.le_trans hend_le (hwlC_eq.symm ▸ hd.2.1.2.2.1.wlen_le)
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
    (fun st => endBv.toNat - st.1.toNat)
    (fun st mz => DfuZeroInv hp h hC vsL vsC R offBv qE endBv st.1 st.2 mz) ?_ ?_
  · intro _ hLoop
    exact head_wp_jump rfl rfl (hLoop (qE, vsC.watch_stk) mC
      ⟨sep_rot4 hd.1, ⟨Nat.le_refl _, hd.2.1.1.2, rfl⟩, fun _ _ => rfl,
        dfu_binOnly_no_sentinel hd.2.2.2.1, hd.2.2.2.2.1⟩)
  · intro _ st mz hinv hLoop
    dsimp only [Blocks.get]
    refine dfu_jnz_ult rfl rfl (fun hz_lt => ?_) (fun _ => ?_)
    · have hz_stk : st.1.toNat < st.2.length :=
        hinv.2.1.2.2.symm ▸ Nat.lt_of_lt_of_le hz_lt hbdC_stk
      refine dfu_st_ar rfl rfl hz_stk hinv.1 fun mZ' hmZ' =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ?_
      have hz1_eq := dfu_add1_lt hz_lt
      have hpr := dfu_zero_step_pres hd.2.1.1.1 hinv.2.1.1 hz_lt hz_stk
        hinv.2.2.2.1 hinv.2.2.2.2
      exact hLoop (st.1 + 1#64, st.2.set st.1.toNat 0xFFFFFFFF#32) mZ'
        (hz1_eq ▸ dfu_sub_lt_sub (Nat.lt_succ_self _) (Nat.succ_le_of_lt hz_lt))
        ⟨hmZ', ⟨hz1_eq ▸ Nat.le_succ_of_le hinv.2.1.1, hz1_eq ▸ Nat.succ_le_of_lt hz_lt,
          List.length_set.trans hinv.2.1.2.2⟩,
          fun idx hidx => (hpr.1 idx hidx).trans (hinv.2.2.1 idx hidx), hpr.2.1, hpr.2.2⟩
    · have hcvC_eq : hC.cur_vars = hL.cur_vars :=
        hd.2.1.2.1.hdr.cur_vars.trans hinvL.2.1.1.2.1.hdr.cur_vars.symm
      have hwvC_len : vsC.watch_vec.length = 4 * hC.max_vars.toNat :=
        hd.2.1.2.2.2 .watch_vec (by decide)
      have hu21_lt : 2 * unit32.toNat + 1 < vsC.watch_vec.length :=
        hwvC_len.symm ▸ dfu_2u1_lt (hcvC_eq.symm ▸ hu_lt) hd.2.1.2.2.1.cur_vars_le
      refine head_wp_zext (va := unit32) rfl (by decide) <| head_wp_sext rfl (by decide) <|
        head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_sub (va := qE) (vb := offBv) rfl rfl <|
        head_wp_trunc (va := qE - offBv) rfl (by decide) <|
        wp_store_array (t := i32) (by decide)
          (show h.watch_vec + ((unit32.setWidth 64 <<< (1 : Nat)) + 1#64) * 4#64 =
            h.watch_vec + BitVec.ofNat 64 (4 * (2 * unit32.toNat + 1)) by
              rw [dfu_mul4_eq, dfu_shl1_u32_add1])
          hu21_lt (sep_rot3 (sep_unrot4 hinv.1)) fun mS hmS => ?_
      have hmS' := sep_unrot3 hmS
      refine dfu_ld_hdr (off := 464) (by decide) (FullHdr.slice_wusable hC) hmS' <|
        head_wp_sub (va := endBv) (vb := qE) rfl rfl <|
        head_wp_add (va := hC.wusable) (vb := endBv - qE) rfl rfl <|
        dfu_st_hdr (off := 464) (by decide) (FullHdr.slice_wusable hC)
          (FullHdr.set_wusable_toBytes hC _) hmS' fun mN hmN => head_wp_jump rfl rfl <|
          hNext _ _ mN (dfu_post_zero_inv hinvL hui1_le hsz_u hu_lt hoff_toNat hend_toNat
            hd hinv.2.1.2.2 hinv.2.2.1 hinv.2.2.2.2 hmN)

/-! ## 4. Prologue, Outer Step & Main WP Proof (`kissat_dense_flush_units_wp`) -/

private theorem dfu_prologue_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    (hProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hb0 : DenseHdrBounds h) (hlen0 : ArrLensOk h denseUnitArrs vs)
    (hw0 : CoreWitnessInv F0 F_cur h vs) (hnd0 : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hl0 : h.cur_level = 0#64) (hdm0 : h.dense_mode ≠ 0#64)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h denseUnitArrs vs ⋆ R) m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DenseFlushFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ R) m' → Q (ok, ()) m')
    (hBody : ∀ h1 vs1 m1,
      DfuOuterInv hp h h1 F0 F_cur vs vs1.trail R h.propagated h1 vs1 m1 →
      wp Γ Q X (k h.propagated h.trail h.watch_vec h.watch_stk h.arena h.flags h.values
        h1.cur_vars h1.trail_end) m1) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var hp, .imm 152, ())) fun p1 =>
        .load i64 (.var p1.fst) fun prop0 =>
        .let_ (Op.mk (.add i64) (.var hp, .imm 144, ())) fun p2 =>
        .load i64 (.var p2.fst) fun te0 =>
        .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var prop0, .var te0, ())) fun c =>
        .jnz (.var c.fst)
          (.let_ (Op.mk (.add i64) (.var hp, .imm 1024, ())) fun p3 =>
            .load i64 (.var p3.fst) fun inc =>
            .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var inc, .imm 0, ())) fun c2 =>
            .ret (.var c2.fst, ()))
          (.call (as := [i64]) (bs := [.bool]) "kissat_dense_propagate" (.var hp, ()) fun r =>
            .jnz (.var r.fst)
              (.let_ (Op.mk (.add i64) (.var hp, .imm 96, ())) fun q1 =>
                .load i64 (.var q1.fst) fun x1 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 104, ())) fun q2 =>
                .load i64 (.var q2.fst) fun x2 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 120, ())) fun q3 =>
                .load i64 (.var q3.fst) fun x3 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 112, ())) fun q4 =>
                .load i64 (.var q4.fst) fun x4 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 800, ())) fun q5 =>
                .load i64 (.var q5.fst) fun x5 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 64, ())) fun q6 =>
                .load i64 (.var q6.fst) fun x6 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 776, ())) fun q7 =>
                .load i64 (.var q7.fst) fun x7 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 144, ())) fun q8 =>
                .load i64 (.var q8.fst) fun x8 => k prop0 x1 x2 x3 x4 x5 x6 x7 x8)
              (.ret (.imm false, ())))) m := by
  refine dfu_ld_hdr (by decide) (FullHdr.slice_propagated h) (sep_assoc_r hm0) <|
    dfu_ld_hdr (by decide) (FullHdr.slice_trail_end h) (sep_assoc_r hm0) <|
    dfu_jnz_uge rfl rfl
      (fun _ => dfu_ld_hdr (by decide) (FullHdr.slice_inconsistent h) (sep_assoc_r hm0) <|
        head_wp_cmp_eq rfl rfl <| head_wp_ret rfl <|
          hQ (h.inconsistent == 0#64) h vs m ⟨DenseHdrFrame.refl h, rfl, rfl, rfl, rfl, rfl, rfl⟩
            hb0 hlen0 hw0 hnd0 hl0
            (fun hbf => hw0.ext_sound.2 (hw0.inconsistent_sound
              (fun heq => by rw [heq] at hbf; cases hbf))) hm0) (fun _ => ?_)
  have hfilt_p : denseUnitArrs.filter (· ∉ densePropArrs) =
      [.frame_trail, .phases_target, .phases_best] := by decide
  rw [ArrSet.carve (h := h) (as := denseUnitArrs) (vs := vs) densePropArrs
    (by decide) denseUnitArrs_nodup densePropArrs_nodup, hfilt_p] at hm0
  refine head_wp_call rfl (hProp _ m _ X ?_)
  dsimp only [densePropagateSpec, vals, Arg.val]
  refine ⟨h, F0, F_cur, vs, ArrSet h [.frame_trail, .phases_target, .phases_best] vs ⋆ R,
    hb0, fun a ha => hlen0 a ((by decide : densePropArrs ⊆ denseUnitArrs) ha),
    hw0.toLevel0 hl0, hnd0, hdm0,
    sep_assoc_l (sep_mono_r (fun _ => sep_assoc_r) (sep_assoc_r hm0)), ?_⟩
  intro ok1 h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hte1 _ hnok1 hm1
  let vs1' : ArrVals :=
    ((vs1.set .frame_trail (vs.get .frame_trail)).set .phases_target (vs.get .phases_target)).set
      .phases_best (vs.get .phases_best)
  have hdp_eq : ArrSet h1 densePropArrs vs1' = ArrSet h1 densePropArrs vs1 :=
    (ArrSet.set_of_not_mem (a := .phases_best) (by decide) _).trans
      ((ArrSet.set_of_not_mem (a := .phases_target) (by decide) _).trans
        (ArrSet.set_of_not_mem (a := .frame_trail) (by decide) _))
  have hrest1_eq : ArrSet h1 [.frame_trail, .phases_target, .phases_best] vs1' =
      ArrSet h [.frame_trail, .phases_target, .phases_best] vs := by
    rw [ArrSet.congr_hdr hfr1.hdr.cfg.symm]
    exact ArrSet.congr_vals fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl
  have hm1' : (Eq (h1.At hp) ⋆ ArrSet h1 denseUnitArrs vs1' ⋆ R) m1 := by
    rw [ArrSet.carve (h := h1) (as := denseUnitArrs) (vs := vs1') densePropArrs
      (by decide) denseUnitArrs_nodup densePropArrs_nodup, hfilt_p, hdp_eq, hrest1_eq]
    simpa only [sep_assoc] using hm1
  have hfr01 : DenseFlushFrame h h1 vs vs1' :=
    ⟨hfr1.hdr, hfr1.arena_len, hfr1.first_reducible, hfr1.wlen, hfr1.fuel,
      hfr1.dense_mode, hfr1.arena_refs⟩
  have hlen1' : ArrLensOk h1 denseUnitArrs vs1' := fun a ha => by
    rcases List.mem_append.mp ha with hp' | hr
    · rw [ArrVals.get_set_ne _ (fun h => absurd (h ▸ hp') (by decide)),
        ArrVals.get_set_ne _ (fun h => absurd (h ▸ hp') (by decide)),
        ArrVals.get_set_ne _ (fun h => absurd (h ▸ hp') (by decide))]
      exact hlen1 a hp'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rw [expectedArrLen_congr_hdr hfr1.hdr.cfg]
      · exact hlen0 .frame_trail (by decide)
      · exact hlen0 .phases_target (by decide)
      · exact hlen0 .phases_best (by decide)
  have hw1' : CoreWitnessInv F0 F_cur h1 vs1' :=
    ({ hw1 with cur_level_zero := hw1.cur_level_zero } : Level0WitnessInv F0 F_cur h1 vs1').toCore0
  refine head_wp_jnz rfl (fun _ => ?_)
    (fun hok_f => head_wp_ret rfl (hQ false h1 vs1' m1 hfr01 hb1 hlen1' hw1' hnd1 hw1.cur_level_zero
      (fun _ => (hnok1 hok_f).1) hm1'))
  have hm1R := sep_assoc_r hm1
  refine dfu_ld_hdr (by decide) (FullHdr.slice_trail h1) hm1R <|
    dfu_ld_hdr (by decide) (FullHdr.slice_watch_vec h1) hm1R <|
    dfu_ld_hdr (by decide) (FullHdr.slice_watch_stk h1) hm1R <|
    dfu_ld_hdr (by decide) (FullHdr.slice_arena h1) hm1R <|
    dfu_ld_hdr (by decide) (FullHdr.slice_flags h1) hm1R <|
    dfu_ld_hdr (by decide) (FullHdr.slice_values h1) hm1R <|
    dfu_ld_hdr (by decide) (FullHdr.slice_cur_vars h1) hm1R <|
    dfu_ld_hdr (by decide) (FullHdr.slice_trail_end h1) hm1R ?_
  have h1p : h1.trail = h.trail := congrArg FullHdrCfg.trail hfr01.hdr.cfg
  have h2p : h1.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hfr01.hdr.cfg
  have h3p : h1.watch_stk = h.watch_stk := congrArg FullHdrCfg.watch_stk hfr01.hdr.cfg
  have h4p : h1.arena = h.arena := congrArg FullHdrCfg.arena hfr01.hdr.cfg
  have h5p : h1.flags = h.flags := congrArg FullHdrCfg.flags hfr01.hdr.cfg
  have h6p : h1.values = h.values := congrArg FullHdrCfg.values hfr01.hdr.cfg
  rw [h1p, h2p, h3p, h4p, h5p, h6p]
  rw [ArrSet.congr_hdr hfr01.hdr.cfg.symm, arrSet_carve_denseUnit_dfu] at hm1'
  exact hBody h1 vs1' m1 ⟨by simpa only [DfuMemR, sep_assoc] using hm1',
    ⟨⟨Nat.le_trans hb0.propagated_le hte1, hfr01, hb1⟩, hlen1', hw1', hnd1⟩,
    ⟨rfl, hw1.cur_level_zero, rfl⟩, hfr1.dense_mode.symm ▸ hdm0, rfl⟩

private theorem dfu_outer_step_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {ml : Mem 64}
    {hp ui cv1 qend : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop}
    {J : Cont [i64]}
    {kBody : BitVec 32 → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [.bool]}
    (hmL : DfuMemR hp h hL vsL R ml)
    (hcv1_shl : (cv1 <<< (1 : Nat)).toNat = 2 * hL.cur_vars.toNat)
    (hui_tr : ui.toNat < qend.toNat → ui.toNat < vsL.trail.length)
    (hwv_lt : ∀ u : BitVec 32, u.toNat < 2 * hL.cur_vars.toNat →
      2 * u.toNat + 1 < vsL.watch_vec.length)
    (hExit : Q (hL.inconsistent == 0#64, ()) ml)
    (hSkip : ui.toNat < qend.toNat → J (ui + 1#64, ()) ml)
    (hBody : ui.toNat < qend.toNat → ∀ (u : BitVec 32) (offBv szBv : BitVec 64),
      u.toNat < 2 * hL.cur_vars.toNat →
      offBv.toNat = watchOff vsL.watch_vec u.toNat →
      szBv.toNat = watchSize vsL.watch_vec u.toNat →
      watchSize vsL.watch_vec u.toNat > 0 →
      wp Γ Q X (kBody u (ui + 1#64, ()) (offBv, ()) (offBv + szBv, ())) ml) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var ui, .var qend, ())) fun p1 =>
        .jnz (.var p1.fst)
          (.let_ (Op.mk (.mul i64) (.var ui, .imm 4, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (.var h.trail, .var p2.fst, ())) fun p3 =>
          .load i32 (.var p3.fst) fun unit =>
          .let_ (Op.mk (.add i64) (.var ui, .imm 1, ())) fun ui1 =>
          .let_ (Op.mk (.zext 32 64) (.var unit, ())) fun p4 =>
          .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p5 =>
          .let_ (Op.mk (.shl i64) (.var cv1, .var p5.fst, ())) fun p6 =>
          .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p4.fst, .var p6.fst, ())) fun p7 =>
          .jnz (.var p7.fst) (.jump J (.var ui1.fst, ()))
            (.let_ (Op.mk (.zext 32 64) (.var unit, ())) fun p8 =>
            .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p9 =>
            .let_ (Op.mk (.shl i64) (.var p8.fst, .var p9.fst, ())) fun p10 =>
            .let_ (Op.mk (.mul i64) (.var p10.fst, .imm 4, ())) fun p11 =>
            .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p11.fst, ())) fun p12 =>
            .load i32 (.var p12.fst) fun off32 =>
            .let_ (Op.mk (.zext 32 64) (.var off32, ())) fun off =>
            .let_ (Op.mk (.zext 32 64) (.var unit, ())) fun p14 =>
            .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p15 =>
            .let_ (Op.mk (.shl i64) (.var p14.fst, .var p15.fst, ())) fun p16 =>
            .let_ (Op.mk (.add i64) (.var p16.fst, .imm 1, ())) fun p17 =>
            .let_ (Op.mk (.mul i64) (.var p17.fst, .imm 4, ())) fun p18 =>
            .let_ (Op.mk (.add i64) (.var h.watch_vec, .var p18.fst, ())) fun p19 =>
            .load i32 (.var p19.fst) fun sz32 =>
            .let_ (Op.mk (.zext 32 64) (.var sz32, ())) fun sz =>
            .let_ (Op.mk (.add i64) (.var off.fst, .var sz.fst, ())) fun endBv =>
            .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var off.fst, .var endBv.fst, ())) fun c =>
            .jnz (.var c.fst) (.jump J (.var ui1.fst, ()))
              (kBody unit ui1 off endBv)))
          (.let_ (Op.mk (.add i64) (.var hp, .imm 1024, ())) fun p =>
          .load i64 (.var p.fst) fun inc =>
          .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var inc, .imm 0, ())) fun c =>
          .ret (.var c.fst, ()))) ml := by
  refine dfu_jnz_ult rfl rfl (fun hui_raw => ?_)
    (fun _ => dfu_ld_hdr (by decide) (FullHdr.slice_inconsistent hL) hmL <|
      head_wp_cmp_eq rfl rfl <| head_wp_ret rfl hExit)
  have hui : ui.toNat < qend.toNat := hui_raw
  refine dfu_ld_ar rfl (hui_tr hui) (sep_rot2 hmL) <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <|
    dfu_jnz_uge rfl rfl (fun _ => head_wp_jump rfl rfl (hSkip hui)) (fun hlt_raw => ?_)
  let u := vsL.trail[ui.toNat]'(hui_tr hui)
  have hu : u.toNat < 2 * hL.cur_vars.toNat := by
    have h1 : (u.setWidth 64).toNat < (cv1 <<< (1 : Nat)).toNat := hlt_raw
    rwa [dfu_zext64, hcv1_shl] at h1
  have hlt2 := hwv_lt u hu; have hlt1 := Nat.lt_trans (Nat.lt_succ_self _) hlt2
  refine head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <|
    dfu_ld_ar (dfu_shl1_u32 u) hlt1 (sep_rot3 hmL) <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_add rfl rfl <|
    dfu_ld_ar (dfu_shl1_u32_add1 u) hlt2 (sep_rot3 hmL) <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <|
    dfu_jnz_eq rfl rfl (fun _ => head_wp_jump rfl rfl (hSkip hui)) (fun hne => ?_)
  let offBv := (vsL.watch_vec[2 * u.toNat]'hlt1).setWidth 64
  let szBv := (vsL.watch_vec[2 * u.toNat + 1]'hlt2).setWidth 64
  have hoff : offBv.toNat = watchOff vsL.watch_vec u.toNat := by
    dsimp only [offBv]; unfold watchOff
    rw [dfu_zext64, List.getElem?_eq_getElem hlt1, Option.getD_some]
  have hsz : szBv.toNat = watchSize vsL.watch_vec u.toNat := by
    dsimp only [szBv]; unfold watchSize
    rw [dfu_zext64, List.getElem?_eq_getElem hlt2, Option.getD_some]
  have hpos : watchSize vsL.watch_vec u.toNat > 0 := Nat.pos_of_ne_zero fun h0 => by
    have hsz0 : szBv = 0#64 := BitVec.eq_of_toNat_eq (hsz.trans h0)
    exact hne (by change offBv = offBv + szBv; rw [hsz0, BitVec.add_zero])
  exact hBody hui u offBv szBv hu hoff hsz hpos

/-- Small-footprint WP soundness proof for `kissat_dense_flush_units`. -/
public theorem kissat_dense_flush_units_wp (Γ : Env)
    (hProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, denseFlushUnitsSpec a m Q X →
      Func.wp Γ kissat_dense_flush_units_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb0, hlen0, hw0, hnd0, hl0, hdm0, hm0, hQ⟩
  dsimp only [Func.wp, kissat_dense_flush_units_body]
  refine dfu_prologue_wp hProp hb0 hlen0 hw0 hnd0 hl0 hdm0 hm0 hQ fun h1 vs1 m1 hinv1 => ?_
  refine wp_while_state1 (α := BitVec 64 × FullHdr × ArrVals) (t := i64) (fun st => st.1)
    (fun st => h1.trail_end.toNat - st.1.toNat)
    (fun st ml => DfuOuterInv hp h h1 F0 F_cur vs vs1.trail R st.1 st.2.1 st.2.2 ml) ?_ ?_
  · intro _ hLoop; exact head_wp_jump rfl rfl (hLoop (h.propagated, h1, vs1) m1 hinv1)
  · intro _ st ml hinv hLoop
    dsimp only [Blocks.get]
    have hcvL_eq : st.2.1.cur_vars = h1.cur_vars :=
      hinv.2.1.1.2.1.hdr.cur_vars.trans hinv1.2.1.1.2.1.hdr.cur_vars.symm
    have hcv1_shl : (h1.cur_vars <<< (1 : Nat)).toNat = 2 * st.2.1.cur_vars.toNat := by
      rw [hcvL_eq]
      exact dfu_shl1_lt63 (Nat.lt_trans
        (Nat.lt_of_le_of_lt hinv1.2.1.1.2.2.cur_vars_le hinv1.2.1.1.2.2.max_vars_lt)
        (by decide : 2 * dimacsBound < 2 ^ 63))
    have htrL_len : st.2.2.trail.length = st.2.1.max_vars.toNat :=
      hinv.2.1.2.1 .trail (by decide)
    have hwvL_len : st.2.2.watch_vec.length = 4 * st.2.1.max_vars.toNat :=
      hinv.2.1.2.1 .watch_vec (by decide)
    refine dfu_outer_step_wp hinv.1 hcv1_shl
      (fun hui => htrL_len.symm ▸ Nat.lt_of_lt_of_le (hinv.2.2.1.1.symm ▸ hui)
        (Nat.le_trans hinv.2.1.1.2.2.trail_end_le hinv.2.1.1.2.2.cur_vars_le))
      (fun _ hu => hwvL_len.symm ▸ dfu_2u1_lt hu hinv.2.1.1.2.2.cur_vars_le)
      (by
        rcases hinv with ⟨hm, ⟨⟨_, hfrE, hbE⟩, hlenE, hwE, hndE⟩, ⟨_, hl0E, _⟩, _, _⟩
        refine hQ (st.2.1.inconsistent == 0#64) st.2.1 st.2.2 ml hfrE hbE hlenE hwE hndE hl0E
          (fun hbf => hwE.ext_sound.2 (hwE.inconsistent_sound
            (fun heq => by rw [heq] at hbf; cases hbf))) ?_
        rw [← ArrSet.congr_hdr hfrE.hdr.cfg, arrSet_carve_denseUnit_dfu]
        simpa only [DfuMemR, sep_assoc] using hm)
      (fun hui =>
        have heq := dfu_add1_lt hui
        hLoop (st.1 + 1#64, st.2.1, st.2.2) ml
          (heq ▸ dfu_sub_lt_sub (Nat.lt_succ_self st.1.toNat) (Nat.succ_le_of_lt hui))
          ⟨hinv.1, ⟨⟨heq ▸ Nat.succ_le_of_lt hui, hinv.2.1.1.2⟩, hinv.2.1.2⟩, hinv.2.2⟩)
      (fun hui unit32 offBv szBv hu_lt hoff_eq hsz_eq hsz_u => ?_)
    have hui1_eq := dfu_add1_lt hui
    have hdec : h1.trail_end.toNat - (st.1 + 1#64).toNat < h1.trail_end.toNat - st.1.toNat :=
      hui1_eq ▸ dfu_sub_lt_sub (Nat.lt_succ_self st.1.toNat) (Nat.succ_le_of_lt hui)
    have hdwL : DenseWatchesInv F_cur st.2.1.cur_vars.toNat st.2.1.arena_len.toNat
        st.2.1.wlen.toNat st.2.2.arena st.2.2.watch_vec st.2.2.watch_stk := by
      have hm := hinv.2.1.2.2.1.watches; unfold ModeWatchesInv at hm
      rwa [ite_eq_right hinv.2.2.2.1] at hm
    have hbd := hdwL.layout.bounds unit32.toNat hu_lt
    have hend_add :
        (offBv + szBv).toNat = offBv.toNat + watchSize st.2.2.watch_vec unit32.toNat := by
      have hlt64 : offBv.toNat + szBv.toNat < 2 ^ 64 := by
        rw [hoff_eq, hsz_eq]
        exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hbd hinv.2.1.1.2.2.wlen_le)
          hinv.2.1.1.2.2.wcap_lt) (by decide : 2 * dimacsBound < 2 ^ 64)
      rw [dfu_add64 hlt64, hsz_eq]
    have hend_le : (offBv + szBv).toNat ≤ st.2.1.wlen.toNat :=
      (hend_add.trans (congrArg (· + _) hoff_eq)).symm ▸ hbd
    refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × FullHdr × ArrVals)
      (fun cst => (offBv + szBv, cst.1, ()))
      (fun cst mC => DfuCompactDone hp h st.2.1 F0 F_cur vs st.2.2 R unit32 offBv (offBv + szBv)
        cst.1 cst.2.1 cst.2.2 mC) ?_ ?_
    · intro _ cst mC hd
      dsimp only [Blocks.get]
      refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
        (fun nst mN => DfuOuterInv hp h h1 F0 F_cur vs vs1.trail R (st.1 + 1#64) nst.1 nst.2 mN)
        ?_ ?_
      · intro _ nst mN hinvN
        exact head_wp_jump rfl rfl (hLoop (st.1 + 1#64, nst.1, nst.2) mN hdec hinvN)
      · intro Jnext hNext
        exact dfu_post_compact_wp Γ Q X hp st.1 (st.1 + 1#64) offBv cst.1 (offBv + szBv)
          h h1 st.2.1 cst.2.1 F0 F_cur vs st.2.2 cst.2.2 vs1.trail R unit32 Jnext ml mC hinv
          (hui1_eq ▸ Nat.succ_le_of_lt hui) hsz_u hu_lt hoff_eq
          (hend_add.trans (congrArg (· + _) hoff_eq)) hend_le hd
          fun hN vsN mN hinvN => hNext (hN, vsN) mN hinvN
    · intro Jcompact hCompact
      exact dfu_compact_wp Γ hDec Q X hp st.1 h1.cur_vars h h1 st.2.1 F0 F_cur vs st.2.2
        vs1.trail R unit32 offBv (offBv + szBv) Jcompact ml hinv hcvL_eq hu_lt hoff_eq
        hend_add hend_le fun q hC vsC mC hd => hCompact (q, hC, vsC) mC hd

end LeanQbe.T.Examples.Kissat.Proofs.Dense
