/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence XOR Pattern-Match WP Proof

Canonical `Func.wp` proof for `kissat_congruence_match_xor` against `congMatchXorSpec` using
pure `O(1)` `FC.Head` + `MemLemmas` combinators.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem mx_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem mx_sep6_eq {H A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (H ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ emp))))) ⋆ R) = (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ R) := by
  rw [sep_emp, ← sep_assoc H A1, ← sep_assoc (H ⋆ A1) A2, ← sep_assoc (H ⋆ A1 ⋆ A2) A3,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3) A4]

private def mxHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr' mclr' : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    array (t := i32) h.repr repr' ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.min_clr mclr' ⋆ R) m

section SepOps
variable {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {repr' mclr' : List (BitVec 32)}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem mx_arrSet_to_heap (hm : (Eq (h.At hp) ⋆ ArrSet h congMatchXorArrs vs ⋆ R) m) :
    mxHeap h hp vs vs.repr vs.min_clr R m := by
  dsimp only [congMatchXorArrs, ArrSet, ArrSet.sepL, List.map, arrAtom] at hm
  unfold mxHeap; exact mx_sep6_eq ▸ hm
private theorem mx_heap_to_arrSet (hm : mxHeap h hp vs repr' mclr' R m) :
    (Eq (h.At hp) ⋆ ArrSet h congMatchXorArrs ((vs.set .repr repr').set .min_clr mclr') ⋆ R) m := by
  dsimp only [congMatchXorArrs, ArrSet, ArrSet.sepL, List.map, arrAtom]
  unfold mxHeap at hm; exact mx_sep6_eq.symm ▸ hm
private theorem mx_focus_repr {H A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ R) = (A2 ⋆ (H ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ R)) := by
  rw [sep_comm (H ⋆ A1) A2, sep_assoc A2 (H ⋆ A1) A3, sep_assoc A2 (H ⋆ A1 ⋆ A3) A4,
    sep_assoc A2 (H ⋆ A1 ⋆ A3 ⋆ A4) A5, sep_assoc A2]
private theorem mx_focus_mclr {H A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ R) = (A5 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ R)) := by
  rw [sep_comm (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4) A5, sep_assoc A5]
private theorem mx_repr_out (hm : mxHeap h hp vs repr' mclr' R m) :
    (array (t := i32) h.repr repr' ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.min_clr mclr' ⋆ R)) m := by
  unfold mxHeap at hm; exact mx_focus_repr ▸ hm
private theorem mx_repr_in
    (hm : (array (t := i32) h.repr repr' ⋆ (Eq (h.At hp) ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.min_clr mclr' ⋆ R)) m) :
    mxHeap h hp vs repr' mclr' R m := by
  unfold mxHeap; exact mx_focus_repr.symm ▸ hm
private theorem mx_mclr_out (hm : mxHeap h hp vs repr' mclr' R m) :
    (array (t := i32) h.min_clr mclr' ⋆ (Eq (h.At hp) ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ array (t := i32) h.repr repr' ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆ R)) m := by
  unfold mxHeap at hm; exact mx_focus_mclr ▸ hm
private theorem mx_mclr_in
    (hm : (array (t := i32) h.min_clr mclr' ⋆ (Eq (h.At hp) ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ array (t := i32) h.repr repr' ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆ R)) m) :
    mxHeap h hp vs repr' mclr' R m := by
  unfold mxHeap; exact mx_focus_mclr.symm ▸ hm

private theorem mx_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m0 : Mem 64}
    (hm : (P ⋆ Q) m0) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m0 t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem mx_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m0 : Mem 64}
    (hm : (P ⋆ Q) m0) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m0 t a ∧ (P' ⋆ Q) (storeMem m0 t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem mx_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m0 : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m0) :
    loadVal m0 t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem mx_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m0 : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (hm : (P ⋆ array a xs) m0) :
    storeOk m0 t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m0 t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem mx_hdr_ld_base {val : BitVec 64} {off : Nat} {m0 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m0) : loadVal m0 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h.toBytes m0 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem mx_ld_hdr {val : BitVec 64} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : mxHeap h hp vs repr' mclr' R m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val :=
  mx_ld_l hm fun a => mx_ld_l a fun a => mx_ld_l a fun a => mx_ld_l a fun a =>
    mx_ld_l a fun a => mx_ld_l a (mx_hdr_ld_base hoff hs)
private theorem mx_ld_mclr {i : Nat} (hi : i < mclr'.length)
    (hm : mxHeap h hp vs repr' mclr' R m) :
    loadVal m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) = some (mclr'[i]'hi) :=
  mx_ld_l hm (mx_ld_r (by decide) hi)
private theorem mx_st_mclr {i : Nat} (v : BitVec 32) (hi : i < mclr'.length)
    (hm : mxHeap h hp vs repr' mclr' R m) :
    storeOk m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) ∧
      mxHeap h hp vs repr' (mclr'.set i v) R
        (storeMem m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  mx_st_l hm (mx_st_r (t := i32) v (by decide) hi)
private theorem mx_ld_tmp {i : Nat} (hi : i < vs.tmp_lits.length)
    (hm : mxHeap h hp vs repr' mclr' R m) :
    loadVal m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.tmp_lits[i]'hi) :=
  mx_ld_l hm fun a => mx_ld_l a (mx_ld_r (by decide) hi)
private theorem mx_ld_vals {i : Nat} (hi : i < vs.values.length)
    (hm : mxHeap h hp vs repr' mclr' R m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  mx_ld_l hm fun a => mx_ld_l a fun a => mx_ld_l a (mx_ld_r (by decide) hi)
private theorem mx_ld_scr {i : Nat} (hi : i < vs.scratch_buf.length)
    (hm : mxHeap h hp vs repr' mclr' R m) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.scratch_buf[i]'hi) :=
  mx_ld_l hm fun a => mx_ld_l a fun a => mx_ld_l a fun a => mx_ld_l a fun a =>
    mx_ld_l a (mx_ld_r (by decide) hi)
end SepOps

private theorem mx_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  subst hn; exact congrArg (base + ·) (Common.bv64_mul4_eq idx).symm
private theorem mx_addr8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]

section HeadKit
variable {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}

private theorem mx_wp_hdr {h : FullHdr} {hp val : BitVec 64} {vs : ArrVals}
    {repr' mclr' : List (BitVec 32)} {R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [i32]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : mxHeap h hp vs repr' mclr' R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl ⟨val, mx_ld_hdr hoff hs hm, hk⟩
private theorem mx_wp_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i32]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (mx_addr4 base idx hn).symm ▸ hl, hk⟩
private theorem mx_wp_ld32_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i32]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, .imm 4, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.fst, ())⟩ fun p2 => .load i32 (.var p2.fst) k) m :=
  head_wp_zext rfl (by decide) <| mx_wp_ld32 (Common.bv32_setWidth64_toNat idx) hl hk
private theorem mx_wp_ld8_z {base : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont [i32]}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var base, .var p0.fst, ())⟩ fun p1 => .load i8 (.var p1.fst) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ⟨v, (mx_addr8 base idx).symm ▸ hl, hk⟩
private theorem mx_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem mx_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem mx_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem mx_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i32]}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
end HeadKit

private theorem mx_ent_add2_j {ent j : BitVec 32} :
    (ent.setWidth 64 + 2#64 + j.setWidth 64).toNat = ent.toNat + 2 + j.toNat := by
  have h1 : (ent.setWidth 64 + 2#64).toNat = ent.toNat + 2 := by
    have hlt : ent.toNat + 2 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right ent.isLt 2) (by decide)
    rw [bv64_add_toNat (by rw [Common.bv32_setWidth64_toNat]; exact hlt),
      Common.bv32_setWidth64_toNat]; rfl
  have hlt2 : ent.toNat + 2 + j.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right ent.isLt 2) j.isLt) (by decide)
  rw [bv64_add_toNat (by rw [h1, Common.bv32_setWidth64_toNat]; exact hlt2), h1,
    Common.bv32_setWidth64_toNat]
private theorem mx_ent_add1 (ent : BitVec 32) :
    (ent.setWidth 64 + 1#64).toNat = ent.toNat + 1 := by
  have hlt : ent.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right ent.isLt 1) (by decide)
  rw [bv64_add1_toNat (by rw [Common.bv32_setWidth64_toNat]; exact hlt),
    Common.bv32_setWidth64_toNat]
private theorem mx_lt4_add1 {a : BitVec 32} {b : Nat} (hab : a.toNat < b) (hb : b ≤ 4) :
    (a + 1#32).toNat = a.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hab) hb) (by decide))
private theorem mx_lt4_add2 {a : BitVec 32} {b : Nat} (hab : a.toNat + 1 < b) (hb : b ≤ 4) :
    (a + 2#32).toNat = a.toNat + 2 :=
  Common.bv32_off_toNat 2 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hab) hb) (by decide))
private theorem mx_scr_elem {scr scr0 : List (BitVec 32)} {g_len i : Nat} {v : BitVec 32}
    (hscr_eq : ∀ idx < g_len, scr[idx]? = scr0[idx]?)
    (hi_g : i < g_len) (hi_len : i < scr.length) (h0 : scr0[i]? = some v) :
    scr[i]'hi_len = v :=
  Option.some.inj (by rw [← List.getElem?_eq_getElem hi_len, hscr_eq i hi_g, h0])

/-! ## 1. Loop Invariants & Step Helpers -/

private def mxXorEq (F_cur : List (List Nat)) (scr0 : List (BitVec 32)) (ent : Nat)
    (flip_neg ua_out j : BitVec 32) (mclr : List (BitVec 32)) : Prop :=
  ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
    ((flip_neg == 1#32) !=
      xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr))) =
    xorEvalList α (List.map BitVec.toNat (List.take j.toNat (List.drop (ent + 2) scr0)))

private def mxLoop1Inv (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (ent : Nat) (R : Mem 64 → Prop)
    (flip_neg ua_out j : BitVec 32) (mc : Mem 64) : Prop :=
  ua_out.toNat ≤ j.toNat ∧
  ∃ (repr1 mclr1 : List (BitVec 32)),
    repr1.length = 2 * h.max_vars.toNat ∧ mclr1.length = h.max_vars.toNat ∧
    CongReprInv F_cur (2 * h.cur_vars.toNat) repr1 ∧ (flip_neg = 0#32 ∨ flip_neg = 1#32) ∧
    (∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    mxXorEq F_cur scr0 ent flip_neg ua_out j mclr1 ∧ mxHeap h hp vs repr1 mclr1 R mc

private def mxDedupInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr1 mclr2 : List (BitVec 32)) (ua_out : Nat) (R : Mem 64 → Prop)
    (k w : BitVec 32) (mc : Mem 64) : Prop :=
  k.toNat ≤ ua_out ∧ w.toNat ≤ k.toNat ∧
  ∃ mclr3 : List (BitVec 32),
    mclr3.length = h.max_vars.toNat ∧
    (∀ j, k.toNat ≤ j → j < ua_out → mclr3[j]? = mclr2[j]?) ∧
    (∀ j, j < w.toNat → (mclr3[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    (∀ α, xorEvalList α (List.map BitVec.toNat
        (List.take w.toNat mclr3 ++ List.take (ua_out - k.toNat) (List.drop k.toNat mclr2))) =
      xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr2))) ∧
    mxHeap h hp vs repr1 mclr3 R mc

section LoopSteps
variable {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
  {scr0 : List (BitVec 32)} {ent : Nat} {R : Mem 64 → Prop}

private theorem mx_loop1_const_core {mword j ua_out flip_neg fn' gl r : BitVec 32}
    {repr2 mclr1 : List (BitVec 32)} {m2 : Mem 64}
    (hj_lt : j.toNat < congGateArity mword) (har_le4 : congGateArity mword ≤ 4)
    (hscr_len : ent + 2 + congGateArity mword ≤ scr0.length)
    (hgl_eq : scr0[ent + 2 + j.toNat]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hua_j : ua_out.toNat ≤ j.toNat) (hrl2 : repr2.length = 2 * h.max_vars.toNat)
    (hmcl1 : mclr1.length = h.max_vars.toNat)
    (hrepr2 : CongReprInv F_cur (2 * h.cur_vars.toNat) repr2) (hf' : fn' = 0#32 ∨ fn' = 1#32)
    (hstep : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      (fn' == 1#32) = ((flip_neg == 1#32) != evalLitVal α r.toNat))
    (hm1_lt : ∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv1 : mxXorEq F_cur scr0 ent flip_neg ua_out j mclr1)
    (hmc2 : mxHeap h hp vs repr2 mclr1 R m2) :
    mxLoop1Inv F_cur h hp vs scr0 ent R fn' ua_out (j + 1#32) m2 := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := mx_lt4_add1 hj_lt har_le4
  refine ⟨hj1 ▸ Nat.le_succ_of_le hua_j, repr2, mclr1, hrl2, hmcl1, hrepr2, hf', hm1_lt, ?_, hmc2⟩
  unfold mxXorEq; rw [hj1]
  exact mh_xorMatch_step_const (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hscr_len)
    hgl_eq heq_gl hstep hinv1

private theorem mx_loop1_pos_step {mword j ua_out flip_neg gl r : BitVec 32}
    {repr2 mclr1 : List (BitVec 32)} {m2 : Mem 64}
    (hvals : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hj_lt : j.toNat < congGateArity mword) (har_le4 : congGateArity mword ≤ 4)
    (hscr_len : ent + 2 + congGateArity mword ≤ scr0.length)
    (hgl_eq : scr0[ent + 2 + j.toNat]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hr_lt : r.toNat < 2 * h.cur_vars.toNat) (hr_vl : r.toNat < vs.values.length)
    (hsgt : BitVec.slt 0#32 (BitVec.signExtend 32 (vs.values[r.toNat]'hr_vl)))
    (hua_j : ua_out.toNat ≤ j.toNat) (hrl2 : repr2.length = 2 * h.max_vars.toNat)
    (hmcl1 : mclr1.length = h.max_vars.toNat)
    (hrepr2 : CongReprInv F_cur (2 * h.cur_vars.toNat) repr2)
    (hf1 : flip_neg = 0#32 ∨ flip_neg = 1#32)
    (hm1_lt : ∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv1 : mxXorEq F_cur scr0 ent flip_neg ua_out j mclr1)
    (hmc2 : mxHeap h hp vs repr2 mclr1 R m2) :
    mxLoop1Inv F_cur h hp vs scr0 ent R (flip_neg ^^^ 1#32) ua_out (j + 1#32) m2 := by
  have hr_dom := hvals.domain r.toNat hr_lt
  rw [List.getElem?_eq_getElem hr_vl, Option.getD_some] at hr_dom
  have hv1 : vs.values[r.toNat]?.getD 0#8 = 1#8 := by
    rw [List.getElem?_eq_getElem hr_vl, Option.getD_some]; exact (mh_sext32_sgt0_iff hr_dom).mp hsgt
  exact mx_loop1_const_core hj_lt har_le4 hscr_len hgl_eq heq_gl hua_j hrl2 hmcl1 hrepr2
    (by rcases hf1 with rfl | rfl <;> decide)
    (fun α hα => by
      rw [cg_entails_eval_true (hvals.true_sound r.toNat hr_lt hv1) hα]
      rcases hf1 with rfl | rfl <;> decide)
    hm1_lt hinv1 hmc2

private theorem mx_loop1_neg_step {mword j ua_out flip_neg gl r : BitVec 32}
    {repr2 mclr1 : List (BitVec 32)} {m2 : Mem 64}
    (hvals : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hr_lt : r.toNat < 2 * h.cur_vars.toNat) (hr_vl : r.toNat < vs.values.length)
    (hj_lt : j.toNat < congGateArity mword) (har_le4 : congGateArity mword ≤ 4)
    (hscr_len : ent + 2 + congGateArity mword ≤ scr0.length)
    (hgl_eq : scr0[ent + 2 + j.toNat]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hne0 : BitVec.signExtend 32 (vs.values[r.toNat]'hr_vl) ≠ 0#32)
    (hnsgt : BitVec.slt 0#32 (BitVec.signExtend 32 (vs.values[r.toNat]'hr_vl)) = false)
    (hua_j : ua_out.toNat ≤ j.toNat) (hrl2 : repr2.length = 2 * h.max_vars.toNat)
    (hmcl1 : mclr1.length = h.max_vars.toNat)
    (hrepr2 : CongReprInv F_cur (2 * h.cur_vars.toNat) repr2)
    (hf1 : flip_neg = 0#32 ∨ flip_neg = 1#32)
    (hm1_lt : ∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv1 : mxXorEq F_cur scr0 ent flip_neg ua_out j mclr1)
    (hmc2 : mxHeap h hp vs repr2 mclr1 R m2) :
    mxLoop1Inv F_cur h hp vs scr0 ent R flip_neg ua_out (j + 1#32) m2 := by
  have hr_dom := hvals.domain r.toNat hr_lt
  rw [List.getElem?_eq_getElem hr_vl, Option.getD_some] at hr_dom
  have hvff : vs.values[r.toNat]?.getD 0#8 = 255#8 := by
    rw [List.getElem?_eq_getElem hr_vl, Option.getD_some]
    rcases hr_dom with h0 | h1 | hff
    · exact absurd (by rw [h0]; rfl) hne0
    · exact absurd ((mh_sext32_sgt0_iff (Or.inr (Or.inl h1))).mpr h1) (by rw [hnsgt]; decide)
    · exact hff
  exact mx_loop1_const_core hj_lt har_le4 hscr_len hgl_eq heq_gl hua_j hrl2 hmcl1 hrepr2 hf1
    (fun α hα => by
      rw [cg_entails_neg_eval_false (hvals.false_sound r.toNat hr_lt hvff) hα]
      rcases hf1 with rfl | rfl <;> decide)
    hm1_lt hinv1 hmc2

private theorem mx_loop1_unassigned_step {mword j ua_out flip_neg gl r : BitVec 32}
    {repr2 mclr1 : List (BitVec 32)} {m2 : Mem 64}
    (hj_lt : j.toNat < congGateArity mword) (har_le4 : congGateArity mword ≤ 4)
    (hscr_len : ent + 2 + congGateArity mword ≤ scr0.length)
    (hgl_eq : scr0[ent + 2 + j.toNat]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hr_lt : r.toNat < 2 * h.cur_vars.toNat) (hua_j : ua_out.toNat ≤ j.toNat)
    (hua_ml : ua_out.toNat < mclr1.length)
    (hrl2 : repr2.length = 2 * h.max_vars.toNat) (hmcl1 : mclr1.length = h.max_vars.toNat)
    (hrepr2 : CongReprInv F_cur (2 * h.cur_vars.toNat) repr2)
    (hf1 : flip_neg = 0#32 ∨ flip_neg = 1#32)
    (hm1_lt : ∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv1 : mxXorEq F_cur scr0 ent flip_neg ua_out j mclr1)
    (hmc_s : mxHeap h hp vs repr2 (mclr1.set ua_out.toNat (r &&& ~~~1#32)) R m2) :
    mxLoop1Inv F_cur h hp vs scr0 ent R
      (flip_neg ^^^ (r &&& 1#32)) (ua_out + 1#32) (j + 1#32) m2 := by
  have hstep := mh_xorMatch_step_unassigned
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hscr_len) hgl_eq hua_ml heq_gl hf1 hinv1
  have hr_ev : (r &&& ~~~1#32).toNat < 2 * h.cur_vars.toNat :=
    Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hr_lt
  have hua1 : (ua_out + 1#32).toNat = ua_out.toNat + 1 :=
    mx_lt4_add1 (Nat.lt_of_le_of_lt hua_j hj_lt) har_le4
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := mx_lt4_add1 hj_lt har_le4
  refine ⟨by rw [hua1, hj1]; exact Nat.succ_le_succ hua_j, repr2,
    mclr1.set ua_out.toNat (r &&& ~~~1#32), hrl2, (List.length_set ..).trans hmcl1,
    hrepr2, hstep.1, fun k hk => ?_, by unfold mxXorEq; rw [hua1, hj1]; exact hstep.2, hmc_s⟩
  rw [hua1] at hk
  by_cases hku : k = ua_out.toNat
  · subst hku
    rw [List.getElem?_eq_getElem ((List.length_set ..).symm ▸ hua_ml), Option.getD_some,
      List.getElem_set_self]
    exact hr_ev
  · rw [List.getElem?_set_ne (Ne.symm hku)]
    exact hm1_lt k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hku)

private theorem mx_dedup_push_step {repr1 mclr2 mclr3 : List (BitVec 32)}
    {k w ua_out : BitVec 32} {mk : Mem 64}
    (hmcl2 : mclr2.length = h.max_vars.toNat) (hmcl3 : mclr3.length = h.max_vars.toNat)
    (hwk : w.toNat ≤ k.toNat) (hk_lt : k.toNat < ua_out.toNat)
    (hua_le4 : ua_out.toNat ≤ 4) (hua_m : ua_out.toNat ≤ h.max_vars.toNat)
    (htail3 : ∀ j, k.toNat ≤ j → j < ua_out.toNat → mclr3[j]? = mclr2[j]?)
    (hm2_lt : ∀ j, j < ua_out.toNat → (mclr2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm3_lt : ∀ j, j < w.toNat → (mclr3[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hxor3 : ∀ α, xorEvalList α (List.map BitVec.toNat
        (List.take w.toNat mclr3 ++
          List.take (ua_out.toNat - k.toNat) (List.drop k.toNat mclr2))) =
      xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr2)))
    (hk_m3 : k.toNat < mclr3.length)
    (hmk_s : mxHeap h hp vs repr1 (mclr3.set w.toNat (mclr3[k.toNat]'hk_m3)) R mk) :
    k.toNat < (k + 1#32).toNat ∧
      mxDedupInv h hp vs repr1 mclr2 ua_out.toNat R (k + 1#32) (w + 1#32) mk := by
  have hw_lt : w.toNat < h.max_vars.toNat :=
    Nat.lt_of_le_of_lt hwk (Nat.lt_of_lt_of_le hk_lt hua_m)
  have hpush := mh_xorMatch_dedup_push_inv hmcl3 hwk hw_lt hk_lt (hmcl2.symm ▸ hua_m) hua_m
    htail3 hxor3
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := mx_lt4_add1 hk_lt hua_le4
  have hw1 : (w + 1#32).toNat = w.toNat + 1 := mx_lt4_add1 (Nat.lt_of_le_of_lt hwk hk_lt) hua_le4
  refine ⟨hk1 ▸ Nat.lt_succ_self _, hk1 ▸ Nat.succ_le_of_lt hk_lt,
    by rw [hk1, hw1]; exact Nat.succ_le_succ hwk,
    mclr3.set w.toNat (mclr3[k.toNat]'hk_m3), (List.length_set ..).trans hmcl3,
    fun j hj1 hj2 => hpush.1 j (hk1 ▸ hj1) hj2, fun j hj => ?_, ?_, hmk_s⟩
  · rw [hw1] at hj
    by_cases hjw : j = w.toNat
    · subst hjw
      have hw_ml : w.toNat < (mclr3.set w.toNat (mclr3[k.toNat]'hk_m3)).length := by
        rw [List.length_set, hmcl3]; exact hw_lt
      rw [List.getElem?_eq_getElem hw_ml, Option.getD_some, List.getElem_set_self]
      have hk_m2 : k.toNat < mclr2.length := hmcl2.symm ▸ (Nat.lt_of_lt_of_le hk_lt hua_m)
      have hq := htail3 k.toNat (Nat.le_refl _) hk_lt
      rw [List.getElem?_eq_getElem hk_m3, List.getElem?_eq_getElem hk_m2, Option.some_inj] at hq
      rw [hq]; have hm2k := hm2_lt k.toNat hk_lt
      rwa [List.getElem?_eq_getElem hk_m2, Option.getD_some] at hm2k
    · rw [List.getElem?_set_ne (Ne.symm hjw)]
      exact hm3_lt j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjw)
  · rw [hk1, hw1]; exact hpush.2
end LoopSteps

/-! ## 2. Main WP Proof -/

public theorem kissat_congruence_match_xor_wp {Γ : Env}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec) :
    ∀ args m Q X,
      congMatchXorSpec args m Q X →
        Func.wp Γ kissat_congruence_match_xor_body args m Q X := by
  rintro ⟨hp, ent, ua, raw, _⟩ m0 Q X ⟨maxA, F_cur, h, vs, scr0, g_len, R,
    _, hmaxv, hcv_le, hscap, hlen, hvals, hrepr, hcv2, hg_le, hscr_eq, hgat, htag,
    hraw_false, hua_le, htmp_lt, hm0_raw, hQ⟩
  unfold dimacsBound at hmaxv hscap
  obtain ⟨lhs, mword, eff_arity, hlhs, hmword, hlhs_lt, hge_g, har_le, heff_le, heff_term,
    har_bv, heff_rhs, hxor_ng⟩ := mh_xorMatch_gate_facts hgat htag
  have hrl : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hml : vs.min_clr.length = h.max_vars.toNat := hlen .min_clr (by decide)
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_len : ent.toNat + 2 + congGateArity mword ≤ scr0.length := by
    have hpos : 0 < ent.toNat + 2 + congGateArity mword :=
      Nat.lt_of_lt_of_le (Nat.add_pos_right ent.toNat (by decide : 0 < 2)) (Nat.le_add_right _ _)
    have hidx_g : ent.toNat + 2 + congGateArity mword - 1 < g_len :=
      Nat.lt_of_lt_of_le (Nat.sub_lt hpos (by decide)) hge_g
    have hs := hscr_eq _ hidx_g
    rw [List.getElem?_eq_getElem (hsl.symm ▸ Nat.lt_of_lt_of_le hidx_g hg_le)] at hs
    by_cases hl : ent.toNat + 2 + congGateArity mword ≤ scr0.length
    · exact hl
    · rw [List.getElem?_eq_none (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hl))] at hs; cases hs
  have hent_g : ent.toNat < g_len :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      (Nat.le_add_right _ _)) hge_g
  have hent_sl : ent.toNat < vs.scratch_buf.length := hsl.symm ▸ Nat.lt_of_lt_of_le hent_g hg_le
  have hlhs_buf : vs.scratch_buf[ent.toNat]'hent_sl = lhs := mx_scr_elem hscr_eq hent_g hent_sl hlhs
  have hent1_g : ent.toNat + 1 < g_len :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) ent.toNat)
      (Nat.le_add_right _ _)) hge_g
  have hent1_sl : ent.toNat + 1 < vs.scratch_buf.length :=
    hsl.symm ▸ Nat.lt_of_lt_of_le hent1_g hg_le
  have hmword_buf : vs.scratch_buf[ent.toNat + 1]'hent1_sl = mword :=
    mx_scr_elem hscr_eq hent1_g hent1_sl hmword
  have hm0 : mxHeap h hp vs vs.repr vs.min_clr R m0 := mx_arrSet_to_heap hm0_raw
  have hfail : ∀ (repr' mclr' : List (BitVec 32)) (m' : Mem 64),
      repr'.length = 2 * h.max_vars.toNat → mclr'.length = h.max_vars.toNat →
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
      mxHeap h hp vs repr' mclr' R m' → Q (0xFFFFFFFF#32, ()) m' :=
    fun repr' mclr' m' hr' hmc' hinv' hm' =>
      hQ 0xFFFFFFFF#32 repr' mclr' m' hr' hmc' hinv'
        (fun hc => absurd rfl hc) (mx_heap_to_arrSet hm')
  have hfail0 : Q (0xFFFFFFFF#32, ()) m0 := hfail vs.repr vs.min_clr m0 hrl hml hrepr hm0
  have hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmaxv (by decide)) (by decide))
  refine mx_func_wp rfl ?_
  refine mx_jnz_ult (fun _ => hfail0) fun hua_ge2 => mx_jnz_ugt (fun _ => hfail0) fun hua_le4 =>
    mx_wp_hdr (off := 776) (by decide) h.slice_cur_vars hm0 <|
    mx_jnz_ult (fun _ => hfail0) fun _ => head_wp_zext rfl (by decide) <|
    mx_wp_hdr (off := 776) (by decide) h.slice_cur_vars hm0 <|
    mx_jnz_ugt (fun _ => hfail0) fun _ =>
    mx_wp_hdr (off := 920) (by decide) h.slice_scratch_buf hm0 <|
    mx_wp_hdr (off := 816) (by decide) h.slice_repr hm0 <|
    mx_wp_hdr (off := 64) (by decide) h.slice_values hm0 <|
    mx_wp_hdr (off := 136) (by decide) h.slice_tmp_lits hm0 <|
    mx_wp_hdr (off := 240) (by decide) h.slice_min_clr hm0 <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    mx_wp_ld32 (mx_ent_add1 ent) (mx_ld_scr hent1_sl hm0) <|
    head_wp_and rfl rfl <| mx_jnz_ne (fun _ => hfail0) fun hng_raw => ?_
  have hng : (mword &&& congGarbFlag) = 0#32 := hmword_buf ▸ hng_raw
  obtain ⟨heff_ge2, _, har_le4, hxor⟩ := hxor_ng hng
  have hea_eq : (vs.scratch_buf[ent.toNat + 1]'hent1_sl &&& 255#32).toNat = congGateArity mword :=
    hmword_buf.symm ▸ har_bv
  refine head_wp_and rfl rfl <| mx_jnz_ult (fun _ => hfail0) fun _ =>
    mx_jnz_ugt (fun _ => hfail0) fun _ => head_wp_zext rfl (by decide) <|
    mx_wp_hdr (off := 776) (by decide) h.slice_cur_vars hm0 <|
    mx_jnz_ugt (fun _ => hfail0) fun _ => head_wp_jnz rfl ?_ ?_
  · intro _
    refine mx_jnz_ult (fun _ => hfail0) fun hua_ar_raw => ?_
    have hua_ar : ua.toNat ≤ congGateArity mword := hea_eq ▸ hua_ar_raw
    refine wp_join0
      (fun m => m0 = m ∧ (ua.toNat < congGateArity mword →
        scr0[ent.toNat + 2 + ua.toNat]? = some 0xFFFFFFFF#32))
      (fun _ mj hmj => ?_) (fun Jp hJp => ?_)
    · rcases hmj with ⟨rfl, hua_term⟩
      refine wp_loop_inv
        (Inv := fun pj mc => pj.fst.toNat ≤ ua.toNat ∧
          (∀ idx < pj.fst.toNat,
            scr0[ent.toNat + 2 + idx]?.getD 0#32 = vs.tmp_lits[idx]?.getD 0#32) ∧ m0 = mc)
        (μ := fun pj _ => ua.toNat - pj.fst.toNat)
        (fun _ hJ => hJ (0#32, ()) m0
          ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩)
        (fun _ pj mc hst ih => ?_)
      rcases hst with ⟨hj_le, hmatch, rfl⟩
      let j := pj.fst
      refine mx_jnz_ult ?_ ?_
      · intro hj_lt
        have hj_g : ent.toNat + 2 + j.toNat < g_len :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj_lt hua_ar) _) hge_g
        have hj_sl : ent.toNat + 2 + j.toNat < vs.scratch_buf.length :=
          hsl.symm ▸ Nat.lt_of_lt_of_le hj_g hg_le
        have hj_tl : j.toNat < vs.tmp_lits.length :=
          htl.symm ▸ Nat.lt_of_lt_of_le hj_lt (Nat.le_trans hua_le hcv_le)
        refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          mx_wp_ld32 mx_ent_add2_j (mx_ld_scr hj_sl hm0) <|
          mx_wp_ld32_z (mx_ld_tmp hj_tl hm0) <| mx_jnz_ne (fun _ => hfail0) fun heq => ?_
        have hj1 : (j + 1#32).toNat = j.toNat + 1 := mx_lt4_add1 hj_lt hua_le4
        refine head_wp_add rfl rfl <| ih (j + 1#32, ()) m0
          (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
          ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt, fun idx hidx => ?_, rfl⟩
        rw [hj1] at hidx
        by_cases he : idx = j.toNat
        · subst he
          rw [← hscr_eq (ent.toNat + 2 + j.toNat) hj_g, List.getElem?_eq_getElem hj_sl,
            List.getElem?_eq_getElem hj_tl, Option.getD_some, Option.getD_some]; exact heq
        · exact hmatch idx (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) he)
      · intro hj_ge
        rw [Nat.le_antisymm hj_le hj_ge] at hmatch
        have hpost := mh_xorMatch_raw_post hcv_bd heff_ge2 heff_le hua_ar har_le4
          (Nat.le_trans (Nat.add_le_add_left hua_ar _) hscr_len)
          (htl.symm ▸ Nat.le_trans hua_le hcv_le) hua_term heff_term heff_rhs htmp_lt hmatch hxor
        refine mx_wp_ld32_z (mx_ld_scr hent_sl hm0) <| head_wp_ret rfl ?_
        rw [hlhs_buf]
        exact hQ lhs vs.repr vs.min_clr m0 hrl hml hrepr
          (fun _ => ⟨hua_ge2, hua_le4, hlhs_lt, hpost.2.2⟩) (mx_heap_to_arrSet hm0)
    · refine mx_jnz_ult ?_ fun hge =>
        hJp m0 ⟨rfl, fun hlt => absurd hlt (Nat.not_lt.mpr (hea_eq ▸ hge))⟩
      intro hua_lt
      have hu_g : ent.toNat + 2 + ua.toNat < g_len :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hea_eq ▸ hua_lt) _) hge_g
      have hu_sl : ent.toNat + 2 + ua.toNat < vs.scratch_buf.length :=
        hsl.symm ▸ Nat.lt_of_lt_of_le hu_g hg_le
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        mx_wp_ld32 mx_ent_add2_j (mx_ld_scr hu_sl hm0) <| mx_jnz_ne (fun _ => hfail0) fun heq => ?_
      dsimp only [Arg.val] at heq
      exact hJp m0 ⟨rfl, fun _ => by
        rw [← hscr_eq (ent.toNat + 2 + ua.toNat) hu_g, List.getElem?_eq_getElem hu_sl, heq]; rfl⟩
  · intro hraw_f
    have hrhs := hraw_false hraw_f; rw [hmword, Option.getD_some] at hrhs
    rw [mh_eff_eq_arity_of_all_lt hcv_bd heff_le heff_term hrhs] at hxor
    refine wp_loop_inv
      (Inv := fun p mc => p.snd.snd.fst.toNat ≤ congGateArity mword ∧
        mxLoop1Inv F_cur h hp vs scr0 ent.toNat R p.fst p.snd.fst p.snd.snd.fst mc)
      (μ := fun p _ => congGateArity mword - p.snd.snd.fst.toNat)
      (fun _ hJ => hJ (0#32, 0#32, 0#32, ()) m0
        ⟨Nat.zero_le _, Nat.zero_le _, vs.repr, vs.min_clr, hrl, hml, hrepr, Or.inl rfl,
          fun _ hh => absurd hh (Nat.not_lt_zero _), fun α _ => by simp [xorEvalList], hm0⟩)
      (fun _ p mc ⟨hj_le, hua_j, repr1, mclr1, hrl1, hmcl1, hrepr1, hf1, hm1_lt, hinv1, hmc⟩ ih1 =>
        ?_)
    let flip_neg := p.fst; let ua_out := p.snd.fst; let j := p.snd.snd.fst
    refine mx_jnz_ult ?_ ?_
    · intro hj_lt_raw
      have hj_lt : j.toNat < congGateArity mword := hea_eq ▸ hj_lt_raw
      obtain ⟨gl, hgl_eq, hgl_cv⟩ := hrhs j.toNat hj_lt
      have hj_g : ent.toNat + 2 + j.toNat < g_len :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hge_g
      have hj_sl : ent.toNat + 2 + j.toNat < vs.scratch_buf.length :=
        hsl.symm ▸ Nat.lt_of_lt_of_le hj_g hg_le
      have hgl_buf : vs.scratch_buf[ent.toNat + 2 + j.toNat]'hj_sl = gl :=
        mx_scr_elem hscr_eq hj_g hj_sl hgl_eq
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        mx_wp_ld32 mx_ent_add2_j (mx_ld_scr hj_sl hmc) <| head_wp_call rfl <| hFind _ _ _ _ ?_
      refine ⟨F_cur, 2 * h.cur_vars.toNat, repr1, _, hrepr1, hgl_buf.symm ▸ hgl_cv,
        mx_repr_out hmc, ?_⟩
      intro r repr2 m2 hrl2 hrepr2 _ hr_lt heq_gl hm2
      rw [hgl_buf] at heq_gl
      have hmc2 := mx_repr_in hm2
      have hr_vl : r.toNat < vs.values.length :=
        hvl.symm ▸ Nat.lt_of_lt_of_le hr_lt (Nat.mul_le_mul_left 2 hcv_le)
      have hj1 : (j + 1#32).toNat = j.toNat + 1 := mx_lt4_add1 hj_lt har_le4
      refine mx_wp_ld8_z (mx_ld_vals hr_vl hmc2) <| wp_join_group
        (fun p1 mj => mxLoop1Inv F_cur h hp vs scr0 ent.toNat R p1.fst p1.snd.fst (j + 1#32) mj)
        (fun _ p1 mj hinv_nxt => head_wp_add rfl rfl <| ih1 (p1.fst, p1.snd.fst, j + 1#32, ()) mj
          (by dsimp only; rw [hj1]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
          ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt, hinv_nxt⟩)
        (fun J1 hJ1 => head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
          head_wp_sext rfl (by decide) <| mx_jnz_ne ?_ ?_)
      · intro hne0
        refine wp_join_group (fun pf mj => J1 (pf.fst, ua_out, ()) mj) (fun _ _ _ h => h)
          fun Jf hJf => head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
            head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl ?_ ?_
        · intro hsgt
          exact head_wp_xor rfl rfl <| hJf _ m2 <| hJ1 _ m2 <|
            mx_loop1_pos_step hvals hj_lt har_le4 hscr_len hgl_eq heq_gl hr_lt hr_vl hsgt hua_j
              (hrl2.trans hrl1) hmcl1 hrepr2 hf1 hm1_lt hinv1 hmc2
        · intro hnsgt
          exact hJf _ m2 <| hJ1 _ m2 <|
            mx_loop1_neg_step hvals hr_lt hr_vl hj_lt har_le4 hscr_len hgl_eq heq_gl hne0 hnsgt
              hua_j (hrl2.trans hrl1) hmcl1 hrepr2 hf1 hm1_lt hinv1 hmc2
      · intro _
        have hua_ml : ua_out.toNat < mclr1.length :=
          hmcl1.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hua_j hj_lt)
            (Nat.le_trans har_le hcv_le)
        refine head_wp_and rfl rfl <| head_wp_xor rfl rfl <|
          head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_not_bits rfl <| head_wp_and rfl rfl ?_
        have hs := mx_st_mclr (r &&& ~~~1#32) hua_ml hmc2
        have ha := mx_addr4 h.min_clr (ua_out.setWidth 64) (Common.bv32_setWidth64_toNat ua_out)
        refine ⟨ha.symm ▸ hs.1, head_wp_add rfl rfl <| hJ1 _ _ <|
          mx_loop1_unassigned_step hj_lt har_le4 hscr_len hgl_eq heq_gl hr_lt hua_j hua_ml
            (hrl2.trans hrl1) hmcl1 hrepr2 hf1 hm1_lt hinv1 (ha.symm ▸ hs.2)⟩
    · intro hj_ge_raw
      unfold mxXorEq at hinv1
      rw [Nat.le_antisymm hj_le (hea_eq ▸ hj_ge_raw)] at hua_j hinv1
      have hua_le4' : ua_out.toNat ≤ 4 := Nat.le_trans hua_j har_le4
      have hua_m : ua_out.toNat ≤ h.max_vars.toNat :=
        Nat.le_trans hua_j (Nat.le_trans har_le hcv_le)
      refine mx_jnz_ult (fun _ => hfail repr1 mclr1 mc hrl1 hmcl1 hrepr1 hmc) fun _ =>
        wp_join0
          (fun m2 => ∃ mclr2 : List (BitVec 32), mclr2.length = h.max_vars.toNat ∧
            (List.take ua_out.toNat mclr2).Perm (List.take ua_out.toNat mclr1) ∧
            (∀ k, k < ua_out.toNat → (mclr2[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
            mxHeap h hp vs repr1 mclr2 R m2)
          (fun _ m2 ⟨mclr2, hmcl2, hperm, hm2_lt, hm2⟩ => ?_)
          (fun Js hJs => mx_jnz_ugt ?_ fun _ =>
            hJs mc ⟨mclr1, hmcl1, List.Perm.refl _, hm1_lt, hmc⟩)
      · refine wp_loop_inv
          (Inv := fun pk mk0 => mxDedupInv h hp vs repr1 mclr2 ua_out.toNat R pk.fst pk.snd.fst mk0)
          (μ := fun pk _ => ua_out.toNat - pk.fst.toNat)
          (fun _ hJ2 => hJ2 (0#32, 0#32, ()) m2
            ⟨Nat.zero_le _, Nat.zero_le _, mclr2, hmcl2, fun _ _ _ => rfl,
              fun _ hh => absurd hh (Nat.not_lt_zero _), fun _ => rfl, hm2⟩)
          (fun _ pk mk0 ⟨hk_le, hwk, mclr3, hmcl3, htail3, hm3_lt, hxor3, hmk⟩ ih2 => ?_)
        let k := pk.fst; let w := pk.snd.fst
        refine mx_jnz_ult ?_ ?_
        · intro hk_lt
          have hk_m3 : k.toNat < mclr3.length := hmcl3.symm ▸ Nat.lt_of_lt_of_le hk_lt hua_m
          have hw_m3 : w.toNat < mclr3.length :=
            hmcl3.symm ▸ Nat.lt_of_le_of_lt hwk (Nat.lt_of_lt_of_le hk_lt hua_m)
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := mx_lt4_add1 hk_lt hua_le4'
          refine wp_join_group
            (fun p1 mj => k.toNat < p1.fst.toNat ∧
              mxDedupInv h hp vs repr1 mclr2 ua_out.toNat R p1.fst p1.snd.fst mj)
            (fun _ p1 mj ⟨hlt', hinv2⟩ => ih2 (p1.fst, p1.snd.fst, ()) mj
              (Nat.sub_lt_sub_left hk_lt hlt') hinv2)
            (fun Jd1 hJd1 => wp_join0 (fun mj => mj = mk0)
              (fun _ mj hmj => by
                subst hmj
                refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
                  head_wp_add rfl rfl <| mx_wp_ld32_z (mx_ld_mclr hk_m3 hmk) ?_
                have hs := mx_st_mclr (mclr3[k.toNat]'hk_m3) hw_m3 hmk
                have ha := mx_addr4 h.min_clr (w.setWidth 64) (Common.bv32_setWidth64_toNat w)
                exact ⟨ha.symm ▸ hs.1, head_wp_add rfl rfl <| head_wp_add rfl rfl <| hJd1 _ _ <|
                  mx_dedup_push_step hmcl2 hmcl3 hwk hk_lt hua_le4' hua_m htail3 hm2_lt hm3_lt
                    hxor3 hk_m3 (ha.symm ▸ hs.2)⟩)
              (fun Jp hJp => head_wp_add rfl rfl <| mx_jnz_ult ?_ (fun _ => hJp mk0 rfl)))
          intro hk1_lt_raw
          have hk1_lt : k.toNat + 1 < ua_out.toNat := hk1 ▸ hk1_lt_raw
          have hk1_m3 : k.toNat + 1 < mclr3.length := hmcl3.symm ▸ Nat.lt_of_lt_of_le hk1_lt hua_m
          refine mx_wp_ld32_z (mx_ld_mclr hk_m3 hmk) <| head_wp_add rfl rfl <|
            mx_wp_ld32_z (show loadVal mk0 i32 (h.min_clr + BitVec.ofNat 64
              (i32.bytes * (k + 1#32).toNat)) = some (mclr3[k.toNat + 1]'hk1_m3) from by
                rw [hk1]; exact mx_ld_mclr hk1_m3 hmk) <|
            mx_jnz_eq ?_ (fun _ => hJp mk0 rfl)
          intro heq_p
          have hskip := mh_xorMatch_dedup_skip_inv hk1_lt (hmcl2.symm ▸ hua_m) hk1_m3 htail3
            heq_p hxor3
          have hk2 : (k + 2#32).toNat = k.toNat + 2 := mx_lt4_add2 hk1_lt hua_le4'
          refine head_wp_add rfl rfl <| hJd1 (k + 2#32, w, ()) mk0
            ⟨hk2 ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2),
              hk2 ▸ Nat.succ_le_of_lt hk1_lt,
              hk2 ▸ Nat.le_trans hwk (Nat.le_add_right k.toNat 2),
              mclr3, hmcl3, fun j hj1 hj2 => htail3 j (Nat.le_trans (Nat.le_add_right k.toNat 2)
                (hk2 ▸ hj1)) hj2, hm3_lt, hk2 ▸ hskip, hmk⟩
        · intro hk_ge
          have hk_eq : k.toNat = ua_out.toNat := Nat.le_antisymm hk_le hk_ge
          refine mx_jnz_ne (fun _ => hfail repr1 mclr3 mk0 hrl1 hmcl3 hrepr1 hmk) fun hw_eq => ?_
          have hw_nat : w.toNat = ua.toNat := congrArg BitVec.toNat hw_eq
          refine wp_loop_inv
            (Inv := fun pc mc3 => mk0 = mc3 ∧ pc.fst.toNat ≤ ua.toNat ∧
              ∀ j, j < pc.fst.toNat → mclr3[j]?.getD 0#32 = vs.tmp_lits[j]?.getD 0#32)
            (μ := fun pc _ => ua.toNat - pc.fst.toNat)
            (fun _ hJ3 => hJ3 (0#32, ()) mk0
              ⟨rfl, Nat.zero_le _, fun _ hh => absurd hh (Nat.not_lt_zero _)⟩)
            (fun _ pc mc3 hst ih3 => ?_)
          rcases hst with ⟨rfl, hjc_le, heq_jc⟩
          let jc := pc.fst
          refine mx_jnz_ult ?_ ?_
          · intro hjc_lt
            have hjc_m3 : jc.toNat < mclr3.length :=
              hmcl3.symm ▸ Nat.lt_of_lt_of_le hjc_lt (Nat.le_trans hua_le hcv_le)
            have hjc_tl : jc.toNat < vs.tmp_lits.length :=
              htl.symm ▸ Nat.lt_of_lt_of_le hjc_lt (Nat.le_trans hua_le hcv_le)
            refine mx_wp_ld32_z (mx_ld_mclr hjc_m3 hmk) <| mx_wp_ld32_z (mx_ld_tmp hjc_tl hmk) <|
              mx_jnz_ne (fun _ => hfail repr1 mclr3 mk0 hrl1 hmcl3 hrepr1 hmk) fun heq => ?_
            have hjc1 : (jc + 1#32).toNat = jc.toNat + 1 := mx_lt4_add1 hjc_lt hua_le4
            refine head_wp_add rfl rfl <| ih3 (jc + 1#32, ()) mk0
              (by dsimp only; rw [hjc1]; exact Nat.sub_lt_sub_left hjc_lt (Nat.lt_succ_self _))
              ⟨rfl, hjc1 ▸ Nat.succ_le_of_lt hjc_lt, fun j hj => ?_⟩
            rw [hjc1] at hj
            by_cases hjc : j = jc.toNat
            · subst hjc
              rw [List.getElem?_eq_getElem hjc_m3, List.getElem?_eq_getElem hjc_tl,
                Option.getD_some, Option.getD_some]; exact heq
            · exact heq_jc j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjc)
          · intro hjc_ge
            rw [Nat.le_antisymm hjc_le hjc_ge] at heq_jc
            refine mx_wp_ld32_z (mx_ld_scr hent_sl hmk) <|
              head_wp_call rfl <| hFind _ _ _ _ ?_
            refine ⟨F_cur, 2 * h.cur_vars.toNat, repr1, _, hrepr1, hlhs_buf.symm ▸ hlhs_lt,
              mx_repr_out hmk, ?_⟩
            intro lhs_rep repr' m' hrl' hrepr' _ hr_lt heq_lhs hm'
            rw [hlhs_buf] at heq_lhs
            have hdd_eq : ∀ α, xorEvalList α (List.map BitVec.toNat
                (List.take ua.toNat mclr3 ++
                  List.take (ua_out.toNat - ua_out.toNat) (List.drop ua_out.toNat mclr2))) =
                xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr2)) := fun α => by
              have hh := hxor3 α; rw [hk_eq, hw_nat] at hh; exact hh
            have hsound := mh_xorMatch_sound_post hxor heq_lhs hf1 hinv1 hperm hdd_eq
              (hmcl3.symm ▸ Nat.le_trans hua_le hcv_le)
              (htl.symm ▸ Nat.le_trans hua_le hcv_le) heq_jc hr_lt
            refine head_wp_xor rfl rfl <| head_wp_ret rfl <|
              hQ (lhs_rep ^^^ flip_neg) repr' mclr3 m' (hrl'.trans hrl1) hmcl3 hrepr'
                (fun _ => ⟨hua_ge2, hua_le4, hsound⟩) (mx_heap_to_arrSet (mx_repr_in hm'))
      · intro _
        refine head_wp_call rfl <| hSort _ _ _ _ ?_
        refine ⟨mclr1, _, hmcl1.symm ▸ hua_m, mx_mclr_out hmc, ?_⟩
        intro mclr2 m2 hmcl2 hperm _ hm2
        have hmcl2' : mclr2.length = h.max_vars.toNat := hmcl2.trans hmcl1
        refine hJs m2 ⟨mclr2, hmcl2', hperm, fun k hk => ?_, mx_mclr_in hm2⟩
        have hk_m2 : k < mclr2.length := hmcl2'.symm ▸ Nat.lt_of_lt_of_le hk hua_m
        have hmem : mclr2[k]'hk_m2 ∈ List.take ua_out.toNat mclr2 := by
          have ht : (List.take ua_out.toNat mclr2)[k]'(by
              rw [List.length_take]; exact Nat.lt_min.mpr ⟨hk, hk_m2⟩) = mclr2[k]'hk_m2 :=
            List.getElem_take
          rw [← ht]; exact List.getElem_mem _
        obtain ⟨idx, hidx1, hidx2⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mp hmem)
        simp only [List.length_take, List.getElem_take] at hidx1 hidx2
        rw [List.getElem?_eq_getElem hk_m2, Option.getD_some, ← hidx2]
        have q := hm1_lt idx (Nat.lt_min.mp hidx1).1
        rwa [List.getElem?_eq_getElem (Nat.lt_min.mp hidx1).2, Option.getD_some] at q

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
