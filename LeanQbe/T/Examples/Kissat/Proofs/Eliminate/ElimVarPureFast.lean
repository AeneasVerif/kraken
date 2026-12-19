/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.ElimVarResHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Src.Eliminate
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Pure-Literal Fast-Path WP Proof for `kissat_eliminate_variable`
(`Proofs.Eliminate.ElimVarPureFast`)

Zero public `Src.*` imports, zero `Proof.*` imports, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Definition LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 0. Pure Bounds, Address, Separation & `O(1)` Head-Step Kit -/

section Kit
private theorem ev_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ev_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ev_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ev_shl1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
  have hx : 2 * x.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) (by decide)
  rw [BitVec.toNat_shiftLeft, ev_z64, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt hx]
private theorem ev_shl1_add1_u32 (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  have hx : 2 * x.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) 1)
      (by decide)
  rw [ev_add64 (by rw [ev_shl1_u32]; exact hx), ev_shl1_u32]; rfl
private theorem ev_u32_add3_j (cr j : BitVec 32) :
    (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat = cr.toNat + 3 + j.toNat := by
  have h1 : cr.toNat + 3 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right cr.isLt 3) (by decide)
  have h1e : (cr.setWidth 64 + 3#64).toNat = cr.toNat + 3 := by
    rw [ev_add64 (by rw [ev_z64]; exact h1), ev_z64]; rfl
  have h2 : cr.toNat + 3 + j.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right cr.isLt 3) j.isLt) (by decide)
  rw [ev_add64 (by rw [h1e, ev_z64]; exact h2), h1e, ev_z64]
private theorem ev_u32_add2 (cr : BitVec 32) : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
  have h1 : cr.toNat + 2 < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_right cr.isLt 2) (by decide)
  rw [ev_add64 (by rw [ev_z64]; exact h1), ev_z64]; rfl
private theorem ev_2x_add1_lt {a b : Nat} (h : a < 2 * b) : 2 * a + 1 < 4 * b :=
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact h1)
private theorem ev_sub_succ {n k : Nat} (h : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self k)
private theorem ev_sub_add2 {n k : Nat} (h : k < n) : n - (k + 2) < n - k :=
  Nat.sub_lt_sub_left h (Nat.lt_add_of_pos_right (by decide : 0 < 2))
private theorem ev_addr32 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm, hn]; rfl
private theorem ev_addr8 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, ← hn,
      Nat.mod_eq_of_lt idx.isLt]
private theorem ev_bveHeapIdx_lt {h : FullHdr} (hge : 2048 ≤ h.scratch_cap.toNat) :
    bveHeapIdx h < h.scratch_cap.toNat := by
  unfold bveHeapIdx; by_cases h16 : 16384 ≤ h.scratch_cap.toNat
  · rw [ite_eq_left h16]; exact Nat.lt_of_lt_of_le (by decide : 4133 < 16384) h16
  · rw [ite_eq_right h16]; exact Nat.lt_of_lt_of_le (by decide : 1059 < 2048) hge
private theorem ev_load_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem ev_store_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (P ⋆ Q) m)
    (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let h1 := hs hp
  ⟨storeOk_frame hm h1.1, sep_eq_subst h1.2 (storeMem_frame hm h1.1 v)⟩
private theorem ev_load_hdr_cell {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : Eq (h.At hp) m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hsp := bytes_slice hp h.toBytes off 8 ((FullHdr.toBytes_length h).symm ▸ hoff)
    ((FullHdr.toBytes_length h).symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1
  exact loadVal_cell64 hm1
private theorem ev_store_hdr_cell {h h' : FullHdr} {hp : BitVec 64} {off : Nat} {v0 v : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hh : Eq (h.At hp) m1) :
    storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h'.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hlen := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit
  rw [hslice] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1
  have hs := store_cell64 v hm1
  refine ⟨hs.1, ?_⟩; show bytes hp h'.toBytes _
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit]; exact hs.2
private theorem ev_arr_carve1 {h : FullHdr} {vs : ArrVals} (a : ArrayFieldTag)
    (hsub : [a] ⊆ elimVarArrs) :
    ArrSet h elimVarArrs vs =
      (arrAtom h a vs ⋆ ArrSet h (elimVarArrs.filter (· ∉ [a])) vs) := by
  rw [ArrSet.carve [a] hsub elimVarArrs_nodup (List.Pairwise.cons (fun _ h => nomatch h) .nil),
    ArrSet.cons, ArrSet.nil, sep_emp]
private theorem ev_mem_carve1 {F : ElimExtraFrame} {hp base : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (a : ArrayFieldTag) (hsub : [a] ⊆ elimVarArrs)
    (ha : arrAtom h a vs = array (t := a.elemTy) base (vs a))
    (hm : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs ⋆ F hp h ⋆ R) m) :
    (array (t := a.elemTy) base (vs a) ⋆ (Eq (h.At hp) ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ [a])) vs ⋆ (F hp h ⋆ R)))) m := by
  have h1 := ev_sep_lr4.mpr hm
  rw [ev_arr_carve1 a hsub, ha, sep_assoc (array (t := a.elemTy) base (vs a)) _ (F hp h ⋆ R),
    ← sep_assoc (Eq (h.At hp)) (array (t := a.elemTy) base (vs a)),
    sep_comm (Eq (h.At hp)) (array (t := a.elemTy) base (vs a)),
    sep_assoc (array (t := a.elemTy) base (vs a)) (Eq (h.At hp))] at h1
  exact h1
private theorem ev_mem_uncarve1 {F : ElimExtraFrame} {hp base : BitVec 64} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (a : ArrayFieldTag) (hsub : [a] ⊆ elimVarArrs)
    (xs : List (Val a.elemTy))
    (ha : arrAtom h a (vs.set a xs) = array (t := a.elemTy) base xs)
    (hm : (array (t := a.elemTy) base xs ⋆ (Eq (h.At hp) ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ [a])) vs ⋆ (F hp h ⋆ R)))) m) :
    (Eq (h.At hp) ⋆ ArrSet h elimVarArrs (vs.set a xs) ⋆ F hp h ⋆ R) m := by
  rw [← sep_assoc (array (t := a.elemTy) base xs) (Eq (h.At hp)),
    sep_comm (array (t := a.elemTy) base xs) (Eq (h.At hp)),
    sep_assoc (Eq (h.At hp)) (array (t := a.elemTy) base xs)] at hm
  have hnm : a ∉ elimVarArrs.filter (· ∉ [a]) := fun hmem =>
    absurd (List.mem_singleton.mpr rfl) (of_decide_eq_true (List.mem_filter.mp hmem).2)
  have hrest : ArrSet h (elimVarArrs.filter (· ∉ [a])) vs =
      ArrSet h (elimVarArrs.filter (· ∉ [a])) (vs.set a xs) :=
    (ArrSet.set_of_not_mem hnm xs).symm
  rw [hrest, ← ha, ← sep_assoc (arrAtom h a (vs.set a xs)), ← ev_arr_carve1 a hsub] at hm
  exact ev_sep_lr4.mp hm
private theorem ev_recarve_pure {F : ElimExtraFrame} {hp : BitVec 64} {h h' : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (ar' wv' ws' : List (BitVec 32))
    (hm : (Eq (h'.At hp) ⋆ (ArrSet h elimVarArrs
      (((vs.set .arena ar').set .watch_vec wv').set .watch_stk ws') ⋆ (F hp h ⋆ R))) m) :
    (Eq (h'.At hp) ⋆ (array (t := i32) h.arena ar' ⋆ (array (t := i32) h.watch_vec wv' ⋆
      (array (t := i32) h.watch_stk ws' ⋆
        (ArrSet h (elimVarArrs.filter (· ∉ evPureArrs)) vs ⋆ (F hp h ⋆ R)))))) m := by
  have hrest : ArrSet h (elimVarArrs.filter (· ∉ evPureArrs))
      (((vs.set .arena ar').set .watch_vec wv').set .watch_stk ws') =
      ArrSet h (elimVarArrs.filter (· ∉ evPureArrs)) vs :=
    (ArrSet.set_of_not_mem (as := elimVarArrs.filter (· ∉ evPureArrs)) (a := .watch_stk)
      (by decide) ws').trans
      ((ArrSet.set_of_not_mem (as := elimVarArrs.filter (· ∉ evPureArrs)) (a := .watch_vec)
        (by decide) wv').trans
        (ArrSet.set_of_not_mem (as := elimVarArrs.filter (· ∉ evPureArrs)) (a := .arena)
          (by decide) ar'))
  rw [ArrSet.carve (h := h) evPureArrs (by decide) elimVarArrs_nodup (by decide), hrest] at hm
  dsimp only [evPureArrs] at hm
  rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm
  dsimp only [arrAtom] at hm
  have ha1 : (((vs.set .arena ar').set .watch_vec wv').set .watch_stk ws').arena = ar' := by
    cases vs; rfl
  have ha2 : (((vs.set .arena ar').set .watch_vec wv').set .watch_stk ws').watch_vec = wv' := by
    cases vs; rfl
  have ha3 : (((vs.set .arena ar').set .watch_vec wv').set .watch_stk ws').watch_stk = ws' := by
    cases vs; rfl
  rw [ha1, ha2, ha3, sep_assoc _ _ (F hp h ⋆ R), sep_assoc (array (t := i32) h.arena ar'),
    sep_assoc (array (t := i32) h.watch_vec wv')] at hm
  exact hm
private theorem ev_recarve_ext {F : ElimExtraFrame} {hp : BitVec 64} {h h' : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (ext' : List (BitVec 32))
    (hm : (Eq (h'.At hp) ⋆ (ArrSet h elimVarArrs (vs.set .extend_stk ext') ⋆ (F hp h ⋆ R))) m) :
    (Eq (h'.At hp) ⋆ (array (t := i32) h.extend_stk ext' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evExtArrs)) vs ⋆ (F hp h ⋆ R)))) m := by
  have hrest := ArrSet.set_of_not_mem (h := h) (as := elimVarArrs.filter (· ∉ evExtArrs))
    (vs := vs) (a := .extend_stk) (by decide) ext'
  rw [ArrSet.carve (h := h) evExtArrs (by decide) elimVarArrs_nodup (by decide), hrest] at hm
  dsimp only [evExtArrs] at hm
  rw [ArrSet.cons, ArrSet.nil, sep_emp] at hm; dsimp only [arrAtom] at hm
  have ha : (vs.set .extend_stk ext').extend_stk = ext' := by cases vs; rfl
  rw [ha, sep_assoc _ _ (F hp h ⋆ R)] at hm; exact hm

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem ev_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ev_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ev_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ev_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ev_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem ev_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, ev_load_l hm fun hh => ev_load_hdr_cell hoff hslice hh, hk⟩
private theorem ev_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m :=
  head_wp_add rfl rfl (
    let hs := ev_store_l (v := v.val) hm fun hh => ev_store_hdr_cell hoff hslice hupd hh
    ⟨hs.1, hk _ hs.2⟩)
private theorem ev_ld32_arr {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {R : Mem 64 → Prop} {k : BitVec 32 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl <|
    head_wp_load (addr := base + idx * 4#64) rfl
      ((ev_addr32 base idx hn).symm ▸ loadVal_array (by decide) hlt hm) hk
private theorem ev_st32_arr {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .store (t := i32) v (.var p.1) k)
      m := by
  refine head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx * 4#64) rfl rfl ?_
  have hst := store_array v.val (by decide) hlt hm
  rw [← ev_addr32 base idx hn] at hst; exact ⟨hst.1, hk _ hst.2⟩
private theorem ev_ld8_arr {base idx : BitVec 64} {xs : List (BitVec 8)} {n : Nat}
    {R : Mem 64 → Prop} {k : BitVec 8 → Expr Val Cont [i64]} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add (va := base) (vb := idx) rfl rfl <|
    head_wp_load (addr := base + idx) rfl
      ((ev_addr8 base idx hn).symm ▸ loadVal_array (by decide) hlt hm) hk
end HeadKit
end Kit

/-! ## 1. Scalar Update & Ternary Control Shorthands -/

public theorem ev_set_oom {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hm' : (Eq ((h.set_oom 1#64).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_oom 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

public theorem ev_set_bve_cnt {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_bve_cnt v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_bve_cnt v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

public theorem ev_set_res_sz {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64}
    (hm' : (Eq ((h.set_res_sz v).At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R (h.set_res_sz v) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

public theorem ev_set_res_sz_inc {F : ElimExtraFrame} (hF : ElimFrameOk F) {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {v : BitVec 64} (huns : (cnfOfClauses F_cur).Unsat)
    (hm' : (Eq (((h.set_res_sz v).set_inconsistent 1#64).At hp) ⋆
      (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R ((h.set_res_sz v).set_inconsistent 1#64) vs m' :=
  elimVar_set_scalar hF hs rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => huns)
    (Nat.le_refl _) rfl rfl hs.cap.extend_len_le hs.cap.tmp_len_le rfl rfl rfl hm'

public theorem wp_ternary_u32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t f : BitVec 32) (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b) (Expr.jump Js.fst (Arg.imm t, ()))
          (Expr.jump Js.fst (Arg.imm f, ()))) m :=
  wp_join_state1 (t := i32) (α := Unit) (fun _ => if b then t else f) (fun _ m' => m' = m)
    (fun _ _ _ hm' => by subst hm'; rw [Blocks.get_here]; exact hk)
    (fun _ hJ => head_wp_jnz (vc := b) rfl
      (fun ht => head_wp_jump rfl (by change (t, ()) = _; rw [ht]; rfl) (hJ () m rfl))
      (fun hf => head_wp_jump rfl (by change (f, ()) = _; rw [hf]; rfl) (hJ () m rfl)))

public theorem wp_ternary_u64_zext {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (b : Bool) (t : BitVec 32) (f : BitVec 64) (k : Tup Val [i64] → Expr Val Cont [i64])
    (hk : wp Γ Q X (k (if b then t.setWidth 64 else f, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i64]]) => Blocks.cons k Blocks.nil) fun Js =>
        Expr.jnz (Arg.var b)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm t, ()) }
            fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
          (Expr.jump Js.fst (Arg.imm f, ()))) m :=
  wp_join_state1 (t := i64) (α := Unit) (fun _ => if b then t.setWidth 64 else f)
    (fun _ m' => m' = m)
    (fun _ _ _ hm' => by subst hm'; rw [Blocks.get_here]; exact hk)
    (fun _ hJ => head_wp_jnz (vc := b) rfl
      (fun ht => head_wp_zext rfl (by decide) <|
        head_wp_jump rfl (by change (t.setWidth 64, ()) = _; rw [ht]; rfl) (hJ () m rfl))
      (fun hf => head_wp_jump rfl (by change (f, ()) = _; rw [hf]; rfl) (hJ () m rfl)))

public theorem wp_ternary_u32_load_sc {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} (hm : (Eq (h.At hp) ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont [i64])
    (hk : wp Γ Q X
      (k (if BitVec.ule 16384#64 h.scratch_cap then 4133#32 else 1059#32, ())) m) :
    wp Γ Q X
      (Expr.group (fun (_Js : Tup Cont [[i32]]) => Blocks.cons k Blocks.nil) fun Js_h =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp, Arg.imm 928, ())) fun p_sc =>
        Expr.load i64 (Arg.var p_sc.fst) fun ld_sc =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool rfl)
          (Arg.var ld_sc, Arg.imm 16384, ())) fun p_scmp =>
        Expr.jnz (Arg.var p_scmp.fst) (Expr.jump Js_h.fst (Arg.imm 4133, ()))
          (Expr.jump Js_h.fst (Arg.imm 1059, ()))) m :=
  wp_join_state1 (t := i32) (α := Unit)
    (fun _ => if BitVec.ule 16384#64 h.scratch_cap then 4133#32 else 1059#32)
    (fun _ m' => m' = m)
    (fun _ _ _ hm' => by subst hm'; rw [Blocks.get_here]; exact hk)
    (fun _ hJ => ev_ld_hdr (by decide) h.slice_scratch_cap hm <|
      head_wp_cmp_uge (va := h.scratch_cap) (vb := 16384#64) rfl rfl <|
      head_wp_jnz (vc := BitVec.ule 16384#64 h.scratch_cap) rfl
        (fun ht => head_wp_jump rfl (by change (4133#32, ()) = _; rw [ht]; rfl) (hJ () m rfl))
        (fun hf => head_wp_jump rfl (by change (1059#32, ()) = _; rw [hf]; rfl) (hJ () m rfl)))

/-! ## 2. Clause-Count & Flag/Scratch Updates -/

@[expose] public def evArenaArrs : List ArrayFieldTag := [.arena]
@[expose] public def evValsArrs : List ArrayFieldTag := [.values]
@[expose] public def evFlArrs : List ArrayFieldTag := [.flags]

public theorem evArenaArrs_sub : evArenaArrs ⊆ elimVarArrs := by decide
public theorem evArenaArrs_nodup : evArenaArrs.Nodup := by decide
public theorem evValsArrs_sub : evValsArrs ⊆ elimVarArrs := by decide
public theorem evValsArrs_nodup : evValsArrs.Nodup := by decide
public theorem evFlArrs_sub : evFlArrs ⊆ elimVarArrs := by decide
public theorem evFlArrs_nodup : evFlArrs.Nodup := by decide

public theorem elimVar_call_dec_clause {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {hdr : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [] → Expr Val Cont [i64]}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (hD : FullHdr) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hD vs m' →
      hD.cur_vars = h.cur_vars → hD.arena_len = h.arena_len →
      hD.scratch_cap = h.scratch_cap → hD.extend_len = h.extend_len →
      hD.extend_cap = h.extend_cap → hD.CfgEq h →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "kissat_dec_clause_count"
      (Arg.var hp, Arg.var hdr, ()) k) m := by
  refine wp_call_of_spec _ _ (hDec (hp, hdr, ()) m _ _ ?_)
  have hmem : (Eq (h.At hp) ⋆ F hp h ⋆ (ArrSet h elimVarArrs vs ⋆ R)) m := by
    have hm := hs.mem
    rw [sep_assoc (Eq (h.At hp) ⋆ ArrSet h elimVarArrs vs) (F hp h) R,
      sep_comm (Eq (h.At hp)) (ArrSet h elimVarArrs vs),
      sep_assoc (ArrSet h elimVarArrs vs) (Eq (h.At hp)) (F hp h ⋆ R),
      ← sep_assoc (Eq (h.At hp)) (F hp h) R,
      sep_comm (ArrSet h elimVarArrs vs),
      sep_assoc (Eq (h.At hp) ⋆ F hp h) R (ArrSet h elimVarArrs vs),
      sep_comm R (ArrSet h elimVarArrs vs)] at hm
    exact hm
  refine ⟨h, ArrSet h elimVarArrs vs ⋆ R, hmem, fun m' hm' => ?_⟩
  let hD := decClauseCountHdr h hdr
  have hcases : (h.CfgEq hD ∧ hD.cur_vars = h.cur_vars ∧ hD.arena_len = h.arena_len ∧
      hD.wlen = h.wlen ∧ hD.trail_end = h.trail_end ∧ hD.propagated = h.propagated ∧
      hD.cur_level = h.cur_level ∧ hD.dense_mode = h.dense_mode ∧
      hD.inconsistent = h.inconsistent ∧ hD.fuel = h.fuel ∧ hD.min_clr_len = h.min_clr_len ∧
      hD.delayed_len = h.delayed_len ∧ hD.extend_len = h.extend_len ∧ hD.tmp_len = h.tmp_len ∧
      hD.d.cur = h.d.cur ∧ hD.d.val = h.d.val ∧
      hD.first_reducible = h.first_reducible) := by
    dsimp only [hD, decClauseCountHdr]
    by_cases h1 : (hdr &&& 0x00080000#32) ≠ 0#32
    · rw [ite_eq_left h1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right h1]; by_cases h2 : (hdr &&& 0x00400000#32) ≠ 0#32
      · rw [ite_eq_left h2]; by_cases h3 : 0#64 < h.num_redundant
        · rw [ite_eq_left h3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right h3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl⟩
      · rw [ite_eq_right h2]; by_cases h3 : 0#64 < h.num_irred
        · rw [ite_eq_left h3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right h3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl⟩
  rcases hcases with
    ⟨hcfg, hcv, hal, hwl, hte, hpr, hcl, hdm, hinc, hfu, hmcl, hdel, hel, htl, hdc, hdv, hfr⟩
  have hm4 : (Eq (hD.At hp) ⋆ (ArrSet h elimVarArrs vs ⋆ (F hp h ⋆ R))) m' := by
    rw [← hF hp h hD hcfg] at hm'
    rw [sep_assoc (Eq (hD.At hp)) (F hp h) (ArrSet h elimVarArrs vs ⋆ R),
      sep_comm (F hp h) (ArrSet h elimVarArrs vs ⋆ R),
      sep_assoc (ArrSet h elimVarArrs vs) R (F hp h),
      sep_comm R (F hp h)] at hm'
    exact hm'
  have hsc : hD.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hec : hD.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hmv : hD.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  exact hK hD m'
    (elimVar_set_scalar hF hs hcfg hcv hal hwl hte hpr hcl hdm
      (fun hi => hs.wit.inconsistent_sound (hinc ▸ hi)) (hfu.symm ▸ Nat.le_refl _)
      hmcl hdel (by rw [hel, hec]; exact hs.cap.extend_len_le)
      (by rw [htl, hmv]; exact hs.cap.tmp_len_le)
      hdc hdv hfr hm4)
    hcv hal hsc hel hec hcfg.symm

private theorem ev_inv_set_meta {F : ElimExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m) {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hlen : xs.length = expectedArrLen h a) (hw : CoreWitnessInv F0 F_cur h (vs.set a xs))
    (hlm : LitMarksClear h.max_vars.toNat (vs.set a xs).lit_mark)
    (htmk : TmkZeroArr (vs.set a xs).tarjan_mark h.cur_vars.toNat)
    (hnd : ArenaVarsNodup h.arena_len.toNat (vs.set a xs).arena)
    (href : ∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs (vs.set a xs).arena h.arena_len.toNat)
    (hgu : (vs.set a xs).glue_used[23]? = vs0.glue_used[23]?)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs (vs.set a xs) ⋆ F hp h ⋆ R) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h (vs.set a xs) m' :=
  ⟨hs.frame, hs.bounds, hs.cap, elim_arrLensOk_set hs.lens a xs hlen, hw, hlm, htmk, hnd, href,
    hs.dense, hgu, hm'⟩

public theorem ev_set_fl_elim_c {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {fl' : List (BitVec 32)} (hfl : fl'.length = vs.flags.length)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evFlArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with flags := fl' } m' :=
  ev_inv_set_meta hs (a := .flags) (hfl.trans (hs.lens .flags (by decide)))
    (coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl) hs.lm hs.tmk hs.nodup hs.refs_mono hs.gu23
    (ev_mem_uncarve1 .flags (by decide) fl' rfl
      (by rw [← sep_assoc, sep_comm (Eq (h.At hp)), sep_assoc] at hm'; exact hm'))

public theorem ev_set_scr_hidx {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {scr' : List (BitVec 32)} (hscr : scr'.length = vs.scratch_buf.length)
    (hm' : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr' ⋆
      (ArrSet h (elimVarArrs.filter (· ∉ evScrArrs)) vs ⋆ (F hp h ⋆ R)))) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with scratch_buf := scr' } m' :=
  ev_inv_set_meta hs (a := .scratch_buf) (hscr.trans (hs.lens .scratch_buf (by decide)))
    (coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl) hs.lm hs.tmk hs.nodup hs.refs_mono hs.gu23
    (ev_mem_uncarve1 .scratch_buf (by decide) scr' rfl
      (by rw [← sep_assoc, sep_comm (Eq (h.At hp)), sep_assoc] at hm'; exact hm'))

private theorem ev_set_ws2 {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m m' : Mem 64} (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    {ws2' : List (BitVec 32)} (hws2 : ws2'.length = 2 * h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h elimVarArrs { vs with work_stk2 := ws2' } ⋆ F hp h ⋆ R) m') :
    ElimVarInv F F0 F_cur hp h0 vs0 R h { vs with work_stk2 := ws2' } m' :=
  ev_inv_set_meta hs (a := .work_stk2) hws2
    (coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl) hs.lm hs.tmk hs.nodup hs.refs_mono hs.gu23 hm'

/-! ## 3. Sub-Block Expressions Extracted via `c0_subexpr!` -/

c0_subexpr! evPureFastSub from kissat_eliminate_variable_body at
  [to_jnz, jnzF, to_group, body 0, body 0, body 0, body 0, body 0, body 0, body 0,
   to_group, body 0]
private c0_subexpr! evPureLoopSub from evPureFastSub at
  [to_jnz, jnzF, body 0, to_group, body 0, to_group]
private c0_subexpr! evPureClearDeactSub from evPureLoopSub at [body 0, to_jnz, jnzF]
private c0_subexpr! evPureBinBranchSub from evPureLoopSub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]
private c0_subexpr! evPureOccBranchSub from evPureLoopSub at
  [body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]
private c0_subexpr! evPureMarkPushSub from evPureBinBranchSub at
  [to_group, entry, to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, entry]
private c0_subexpr! evPureOccMarkLoopSub from evPureOccBranchSub at
  [entry, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_group]

@[expose] public noncomputable def evPureFastExpr (p : Tup Val [i64, i32])
    (wvec vals scr : BitVec 64) (pl nl nn : BitVec 32) : Expr Val Cont [i64] :=
  evPureFastSub p.fst p.snd.fst scr vals wvec pl nl nn

/-! ## 4. Mark-Push & Clause-Literal Loop Sub-Proofs -/

private theorem ev_pure_mark_push_wp {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v ov hidx : BitVec 32} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hscap_ge : 2048 ≤ h.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h)
    (hhlen_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hK : ∀ (vs' : ArrVals) (m' : Mem 64), ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      (∀ i < h.scratch_cap.toNat, i ≠ bveHeapIdx h → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.group (fun _Js => Blocks.cons k Blocks.nil) fun Js =>
      evPureMarkPushSub hp v h.scratch_buf h.values h.flags h.cur_vars hidx ov Js) m := by
  refine wp_join0 (fun m' => ∃ vs' : ArrVals, ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' ∧
    vs'.arena = vs.arena ∧ vs'.values = vs.values ∧ vs'.watch_vec = vs.watch_vec ∧
    vs'.watch_stk = vs.watch_stk ∧
    (∀ i < h.scratch_cap.toNat, i ≠ bveHeapIdx h → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) ∧
    (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat) ?_ ?_
  · rintro _ m' ⟨vs', hs', har', hval', hwv', hws', hscr_oth, hhi'⟩
    rw [Blocks.get_here]; exact hK vs' m' hs' har' hval' hwv' hws' hscr_oth hhi'
  · intro J hJ
    have hnoop : J () m := hJ m ⟨vs, hs, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, hhlen_ok⟩
    have hfl_len : vs.flags.length = h.max_vars.toNat := hs.lens .flags (by decide)
    have hval_len : vs.values.length = 2 * h.max_vars.toNat := hs.lens .values (by decide)
    have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hs.lens .scratch_buf (by decide)
    have hhidx_lt : hidx.toNat < h.scratch_cap.toNat := hhidx_eq.symm ▸ ev_bveHeapIdx_lt hscap_ge
    have hm_fl : (array (t := i32) h.flags vs.flags ⋆ _) m :=
      ev_mem_carve1 .flags (by decide) rfl hs.mem
    have hm_val : (array (t := i8) h.values vs.values ⋆ _) m :=
      ev_mem_carve1 .values (by decide) rfl hs.mem
    refine head_wp_zext (va := ov) rfl (by decide) <|
      ev_jnz_ult (va := ov.setWidth 64) (vb := h.cur_vars) rfl rfl (fun hov_lt' => ?_)
        (fun _ => head_wp_jump rfl rfl hnoop)
    have hov_lt : ov.toNat < h.cur_vars.toNat := ev_z64 ov ▸ hov_lt'
    have hov_fl : ov.toNat < vs.flags.length :=
      hfl_len.symm ▸ Nat.lt_of_lt_of_le hov_lt hs.bounds.cur_vars_le
    have hov_val : 2 * ov.toNat < vs.values.length := hval_len.symm ▸
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hov_lt hs.bounds.cur_vars_le) Nat.zero_lt_two
    refine ev_jnz_ne (va := ov) (vb := v) rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl hnoop)
    refine head_wp_zext (va := ov) rfl (by decide) <| ev_ld32_arr (ev_z64 ov) hov_fl hm_fl <|
      head_wp_and rfl rfl <| ev_jnz_ne rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hnoop)
    refine head_wp_zext (va := ov) rfl (by decide) <| ev_ld32_arr (ev_z64 ov) hov_fl hm_fl <|
      head_wp_and rfl rfl <| ev_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hnoop)
    refine head_wp_zext (va := ov) rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm (va := ov.setWidth 64) rfl rfl <|
      ev_ld8_arr (ev_shl1_u32 ov) hov_val hm_val <|
      head_wp_trunc (va := 0#32) rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_sext (va := 0#8) rfl (by decide) <|
      ev_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hnoop)
    let fl1 := vs.flags.set ov.toNat ((vs.flags[ov.toNat]'hov_fl) ||| 16#32)
    refine head_wp_zext (va := ov) rfl (by decide) <|
      head_wp_mul (va := ov.setWidth 64) (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <|
      head_wp_zext (va := ov) rfl (by decide) <| ev_ld32_arr (ev_z64 ov) hov_fl hm_fl <|
      head_wp_or rfl rfl ?_
    have hst_fl := store_array (t := i32) ((vs.flags[ov.toNat]'hov_fl) ||| 16#32) (by decide) hov_fl
      hm_fl
    rw [← ev_addr32 h.flags (ov.setWidth 64) (ev_z64 ov)] at hst_fl
    refine head_wp_store rfl rfl hst_fl fun mF hmF => ?_
    have hsF : ElimVarInv F F0 F_cur hp h0 vs0 R h (vs.set .flags fl1) mF :=
      ev_inv_set_meta hs (a := .flags) (List.length_set.trans hfl_len)
        (coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
          rfl rfl rfl rfl rfl rfl rfl rfl rfl) hs.lm hs.tmk hs.nodup hs.refs_mono hs.gu23
        (ev_mem_uncarve1 .flags (by decide) fl1 rfl hmF)
    have hmF_scr : (array (t := i32) h.scratch_buf (vs.set .flags fl1).scratch_buf ⋆ _) mF :=
      ev_mem_carve1 .scratch_buf (by decide) rfl hsF.mem
    have hidx_len : hidx.toNat < (vs.set .flags fl1).scratch_buf.length :=
      hscr_len.symm ▸ hhidx_lt
    have hhlenF : (((vs.set .flags fl1).scratch_buf[hidx.toNat]'hidx_len).setWidth 64).toNat ≤
        h.cur_vars.toNat := by
      rw [ev_z64]; change (vs.scratch_buf[hidx.toNat]'(hscr_len.symm ▸ hhidx_lt)).toNat ≤ _
      rw [← hhidx_eq] at hhlen_ok
      rwa [List.getElem?_eq_getElem (hscr_len.symm ▸ hhidx_lt), Option.getD_some] at hhlen_ok
    refine head_wp_zext (va := hidx) rfl (by decide) <|
      head_wp_mul (va := hidx.setWidth 64) (vb := 4#64) rfl rfl <|
      head_wp_add rfl rfl <| head_wp_zext (va := hidx) rfl (by decide) <|
      ev_ld32_arr (ev_z64 hidx) hidx_len hmF_scr <| head_wp_zext rfl (by decide) <|
      elimVar_call_heap_push hPush hsF hhlenF fun hlen1 vs1 m1 hle1 hs1 har1 hval1 hscr1 hwv1
        hws1 _ => ?_
    have hscr_len1 : vs1.scratch_buf.length = h.scratch_cap.toNat :=
      hs1.lens .scratch_buf (by decide)
    have hidx_len1 : hidx.toNat < vs1.scratch_buf.length := hscr_len1.symm ▸ hhidx_lt
    have hm1_scr : (array (t := i32) h.scratch_buf vs1.scratch_buf ⋆ _) m1 :=
      ev_mem_carve1 .scratch_buf (by decide) rfl hs1.mem
    refine head_wp_trunc (va := hlen1) rfl (by decide) ?_
    have hst_s := store_array (t := i32) (hlen1.setWidth 32) (by decide) hidx_len1 hm1_scr
    rw [← ev_addr32 h.scratch_buf (hidx.setWidth 64) (ev_z64 hidx)] at hst_s
    refine head_wp_store rfl rfl hst_s fun mS hmS => head_wp_jump rfl rfl ?_
    let pkS := vs1.scratch_buf.set hidx.toNat (hlen1.setWidth 32)
    have hsS : ElimVarInv F F0 F_cur hp h0 vs0 R h (vs1.set .scratch_buf pkS) mS :=
      ev_inv_set_meta hs1 (a := .scratch_buf) (List.length_set.trans hscr_len1)
        (coreWitnessInv_congr hs1.wit rfl rfl rfl rfl rfl rfl hs1.wit.inconsistent_sound
          rfl rfl rfl rfl rfl rfl rfl rfl rfl) hs1.lm hs1.tmk hs1.nodup hs1.refs_mono hs1.gu23
        (ev_mem_uncarve1 .scratch_buf (by decide) pkS rfl hmS)
    refine hJ mS ⟨vs1.set .scratch_buf pkS, hsS, har1, hval1, hwv1, hws1, fun i _ hne => ?_, ?_⟩
    · change pkS[i]? = vs.scratch_buf[i]?
      rw [List.getElem?_set_ne (by rw [hhidx_eq]; exact fun e => hne e.symm), hscr1]; rfl
    · change (pkS[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
      have hle32 : hlen1.toNat < 2 ^ 32 := Nat.lt_trans
        (Nat.lt_of_le_of_lt (Nat.le_trans hle1 hs.bounds.cur_vars_le) hs.bounds.max_vars_lt)
        (by decide)
      rw [← hhidx_eq, List.getElem?_set_self hidx_len1, Option.getD_some, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt hle32]
      exact hle1

private noncomputable def EvPureOccMarkLoopInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (csz : BitVec 32) (h0 h : FullHdr)
    (vs0 vs : ArrVals) (R : Mem 64 → Prop) : (BitVec 32 × ArrVals) → Mem 64 → Prop :=
  fun s mL => ElimVarInv F F0 F_cur hp h0 vs0 R h s.2 mL ∧ s.1.toNat ≤ csz.toNat ∧
    s.2.arena = vs.arena ∧ s.2.watch_vec = vs.watch_vec ∧ s.2.watch_stk = vs.watch_stk ∧
    (s.2.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat
private noncomputable def EvPureStepJoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (pure_lit : BitVec 32)
    (poff psz pend : BitVec 64) (p_next : Nat) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s m' => ElimVarInv F F0 F_cur hp h0 vs0 R s.1 s.2 m' ∧
    s.1.extend_len.toNat < s.1.extend_cap.toNat ∧ s.1.scratch_cap = h0.scratch_cap ∧
    watchOff s.2.watch_vec pure_lit.toNat = poff.toNat ∧
    watchSize s.2.watch_vec pure_lit.toNat = psz.toNat ∧
    (s.2.scratch_buf[bveHeapIdx s.1]?.getD 0#32).toNat ≤ s.1.cur_vars.toNat ∧
    DenseWatchSliceOk F_cur s.1.cur_vars.toNat s.1.arena_len.toNat
      s.2.arena s.2.watch_stk pure_lit.toNat p_next (pend.toNat - p_next)
private noncomputable def EvPureWs2JoinInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h0 hBase hCur : FullHdr) (vs0 vsCur : ArrVals)
    (R : Mem 64 → Prop) : List (BitVec 32) → Mem 64 → Prop :=
  fun ws2' mO => ws2'.length = 2 * hBase.max_vars.toNat ∧
    ElimVarInv F F0 F_cur hp h0 vs0 R hCur { vsCur with work_stk2 := ws2' } mO
private noncomputable def EvPureSentInv (wstk_p poff pend : BitVec 64)
    (wcap : Nat) (wstk0 : List (BitVec 32)) (R_ws : Mem 64 → Prop) :
    (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
  fun s mK => poff.toNat ≤ s.1.toNat ∧ s.1.toNat ≤ pend.toNat ∧ s.2.length = wcap ∧
    (∀ idx < wcap, (idx < poff.toNat ∨ pend.toNat ≤ idx) → s.2[idx]? = wstk0[idx]?) ∧
    (array (t := i32) wstk_p s.2 ⋆ R_ws) mK
private noncomputable def EvPureLoopInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (pure_lit : BitVec 32)
    (poff psz pend : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s mL => ElimVarInv F F0 F_cur hp h0 vs0 R s.2.1 s.2.2 mL ∧
    poff.toNat ≤ s.1.toNat ∧ s.1.toNat ≤ pend.toNat ∧
    s.2.1.extend_len.toNat < s.2.1.extend_cap.toNat ∧ s.2.1.scratch_cap = h0.scratch_cap ∧
    watchOff s.2.2.watch_vec pure_lit.toNat = poff.toNat ∧
    watchSize s.2.2.watch_vec pure_lit.toNat = psz.toNat ∧
    (s.2.2.scratch_buf[bveHeapIdx s.2.1]?.getD 0#32).toNat ≤ s.2.1.cur_vars.toNat ∧
    DenseWatchSliceOk F_cur s.2.1.cur_vars.toNat s.2.1.arena_len.toNat
      s.2.2.arena s.2.2.watch_stk pure_lit.toNat s.1.toNat (pend.toNat - s.1.toNat)
private noncomputable def EvPureNextInv (F : ElimExtraFrame) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (pure_lit : BitVec 32)
    (poff psz pend p : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun s m' => pend.toNat - s.1.toNat < pend.toNat - p.toNat ∧
    EvPureLoopInv F F0 F_cur hp pure_lit poff psz pend h0 vs0 R s m'

private theorem ev_pure_occ_mark_loop_wp {Γ : Env} {F : ElimExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {v cr csz hidx : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {Js : Cont []}
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs : ElimVarInv F F0 F_cur hp h0 vs0 R h vs m)
    (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcsz : csz = vs.arena[cr.toNat + 2]?.getD 0#32)
    (hscap_ge : 2048 ≤ h.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h)
    (hhlen_ok : (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat)
    (hJ : ∀ (vs' : ArrVals) (m' : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R h vs' m' →
      vs'.arena = vs.arena → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      (vs'.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat →
      wp Γ Q X (Expr.jump Js ()) m') :
    wp Γ Q X
      (evPureOccMarkLoopSub hp v h.scratch_buf h.values h.arena h.flags h.cur_vars hidx cr (Js, ())
        csz) m := by
  refine wp_while_record_mem (ts := [i32]) (α := BitVec 32 × ArrVals) (fun s => (s.1, ()))
    (fun s => csz.toNat - s.1.toNat)
    (EvPureOccMarkLoopInv F F0 F_cur hp csz h0 h vs0 vs R) ?_ ?_
  · intro _ hInit
    exact head_wp_jump rfl rfl (hInit (0#32, vs) m ⟨hs, Nat.zero_le _, rfl, rfl, rfl, hhlen_ok⟩)
  · rintro _ ⟨jj, vsL⟩ mL ⟨hsL, _, harL, hwvL, hwsL, hhiL⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    refine ev_jnz_ult (va := jj) (vb := csz) rfl rfl (fun hjj_lt => ?_)
      (fun _ => hJ vsL mL hsL harL hwvL hwsL hhiL)
    have hwf := hsL.wit.arena.refs_wf cr.toNat (harL ▸ hcr)
    have harlL : vsL.arena.length = h.arena_cap.toNat := hsL.lens .arena (by decide)
    have hcsz_nat : csz.toNat = arenaClauseSize vsL.arena cr.toNat := by
      rw [hcsz, ← harL]; rfl
    have har_idx_lt : cr.toNat + 3 + jj.toNat < vsL.arena.length :=
      harlL.symm ▸ Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (hcsz_nat ▸ hjj_lt) (cr.toNat + 3))
        (Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hsL.bounds.arena_len_le)
    have hjj1 : (jj + 1#32).toNat = jj.toNat + 1 :=
      ev_add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjj_lt) csz.isLt)
    refine head_wp_zext (va := cr) rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_zext (va := jj) rfl (by decide) <| head_wp_add rfl rfl <|
      ev_ld32_arr (ev_u32_add3_j cr jj) har_idx_lt (ev_mem_carve1 .arena (by decide) rfl hsL.mem) <|
      head_wp_lshr_imm rfl rfl <|
      ev_pure_mark_push_wp hPush hsL hscap_ge hhidx_eq hhiL fun vs' m' hs' har' _ hwv' hws' _
        hhi' => head_wp_add rfl rfl <| head_wp_jump rfl rfl (hLoop (jj + 1#32, vs') m'
          (hjj1.symm ▸ ev_sub_succ hjj_lt)
          ⟨hs', hjj1.symm ▸ Nat.succ_le_of_lt hjj_lt, har'.trans harL, hwv'.trans hwvL,
            hws'.trans hwsL, hhi'⟩)

/-! ## 5. Pure-Literal Fast-Path Branch & Loop Proofs -/

private theorem ev_pure_bin_branch_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {v hidx pure_lit w0 : BitVec 32} {p pend poff psz : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post [i64]} {X : XPost} {Js : Cont [i64]} {rem : Nat}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hsL : ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h0)
    (hscL : hL.scratch_cap = h0.scratch_cap)
    (hhiL : (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat)
    (helL : hL.extend_len.toNat < hL.extend_cap.toNat)
    (hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat)
    (hoffL : watchOff vsL.watch_vec pure_lit.toNat = poff.toNat)
    (hszL : watchSize vsL.watch_vec pure_lit.toNat = psz.toNat)
    (hpo_le : poff.toNat ≤ p.toNat)
    (hpend_eq : pend.toNat = poff.toNat + psz.toNat)
    (_hp_lt : p.toNat < pend.toNat) (hpend_rem : pend.toNat - (p.toNat + 1) = rem)
    (hp1_nat : (p + 1#64).toNat = p.toNat + 1)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h0.cur_vars.toNat)
    (htail : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsL.arena vsL.watch_stk pure_lit.toNat (p.toNat + 1) rem)
    (hJbin : ∀ (hR : FullHdr) (vsR : ArrVals) (mR : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hR vsR mR →
      hR.extend_len.toNat < hR.extend_cap.toNat → hR.scratch_cap = h0.scratch_cap →
      watchOff vsR.watch_vec pure_lit.toNat = poff.toNat →
      watchSize vsR.watch_vec pure_lit.toNat = psz.toNat →
      (vsR.scratch_buf[bveHeapIdx hR]?.getD 0#32).toNat ≤ hR.cur_vars.toNat →
      DenseWatchSliceOk F_cur hR.cur_vars.toNat hR.arena_len.toNat
        vsR.arena vsR.watch_stk pure_lit.toNat (p + 1#64).toNat (pend.toNat - (p + 1#64).toNat) →
      wp Γ Q X (Expr.jump Js (Arg.var (p + 1#64), ())) mR) :
    wp Γ Q X
      (evPureBinBranchSub hp v h0.scratch_buf h0.values h0.watch_vec pure_lit h0.flags h0.cur_vars
        hidx w0 (p + 1#64) (Js, ())) mL := by
  have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
  have hwv_pL : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsL.frame.cfg
  have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat (hcvL.symm ▸ hpure_lt)
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_wv : 2 * ot.toNat + 1 < vsL.watch_vec.length :=
    (hsL.lens .watch_vec (by decide)).symm ▸ ev_2x_add1_lt
      (Nat.lt_of_lt_of_le (hcvL.symm ▸ hot_lt) (Nat.mul_le_mul_left 2 hsL.bounds.cur_vars_le))
  refine head_wp_and (va := w0) (vb := 0x7FFFFFFF#32) rfl rfl <|
    wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (EvPureStepJoinInv F F0 F_cur hp pure_lit poff psz pend (p + 1#64).toNat h0 vs0 R)
      (fun _ s mR ⟨hsR, helR, hscR, hoffR, hszR, hhiR, hslR⟩ => by
        rw [Blocks.get_here]; exact hJbin s.1 s.2 mR hsR helR hscR hoffR hszR hhiR hslR)
      (fun _ hJstep => ev_jnz_ne (va := ot) (vb := pure_lit) rfl rfl (fun hot_ne => ?_)
        (fun _ => head_wp_jump rfl rfl (hJstep (hL, vsL) mL
          ⟨hsL, helL, hscL, hoffL, hszL, hhiL, hp1_nat.symm ▸ hpend_rem.symm ▸ htail⟩)))
  refine head_wp_zext (va := ot) rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := ot.setWidth 64) rfl rfl <| head_wp_add rfl rfl <|
    ev_ld32_arr (ev_shl1_add1_u32 ot) hot_wv
      (ev_mem_carve1 .watch_vec (by decide) (congrArg (fun p => array (t := i32) p _) hwv_pL)
        hsL.mem) <|
    elimVar_call_remove_bin hRem hsL hot_ne (hcvL.symm ▸ hpure_lt) fun wu' vsR mR hsR harR _ _
      hscrR hoffR hszR hstkR => ?_
  have htailR : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsR.arena vsR.watch_stk pure_lit.toNat (p + 1#64).toNat (pend.toNat - (p + 1#64).toNat) := by
    rw [hp1_nat, hpend_rem, harR]
    have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
      rw [CNF.entails_def]; exact fun _ h => h
    exact denseWatchSliceOk_mono hent (Nat.le_refl _) (fun _ h => h)
      (fun j hj => hstkR (p.toNat + 1 + j)
        (Nat.lt_of_lt_of_le (Nat.add_comm j _ ▸ Nat.add_lt_of_lt_sub (hpend_rem.symm ▸ hj))
          (Nat.le_trans (hpend_eq.symm ▸ hoffL ▸ hszL ▸ hlayL) hsL.bounds.wlen_le))
        (hoffL.symm ▸ Nat.le_trans hpo_le (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
        (hoffL.symm ▸ hszL.symm ▸ hpend_eq.symm ▸
          Nat.add_comm j _ ▸ Nat.add_lt_of_lt_sub (hpend_rem.symm ▸ hj))) htail
  let hR := hL.set_wusable wu'
  have hws2_R : vsR.work_stk2.length = 2 * hL.max_vars.toNat := hsR.lens .work_stk2 (by decide)
  have hot_wvR : 2 * ot.toNat + 1 < vsR.watch_vec.length :=
    (hsR.lens .watch_vec (by decide)).symm ▸ ev_2x_add1_lt
      (Nat.lt_of_lt_of_le (hcvL.symm ▸ hot_lt) (Nat.mul_le_mul_left 2 hsL.bounds.cur_vars_le))
  have hot_ws2 : ot.toNat < vsR.work_stk2.length :=
    hws2_R.symm ▸ Nat.lt_of_lt_of_le (hcvL.symm ▸ hot_lt)
      (Nat.mul_le_mul_left 2 hsL.bounds.cur_vars_le)
  refine wp_join_state0 (α := List (BitVec 32))
    (EvPureWs2JoinInv F F0 F_cur hp h0 hL hR vs0 vsR R)
    (fun _ ws2' mO ⟨_, hsO⟩ => ?_) (fun _ hJocc => ?_)
  · rw [Blocks.get_here]
    let vsO := { vsR with work_stk2 := ws2' }
    refine wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (EvPureStepJoinInv F F0 F_cur hp pure_lit poff psz pend (p + 1#64).toNat h0 vs0 R)
      (fun _ s mM ⟨hsM, helM, hscM, hoffM, hszM, hhiM, hslM⟩ => by
        rw [Blocks.get_here]; dsimp only
        have hfl_M : s.1.flags = h0.flags := congrArg FullHdrCfg.flags hsM.frame.cfg
        have hval_M : s.1.values = h0.values := congrArg FullHdrCfg.values hsM.frame.cfg
        have hscr_M : s.1.scratch_buf = h0.scratch_buf :=
          congrArg FullHdrCfg.scratch_buf hsM.frame.cfg
        have hcv_M : s.1.cur_vars = h0.cur_vars := hsM.frame.cur_vars
        have hhidxM : hidx.toNat = bveHeapIdx s.1 := by
          rw [hhidx_eq]; dsimp only [bveHeapIdx]; rw [hscM]
        refine head_wp_lshr_imm (va := ot) (c := 1) rfl rfl ?_
        rw [← hfl_M, ← hval_M, ← hscr_M, ← hcv_M]
        exact ev_pure_mark_push_wp hPush hsM (hscM.symm ▸ hscap_ge) hhidxM hhiM
          fun vsN mN hsN harN _ hwvN hwsN _ hhiN =>
            head_wp_jump rfl rfl (hJstep (s.1, vsN) mN ⟨hsN, helM, hscM, hwvN.symm ▸ hoffM,
              hwvN.symm ▸ hszM, hhiN, harN.symm ▸ hwsN.symm ▸ hslM⟩))
      (fun _ hJnb =>
        have hmO4 := ev_sep_lr4.mpr hsO.mem
        ev_ld_hdr (by decide) hR.slice_num_binary hmO4 <|
        ev_jnz_ugt (va := hR.num_binary) (vb := 0#64) rfl rfl
          (fun _ => ev_ld_hdr (by decide) hR.slice_num_binary hmO4 <| head_wp_sub rfl rfl <|
            ev_st_hdr (by decide) hR.slice_num_binary (hR.set_num_binary_toBytes _) hmO4
              fun mNb hmNb => head_wp_jump rfl rfl (hJnb (hR.set_num_binary (hR.num_binary - 1#64),
                vsO) mNb ⟨elimVar_set_scalar hF hsO rfl rfl rfl rfl rfl rfl rfl rfl
                  hsO.wit.inconsistent_sound (Nat.le_refl _) rfl rfl hsO.cap.extend_len_le
                  hsO.cap.tmp_len_le rfl rfl rfl hmNb, helL, hscL, hoffR.trans hoffL,
                hszR.trans hszL, hscrR.symm ▸ hhiL, htailR⟩))
          (fun _ => head_wp_jump rfl rfl (hJnb (hR, vsO) mO ⟨hsO, helL, hscL, hoffR.trans hoffL,
            hszR.trans hszL, hscrR.symm ▸ hhiL, htailR⟩)))
  · have hmR4 := ev_sep_lr4.mpr hsR.mem
    refine ev_ld_hdr (by decide) hR.slice_ant_sz hmR4 <|
      ev_jnz_eq (va := hR.ant_sz) (vb := 1#64) rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJocc vsR.work_stk2 mR ⟨hws2_R, hsR⟩))
    have hwv_pR : arrAtom hR .watch_vec vsR = array (t := i32) h0.watch_vec vsR.watch_vec := by
      change array (t := i32) hL.watch_vec vsR.watch_vec = _; rw [hwv_pL]
    refine head_wp_zext (va := ot) rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm (va := ot.setWidth 64) rfl rfl <| head_wp_add rfl rfl <|
      ev_ld32_arr (ev_shl1_add1_u32 ot) hot_wvR
        (ev_mem_carve1 .watch_vec (by decide) hwv_pR hsR.mem) <|
      ev_jnz_ult rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJocc vsR.work_stk2 mR ⟨hws2_R, hsR⟩))
    have hmR_ws2 : (array (t := i32) hR.work_stk2 vsR.work_stk2 ⋆ _) mR :=
      ev_mem_carve1 .work_stk2 (by decide) rfl hsR.mem
    refine ev_ld_hdr (by decide) hR.slice_work_stk2 hmR4 <| wp_join_state0 (α := List (BitVec 32))
      (EvPureWs2JoinInv F F0 F_cur hp h0 hL hR vs0 vsR R)
      (fun _ ws2' mO hinv => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJocc ws2' mO hinv))
      (fun _ hJdec => head_wp_zext (va := ot) rfl (by decide) <|
        ev_ld32_arr (ev_z64 ot) hot_ws2 hmR_ws2 <| ev_jnz_ugt rfl (vb := 0#32) rfl
          (fun _ => head_wp_zext (va := ot) rfl (by decide) <|
            head_wp_mul (va := ot.setWidth 64) (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <|
            head_wp_zext (va := ot) rfl (by decide) <| ev_ld32_arr (ev_z64 ot) hot_ws2 hmR_ws2 <|
            head_wp_sub rfl rfl (by
              let v' := (vsR.work_stk2[ot.toNat]'hot_ws2) - 1#32
              have hst := store_array (t := i32) v' (by decide) hot_ws2 hmR_ws2
              rw [← ev_addr32 hR.work_stk2 (ot.setWidth 64) (ev_z64 ot)] at hst
              have hm_u : (Eq (hR.At hp) ⋆ ArrSet hR elimVarArrs
                  { vsR with work_stk2 := vsR.work_stk2.set ot.toNat v' } ⋆ F hp hR ⋆ R)
                  (storeMem mR i32 (hR.work_stk2 + ot.setWidth 64 * 4#64) v') := by
                have h1 := ev_mem_uncarve1 .work_stk2 (by decide)
                  (vsR.work_stk2.set ot.toNat v') rfl hst.2
                have heq : vsR.set .work_stk2 (vsR.work_stk2.set ot.toNat v') =
                    { vsR with work_stk2 := vsR.work_stk2.set ot.toNat v' } := by cases vsR; rfl
                exact heq ▸ h1
              exact ⟨hst.1, head_wp_jump rfl rfl (hJdec (vsR.work_stk2.set ot.toNat v') _
                ⟨List.length_set.trans hws2_R,
                  ev_set_ws2 hsR (List.length_set.trans hws2_R) hm_u⟩)⟩))
          (fun _ => head_wp_jump rfl rfl (hJdec vsR.work_stk2 mR ⟨hws2_R, hsR⟩)))

private theorem ev_pure_occ_branch_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {v hidx cr : BitVec 32} {p pend poff psz : BitVec 64}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} {R : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post [i64]} {X : XPost} {Js : Cont [i64]} {rem : Nat} {pure_lit : BitVec 32}
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hsL : ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h0)
    (hscL : hL.scratch_cap = h0.scratch_cap)
    (hhiL : (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat)
    (helL : hL.extend_len.toNat < hL.extend_cap.toNat)
    (_hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat)
    (hoffL : watchOff vsL.watch_vec pure_lit.toNat = poff.toNat)
    (hszL : watchSize vsL.watch_vec pure_lit.toNat = psz.toNat)
    (_hpend_eq : pend.toNat = poff.toNat + psz.toNat)
    (hpend_rem : pend.toNat - p.toNat = rem + 2)
    (hp1_nat : (p + 1#64).toNat = p.toNat + 1)
    (hp2_nat : ((p + 1#64) + 1#64).toNat = p.toNat + 2)
    (hp1_ws : p.toNat + 1 < vsL.watch_stk.length)
    (hcr_eq : vsL.watch_stk[p.toNat + 1]'hp1_ws = cr)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (htail : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsL.arena vsL.watch_stk pure_lit.toNat (p.toNat + 2) rem)
    (hJocc : ∀ (hG : FullHdr) (vsG : ArrVals) (mG : Mem 64),
      ElimVarInv F F0 F_cur hp h0 vs0 R hG vsG mG →
      hG.extend_len.toNat < hG.extend_cap.toNat → hG.scratch_cap = h0.scratch_cap →
      watchOff vsG.watch_vec pure_lit.toNat = poff.toNat →
      watchSize vsG.watch_vec pure_lit.toNat = psz.toNat →
      (vsG.scratch_buf[bveHeapIdx hG]?.getD 0#32).toNat ≤ hG.cur_vars.toNat →
      DenseWatchSliceOk F_cur hG.cur_vars.toNat hG.arena_len.toNat
        vsG.arena vsG.watch_stk pure_lit.toNat ((p + 1#64) + 1#64).toNat
        (pend.toNat - ((p + 1#64) + 1#64).toNat) →
      wp Γ Q X (Expr.jump Js (Arg.var ((p + 1#64) + 1#64), ())) mG) :
    wp Γ Q X
      (evPureOccBranchSub hp v h0.scratch_buf h0.values h0.arena h0.watch_stk h0.flags h0.cur_vars
        hidx pend (p + 1#64) (Js, ())) mL := by
  have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
  have har_pL : hL.arena = h0.arena := congrArg FullHdrCfg.arena hsL.frame.cfg
  have hws_pL : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hsL.frame.cfg
  have hfl_pL : hL.flags = h0.flags := congrArg FullHdrCfg.flags hsL.frame.cfg
  have hval_pL : hL.values = h0.values := congrArg FullHdrCfg.values hsL.frame.cfg
  have hscr_pL : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hsL.frame.cfg
  have harlL : vsL.arena.length = hL.arena_cap.toNat := hsL.lens .arena (by decide)
  have hwf := hsL.wit.arena.refs_wf cr.toNat hcr_ref
  have hcr_ar : cr.toNat < vsL.arena.length :=
    harlL.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_trans hwf.1 hsL.bounds.arena_len_le)
  have hp1_lt_pend : p.toNat + 1 < pend.toNat := by
    have h1 : 2 ≤ pend.toNat - p.toNat := hpend_rem.symm ▸ Nat.le_add_left 2 rem
    have h2 : p.toNat < pend.toNat := Nat.lt_of_sub_pos (Nat.lt_of_lt_of_le (by decide) h1)
    have h2p : p.toNat + 2 ≤ pend.toNat :=
      Nat.add_comm 2 p.toNat ▸ Nat.add_le_of_le_sub (Nat.le_of_lt h2) h1
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2p
  have hrem2 : pend.toNat - (p.toNat + 2) = rem := by
    rw [← Nat.sub_sub, hpend_rem, Nat.add_sub_cancel]
  refine wp_join_state (ts := [i64]) (α := FullHdr × ArrVals) (fun _ => ((p + 1#64) + 1#64, ()))
    (EvPureStepJoinInv F F0 F_cur hp pure_lit poff psz pend ((p + 1#64) + 1#64).toNat h0 vs0 R)
    (fun _ s mG ⟨hsG, helG, hscG, hoffG, hszG, hhiG, hslG⟩ => by
      rw [Blocks.get_here]; exact hJocc s.1 s.2 mG hsG helG hscG hoffG hszG hhiG hslG)
    (fun _ hJouter => ev_jnz_ult (va := p + 1#64) (vb := pend) rfl rfl (fun _ => ?_)
      (fun hge => absurd (hp1_nat.symm ▸ hp1_lt_pend) (Nat.not_lt.mpr hge)))
  refine ev_ld32_arr hp1_nat hp1_ws (ev_mem_carve1 .watch_stk (by decide)
      (congrArg (fun p => array (t := i32) p _) hws_pL) hsL.mem) <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| ?_
  rw [hcr_eq]
  refine ev_ld32_arr (ev_z64 cr) hcr_ar (ev_mem_carve1 .arena (by decide)
      (congrArg (fun p => array (t := i32) p _) har_pL) hsL.mem) <|
    wp_join_state (ts := []) (α := FullHdr × ArrVals) (fun _ => ())
      (EvPureStepJoinInv F F0 F_cur hp pure_lit poff psz pend ((p + 1#64) + 1#64).toNat h0 vs0 R)
      (fun _ s mG inv => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJouter s mG inv))
      (fun _ hJg => head_wp_or rfl rfl <| head_wp_and rfl rfl <| ev_jnz_eq rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJg (hL, vsL) mL
          ⟨hsL, helL, hscL, hoffL, hszL, hhiL, hp2_nat.symm ▸ hrem2.symm ▸ htail⟩)))
  have hhdr_eq : vsL.arena[cr.toNat]'hcr_ar = vsL.arena[cr.toNat]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem hcr_ar]; rfl
  refine elimVar_call_dec_clause hF hDec hsL fun hD mD hsD hcvD halD hscD helD hecD hcfgD => ?_
  have har_pD : hD.arena = h0.arena := (congrArg FullHdrCfg.arena hcfgD.symm).trans har_pL
  have hfl_pD : hD.flags = h0.flags := (congrArg FullHdrCfg.flags hcfgD.symm).trans hfl_pL
  have hval_pD : hD.values = h0.values := (congrArg FullHdrCfg.values hcfgD.symm).trans hval_pL
  have hscr_pD : hD.scratch_buf = h0.scratch_buf :=
    (congrArg FullHdrCfg.scratch_buf hcfgD.symm).trans hscr_pL
  have harlD : vsL.arena.length = hD.arena_cap.toNat := hsD.lens .arena (by decide)
  have hcrD : cr.toNat ∈ arenaClauseRefs vsL.arena hD.arena_len.toNat := halD.symm ▸ hcr_ref
  have hcr2_ar : cr.toNat + 2 < vsL.arena.length :=
    harlL.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cr.toNat)
      (Nat.le_trans hwf.1 hsL.bounds.arena_len_le)
  have hmD_ar : (array (t := i32) h0.arena vsL.arena ⋆ _) mD :=
    ev_mem_carve1 .arena (by decide) (congrArg (fun p => array (t := i32) p _) har_pD) hsD.mem
  refine head_wp_zext (va := cr) rfl (by decide) <| head_wp_add rfl rfl <|
    ev_ld32_arr (ev_u32_add2 cr) hcr2_ar hmD_ar <| head_wp_zext (va := cr) rfl (by decide) <|
    head_wp_mul (va := cr.setWidth 64) (vb := 4#64) rfl rfl <| head_wp_add rfl rfl <|
    head_wp_or rfl rfl ?_
  let hdr_g := (vsL.arena[cr.toNat]'hcr_ar) ||| 0x00080000#32
  have hst_ar := store_array (t := i32) hdr_g (by decide) hcr_ar hmD_ar
  rw [← ev_addr32 h0.arena (cr.setWidth 64) (ev_z64 cr)] at hst_ar
  refine head_wp_store rfl rfl hst_ar fun mA hmA => ?_
  have hmA_mem : (Eq (hD.At hp) ⋆ (ArrSet hD elimVarArrs (vsL.set .arena
      (vsL.arena.set cr.toNat hdr_g)) ⋆ (F hp hD ⋆ R))) mA :=
    ev_sep_lr4.mpr (ev_mem_uncarve1 .arena (by decide) _
      (congrArg (fun p => array (t := i32) p _) har_pD) hmA)
  let ag' := (hD.arena_garbage + 3#64) + (vsL.arena[cr.toNat + 2]'hcr2_ar).setWidth 64
  let hG := hD.set_arena_garbage ag'
  refine ev_ld_hdr (by decide) hD.slice_arena_garbage hmA_mem <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    ev_st_hdr (by decide) hD.slice_arena_garbage (hD.set_arena_garbage_toBytes ag') hmA_mem
      fun mG hmG => ?_
  let arG := vsL.arena.set cr.toNat (vsL.arena[cr.toNat]?.getD 0#32 ||| 0x00080000#32)
  have hvsG_eq : vsL.set .arena (vsL.arena.set cr.toNat hdr_g) =
      (((vsL.set .arena arG).set .watch_vec vsL.watch_vec).set .watch_stk vsL.watch_stk) := by
    cases vsL; dsimp only [arG, hdr_g]; rw [hhdr_eq]; rfl
  have hsG : ElimVarInv F F0 F_cur hp h0 vs0 R hG { vsL with arena := arG } mG :=
    elimVar_mark_garb hF hsD hcrD (ev_recarve_pure _ _ _ (hvsG_eq ▸ hmG))
  have hmark_refs :=
    (arenaClausesInv_markGarb (harlD.symm ▸ hsD.bounds.arena_len_le) hsD.wit.arena hcrD).1
  dsimp only [arenaHdr] at hmark_refs
  have hcr_G : cr.toNat ∈ arenaClauseRefs arG hG.arena_len.toNat := by
    change cr.toNat ∈ arenaClauseRefs arG hD.arena_len.toNat; rw [hmark_refs]; exact hcrD
  have hcsz_G : vsL.arena[cr.toNat + 2]'hcr2_ar = arG[cr.toNat + 2]?.getD 0#32 := by
    dsimp only [arG]
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))),
      List.getElem?_eq_getElem hcr2_ar]; rfl
  have hsc_G : hG.scratch_cap = h0.scratch_cap := hscD.trans hscL
  have hhiG : (vsL.scratch_buf[bveHeapIdx hG]?.getD 0#32).toNat ≤ hG.cur_vars.toNat := by
    change _ ≤ hD.cur_vars.toNat; rw [hcvD]; dsimp only [bveHeapIdx]; rw [hsc_G, ← hscL]; exact hhiL
  have hhidx_G : hidx.toNat = bveHeapIdx hG := by
    rw [hhidx_eq]; dsimp only [bveHeapIdx]; rw [hsc_G]
  have hcv_G : hG.cur_vars = h0.cur_vars := hcvD.trans hcvL
  rw [show h0.arena = hG.arena from har_pD.symm, show h0.flags = hG.flags from hfl_pD.symm,
    show h0.values = hG.values from hval_pD.symm,
    show h0.scratch_buf = hG.scratch_buf from hscr_pD.symm, ← hcv_G]
  exact ev_pure_occ_mark_loop_wp hPush hsG hcr_G hcsz_G (hsc_G.symm ▸ hscap_ge) hhidx_G hhiG
    fun vs' m' hs' har' hwv' hws' hhi' => head_wp_jump rfl rfl (hJg (hG, vs') m' ⟨hs',
      by change hD.extend_len.toNat < hD.extend_cap.toNat; rw [helD, hecD]; exact helL,
      hsc_G, hwv'.symm ▸ hoffL, hwv'.symm ▸ hszL, hhi', by
        change DenseWatchSliceOk F_cur hD.cur_vars.toNat hD.arena_len.toNat _ _ _ _ _
        rw [hp2_nat, hrem2, hcvD, halD, har', hws']
        exact denseWatchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ h => h) (Nat.le_refl _)
          (fun _ hr => (halD ▸ hmark_refs) ▸ hr) (fun _ _ => rfl) htail⟩)

private abbrev EvPurePost (F : ElimExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
    CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
    TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    (2048 ≤ h'.scratch_cap.toNat →
      (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
    (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
    (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

private theorem ev_pure_clear_deact_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pure_lit : BitVec 32}
    {poff psz pend : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {R : Mem 64 → Prop} {mL : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hsL : ElimVarInv F F0 F_cur hp h0 vs0 R hL vsL mL)
    (hv0 : v.toNat < h0.cur_vars.toNat) (hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat)
    (hpo_le : poff.toNat ≤ pend.toNat) (hpend_eq : pend.toNat = poff.toNat + psz.toNat)
    (hoffL : watchOff vsL.watch_vec pure_lit.toNat = poff.toNat)
    (hszL : watchSize vsL.watch_vec pure_lit.toNat = psz.toNat)
    (helL : hL.extend_len.toNat < hL.extend_cap.toNat)
    (hhiL : (vsL.scratch_buf[bveHeapIdx hL]?.getD 0#32).toNat ≤ hL.cur_vars.toNat)
    (hQ : EvPurePost F F0 F_cur hp h0 vs0 R Q) :
    wp Γ Q X (evPureClearDeactSub hp v h0.watch_vec pure_lit h0.watch_stk poff psz pend) mL := by
  have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
  have hwv_pL : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hsL.frame.cfg
  have hws_pL : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hsL.frame.cfg
  have hwvlL : vsL.watch_vec.length = 4 * hL.max_vars.toNat := hsL.lens .watch_vec (by decide)
  have hwslL : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
  have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat (hcvL.symm ▸ hpure_lt)
  have hpend_le_wc : pend.toNat ≤ hL.wcap.toNat :=
    hpend_eq.symm ▸ hoffL ▸ hszL ▸ Nat.le_trans hlayL hsL.bounds.wlen_le
  have hpure_wv : 2 * pure_lit.toNat + 1 < vsL.watch_vec.length :=
    hwvlL.symm ▸ ev_2x_add1_lt
      (Nat.lt_of_lt_of_le (hcvL.symm ▸ hpure_lt) (Nat.mul_le_mul_left 2 hsL.bounds.cur_vars_le))
  let R_ws : Mem 64 → Prop := Eq (hL.At hp) ⋆
    (ArrSet hL (elimVarArrs.filter (· ∉ [.watch_stk])) vsL ⋆ (F hp hL ⋆ R))
  have hmL_ws : (array (t := i32) h0.watch_stk vsL.watch_stk ⋆ R_ws) mL :=
    ev_mem_carve1 .watch_stk (by decide) (congrArg (fun p => array (t := i32) p _) hws_pL) hsL.mem
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
    (fun s => (s.1, ())) (fun s => pend.toNat - s.1.toNat)
    (EvPureSentInv h0.watch_stk poff pend hL.wcap.toNat vsL.watch_stk R_ws) ?_ ?_
  · intro _ hKinit
    exact head_wp_jump rfl rfl (hKinit (poff, vsL.watch_stk) mL
      ⟨Nat.le_refl _, hpo_le, hwslL, fun _ _ _ => rfl, hmL_ws⟩)
  · rintro _ ⟨k, wstkK⟩ mK ⟨hk_lo, _, hkl, hothK, hmK_ws⟩ hKloop
    rw [Blocks.get_here]; dsimp only
    refine ev_jnz_ult (va := k) (vb := pend) rfl rfl (fun hk_lt => ?_) (fun _ => ?_)
    · have hk_len : k.toNat < wstkK.length := hkl.symm ▸ Nat.lt_of_lt_of_le hk_lt hpend_le_wc
      have hk1 : (k + 1#64).toNat = k.toNat + 1 := ev_add64 (Nat.lt_trans
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hk_lt) hpend_le_wc)
          hsL.bounds.wcap_lt) (by decide))
      exact ev_st32_arr rfl hk_len hmK_ws fun mK' hmK' => head_wp_add rfl rfl <|
        head_wp_jump rfl rfl (hKloop (k + 1#64, wstkK.set k.toNat 0xFFFFFFFF#32) mK'
          (hk1.symm ▸ ev_sub_succ hk_lt)
          ⟨hk1.symm ▸ Nat.le_trans hk_lo (Nat.le_succ _), hk1.symm ▸ Nat.succ_le_of_lt hk_lt,
            List.length_set.trans hkl, fun idx hidx hor =>
              (List.getElem?_set_ne (hor.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h hk_lo))
                (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le hk_lt h)))).trans (hothK idx hidx hor),
            hmK'⟩)
    · have hmK_full : (Eq (hL.At hp) ⋆ ArrSet hL elimVarArrs (vsL.set .watch_stk wstkK) ⋆
          F hp hL ⋆ R) mK := ev_mem_uncarve1 .watch_stk (by decide) wstkK
            (congrArg (fun p => array (t := i32) p _) hws_pL) hmK_ws
      have hmK_wv := ev_mem_carve1 .watch_vec (by decide)
        (congrArg (fun p => array (t := i32) p _) hwv_pL) hmK_full
      refine head_wp_zext (va := pure_lit) rfl (by decide) <| head_wp_sext rfl (by decide) <|
        head_wp_shl_imm (va := pure_lit.setWidth 64) rfl rfl <| head_wp_add rfl rfl <|
        ev_st32_arr (ev_shl1_add1_u32 pure_lit) hpure_wv hmK_wv fun mW hmW => ?_
      have hmW4 : (Eq (hL.At hp) ⋆ (ArrSet hL elimVarArrs
          ((vsL.set .watch_stk wstkK).set .watch_vec (vsL.watch_vec.set (2 * pure_lit.toNat + 1)
            0#32)) ⋆ (F hp hL ⋆ R))) mW :=
        ev_sep_lr4.mpr (ev_mem_uncarve1 .watch_vec (by decide) _
          (congrArg (fun p => array (t := i32) p _) hwv_pL) hmW)
      refine ev_ld_hdr (by decide) hL.slice_wusable hmW4 <| head_wp_add rfl rfl <|
        ev_st_hdr (by decide) hL.slice_wusable (hL.set_wusable_toBytes _) hmW4 fun mClr hmClr => ?_
      let hClr := hL.set_wusable (hL.wusable + psz)
      let vsClr := { vsL with watch_vec := vsL.watch_vec.set (2 * pure_lit.toNat + 1) 0#32,
                              watch_stk := wstkK }
      have hvsC_eq : (vsL.set .watch_stk wstkK).set .watch_vec
          (vsL.watch_vec.set (2 * pure_lit.toNat + 1) 0#32) =
          (((vsL.set .arena vsL.arena).set .watch_vec
            (vsL.watch_vec.set (2 * pure_lit.toNat + 1) 0#32)).set .watch_stk wstkK) := by
        cases vsL; rfl
      have hsClr : ElimVarInv F F0 F_cur hp h0 vs0 R hClr vsClr mClr :=
        elimVar_clear_pure_watches hF hsL (hcvL.symm ▸ hpure_lt) hkl
          (fun idx hidx hor => hothK idx hidx (by rw [hpend_eq, ← hoffL, ← hszL]; exact hor))
          (ev_recarve_pure _ _ _ (hvsC_eq ▸ hmClr))
      have hws2_l : vsClr.work_stk2.length = 2 * hClr.max_vars.toNat :=
        hsClr.lens .work_stk2 (by decide)
      have hpure_ws2 : pure_lit.toNat < vsClr.work_stk2.length :=
        hws2_l.symm ▸ Nat.lt_of_lt_of_le (hcvL.symm ▸ hpure_lt)
          (Nat.mul_le_mul_left 2 hsL.bounds.cur_vars_le)
      refine wp_join_state0 (α := List (BitVec 32))
        (EvPureWs2JoinInv F F0 F_cur hp h0 hL hClr vs0 vsClr R)
        (fun _ ws2' mO ⟨_, hsClr2⟩ => ?_) (fun _ hJocc => ?_)
      · rw [Blocks.get_here]
        have hmExt4 := ev_sep_lr4.mpr hsClr2.mem
        have hex_len : vsClr.extend_stk.length = hClr.extend_cap.toNat :=
          hsClr2.lens .extend_stk (by decide)
        have hmExt_arr : (array (t := i32) hClr.extend_stk
            ({ vsClr with work_stk2 := ws2' }).extend_stk ⋆ _) mO :=
          ev_mem_carve1 .extend_stk (by decide) rfl hsClr2.mem
        refine ev_ld_hdr (by decide) hClr.slice_extend_stk hmExt4 <|
          ev_ld_hdr (by decide) hClr.slice_extend_len hmExt4 <|
          head_wp_mul (va := hClr.extend_len) (vb := 4#64) rfl rfl <|
          head_wp_add rfl rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl ?_
        let ext_v := (pure_lit &&& 0x7FFFFFFF#32) ||| 0x80000000#32
        have hst_e := store_array (t := i32) ext_v (by decide) (hex_len.symm ▸ helL) hmExt_arr
        rw [← ev_addr32 hClr.extend_stk hClr.extend_len
          (show hClr.extend_len.toNat = hL.extend_len.toNat from rfl)] at hst_e
        refine head_wp_store rfl rfl hst_e fun mE hmE => ?_
        have hmE4 := ev_sep_lr4.mpr (ev_mem_uncarve1 .extend_stk (by decide) _ rfl hmE)
        refine head_wp_add rfl rfl <|
          ev_st_hdr (by decide) hClr.slice_extend_len (hClr.set_extend_len_toBytes _) hmE4
            fun mExt hmExt => ?_
        have hel1 : (hClr.extend_len + 1#64).toNat = hClr.extend_len.toNat + 1 := ev_add64
          (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt helL) hsClr2.cap.extend_cap_lt)
            (by decide))
        have hsExt := elimVar_update_ext hF hsClr2 (List.length_set.trans hex_len)
          (hel1.symm ▸ Nat.succ_le_of_lt helL) (ev_recarve_ext _ hmExt)
        refine elimVar_call_deactivate hDeact hsExt (hsExt.frame.cur_vars.symm ▸ hv0)
          fun hD vsD mD hsD _ _ hscrD hcvD hscD => ?_
        have hmD4 := ev_sep_lr4.mpr hsD.mem
        refine ev_ld_hdr (by decide) hD.slice_bve_cnt hmD4 <| head_wp_add rfl rfl <|
          ev_st_hdr (by decide) hD.slice_bve_cnt (hD.set_bve_cnt_toBytes _) hmD4
            fun mFin hmFin => head_wp_ret rfl ?_
        have hsFin := ev_set_bve_cnt hF hsD hmFin
        have hhiFin : (vsD.scratch_buf[bveHeapIdx hD]?.getD 0#32).toNat ≤ hD.cur_vars.toNat := by
          rw [hcvD]; dsimp only [bveHeapIdx]; rw [hscD, hscrD]; exact hhiL
        exact hQ 1#64 _ _ _ hsFin.frame hsFin.bounds hsFin.lens hsFin.wit hsFin.lm hsFin.tmk
          hsFin.nodup (fun _ => hhiFin) hsFin.refs_mono (Or.inl rfl) (fun h => by cases h)
          hsFin.gu23 hsFin.mem
      · have hmClr4 := ev_sep_lr4.mpr hsClr.mem
        refine ev_ld_hdr (by decide) hClr.slice_ant_sz hmClr4 <|
          ev_jnz_eq (va := hClr.ant_sz) (vb := 1#64) rfl rfl
            (fun _ => ev_ld_hdr (by decide) hClr.slice_work_stk2 hmClr4 <|
              head_wp_zext (va := pure_lit) rfl (by decide) <|
              ev_st32_arr (ev_z64 pure_lit) hpure_ws2
                (ev_mem_carve1 .work_stk2 (by decide) rfl hsClr.mem)
                fun mO hmO => head_wp_jump rfl rfl (hJocc (vsClr.work_stk2.set pure_lit.toNat 0#32)
                  mO ⟨List.length_set.trans hws2_l, ev_set_ws2 hsClr (List.length_set.trans hws2_l)
                    (ev_mem_uncarve1 .work_stk2 (by decide) _ rfl hmO)⟩))
            (fun _ => head_wp_jump rfl rfl (hJocc vsClr.work_stk2 mClr ⟨hws2_l, hsClr⟩))

private theorem ev_pure_loop_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {v hidx pure_lit : BitVec 32} {poff psz pend : BitVec 64}
    {h0 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs2 m2)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat) (hhidx_eq : hidx.toNat = bveHeapIdx h0)
    (hhi_ok : (vs2.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat)
    (hel_lt : h0.extend_len.toNat < h0.extend_cap.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat) (hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat)
    (hpoff_eq : poff.toNat = watchOff vs2.watch_vec pure_lit.toNat)
    (hpsz_eq : psz.toNat = watchSize vs2.watch_vec pure_lit.toNat)
    (hpend_eq : pend.toNat = poff.toNat + psz.toNat)
    (hQ : EvPurePost F F0 F_cur hp h0 vs0 R Q) :
    wp Γ Q X
      (evPureLoopSub hp v h0.scratch_buf h0.values h0.watch_vec pure_lit h0.arena h0.watch_stk
        h0.flags h0.cur_vars hidx poff psz pend) m2 := by
  have hdw2 := elimVar_dense_watches hs2
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals)
    (fun s => (s.1, ())) (fun s => pend.toNat - s.1.toNat)
    (EvPureLoopInv F F0 F_cur hp pure_lit poff psz pend h0 vs0 R) ?_ ?_
  · intro _ hInit
    have hslice0 : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat
        vs2.arena vs2.watch_stk pure_lit.toNat poff.toNat (pend.toNat - poff.toNat) := by
      rw [hpend_eq, Nat.add_sub_cancel_left, hpoff_eq, hpsz_eq]
      exact hdw2.slices pure_lit.toNat hpure_lt
    exact head_wp_jump rfl rfl (hInit (poff, h0, vs2) m2
      ⟨hs2, Nat.le_refl _, hpend_eq.symm ▸ Nat.le_add_right _ _, hel_lt, rfl, hpoff_eq.symm,
        hpsz_eq.symm, hhi_ok, hslice0⟩)
  · rintro _ ⟨p, hL, vsL⟩ mL
      ⟨hsL, hpo_le, hp_le, helL, hscL, hoffL, hszL, hhiL, hsliceL⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    have hcvL : hL.cur_vars = h0.cur_vars := hsL.frame.cur_vars
    have hws_pL : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hsL.frame.cfg
    have hwslL : vsL.watch_stk.length = hL.wcap.toNat := hsL.lens .watch_stk (by decide)
    have hlayL := (elimVar_dense_watches hsL).layout.bounds pure_lit.toNat (hcvL.symm ▸ hpure_lt)
    have hpend_ws : pend.toNat ≤ vsL.watch_stk.length :=
      hwslL.symm ▸ hpend_eq.symm ▸ hoffL ▸ hszL ▸ Nat.le_trans hlayL hsL.bounds.wlen_le
    refine ev_jnz_ult (va := p) (vb := pend) rfl rfl (fun hp_lt => ?_) (fun _ =>
      ev_pure_clear_deact_wp hF hDeact hsL hv0 hpure_lt (hpend_eq.symm ▸ Nat.le_add_right _ _)
        hpend_eq hoffL hszL helL hhiL hQ)
    have hp_ws : p.toNat < vsL.watch_stk.length := Nat.lt_of_lt_of_le hp_lt hpend_ws
    have hp1_nat : (p + 1#64).toNat = p.toNat + 1 := ev_add64 (Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hp_lt) (hwslL ▸ hpend_ws))
        hsL.bounds.wcap_lt) (by decide))
    refine ev_ld32_arr rfl hp_ws (ev_mem_carve1 .watch_stk (by decide)
        (congrArg (fun p => array (t := i32) p _) hws_pL) hsL.mem) <|
      head_wp_add rfl rfl <|
      wp_join_state (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals) (fun s => (s.1, ()))
        (EvPureNextInv F F0 F_cur hp pure_lit poff psz pend p h0 vs0 R)
        (fun _ s m' ⟨hlt, hinv⟩ => by rw [Blocks.get_here]; exact hLoop s m' hlt hinv)
        (fun _ hJstep => ?_)
    generalize hrem_eq : pend.toNat - p.toNat = rem_tot at hsliceL
    cases hsliceL with
    | empty => exact absurd hrem_eq (Nat.ne_of_gt (Nat.sub_pos_of_lt hp_lt))
    | @bin _ rem w0 hw0_get hbin_ne _ hot_lt _ htail =>
      have hw0_eq : vsL.watch_stk[p.toNat]'hp_ws = w0 :=
        Option.some.inj ((List.getElem?_eq_getElem hp_ws).symm.trans hw0_get)
      rw [hw0_eq]
      refine head_wp_and (va := w0) (vb := 0x80000000#32) rfl rfl <|
        ev_jnz_ne rfl (vb := 0#32) rfl (fun _ => ?_) (fun h0 => absurd h0 hbin_ne)
      have hrem1 : pend.toNat - (p.toNat + 1) = rem := by
        rw [← Nat.sub_sub, hrem_eq, Nat.add_sub_cancel]
      exact ev_pure_bin_branch_wp (w0 := w0) hF hRem hPush hsL hscap_ge hhidx_eq
        hscL hhiL helL hpure_lt hoffL hszL hpo_le hpend_eq hp_lt hrem1 hp1_nat
        (hcvL ▸ hot_lt) htail fun hR vsR mR hsR helR hscR hoffR hszR hhiR hslR =>
        head_wp_jump rfl rfl (hJstep (p + 1#64, hR, vsR) mR
          ⟨hp1_nat.symm ▸ ev_sub_succ hp_lt, hsR,
            hp1_nat.symm ▸ Nat.le_trans hpo_le (Nat.le_succ _),
            hp1_nat.symm ▸ Nat.succ_le_of_lt hp_lt, helR, hscR, hoffR, hszR, hhiR, hslR⟩)
    | @occ _ rem w0 cr hw0_get hcr_get hbin0 _ _ hcr_ref htail =>
      have hw0_eq : vsL.watch_stk[p.toNat]'hp_ws = w0 :=
        Option.some.inj ((List.getElem?_eq_getElem hp_ws).symm.trans hw0_get)
      have hp2_le_pend : p.toNat + 2 ≤ pend.toNat :=
        Nat.add_comm 2 p.toNat ▸ Nat.add_le_of_le_sub hp_le (hrem_eq.symm ▸ Nat.le_add_left 2 rem)
      have hp1_ws : p.toNat + 1 < vsL.watch_stk.length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hp2_le_pend hpend_ws)
      have hcr_eq : vsL.watch_stk[p.toNat + 1]'hp1_ws = cr :=
        Option.some.inj ((List.getElem?_eq_getElem hp1_ws).symm.trans hcr_get)
      have hp2_nat : ((p + 1#64) + 1#64).toNat = p.toNat + 2 := by
        rw [ev_add64 (by rw [hp1_nat]; exact Nat.lt_trans (Nat.lt_of_le_of_lt
          (Nat.le_trans hp2_le_pend (hwslL ▸ hpend_ws)) hsL.bounds.wcap_lt) (by decide)), hp1_nat]
        rfl
      rw [hw0_eq]
      refine head_wp_and (va := w0) (vb := 0x80000000#32) rfl rfl <|
        ev_jnz_ne rfl (vb := 0#32) rfl (fun hne => absurd hbin0 hne) (fun _ => ?_)
      exact ev_pure_occ_branch_wp hF hDec hPush hsL hscap_ge hhidx_eq hscL hhiL
        helL hpure_lt hoffL hszL hpend_eq hrem_eq hp1_nat hp2_nat hp1_ws hcr_eq
        hcr_ref htail fun hG vsG mG hsG helG hscG hoffG hszG hhiG hslG =>
        head_wp_jump rfl rfl (hJstep ((p + 1#64) + 1#64, hG, vsG) mG
          ⟨hp2_nat.symm ▸ ev_sub_add2 hp_lt, hsG,
            hp2_nat.symm ▸ Nat.le_trans hpo_le (Nat.le_add_right _ _),
            hp2_nat.symm ▸ hp2_le_pend, helG, hscG, hoffG, hszG, hhiG, hslG⟩)

public theorem elimVar_pure_fast_wp {Γ : Env} {F : ElimExtraFrame} (hF : ElimFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {v pl nl nn : BitVec 32}
    {h0 : FullHdr} {vs0 vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hRem : Γ.Has "kissat_remove_binary_watch" (removeBinaryWatchSpecWith F))
    (hDeact : Γ.Has "kissat_deactivate_variable" (deactivateVariableSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F))
    (hPush : Γ.Has "kissat_elim_heap_push" (elimHeapPushSpecWith F))
    (hs2 : ElimVarInv F F0 F_cur hp h0 vs0 R h0 vs2 m2)
    (hscap_ge : 2048 ≤ h0.scratch_cap.toNat)
    (hhi_ok : (vs2.scratch_buf[bveHeapIdx h0]?.getD 0#32).toNat ≤ h0.cur_vars.toNat)
    (hv0 : v.toNat < h0.cur_vars.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElimVarFrame h0 h' → DenseHdrBounds h' → ArrLensOk h' elimVarArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      TmkZeroArr vs'.tarjan_mark h'.cur_vars.toNat →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      (2048 ≤ h'.scratch_cap.toNat →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat) →
      (∀ cr ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        cr ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      (r = 1#64 ∨ r = 2#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (Eq (h'.At hp) ⋆ ArrSet h' elimVarArrs vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (evPureFastExpr (hp, v, ()) h0.watch_vec h0.values h0.scratch_buf pl nl nn) m2 := by
  dsimp only [evPureFastExpr]
  have hm2_4 := ev_sep_lr4.mpr hs2.mem
  refine ev_ld_hdr (by decide) h0.slice_extend_len hm2_4 <|
    ev_ld_hdr (by decide) h0.slice_extend_cap hm2_4 <|
    ev_jnz_uge (va := h0.extend_len) (vb := h0.extend_cap) rfl rfl
      (fun _ => ev_st_hdr (by decide) h0.slice_oom (h0.set_oom_toBytes 1#64) hm2_4
        fun mOom hmOom => head_wp_ret rfl (
          have hsOom := ev_set_oom hF hs2 hmOom
          hQ 2#64 _ _ _ hsOom.frame hsOom.bounds hsOom.lens hsOom.wit hsOom.lm hsOom.tmk
            hsOom.nodup (fun _ => hhi_ok) hsOom.refs_mono (Or.inr (Or.inl rfl))
            (fun h => by cases h) hsOom.gu23 hsOom.mem))
      (fun hel_lt => ?_)
  refine wp_join_state1 (t := i32) (α := Unit) (fun _ => if nn == 0#32 then pl else nl)
    (fun _ m' => m' = m2) ?_
    (fun _ hJ => ev_jnz_eq (va := nn) (vb := 0#32) rfl rfl
      (fun h0e => head_wp_jump rfl (by change (pl, ()) = _; rw [h0e]; rfl) (hJ () m2 rfl))
      (fun hne => head_wp_jump rfl (by change (nl, ()) = _; rw [beq_eq_false_iff_ne.mpr hne]; rfl)
        (hJ () m2 rfl)))
  intro _ _ m' hm'; subst hm'; rw [Blocks.get_here]; dsimp only
  let pure_lit := if nn == 0#32 then pl else nl
  have hpure_lt : pure_lit.toNat < 2 * h0.cur_vars.toNat := by
    dsimp only [pure_lit]; by_cases hc : (nn == 0#32) = true
    · rw [hc]; exact hpl_lt
    · rw [Bool.eq_false_iff.mpr hc]; exact hnl_lt
  refine ev_ld_hdr (by decide) h0.slice_arena hm2_4 <| ev_ld_hdr (by decide) h0.slice_watch_stk
    hm2_4 <| ev_ld_hdr (by decide) h0.slice_flags hm2_4 <| ev_ld_hdr (by decide) h0.slice_cur_vars
    hm2_4 <| wp_ternary_u32_load_sc hm2_4 _ ?_
  dsimp only
  let hidx : BitVec 32 := if BitVec.ule 16384#64 h0.scratch_cap then 4133#32 else 1059#32
  have hhidx_eq : hidx.toNat = bveHeapIdx h0 := by
    dsimp only [hidx, bveHeapIdx]; by_cases h16 : 16384 ≤ h0.scratch_cap.toNat
    · have ht : BitVec.ule 16384#64 h0.scratch_cap = true := decide_eq_true h16
      rw [ht, ite_eq_left h16]; rfl
    · have hf : BitVec.ule 16384#64 h0.scratch_cap = false := decide_eq_false h16
      rw [hf, ite_eq_right h16]; rfl
  have hdw2 := elimVar_dense_watches hs2
  have h2_lt : 2 * pure_lit.toNat + 1 < vs2.watch_vec.length :=
    (hs2.lens .watch_vec (by decide)).symm ▸ ev_2x_add1_lt
      (Nat.lt_of_lt_of_le hpure_lt (Nat.mul_le_mul_left 2 hs2.bounds.cur_vars_le))
  have h2_0 : 2 * pure_lit.toNat < vs2.watch_vec.length := Nat.lt_trans (Nat.lt_succ_self _) h2_lt
  have hwcap_ok : watchOff vs2.watch_vec pure_lit.toNat +
      watchSize vs2.watch_vec pure_lit.toNat < 2 ^ 64 := Nat.lt_trans
    (Nat.lt_of_le_of_lt (Nat.le_trans (hdw2.layout.bounds pure_lit.toNat hpure_lt)
      hs2.bounds.wlen_le) hs2.bounds.wcap_lt) (by decide)
  have hm2_wv := ev_mem_carve1 .watch_vec (by decide) rfl hs2.mem
  refine head_wp_zext (va := pure_lit) rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := pure_lit.setWidth 64) rfl rfl <|
    ev_ld32_arr (ev_shl1_u32 pure_lit) h2_0 hm2_wv <| head_wp_zext rfl (by decide) <|
    head_wp_zext (va := pure_lit) rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (va := pure_lit.setWidth 64) rfl rfl <| head_wp_add rfl rfl <|
    ev_ld32_arr (ev_shl1_add1_u32 pure_lit) h2_lt hm2_wv <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl ?_
  have hpoff_eq : ((vs2.watch_vec[2 * pure_lit.toNat]'h2_0).setWidth 64).toNat =
      watchOff vs2.watch_vec pure_lit.toNat := by
    dsimp only [watchOff]; rw [ev_z64, List.getElem?_eq_getElem h2_0]; rfl
  have hpsz_eq : ((vs2.watch_vec[2 * pure_lit.toNat + 1]'h2_lt).setWidth 64).toNat =
      watchSize vs2.watch_vec pure_lit.toNat := by
    dsimp only [watchSize]; rw [ev_z64, List.getElem?_eq_getElem h2_lt]; rfl
  have hpend_eq : (((vs2.watch_vec[2 * pure_lit.toNat]'h2_0).setWidth 64) +
      ((vs2.watch_vec[2 * pure_lit.toNat + 1]'h2_lt).setWidth 64)).toNat =
      ((vs2.watch_vec[2 * pure_lit.toNat]'h2_0).setWidth 64).toNat +
        ((vs2.watch_vec[2 * pure_lit.toNat + 1]'h2_lt).setWidth 64).toNat :=
    ev_add64 (hpoff_eq.symm ▸ hpsz_eq.symm ▸ hwcap_ok)
  exact ev_pure_loop_wp hF hRem hDeact hDec hPush hs2 hscap_ge hhidx_eq hhi_ok hel_lt
    hv0 hpure_lt hpoff_eq hpsz_eq hpend_eq hQ

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
