/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.FwdSubsumeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.ControlComb

/-! # Forward Subsumption Sub-Loop WP Lemmas, Part 1 (`Proofs.Congruence.FwdSubsumePhases`) -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence
open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Clause
/-! ## 0. Pure `Nat`, `BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem fs_get_eq {α : Type} {xs : List α} {i j : Nat} (h : i = j)
    (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by subst h; rfl
private theorem fs_sub_step {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem fs_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem fs_t32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem fs_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem fs_add1_64 {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := fs_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem fs_add1_32 {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem fs_add1_32_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < n)
    (hn : n < 2 * dimacsBound) : (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) (Nat.lt_trans hn (by decide)))
private theorem fs_xor1_lt {r : BitVec 32} {cv : Nat} (hr : r.toNat < 2 * cv) :
    (r ^^^ 1#32).toNat < 2 * cv := by
  rw [BitVec.toNat_xor]; change r.toNat ^^^ 1 < 2 * cv
  have hd : (r.toNat ^^^ 1) / 2 = r.toNat / 2 := litVar_litNeg r.toNat
  have h1 : (r.toNat ^^^ 1) / 2 < cv := hd ▸ Nat.div_lt_of_lt_mul hr
  have h2 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h1); rw [Nat.mul_succ] at h2
  have hlt := Nat.add_lt_add_left (Nat.mod_lt (r.toNat ^^^ 1) (by decide : 0 < 2))
    (2 * ((r.toNat ^^^ 1) / 2))
  rw [Nat.div_add_mod] at hlt; exact Nat.lt_of_lt_of_le hlt h2
private theorem fs_div2_lt {r : BitVec 32} {cv : Nat} (hr : r.toNat < 2 * cv) :
    (r >>> (1 : Nat)).toNat < cv := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  exact Nat.div_lt_of_lt_mul hr
private theorem fs_lit_lt_2mv {n cv mv : Nat} (hn : n < 2 * cv) (hcv : cv ≤ mv) : n < 2 * mv :=
  Nat.lt_of_lt_of_le hn (Nat.mul_le_mul_left 2 hcv)
private theorem fs_addr64_4 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * idx.toNat)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
private theorem fs_addr32_4 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  fs_z64 idx ▸ fs_addr64_4 base (idx.setWidth 64)
private theorem fs_addr32_1 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [fs_z64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem fs_addr_clit (base p64 : BitVec 64) (k : BitVec 32)
    (hlt : p64.toNat + 3 + k.toNat < 2 ^ 64) :
    base + (p64 + 3#64 + k.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (i32.bytes * (p64.toNat + 3 + k.toNat)) := by
  have hp3 := fs_add64 (a := p64) (b := 3#64) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  rw [fs_addr64_4, fs_add64 (by rw [hp3, fs_z64]; exact hlt), hp3, fs_z64]; rfl

section SepMem
variable {P P' Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
private theorem fs_ld_l (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 h) fun _ hex => loadVal_frame hex.2 (hl hex.1)
private theorem fs_st_l (h : (P ⋆ Q) m)
    (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) := Exists.elim (sep_extract_eq2 h) fun _ hex =>
  have hr := hs hex.1; ⟨storeOk_frame hex.2 hr.1, sep_eq_subst hr.2 (storeMem_frame hex.2 hr.1 v)⟩
private theorem fs_ld_r_gen (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := fs_ld_l (sep_comm P Q ▸ h) hl
private theorem fs_st_r_gen (h : (P ⋆ Q) m)
    (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  have hr := fs_st_l (sep_comm P Q ▸ h) hs; ⟨hr.1, sep_comm Q' P ▸ hr.2⟩
private theorem fs_ld_r {xs : List (Val t)} {i : Nat} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) : loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)
private theorem fs_st_r {xs : List (Val t)} {i : Nat} (v : Val t) (hb : t.bytes ≤ 2 ^ 64)
    (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
      (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have hr := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨hr.1, sep_comm (array a (xs.set i v)) P ▸ hr.2⟩
private theorem fs_hdr_ld_base {h0 : FullHdr} {hp val : BitVec 64} {off : Nat}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem fs_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m) : storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem fs_sep_carve {H X Rest R : Mem 64 → Prop} :
    (H ⋆ (X ⋆ Rest) ⋆ R) = (H ⋆ X ⋆ (Rest ⋆ R)) := by rw [← sep_assoc H X Rest, sep_assoc (H ⋆ X)]
private theorem fs_sep_pull_hr {H X Rest R : Mem 64 → Prop} :
    (H ⋆ (X ⋆ Rest) ⋆ R) = (X ⋆ (H ⋆ Rest ⋆ R)) := by
  rw [← sep_assoc H X Rest, sep_comm H X, sep_assoc X H Rest, sep_assoc X (H ⋆ Rest) R]
private theorem fs_sep_mch {H Mc Fl Rp Rest R : Mem 64 → Prop} :
    (H ⋆ (Mc ⋆ Fl ⋆ Rp ⋆ Rest) ⋆ R) = (Rp ⋆ (Mc ⋆ Fl ⋆ (H ⋆ Rest ⋆ R))) := by
  rw [fs_sep_pull_hr, sep_comm (Mc ⋆ Fl) Rp, sep_assoc]
private theorem fs_sep_rot4 {A B C D E : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) = (B ⋆ (C ⋆ D ⋆ A ⋆ E)) := by
  rw [sep_comm A B, sep_assoc B A C, sep_comm A C, ← sep_assoc B C A, sep_assoc (B ⋆ C) A D,
    sep_comm A D, ← sep_assoc (B ⋆ C) D A, sep_assoc B C D, sep_assoc B (C ⋆ D) A, sep_assoc]
private theorem fs_sep_red2 {H Ar Va Rp Lm Tm Rest R : Mem 64 → Prop} :
    (H ⋆ (Ar ⋆ Va ⋆ Rp ⋆ Lm ⋆ Tm ⋆ Rest) ⋆ R) = (Rp ⋆ (Lm ⋆ Tm ⋆ (Ar ⋆ Va) ⋆ (H ⋆ Rest ⋆ R))) := by
  rw [fs_sep_pull_hr, fs_sep_rot4]
private theorem fs_sep_red1 {H Ar Va Mc Rp Lm Tm Rest R : Mem 64 → Prop} :
    (H ⋆ (Ar ⋆ Va ⋆ Mc ⋆ Rp ⋆ Lm ⋆ Tm ⋆ Rest) ⋆ R) =
      (Rp ⋆ (Lm ⋆ Tm ⋆ (Ar ⋆ Va) ⋆ (Mc ⋆ (H ⋆ Rest ⋆ R)))) := by
  rw [fs_sep_pull_hr, fs_sep_rot4, ← sep_assoc (Lm ⋆ Tm) (Ar ⋆ Va) Mc, sep_assoc]
end SepMem

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
section Bin
variable {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
  {k : Tup Val [.bits n] → Expr Val Cont rs}
private theorem head_wp_add (ha : a.val = va) (hb : b.val = vb) (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ ⟨.add (.bits n), (a, b, ())⟩ k) m := by
  subst ha hb; simpa only [wp_let_add_eq, lift2] using h
private theorem head_wp_sub (ha : a.val = va) (hb : b.val = vb) (h : wp Γ Q X (k (va - vb, ())) m) :
    wp Γ Q X (.let_ ⟨.sub (.bits n), (a, b, ())⟩ k) m := by
  subst ha hb; simpa only [wp_let_sub_eq, lift2] using h
private theorem head_wp_mul (ha : a.val = va) (hb : b.val = vb) (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ ⟨.mul (.bits n), (a, b, ())⟩ k) m := by
  subst ha hb; simpa only [wp_let_mul_eq, lift2] using h
private theorem head_wp_and (ha : a.val = va) (hb : b.val = vb)
    (h : wp Γ Q X (k (va &&& vb, ())) m) : wp Γ Q X (.let_ ⟨.and (.bits n), (a, b, ())⟩ k) m := by
  subst ha hb; simpa only [wp_let_and_eq, lift2] using h
private theorem head_wp_or (ha : a.val = va) (hb : b.val = vb)
    (h : wp Γ Q X (k (va ||| vb, ())) m) : wp Γ Q X (.let_ ⟨.or (.bits n), (a, b, ())⟩ k) m := by
  subst ha hb; simpa only [wp_let_or_eq, lift2] using h
private theorem head_wp_xor (ha : a.val = va) (hb : b.val = vb)
    (h : wp Γ Q X (k (va ^^^ vb, ())) m) : wp Γ Q X (.let_ ⟨.xor (.bits n), (a, b, ())⟩ k) m := by
  subst ha hb; simpa only [wp_let_xor_eq, lift2] using h
private theorem head_wp_shl_imm {c : Nat} (ha : a.val = va) (hc : b.val.toNat % n = c)
    (h : wp Γ Q X (k (va <<< c, ())) m) : wp Γ Q X (.let_ ⟨.shl (.bits n), (a, b, ())⟩ k) m := by
  subst ha; rw [wp_let_shl_eq]; simpa only [lift2, hc] using h
private theorem head_wp_lshr_imm {c : Nat} (ha : a.val = va) (hc : b.val.toNat % n = c)
    (h : wp Γ Q X (k (va >>> c, ())) m) : wp Γ Q X (.let_ ⟨.lshr (.bits n), (a, b, ())⟩ k) m := by
  subst ha; rw [wp_let_lshr_eq]; simpa only [lift2, hc] using h
end Bin
section Cast
variable {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n}
  {k : Tup Val [.bits w] → Expr Val Cont rs}
private theorem head_wp_zext (ha : a.val = va) (_ : n ≤ w)
    (h : wp Γ Q X (k (va.setWidth w, ())) m) :
    wp Γ Q X (.let_ ⟨.zext n w, (a, ())⟩ k) m := by subst ha; rw [wp_let_zext_eq]; exact h
private theorem head_wp_sext (ha : a.val = va) (_ : n ≤ w)
    (h : wp Γ Q X (k (va.signExtend w, ())) m) :
    wp Γ Q X (.let_ ⟨.sext n w, (a, ())⟩ k) m := by subst ha; rw [wp_let_sext_eq]; exact h
private theorem head_wp_trunc (ha : a.val = va) (_ : w ≤ n)
    (h : wp Γ Q X (k (va.setWidth w, ())) m) :
    wp Γ Q X (.let_ ⟨.trunc n w, (a, ())⟩ k) m := by subst ha; rw [wp_let_trunc_eq]; exact h
end Cast
private theorem head_wp_cmp_bits {o : CmpOp} {n : Nat} {a b : Arg Val (.bits n)}
    {va vb : BitVec n} {k : Tup Val [.bool] → Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (h : wp Γ Q X (k (o.evalBits va vb, ())) m) :
    wp Γ Q X (.let_ ⟨.cmp o (.bits n) .bool rfl, (a, b, ())⟩ k) m := by
  subst ha hb; simpa only [wp_let_cmp_eq, cast_eq, liftCmp] using h
private theorem head_wp_jnz {c : Arg Val .bool} {vc : Bool} {e₁ e₂ : Expr Val Cont rs}
    (hc : c.val = vc) (h₁ : vc = true → wp Γ Q X e₁ m) (h₂ : vc = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz c e₁ e₂) m := ⟨fun h => h₁ (hc ▸ h), fun h => h₂ (hc ▸ h)⟩
private theorem head_wp_jump {ts : List Ty} {L L' : Cont ts} {args : Tup (Arg Val) ts}
    {vs : Tup Val ts} (hL : L = L') (hvs : vals args = vs) (h : L' vs m) :
    wp Γ Q X (.jump L args) m := by subst hL hvs; exact h
private theorem head_wp_ret {args : Tup (Arg Val) rs} {vs : Tup Val rs} (hvs : vals args = vs)
    (h : Q vs m) : wp Γ Q X (.ret args) m := by subst hvs; exact h
private theorem head_wp_call {as bs : List Ty} {hint : InlineHint} {f : Sym}
    {args : Tup (Arg Val) as} {vs : Tup Val as} {k : Tup Val bs → Expr Val Cont rs}
    (hvs : vals args = vs) (h : Γ f as bs vs m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f (hint := hint) args k) m := by subst hvs; exact wp_call_of_spec args k h
end HeadKit

section HeadHelpers
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
private theorem fs_wp_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat} {A B : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ A ⋆ B) m)
    (hk : wp Γ Q X (k val) m) : wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm (BitVec.ofNat 64 off),
      ()))⟩ fun p => .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, fs_ld_l hm fun a => fs_ld_l a (fs_hdr_ld_base hoff hs), hk⟩
private theorem fs_wp_st_hdr {h h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat}
    {A B : Mem 64 → Prop} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hm : (Eq (h.At hp) ⋆ A ⋆ B) m) (hk : ∀ m', (Eq (h1.At hp) ⋆ A ⋆ B) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm (BitVec.ofNat 64 off), ()))⟩ fun p =>
      .store (t := i64) (.var v) (.var p.1) k) m := head_wp_add rfl rfl
  (let r := fs_st_l hm fun a => fs_st_l a (fs_hdr_st_base hoff hs hu); ⟨r.1, hk _ r.2⟩)
section Jnz
variable {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [i64]}
private theorem fs_jnz_ult (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n), (a, (b, ()))⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true ((evalBits_ult_eq _ _).symm.trans h)))
    (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false ((evalBits_ult_eq _ _).symm.trans h))))
private theorem fs_jnz_ule (hT : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ule (.bits n), (a, (b, ()))⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true ((evalBits_ule_eq _ _).symm.trans h)))
    (fun h => hF (Nat.lt_of_not_ge (of_decide_eq_false ((evalBits_ule_eq _ _).symm.trans h))))
private theorem fs_jnz_ugt (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true ((evalBits_ugt_eq _ _).symm.trans h)))
    (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false ((evalBits_ugt_eq _ _).symm.trans h))))
private theorem fs_jnz_ne (hT : a.val ≠ b.val → wp Γ Q X e₁ m)
    (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n), (a, (b, ()))⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp ((evalBits_ne_bne a.val b.val).symm.trans h)))
    (fun h => hF (bne_eq_false_iff_eq.mp ((evalBits_ne_bne a.val b.val).symm.trans h)))
private theorem fs_jnz_eq (hT : a.val = b.val → wp Γ Q X e₁ m)
    (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n), (a, (b, ()))⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp ((evalBits_eq_beq a.val b.val).symm.trans h)))
    (fun h => hF (beq_eq_false_iff_ne.mp ((evalBits_eq_beq a.val b.val).symm.trans h)))
end Jnz
private theorem fs_jnz_sgt0_i8 {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p0 => .let_ ⟨.sext 8 32, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.sext 8 32, (.var p0.1, ())⟩ fun p2 =>
      .let_ ⟨.cmp .sgt i32, (.var p1.1, (.var p2.1, ()))⟩ fun p3 => .jnz (.var p3.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem fs_jnz_slt0_i8 {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : (x.signExtend 32).slt 0#32 = true → wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p0 => .let_ ⟨.sext 8 32, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.sext 8 32, (.var p0.1, ())⟩ fun p2 =>
      .let_ ⟨.cmp .slt i32, (.var p1.1, (.var p2.1, ()))⟩ fun p3 => .jnz (.var p3.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl
      (fun h => hT (evalBits_slt_eq _ _ ▸ h)) (fun _ => hF)
private theorem fs_jnz_ne0_u8 {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p0 => .let_ ⟨.zext 8 32, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var p0.1, ())⟩ fun p2 =>
      .let_ ⟨.cmp .ne i32, (.var p1.1, (.var p2.1, ()))⟩ fun p3 => .jnz (.var p3.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => hT) (fun _ => hF)
private theorem fs_jnz_eq0_u8 {x : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : wp Γ Q X e₁ m) (hF : x ≠ 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p0 => .let_ ⟨.zext 8 32, (.var x, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var p0.1, ())⟩ fun p2 =>
      .let_ ⟨.cmp .eq i32, (.var p1.1, (.var p2.1, ()))⟩ fun p3 => .jnz (.var p3.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => hT) fun h =>
      hF fun hx => by subst hx; exact Bool.noConfusion (evalBits_eq_beq _ _ ▸ h)
private theorem fs_wp_ld32_64 {base idx : BitVec 64} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.1, ()))⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (fs_addr64_4 base idx).symm ▸ hl, hk⟩
private theorem fs_wp_st32_64 {base idx : BitVec 64} {v : Arg Val i32} {P' : Mem 64 → Prop}
    {k : Expr Val Cont [i64]} (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) v.val))
    (hk : ∀ m', P' m' → wp Γ Q X k m') : wp Γ Q X (.let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩
      fun p1 => .let_ ⟨.add i64, (.var base, (.var p1.1, ()))⟩ fun p2 =>
      .store (t := i32) v (.var p2.1) k) m := head_wp_mul rfl rfl <| head_wp_add rfl rfl
  ⟨(fs_addr64_4 base idx).symm ▸ hs.1, hk _ ((fs_addr64_4 base idx).symm ▸ hs.2)⟩
private theorem fs_wp_ld32_32 {base : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.1, ()))⟩ fun p2 => .load i32 (.var p2.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨v, (fs_addr32_4 base idx).symm ▸ hl, hk⟩
private theorem fs_wp_st32_32 {base : BitVec 64} {idx : BitVec 32} {v : Arg Val i32}
    {P' : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P' (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * idx.toNat)) v.val))
    (hk : ∀ m', P' m' → wp Γ Q X k m') : wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.1, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.1, ()))⟩ fun p2 =>
        .store (t := i32) v (.var p2.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨(fs_addr32_4 base idx).symm ▸ hs.1, hk _ ((fs_addr32_4 base idx).symm ▸ hs.2)⟩
private theorem fs_wp_ld8_32 {base : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont [i64]}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var base, (.var p0.1, ()))⟩ fun p1 => .load i8 (.var p1.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ⟨v, (fs_addr32_1 base idx).symm ▸ hl, hk⟩
private theorem fs_wp_st8_32 {base : BitVec 64} {idx c : BitVec 32} {P' : Mem 64 → Prop}
    {k : Expr Val Cont [i64]} (hs : storeOk m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) ∧
      P' (storeMem m i8 (base + BitVec.ofNat 64 (i8.bytes * idx.toNat)) (c.setWidth 8)))
    (hk : ∀ m', P' m' → wp Γ Q X k m') : wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun p0 =>
      .let_ ⟨.add i64, (.var base, (.var p0.1, ()))⟩ fun p1 =>
      .let_ ⟨.trunc 32 8, (.imm c, ())⟩ fun p2 => .store (t := i8) (.var p2.1) (.var p1.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide)
    ⟨(fs_addr32_1 base idx).symm ▸ hs.1, hk _ ((fs_addr32_1 base idx).symm ▸ hs.2)⟩
private theorem fs_wp_ld_clit {base p64 : BitVec 64} {k : BitVec 32} {v : BitVec 32}
    {cont : Val i32 → Expr Val Cont [i64]} (hlt : p64.toNat + 3 + k.toNat < 2 ^ 64)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * (p64.toNat + 3 + k.toNat))) = some v)
    (hk : wp Γ Q X (cont v) m) : wp Γ Q X (.let_ ⟨.add i64, (.var p64, (.imm 3, ()))⟩ fun p2 =>
      .let_ ⟨.zext 32 64, (.var k, ())⟩ fun p3 => .let_ ⟨.add i64, (.var p2.1, (.var p3.1, ()))⟩
      fun p4 => .let_ ⟨.mul i64, (.var p4.1, (.imm 4, ()))⟩ fun p5 =>
      .let_ ⟨.add i64, (.var base, (.var p5.1, ()))⟩ fun p6 => .load i32 (.var p6.1) cont) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨v, (fs_addr_clit base p64 k hlt).symm ▸ hl, hk⟩
end HeadHelpers

/-! ## 1. Last-Irredundant Scan & Dense-Propagate Tail -/

@[expose] public noncomputable def fs_last_irred_expr {V : Ty → Type} {L : List Ty → Type}
    (h pArena : V i64) (kExit : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64]]) (fun Jex => .cons kExit .nil) fun Jex =>
  .group (sig := [[i64, i64]]) (fun Jp => .cons (fun pp =>
    .let_ ⟨.add i64, (.var h, (.imm 48, ()))⟩ fun pa => .load i64 (.var pa.1) fun alen =>
    .let_ ⟨.cmp .ult i64, (.var pp.2.1, (.var alen, ()))⟩ fun pc => .jnz (.var pc.1)
      (.let_ ⟨.mul i64, (.var pp.2.1, (.imm 4, ()))⟩ fun p1 =>
       .let_ ⟨.add i64, (.var pArena, (.var p1.1, ()))⟩ fun p2 =>
       .load i32 (.var p2.1) fun hdr =>
       .group (sig := [[i64]]) (fun Jli => .cons (fun pli =>
          .let_ ⟨.trunc 64 32, (.var pp.2.1, ())⟩ fun p32 =>
          .call "kissat_arena_next" (as := [i64, i32]) (bs := [i32])
            (Arg.var h, (Arg.var p32.1, ())) fun pnp32 =>
          .let_ ⟨.zext 32 64, (.var pnp32.1, ())⟩ fun np =>
          .let_ ⟨.cmp .ule i64, (.var np.1, (.var pp.2.1, ()))⟩ fun pbr =>
          .jnz (.var pbr.1) (.jump Jex.1 (.var pli.1, (.var pp.2.1, ())))
            (.jump Jp.1 (.var pli.1, (.var np.1, ())))) .nil) fun Jli =>
       .let_ ⟨.or i32, (.imm 524288, (.imm 4194304, ()))⟩ fun pm =>
       .let_ ⟨.and i32, (.var hdr, (.var pm.1, ()))⟩ fun pand =>
       .let_ ⟨.cmp .eq i32, (.var pand.1, (.imm 0, ()))⟩ fun peq =>
       .jnz (.var peq.1) (.jump Jli.1 (.var pp.2.1, ())) (.jump Jli.1 (.var pp.1, ())))
      (.jump Jex.1 (.var pp.1, (.var pp.2.1, ())))) .nil)
  fun Jp => .jump Jp.1 (.imm 18446744073709551615, (.imm 0, ()))

public theorem fs_last_irred_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {hp : BitVec 64}
    {kExit : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m0)
    (hk : ∀ (last_irred p_f : Val i64), wp Γ Q X (kExit (last_irred, p_f, ())) m0) :
    wp Γ Q X (fs_last_irred_expr hp h.arena kExit) m0 := by
  have hac := hst.core.bounds.arena_cap_lt; have har_le := hst.core.bounds.arena_len_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hst.arr_lens .arena (by decide)
  have har_ok := cg_arenaOk_of_dense hst.core.bounds har_len
  rw [fs_carve_arena, fs_sep_carve] at hm0; unfold fs_last_irred_expr
  refine wp_join_state_pure (α := Val i64 × Val i64) (fun s => (s.1, s.2, ())) (fun _ => True)
    (fun _ s _ => hk s.1 s.2) fun Jex hJex => ?_
  refine wp_while_record_pure (α := Val i64 × Val i64) (fun s => (s.1, s.2, ()))
    (fun s => h.arena_len.toNat - s.2.toNat)
    (fun s => s.2.toNat ≤ h.arena_len.toNat ∧
      (s.2.toNat = h.arena_len.toNat ∨ s.2.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat))
    (fun Jp hJp => head_wp_jump rfl rfl <| hJp (18446744073709551615#64, 0#64)
      ⟨Nat.zero_le _, (Nat.eq_zero_or_pos h.arena_len.toNat).elim (fun hz => Or.inl hz.symm)
        (fun hpos => Or.inr (cg_arenaClauseRefs_zero_mem hst.core.witness.arena hpos))⟩)
    (fun Jp s ⟨_, hp_mem⟩ ihp => ?_)
  refine fs_wp_ld_hdr (off := 48) (by decide) h.slice_arena_len hm0 <| fs_jnz_ult ?_ fun _ =>
    head_wp_jump rfl rfl (hJex s trivial)
  intro hp_lt
  have hp_ref := hp_mem.resolve_left (Nat.ne_of_lt hp_lt)
  have hp_arr : s.2.toNat < vs.arena.length := har_len.symm ▸ Nat.lt_of_lt_of_le hp_lt har_le
  have hp_lt32 : s.2.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hp_lt (Nat.le_trans har_le (Nat.le_of_lt hac))) (by decide)
  refine fs_wp_ld32_64 (fs_ld_l hm0 (fs_ld_r (t := i32) (by decide) hp_arr)) ?_
  refine wp_join_state_pure (α := Val i64) (fun li' => (li', ())) (fun _ => True)
    (fun _ li' _ => ?_) (fun Jli hJli => head_wp_or rfl rfl <| head_wp_and rfl rfl <|
      fs_jnz_eq (fun _ => head_wp_jump rfl rfl (hJli s.2 trivial))
        (fun _ => head_wp_jump rfl rfl (hJli s.1 trivial)))
  have hp_wf := hst.core.witness.arena.refs_wf s.2.toNat hp_ref
  have hp_32n : (s.2.setWidth 32).toNat = s.2.toNat := fs_t32 hp_lt32
  refine head_wp_trunc rfl (by decide) <| head_wp_call (vs := (hp, s.2.setWidth 32, ())) rfl <|
    hNext _ _ _ _ ⟨h, vs.arena, _, har_ok, hm0, ?_⟩
  let np_nat := arenaNextOff vs.arena h.arena_len.toNat s.2.toNat
  have hnp_gt : s.2.toNat < np_nat := Nat.lt_of_lt_of_le
    (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_trans (Nat.le_add_right _ _) hp_wf.2.2.1)
  have hnp_le : np_nat ≤ h.arena_len.toNat := hp_wf.2.2.2.1
  have hnp_lt32 : np_nat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hnp_le har_le) hac) (by decide)
  have hnp_n : ((BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat
      (s.2.setWidth 32).toNat)).setWidth 64).toNat = np_nat := by
    rw [fs_z64, hp_32n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnp_lt32]
  refine head_wp_zext (va := BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat
      (s.2.setWidth 32).toNat)) rfl (by decide) <| fs_jnz_ule
    (fun _ => head_wp_jump rfl rfl (hJex (li', s.2) trivial)) fun _ =>
    head_wp_jump rfl rfl <| ihp (li', _)
      (by dsimp only; rw [hnp_n]; exact Nat.sub_lt_sub_left hp_lt hnp_gt)
      ⟨hnp_n ▸ hnp_le, hnp_n ▸ cg_arenaClauseRefs_next_or_end hst.core.witness.arena hp_ref⟩

@[expose] public noncomputable def fs_finish_dense_prop_expr {V : Ty → Type} {L : List Ty → Type}
    (h : V i64) : Expr V L [i64] :=
  .group (sig := [[]]) (fun Jscf => .cons (fun _ =>
     .group (sig := [[i64]]) (fun Jr => .cons (fun r => .ret (.var r.1, ())) .nil) fun Jr =>
     .let_ ⟨.add i64, (.var h, (.imm 1024, ()))⟩ fun pa => .load i64 (.var pa.1) fun ldi =>
     .let_ ⟨.cmp .ne i64, (.var ldi, (.imm 0, ()))⟩ fun pb =>
     .jnz (.var pb.1) (.jump Jr.1 (.imm 20, ())) (.jump Jr.1 (.imm 1, ()))) .nil) fun Jscf =>
  .let_ ⟨.add i64, (.var h, (.imm 152, ()))⟩ fun p1 => .load i64 (.var p1.1) fun pr =>
  .let_ ⟨.add i64, (.var h, (.imm 144, ()))⟩ fun p2 => .load i64 (.var p2.1) fun te =>
  .let_ ⟨.cmp .ult i64, (.var pr, (.var te, ()))⟩ fun pc => .jnz (.var pc.1)
    (.call "kissat_dense_propagate" (as := [i64]) (bs := [.bool]) (Arg.var h, ()) fun ok =>
     .jnz (.var ok.1) (.jump Jscf.1 ()) (.ret (.imm 20, ())))
    (.jump Jscf.1 ())

public theorem fs_finish_dense_prop_wp (Γ : Env)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64} {hp : BitVec 64}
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
    wp Γ Q X (fs_finish_dense_prop_expr hp) m := by
  unfold fs_finish_dense_prop_expr
  refine wp_join_state0 (α := FullHdr × ArrVals)
    (fun s mf => CongCoreState F0 F_cur congFwdSubsumeArrs h0 s.1 vs0 s.2 ∧
      FwdArenaTail h0 vs0 s.2 ∧ CongLitMarksClear s.1.max_vars.toNat s.2.lit_mark ∧
      (Eq (s.1.At hp) ⋆ ArrSet s.1 congFwdSubsumeArrs s.2 ⋆ R) mf)
    (fun _ s mf ⟨hstf, htailf, hlmf, hmf⟩ => ?_) fun Jscf hJscf => ?_
  · refine wp_join_state_pure (α := Val i64) (fun r => (r, ()))
      (fun r => (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
      (fun _ r ⟨hd, hu⟩ => head_wp_ret rfl (hQ r s.1 s.2 mf hstf htailf hlmf hd hu hmf))
      fun Jr hJr => fs_wp_ld_hdr (off := 1024) (by decide) s.1.slice_inconsistent hmf <|
        fs_jnz_ne (fun hne => head_wp_jump rfl rfl <| hJr 20#64
          ⟨Or.inr rfl, fun _ => cg_unsat_of_inconsistent hstf.core.witness hne⟩)
          (fun _ => head_wp_jump rfl rfl <| hJr 1#64 ⟨Or.inl rfl, fun h => by cases h⟩)
  · refine fs_wp_ld_hdr (off := 152) (by decide) h.slice_propagated hm <|
      fs_wp_ld_hdr (off := 144) (by decide) h.slice_trail_end hm <|
      fs_jnz_ult ?_ fun _ => head_wp_jump rfl rfl (hJscf (h, vs) m ⟨hst, htail, hlm, hm⟩)
    intro _
    have hm_dp : (Eq (h.At hp) ⋆ ArrSet h densePropArrs vs ⋆
        (ArrSet h (congFwdSubsumeArrs.filter (· ∉ densePropArrs)) vs ⋆ R)) m := by
      rw [fs_carve_denseProp, fs_sep_carve] at hm; exact hm
    refine head_wp_call (vs := (hp, ())) rfl <| hDenseProp _ _ _ _
      ⟨h, F0, F_cur, vs, _, hst.core.bounds,
      fun a ha => hst.arr_lens a (densePropArrs_sub_fwdSubsume ha),
      cg_coreDense_to_level0 hst.core, hst.core.nodup, hst.core.dense_nonzero, hm_dp, ?_⟩
    intro dp_ok hd vsd_raw md hd_frame hdb_d hlen_dp hlw_d hnodup_d hte_le _hdp_ok hdp_false hmd
    let vsd := cgOverlay densePropArrs vsd_raw vs
    have hst_d := cg_coreState_of_denseProp hst hd_frame hdb_d hlen_dp hlw_d hnodup_d hte_le
    have htail_d : FwdArenaTail h0 vs0 vsd := fun idx hidx => by
      have har_e : vsd.arena = vsd_raw.arena := cgOverlay_mem (a := .arena) (by decide)
      rw [har_e]
      exact (hd_frame.arena_tail idx (hst.hdr.arena_len.symm ▸ hidx)).trans (htail idx hidx)
    have hlm_d : CongLitMarksClear hd.max_vars.toNat vsd.lit_mark := by
      have hmv : hd.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hd_frame.hdr.cfg
      have hlme : vsd.lit_mark = vs.lit_mark := cgOverlay_not_mem (a := .lit_mark) (by decide)
      rw [hmv, hlme]; exact hlm
    have hmd_pack : (Eq (hd.At hp) ⋆ ArrSet hd congFwdSubsumeArrs vsd ⋆ R) md := by
      have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ densePropArrs)) vs =
          ArrSet hd (congFwdSubsumeArrs.filter (· ∉ densePropArrs)) vs :=
        ArrSet.congr_hdr hd_frame.hdr.cfg
      rw [cgOverlay_arrSet densePropArrs_sub_fwdSubsume congFwdSubsumeArrs_nodup (by decide),
        ← hrest, fs_sep_carve]; exact hmd
    exact head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl (hJscf (hd, vsd) md ⟨hst_d, htail_d, hlm_d, hmd_pack⟩))
      fun hf => head_wp_ret rfl <| hQ 20#64 hd vsd md hst_d htail_d hlm_d (Or.inr rfl)
        (fun _ => (hdp_false hf).1) hmd_pack

/-! ## 2. Literal-Mark Clear & Match-Init Loops -/

@[expose] public noncomputable def fs_clear_lm_expr {V : Ty → Type} {L : List Ty → Type}
    (pLitMark pTmp : V i64) (msz : V i32) (kExit : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32]]) (fun Js => .cons (fun p =>
    .let_ ⟨.cmp .ult i32, (.var p.1, (.var msz, ()))⟩ fun p_cmp =>
    .jnz (.var p_cmp.1)
      (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p1 =>
       .let_ ⟨.mul i64, (.var p1.1, (.imm 4, ()))⟩ fun p2 =>
       .let_ ⟨.add i64, (.var pTmp, (.var p2.1, ()))⟩ fun p3 => .load i32 (.var p3.1) fun ld =>
       .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p4 =>
       .let_ ⟨.add i64, (.var pLitMark, (.var p4.1, ()))⟩ fun p5 =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p6 =>
       .store (t := i8) (.var p6.1) (.var p5.1)
         (.let_ ⟨.add i32, (.var p.1, (.imm 1, ()))⟩ fun p7 => .jump Js.1 (.var p7.1, ())))
      kExit) .nil) (fun Js => .jump Js.1 (.imm 0, ()))

public theorem fs_clear_lm_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m_in : Mem 64} {hp : BitVec 64} {msz : Val i32} {kExit : Expr Val Cont [i64]}
    (hst0 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm_in : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m_in)
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk0 : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat vs.tmp_lits vs.lit_mark)
    (hk : ∀ (lm' : List (BitVec 8)) (mc : Mem 64),
      let vs' := vs.set .lit_mark lm'
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs' →
      CongLitMarksClear h.max_vars.toNat lm' →
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs' ⋆ R) mc → wp Γ Q X kExit mc) :
    wp Γ Q X (fs_clear_lm_expr h.lit_mark h.tmp_lits msz kExit) m_in := by
  have hcv_le := hst0.core.bounds.cur_vars_le
  have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hst0.arr_lens .tmp_lits (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst0.arr_lens .lit_mark (by decide)
  rw [fs_carve_clearLm, fs_sep_pull_hr] at hm_in
  let R' := Eq (h.At hp) ⋆ ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark])) vs ⋆ R
  unfold fs_clear_lm_expr
  refine wp_while_state (α := Val i32 × List (BitVec 8)) (fun s => (s.1, ()))
    (fun s => msz.toNat - s.1.toNat)
    (fun s mc => s.1.toNat ≤ msz.toNat ∧ s.2.length = 2 * h.max_vars.toNat ∧
      (∀ l < 2 * h.max_vars.toNat, s.2[l]?.getD 0#8 = 0#8 ∨
        (∃ j, s.1.toNat ≤ j ∧ j < msz.toNat ∧
          (vs.tmp_lits[j]?.getD 0#32).toNat = l ∧ l < 2 * h.cur_vars.toNat)) ∧
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.lit_mark s.2 ⋆ R') mc)
    (fun Jc hJc => head_wp_jump rfl rfl <| hJc (0#32, vs.lit_mark) m_in
      ⟨Nat.zero_le _, hlm_len, fsMarkOk_clear_zero hmk0, hm_in⟩)
    (fun Jc s mc ⟨hkc_le, hlml, hlmc, hmc⟩ ihc => ?_)
  refine fs_jnz_ult ?_ fun hge => ?_
  · intro hkc_lt
    have hkc1 := fs_add1_32 hkc_lt
    have hkc_arr : s.1.toNat < vs.tmp_lits.length :=
      htmp_len.symm ▸ Nat.lt_of_lt_of_le hkc_lt (Nat.le_trans hmsz_cv hcv_le)
    let rk := vs.tmp_lits[s.1.toNat]'hkc_arr
    have hrk_lt : rk.toNat < 2 * h.cur_vars.toNat := by
      have h1 := hmk0.1 s.1.toNat hkc_lt
      rwa [List.getElem?_eq_getElem hkc_arr, Option.getD_some] at h1
    have hrk_arr : rk.toNat < s.2.length := hlml.symm ▸ fs_lit_lt_2mv hrk_lt hcv_le
    refine fs_wp_ld32_32 (fs_ld_l hmc (loadVal_array (t := i32) (by decide) hkc_arr)) <|
      fs_wp_st8_32 (fs_st_l hmc (fs_st_r (t := i8) 0#8 (by decide) hrk_arr)) fun m' hm' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihc (s.1 + 1#32, s.2.set rk.toNat 0#8) m' (hkc1 ▸ fs_sub_step hkc_lt)
        ⟨hkc1 ▸ hkc_lt, by rw [List.length_set]; exact hlml,
          hkc1 ▸ fs_lm_clear_step hkc_lt hkc_arr hrk_arr hlmc, hm'⟩
  · have hkc_eq : s.1.toNat = msz.toNat := Nat.le_antisymm hkc_le hge
    let vs' := vs.set .lit_mark s.2
    have hst' := fs_coreState_set_arr hst0 (a := .lit_mark) (xs := s.2) (by decide) hlml
    have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark])) vs' =
        ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.tmp_lits, .lit_mark])) vs :=
      ArrSet.congr_vals fun a ha =>
        have hf := of_decide_eq_true (List.mem_filter.mp ha).2
        ArrVals.get_set_ne (a := .lit_mark) vs (fun he => hf (by subst he; decide)) s.2
    have hm_out : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs' ⋆ R) mc := by
      rw [fs_carve_clearLm h vs', fs_sep_pull_hr, hrest]; exact hmc
    exact hk s.2 mc hst' (fsMarkOk_clear_done (hkc_eq ▸ hlmc)) hm_out

@[expose] public noncomputable def fs_mch_init_expr {V : Ty → Type} {L : List Ty → Type}
    (pMinClr pFlags pRepr cv64 : V i64) (kExit : Tup V [i64, .bool] → Expr V L [i64]) :
    Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Ji => .cons (fun p =>
    .let_ ⟨.cmp .ult i64, (.var p.1, (.var cv64, ()))⟩ fun p_lt =>
    .jnz (.var p_lt.1)
      (.let_ ⟨.mul i64, (.var p.1, (.imm 4, ()))⟩ fun p2 =>
       .let_ ⟨.add i64, (.var pMinClr, (.var p2.1, ()))⟩ fun p3 =>
       .store (t := i32) (.imm 0) (.var p3.1)
         (.let_ ⟨.add i64, (.var p.1, (.imm 1, ()))⟩ fun pi1 => .jump Ji.1 (.var pi1.1, ())))
      (.group (sig := [[i64, .bool]]) (fun Jm => .cons (fun pm =>
         .let_ ⟨.cmp .ult i64, (.var pm.1, (.var cv64, ()))⟩ fun pm_lt =>
         .jnz (.var pm_lt.1)
           (.group (sig := [[.bool]]) (fun Jhm => .cons (fun phm =>
              .let_ ⟨.add i64, (.var pm.1, (.imm 1, ()))⟩ fun pm1 =>
              .jump Jm.1 (.var pm1.1, (.var phm.1, ()))) .nil) fun Jhm =>
            .let_ ⟨.mul i64, (.var pm.1, (.imm 4, ()))⟩ fun pm_off =>
            .let_ ⟨.add i64, (.var pFlags, (.var pm_off.1, ()))⟩ fun pm_ptr =>
            .load i32 (.var pm_ptr.1) fun ldf =>
            .let_ ⟨.and i32, (.var ldf, (.imm 1, ()))⟩ fun pm_and =>
            .let_ ⟨.cmp .ne i32, (.var pm_and.1, (.imm 0, ()))⟩ fun pm_ne =>
            .jnz (.var pm_ne.1)
              (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_s1 =>
               .let_ ⟨.shl i64, (.var pm.1, (.var p_s1.1, ()))⟩ fun p_sh =>
               .let_ ⟨.trunc 64 32, (.var p_sh.1, ())⟩ fun p_lit =>
               .call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
                 (Arg.var pRepr, (Arg.var p_lit.1, ())) fun p_rr =>
               .group (sig := [[.bool]]) (fun Jhm2 => .cons (fun phm2 =>
                  .jump Jhm.1 (.var phm2.1, ())) .nil) fun Jhm2 =>
                .let_ ⟨.cmp .ne i32, (.var p_rr.1, (.var p_lit.1, ()))⟩ fun p_neq =>
                .jnz (.var p_neq.1)
                  (.let_ ⟨.mul i64, (.var pm.1, (.imm 4, ()))⟩ fun q1 =>
                   .let_ ⟨.add i64, (.var pMinClr, (.var q1.1, ()))⟩ fun q2 =>
                   .store (t := i32) (.imm 1) (.var q2.1)
                     (.let_ ⟨.lshr i32, (.var p_rr.1, (.imm 1, ()))⟩ fun q3 =>
                      .let_ ⟨.zext 32 64, (.var q3.1, ())⟩ fun q4 =>
                      .let_ ⟨.mul i64, (.var q4.1, (.imm 4, ()))⟩ fun q5 =>
                      .let_ ⟨.add i64, (.var pMinClr, (.var q5.1, ()))⟩ fun q6 =>
                      .store (t := i32) (.imm 1) (.var q6.1) (.jump Jhm2.1 (.imm true, ()))))
                  (.jump Jhm2.1 (.var pm.2.1, ())))
              (.jump Jhm.1 (.var pm.2.1, ())))
           (kExit pm)) .nil) fun Jm => .jump Jm.1 (.imm 0, (.imm false, ())))) .nil)
  fun Ji => .jump Ji.1 (.imm 0, ())

public theorem fs_mch_init_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {hp : BitVec 64}
    {kExit : Tup Val [i64, .bool] → Expr Val Cont [i64]}
    (hst0 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m0)
    (hk : ∀ (i2 : Val i64) (hmch : Bool) (vs2 : ArrVals) (m2 : Mem 64),
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs2 →
      vs2.arena = vs.arena → vs2.values = vs.values → vs2.tmp_lits = vs.tmp_lits →
      vs2.lit_mark = vs.lit_mark → vs2.scratch_buf = vs.scratch_buf →
      vs2.watch_vec = vs.watch_vec → vs2.watch_stk = vs.watch_stk →
      vs2.work_stk2 = vs.work_stk2 →
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs2 ⋆ R) m2 →
      wp Γ Q X (kExit (i2, hmch, ())) m2) :
    wp Γ Q X (fs_mch_init_expr h.min_clr h.flags h.repr h.cur_vars kExit) m0 := by
  have hmx := hst0.core.bounds.max_vars_lt; have hcv_le := hst0.core.bounds.cur_vars_le
  have hmc_len : vs.min_clr.length = h.max_vars.toNat := hst0.arr_lens .min_clr (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hst0.arr_lens .flags (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hst0.arr_lens .repr (by decide)
  rw [fs_carve_mchInit, fs_sep_mch] at hm0
  let R' := Eq (h.At hp) ⋆ ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.min_clr, .flags, .repr])) vs ⋆
    R
  unfold fs_mch_init_expr
  refine wp_while_state (α := Val i64 × List (BitVec 32)) (fun s => (s.1, ()))
    (fun s => h.cur_vars.toNat - s.1.toNat)
    (fun s mi => s.1.toNat ≤ h.cur_vars.toNat ∧ s.2.length = h.max_vars.toNat ∧
      (array (t := i32) h.repr vs.repr ⋆
        (array (t := i32) h.min_clr s.2 ⋆ array (t := i32) h.flags vs.flags ⋆ R')) mi)
    (fun J0 hJ0 => head_wp_jump rfl rfl <| hJ0 (0#64, vs.min_clr) m0 ⟨Nat.zero_le _, hmc_len, hm0⟩)
    (fun J0 s mi ⟨_, hmcl, hmi⟩ ihi => ?_)
  refine fs_jnz_ult ?_ fun _ => ?_
  · intro hi_lt
    have hi1 := fs_add1_64 hi_lt
    have hi_mc : s.1.toNat < s.2.length := hmcl.symm ▸ Nat.lt_of_lt_of_le hi_lt hcv_le
    refine fs_wp_st32_64
      (fs_st_r_gen hmi fun a => fs_st_l a (store_array (t := i32) 0#32 (by decide) hi_mc))
      fun m' hm' => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihi (s.1 + 1#64, s.2.set s.1.toNat 0#32) m' (hi1 ▸ fs_sub_step hi_lt)
          ⟨hi1 ▸ hi_lt, by rw [List.length_set]; exact hmcl, hm'⟩
  · clear J0 ihi hm0
    let MchSt := fun (mc2 repr2 : List (BitVec 32)) (mi2 : Mem 64) =>
      mc2.length = h.max_vars.toNat ∧ repr2.length = 2 * h.max_vars.toNat ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr2 ∧
      (array (t := i32) h.repr repr2 ⋆
        (array (t := i32) h.min_clr mc2 ⋆ array (t := i32) h.flags vs.flags ⋆ R')) mi2
    refine wp_while_state (α := Val i64 × Bool × List (BitVec 32) × List (BitVec 32))
      (fun t => (t.1, t.2.1, ())) (fun t => h.cur_vars.toNat - t.1.toNat)
      (fun t mi2 => t.1.toNat ≤ h.cur_vars.toNat ∧ MchSt t.2.2.1 t.2.2.2 mi2)
      (fun Jm hJm => head_wp_jump rfl rfl <| hJm (0#64, false, s.2, vs.repr) mi
        ⟨Nat.zero_le _, hmcl, hrp_len, hst0.repr_inv, hmi⟩)
      (fun Jm t mi2 ⟨_, hmc2l, hrp2l, hrepr2, hmi2⟩ ihm => ?_)
    refine fs_jnz_ult ?_ fun _ => ?_
    · intro hi2_lt
      have hi2_1 := fs_add1_64 hi2_lt
      have hi2_fl : t.1.toNat < vs.flags.length := hfl_len.symm ▸ Nat.lt_of_lt_of_le hi2_lt hcv_le
      refine wp_join_state1 (α := Bool × List (BitVec 32) × List (BitVec 32)) (fun u => u.1)
        (fun u mj => MchSt u.2.1 u.2.2 mj)
        (fun _ u mj hu => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihm (t.1 + 1#64, u.1, u.2.1, u.2.2) mj (hi2_1 ▸ fs_sub_step hi2_lt) ⟨hi2_1 ▸ hi2_lt, hu⟩)
        fun Jhm hJhm => ?_
      refine fs_wp_ld32_64
        (fs_ld_r_gen hmi2 fun a => fs_ld_l a (fs_ld_r (t := i32) (by decide) hi2_fl)) <|
        head_wp_and rfl rfl <| fs_jnz_ne ?_ fun _ =>
          head_wp_jump rfl rfl (hJhm (t.2.1, t.2.2.1, t.2.2.2) mi2 ⟨hmc2l, hrp2l, hrepr2, hmi2⟩)
      intro _
      have h2i_lt : 2 * t.1.toNat < 2 * h.cur_vars.toNat :=
        Nat.mul_lt_mul_of_pos_left hi2_lt (by decide)
      have hlit_n : ((t.1 <<< (1 : Nat)).setWidth 32).toNat = 2 * t.1.toNat := by
        have h2lt32 : 2 * t.1.toNat < 2 ^ 32 :=
          Nat.lt_trans (fs_lit_lt_2mv h2i_lt hcv_le)
            (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide))
        have hsh : (t.1 <<< (1 : Nat)).toNat = 2 * t.1.toNat := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
            Nat.mod_eq_of_lt (Nat.lt_trans h2lt32 (by decide))]
        rw [BitVec.toNat_setWidth, hsh, Nat.mod_eq_of_lt h2lt32]
      refine head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
        head_wp_trunc rfl (by decide) <| head_wp_call rfl <|
        hFind _ _ _ _ ⟨F_cur, 2 * h.cur_vars.toNat, t.2.2.2, _, hrepr2, hlit_n ▸ h2i_lt, hmi2,
          fun rr repr_r mr hrl_r hrepr_r _ hrr_lt _ hmr => ?_⟩
      refine wp_join_state1 (α := Bool × List (BitVec 32) × List (BitVec 32)) (fun u => u.1)
        (fun u mj => MchSt u.2.1 u.2.2 mj)
        (fun _ u mj hu => head_wp_jump rfl rfl (hJhm u mj hu)) fun Jhm2 hJhm2 => ?_
      refine fs_jnz_ne ?_ fun _ => head_wp_jump rfl rfl <|
        hJhm2 (t.2.1, t.2.2.1, repr_r) mr ⟨hmc2l, hrl_r.trans hrp2l, hrepr_r, hmr⟩
      intro _
      have hi2_mc : t.1.toNat < t.2.2.1.length := hmc2l.symm ▸ Nat.lt_of_lt_of_le hi2_lt hcv_le
      have hrr_mc : (rr >>> (1 : Nat)).toNat < (t.2.2.1.set t.1.toNat 1#32).length := by
        rw [List.length_set, hmc2l]; exact Nat.lt_of_lt_of_le (fs_div2_lt hrr_lt) hcv_le
      refine fs_wp_st32_64
        (fs_st_r_gen hmr fun a => fs_st_l a (store_array (t := i32) 1#32 (by decide) hi2_mc))
        fun m1 hm1 => head_wp_lshr_imm (c := 1) rfl (by decide) <| fs_wp_st32_32
          (fs_st_r_gen hm1 fun a => fs_st_l a (store_array (t := i32) 1#32 (by decide) hrr_mc))
          fun m2 hm2 => head_wp_jump rfl rfl <| hJhm2 (true, _, repr_r) m2
            ⟨by rw [List.length_set, List.length_set]; exact hmc2l,
              hrl_r.trans hrp2l, hrepr_r, hm2⟩
    · let vs2 := (vs.set .min_clr t.2.2.1).set .repr t.2.2.2
      have hst1 := fs_coreState_set_arr hst0 (a := .min_clr) (xs := t.2.2.1) (by decide) hmc2l
      have hst2 := fs_coreState_set_repr hst1 hrp2l hrepr2
      have hrest : ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.min_clr, .flags, .repr])) vs2 =
          ArrSet h (congFwdSubsumeArrs.filter (· ∉ [.min_clr, .flags, .repr])) vs :=
        ArrSet.congr_vals fun a ha =>
          have hf := of_decide_eq_true (List.mem_filter.mp ha).2
          have hnr : a ≠ .repr := fun he => hf (by subst he; decide)
          have hnm : a ≠ .min_clr := fun he => hf (by subst he; decide)
          (ArrVals.get_set_ne _ hnr t.2.2.2).trans (ArrVals.get_set_ne _ hnm t.2.2.1)
      have hm2 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs2 ⋆ R) mi2 := by
        rw [fs_carve_mchInit h vs2, fs_sep_mch, hrest]; exact hmi2
      exact hk t.1 t.2.1 vs2 mi2 hst2 rfl rfl rfl rfl rfl rfl rfl rfl hm2

/-! ## 3. Clause Reduction Inner Loops (`fs_find_fast_wp`, `fs_reduce_k_wp`, `fs_pass1_k_wp`) -/

@[expose] public noncomputable def fs_find_fast_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr : V i64) (l : V i32) (k : V i32 → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32]]) (fun Jr => .cons (fun r => k r.1) .nil) fun Jr =>
  .let_ ⟨.zext 32 64, (.var l, ())⟩ fun pz =>
  .let_ ⟨.mul i64, (.var pz.1, (.imm 4, ()))⟩ fun pm =>
  .let_ ⟨.add i64, (.var pRepr, (.var pm.1, ()))⟩ fun pa =>
  .load i32 (.var pa.1) fun lr =>
  .let_ ⟨.cmp .eq i32, (.var lr, (.var l, ()))⟩ fun peq =>
  .jnz (.var peq.1)
    (.jump Jr.1 (.var l, ()))
    (.call "kissat_congruence_find" (as := [i64, i32]) (bs := [i32])
      (Arg.var pRepr, (Arg.var l, ())) fun rr => .jump Jr.1 (.var rr.1, ()))

public theorem fs_find_fast_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F_cur : List (List Nat)} {cv0 : Nat} {repr_ptr : BitVec 64}
    {repr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {l : Val i32} {k : Val i32 → Expr Val Cont [i64]}
    (hrepr : CongReprInv F_cur (2 * cv0) repr) (hl_lt : l.toNat < 2 * cv0)
    (hm : (array (t := i32) repr_ptr repr ⋆ R) m)
    (hk : ∀ (r : Val i32) (repr' : List (BitVec 32)) (mr : Mem 64),
      repr'.length = repr.length → CongReprInv F_cur (2 * cv0) repr' →
      r.toNat < 2 * cv0 → LitEquiv (cnfOfClauses F_cur) l.toNat r.toNat →
      (array (t := i32) repr_ptr repr' ⋆ R) mr → wp Γ Q X (k r) mr) :
    wp Γ Q X (fs_find_fast_expr repr_ptr l k) m := by
  have hl_repr : l.toNat < repr.length := Nat.lt_of_lt_of_le hl_lt hrepr.1.1
  unfold fs_find_fast_expr
  refine wp_join_state1 (α := Val i32 × List (BitVec 32)) (fun s => s.1)
    (fun s mr => s.2.length = repr.length ∧ CongReprInv F_cur (2 * cv0) s.2 ∧
      s.1.toNat < 2 * cv0 ∧ LitEquiv (cnfOfClauses F_cur) l.toNat s.1.toNat ∧
      (array (t := i32) repr_ptr s.2 ⋆ R) mr)
    (fun _ s mr ⟨hlen, hrep', hr_lt, heqv, hmr⟩ => hk s.1 s.2 mr hlen hrep' hr_lt heqv hmr)
    fun Jr hJr => fs_wp_ld32_32 (loadVal_array (t := i32) (by decide) hl_repr hm) <|
      fs_jnz_eq (fun _ => head_wp_jump rfl rfl <| hJr (l, repr) m
          ⟨rfl, hrepr, hl_lt, LitEquiv.refl _ _, hm⟩)
        fun _ => head_wp_call rfl <| hFind _ _ _ _ ⟨F_cur, 2 * cv0, repr, R, hrepr, hl_lt, hm,
          fun r repr_r mr hrl_r hrepr_r _ hr_lt heqv_lr hmr =>
            head_wp_jump rfl rfl <| hJr (r, repr_r) mr ⟨hrl_r, hrepr_r, hr_lt, heqv_lr, hmr⟩⟩

private def RdMem (h : FullHdr) (vs : ArrVals) (rp : List (BitVec 32)) (lm : List (BitVec 8))
    (tm : List (BitVec 32)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.repr rp ⋆
    (array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.tmp_lits tm ⋆
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values) ⋆ F)

section RdOps
variable {h : FullHdr} {vs : ArrVals} {rp tm : List (BitVec 32)} {lm : List (BitVec 8)}
  {F : Mem 64 → Prop} {i : Nat} {m : Mem 64}
private theorem rd_ld_arena (hi : i < vs.arena.length) (hm : RdMem h vs rp lm tm F m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  fs_ld_r_gen hm fun a => fs_ld_l a fun a => fs_ld_r_gen a (loadVal_array (t := i32) (by decide) hi)
private theorem rd_ld_vals (hi : i < vs.values.length) (hm : RdMem h vs rp lm tm F m) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  fs_ld_r_gen hm fun a => fs_ld_l a fun a => fs_ld_r_gen a (fs_ld_r (t := i8) (by decide) hi)
private theorem rd_ld_lm (hi : i < lm.length) (hm : RdMem h vs rp lm tm F m) :
    loadVal m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) = some (lm[i]'hi) :=
  fs_ld_r_gen hm fun a => fs_ld_l a fun a => fs_ld_l a (loadVal_array (t := i8) (by decide) hi)
private theorem rd_st_lm (v : BitVec 8) (hi : i < lm.length) (hm : RdMem h vs rp lm tm F m) :
    storeOk m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
      RdMem h vs rp (lm.set i v) tm F
        (storeMem m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  fs_st_r_gen hm fun a => fs_st_l a fun a => fs_st_l a (store_array (t := i8) v (by decide) hi)
private theorem rd_st_tm (v : BitVec 32) (hi : i < tm.length) (hm : RdMem h vs rp lm tm F m) :
    storeOk m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) ∧
      RdMem h vs rp lm (tm.set i v) F
        (storeMem m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  fs_st_r_gen hm fun a => fs_st_l a fun a => fs_st_l a (fs_st_r (t := i32) v (by decide) hi)
end RdOps

private theorem fs_reduce_tail_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mk_in : Mem 64}
    {pNat : Nat} {k msz l : Val i32} {repr_k tmp_k : List (BitVec 32)} {lm_k : List (BitVec 8)}
    {kSat kSkip kTaut kOvf : Expr Val Cont [i64]}
    {kJov : Tup Val [.bool, i32] → Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hvl_len : vs.values.length = 2 * h.max_vars.toNat)
    (hrkl : repr_k.length = 2 * h.max_vars.toNat)
    (hreprk : CongReprInv F_cur (2 * h.cur_vars.toNat) repr_k)
    (html : tmp_k.length = h.max_vars.toNat) (hlml : lm_k.length = 2 * h.max_vars.toNat)
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk_in : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k)
    (hsem_in : FsRedSem F_cur vs.arena tmp_k pNat k.toNat msz.toNat)
    (hk_arr : pNat + 3 + k.toNat < vs.arena.length)
    (hl_eq : l = vs.arena[pNat + 3 + k.toNat]'hk_arr) (hl_lt : l.toNat < 2 * h.cur_vars.toNat)
    (hm : RdMem h vs repr_k lm_k tmp_k F mk_in)
    (hSat : ∀ r_k mr, r_k.length = 2 * h.max_vars.toNat →
      CongReprInv F_cur (2 * h.cur_vars.toNat) r_k → RdMem h vs r_k lm_k tmp_k F mr →
      wp Γ Q X kSat mr)
    (hSkip : ∀ r_k mr, r_k.length = 2 * h.max_vars.toNat →
      CongReprInv F_cur (2 * h.cur_vars.toNat) r_k →
      FsRedSem F_cur vs.arena tmp_k pNat (k.toNat + 1) msz.toNat →
      RdMem h vs r_k lm_k tmp_k F mr → wp Γ Q X kSkip mr)
    (hTaut : ∀ r_k mr, r_k.length = 2 * h.max_vars.toNat →
      CongReprInv F_cur (2 * h.cur_vars.toNat) r_k → RdMem h vs r_k lm_k tmp_k F mr →
      wp Γ Q X kTaut mr)
    (hOvf : ∀ r_k mr, r_k.length = 2 * h.max_vars.toNat →
      CongReprInv F_cur (2 * h.cur_vars.toNat) r_k → RdMem h vs r_k lm_k tmp_k F mr →
      wp Γ Q X kOvf mr)
    (hJov : ∀ msz' r1 t1 l1 m1, msz'.toNat ≤ h.cur_vars.toNat →
      r1.length = 2 * h.max_vars.toNat → CongReprInv F_cur (2 * h.cur_vars.toNat) r1 →
      t1.length = h.max_vars.toNat → l1.length = 2 * h.max_vars.toNat →
      FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz'.toNat t1 l1 →
      FsRedSem F_cur vs.arena t1 pNat (k.toNat + 1) msz'.toNat →
      RdMem h vs r1 l1 t1 F m1 → wp Γ Q X (kJov (false, msz', ())) m1) :
    wp Γ Q X (fs_find_fast_expr h.repr l fun rr =>
      .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p19 =>
      .let_ ⟨.add i64, (.var h.values, (.var p19.1, ()))⟩ fun p20 => .load i8 (.var p20.1) fun rv =>
      .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p21 => .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p22 =>
      .let_ ⟨.sext 8 32, (.var p21.1, ())⟩ fun p23 =>
      .let_ ⟨.cmp .sgt i32, (.var p22.1, (.var p23.1, ()))⟩ fun p24 => .jnz (.var p24.1) kSat
        (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p25 => .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p26 =>
         .let_ ⟨.sext 8 32, (.var p25.1, ())⟩ fun p27 =>
         .let_ ⟨.cmp .slt i32, (.var p26.1, (.var p27.1, ()))⟩ fun p28 => .jnz (.var p28.1) kSkip
           (.let_ ⟨.xor i32, (.var rr, (.imm 1, ()))⟩ fun p29 =>
            .let_ ⟨.zext 32 64, (.var p29.1, ())⟩ fun p30 =>
            .let_ ⟨.add i64, (.var h.lit_mark, (.var p30.1, ()))⟩ fun p31 =>
            .load i8 (.var p31.1) fun lm1 =>
            .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p32 =>
            .let_ ⟨.zext 8 32, (.var lm1, ())⟩ fun p33 =>
            .let_ ⟨.zext 8 32, (.var p32.1, ())⟩ fun p34 =>
            .let_ ⟨.cmp .ne i32, (.var p33.1, (.var p34.1, ()))⟩ fun p35 => .jnz (.var p35.1) kTaut
              (.group (sig := [[.bool, i32]]) (fun _Jov => .cons kJov .nil) fun Jov =>
               .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p36 =>
               .let_ ⟨.add i64, (.var h.lit_mark, (.var p36.1, ()))⟩ fun p37 =>
               .load i8 (.var p37.1) fun lm0 => .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p38 =>
               .let_ ⟨.zext 8 32, (.var lm0, ())⟩ fun p39 =>
               .let_ ⟨.zext 8 32, (.var p38.1, ())⟩ fun p40 =>
               .let_ ⟨.cmp .eq i32, (.var p39.1, (.var p40.1, ()))⟩ fun p41 => .jnz (.var p41.1)
                 (.let_ ⟨.zext 32 64, (.var msz, ())⟩ fun p42 =>
                  .let_ ⟨.cmp .ult i64, (.var p42.1, (.var h.cur_vars, ()))⟩ fun p43 =>
                  .jnz (.var p43.1)
                    (.let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p44 =>
                     .let_ ⟨.add i64, (.var h.lit_mark, (.var p44.1, ()))⟩ fun p45 =>
                     .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun p46 =>
                     .store (t := i8) (.var p46.1) (.var p45.1)
                       (.let_ ⟨.zext 32 64, (.var msz, ())⟩ fun p47 =>
                        .let_ ⟨.mul i64, (.var p47.1, (.imm 4, ()))⟩ fun p48 =>
                        .let_ ⟨.add i64, (.var h.tmp_lits, (.var p48.1, ()))⟩ fun p49 =>
                        .store (t := i32) (.var rr) (.var p49.1)
                          (.let_ ⟨.add i32, (.var msz, (.imm 1, ()))⟩ fun pm1 =>
                           .jump Jov.1 (.imm false, (.var pm1.1, ()))))) kOvf)
                 (.jump Jov.1 (.imm false, (.var msz, ()))))))) mk_in := by
  have hcv_le := hst.core.bounds.cur_vars_le
  refine fs_find_fast_wp Γ hFind hreprk hl_lt hm fun r repr_r mr hrl_r hrepr_r hr_lt heqv hmr => ?_
  have hr_vl : r.toNat < vs.values.length := hvl_len.symm ▸ fs_lit_lt_2mv hr_lt hcv_le
  have hr_lm : r.toNat < lm_k.length := hlml.symm ▸ fs_lit_lt_2mv hr_lt hcv_le
  have hr1_lm : (r ^^^ 1#32).toNat < lm_k.length :=
    hlml.symm ▸ fs_lit_lt_2mv (fs_xor1_lt hr_lt) hcv_le
  have heqv_pk : LitEquiv (cnfOfClauses F_cur)
      (vs.arena[pNat + 3 + k.toNat]'hk_arr).toNat r.toNat := hl_eq ▸ heqv
  refine fs_wp_ld8_32 (rd_ld_vals hr_vl hmr) <| fs_jnz_sgt0_i8
    (hSat repr_r mr (hrl_r.trans hrkl) hrepr_r hmr) <| fs_jnz_slt0_i8 ?_ ?_
  · intro hslt
    have hr_slt : (vs.values[r.toNat]?.getD 0#8).slt 0#8 = true := by
      rw [List.getElem?_eq_getElem hr_vl, Option.getD_some]; exact fs_bv8_sext32_slt0_true hslt
    exact hSkip repr_r mr (hrl_r.trans hrkl) hrepr_r
      (fsRedSem_equiv hst.core hsem_in hk_arr hr_lt heqv_pk hr_slt) hmr
  · refine head_wp_xor rfl rfl <| fs_wp_ld8_32 (rd_ld_lm hr1_lm hmr) <| fs_jnz_ne0_u8
      (hTaut repr_r mr (hrl_r.trans hrkl) hrepr_r hmr) ?_
    refine wp_join_state (α := Val i32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 8))
      (fun u => (false, u.1, ()))
      (fun u m1 => u.1.toNat ≤ h.cur_vars.toNat ∧ u.2.1.length = 2 * h.max_vars.toNat ∧
        CongReprInv F_cur (2 * h.cur_vars.toNat) u.2.1 ∧ u.2.2.1.length = h.max_vars.toNat ∧
        u.2.2.2.length = 2 * h.max_vars.toNat ∧
        FsMarkOk h.max_vars.toNat h.cur_vars.toNat u.1.toNat u.2.2.1 u.2.2.2 ∧
        FsRedSem F_cur vs.arena u.2.2.1 pNat (k.toNat + 1) u.1.toNat ∧
        RdMem h vs u.2.1 u.2.2.2 u.2.2.1 F m1)
      (fun _ u m1 ⟨hm1, hr1, hrep1, ht1, hl1, hmk1, hsem1, hm1_m⟩ =>
        hJov u.1 u.2.1 u.2.2.1 u.2.2.2 m1 hm1 hr1 hrep1 ht1 hl1 hmk1 hsem1 hm1_m)
      fun Jov hJov => fs_wp_ld8_32 (rd_ld_lm hr_lm hmr) <| fs_jnz_eq0_u8 ?_ fun hne => ?_
    · refine head_wp_zext rfl (by decide) <| fs_jnz_ult ?_ fun _ =>
        hOvf repr_r mr (hrl_r.trans hrkl) hrepr_r hmr
      intro hmsz_z
      have hmsz_lt : msz.toNat < h.cur_vars.toNat := fs_z64 msz ▸ hmsz_z
      have hmsz1 := fs_add1_32_lt hmsz_lt (Nat.lt_of_le_of_lt hcv_le hst.core.bounds.max_vars_lt)
      have hmsz_arr : msz.toNat < tmp_k.length := html.symm ▸ Nat.lt_of_lt_of_le hmsz_lt hcv_le
      refine fs_wp_st8_32 (rd_st_lm 1#8 hr_lm hmr) fun m1 hm1 =>
        fs_wp_st32_32 (rd_st_tm r hmsz_arr hm1) fun m2 hm2 =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJov (msz + 1#32, repr_r, tmp_k.set msz.toNat r, lm_k.set r.toNat 1#8) m2
            ⟨hmsz1 ▸ hmsz_lt, hrl_r.trans hrkl, hrepr_r,
              by rw [List.length_set]; exact html, by rw [List.length_set]; exact hlml,
              hmsz1 ▸ fsMarkOk_push hmk_in hr_lt hmsz_arr,
              hmsz1 ▸ fsRedSem_push hsem_in hk_arr hmsz_arr heqv_pk, hm2⟩
    · have hneq : lm_k[r.toNat]?.getD 0#8 ≠ 0#8 := by
        rw [List.getElem?_eq_getElem hr_lm, Option.getD_some]; exact hne
      exact head_wp_jump rfl rfl <| hJov (msz, repr_r, tmp_k, lm_k) mr
        ⟨hmsz_cv, hrl_r.trans hrkl, hrepr_r, html, hlml, hmk_in,
          fsRedSem_mem hsem_in hk_arr hr_lt hcv_le hmk_in hneq heqv_pk, hmr⟩

@[expose] public noncomputable def fs_reduce_k_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pArena pVals pLitMark pTmp cv64 : V i64) (cref csz : V i32)
    (Jk2_ex : L [.bool, .bool, .bool, i32, i32]) : Expr V L [i64] :=
  .group (sig := [[i32, i32]]) (fun Jk => .cons (fun p =>
    .let_ ⟨.cmp .ult i32, (.var p.2.1, (.var csz, ()))⟩ fun p_lt =>
    .jnz (.var p_lt.1)
      (.let_ ⟨.zext 32 64, (.var cref, ())⟩ fun p2 =>
       .let_ ⟨.add i64, (.var p2.1, (.imm 3, ()))⟩ fun p3 =>
       .let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun p4 =>
       .let_ ⟨.add i64, (.var p3.1, (.var p4.1, ()))⟩ fun p5 =>
       .let_ ⟨.mul i64, (.var p5.1, (.imm 4, ()))⟩ fun p6 =>
       .let_ ⟨.add i64, (.var pArena, (.var p6.1, ()))⟩ fun p7 => .load i32 (.var p7.1) fun l =>
       .let_ ⟨.zext 32 64, (.var l, ())⟩ fun p8 =>
       .let_ ⟨.add i64, (.var pVals, (.var p8.1, ()))⟩ fun p9 => .load i8 (.var p9.1) fun lv =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p10 =>
       .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun p11 =>
       .let_ ⟨.sext 8 32, (.var p10.1, ())⟩ fun p12 =>
       .let_ ⟨.cmp .sgt i32, (.var p11.1, (.var p12.1, ()))⟩ fun p13 =>
       .jnz (.var p13.1)
         (.jump Jk2_ex (.imm true, (.imm false, (.imm false, (.var p.1, (.var p.2.1, ()))))))
         (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p14 =>
          .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun p15 =>
          .let_ ⟨.sext 8 32, (.var p14.1, ())⟩ fun p16 =>
          .let_ ⟨.cmp .slt i32, (.var p15.1, (.var p16.1, ()))⟩ fun p17 =>
          .jnz (.var p17.1)
            (.let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun p18 =>
             .jump Jk.1 (.var p.1, (.var p18.1, ())))
            (fs_find_fast_expr pRepr l fun rr =>
             .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p19 =>
             .let_ ⟨.add i64, (.var pVals, (.var p19.1, ()))⟩ fun p20 =>
             .load i8 (.var p20.1) fun rv =>
             .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p21 =>
             .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p22 =>
             .let_ ⟨.sext 8 32, (.var p21.1, ())⟩ fun p23 =>
             .let_ ⟨.cmp .sgt i32, (.var p22.1, (.var p23.1, ()))⟩ fun p24 =>
             .jnz (.var p24.1)
               (.jump Jk2_ex (.imm true, (.imm false, (.imm false, (.var p.1, (.var p.2.1, ()))))))
               (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p25 =>
                .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p26 =>
                .let_ ⟨.sext 8 32, (.var p25.1, ())⟩ fun p27 =>
                .let_ ⟨.cmp .slt i32, (.var p26.1, (.var p27.1, ()))⟩ fun p28 =>
                .jnz (.var p28.1)
                  (.let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun p29 =>
                   .jump Jk.1 (.var p.1, (.var p29.1, ())))
                  (.let_ ⟨.xor i32, (.var rr, (.imm 1, ()))⟩ fun p29 =>
                   .let_ ⟨.zext 32 64, (.var p29.1, ())⟩ fun p30 =>
                   .let_ ⟨.add i64, (.var pLitMark, (.var p30.1, ()))⟩ fun p31 =>
                   .load i8 (.var p31.1) fun lm1 =>
                   .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p32 =>
                   .let_ ⟨.zext 8 32, (.var lm1, ())⟩ fun p33 =>
                   .let_ ⟨.zext 8 32, (.var p32.1, ())⟩ fun p34 =>
                   .let_ ⟨.cmp .ne i32, (.var p33.1, (.var p34.1, ()))⟩ fun p35 =>
                   .jnz (.var p35.1)
                     (.jump Jk2_ex
                       (.imm false, (.imm true, (.imm false, (.var p.1, (.var p.2.1, ()))))))
                     (.group (sig := [[.bool, i32]]) (fun Jov => .cons (fun p36 =>
                        .let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun pk1 =>
                        .jump Jk.1 (.var p36.2.1, (.var pk1.1, ()))) .nil) fun Jov =>
                      .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p36 =>
                      .let_ ⟨.add i64, (.var pLitMark, (.var p36.1, ()))⟩ fun p37 =>
                      .load i8 (.var p37.1) fun lm0 =>
                      .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p38 =>
                      .let_ ⟨.zext 8 32, (.var lm0, ())⟩ fun p39 =>
                      .let_ ⟨.zext 8 32, (.var p38.1, ())⟩ fun p40 =>
                      .let_ ⟨.cmp .eq i32, (.var p39.1, (.var p40.1, ()))⟩ fun p41 =>
                      .jnz (.var p41.1)
                        (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p42 =>
                         .let_ ⟨.cmp .ult i64, (.var p42.1, (.var cv64, ()))⟩ fun p43 =>
                         .jnz (.var p43.1)
                           (.let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p44 =>
                            .let_ ⟨.add i64, (.var pLitMark, (.var p44.1, ()))⟩ fun p45 =>
                            .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun p46 =>
                            .store (t := i8) (.var p46.1) (.var p45.1)
                              (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p47 =>
                               .let_ ⟨.mul i64, (.var p47.1, (.imm 4, ()))⟩ fun p48 =>
                               .let_ ⟨.add i64, (.var pTmp, (.var p48.1, ()))⟩ fun p49 =>
                               .store (t := i32) (.var rr) (.var p49.1)
                                 (.let_ ⟨.add i32, (.var p.1, (.imm 1, ()))⟩ fun pm1 =>
                                  .jump Jov.1 (.imm false, (.var pm1.1, ())))))
                           (.jump Jk2_ex
                             (.imm false, (.imm false, (.imm true, (.var p.1, (.var p.2.1, ())))))))
                        (.jump Jov.1 (.imm false, (.var p.1, ())))))))))
      (.jump Jk2_ex (.imm false, (.imm false, (.imm false, (.var p.1, (.var p.2.1, ()))))))
  ) .nil) (fun Jk => .jump Jk.1 (.imm 0, (.imm 0, ())))

private theorem fs_pack_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {hp : BitVec 64}
    {pNat szNat : Nat} {msz : Val i32} {mk : Mem 64} (sat taut ovf : Bool)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (repr_k : List (BitVec 32)) (lm_k : List (BitVec 8)) (tmp_k : List (BitVec 32))
    (hrl : repr_k.length = 2 * h.max_vars.toNat)
    (hrepr_k : CongReprInv F_cur (2 * h.cur_vars.toNat) repr_k)
    (hlml : lm_k.length = 2 * h.max_vars.toNat) (html : tmp_k.length = h.max_vars.toNat)
    (hmsz_cv : msz.toNat ≤ h.cur_vars.toNat)
    (hmk_ok : FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k)
    (hsem : sat = false → taut = false → ovf = false →
      FsRedSem F_cur vs.arena tmp_k pNat szNat msz.toNat)
    (hmk_out : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs
      (((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k) ⋆ R) mk) :
    ∃ repr_k' tmp_k' lm_k',
      let vsk := ((vs.set .repr repr_k').set .tmp_lits tmp_k').set .lit_mark lm_k'
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
      msz.toNat ≤ h.cur_vars.toNat ∧
      FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k' lm_k' ∧
      (sat = false → taut = false → ovf = false →
        FsRedSem F_cur vs.arena tmp_k' pNat szNat msz.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk :=
  let hst1 := fs_coreState_set_repr hst hrl hrepr_k
  let hst2 := fs_coreState_set_arr hst1 (a := .tmp_lits) (xs := tmp_k) (by decide) html
  let hst3 := fs_coreState_set_arr hst2 (a := .lit_mark) (xs := lm_k) (by decide) hlml
  ⟨repr_k, tmp_k, lm_k, hst3, hmsz_cv, hmk_ok, hsem, hmk_out⟩

private theorem fs_pack_rd_rest {h : FullHdr} {vs : ArrVals} {repr_k tmp_k : List (BitVec 32)}
    {lm_k : List (BitVec 8)} {ex : List ArrayFieldTag}
    (h1 : .lit_mark ∈ ex) (h2 : .tmp_lits ∈ ex) (h3 : .repr ∈ ex) :
    ArrSet h (congFwdSubsumeArrs.filter (· ∉ ex))
        (((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k) =
      ArrSet h (congFwdSubsumeArrs.filter (· ∉ ex)) vs :=
  ArrSet.congr_vals fun a ha =>
    have hf := of_decide_eq_true (List.mem_filter.mp ha).2
    (ArrVals.get_set_ne (a := .lit_mark) (b := a) _ (fun he => hf (he ▸ h1)) lm_k).trans
      ((ArrVals.get_set_ne (a := .tmp_lits) (b := a) _ (fun he => hf (he ▸ h2)) tmp_k).trans
        (ArrVals.get_set_ne (a := .repr) (b := a) _ (fun he => hf (he ▸ h3)) repr_k))

public theorem fs_reduce_k_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m2 : Mem 64} {hp : BitVec 64}
    {cref csz : Val i32} {Jk2_ex : Cont [.bool, .bool, .bool, i32, i32]}
    (hst2 : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hlm2 : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hcr_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hcsz : arenaClauseSize vs.arena cref.toNat = csz.toNat)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m2)
    (hJk2_ex : ∀ (sat taut ovf : Bool) (msz k_r : Val i32) (mk : Mem 64),
      (∃ repr_k tmp_k lm_k,
        let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
        msz.toNat ≤ h.cur_vars.toNat ∧
        FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
        (sat = false → taut = false → ovf = false →
          FsRedSem F_cur vs.arena tmp_k cref.toNat csz.toNat msz.toNat) ∧
        (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk) →
      Jk2_ex (sat, taut, ovf, msz, k_r, ()) mk) :
    wp Γ Q X (fs_reduce_k_expr h.repr h.arena h.values h.lit_mark h.tmp_lits h.cur_vars
      cref csz Jk2_ex) m2 := by
  have hcv_le := hst2.core.bounds.cur_vars_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hst2.arr_lens .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hst2.arr_lens .values (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hst2.arr_lens .repr (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hst2.arr_lens .lit_mark (by decide)
  have htm_len : vs.tmp_lits.length = h.max_vars.toNat := hst2.arr_lens .tmp_lits (by decide)
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := fs_z64 cref
  let F2 := Eq (h.At hp) ⋆ ArrSet h (congFwdSubsumeArrs.filter
    (· ∉ [.arena, .values, .repr, .lit_mark, .tmp_lits])) vs ⋆ R
  have hpk : ∀ {rp tm lm mk}, RdMem h vs rp lm tm F2 mk → (Eq (h.At hp) ⋆ ArrSet h
      congFwdSubsumeArrs (((vs.set .repr rp).set .tmp_lits tm).set .lit_mark lm) ⋆ R) mk := by
    intro rp tm lm mk hm
    rw [fs_carve_reduce2, fs_sep_red2, fs_pack_rd_rest (by decide) (by decide) (by decide)]
    exact hm
  rw [fs_carve_reduce2, fs_sep_red2] at hm2; unfold fs_reduce_k_expr
  refine wp_while_state
    (α := Val i32 × Val i32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 8))
    (fun s => (s.1, s.2.1, ())) (fun s => csz.toNat - s.2.1.toNat)
    (fun s mk => s.2.1.toNat ≤ csz.toNat ∧ s.1.toNat ≤ h.cur_vars.toNat ∧
      s.2.2.1.length = 2 * h.max_vars.toNat ∧ CongReprInv F_cur (2 * h.cur_vars.toNat) s.2.2.1 ∧
      s.2.2.2.1.length = h.max_vars.toNat ∧ s.2.2.2.2.length = 2 * h.max_vars.toNat ∧
      FsMarkOk h.max_vars.toNat h.cur_vars.toNat s.1.toNat s.2.2.2.1 s.2.2.2.2 ∧
      FsRedSem F_cur vs.arena s.2.2.2.1 cref.toNat s.2.1.toNat s.1.toNat ∧
      RdMem h vs s.2.2.1 s.2.2.2.2 s.2.2.2.1 F2 mk)
    (fun Jk hJk => head_wp_jump rfl rfl <| hJk (0#32, 0#32, vs.repr, vs.tmp_lits, vs.lit_mark) m2
      ⟨Nat.zero_le _, Nat.zero_le _, hrp_len, hst2.repr_inv, htm_len, hlm_len,
        fsMarkOk_empty hlm2, fsRedSem_zero _ _ _ _, hm2⟩)
    (fun Jk s mk_in ⟨hk_le, hmsz_cv, hrkl, hreprk, html, hlml, hmk_in, hsem_in, hmk_m⟩ ihk => ?_)
  let (msz, k, repr_k, tmp_k, lm_k) := s
  have ex : ∀ sat taut ovf r_k mr, r_k.length = 2 * h.max_vars.toNat →
      CongReprInv F_cur (2 * h.cur_vars.toNat) r_k →
      (sat = false → taut = false → ovf = false →
        FsRedSem F_cur vs.arena tmp_k cref.toNat csz.toNat msz.toNat) →
      RdMem h vs r_k lm_k tmp_k F2 mr →
      wp Γ Q X (.jump Jk2_ex (.imm sat, (.imm taut, (.imm ovf, (.var msz, (.var k, ())))))) mr :=
    fun sat taut ovf r_k mr hrl hrep hsem hmr =>
      head_wp_jump rfl rfl <| hJk2_ex sat taut ovf msz k mr <|
        fs_pack_core sat taut ovf hst2 r_k lm_k tmp_k hrl hrep hlml html hmsz_cv hmk_in hsem
          (hpk hmr)
  refine fs_jnz_ult ?_ fun hge => ex false false false repr_k mk_in hrkl hreprk
    (fun _ _ _ => (Nat.le_antisymm hk_le hge) ▸ hsem_in) hmk_m
  intro hk_lt; have hk1 := fs_add1_32 hk_lt
  obtain ⟨hk_arr, hl_lt⟩ := fs_k_lit_lt (p := cref.setWidth 64) har_len hst2.core
    (hcr_z.symm ▸ hcr_ref) (hcr_z.symm ▸ hng) (hcr_z.symm ▸ hcsz) hk_lt
  have hcl_lt64 : (cref.setWidth 64).toNat + 3 + k.toNat < 2 ^ 64 :=
    Nat.lt_trans (har_len ▸ hk_arr) (Nat.lt_trans hst2.core.bounds.arena_cap_lt (by decide))
  have hl_vl : (vs.arena[(cref.setWidth 64).toNat + 3 + k.toNat]'hk_arr).toNat < vs.values.length :=
    hvl_len.symm ▸ fs_lit_lt_2mv hl_lt hcv_le
  refine head_wp_zext rfl (by decide) <| fs_wp_ld_clit hcl_lt64 (rd_ld_arena hk_arr hmk_m) <|
    fs_wp_ld8_32 (rd_ld_vals hl_vl hmk_m) <| fs_jnz_sgt0_i8
      (ex true false false repr_k mk_in hrkl hreprk (fun h => Bool.noConfusion h) hmk_m) <|
      fs_jnz_slt0_i8 ?_ ?_
  · intro hslt
    have hlt_v : (vs.values[(vs.arena[(cref.setWidth 64).toNat + 3 + k.toNat]'hk_arr).toNat]?.getD
        0#8).slt 0#8 = true := by
      rw [List.getElem?_eq_getElem hl_vl, Option.getD_some]; exact fs_bv8_sext32_slt0_true hslt
    have hsem' := fsRedSem_false hst2.core (hcr_z.symm ▸ hsem_in) hk_arr hl_lt hlt_v
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihk (msz, k + 1#32, repr_k, tmp_k, lm_k)
      mk_in (hk1 ▸ fs_sub_step hk_lt)
      ⟨hk1 ▸ hk_lt, hmsz_cv, hrkl, hreprk, html, hlml, hmk_in, hk1 ▸ hcr_z ▸ hsem', hmk_m⟩
  · have hk_arr' : cref.toNat + 3 + k.toNat < vs.arena.length := hcr_z ▸ hk_arr
    exact fs_reduce_tail_wp Γ hFind hst2 hvl_len hrkl hreprk html hlml hmsz_cv hmk_in hsem_in
      hk_arr' (fs_get_eq (congrArg (· + 3 + k.toNat) hcr_z) hk_arr hk_arr') hl_lt hmk_m
      (fun r mr hrl hrep hmr => ex true false false r mr hrl hrep (fun h => Bool.noConfusion h) hmr)
      (fun r mr hrl hrep hsem' hmr => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihk (msz, k + 1#32, r, tmp_k, lm_k) mr (hk1 ▸ fs_sub_step hk_lt)
          ⟨hk1 ▸ hk_lt, hmsz_cv, hrl, hrep, html, hlml, hmk_in, hk1 ▸ hsem', hmr⟩)
      (fun r mr hrl hrep hmr => ex false true false r mr hrl hrep
        (fun _ h => Bool.noConfusion h) hmr)
      (fun r mr hrl hrep hmr => ex false false true r mr hrl hrep
        (fun _ _ h => Bool.noConfusion h) hmr)
      (fun msz' r1 t1 l1 m1 hm1 hr1 hrep1 ht1 hl1 hmk1 hsem1 hm1_m =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihk (msz', k + 1#32, r1, t1, l1) m1 (hk1 ▸ fs_sub_step hk_lt)
            ⟨hk1 ▸ hk_lt, hm1, hr1, hrep1, ht1, hl1, hmk1, hk1 ▸ hsem1, hm1_m⟩)

@[expose] public noncomputable def fs_pass1_k_expr {V : Ty → Type} {L : List Ty → Type}
    (pRepr pMinClr pArena pVals pLitMark pTmp p64 cv64 : V i64) (sz : V i32)
    (Jk1_ex : L [.bool, .bool, .bool, .bool, i32, i32]) : Expr V L [i64] :=
  .group (sig := [[.bool, i32, i32]]) (fun Jk => .cons (fun p =>
    .let_ ⟨.cmp .ult i32, (.var p.2.2.1, (.var sz, ()))⟩ fun p_lt =>
    .jnz (.var p_lt.1)
      (.let_ ⟨.add i64, (.var p64, (.imm 3, ()))⟩ fun p2 =>
       .let_ ⟨.zext 32 64, (.var p.2.2.1, ())⟩ fun p3 =>
       .let_ ⟨.add i64, (.var p2.1, (.var p3.1, ()))⟩ fun p4 =>
       .let_ ⟨.mul i64, (.var p4.1, (.imm 4, ()))⟩ fun p5 =>
       .let_ ⟨.add i64, (.var pArena, (.var p5.1, ()))⟩ fun p6 => .load i32 (.var p6.1) fun l =>
       .let_ ⟨.zext 32 64, (.var l, ())⟩ fun p7 =>
       .let_ ⟨.add i64, (.var pVals, (.var p7.1, ()))⟩ fun p8 => .load i8 (.var p8.1) fun lv =>
       .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p9 =>
       .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun p10 =>
       .let_ ⟨.sext 8 32, (.var p9.1, ())⟩ fun p11 =>
       .let_ ⟨.cmp .sgt i32, (.var p10.1, (.var p11.1, ()))⟩ fun p12 =>
       .jnz (.var p12.1)
         (.jump Jk1_ex (.imm true, (.imm false, (.var p.1, (.imm false, (.var p.2.1, (.var p.2.2.1,
           ())))))))
         (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p13 =>
          .let_ ⟨.sext 8 32, (.var lv, ())⟩ fun p14 =>
          .let_ ⟨.sext 8 32, (.var p13.1, ())⟩ fun p15 =>
          .let_ ⟨.cmp .slt i32, (.var p14.1, (.var p15.1, ()))⟩ fun p16 =>
          .jnz (.var p16.1)
            (.let_ ⟨.add i32, (.var p.2.2.1, (.imm 1, ()))⟩ fun p17 =>
             .jump Jk.1 (.var p.1, (.var p.2.1, (.var p17.1, ()))))
            (.group (sig := [[.bool]]) (fun Jcm => .cons (fun p17 =>
               fs_find_fast_expr pRepr l fun rr =>
               .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p18 =>
               .let_ ⟨.add i64, (.var pVals, (.var p18.1, ()))⟩ fun p19 =>
               .load i8 (.var p19.1) fun rv =>
               .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p20 =>
               .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p21 =>
               .let_ ⟨.sext 8 32, (.var p20.1, ())⟩ fun p22 =>
               .let_ ⟨.cmp .sgt i32, (.var p21.1, (.var p22.1, ()))⟩ fun p23 =>
               .jnz (.var p23.1)
                 (.jump Jk1_ex (.imm true, (.imm false, (.var p17.1, (.imm false, (.var p.2.1,
                   (.var p.2.2.1, ())))))))
                 (.let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p24 =>
                  .let_ ⟨.sext 8 32, (.var rv, ())⟩ fun p25 =>
                  .let_ ⟨.sext 8 32, (.var p24.1, ())⟩ fun p26 =>
                  .let_ ⟨.cmp .slt i32, (.var p25.1, (.var p26.1, ()))⟩ fun p27 =>
                  .jnz (.var p27.1)
                    (.let_ ⟨.add i32, (.var p.2.2.1, (.imm 1, ()))⟩ fun p28 =>
                     .jump Jk.1 (.var p17.1, (.var p.2.1, (.var p28.1, ()))))
                    (.let_ ⟨.xor i32, (.var rr, (.imm 1, ()))⟩ fun p28 =>
                     .let_ ⟨.zext 32 64, (.var p28.1, ())⟩ fun p29 =>
                     .let_ ⟨.add i64, (.var pLitMark, (.var p29.1, ()))⟩ fun p30 =>
                     .load i8 (.var p30.1) fun lm1 =>
                     .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p31 =>
                     .let_ ⟨.zext 8 32, (.var lm1, ())⟩ fun p32 =>
                     .let_ ⟨.zext 8 32, (.var p31.1, ())⟩ fun p33 =>
                     .let_ ⟨.cmp .ne i32, (.var p32.1, (.var p33.1, ()))⟩ fun p34 =>
                     .jnz (.var p34.1)
                       (.jump Jk1_ex (.imm false, (.imm true, (.var p17.1, (.imm false,
                         (.var p.2.1, (.var p.2.2.1, ())))))))
                       (.group (sig := [[.bool, i32]]) (fun Jov => .cons (fun p35 =>
                          .let_ ⟨.add i32, (.var p.2.2.1, (.imm 1, ()))⟩ fun pk1 =>
                          .jump Jk.1 (.var p17.1, (.var p35.2.1, (.var pk1.1,
                            ())))) .nil) fun Jov =>
                        .let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p35 =>
                        .let_ ⟨.add i64, (.var pLitMark, (.var p35.1, ()))⟩ fun p36 =>
                        .load i8 (.var p36.1) fun lm0 =>
                        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p37 =>
                        .let_ ⟨.zext 8 32, (.var lm0, ())⟩ fun p38 =>
                        .let_ ⟨.zext 8 32, (.var p37.1, ())⟩ fun p39 =>
                        .let_ ⟨.cmp .eq i32, (.var p38.1, (.var p39.1, ()))⟩ fun p40 =>
                        .jnz (.var p40.1)
                          (.let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun p41 =>
                           .let_ ⟨.cmp .ult i64, (.var p41.1, (.var cv64, ()))⟩ fun p42 =>
                           .jnz (.var p42.1)
                             (.let_ ⟨.zext 32 64, (.var rr, ())⟩ fun p43 =>
                              .let_ ⟨.add i64, (.var pLitMark, (.var p43.1, ()))⟩ fun p44 =>
                              .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun p45 =>
                              .store (t := i8) (.var p45.1) (.var p44.1)
                                (.let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun p46 =>
                                 .let_ ⟨.mul i64, (.var p46.1, (.imm 4, ()))⟩ fun p47 =>
                                 .let_ ⟨.add i64, (.var pTmp, (.var p47.1, ()))⟩ fun p48 =>
                                 .store (t := i32) (.var rr) (.var p48.1)
                                   (.let_ ⟨.add i32, (.var p.2.1, (.imm 1, ()))⟩ fun pm1 =>
                                    .jump Jov.1 (.imm false, (.var pm1.1, ())))))
                             (.jump Jk1_ex (.imm false, (.imm false, (.var p17.1, (.imm true,
                               (.var p.2.1, (.var p.2.2.1, ()))))))))
                          (.jump Jov.1 (.imm false, (.var p.2.1, ()))))))) .nil)
             fun Jcm =>
             .let_ ⟨.lshr i32, (.var l, (.imm 1, ()))⟩ fun q1 =>
             .let_ ⟨.zext 32 64, (.var q1.1, ())⟩ fun q2 =>
             .let_ ⟨.mul i64, (.var q2.1, (.imm 4, ()))⟩ fun q3 =>
             .let_ ⟨.add i64, (.var pMinClr, (.var q3.1, ()))⟩ fun q4 =>
               .load i32 (.var q4.1) fun lmch =>
             .let_ ⟨.cmp .ne i32, (.var lmch, (.imm 0, ()))⟩ fun q5 =>
             .jnz (.var q5.1) (.jump Jcm.1 (.imm true, ())) (.jump Jcm.1 (.var p.1, ())))))
      (.jump Jk1_ex (.imm false, (.imm false, (.var p.1, (.imm false, (.var p.2.1, (.var p.2.2.1,
        ())))))))
  ) .nil) (fun Jk => .jump Jk.1 (.imm false, (.imm 0, (.imm 0, ()))))

public theorem fs_pass1_k_wp (Γ : Env) (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mp : Mem 64} {hp p64 : BitVec 64}
    {sz : Val i32} {Jk1_ex : Cont [.bool, .bool, .bool, .bool, i32, i32]}
    (hstp : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hlmp : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hp_ref : p64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p64.toNat = false)
    (hsz : arenaClauseSize vs.arena p64.toNat = sz.toNat)
    (hmp : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) mp)
    (hJk1_ex : ∀ (sat taut c_mch ovf : Bool) (msz k_r : Val i32) (mk : Mem 64),
      (∃ repr_k tmp_k lm_k,
        let vsk := ((vs.set .repr repr_k).set .tmp_lits tmp_k).set .lit_mark lm_k
        CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vsk ∧
        msz.toNat ≤ h.cur_vars.toNat ∧
        FsMarkOk h.max_vars.toNat h.cur_vars.toNat msz.toNat tmp_k lm_k ∧
        (sat = false → taut = false → ovf = false →
          FsRedSem F_cur vs.arena tmp_k p64.toNat sz.toNat msz.toNat) ∧
        (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vsk ⋆ R) mk) →
      Jk1_ex (sat, taut, c_mch, ovf, msz, k_r, ()) mk) :
    wp Γ Q X (fs_pass1_k_expr h.repr h.min_clr h.arena h.values h.lit_mark h.tmp_lits
      p64 h.cur_vars sz Jk1_ex) mp := by
  have hcv_le := hstp.core.bounds.cur_vars_le
  have har_len : vs.arena.length = h.arena_cap.toNat := hstp.arr_lens .arena (by decide)
  have hvl_len : vs.values.length = 2 * h.max_vars.toNat := hstp.arr_lens .values (by decide)
  have hmc_len : vs.min_clr.length = h.max_vars.toNat := hstp.arr_lens .min_clr (by decide)
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hstp.arr_lens .repr (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hstp.arr_lens .lit_mark (by decide)
  have htm_len : vs.tmp_lits.length = h.max_vars.toNat := hstp.arr_lens .tmp_lits (by decide)
  let F1 := array (t := i32) h.min_clr vs.min_clr ⋆
    (Eq (h.At hp) ⋆ ArrSet h (congFwdSubsumeArrs.filter
      (· ∉ [.arena, .values, .min_clr, .repr, .lit_mark, .tmp_lits])) vs ⋆ R)
  have hpk : ∀ {rp tm lm mk}, RdMem h vs rp lm tm F1 mk → (Eq (h.At hp) ⋆ ArrSet h
      congFwdSubsumeArrs (((vs.set .repr rp).set .tmp_lits tm).set .lit_mark lm) ⋆ R) mk := by
    intro rp tm lm mk hm
    rw [fs_carve_reduce1, fs_sep_red1, fs_pack_rd_rest (by decide) (by decide) (by decide)]
    exact hm
  rw [fs_carve_reduce1, fs_sep_red1] at hmp; unfold fs_pass1_k_expr
  refine wp_while_state
    (α := Bool × Val i32 × Val i32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 8))
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => sz.toNat - s.2.2.1.toNat)
    (fun s mk => s.2.2.1.toNat ≤ sz.toNat ∧ s.2.1.toNat ≤ h.cur_vars.toNat ∧
      s.2.2.2.1.length = 2 * h.max_vars.toNat ∧ CongReprInv F_cur (2 * h.cur_vars.toNat) s.2.2.2.1 ∧
      s.2.2.2.2.1.length = h.max_vars.toNat ∧ s.2.2.2.2.2.length = 2 * h.max_vars.toNat ∧
      FsMarkOk h.max_vars.toNat h.cur_vars.toNat s.2.1.toNat s.2.2.2.2.1 s.2.2.2.2.2 ∧
      FsRedSem F_cur vs.arena s.2.2.2.2.1 p64.toNat s.2.2.1.toNat s.2.1.toNat ∧
      RdMem h vs s.2.2.2.1 s.2.2.2.2.2 s.2.2.2.2.1 F1 mk)
    (fun Jk hJk => head_wp_jump rfl rfl <|
      hJk (false, 0#32, 0#32, vs.repr, vs.tmp_lits, vs.lit_mark)
        mp ⟨Nat.zero_le _, Nat.zero_le _, hrp_len, hstp.repr_inv, htm_len, hlm_len,
          fsMarkOk_empty hlmp, fsRedSem_zero _ _ _ _, hmp⟩)
    (fun Jk s mk_in ⟨hk_le, hmsz_cv, hrkl, hreprk, html, hlml, hmk_in, hsem_in, hmk_m⟩ ihk => ?_)
  let (cm, msz, k, repr_k, tmp_k, lm_k) := s
  have ex : ∀ sat taut cm' ovf r_k mr, r_k.length = 2 * h.max_vars.toNat →
      CongReprInv F_cur (2 * h.cur_vars.toNat) r_k →
      (sat = false → taut = false → ovf = false →
        FsRedSem F_cur vs.arena tmp_k p64.toNat sz.toNat msz.toNat) →
      RdMem h vs r_k lm_k tmp_k F1 mr →
      wp Γ Q X (.jump Jk1_ex (.imm sat, (.imm taut, (.var cm', (.imm ovf, (.var msz,
        (.var k, ()))))))) mr :=
    fun sat taut cm' ovf r_k mr hrl hrep hsem hmr =>
      head_wp_jump rfl rfl <| hJk1_ex sat taut cm' ovf msz k mr <|
        fs_pack_core sat taut ovf hstp r_k lm_k tmp_k hrl hrep hlml html hmsz_cv hmk_in hsem
          (hpk hmr)
  refine fs_jnz_ult ?_ fun hge => ex false false cm false repr_k mk_in hrkl hreprk
    (fun _ _ _ => (Nat.le_antisymm hk_le hge) ▸ hsem_in) hmk_m
  intro hk_lt; have hk1 := fs_add1_32 hk_lt
  obtain ⟨hk_arr, hl_lt⟩ := fs_k_lit_lt (p := p64) har_len hstp.core hp_ref hng hsz hk_lt
  let l := vs.arena[p64.toNat + 3 + k.toNat]'hk_arr
  have hcl_lt64 : p64.toNat + 3 + k.toNat < 2 ^ 64 :=
    Nat.lt_trans (har_len ▸ hk_arr) (Nat.lt_trans hstp.core.bounds.arena_cap_lt (by decide))
  have hl_vl : l.toNat < vs.values.length := hvl_len.symm ▸ fs_lit_lt_2mv hl_lt hcv_le
  refine fs_wp_ld_clit hcl_lt64 (rd_ld_arena hk_arr hmk_m) <|
    fs_wp_ld8_32 (rd_ld_vals hl_vl hmk_m) <| fs_jnz_sgt0_i8
      (ex true false cm false repr_k mk_in hrkl hreprk (fun h => Bool.noConfusion h) hmk_m) <|
      fs_jnz_slt0_i8 ?_ ?_
  · intro hslt
    have hlt_v : (vs.values[l.toNat]?.getD 0#8).slt 0#8 = true := by
      rw [List.getElem?_eq_getElem hl_vl, Option.getD_some]; exact fs_bv8_sext32_slt0_true hslt
    have hsem' := fsRedSem_false hstp.core hsem_in hk_arr hl_lt hlt_v
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      ihk (cm, msz, k + 1#32, repr_k, tmp_k, lm_k) mk_in (hk1 ▸ fs_sub_step hk_lt)
      ⟨hk1 ▸ hk_lt, hmsz_cv, hrkl, hreprk, html, hlml, hmk_in, hk1 ▸ hsem', hmk_m⟩
  · refine wp_join_state_pure (α := Bool) (fun cm' => (cm', ())) (fun _ => True)
      (fun _ cm' _ => ?_) fun Jcm hJcm => ?_
    · exact fs_reduce_tail_wp Γ hFind hstp hvl_len hrkl hreprk html hlml hmsz_cv hmk_in hsem_in
        hk_arr rfl hl_lt hmk_m
        (fun r mr hrl hrep hmr => ex true false cm' false r mr hrl hrep
          (fun h => Bool.noConfusion h) hmr)
        (fun r mr hrl hrep hsem' hmr => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ihk (cm', msz, k + 1#32, r, tmp_k, lm_k) mr (hk1 ▸ fs_sub_step hk_lt)
            ⟨hk1 ▸ hk_lt, hmsz_cv, hrl, hrep, html, hlml, hmk_in, hk1 ▸ hsem', hmr⟩)
        (fun r mr hrl hrep hmr => ex false true cm' false r mr hrl hrep
          (fun _ h => Bool.noConfusion h) hmr)
        (fun r mr hrl hrep hmr => ex false false cm' true r mr hrl hrep
          (fun _ _ h => Bool.noConfusion h) hmr)
        (fun msz' r1 t1 l1 m1 hm1 hr1 hrep1 ht1 hl1 hmk1 hsem1 hm1_m =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            ihk (cm', msz', k + 1#32, r1, t1, l1) m1 (hk1 ▸ fs_sub_step hk_lt)
              ⟨hk1 ▸ hk_lt, hm1, hr1, hrep1, ht1, hl1, hmk1, hk1 ▸ hsem1, hm1_m⟩)
    · have hl_mc : (l >>> (1 : Nat)).toNat < vs.min_clr.length :=
        hmc_len.symm ▸ Nat.lt_of_lt_of_le (fs_div2_lt hl_lt) hcv_le
      exact head_wp_lshr_imm (c := 1) rfl (by decide) <|
        fs_wp_ld32_32
          (fs_ld_r_gen hmk_m fun a => fs_ld_r_gen a (loadVal_array (t := i32) (by decide) hl_mc)) <|
        fs_jnz_ne (fun _ => head_wp_jump rfl rfl (hJcm true trivial))
          (fun _ => head_wp_jump rfl rfl (hJcm cm trivial))

/-! ## 5. Clause-Count Decrement (`fs_dec_red_irred_wp`, `fs_dec_hdr_red_wp`) -/

@[expose] public noncomputable def fs_dec_hdr_word_expr {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (off : BitVec 64) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _Jd => .cons (fun _ => k) .nil) fun Jd =>
  .let_ ⟨.add i64, (.var hp, (.imm off, ()))⟩ fun p1 =>
  .load i64 (.var p1.1) fun v =>
  .let_ ⟨.cmp .ugt i64 .bool rfl, (.var v, (.imm 0, ()))⟩ fun c =>
  .jnz (.var c.1)
    (.let_ ⟨.add i64, (.var hp, (.imm off, ()))⟩ fun p2 =>
     .load i64 (.var p2.1) fun v2 =>
     .let_ ⟨.sub i64, (.var v2, (.imm 1, ()))⟩ fun v3 =>
     .let_ ⟨.add i64, (.var hp, (.imm off, ()))⟩ fun p3 =>
     .store (t := i64) (.var v3.1) (.var p3.1) (.jump Jd.1 ()))
    (.jump Jd.1 ())

@[expose] public noncomputable def fs_dec_red_irred_expr {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (isRed : V .bool) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _J => .cons (fun _ => k) .nil) fun J =>
  .jnz (.var isRed)
    (fs_dec_hdr_word_expr hp 496 (.jump J.1 ()))
    (fs_dec_hdr_word_expr hp 488 (.jump J.1 ()))

@[expose] public noncomputable def fs_dec_hdr_red_expr {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (hdr : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun _J => .cons (fun _ => k) .nil) fun J =>
  .let_ ⟨.and i32, (.var hdr, (.imm 4194304, ()))⟩ fun p1 =>
  .let_ ⟨.cmp .ne i32 .bool rfl, (.var p1.1, (.imm 0, ()))⟩ fun p2 =>
  .jnz (.var p2.1)
    (fs_dec_hdr_word_expr hp 496 (.jump J.1 ()))
    (fs_dec_hdr_word_expr hp 488 (.jump J.1 ()))

private def fs_dec_post (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 h : FullHdr)
    (vs0 vs : ArrVals) (R : Mem 64 → Prop) (hp : Val i64) (h1 : FullHdr) (md : Mem 64) : Prop :=
  h1.CfgEq h ∧ h1.arena_len = h.arena_len ∧ h1.cur_vars = h.cur_vars ∧
    CongCoreState F0 F_cur congFwdSubsumeArrs h0 h1 vs0 vs ∧
    (Eq (h1.At hp) ⋆ ArrSet h1 congFwdSubsumeArrs vs ⋆ R) md

private theorem fs_dec_hdr_word_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp v : Val i64} {off : Nat} {k : Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 (v - 1#64).toInt ++
      h.toBytes.drop (off + 8) = h'.toBytes)
    (hcfg : h'.CfgEq h) (hal : h'.arena_len = h.arena_len) (hcv : h'.cur_vars = h.cur_vars)
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hst' : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h1 m1, h1.CfgEq h → h1.arena_len = h.arena_len → h1.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h1 vs0 vs →
      (Eq (h1.At hp) ⋆ ArrSet h1 congFwdSubsumeArrs vs ⋆ R) m1 → wp Γ Q X k m1) :
    wp Γ Q X (fs_dec_hdr_word_expr hp (BitVec.ofNat 64 off) k) m := by
  unfold fs_dec_hdr_word_expr
  refine wp_join_state0 (α := FullHdr) (fs_dec_post F0 F_cur h0 h vs0 vs R hp)
    (fun _ h1 md ⟨hc, ha, hv, hs, hmd⟩ => hk h1 md hc ha hv hs hmd) fun Jd hJd =>
    fs_wp_ld_hdr hoff hslice hm <| fs_jnz_ugt (fun _ => fs_wp_ld_hdr hoff hslice hm <|
      head_wp_sub rfl rfl <| fs_wp_st_hdr hoff hslice hupd hm fun m1 hm1 =>
        head_wp_jump rfl rfl <| hJd h' m1
          ⟨hcfg, hal, hcv, hst', by rwa [ArrSet.congr_hdr hcfg.symm] at hm1⟩)
      (fun _ => head_wp_jump rfl rfl (hJd h m ⟨rfl, rfl, rfl, hst, hm⟩))

private theorem fs_dec_branch_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp : Val i64} {b : Bool} {k : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h' m', h'.CfgEq h → h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.jnz (.var b) (fs_dec_hdr_word_expr hp 496 k)
      (fs_dec_hdr_word_expr hp 488 k)) m :=
  head_wp_jnz rfl
    (fun _ => fs_dec_hdr_word_wp (off := 496) (h' := h.set_num_redundant (h.num_redundant - 1#64))
      Γ (by decide) h.slice_num_redundant (h.set_num_redundant_toBytes _) rfl rfl rfl hst
      ⟨hst.arr_lens, ⟨cg_denseHdrBounds_of_same hst.core.bounds rfl rfl rfl rfl rfl rfl,
        cg_congCapBounds_of_cfgEq hst.core.caps rfl, { hst.core.witness with }, hst.core.nodup,
        hst.core.first_red_ok, hst.core.cur_level_zero, hst.core.dense_nonzero⟩,
        hst.hdr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩ hm hk)
    (fun _ => fs_dec_hdr_word_wp (off := 488) (h' := h.set_num_irred (h.num_irred - 1#64))
      Γ (by decide) h.slice_num_irred (h.set_num_irred_toBytes _) rfl rfl rfl hst
      ⟨hst.arr_lens, ⟨cg_denseHdrBounds_of_same hst.core.bounds rfl rfl rfl rfl rfl rfl,
        cg_congCapBounds_of_cfgEq hst.core.caps rfl, { hst.core.witness with }, hst.core.nodup,
        hst.core.first_red_ok, hst.core.cur_level_zero, hst.core.dense_nonzero⟩,
        hst.hdr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hst.arena_refs, hst.repr_inv, hst.glue_used23_eq⟩ hm hk)

public theorem fs_dec_red_irred_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp : Val i64} {isRed : Bool} {k : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h' m', h'.CfgEq h → h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_dec_red_irred_expr hp isRed k) m := by
  unfold fs_dec_red_irred_expr
  refine wp_join_state0 (α := FullHdr) (fs_dec_post F0 F_cur h0 h vs0 vs R hp)
    (fun _ h' md ⟨hc, ha, hv, hs, hmd⟩ => hk h' md hc ha hv hs hmd) fun J hJ =>
    fs_dec_branch_wp Γ hst hm fun h' m' hc ha hv hs hm' =>
      head_wp_jump rfl rfl (hJ h' m' ⟨hc, ha, hv, hs, hm'⟩)

public theorem fs_dec_hdr_red_wp (Γ : Env) {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {hp : Val i64} {hdr : Val i32} {k : Expr Val Cont [i64]}
    (hst : CongCoreState F0 F_cur congFwdSubsumeArrs h0 h vs0 vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congFwdSubsumeArrs vs ⋆ R) m)
    (hk : ∀ h' m', h'.CfgEq h → h'.arena_len = h.arena_len → h'.cur_vars = h.cur_vars →
      CongCoreState F0 F_cur congFwdSubsumeArrs h0 h' vs0 vs →
      (Eq (h'.At hp) ⋆ ArrSet h' congFwdSubsumeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (fs_dec_hdr_red_expr hp hdr k) m := by
  unfold fs_dec_hdr_red_expr
  refine wp_join_state0 (α := FullHdr) (fs_dec_post F0 F_cur h0 h vs0 vs R hp)
    (fun _ h' md ⟨hc, ha, hv, hs, hmd⟩ => hk h' md hc ha hv hs hmd) fun J hJ =>
    head_wp_and rfl rfl <| head_wp_cmp_bits rfl rfl <|
      fs_dec_branch_wp Γ hst hm fun h' m' hc ha hv hs hm' =>
        head_wp_jump rfl rfl (hJ h' m' ⟨hc, ha, hv, hs, hm'⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
