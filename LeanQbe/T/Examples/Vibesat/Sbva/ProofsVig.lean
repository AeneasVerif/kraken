/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-! # FrameCalc WP Proofs for SBVA 3-Hop VIG Helpers (`Vibesat.Sbva.ProofsVig`) -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Vibesat.Sbva.Proofs
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Vibesat.Sbva.Src LeanQbe.T.Examples.Vibesat.Sbva.Spec

/-! ## 0. Pure BitVec/Nat Bounds, Separation, & `O(1)` Head-Step Micro-Kit -/
private theorem vg_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem vg_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem vg_shl1 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem vg_step64 {v n : BitVec 64} (h : v.toNat < n.toNat) :
    (v + 1#64).toNat ≤ n.toNat ∧ n.toNat - (v + 1#64).toNat < n.toNat - v.toNat :=
  have h1 := vg_add64 (a := v) (b := 1#64) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)
  ⟨h1 ▸ h, h1 ▸ Nat.sub_lt_sub_left h (Nat.lt_succ_self _)⟩
private theorem vg_add32_1 {v n : BitVec 32} (h : v.toNat < n.toNat) :
    (v + 1#32).toNat = v.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)]
private theorem vg_step32 {v n : BitVec 32} (h : v.toNat < n.toNat) :
    (v + 1#32).toNat ≤ n.toNat ∧ n.toNat - (v + 1#32).toNat < n.toNat - v.toNat :=
  have h1 := vg_add32_1 h; ⟨h1 ▸ h, h1 ▸ Nat.sub_lt_sub_left h (Nat.lt_succ_self _)⟩
private theorem vg_step32_c {v c : BitVec 32} {k : Nat} (h : v.toNat < c.toNat)
    (hc : c.toNat ≤ k) : k - (v + 1#32).toNat < k - v.toNat :=
  vg_add32_1 h ▸ Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h hc) (Nat.lt_succ_self _)
private theorem vg_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem vg_dv_nat (d0 d1 : BitVec 32) :
    (d0.setWidth 64 + d1.setWidth 64 + 1#64).toNat = d0.toNat + d1.toNat + 1 := by
  have h01 : (d0.setWidth 64 + d1.setWidth 64).toNat = d0.toNat + d1.toNat := by
    have hlt := Nat.lt_trans (Nat.add_lt_add d0.isLt d1.isLt) (by decide : 2 ^ 32 + 2 ^ 32 < 2 ^ 64)
    rw [vg_add64 (by rw [vg_z64, vg_z64]; exact hlt), vg_z64, vg_z64]
  have hlt1 := Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add d0.isLt d1.isLt) 1)
    (by decide : 2 ^ 32 + 2 ^ 32 + 1 < 2 ^ 64)
  rw [vg_add64 (by rw [h01]; exact hlt1), h01]; rfl
private theorem vg_dv_nz (d0 d1 : BitVec 32) : d0.setWidth 64 + d1.setWidth 64 + 1#64 ≠ 0#64 :=
  fun h => Nat.succ_ne_zero _ (vg_dv_nat d0 d1 ▸ congrArg BitVec.toNat h)
private theorem vg_dv_mul_nz (d0 d1 csz : BitVec 32) (hlo : 2 ≤ csz.toNat) (hhi : csz.toNat ≤ 8) :
    (d0.setWidth 64 + d1.setWidth 64 + 1#64) * csz.setWidth 64 ≠ 0#64 := fun h0 => by
  have hz := congrArg BitVec.toNat h0
  have hlt : (d0.toNat + d1.toNat + 1) * csz.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ hhi) (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right
      (Nat.add_lt_add_right (Nat.add_lt_add d0.isLt d1.isLt) 1) (by decide)) (by decide))
  rw [BitVec.toNat_mul, vg_dv_nat, vg_z64, Nat.mod_eq_of_lt hlt] at hz
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.lt_of_lt_of_le (by decide) hlo)) hz
private theorem vg_w0_addk (w0 : BitVec 32) {k : Nat} (hk : k < 8) :
    (w0.setWidth 64 + BitVec.ofNat 64 k).toNat = w0.toNat + k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  have hlt := Nat.lt_trans (Nat.add_lt_add w0.isLt hk) (by decide : 2 ^ 32 + 8 < 2 ^ 64)
  rw [vg_add64 (by rw [vg_z64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hlt),
    vg_z64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
private theorem vg_ar_j_lt {w0 csz j : BitVec 32} {alen acap : Nat} (hle : alen ≤ acap)
    (h1 : (w0.setWidth 64 + 3#64 + csz.setWidth 64).toNat ≤ alen) (h2 : j.toNat < csz.toNat) :
    (w0.setWidth 64 + 3#64 + j.setWidth 64).toNat < acap := by
  have add3 : ∀ x : BitVec 32, (w0.setWidth 64 + 3#64 + x.setWidth 64).toNat =
      w0.toNat + 3 + x.toNat := fun x => by
    have h3 := vg_w0_addk w0 (k := 3) (by decide)
    have hlt := Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right w0.isLt 3) x.isLt)
      (by decide : 2 ^ 32 + 3 + 2 ^ 32 < 2 ^ 64)
    rw [vg_add64 (by rw [h3, vg_z64]; exact hlt), h3, vg_z64]
  rw [add3] at h1 ⊢; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) (Nat.le_trans h1 hle)
private theorem vg_shl1_add1 {x : BitVec 32} {lim : Nat} (hx : x.toNat < lim)
    (hlim : 2 * lim < 2 ^ 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat ∧ 2 * x.toNat < 2 * lim ∧
    (x.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 ∧ 2 * x.toNat + 1 < 2 * lim := by
  have h2x := Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 2)
  have h2x1 : 2 * x.toNat + 1 < 2 * lim := by
    have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hx); rw [Nat.mul_succ] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) h1
  have hsh : (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
    rw [vg_shl1 (by rw [vg_z64]; exact Nat.lt_trans (Nat.lt_trans h2x hlim) (by decide)), vg_z64]
  exact ⟨hsh, h2x, by
    rw [vg_add64 (by rw [hsh]; exact Nat.lt_trans (Nat.lt_trans h2x1 hlim) (by decide)), hsh]; rfl,
    h2x1⟩
private theorem vg_lit_shl {sl : BitVec 32} {cv : BitVec 64} {mx len : Nat} (hcv : cv.toNat ≤ mx)
    (hmx : mx < 2 * 268435456) (hlen : len = 4 * mx)
    (hsl : (sl.setWidth 64).toNat < (cv <<< (1 : Nat)).toNat) :
    sl.toNat < 2 * cv.toNat ∧ (sl.setWidth 64 <<< (1 : Nat)).toNat = 2 * sl.toNat ∧
    2 * sl.toNat < len ∧ (sl.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * sl.toNat + 1 ∧
    2 * sl.toNat + 1 < len := by
  rw [vg_z64, vg_shl1 (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hcv hmx)
    (by decide)) (by decide))] at hsl
  have h2 := vg_shl1_add1 (Nat.lt_of_lt_of_le hsl (Nat.mul_le_mul_left 2 hcv))
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hmx (by decide))
      (by decide)) (by decide))
  have h4eq : 2 * (2 * mx) = len := by rw [← Nat.mul_assoc, hlen]
  exact ⟨hsl, h2.1, h4eq ▸ h2.2.1, h2.2.2.1, h4eq ▸ h2.2.2.2⟩
private theorem vg_cv_add_lt {cv : BitVec 64} {n1 : BitVec 32} {mx : Nat} (hcv : cv.toNat ≤ mx)
    (hmx : mx < 2 * 268435456) (hn1 : n1.toNat < cv.toNat) :
    (cv + n1.setWidth 64).toNat = cv.toNat + n1.toNat ∧ cv.toNat + n1.toNat < 2 * mx := by
  have hlt : cv.toNat + n1.toNat < 2 * mx := by
    rw [Nat.two_mul]; exact Nat.add_lt_add_of_le_of_lt hcv (Nat.lt_of_lt_of_le hn1 hcv)
  have hlt64 : cv.toNat + n1.toNat < 2 ^ 64 := Nat.lt_trans hlt
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmx (by decide)) (by decide))
  exact ⟨by rw [vg_add64 (by rw [vg_z64]; exact hlt64), vg_z64], hlt⟩
private theorem vg_off_wi {off wsz wi lim wlen : BitVec 64} {wcap : Nat} (hwl : wlen.toNat ≤ wcap)
    (hoff : off.toNat ≤ wlen.toNat) (hwsz : wsz.toNat ≤ (wlen - off).toNat)
    (hlim : lim.toNat ≤ wsz.toNat) (hwi : wi.toNat < lim.toNat) :
    (off + wi).toNat = off.toNat + wi.toNat ∧ off.toNat + wi.toNat < wcap := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hoff)] at hwsz
  have hlt_wl : off.toNat + wi.toNat < wlen.toNat := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hwi (Nat.le_trans hlim hwsz)) _)
    (Nat.le_of_eq (Nat.add_sub_of_le hoff))
  exact ⟨vg_add64 (Nat.lt_trans hlt_wl wlen.isLt), Nat.lt_of_lt_of_le hlt_wl hwl⟩
private theorem vg_u_lt_w2 {u : BitVec 32} {cv mx len : Nat} (hcv : cv ≤ mx) (hlen : len = 2 * mx)
    (hu : u.toNat < cv) : u.toNat < len :=
  hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hu hcv) (Nat.le_mul_of_pos_left _ (by decide))
private theorem vg_ar_02 {w0 : BitVec 32} {alen len : Nat} (hal : alen ≤ len)
    (h3 : (w0.setWidth 64 + 3#64).toNat ≤ alen) : w0.toNat < len ∧ w0.toNat + 2 < len :=
  have h3' : w0.toNat + 3 ≤ len := Nat.le_trans (vg_w0_addk w0 (k := 3) (by decide) ▸ h3) hal
  ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h3',
   Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) h3'⟩
private theorem vg_build_lens {h : FullHdr} {vs : ArrVals} (hb : FactorHdrBounds h)
    (hlen : ArrLensOk h sbvaVig3BuildArrs vs) :
    vs.watch_vec.length = 4 * h.max_vars.toNat ∧ vs.repr.length = 2 * h.max_vars.toNat ∧
    vs.arena.length = h.arena_cap.toNat ∧ vs.watch_stk.length = h.wcap.toNat ∧
    vs.work_stk2.length = 2 * h.max_vars.toNat ∧ 2 * h.max_vars.toNat < 2 ^ 32 :=
  ⟨hlen .watch_vec (by decide), hlen .repr (by decide), hlen .arena (by decide),
   hlen .watch_stk (by decide), hlen .work_stk2 (by decide),
   Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hb.max_vars_lt (by decide)) (by decide)⟩
private theorem vg_sep5 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) :
    (∃ R, (A ⋆ R) m) ∧ (∃ R, (B ⋆ R) m) ∧ (∃ R, (C ⋆ R) m) ∧ (∃ R, (D ⋆ R) m) ∧ (∃ R, (E ⋆ R) m) :=
  have exM : ∀ {X Y Z : Mem 64 → Prop}, (X ⋆ Y ⋆ Z) m → ∃ R, (Y ⋆ R) m := fun {X Y Z} h =>
    ⟨X ⋆ Z, by rw [sep_comm X Y, sep_assoc] at h; exact h⟩
  ⟨⟨_, by simpa only [sep_assoc] using hm⟩,
   exM (X := A) (Y := B) (Z := C ⋆ D ⋆ E ⋆ F) (by simpa only [sep_assoc] using hm),
   exM (X := A ⋆ B) (Y := C) (Z := D ⋆ E ⋆ F) (by simpa only [sep_assoc] using hm),
   exM (X := A ⋆ B ⋆ C) (Y := D) (Z := E ⋆ F) (by simpa only [sep_assoc] using hm),
   exM (X := A ⋆ B ⋆ C ⋆ D) (Y := E) (Z := F) hm⟩
/-! ## 1. VIG Memory Predicates & `O(1)` Head-Step Combinators -/
private def Vig3Rest (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr ⋆
    array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆ R
private def Vig3Inv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ w2 : List (BitVec 32), w2.length = vs.work_stk2.length ∧
    (array (t := i32) h.work_stk2 w2 ⋆ Vig3Rest hp h vs R) m
private theorem vig3BuildMem_eq {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆ R) =
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ Vig3Rest hp h vs R) := by
  dsimp only [sbvaVig3BuildArrs, Vig3Rest]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  have h1 : ∀ A B C D E F G : Mem 64 → Prop, (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F)))) ⋆ G) =
      (F ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G)) := fun A B C D E F G => by
    simpa only [sep_assoc] using congrArg (· ⋆ G) (sep_comm (A ⋆ B ⋆ C ⋆ D ⋆ E) F)
  exact h1 ..
private theorem vig3BuildMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.work_stk2 w2' ⋆ Vig3Rest hp h vs R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆ R) m := by
  rw [vig3BuildMem_eq]; dsimp only [Vig3Rest]; simp only [arrset_simp]; exact hm
private theorem vig3Rest_parts {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ Vig3Rest hp h vs R) m) :
    (∃ R', (Eq (h.At hp) ⋆ R') m) ∧ (∃ R', (array (t := i32) h.watch_vec vs.watch_vec ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.repr vs.repr ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.arena vs.arena ⋆ R') m) ∧
    (∃ R', (array (t := i32) h.watch_stk vs.watch_stk ⋆ R') m) :=
  vg_sep5 (F := R ⋆ array (t := i32) h.work_stk2 w2)
    (by dsimp only [Vig3Rest] at hm; rw [sep_comm] at hm; simpa only [sep_assoc] using hm)
section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem vA {n} {a b : Arg Val (.bits n)} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (a, b, ())) k) m := head_wp_add rfl rfl h
private theorem vAn {n} {a b : Arg Val (.bits n)} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (a, b, ())) k) m := head_wp_and rfl rfl h
private theorem vZ {a : Arg Val i32} {k : K1 rs i64} (h : wp Γ Q X (k (a.val.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (a, ())) k) m := head_wp_zext rfl (by decide) h
private theorem vT {a : Arg Val i64} {k : K1 rs i32} (h : wp Γ Q X (k (a.val.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (a, ())) k) m := head_wp_trunc rfl (by decide) h
private theorem vShl1 {x : BitVec 64} {k : K1 rs i64} (h : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl h
private theorem vShr {x c : BitVec 32} {k : K1 rs i32}
    (h : wp Γ Q X (k (x >>> (c.toNat % 32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (.var x, .imm c, ())) k) m := head_wp_lshr rfl rfl h
private theorem vJ {ts} {L : Cont ts} {args : Tup (Arg Val) ts} (h : L (vals args) m) :
    wp Γ Q X (.jump L args) m := head_wp_jump rfl rfl h
private theorem vR {args : Tup (Arg Val) rs} (h : Q (vals args) m) :
    wp Γ Q X (.ret args) m := head_wp_ret rfl h
private theorem jEq {n} {va vb : BitVec n} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va = vb → wp Γ Q X e₁ m)
    (hF : va ≠ vb → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl)
      (a, b, ())) fun c => .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem jNe {n} {va vb : BitVec n} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va ≠ vb → wp Γ Q X e₁ m)
    (hF : va = vb → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl)
      (a, b, ())) fun c => .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
private theorem jUlt {n} {va : BitVec n} {b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < b.val.toNat → wp Γ Q X e₁ m) (hF : b.val.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem jUle {n} {va : BitVec n} {b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat ≤ b.val.toNat → wp Γ Q X e₁ m) (hF : b.val.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_ge (of_decide_eq_false h)))
private theorem jUgt {n} {va : BitVec n} {b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem jUge {n} {va : BitVec n} {b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_ge (of_decide_eq_false h)))
private theorem jPass {ts} {L P : Cont ts} {entry : Tup Cont [ts] → Expr Val Cont rs}
    {argFn : Tup Val ts → Tup (Arg Val) ts} (hval : ∀ xs, vals (argFn xs) = xs)
    (hL : ∀ xs ml, P xs ml → L xs ml)
    (he : ∀ J : Cont ts, (∀ xs ml, P xs ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => Blocks.cons (fun p => .jump L (argFn p)) Blocks.nil)
      entry) m := wp_join_group P (fun _ xs ml hp => by
    rw [Blocks.get_here]; exact head_wp_jump rfl (hval xs) (hL xs ml hp)) he
private theorem vgClamp {wsz k : BitVec 64} {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    (hb : ∀ (J : Cont [i64]) (lim : BitVec 64), lim.toNat ≤ wsz.toNat → lim.toNat ≤ k.toNat →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (lim, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) bodies fun Js =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var wsz, .imm k, ())) fun c =>
      .jnz (.var c.1) (.jump Js.1 (.var wsz, ())) (.jump Js.1 (.imm k, ()))) m :=
  wp_join_state1 (t := i64) (fun x : BitVec 64 => x)
    (fun lim m' => m = m' ∧ lim.toNat ≤ wsz.toNat ∧ lim.toNat ≤ k.toNat)
    (fun J lim _ ⟨rfl, h1, h2⟩ => hb J lim h1 h2)
    (fun _ hJ => jUlt (fun hlt => vJ (hJ wsz m ⟨rfl, Nat.le_refl _, Nat.le_of_lt hlt⟩))
      (fun hge => vJ (hJ k m ⟨rfl, hge, Nat.le_refl _⟩)))
private theorem vgSat {cur add cap : BitVec 32}
    {bodies : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]}
    (hb : ∀ (J : Cont [i32]) (v : BitVec 32),
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) bodies fun Js =>
      .let_ (Op.mk (.sub i32) (.imm cap, .var add, ())) fun d =>
      .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var cur, .var d.1, ())) fun c =>
      .jnz (.var c.1) (.jump Js.1 (.imm cap, ()))
        (.let_ (Op.mk (.add i32) (.var cur, .var add, ())) fun s => .jump Js.1 (.var s.1, ()))) m :=
  wp_join_state1 (t := i32) (fun x : BitVec 32 => x) (fun _ m' => m = m')
    (fun J v _ h => h ▸ hb J v) (fun _ hJ => head_wp_sub rfl rfl <|
      jUgt (fun _ => vJ (hJ _ m rfl)) (fun _ => vA <| vJ (hJ _ m rfl)))
private theorem vgLdH {hp val : BitVec 64} {h : FullHdr} {off : Nat}
    {k : Val i64 → Expr Val Cont rs}
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : ∃ R', (Eq (h.At hp) ⋆ R') m)
    (hk : wp Γ Q X (k val) m) (hoff : off + 8 ≤ 1152 := by decide) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  rcases hh with ⟨_, hm⟩; rcases sep_extract_eq2 hm with ⟨_, hp1, h1⟩
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes _ := hp1; rw [hsp] at hm1
  exact vA <| head_wp_load rfl (loadVal_frame h1 (loadVal_cell64 hm1)) hk
private theorem vgLd32 {b idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hm : ∃ R', (array (t := i32) b xs ⋆ R') m)
    (hn : idx.toNat = n) (hi : n < xs.length) (hk : wp Γ Q X (k (xs[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var b, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  let ⟨_, hR⟩ := hm; head_wp_mul rfl rfl <| vA <|
    head_wp_load rfl (vg_addr4 hn ▸ loadVal_array (by decide) hi hR) hk
private theorem vgStW2 {hp idx : BitVec 64} {h : FullHdr} {vs : ArrVals} {w2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ Vig3Rest hp h vs R) m) (hn : idx.toNat = n)
    (hi : n < w2.length) (hk : ∀ w2' m', w2'.length = w2.length →
      (array (t := i32) h.work_stk2 w2' ⋆ Vig3Rest hp h vs R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.work_stk2, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| vA <| head_wp_store rfl (vg_addr4 hn)
    (store_array (t := i32) v.val (by decide) hi hm) fun m' hm' => hk _ m' (List.length_set ..) hm'
private theorem vgStSatW2 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {w2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {u add : BitVec 32} {ts} {J : Cont ts} {args : Tup (Arg Val) ts}
    (hm : (array (t := i32) h.work_stk2 w2 ⋆ Vig3Rest hp h vs R) m) (hu : u.toNat < w2.length)
    (hw2 : w2.length = vs.work_stk2.length) (hJ : ∀ m', Vig3Inv hp h vs R m' → J (vals args) m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var u, ())) fun z1 =>
      .let_ (Op.mk (.mul i64) (.var z1.1, .imm 4#64, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (.var h.work_stk2, .var o1.1, ())) fun p1 =>
      .load i32 (.var p1.1) fun cur_s => .let_ (Op.mk (.zext 32 64) (.var u, ())) fun z2 =>
      .let_ (Op.mk (.mul i64) (.var z2.1, .imm 4#64, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (.var h.work_stk2, .var o2.1, ())) fun p2 =>
      .group (sig := [[i32]])
        (fun _ => Blocks.cons (fun nv => .store (.var nv.1) (.var p2.1) (.jump J args)) Blocks.nil)
        fun Js => .let_ (Op.mk (.sub i32) (.imm 0x3FFFFFFF#32, .var add, ())) fun d =>
          .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var cur_s, .var d.1, ())) fun c =>
          .jnz (.var c.1) (.jump Js.1 (.imm 0x3FFFFFFF#32, ())) (.let_ (Op.mk (.add i32)
            (.var cur_s, .var add, ())) fun s => .jump Js.1 (.var s.1, ()))) m :=
  vZ <| vgLd32 ⟨_, hm⟩ (vg_z64 u) hu <| vZ <| head_wp_mul rfl rfl <| vA <| vgSat fun _ nv => by
    rw [Blocks.get_here]; dsimp only
    exact head_wp_store rfl (vg_addr4 (vg_z64 u)) (store_array (t := i32) nv (by decide) hu hm)
      fun m' hm' => vJ (hJ m' ⟨_, (List.length_set ..).trans hw2, hm'⟩)
end Kit
/-! ## 2. `vibesat_sbva_vig3_hop1_lit`, `hop2_lit`, and `build` WP Proofs -/
public theorem vibesat_sbva_vig3_hop1_lit_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3Hop1Spec a m Q X → Func.wp Γ vibesat_sbva_vig3_hop1_lit_body a m Q X := by
  rintro ⟨hp, sl, v0, n1_0, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_eq ▸ hm_raw; clear hm_raw
  obtain ⟨hwvL, hdgL, harL, hwsL, hw2L, hmx2⟩ := vg_build_lens hb hlen
  have hmx := hb.max_vars_lt; have hcv := hb.cur_vars_le; have hal := hb.arena_len_le
  have hwl := hb.wlen_le; obtain ⟨hHdr, hWv, _, _, _⟩ := vig3Rest_parts hm
  have hret0 : Q (n1_0, ()) m := hQ n1_0 vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  show wp Γ Q X (@vibesat_sbva_vig3_hop1_lit_body Val Cont (hp, sl, v0, n1_0, ())) m
  dsimp only [vibesat_sbva_vig3_hop1_lit_body]
  refine vgLdH h.slice_cur_vars hHdr <| jEq rfl rfl (fun _ => vR hret0) fun _ =>
    vgLdH h.slice_max_vars hHdr <| jUgt (fun _ => vR hret0) fun _ =>
    vZ <| vShl1 <| jUge (fun _ => vR hret0) fun hsl_lt => ?_
  have hsl2 := vg_lit_shl hcv hmx hwvL hsl_lt
  refine vgLdH h.slice_watch_vec hHdr <| vgLdH h.slice_watch_stk hHdr <| vgLdH h.slice_arena hHdr <|
    vgLdH h.slice_repr hHdr <| vgLdH h.slice_work_stk2 hHdr <| vgLdH h.slice_arena_len hHdr <|
    vgLdH h.slice_wlen hHdr <| vZ <| vShl1 <| vgLd32 hWv hsl2.2.1 hsl2.2.2.1 <| vZ <| vZ <| vShl1 <|
    vA <| vgLd32 hWv hsl2.2.2.2.1 hsl2.2.2.2.2 <| vZ <| jUgt (fun _ => vR hret0) fun hoffLe =>
    head_wp_sub rfl rfl <| jUgt (fun _ => vR hret0) fun hwszLe => vgClamp fun _ lim hlimW _ => ?_
  rw [Blocks.get_here]; dsimp only
  refine wp_while_state (α := BitVec 32 × BitVec 64) (fun s => (s.1, s.2, ()))
    (fun s => lim.toNat - s.2.toNat) (fun s m1 => s.2.toNat ≤ lim.toNat ∧ Vig3Inv hp h vs R m1)
    (fun _ hJw => vJ (hJw (n1_0, 0#64) m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩)) ?_
  rintro _ ⟨n1a, wi⟩ m1 ⟨hwiLe, w2a, hw2a, hm1⟩ hRec; rw [Blocks.get_here]; dsimp only
  refine jUlt (fun hwiLt => ?_) (fun _ => vR (hQ n1a w2a m1 hw2a (vig3BuildMem_to_arrSet hm1)))
  obtain ⟨_, _, hDg1, hAr1, hWs1⟩ := vig3Rest_parts hm1
  have hwiO := vg_off_wi hwl hoffLe hwszLe hlimW hwiLt; have hwiS := vg_step64 hwiLt
  refine vA <| vgLd32 hWs1 hwiO.1 (hwsL.symm ▸ hwiO.2) <|
    wp_join_group (fun _ m2 => Vig3Inv hp h vs R m2) (fun _ ⟨n1b, ()⟩ m2 hi => by
      rw [Blocks.get_here]; dsimp only
      exact vA <| vJ (hRec (n1b, wi + 1#64) m2 hwiS.2 ⟨hwiS.1, hi⟩))
      fun _ hJb => vAn <| jNe rfl rfl (fun _ => ?_) fun _ => ?_
  · refine vAn <| vShr <| jPass (fun ⟨_, ()⟩ => rfl) hJb fun _ hJ1 =>
      vZ <| jUlt (fun huLt => ?_) (fun _ => vJ (hJ1 (n1a, ()) m1 ⟨w2a, hw2a, hm1⟩))
    rw [vg_z64] at huLt; have hu2 := vg_shl1_add1 (Nat.lt_of_lt_of_le huLt hcv) hmx2
    have huW2 := vg_u_lt_w2 hcv (hw2a.trans hw2L) huLt
    refine jNe rfl rfl (fun _ => vZ <| vShl1 <| vgLd32 hDg1 hu2.1 (hdgL.symm ▸ hu2.2.1) <| vZ <|
      vA <| vgLd32 hDg1 hu2.2.2.1 (hdgL.symm ▸ hu2.2.2.2) <| vZ <| vA <| vA <|
      head_wp_udiv rfl rfl (vg_dv_nz _ _) <| vT <| wp_join_group (fun _ m2 => Vig3Inv hp h vs R m2)
        (fun _ ⟨n1d, ()⟩ m2 ⟨w2b, hw2b, hm2⟩ => by
          rw [Blocks.get_here]; dsimp only
          exact vgStSatW2 hm2 (vg_u_lt_w2 hcv (hw2b.trans hw2L) huLt) hw2b (hJ1 (n1d, ())))
        fun _ hJi => let sk := vJ (hJi (n1a, ()) m1 ⟨w2a, hw2a, hm1⟩)
          vZ <| vgLd32 ⟨_, hm1⟩ (vg_z64 _) huW2 <| jEq rfl rfl (fun _ => jUlt (fun _ => vZ <|
            jUlt (fun hn1_lt => by
              rw [vg_z64] at hn1_lt; have hc := vg_cv_add_lt hcv hmx hn1_lt
              exact vZ <| vA <| vgStW2 hm1 hc.1 ((hw2a.trans hw2L).symm ▸ hc.2)
                fun w2x m2 hw2x hm2 => vA <| vJ (hJi _ m2 ⟨w2x, hw2x.trans hw2a, hm2⟩))
              (fun _ => sk)) (fun _ => sk)) (fun _ => sk))
      (fun _ => vJ (hJ1 (n1a, ()) m1 ⟨w2a, hw2a, hm1⟩))
  · refine jPass (fun ⟨_, ()⟩ => rfl) hJb fun _ hJc =>
      vZ <| vA <| jUle (fun hw03 => ?_) (fun _ => vJ (hJc (n1a, ()) m1 ⟨w2a, hw2a, hm1⟩))
    have har02 := vg_ar_02 (harL.symm ▸ hal) hw03
    refine vZ <| vgLd32 hAr1 (vg_z64 _) har02.1 <| vZ <| vA <|
      vgLd32 hAr1 (vg_w0_addk _ (k := 2) (by decide)) har02.2 <|
      jPass (fun ⟨_, ()⟩ => rfl) hJc fun _ hJd => let sk := vJ (hJd (n1a, ()) m1 ⟨w2a, hw2a, hm1⟩)
        head_wp_or rfl rfl <| vAn <| jEq rfl rfl (fun _ => jUge (fun hcszLo => jUle (fun hcszHi =>
          vZ <| vA <| vZ <| vA <| jUle (fun hw0Csz => ?_) (fun _ => sk)) (fun _ => sk))
          (fun _ => sk)) (fun _ => sk)
    refine wp_while_state (α := BitVec 32 × BitVec 32) (fun s => (s.1, s.2, ()))
      (fun s => 8 - s.2.toNat) (fun _ m2 => Vig3Inv hp h vs R m2)
      (fun _ hJl => vJ (hJl (n1a, 0#32) m1 ⟨w2a, hw2a, hm1⟩)) ?_
    rintro _ ⟨n1e, j⟩ m2 ⟨w2b, hw2b, hm2⟩ hRec2; rw [Blocks.get_here]; dsimp only
    refine jUlt (fun hjLt => ?_) (fun _ => vJ (hJd (n1e, ()) m2 ⟨w2b, hw2b, hm2⟩))
    obtain ⟨_, _, hDg2, hAr2, _⟩ := vig3Rest_parts hm2
    have hjAr := vg_ar_j_lt hal hw0Csz hjLt; have hjS := vg_step32_c hjLt hcszHi
    refine vZ <| vA <| vZ <| vA <| vgLd32 hAr2 rfl (harL.symm ▸ hjAr) <| vShr <|
      wp_join_group (fun _ m3 => Vig3Inv hp h vs R m3) (fun _ ⟨n1f, ()⟩ m3 hi => by
          rw [Blocks.get_here]; dsimp only; exact vA <| vJ (hRec2 (n1f, j + 1#32) m3 hjS hi))
        fun _ hJe => vZ <| jUlt (fun huLt2 => ?_) (fun _ => vJ (hJe (n1e, ()) m2 ⟨w2b, hw2b, hm2⟩))
    rw [vg_z64] at huLt2; have hu2 := vg_shl1_add1 (Nat.lt_of_lt_of_le huLt2 hcv) hmx2
    have huW2 := vg_u_lt_w2 hcv (hw2b.trans hw2L) huLt2
    refine jNe rfl rfl (fun _ => vZ <| vShl1 <| vgLd32 hDg2 hu2.1 (hdgL.symm ▸ hu2.2.1) <| vZ <|
      vA <| vgLd32 hDg2 hu2.2.2.1 (hdgL.symm ▸ hu2.2.2.2) <| vZ <| vA <| vA <| vZ <|
      head_wp_mul rfl rfl <| head_wp_udiv rfl rfl (vg_dv_mul_nz _ _ _ hcszLo hcszHi) <| vT <|
      wp_join_state1 (t := i32) (fun x : BitVec 32 => x) (fun _ m' => m2 = m')
        (fun _ _ _ h => by
          subst h; rw [Blocks.get_here]; dsimp only
          exact wp_join_group (fun _ m3 => Vig3Inv hp h vs R m3)
            (fun _ ⟨n1d, ()⟩ m3 ⟨w2c, hw2c, hm3⟩ => by
              rw [Blocks.get_here]; dsimp only
              exact vgStSatW2 hm3 (vg_u_lt_w2 hcv (hw2c.trans hw2L) huLt2) hw2c (hJe (n1d, ())))
            fun _ hJi => let sk := vJ (hJi (n1e, ()) m2 ⟨w2b, hw2b, hm2⟩)
              vZ <| vgLd32 ⟨_, hm2⟩ (vg_z64 _) huW2 <| jEq rfl rfl (fun _ => jUlt (fun _ => vZ <|
                jUlt (fun hn1_lt => by
                  rw [vg_z64] at hn1_lt; have hc := vg_cv_add_lt hcv hmx hn1_lt
                  exact vZ <| vA <| vgStW2 hm2 hc.1 ((hw2b.trans hw2L).symm ▸ hc.2)
                    fun w2x m3 hw2x hm3 => vA <| vJ (hJi _ m3 ⟨w2x, hw2x.trans hw2b, hm3⟩))
                  (fun _ => sk)) (fun _ => sk)) (fun _ => sk))
        (fun _ hA => jEq rfl rfl (fun _ => vJ (hA 1#32 m2 rfl)) (fun _ => vJ (hA _ m2 rfl))))
      (fun _ => vJ (hJe (n1e, ()) m2 ⟨w2b, hw2b, hm2⟩))
public theorem vibesat_sbva_vig3_hop2_lit_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3Hop2Spec a m Q X → Func.wp Γ vibesat_sbva_vig3_hop2_lit_body a m Q X := by
  rintro ⟨hp, l1, v0, v1, w1, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_eq ▸ hm_raw; clear hm_raw
  obtain ⟨hwvL, hdgL, harL, hwsL, hw2L, hmx2⟩ := vg_build_lens hb hlen
  have hmx := hb.max_vars_lt; have hcv := hb.cur_vars_le; have hal := hb.arena_len_le
  have hwl := hb.wlen_le; obtain ⟨hHdr, hWv, _, _, _⟩ := vig3Rest_parts hm
  have hret0 : Q () m := hQ vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  show wp Γ Q X (@vibesat_sbva_vig3_hop2_lit_body Val Cont (hp, l1, v0, v1, w1, ())) m
  dsimp only [vibesat_sbva_vig3_hop2_lit_body]
  refine vgLdH h.slice_cur_vars hHdr <| jEq rfl rfl (fun _ => vR hret0) fun _ =>
    vgLdH h.slice_max_vars hHdr <| jUgt (fun _ => vR hret0) fun _ =>
    vZ <| vShl1 <| jUge (fun _ => vR hret0) fun hl1_lt => ?_
  have hl12 := vg_lit_shl hcv hmx hwvL hl1_lt
  refine vgLdH h.slice_watch_vec hHdr <| vgLdH h.slice_watch_stk hHdr <| vgLdH h.slice_arena hHdr <|
    vgLdH h.slice_repr hHdr <| vgLdH h.slice_work_stk2 hHdr <| vgLdH h.slice_arena_len hHdr <|
    vgLdH h.slice_wlen hHdr <| vZ <| vShl1 <| vgLd32 hWv hl12.2.1 hl12.2.2.1 <| vZ <| vZ <| vShl1 <|
    vA <| vgLd32 hWv hl12.2.2.2.1 hl12.2.2.2.2 <| vZ <| jUgt (fun _ => vR hret0) fun hoffLe =>
    head_wp_sub rfl rfl <| jUgt (fun _ => vR hret0) fun hwszLe => vgClamp fun _ lim hlimW _ => ?_
  rw [Blocks.get_here]; dsimp only
  refine wp_while_state1 (t := i64) (fun x : BitVec 64 => x) (fun wi => lim.toNat - wi.toNat)
    (fun wi m1 => wi.toNat ≤ lim.toNat ∧ Vig3Inv hp h vs R m1)
    (fun _ hJw => vJ (hJw 0#64 m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩)) ?_
  rintro _ wi m1 ⟨hwiLe, w2a, hw2a, hm1⟩ hRec; rw [Blocks.get_here]; dsimp only
  refine jUlt (fun hwiLt => ?_) (fun _ => vR (hQ w2a m1 hw2a (vig3BuildMem_to_arrSet hm1)))
  obtain ⟨_, _, hDg1, hAr1, hWs1⟩ := vig3Rest_parts hm1
  have hwiO := vg_off_wi hwl hoffLe hwszLe hlimW hwiLt; have hwiS := vg_step64 hwiLt
  refine vA <| vgLd32 hWs1 hwiO.1 (hwsL.symm ▸ hwiO.2) <| wp_join0 (Vig3Inv hp h vs R)
      (fun _ m2 hi => by
        rw [Blocks.get_here]; exact vA <| vJ (hRec (wi + 1#64) m2 hwiS.2 ⟨hwiS.1, hi⟩))
      fun _ hJb => vAn <| jNe rfl rfl (fun _ => ?_) fun _ => ?_
  · refine vAn <| vShr <| jPass (fun _ => rfl) (fun _ => hJb) fun _ hJ1 =>
      let sk := vJ (hJ1 () m1 ⟨w2a, hw2a, hm1⟩); vZ <| jUlt (fun huLt => ?_) (fun _ => sk)
    rw [vg_z64] at huLt; have hu2 := vg_shl1_add1 (Nat.lt_of_lt_of_le huLt hcv) hmx2
    exact jNe rfl rfl (fun _ => jNe rfl rfl (fun _ => vZ <| vShl1 <|
      vgLd32 hDg1 hu2.1 (hdgL.symm ▸ hu2.2.1) <| vZ <| vA <|
      vgLd32 hDg1 hu2.2.2.1 (hdgL.symm ▸ hu2.2.2.2) <| vZ <| vA <| vA <| vZ <|
      head_wp_udiv rfl rfl (vg_dv_nz _ _) <| vT <|
      vgStSatW2 hm1 (vg_u_lt_w2 hcv (hw2a.trans hw2L) huLt) hw2a (hJ1 ())) (fun _ => sk))
      (fun _ => sk)
  · refine jPass (fun _ => rfl) (fun _ => hJb) fun _ hJc =>
      vZ <| vA <| jUle (fun hw03 => ?_) (fun _ => vJ (hJc () m1 ⟨w2a, hw2a, hm1⟩))
    have har02 := vg_ar_02 (harL.symm ▸ hal) hw03
    refine vZ <| vgLd32 hAr1 (vg_z64 _) har02.1 <| vZ <| vA <|
      vgLd32 hAr1 (vg_w0_addk _ (k := 2) (by decide)) har02.2 <|
      jPass (fun _ => rfl) hJc fun _ hJd => let sk := vJ (hJd () m1 ⟨w2a, hw2a, hm1⟩)
        head_wp_or rfl rfl <| vAn <| jEq rfl rfl (fun _ => jUge (fun hcszLo => jUle (fun hcszHi =>
          vZ <| vA <| vZ <| vA <| jUle (fun hw0Csz => ?_) (fun _ => sk)) (fun _ => sk))
          (fun _ => sk)) (fun _ => sk)
    refine wp_while_state1 (t := i32) (fun x : BitVec 32 => x) (fun j => 8 - j.toNat)
      (fun _ m2 => Vig3Inv hp h vs R m2) (fun _ hJl => vJ (hJl 0#32 m1 ⟨w2a, hw2a, hm1⟩)) ?_
    rintro _ j m2 ⟨w2b, hw2b, hm2⟩ hRec2; rw [Blocks.get_here]; dsimp only
    refine jUlt (fun hjLt => ?_) (fun _ => vJ (hJd () m2 ⟨w2b, hw2b, hm2⟩))
    obtain ⟨_, _, hDg2, hAr2, _⟩ := vig3Rest_parts hm2
    have hjAr := vg_ar_j_lt hal hw0Csz hjLt; have hjS := vg_step32_c hjLt hcszHi
    refine vZ <| vA <| vZ <| vA <| vgLd32 hAr2 rfl (harL.symm ▸ hjAr) <| vShr <|
      wp_join0 (Vig3Inv hp h vs R)
        (fun _ m3 hi => by rw [Blocks.get_here]; exact vA <| vJ (hRec2 (j + 1#32) m3 hjS hi))
        fun _ hJe =>
          let sk := vJ (hJe m2 ⟨w2b, hw2b, hm2⟩); vZ <| jUlt (fun huLt2 => ?_) (fun _ => sk)
    rw [vg_z64] at huLt2; have hu2 := vg_shl1_add1 (Nat.lt_of_lt_of_le huLt2 hcv) hmx2
    exact jNe rfl rfl (fun _ => jNe rfl rfl (fun _ => vZ <| vShl1 <|
      vgLd32 hDg2 hu2.1 (hdgL.symm ▸ hu2.2.1) <| vZ <| vA <|
      vgLd32 hDg2 hu2.2.2.1 (hdgL.symm ▸ hu2.2.2.2) <| vZ <| vA <| vA <| vZ <| vZ <|
      head_wp_mul rfl rfl <| head_wp_udiv rfl rfl (vg_dv_mul_nz _ _ _ hcszLo hcszHi) <| vT <|
      vgStSatW2 hm2 (vg_u_lt_w2 hcv (hw2b.trans hw2L) huLt2) hw2b hJe) (fun _ => sk)) (fun _ => sk)
public theorem vibesat_sbva_vig3_build_wp (Γ : Env)
    (hHop1 : Γ.Has "vibesat_sbva_vig3_hop1_lit" sbvaVig3Hop1Spec)
    (hHop2 : Γ.Has "vibesat_sbva_vig3_hop2_lit" sbvaVig3Hop2Spec) :
    ∀ a m Q X, sbvaVig3BuildSpec a m Q X → Func.wp Γ vibesat_sbva_vig3_build_body a m Q X := by
  rintro ⟨hp, f0, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_eq ▸ hm_raw; clear hm_raw
  have hw2L : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmx := hb.max_vars_lt; have hcv := hb.cur_vars_le
  obtain ⟨hHdr, _, _, _, _⟩ := vig3Rest_parts hm
  have hret0 : Q (0#32, ()) m := hQ 0#32 vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  have hId : ∀ w2 w2', (vs.set .work_stk2 w2).set .work_stk2 w2' = vs.set .work_stk2 w2' :=
    fun _ _ => by cases vs; rfl
  have hof : ∀ {vs0 : ArrVals} {w2' mc'},
      (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs0.set .work_stk2 w2') ⋆ R) mc' →
      (array (t := i32) h.work_stk2 w2' ⋆ Vig3Rest hp h vs0 R) mc' := fun {vs0 _ _} hm' => by
    cases vs0; rw [vig3BuildMem_eq] at hm'; exact hm'
  have c1 : ∀ {sl v0 n1 w2 mc} {a : Tup (Arg Val) [i64, i32, i32, i32]}
      {k : Tup Val [i32] → Expr Val Cont [i32]}, vals a = (hp, sl, v0, n1, ()) →
      w2.length = vs.work_stk2.length → (array (t := i32) h.work_stk2 w2 ⋆ Vig3Rest hp h vs R) mc →
      (∀ n1' w2' mc', w2'.length = vs.work_stk2.length →
        (array (t := i32) h.work_stk2 w2' ⋆ Vig3Rest hp h vs R) mc' →
        wp Γ Q X (k (n1', ())) mc') → wp Γ Q X (.call "vibesat_sbva_vig3_hop1_lit" a k) mc :=
    fun ha hw2 hmc hk => head_wp_call ha <| hHop1 _ _ _ X ⟨h, vs.set .work_stk2 _, R, hb,
      arrLensOk_set hlen .work_stk2 _ (hw2.trans hw2L), vig3BuildMem_to_arrSet hmc,
      fun n1' w2' mc' hw2' hmc' => hk n1' w2' mc' (hw2'.trans hw2) (hof (hId _ _ ▸ hmc'))⟩
  have c2 : ∀ {l1 v0 v1 w1 w2 mc} {a : Tup (Arg Val) [i64, i32, i32, i32, i32]}
      {k : Tup Val [] → Expr Val Cont [i32]}, vals a = (hp, l1, v0, v1, w1, ()) →
      w2.length = vs.work_stk2.length → (array (t := i32) h.work_stk2 w2 ⋆ Vig3Rest hp h vs R) mc →
      (∀ w2' mc', w2'.length = vs.work_stk2.length →
        (array (t := i32) h.work_stk2 w2' ⋆ Vig3Rest hp h vs R) mc' → wp Γ Q X (k ()) mc') →
      wp Γ Q X (.call "vibesat_sbva_vig3_hop2_lit" a k) mc :=
    fun ha hw2 hmc hk => head_wp_call ha <| hHop2 _ _ _ X ⟨h, vs.set .work_stk2 _, R, hb,
      arrLensOk_set hlen .work_stk2 _ (hw2.trans hw2L), vig3BuildMem_to_arrSet hmc,
      fun w2' mc' hw2' hmc' => hk w2' mc' (hw2'.trans hw2) (hof (hId _ _ ▸ hmc'))⟩
  show wp Γ Q X (@vibesat_sbva_vig3_build_body Val Cont (hp, f0, ())) m
  dsimp only [vibesat_sbva_vig3_build_body]
  refine vgLdH h.slice_cur_vars hHdr <| jEq rfl rfl (fun _ => vR hret0) fun _ =>
    vgLdH h.slice_max_vars hHdr <| jUgt (fun _ => vR hret0) fun _ =>
    vZ <| vShl1 <| jUge (fun _ => vR hret0) fun _ => vgLdH h.slice_work_stk2 hHdr <|
    wp_while_state1 (t := i64) (fun x : BitVec 64 => x) (fun vi => h.cur_vars.toNat - vi.toNat)
      (fun vi m1 => vi.toNat ≤ h.cur_vars.toNat ∧ Vig3Inv hp h vs R m1)
      (fun _ hJv => vJ (hJv 0#64 m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩)) ?_
  rintro _ vi m1 ⟨hviLe, w2a, hw2a, hm1⟩ hRec; rw [Blocks.get_here]; dsimp only
  refine jUlt (fun hviLt => ?_) fun _ => ?_
  · have hviS := vg_step64 hviLt
    have hvi_w2 : vi.toNat < w2a.length := (hw2a.trans hw2L).symm ▸
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hviLt hcv) (Nat.le_mul_of_pos_left _ (by decide))
    exact vgStW2 hm1 rfl hvi_w2 fun w2b m2 hw2b hm2 =>
      vA <| vJ (hRec (vi + 1#64) m2 hviS.2 ⟨hviS.1, w2b, hw2b.trans hw2a, hm2⟩)
  · refine vShr <| c1 rfl hw2a hm1 fun _ w2_1 m2 hw2_1 hm2 => head_wp_xor rfl rfl <|
      c1 rfl hw2_1 hm2 fun _ w2_2 m3 hw2_2 hm3 =>
      wp_join_state1 (t := i32) (fun x : BitVec 32 => x) (fun n1c m' => m3 = m' ∧ n1c.toNat ≤ 16)
        (fun _ _ _ ⟨rfl, _⟩ => by
          rw [Blocks.get_here]; dsimp only
          refine wp_join_state1 (t := i32) (fun x : BitVec 32 => x)
            (fun n1d m' => m3 = m' ∧ n1d.toNat ≤ h.cur_vars.toNat) ?_
            (fun _ hJ2 => vZ <| jUgt (fun _ => vT <| vJ (hJ2 (h.cur_vars.setWidth 32) m3
              ⟨rfl, by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _⟩))
              (fun hle => vJ (hJ2 _ m3 ⟨rfl, vg_z64 _ ▸ hle⟩)))
          rintro _ n1d _ ⟨rfl, hn1d⟩; rw [Blocks.get_here]; dsimp only
          refine wp_while_state1 (t := i32) (fun x : BitVec 32 => x)
            (fun hi => n1d.toNat - hi.toNat)
            (fun hi m4 => hi.toNat ≤ n1d.toNat ∧ Vig3Inv hp h vs R m4)
            (fun _ hJh => vJ (hJh 0#32 m3 ⟨Nat.zero_le _, w2_2, hw2_2, hm3⟩)) ?_
          rintro _ hi m4 ⟨hhiLe, w2_3, hw2_3, hm4⟩ hRec2; rw [Blocks.get_here]; dsimp only
          refine jUlt (fun hhiLt => ?_)
            (fun _ => vR (hQ n1d w2_3 m4 hw2_3 (vig3BuildMem_to_arrSet hm4)))
          have hhiS := vg_step32 hhiLt
          have hcvhi := vg_cv_add_lt hcv hmx (Nat.lt_of_lt_of_le hhiLt hn1d)
          refine vZ <| vA <| vgLd32 ⟨_, hm4⟩ hcvhi.1 ((hw2_3.trans hw2L).symm ▸ hcvhi.2) <|
            wp_join0 (Vig3Inv hp h vs R) (fun _ m5 hi5 => by
                rw [Blocks.get_here]; exact vA <| vJ (hRec2 (hi + 1#32) m5 hhiS.2 ⟨hhiS.1, hi5⟩))
              fun _ hJc => vZ <| jUlt (fun hv1Lt => ?_) (fun _ => vJ (hJc m4 ⟨w2_3, hw2_3, hm4⟩))
          rw [vg_z64] at hv1Lt
          exact vZ <| vgLd32 ⟨_, hm4⟩ (vg_z64 _) (vg_u_lt_w2 hcv (hw2_3.trans hw2L) hv1Lt) <|
            vShr <| jPass (fun _ => rfl) (fun _ => hJc) fun _ hJd => jUgt (fun _ =>
              head_wp_shl_imm rfl rfl <| c2 rfl hw2_3 hm4 fun w2_4 m5 hw2_4 hm5 => vA <|
              c2 rfl hw2_4 hm5 fun w2_5 m6 hw2_5 hm6 => vJ (hJd () m6 ⟨w2_5, hw2_5, hm6⟩))
              (fun _ => vJ (hJd () m4 ⟨w2_3, hw2_3, hm4⟩)))
        (fun _ hJ1 => jUgt (fun _ => vJ (hJ1 16#32 m3 ⟨rfl, by decide⟩))
          (fun hle => vJ (hJ1 _ m3 ⟨rfl, hle⟩)))
/-! ## 3. `vibesat_sbva_vig3_eval` WP Proof -/
public theorem vibesat_sbva_vig3_eval_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3EvalSpec a m Q X → Func.wp Γ vibesat_sbva_vig3_eval_body a m Q X := by
  rintro ⟨hp, cand, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hwvL : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have harL : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwsL : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hw2L : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmx := hb.max_vars_lt; have hcv := hb.cur_vars_le; have hal := hb.arena_len_le
  have hwl := hb.wlen_le
  obtain ⟨hHdr, hWv, hAr, hWs, hW2⟩ := vg_sep5 (F := R) (by
    dsimp only [sbvaVig3EvalArrs] at hm_raw
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm_raw
    simpa only [sep_assoc] using hm_raw)
  clear hm_raw hb hlen; show wp Γ Q X (@vibesat_sbva_vig3_eval_body Val Cont (hp, cand, ())) m
  dsimp only [vibesat_sbva_vig3_eval_body]
  refine vgLdH h.slice_cur_vars hHdr <| jEq rfl rfl (fun _ => vR (hQ _)) fun _ =>
    vgLdH h.slice_max_vars hHdr <| jUgt (fun _ => vR (hQ _)) fun _ =>
    vZ <| vShl1 <| jUge (fun _ => vR (hQ _)) fun hcand_lt => ?_
  have hc2 := vg_lit_shl hcv hmx hwvL hcand_lt
  have hvc_lt : (cand >>> (1 : Nat)).toNat < 2 * h.max_vars.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hc2.1)
      (Nat.le_trans hcv (Nat.le_mul_of_pos_left _ (by decide)))
  refine vgLdH h.slice_watch_vec hHdr <| vgLdH h.slice_watch_stk hHdr <| vgLdH h.slice_arena hHdr <|
    vgLdH h.slice_work_stk2 hHdr <| vgLdH h.slice_arena_len hHdr <| vgLdH h.slice_wlen hHdr <|
    vShr <| vZ <| vgLd32 hW2 (vg_z64 _) (hw2L.symm ▸ hvc_lt) <|
    wp_join_state1 (t := i32) (fun x : BitVec 32 => x) (fun _ m' => m = m') ?_
      (fun _ hA => jUgt (fun _ => vJ (hA _ m rfl))
        (fun _ => head_wp_shl_imm rfl rfl <| vJ (hA _ m rfl)))
  rintro _ acc0 _ rfl; rw [Blocks.get_here]; dsimp only
  refine vZ <| vShl1 <| vgLd32 hWv hc2.2.1 hc2.2.2.1 <| vZ <| vZ <| vShl1 <| vA <|
    vgLd32 hWv hc2.2.2.2.1 hc2.2.2.2.2 <| vZ <|
    wp_join_state1 (t := i32) (fun x : BitVec 32 => x) (fun _ m' => m = m')
      (fun _ accF _ h => h ▸ by rw [Blocks.get_here]; exact vR (hQ accF)) fun _ hJ2 =>
    jUle (fun hoffLe => head_wp_sub rfl rfl <| jUle (fun hwszLe => vgClamp fun _ lim hlimW _ => by
      rw [Blocks.get_here]; dsimp only
      refine wp_while_state_pure (α := BitVec 32 × BitVec 64) (fun s => (s.1, s.2, ()))
        (fun s => lim.toNat - s.2.toNat) (fun s => s.2.toNat ≤ lim.toNat)
        (fun _ hJw => vJ (hJw (acc0, 0#64) (Nat.zero_le _))) ?_
      rintro _ ⟨accL, wi⟩ hwiLe hRec; rw [Blocks.get_here]; dsimp only
      refine jUlt (fun hwiLt => ?_) (fun _ => vJ (hJ2 accL m rfl))
      have hwiO := vg_off_wi hwl hoffLe hwszLe hlimW hwiLt; have hwiS := vg_step64 hwiLt
      refine vA <| vgLd32 hWs hwiO.1 (hwsL.symm ▸ hwiO.2) <|
        wp_join_group (fun _ m' => m' = m) (fun _ ⟨accN, ()⟩ _ h => by
          subst h; rw [Blocks.get_here]; dsimp only
          exact vA <| vJ (hRec (accN, wi + 1#64) hwiS.2 hwiS.1))
          fun _ hJ4 => vAn <| jNe rfl rfl (fun _ => ?_) fun _ => ?_
      · refine vAn <| vShr <| jPass (fun ⟨_, ()⟩ => rfl) hJ4 fun _ hJ5 =>
          vZ <| jUlt (fun huLt => ?_) (fun _ => vJ (hJ5 (accL, ()) m rfl))
        rw [vg_z64] at huLt
        exact jNe rfl rfl (fun _ => vZ <| vgLd32 hW2 (vg_z64 _) (vg_u_lt_w2 hcv hw2L huLt) <|
          vgSat fun _ v => by rw [Blocks.get_here]; exact vJ (hJ5 (v, ()) m rfl))
          (fun _ => vJ (hJ5 (accL, ()) m rfl))
      · refine jPass (fun ⟨_, ()⟩ => rfl) hJ4 fun _ hJ7 =>
          vZ <| vA <| jUle (fun hw03 => ?_) (fun _ => vJ (hJ7 (accL, ()) m rfl))
        have har02 := vg_ar_02 (harL.symm ▸ hal) hw03
        refine vZ <| vgLd32 hAr (vg_z64 _) har02.1 <| vZ <| vA <|
          vgLd32 hAr (vg_w0_addk _ (k := 2) (by decide)) har02.2 <|
          jPass (fun ⟨_, ()⟩ => rfl) hJ7 fun _ hJ8 => let sk := vJ (hJ8 (accL, ()) m rfl)
            head_wp_or rfl rfl <| vAn <| jEq rfl rfl (fun _ => jUge (fun _ => jUle (fun hcszHi =>
              vZ <| vA <| vZ <| vA <| jUle (fun hw0Csz => ?_) (fun _ => sk)) (fun _ => sk))
              (fun _ => sk)) (fun _ => sk)
        refine wp_while_state_pure (α := BitVec 32 × BitVec 32) (fun s => (s.1, s.2, ()))
          (fun s => 8 - s.2.toNat) (fun _ => True) (fun _ hJi => vJ (hJi (accL, 0#32) trivial)) ?_
        rintro _ ⟨acc2, j⟩ _ hRec2; rw [Blocks.get_here]; dsimp only
        refine jUlt (fun hjLt => ?_) (fun _ => vJ (hJ8 (acc2, ()) m rfl))
        have hjAr := vg_ar_j_lt hal hw0Csz hjLt; have hjS := vg_step32_c hjLt hcszHi
        refine vZ <| vA <| vZ <| vA <| vgLd32 hAr rfl (harL.symm ▸ hjAr) <| vShr <|
          wp_join_state_pure (α := BitVec 32) (fun x => (x, ())) (fun _ => True)
            (fun _ a9 _ => by
              rw [Blocks.get_here]; exact vA <| vJ (hRec2 (a9, j + 1#32) hjS trivial))
            fun _ hJ9 => vZ <| jUlt (fun huLt2 => ?_) (fun _ => vJ (hJ9 acc2 trivial))
        rw [vg_z64] at huLt2
        exact jNe rfl rfl (fun _ => vZ <| vgLd32 hW2 (vg_z64 _) (vg_u_lt_w2 hcv hw2L huLt2) <|
          vgSat fun _ v => by rw [Blocks.get_here]; exact vJ (hJ9 v trivial))
          (fun _ => vJ (hJ9 acc2 trivial)))
      (fun _ => vJ (hJ2 acc0 m rfl))) (fun _ => vJ (hJ2 acc0 m rfl))
/-! ## 4. `vibesat_sbva_scan_candidates` WP Proof -/
private def scanTieArrs : List ArrayFieldTag := [.repr, .wsort, .work_stk1, .scratch_buf]
private def ScanTieMem (hp : BitVec 64) (h : FullHdr) (deg cnt cntd scr : List (BitVec 32)) :
    Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.repr deg ⋆ array (t := i32) h.wsort cnt ⋆
    array (t := i32) h.work_stk1 cntd ⋆ array (t := i32) h.scratch_buf scr
private theorem scanTie_eq {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) =
      (ScanTieMem hp h vs.repr vs.wsort vs.work_stk1 vs.scratch_buf ⋆
        (ArrSet h (factorScanArrs.filter (· ∉ scanTieArrs)) vs ⋆ R)) := by
  dsimp only [ScanTieMem]
  rw [ArrSet.carve scanTieArrs (by decide) (by decide : factorScanArrs.Nodup) (by decide),
    show ArrSet h scanTieArrs vs = ArrSet h [.repr, .wsort, .work_stk1, .scratch_buf] vs from rfl]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
private theorem scanTie_merge {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {deg cnt' cntd' scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ScanTieMem hp h deg cnt' cntd' scr ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ scanTieArrs)) vs ⋆ R)) m)
    (hd : deg = vs.repr) (hs : scr = vs.scratch_buf) :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs ((vs.set .wsort cnt').set .work_stk1 cntd') ⋆ R) m := by
  subst hd hs; rw [scanTie_eq, ArrSet.set_of_not_mem (a := .work_stk1) (by decide) cntd',
    ArrSet.set_of_not_mem (a := .wsort) (by decide) cnt']; simp only [arrset_simp]; exact hm
private theorem scan_carve_sub {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {sub : List ArrayFieldTag} {R : Mem 64 → Prop} {m : Mem 64} (hsub : sub ⊆ factorScanArrs)
    (hnd : sub.Nodup) (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h (factorScanArrs.filter (· ∉ sub)) vs ⋆ R)) m := by
  rw [ArrSet.carve sub hsub (by decide) hnd] at hm; simpa only [sep_assoc] using hm
private theorem scan_merge_build {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs (vs.set .work_stk2 w2') ⋆ R) m := by
  rw [ArrSet.carve sbvaVig3BuildArrs (by decide) (by decide) (by decide),
    ArrSet.set_of_not_mem (as := factorScanArrs.filter (· ∉ sbvaVig3BuildArrs))
      (a := .work_stk2) (by decide) w2']; simpa only [sep_assoc] using hm
private theorem ws1_elem_ok {xs : List (BitVec 32)} {n i lim1 lim2 : Nat}
    (hall : ∀ k < n, (xs[k]?.getD 0#32).toNat ≤ lim1 ∧ (xs[k]?.getD 0#32).toNat < lim2)
    (hi : i < n) (hlt : i < xs.length) : (xs[i]'hlt).toNat ≤ lim1 ∧ (xs[i]'hlt).toNat < lim2 := by
  have h := hall i hi; rwa [List.getElem?_eq_getElem hlt, Option.getD_some] at h
private theorem scanTie_rot_wsort {hp : BitVec 64} {h : FullHdr}
    {deg cnt cntd scr : List (BitVec 32)} {F : Mem 64 → Prop} :
    (ScanTieMem hp h deg cnt cntd scr ⋆ F) = (array (t := i32) h.wsort cnt ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.repr deg ⋆ array (t := i32) h.work_stk1 cntd ⋆
        array (t := i32) h.scratch_buf scr ⋆ F)) := by
  dsimp only [ScanTieMem]; simpa only [sep_assoc] using congrArg
    (fun Z => Z ⋆ array (t := i32) h.work_stk1 cntd ⋆ array (t := i32) h.scratch_buf scr ⋆ F)
    (sep_comm (Eq (h.At hp) ⋆ array (t := i32) h.repr deg) (array (t := i32) h.wsort cnt))
private theorem scanTie_rot_wk1 {hp : BitVec 64} {h : FullHdr} {deg cnt cntd scr : List (BitVec 32)}
    {F : Mem 64 → Prop} :
    (array (t := i32) h.wsort cnt ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.repr deg ⋆
      array (t := i32) h.work_stk1 cntd ⋆ array (t := i32) h.scratch_buf scr ⋆ F)) =
    (array (t := i32) h.work_stk1 cntd ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.repr deg ⋆
      array (t := i32) h.wsort cnt ⋆ array (t := i32) h.scratch_buf scr ⋆ F)) := by
  have h1 : array (t := i32) h.wsort cnt ⋆
      ((Eq (h.At hp) ⋆ array (t := i32) h.repr deg) ⋆ array (t := i32) h.work_stk1 cntd) =
      array (t := i32) h.work_stk1 cntd ⋆
        ((Eq (h.At hp) ⋆ array (t := i32) h.repr deg) ⋆ array (t := i32) h.wsort cnt) := by
    rw [sep_comm (Eq (h.At hp) ⋆ array (t := i32) h.repr deg), ← sep_assoc,
      sep_comm (array (t := i32) h.wsort cnt), sep_assoc, sep_comm (array (t := i32) h.wsort cnt)]
  simpa only [sep_assoc] using congrArg (· ⋆ array (t := i32) h.scratch_buf scr ⋆ F) h1
public theorem vibesat_sbva_scan_candidates_wp (Γ : Env)
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hBuild : Γ.Has "vibesat_sbva_vig3_build" sbvaVig3BuildSpec)
    (hEval : Γ.Has "vibesat_sbva_vig3_eval" sbvaVig3EvalSpec) :
    ∀ a m Q X, factorScanCandidatesSpec a m Q X →
      Func.wp Γ vibesat_sbva_scan_candidates_body a m Q X := by
  rintro ⟨hp, row_off, cur_qn, init_lits, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hb, hlen, har_inv, hfw, hcl0, hdm, hlm_ok, hrow_le, hrow_ok, hm, hQ⟩
  show wp Γ Q X (@vibesat_sbva_scan_candidates_body Val Cont (hp, row_off, cur_qn, init_lits, ())) m
  dsimp only [vibesat_sbva_scan_candidates_body]
  refine head_wp_call rfl <| hScan (hp, row_off, cur_qn, init_lits, ()) m _ X
    ⟨F_cur, h, vs, R, hb, hlen, har_inv, hfw, hcl0, hdm, hlm_ok, hrow_le, hrow_ok, hm, ?_⟩
  intro ncntd ar1 ws1 ws1_1 ws2_1 ant1 m1 h1 vs1 hlen1 har_rel hnc_le hws1_ok hm1
  have hb1 : FactorHdrBounds h1 := ⟨{ hb.toDenseHdrBounds with }, hb.scratch_cap_lt⟩
  have hret1 := hQ ncntd ar1 ws1 ws1_1 ws2_1 ant1 m1 hlen1 har_rel hnc_le hws1_ok hm1
  have hp1 : vs1.repr = vs.repr ∧ vs1.wsort = ws1 ∧ vs1.work_stk1 = ws1_1 ∧
      vs1.scratch_buf = vs.scratch_buf := by cases vs; exact ⟨rfl, rfl, rfl, rfl⟩
  have hdeg1L : vs.repr.length = 2 * h1.max_vars.toNat := hp1.1 ▸ hlen1 .repr (by decide)
  have hcnt1L : ws1.length = 2 * h1.max_vars.toNat := hp1.2.1 ▸ hlen1 .wsort (by decide)
  have hcntd1L : ws1_1.length = 2 * h1.max_vars.toNat := hp1.2.2.1 ▸ hlen1 .work_stk1 (by decide)
  have hscr1L : vs.scratch_buf.length = h1.scratch_cap.toNat :=
    hp1.2.2.2 ▸ hlen1 .scratch_buf (by decide)
  have hcv := hb1.cur_vars_le
  have hws1_lt : ∀ i < ncntd.toNat, (ws1_1[i]?.getD 0#32).toNat ≤ init_lits.toNat ∧
      (ws1_1[i]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat := fun i hi => by
    simpa [h1, FullHdr.set_ant_sz] using hws1_ok i hi
  obtain ⟨hHdr1, _, hCnt1, hCntd1, hScr1⟩ := vg_sep5 (F :=
      ArrSet h1 (factorScanArrs.filter (· ∉ scanTieArrs)) vs1 ⋆ R) (by
    have h0 := scanTie_eq ▸ hm1; dsimp only [ScanTieMem] at h0
    rwa [hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2] at h0)
  clear hb hlen har_inv hfw hcl0 hdm hlm_ok hrow_le hrow_ok hm
  refine jUle (fun _ => vR hret1) fun hnc_gt1 => vgLdH h1.slice_scratch_cap hHdr1 <|
    jEq rfl rfl (fun _ => vR hret1) fun hsc_ne0 => vgLdH h1.slice_cur_vars hHdr1 <|
    jEq rfl rfl (fun _ => vR hret1) fun _ => vgLdH h1.slice_wsort hHdr1 <|
    vgLdH h1.slice_work_stk1 hHdr1 <| vgLdH h1.slice_repr hHdr1 <|
    vgLdH h1.slice_scratch_buf hHdr1 <|
    wp_while_state_pure (α := BitVec 32 × BitVec 32 × BitVec 32) (fun s => (s.1, s.2.1, s.2.2, ()))
      (fun s => ncntd.toNat - s.2.2.toNat) (fun s => s.2.2.toNat ≤ ncntd.toNat)
      (fun _ hJ1 => vJ (hJ1 (0#32, 0#32, 0#32) (Nat.zero_le _))) ?_
  rintro _ ⟨bc, ti, ci⟩ hciLe hRec1; rw [Blocks.get_here]; dsimp only
  refine jUlt (fun hciLt => ?_) fun _ => ?_
  · have hciS := vg_step32 hciLt
    have hci_cd : ci.toNat < ws1_1.length := hcntd1L.symm ▸ Nat.lt_of_lt_of_le hciLt hnc_le
    refine vZ <| vgLd32 hCntd1 (vg_z64 _) hci_cd <| vZ <| vgLd32 hCnt1 (vg_z64 _) (hcnt1L.symm ▸
      Nat.lt_of_lt_of_le (ws1_elem_ok hws1_lt hciLt hci_cd).2 (Nat.mul_le_mul_left 2 hcv)) <|
      wp_join_state_pure (α := BitVec 32 × BitVec 32) (fun s => (s.1, s.2, ())) (fun _ => True)
        (fun _ s _ => by
          rw [Blocks.get_here]; exact vA <| vJ (hRec1 (s.1, s.2, ci + 1#32) hciS.2 hciS.1))
        fun _ hJm => jUgt (fun _ => vJ (hJm (_, 1#32) trivial)) fun _ =>
          wp_join_state_pure (α := BitVec 32) (fun x => (x, ())) (fun _ => True)
            (fun _ t _ => by rw [Blocks.get_here]; exact vJ (hJm (bc, t) trivial)) fun _ hJn =>
          jEq rfl rfl (fun _ => jUge (fun _ => vA <| vJ (hJn _ trivial))
            (fun _ => vJ (hJn ti trivial))) (fun _ => vJ (hJn ti trivial))
  · refine jUlt (fun _ => vR hret1) fun _ => jUle (fun _ => vR hret1) fun _ => ?_
    have hscr0 : 0 < vs.scratch_buf.length :=
      hscr1L.symm ▸ Nat.pos_of_ne_zero fun hz => hsc_ne0 (BitVec.eq_of_toNat_eq hz)
    refine head_wp_sext rfl (by decide) <| vgLd32 hScr1 rfl hscr0 <| vZ <|
      vgLdH h1.slice_cur_vars hHdr1 <| vShl1 <| jUge (fun _ => vR hret1) fun _ =>
      head_wp_call rfl <| hBuild (hp, _, ()) m1 _ X ⟨h1, vs1, _, hb1, arrLensOk_subset (by decide)
        hlen1, scan_carve_sub (by decide) (by decide) hm1, ?_⟩
    intro _ w2_2 m2 hw2_2 hm2_b; have hm2_raw := scan_merge_build hm2_b; clear hm1 hm2_b
    have hvs_eq : vs1.set .work_stk2 w2_2 = (((vs.set .arena ar1).set .wsort ws1).set
        .work_stk1 ws1_1).set .work_stk2 w2_2 := by cases vs; rfl
    have hlen2 := arrLensOk_set hlen1 .work_stk2 w2_2 (hw2_2.trans (hlen1 .work_stk2 (by decide)))
    have hret2 := hQ ncntd ar1 ws1 ws1_1 w2_2 ant1 m2 (hvs_eq ▸ hlen2) har_rel hnc_le hws1_ok
      (hvs_eq ▸ hm2_raw)
    have hm2_tie : (ScanTieMem hp h1 vs.repr ws1 ws1_1 vs.scratch_buf ⋆
        (ArrSet h1 (factorScanArrs.filter (· ∉ scanTieArrs)) (vs1.set .work_stk2 w2_2) ⋆ R))
        m2 := by
      have h0 := scanTie_eq ▸ hm2_raw
      have hp2 : (vs1.set .work_stk2 w2_2).repr = vs.repr ∧ (vs1.set .work_stk2 w2_2).wsort = ws1 ∧
        (vs1.set .work_stk2 w2_2).work_stk1 = ws1_1 ∧
        (vs1.set .work_stk2 w2_2).scratch_buf = vs.scratch_buf := by
        cases vs; exact ⟨rfl, rfl, rfl, rfl⟩
      rwa [hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2] at h0
    obtain ⟨_, hDeg2, hCnt2, hCntd2, _⟩ :=
      vg_sep5 (by dsimp only [ScanTieMem] at hm2_tie; exact hm2_tie)
    let BlOk (b : BitVec 32) : Prop :=
      b = 0xFFFFFFFF#32 ∨ (b.toNat ≤ init_lits.toNat ∧ b.toNat < 2 * h1.cur_vars.toNat)
    refine wp_while_state_pure (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) (fun s => ncntd.toNat - s.1.toNat)
      (fun s => s.1.toNat ≤ ncntd.toNat ∧ BlOk s.2.1)
      (fun _ hJ2 => vJ (hJ2 (0#32, 0xFFFFFFFF#32, 0#32, 0#32) ⟨Nat.zero_le _, Or.inl rfl⟩)) ?_
    rintro _ ⟨ci2, bl, bv, bd⟩ ⟨hci2Le, hblInv⟩ hRec2; rw [Blocks.get_here]; dsimp only
    refine jUlt (fun hci2Lt => ?_) fun _ => ?_
    · have hci2S := vg_step32 hci2Lt
      have hci2_cd : ci2.toNat < ws1_1.length := hcntd1L.symm ▸ Nat.lt_of_lt_of_le hci2Lt hnc_le
      have hcl2 := ws1_elem_ok hws1_lt hci2Lt hci2_cd
      refine vZ <| vgLd32 hCntd2 (vg_z64 _) hci2_cd <|
        wp_join_state_pure (α := BitVec 32 × BitVec 32 × BitVec 32)
          (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => BlOk s.1) (fun _ s hbl' => by
            rw [Blocks.get_here]; dsimp only
            exact vA <| vJ (hRec2 (ci2 + 1#32, s.1, s.2.1, s.2.2) hci2S.2 ⟨hci2S.1, hbl'⟩))
          fun _ hJe => vZ <| vgLd32 hCnt2 (vg_z64 _)
            (hcnt1L.symm ▸ Nat.lt_of_lt_of_le hcl2.2 (Nat.mul_le_mul_left 2 hcv)) <|
            jEq rfl rfl (fun _ => head_wp_call rfl <| hEval (hp, _, ()) m2 _ X
              ⟨h1, vs1.set .work_stk2 w2_2, _, hb1, arrLensOk_subset (by decide) hlen2,
                scan_carve_sub (by decide) (by decide) hm2_raw, fun _ => vZ <| vgLd32 hDeg2
                (vg_z64 _) (hdeg1L.symm ▸ Nat.lt_of_lt_of_le hcl2.2 (Nat.mul_le_mul_left 2 hcv)) <|
                wp_join_state_pure (α := BitVec 32 × BitVec 32 × BitVec 32)
                  (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => BlOk s.1)
                  (fun _ s hbl'' => by rw [Blocks.get_here]; exact vJ (hJe s hbl''))
                  fun _ hJt => let kp := vJ (hJt (bl, bv, bd) hblInv)
                    jEq rfl rfl (fun _ => vJ (hJt (_, _, _) (Or.inr hcl2))) fun _ =>
                    jUgt (fun _ => vJ (hJt (_, _, _) (Or.inr hcl2))) fun _ =>
                    jEq rfl rfl (fun _ => jUgt (fun _ => vJ (hJt (_, _, _) (Or.inr hcl2)))
                      (fun _ => kp)) (fun _ => kp)⟩) (fun _ => vJ (hJe (bl, bv, bd) hblInv))
    · refine jEq rfl rfl (fun _ => vR hret2) fun hblNe => ?_
      have hbl_ok := hblInv.resolve_left hblNe
      let F3 := Eq (h1.At hp) ⋆ array (t := i32) h1.repr vs.repr ⋆
        array (t := i32) h1.work_stk1 ws1_1 ⋆ array (t := i32) h1.scratch_buf vs.scratch_buf ⋆
        (ArrSet h1 (factorScanArrs.filter (· ∉ scanTieArrs)) (vs1.set .work_stk2 w2_2) ⋆ R)
      refine wp_while_state (α := BitVec 32 × List (BitVec 32)) (fun s => (s.1, ()))
        (fun s => ncntd.toNat - s.1.toNat) (fun s m3 => s.1.toNat ≤ ncntd.toNat ∧
          s.2.length = ws1.length ∧ (array (t := i32) h1.wsort s.2 ⋆ F3) m3)
        (fun _ hJ3 => vJ (hJ3 (0#32, ws1) m2 ⟨Nat.zero_le _, rfl, scanTie_rot_wsort ▸ hm2_tie⟩)) ?_
      rintro _ ⟨ci3, cnt3⟩ m3 ⟨hci3Le, hcnt3L, hm3⟩ hRec3; rw [Blocks.get_here]; dsimp only
      refine jUlt (fun hci3Lt => ?_) fun _ => ?_
      · have hci3S := vg_step32 hci3Lt
        have hci3_cd : ci3.toNat < ws1_1.length := hcntd1L.symm ▸ Nat.lt_of_lt_of_le hci3Lt hnc_le
        have hcl3_c : (ws1_1[ci3.toNat]'hci3_cd).toNat < cnt3.length :=
          (hcnt3L.trans hcnt1L).symm ▸
            Nat.lt_of_lt_of_le (ws1_elem_ok hws1_lt hci3Lt hci3_cd).2 (Nat.mul_le_mul_left 2 hcv)
        exact vZ <| vgLd32 ⟨_, scanTie_rot_wk1 ▸ hm3⟩ (vg_z64 _) hci3_cd <| vZ <|
          head_wp_mul rfl rfl <| vA <| head_wp_store rfl (vg_addr4 (vg_z64 _))
            (store_array (t := i32) 0#32 (by decide) hcl3_c hm3) fun m4 hm4 =>
          vA <| vJ (hRec3 (ci3 + 1#32, _) m4 hci3S.2
            ⟨hci3S.1, (List.length_set ..).trans hcnt3L, hm4⟩)
      · have h0_cd : 0 < ws1_1.length := hcntd1L.symm ▸
          Nat.lt_of_lt_of_le (Nat.lt_trans (by decide : 0 < 1) hnc_gt1) hnc_le
        refine vZ <| head_wp_mul rfl rfl <| vA <| head_wp_store rfl (vg_addr4 (vg_z64 _))
          (store_array (t := i32) bc (by decide) ((hcnt3L.trans hcnt1L).symm ▸
            Nat.lt_of_lt_of_le hbl_ok.2 (Nat.mul_le_mul_left 2 hcv)) hm3) fun m4 hm4 =>
          head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| vA <|
            head_wp_store rfl (vg_addr4 rfl)
              (store_array (t := i32) bl (by decide) h0_cd (scanTie_rot_wk1 ▸ hm4))
              fun mf hmf => vR ?_
        have hvs_fin : ((vs1.set .work_stk2 w2_2).set .wsort (cnt3.set bl.toNat bc)).set .work_stk1
            (ws1_1.set 0 bl) = (((vs.set .arena ar1).set .wsort (cnt3.set bl.toNat bc)).set
              .work_stk1 (ws1_1.set 0 bl)).set .work_stk2 w2_2 := by cases vs; rfl
        exact hQ 1#32 ar1 (cnt3.set bl.toNat bc) (ws1_1.set 0 bl) w2_2 ant1 mf
          (hvs_fin ▸ arrLensOk_set (arrLensOk_set hlen2 .wsort _
            (((List.length_set ..).trans hcnt3L).trans hcnt1L)) .work_stk1 _
            ((List.length_set ..).trans hcntd1L)) har_rel
          (Nat.le_trans (Nat.le_of_lt hnc_gt1) hnc_le) (fun i hi => by
            have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
            rw [List.getElem?_eq_getElem ((List.length_set ..).symm ▸ h0_cd), Option.getD_some,
              List.getElem_set_self]; exact hbl_ok)
          (hvs_fin ▸ scanTie_merge (scanTie_rot_wsort.symm ▸ (scanTie_rot_wk1.symm ▸ hmf))
            (by cases vs; rfl) (by cases vs; rfl))

end LeanQbe.T.Examples.Vibesat.Sbva.Proofs
