/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.WPLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# WP Soundness Proofs for `u64` / `i64` Rational Path (`GrindCheckers.Field.Proofs.I64Proofs`)

Proves `frat_u64_gcd_wp`, `frat_i64_add_wp`, `frat_i64_mul_wp`, and `frat_i64_pow_wp` with
`framecalc.check true` (`<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

private theorem wp_step_cmp_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (o : CmpOp) {a b : Arg Val i64} {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (o.evalBits a.val b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.cmp o i64 Ty.bool) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, liftCmp, i64, Ty.hasFloat]; simpa using hk

private theorem wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.mul i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]; simpa using hk

private theorem wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.add i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]; simpa using hk

private theorem wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.sub i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]; simpa using hk

private theorem wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.and i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]; exact hk

private theorem wp_step_xor_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ^^^ b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.xor i64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp, lift2, i64, Ty.hasFloat]; exact hk

private theorem wp_step_udiv64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : wp Γ Q X (k (a.val / b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.udiv 64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp]; exact ⟨hb, hk⟩

private theorem wp_step_urem64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : wp Γ Q X (k (a.val.umod b.val, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.urem 64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp]; exact ⟨hb, hk⟩

private theorem wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.signExtend 64 a.val, ())) m) :
    wp Γ Q X (Expr.let_ (op1 (.sext 32 64) a) k) m := by
  rw [wp_let_op1]; dsimp only [OpCode.wp]; exact ⟨by decide, hk⟩

private theorem wp_step_umulw64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (a.val * b.val, BitVec.ofNat 64 (a.val.toNat * b.val.toNat / 2 ^ 64), ())) m) :
    wp Γ Q X (Expr.let_ (op2 (.umulw 64) a b) k) m := by
  rw [wp_let_op2]; dsimp only [OpCode.wp]; exact hk

public theorem frat_u64_gcd_wp (Γ : Env) :
    ∀ xs m Q X, fratU64GcdSpec xs m Q X →
      Func.wp Γ frat_u64_gcd.body xs m Q X := by
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, frat_u64_gcd, frat_u64_gcd_body]
  refine wp_while_record_pure
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p => p.2.toNat)
    (fun p => Nat.gcd p.1.toNat p.2.toNat = Nat.gcd a0.toNat b0.toNat)
    (fun J hJ => hJ (a0, b0) rfl)
    (fun J st hinv ih => ?_)
  dsimp only [Blocks.get]
  refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
  · intro hbnzB
    dsimp only [Arg.val, CmpOp.evalBits] at hbnzB
    have hbnz : st.2 ≠ 0#64 := of_decide_eq_true hbnzB
    refine wp_step_urem64 hbnz ?_; rw [wp_jump]
    have hrem_lt : (st.1.umod st.2).toNat < st.2.toNat := by
      change (st.1 % st.2).toNat < st.2.toNat
      rw [BitVec.toNat_umod]
      exact Nat.mod_lt _ (bv64_toNat_pos_of_ne hbnz)
    have hgcd : Nat.gcd st.2.toNat (st.1.umod st.2).toNat = Nat.gcd a0.toNat b0.toNat := by
      change Nat.gcd st.2.toNat (st.1 % st.2).toNat = _
      rw [BitVec.toNat_umod, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hinv
    exact ih (st.2, st.1.umod st.2) hrem_lt hgcd
  · intro hb0B
    dsimp only [Arg.val, CmpOp.evalBits] at hb0B
    have hb0 : st.2 = 0#64 := Classical.not_not.mp (of_decide_eq_false hb0B)
    rw [wp_ret]
    rw [hb0, BitVec.toNat_zero, Nat.gcd_zero_right] at hinv
    dsimp only [fratU64GcdSpec] at hQ
    rw [← hinv, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hQ
    exact hQ

private theorem u64_gcd_ne_zero_left (a b : BitVec 64) (ha : a ≠ 0#64) :
    BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) ≠ 0#64 := by
  have haPos : 0 < a.toNat := bv64_toNat_pos_of_ne ha
  have hgPos : 0 < Nat.gcd a.toNat b.toNat := Nat.gcd_pos_of_pos_left _ haPos
  have hgLt : Nat.gcd a.toNat b.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_left _ haPos) a.isLt
  intro h
  have h0 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgLt, BitVec.toNat_zero] at h0
  exact Nat.ne_of_gt hgPos h0

private theorem u64_gcd_ne_zero_right (a b : BitVec 64) (hb : b ≠ 0#64) :
    BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) ≠ 0#64 := by
  rw [Nat.gcd_comm]; exact u64_gcd_ne_zero_left b a hb

private theorem umulw_hi_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hhi : BitVec.ofNat 64 (a * b / 2 ^ 64) = 0#64) :
    a * b < 2 ^ 64 := by
  have hprod : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have hq_lt : a * b / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  have hq0 : a * b / 2 ^ 64 = 0 := by
    have := congrArg BitVec.toNat hhi
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, BitVec.toNat_zero] at this
  exact (Nat.div_eq_zero_iff.mp hq0).resolve_left (by decide)

private theorem umulw_hi_eq_zero {x y : BitVec 64}
    (hhi : BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) = 0#64) :
    x.toNat * y.toNat < 2 ^ 64 ∧ (x * y).toNat = x.toNat * y.toNat := by
  have hlt := umulw_hi_lt x.isLt y.isLt hhi
  exact ⟨hlt, by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]⟩

private theorem udiv_gcd_toNat {a g : BitVec 64} {gd : Nat} (hg : g = BitVec.ofNat 64 gd)
    (hgd : gd ≤ a.toNat) (hgPos : 0 < gd) :
    (a / g).toNat = a.toNat / gd ∧ 0 < (a / g).toNat := by
  have hgLt : gd < 2 ^ 64 := Nat.lt_of_le_of_lt hgd a.isLt
  have hgNat : g.toNat = gd := by rw [hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgLt]
  have hdiv : (a / g).toNat = a.toNat / gd := by rw [BitVec.toNat_udiv, hgNat]
  exact ⟨hdiv, hdiv ▸ Nat.div_pos hgd hgPos⟩

private theorem u64_gcd_div_slot {rs rn rd : BitVec 64} {q : Rat}
    (hrs : rs = 0#64 ∨ rs = 1#64) (hrn : rn ≠ 0#64) (hrd : rd ≠ 0#64)
    (hq : q = ratOfSigned (rs == 1#64) rn.toNat rd.toNat) :
    let g := BitVec.ofNat 64 (Nat.gcd rn.toNat rd.toNat)
    I64SlotInv rs (rn / g) (rd / g) q := by
  intro g
  have hrnPos : 0 < rn.toNat := bv64_toNat_pos_of_ne hrn
  have hrdPos : 0 < rd.toNat := bv64_toNat_pos_of_ne hrd
  have hgPos : 0 < Nat.gcd rn.toNat rd.toNat := Nat.gcd_pos_of_pos_left _ hrnPos
  have hgn := udiv_gcd_toNat (a := rn) (g := g) rfl (Nat.gcd_le_left _ hrnPos) hgPos
  have hgd := udiv_gcd_toNat (a := rd) (g := g) rfl (Nat.gcd_le_right _ hrdPos) hgPos
  have hrn'nz : rn / g ≠ 0#64 := bv64_ne_of_toNat_ne (Nat.ne_of_gt hgn.2)
  have hrd'nz : rd / g ≠ 0#64 := bv64_ne_of_toNat_ne (Nat.ne_of_gt hgd.2)
  refine ⟨hrd'nz, hrs.elim Or.inl (fun h => Or.inr ⟨h, hrn'nz⟩), ?_⟩
  rw [hq, hgn.1, hgd.1]
  exact (ratOfSigned_div_gcd (rs == 1#64) hrdPos hgPos
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).symm

private theorem slot_idx_lt_len {sp k off len : Nat}
    (hk1 : 1 ≤ k) (hk : k ≤ sp) (hoff : off < 3) (hspLen : 3 * sp ≤ len) :
    3 * (sp - k) + off < len := by
  have h1 : 3 * (sp - k) + off < 3 * (sp - k) + 3 := Nat.add_lt_add_left hoff _
  have h2 : 3 * (sp - k) + 3 = 3 * (sp - k + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have h3 : sp - k + 1 ≤ sp :=
    Nat.le_trans (Nat.add_le_add_left hk1 (sp - k)) (Nat.le_of_eq (Nat.sub_add_cancel hk))
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.le_trans (Nat.mul_le_mul_left 3 h3) hspLen)

private theorem slot_idx_pop2_lt {sp off len : Nat}
    (hsp2 : 2 ≤ sp) (hoff : off < 3) (hspLen : 3 * sp ≤ len) :
    3 * (sp - 2) + off < len :=
  slot_idx_lt_len (by decide) hsp2 hoff hspLen

private theorem i64StackInv_pop2_replace {xs xs' : List (BitVec 64)} {sp : Nat}
    {b a : Rat} {rest : List Rat} {q' : Rat}
    (hsp : 2 ≤ sp) (hinv : I64StackInv xs sp (b :: a :: rest)) (hlen : xs'.length = xs.length)
    (hpres : ∀ j, j < 3 * (sp - 2) → xs'[j]! = xs[j]!)
    (htop : I64SlotInv xs'[3 * (sp - 2)]! xs'[3 * (sp - 2) + 1]! xs'[3 * (sp - 2) + 2]! q') :
    I64StackInv xs' (sp - 1) (q' :: rest) := by
  have hlen0 := hinv.1
  have hrlen := hinv.2.1
  have hsp1le : 3 * (sp - 1) ≤ xs'.length :=
    hlen ▸ Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.sub_le sp 1)) hlen0
  have hrlen' : (q' :: rest).length = sp - 1 := by
    simp only [List.length_cons] at hrlen ⊢
    exact Nat.eq_sub_of_add_eq hrlen
  refine ⟨hsp1le, hrlen', fun i hi => ?_⟩
  have hsp2eq : sp - 1 - 1 = sp - 2 := Nat.sub_sub sp 1 1
  by_cases heq : i = sp - 2
  · subst heq; rw [hsp2eq, Nat.sub_self]; exact htop
  · have hi_le : i ≤ sp - 2 := by rw [← hsp2eq]; exact Nat.le_sub_one_of_lt hi
    have hlt : i < sp - 2 := Nat.lt_of_le_of_ne hi_le heq
    have h3lt : 3 * i + 3 ≤ 3 * (sp - 2) := by
      have := Nat.mul_le_mul_left 3 (Nat.succ_le_of_lt hlt)
      rwa [Nat.mul_succ] at this
    rw [hpres _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h3lt),
      hpres _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) h3lt),
      hpres _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) h3lt)]
    have h := hinv.2.2 i (Nat.lt_of_lt_of_le hi (Nat.sub_le sp 1))
    have h2le : 2 ≤ sp - 1 - i := by
      have h1 : i + 1 ≤ sp - 2 := Nat.succ_le_of_lt hlt
      have hsp1 : 1 ≤ sp - 1 := Nat.le_sub_of_add_le hsp
      have h2 : i + 2 ≤ sp - 1 := by
        rw [← hsp2eq] at h1
        exact Nat.le_trans (Nat.add_le_add_right h1 1) (Nat.le_of_eq (Nat.sub_add_cancel hsp1))
      exact Nat.le_sub_of_add_le' h2
    have hidx : sp - 1 - 1 - i = sp - 1 - i - 1 := by
      rw [Nat.sub_right_comm]
    have hp : (b :: a :: rest)[sp - 1 - i]! = (q' :: rest)[sp - 1 - 1 - i]! := by
      rw [hidx]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h2le
      rw [hd]; rfl
    rwa [← hp]

private theorem i64_set3_pop2 {xs pk0 pk1 pk2 : List (BitVec 64)} {sp : BitVec 64}
    {b a q' : Rat} {rest : List Rat} {s' n' d' : BitVec 64}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hpk0 : pk0 = xs.set (3 * (sp.toNat - 2)) s')
    (hpk1 : pk1 = pk0.set (3 * (sp.toNat - 2) + 1) n')
    (hpk2 : pk2 = pk1.set (3 * (sp.toNat - 2) + 2) d')
    (hslot : I64SlotInv s' n' d' q') :
    I64StackInv pk2 (sp.toNat - 1) (q' :: rest) := by
  let idx := 3 * (sp.toNat - 2)
  have hxs' : pk2 = ((xs.set idx s').set (idx + 1) n').set (idx + 2) d' := by
    rw [hpk2, hpk1, hpk0]
  rw [hxs']
  have hlen' : (((xs.set idx s').set (idx + 1) n').set (idx + 2) d').length = xs.length := by
    rw [List.length_set, List.length_set, List.length_set]
  have hlt0 : idx < xs.length := slot_idx_pop2_lt (off := 0) hsp2 (by decide) hspLen
  have hlt1 : idx + 1 < xs.length := slot_idx_pop2_lt (off := 1) hsp2 (by decide) hspLen
  have hlt2 : idx + 2 < xs.length := slot_idx_pop2_lt (off := 2) hsp2 (by decide) hspLen
  refine i64StackInv_pop2_replace hsp2 hinv hlen' ?_ ?_
  · intro j hj
    have hjl : j < xs.length := Nat.lt_trans hj hlt0
    have hne0 : idx ≠ j := Nat.ne_of_gt hj
    have hne1 : idx + 1 ≠ j := Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.le_add_right idx 1))
    have hne2 : idx + 2 ≠ j := Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.le_add_right idx 2))
    rw [getElem!_pos _ j (hlen'.symm ▸ hjl), getElem!_pos xs j hjl,
      List.getElem_set_ne hne2, List.getElem_set_ne hne1, List.getElem_set_ne hne0]
  · rw [getElem!_pos _ idx (hlen'.symm ▸ hlt0),
      getElem!_pos _ (idx + 1) (hlen'.symm ▸ hlt1),
      getElem!_pos _ (idx + 2) (hlen'.symm ▸ hlt2)]
    have hsl0 : (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx]'(hlen'.symm ▸ hlt0) =
        s' := by
      rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))),
        List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))),
        List.getElem_set_self]
    have hsl1 : (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx + 1]'(hlen'.symm ▸ hlt1) =
        n' := by
      rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide : 1 < 2) idx)),
        List.getElem_set_self]
    have hsl2 : (((xs.set idx s').set (idx + 1) n').set (idx + 2) d')[idx + 2]'(hlen'.symm ▸ hlt2) =
        d' := by rw [List.getElem_set_self]
    rwa [hsl0, hsl1, hsl2]

private theorem sign_beq_false {s1 s2 : BitVec 64} (hne : s1 ≠ s2)
    (hs1 : s1 = 0#64 ∨ s1 = 1#64) (hs2 : s2 = 0#64 ∨ s2 = 1#64) :
    ((s1 == 1#64) == (s2 == 1#64)) = false := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · rfl
  · exact absurd rfl hne

private theorem bv_eq_of_sub_eq_zero {x y : BitVec 64} (h : x - y = 0#64) : x = y := by
  rw [← BitVec.sub_add_cancel x y, h, BitVec.zero_add]

private theorem frat_i64_add_cross
    {s1 n1 d1 s2 n2 d2 : BitVec 64} {a b : Rat}
    (ha : I64SlotInv s1 n1 d1 a) (hb : I64SlotInv s2 n2 d2 b)
    (hh1 : BitVec.ofNat 64
      (n1.toNat * (d2 / BitVec.ofNat 64 (Nat.gcd d1.toNat d2.toNat)).toNat / 2 ^ 64) = 0#64)
    (hh2 : BitVec.ofNat 64
      (n2.toNat * (d1 / BitVec.ofNat 64 (Nat.gcd d1.toNat d2.toNat)).toNat / 2 ^ 64) = 0#64)
    (hhd : BitVec.ofNat 64
      ((d1 / BitVec.ofNat 64 (Nat.gcd d1.toNat d2.toNat)).toNat * d2.toNat / 2 ^ 64) = 0#64) :
    let g := BitVec.ofNat 64 (Nat.gcd d1.toNat d2.toNat)
    let d1p := d1 / g
    let d2p := d2 / g
    let p1 := n1 * d2p
    let p2 := n2 * d1p
    let rd := d1p * d2
    rd ≠ 0#64 ∧ (s1 = 0#64 ∨ s1 = 1#64) ∧ (s2 = 0#64 ∨ s2 = 1#64) ∧
    (s1 = s2 → p1.toNat + p2.toNat < 2 ^ 64 →
      a + b = ratOfSigned (s1 == 1#64) (p1 + p2).toNat rd.toNat) ∧
    (s1 ≠ s2 → p2 ≤ p1 →
      a + b = if p1 = p2 then 0 else ratOfSigned (s1 == 1#64) (p1 - p2).toNat rd.toNat) ∧
    (s1 ≠ s2 → p1 < p2 →
      a + b = ratOfSigned (s2 == 1#64) (p2 - p1).toNat rd.toNat) := by
  intro g d1p d2p p1 p2 rd
  have hd1p : 0 < d1.toNat := bv64_toNat_pos_of_ne ha.1
  have hd2p : 0 < d2.toNat := bv64_toNat_pos_of_ne hb.1
  have hgPos : 0 < Nat.gcd d1.toNat d2.toNat := Nat.gcd_pos_of_pos_left _ hd1p
  have hd1p_info := udiv_gcd_toNat (a := d1) (g := g) rfl (Nat.gcd_le_left _ hd1p) hgPos
  have hd2p_info := udiv_gcd_toNat (a := d2) (g := g) rfl (Nat.gcd_le_right _ hd2p) hgPos
  have hp1_info := umulw_hi_eq_zero hh1
  have hp2_info := umulw_hi_eq_zero hh2
  have hrd_info := umulw_hi_eq_zero hhd
  have hrd_nz : rd ≠ 0#64 := bv64_ne_of_toNat_ne
    (Nat.ne_of_gt (by rw [hrd_info.2]; exact Nat.mul_pos hd1p_info.2 hd2p))
  have hs1 : s1 = 0#64 ∨ s1 = 1#64 := ha.2.1.elim Or.inl (fun h => Or.inr h.1)
  have hs2 : s2 = 0#64 ∨ s2 = 1#64 := hb.2.1.elim Or.inl (fun h => Or.inr h.1)
  have hadd := ratOfSigned_add_gcd (isNeg1 := s1 == 1#64) (isNeg2 := s2 == 1#64)
    (n1 := n1.toNat) (n2 := n2.toNat) hd1p hd2p rfl
  dsimp only at hadd
  rw [← ha.2.2, ← hb.2.2, ← hd1p_info.1, ← hd2p_info.1,
    ← hp1_info.2, ← hp2_info.2, ← hrd_info.2] at hadd
  refine ⟨hrd_nz, hs1, hs2, ?_, ?_, ?_⟩
  · intro hs hlt
    have hsum : (p1 + p2).toNat = p1.toNat + p2.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
    rw [hsum, hadd, hs, beq_self_eq_true]; rfl
  · intro hs hle
    have hle' : (n2 * d1p).toNat ≤ (n1 * d2p).toNat := BitVec.le_def.mp hle
    have hsub : (p1 - p2).toNat = p1.toNat - p2.toNat := BitVec.toNat_sub_of_le hle
    rw [hadd, sign_beq_false hs hs1 hs2]
    dsimp only [d1p, d2p, g] at hle'
    rw [ite_eq_right (by decide : ¬ false = true), ite_eq_left hle']
    by_cases heq : p1 = p2
    · have heqn : (n1 * d2p).toNat = (n2 * d1p).toNat := congrArg BitVec.toNat heq
      dsimp only [d1p, d2p, g] at heqn
      rw [ite_eq_left heq, heqn, Nat.sub_self, ratOfSigned_zero_num]
    · have hne : (n1 * d2p).toNat ≠ (n2 * d1p).toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      dsimp only [d1p, d2p, g] at hne
      rw [ite_eq_right heq, beq_false_of_ne hne, ite_eq_right (by decide : ¬ false = true)]
      change ratOfSigned (s1 == 1#64) (p1.toNat - p2.toNat) rd.toNat =
        ratOfSigned (s1 == 1#64) (p1 - p2).toNat rd.toNat
      rw [hsub]
  · intro hs hlt
    have hlt' : (n1 * d2p).toNat < (n2 * d1p).toNat := BitVec.lt_def.mp hlt
    have hnle : ¬ (n2 * d1p).toNat ≤ (n1 * d2p).toNat := Nat.not_le.mpr hlt'
    have hsub : (p2 - p1).toNat = p2.toNat - p1.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_of_lt hlt)
    rw [hadd, sign_beq_false hs hs1 hs2]
    dsimp only [d1p, d2p, g] at hnle
    rw [ite_eq_right (by decide : ¬ false = true), ite_eq_right hnle]
    change ratOfSigned (s2 == 1#64) (p2.toNat - p1.toNat) rd.toNat =
      ratOfSigned (s2 == 1#64) (p2 - p1).toNat rd.toNat
    rw [hsub]

private theorem stk_addr24_add {stkPtr sp : BitVec 64} {k off maxLen : Nat}
    (hk1 : 1 ≤ k) (hk : k ≤ sp.toNat) (hoff : off < 3)
    (hle : 3 * sp.toNat ≤ maxLen) (h61 : maxLen ≤ 2 ^ 61) :
    (stkPtr + 24#64 * (sp - BitVec.ofNat 64 k)) + BitVec.ofNat 64 off * 8#64 =
      stkPtr + BitVec.ofNat 64 (8 * (3 * (sp.toNat - k) + off)) := by
  have hk_lt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk sp.isLt
  have hk_le : BitVec.ofNat 64 k ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]; exact hk
  have hsub : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub_of_le hk_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]
  have hidx_lt : 3 * (sp.toNat - k) + off < 2 ^ 61 :=
    Nat.lt_of_lt_of_le (slot_idx_lt_len hk1 hk hoff hle) h61
  have h8idx_lt : 8 * (3 * (sp.toNat - k) + off) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hidx_lt (by decide : 0 < 8)) (by decide)
  have h24_lt : 24 * (sp.toNat - k) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by
      have h24eq : 24 * (sp.toNat - k) = 8 * (3 * (sp.toNat - k)) := Nat.mul_assoc 8 3 _
      rw [h24eq]; exact Nat.mul_le_mul_left 8 (Nat.le_add_right _ off)) h8idx_lt
  have h24 : (24#64 * (sp - BitVec.ofNat 64 k)).toNat = 24 * (sp.toNat - k) := by
    rw [BitVec.toNat_mul, hsub, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt h24_lt]
  have h8 : (BitVec.ofNat 64 off * 8#64).toNat = 8 * off := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hoff (by decide)), Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hoff (by decide : 0 < 8))
        (by decide))]
  have hsum : 24 * (sp.toNat - k) + 8 * off = 8 * (3 * (sp.toNat - k) + off) := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h24, h8, hsum, Nat.mod_eq_of_lt h8idx_lt]

private theorem finish_pop2_store3 {stkPtr sp rsVal rnVal rdVal : BitVec 64}
    {xs pk1 pk2 pk3 : List (BitVec 64)} {mPost : Mem 64} {b a q' : Rat} {rest : List Rat}
    {R : Mem 64 → Prop} {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hslot : I64SlotInv rsVal rnVal rdVal q')
    (hpk1 : pk1 = xs.set (3 * (sp.toNat - 2)) rsVal)
    (hpk2 : pk2 = pk1.set (3 * (sp.toNat - 2) + 1) rnVal)
    (hpk3 : pk3 = pk2.set (3 * (sp.toNat - 2) + 2) rdVal)
    (hmPost : (array64 stkPtr pk3 ⋆ R) mPost)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length →
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) (q' :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    Q (1#64, ()) mPost :=
  hQ 1#64 pk3 mPost (by rw [hpk3, hpk2, hpk1, List.length_set, List.length_set, List.length_set])
    (Or.inl rfl) (fun _ => i64_set3_pop2 hsp2 hspLen hinv hpk1 hpk2 hpk3 hslot) hmPost

/-- Load one field at offset `off` from slot `sp - k` of `stkPtr`. -/
private theorem wp_load_stk_slot {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {stkPtr sp : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (k off : Nat) (hk1 : 1 ≤ k) (hk : k ≤ sp.toNat) (hoff : off < 3)
    (hspLen : 3 * sp.toNat ≤ xs.length) (h61 : xs.length ≤ 2 ^ 61)
    (hm : (array64 stkPtr xs ⋆ R) m)
    {body : Val i64 → Expr Val Cont rs}
    (hbody : wp Γ Q X (body (xs[3 * (sp.toNat - k) + off]'(slot_idx_lt_len hk1 hk hoff hspLen)))
      m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 off)) (Arg.imm 8#64)) fun p =>
       Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - BitVec.ofNat 64 k)))
         (Arg.var p.fst)) fun p =>
       Expr.load i64 (Arg.var p.fst) fun v => body v) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  exact wp_load_array64 (stk_addr24_add hk1 hk hoff hspLen h61)
    (slot_idx_lt_len hk1 hk hoff hspLen) hm hbody

private theorem top2_slot_invs {xs : List (BitVec 64)} {sp : BitVec 64}
    {b a : Rat} {rest : List Rat}
    (hsp2 : 2 ≤ sp.toNat) (hinv : I64StackInv xs sp.toNat (b :: a :: rest)) :
    let hsp1 : 1 ≤ sp.toNat := Nat.le_trans (by decide) hsp2
    I64SlotInv (xs[3 * (sp.toNat - 2) + 0]'(slot_idx_pop2_lt hsp2 (by decide) hinv.1))
      (xs[3 * (sp.toNat - 2) + 1]'(slot_idx_pop2_lt hsp2 (by decide) hinv.1))
      (xs[3 * (sp.toNat - 2) + 2]'(slot_idx_pop2_lt hsp2 (by decide) hinv.1)) a ∧
    I64SlotInv (xs[3 * (sp.toNat - 1) + 0]'(slot_idx_lt_len (by decide) hsp1 (by decide) hinv.1))
      (xs[3 * (sp.toNat - 1) + 1]'(slot_idx_lt_len (by decide) hsp1 (by decide) hinv.1))
      (xs[3 * (sp.toNat - 1) + 2]'(slot_idx_lt_len (by decide) hsp1 (by decide) hinv.1)) b := by
  have hsp1 : 1 ≤ sp.toNat := Nat.le_trans (by decide) hsp2
  have haSlot := i64StackInv_get hinv (idx := sp.toNat - 2)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))
  have hbSlot := i64StackInv_get hinv (idx := sp.toNat - 1)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))
  have hidxA : sp.toNat - 1 - (sp.toNat - 2) = 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hsp2
    rw [hd, Nat.add_sub_cancel, show d + 2 - 1 = d + 1 from rfl, Nat.add_sub_cancel_left]
  rw [hidxA, show (b :: a :: rest)[1]! = a from rfl] at haSlot
  rw [Nat.sub_self, show (b :: a :: rest)[0]! = b from rfl] at hbSlot
  rw [getElem!_pos xs _ (slot_idx_pop2_lt (off := 0) hsp2 (by decide) hinv.1),
    getElem!_pos xs _ (slot_idx_pop2_lt (off := 1) hsp2 (by decide) hinv.1),
    getElem!_pos xs _ (slot_idx_pop2_lt (off := 2) hsp2 (by decide) hinv.1)] at haSlot
  rw [getElem!_pos xs _ (slot_idx_lt_len (k := 1) (off := 0) (by decide) hsp1 (by decide) hinv.1),
    getElem!_pos xs _ (slot_idx_lt_len (k := 1) (off := 1) (by decide) hsp1 (by decide) hinv.1),
    getElem!_pos xs _ (slot_idx_lt_len (k := 1) (off := 2) (by decide) hsp1 (by decide) hinv.1)]
    at hbSlot
  exact ⟨haSlot, hbSlot⟩

private theorem wp_store3_i64_slot {Γ : Env} {Q : Post [i64]} {X : XPost}
    {stkPtr sp : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {v0 v1 v2 : Arg Val i64}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length) (h61 : xs.length ≤ 2 ^ 61)
    (hm : (array64 stkPtr xs ⋆ R) m)
    (hk : ∀ (pk1 pk2 pk3 : List (BitVec 64)) (mPost : Mem 64),
      pk1 = xs.set (3 * (sp.toNat - 2)) v0.val →
      pk2 = pk1.set (3 * (sp.toNat - 2) + 1) v1.val →
      pk3 = pk2.set (3 * (sp.toNat - 2) + 2) v2.val →
      (array64 stkPtr pk3 ⋆ R) mPost →
      Q (1#64, ()) mPost) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (.imm 0#64) (.imm 8#64)) fun p =>
       Expr.let_ (op2 (.add i64) (.var (stkPtr + 24#64 * (sp - 2#64))) (.var p.fst)) fun p =>
       Expr.store v0 (Arg.var p.fst)
       (Expr.let_ (op2 (.mul i64) (.imm 1#64) (.imm 8#64)) fun p =>
        Expr.let_ (op2 (.add i64) (.var (stkPtr + 24#64 * (sp - 2#64))) (.var p.fst)) fun p =>
        Expr.store v1 (Arg.var p.fst)
        (Expr.let_ (op2 (.mul i64) (.imm 2#64) (.imm 8#64)) fun p =>
         Expr.let_ (op2 (.add i64) (.var (stkPtr + 24#64 * (sp - 2#64))) (.var p.fst)) fun p =>
         Expr.store v2 (Arg.var p.fst) (Expr.ret (.imm 1#64, ()))))) m := by
  have ha0 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 0)
    (by decide) hsp2 (by decide) hspLen h61
  have ha1 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 1)
    (by decide) hsp2 (by decide) hspLen h61
  have ha2 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 2)
    (by decide) hsp2 (by decide) hspLen h61
  rw [Nat.add_zero] at ha0
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 ha0 (slot_idx_pop2_lt (off := 0) hsp2 (by decide) hspLen) hm
    fun m1 hm1 => ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 ha1
    (by rw [List.length_set]; exact slot_idx_pop2_lt (off := 1) hsp2 (by decide) hspLen) hm1
    fun m2 hm2 => ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 ha2
    (by rw [List.length_set, List.length_set]
        exact slot_idx_pop2_lt (off := 2) hsp2 (by decide) hspLen) hm2
    fun m3 hm3 => ?_
  rw [wp_ret]; exact hk _ _ _ m3 rfl rfl rfl hm3

private theorem wp_gcd_store3_i64 {Γ : Env}
    (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost}
    {stkPtr sp rn rs rd : Val i64} {xs : List (BitVec 64)}
    {b a : Rat} {rest : List Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length) (h61 : xs.length ≤ 2 ^ 61)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hrn : rn ≠ 0#64) (hrd : rd ≠ 0#64) (hrs : rs = 0#64 ∨ rs = 1#64)
    (hq : a + b = ratOfSigned (rs == 1#64) rn.toNat rd.toNat)
    (hm : (array64 stkPtr xs ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length →
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) ((a + b) :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
        (Arg.var rn, Arg.var rd, ()) fun p_2 =>
        Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_3 =>
        Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p_3.fst))
          fun p_4 =>
        Expr.store (Arg.var rs) (Arg.var p_4.fst)
        (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p_5 =>
         Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p_5.fst))
           fun p_6 =>
         Expr.let_ (op2 (.udiv 64) (Arg.var rn) (Arg.var p_2.fst)) fun p =>
         Expr.store (Arg.var p.fst) (Arg.var p_6.fst)
         (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
          Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p.fst))
            fun p =>
          Expr.let_ (op2 (.udiv 64) (Arg.var rd) (Arg.var p_2.fst)) fun p_7 =>
          Expr.store (Arg.var p_7.fst) (Arg.var p.fst) (Expr.ret (Arg.imm 1#64, ()))))) m := by
  refine ⟨fun p m' => m' = m ∧ p.1 = BitVec.ofNat 64 (Nat.gcd rn.toNat rd.toNat), X,
    hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
  rintro ⟨g, ⟨⟩⟩ m' ⟨rfl, rfl⟩
  have hgnz_n := u64_gcd_ne_zero_left rn rd hrn
  have hgnz_d := u64_gcd_ne_zero_right rn rd hrd
  have ha0 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 0)
    (by decide) hsp2 (by decide) hspLen h61
  have ha1 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 1)
    (by decide) hsp2 (by decide) hspLen h61
  have ha2 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 2)
    (by decide) hsp2 (by decide) hspLen h61
  rw [Nat.add_zero] at ha0
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 ha0 (slot_idx_pop2_lt (off := 0) hsp2 (by decide) hspLen) hm
    fun m1 hm1 => ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_; refine wp_step_udiv64 hgnz_n ?_
  refine wp_store_array64 ha1
    (by rw [List.length_set]; exact slot_idx_pop2_lt (off := 1) hsp2 (by decide) hspLen) hm1
    fun m2 hm2 => ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_; refine wp_step_udiv64 hgnz_d ?_
  refine wp_store_array64 ha2
    (by rw [List.length_set, List.length_set]
        exact slot_idx_pop2_lt (off := 2) hsp2 (by decide) hspLen) hm2
    fun m3 hm3 => ?_
  rw [wp_ret]
  exact finish_pop2_store3 hsp2 hspLen hinv (u64_gcd_div_slot hrs hrn hrd hq) rfl rfl rfl hm3 hQ

private def fratAddPostExpr (stkPtr sp s1 s2 p1 p2 rd : Val i64) : Expr Val Cont [i64] :=
  Expr.group
    (fun _ => Blocks.cons
      (fun (p : Tup Val [i64, i64]) =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun p_1 =>
        Expr.jnz (Arg.var p_1.fst)
          (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p =>
           Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p.fst))
             fun p =>
           Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p.fst)
           (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p =>
            Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p.fst))
              fun p =>
            Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p.fst)
            (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
             Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p.fst))
               fun p =>
             Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p.fst) (Expr.ret (Arg.imm 1#64, ())))))
          (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
            (Arg.var p.fst, Arg.var rd, ()) fun p_2 =>
            Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_3 =>
            Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p_3.fst))
              fun p_4 =>
            Expr.store (Arg.var p.snd.fst) (Arg.var p_4.fst)
            (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p_5 =>
             Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p_5.fst))
               fun p_6 =>
             Expr.let_ (op2 (.udiv 64) (Arg.var p.fst) (Arg.var p_2.fst)) fun p =>
             Expr.store (Arg.var p.fst) (Arg.var p_6.fst)
             (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var (stkPtr + 24#64 * (sp - 2#64))) (Arg.var p.fst))
                fun p =>
              Expr.let_ (op2 (.udiv 64) (Arg.var rd) (Arg.var p_2.fst)) fun p_7 =>
              Expr.store (Arg.var p_7.fst) (Arg.var p.fst) (Expr.ret (Arg.imm 1#64, ()))))))
      Blocks.nil)
    fun Js =>
    Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var s1) (Arg.var s2)) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_ (op2 (.sub i64) (Arg.imm 18446744073709551615#64) (Arg.var p2)) fun p =>
       Expr.let_ (op2 (.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p1) (Arg.var p.fst)) fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 2#64, ()))
         (Expr.let_ (op2 (.add i64) (Arg.var p1) (Arg.var p2)) fun p =>
          Expr.jump Js.fst (Arg.var p.fst, Arg.var s1, ())))
      (Expr.group
        (fun _ => Blocks.cons
          (fun (p : Tup Val [i64, i64]) => Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
          Blocks.nil)
        fun Js =>
        Expr.let_ (op2 (.cmp CmpOp.uge i64 Ty.bool) (Arg.var p1) (Arg.var p2)) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (op2 (.sub i64) (Arg.var p1) (Arg.var p2)) fun p =>
           Expr.jump Js.fst (Arg.var p.fst, Arg.var s1, ()))
          (Expr.let_ (op2 (.sub i64) (Arg.var p2) (Arg.var p1)) fun p =>
           Expr.jump Js.fst (Arg.var p.fst, Arg.var s2, ())))

private theorem frat_i64_add_after_gcd_wp {Γ : Env}
    (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost}
    {stkPtr sp s1 s2 p1 p2 rd : Val i64} {xs : List (BitVec 64)}
    {b a : Rat} {rest : List Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length) (hxsLen61 : xs.length ≤ 2 ^ 61)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (hs1 : s1 = 0#64 ∨ s1 = 1#64) (hs2 : s2 = 0#64 ∨ s2 = 1#64) (hrd : rd ≠ 0#64)
    (hsame : s1 = s2 → p1.toNat + p2.toNat < 2 ^ 64 →
      a + b = ratOfSigned (s1 == 1#64) (p1 + p2).toNat rd.toNat)
    (hge : s1 ≠ s2 → p2 ≤ p1 →
      a + b = if p1 = p2 then 0 else ratOfSigned (s1 == 1#64) (p1 - p2).toNat rd.toNat)
    (hlt : s1 ≠ s2 → p1 < p2 →
      a + b = ratOfSigned (s2 == 1#64) (p2 - p1).toNat rd.toNat)
    (hm : (array64 stkPtr xs ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length →
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) ((a + b) :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X (fratAddPostExpr stkPtr sp s1 s2 p1 p2 rd) m := by
  dsimp only [fratAddPostExpr]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hJoin : ∀ rn rs : BitVec 64,
      (rn = 0#64 → a + b = 0) →
      (rn ≠ 0#64 → (rs = 0#64 ∨ rs = 1#64) ∧
        a + b = ratOfSigned (rs == 1#64) rn.toNat rd.toNat) →
      J (rn, rs, ()) m := by
    intro rn rs hz hnz
    apply hJ (rn, rs, ()) m
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro heq
      dsimp only [Arg.val, CmpOp.evalBits] at heq
      have hrn0 : rn = 0#64 := of_decide_eq_true heq
      have hslot0 : I64SlotInv 0#64 0#64 1#64 (a + b) :=
        ⟨by decide, Or.inl rfl, by rw [hz hrn0, BitVec.toNat_zero, ratOfSigned_zero_num]⟩
      refine wp_store3_i64_slot (R := R) (v0 := Arg.imm 0#64) (v1 := Arg.imm 0#64)
        (v2 := Arg.imm 1#64) hsp2 hspLen hxsLen61 hm ?_
      intro pk1 pk2 pk3 mPost hpk1 hpk2 hpk3 hmPost
      exact finish_pop2_store3 hsp2 hspLen hinv hslot0 hpk1 hpk2 hpk3 hmPost hQ
    · intro hne0
      dsimp only [Arg.val, CmpOp.evalBits] at hne0
      have hrn0 : rn ≠ 0#64 := of_decide_eq_false hne0
      obtain ⟨hrs, hq⟩ := hnz hrn0
      exact wp_gcd_store3_i64 hGcd hsp2 hspLen hxsLen61 hinv hrn0 hrd hrs hq hm hQ
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hsEqB
    dsimp only [Arg.val, CmpOp.evalBits] at hsEqB
    have hsEq : s1 = s2 := of_decide_eq_true hsEqB
    refine wp_step_sub_i64 ?_; refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
    · intro hnoOvfB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hnoOvfB
      have hnoOvf : p1.toNat ≤ (18446744073709551615#64 - p2).toNat :=
        Nat.le_of_not_lt (of_decide_eq_false hnoOvfB)
      have hsub : (18446744073709551615#64 - p2).toNat = 2 ^ 64 - 1 - p2.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_sub_one_of_lt p2.isLt))]; rfl
      have hltSum : p1.toNat + p2.toNat < 2 ^ 64 := by
        rw [hsub] at hnoOvf
        exact Nat.lt_of_le_of_lt
          (Nat.add_le_of_le_sub (Nat.le_sub_one_of_lt p2.isLt) hnoOvf) (by decide)
      refine wp_step_add_i64 ?_; rw [wp_jump]
      exact hJoin (p1 + p2) s1
        (fun hz => by rw [hsame hsEq hltSum, hz, BitVec.toNat_zero, ratOfSigned_zero_num])
        (fun _ => ⟨hs1, hsame hsEq hltSum⟩)
  · intro hsNeB
    dsimp only [Arg.val, CmpOp.evalBits] at hsNeB
    have hsNe : s1 ≠ s2 := of_decide_eq_false hsNeB
    intro ⟨J1, ⟨⟩⟩ ⟨hJ1, _⟩
    refine wp_step_cmp_i64 .uge ?_; rw [wp_jnz]; constructor
    · intro hgeB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hgeB
      have hge' : p2 ≤ p1 := BitVec.le_def.mpr (of_decide_eq_true hgeB)
      refine wp_step_sub_i64 ?_; rw [wp_jump]
      apply hJ1 (p1 - p2, s1, ()) m; rw [wp_jump]
      exact hJoin (p1 - p2) s1
        (fun hz => by rw [hge hsNe hge', ite_eq_left (bv_eq_of_sub_eq_zero hz)])
        (fun hnz => ⟨hs1, by
          rw [hge hsNe hge', ite_eq_right (fun h => hnz (by rw [h, BitVec.sub_self]))]⟩)
    · intro hltB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ule] at hltB
      have hlt' : p1 < p2 := BitVec.lt_def.mpr (Nat.lt_of_not_le (of_decide_eq_false hltB))
      refine wp_step_sub_i64 ?_; rw [wp_jump]
      apply hJ1 (p2 - p1, s2, ()) m; rw [wp_jump]
      exact hJoin (p2 - p1) s2
        (fun hz => absurd (congrArg BitVec.toNat (bv_eq_of_sub_eq_zero hz))
          (Nat.ne_of_gt (BitVec.lt_def.mp hlt')))
        (fun _ => ⟨hs2, hlt hsNe hlt'⟩)

public theorem frat_i64_add_wp (Γ : Env) (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec) :
    ∀ xs m Q X, fratI64AddSpec xs m Q X →
      Func.wp Γ frat_i64_add.body xs m Q X := by
  rintro ⟨stkPtr, sp, ⟨⟩⟩ m Q X ⟨xs, rstk, b, a, rest, R, hsp2, hrstk, hinv, hm, hQ⟩
  subst hrstk
  have hxsLen61 : xs.length ≤ 2 ^ 61 := array64_length_le_pow61 hm
  have hspLen : 3 * sp.toNat ≤ xs.length := hinv.1
  have hsp1 : 1 ≤ sp.toNat := Nat.le_trans (by decide) hsp2
  obtain ⟨haSlot, hbSlot⟩ := top2_slot_invs hsp2 hinv
  dsimp only [Func.wp, frat_i64_add, frat_i64_add_body]
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_stk_slot 2 0 (by decide) hsp2 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 2 1 (by decide) hsp2 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 2 2 (by decide) hsp2 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 1 0 (by decide) hsp1 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 1 1 (by decide) hsp1 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 1 2 (by decide) hsp1 (by decide) hspLen hxsLen61 hm ?_
  let d1 := xs[3 * (sp.toNat - 2) + 2]'(slot_idx_pop2_lt (off := 2) hsp2 (by decide) hspLen)
  let d2 := xs[3 * (sp.toNat - 1) + 2]'(
    slot_idx_lt_len (k := 1) (off := 2) (by decide) hsp1 (by decide) hspLen)
  refine ⟨fun p m' => m = m' ∧ p.1 = BitVec.ofNat 64 (Nat.gcd d1.toNat d2.toNat), X,
    hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
  rintro ⟨g, ⟨⟩⟩ m' ⟨rfl, rfl⟩
  have hgnz1 := u64_gcd_ne_zero_left d1 d2 haSlot.1
  have hgnz2 := u64_gcd_ne_zero_right d1 d2 hbSlot.1
  refine wp_step_udiv64 hgnz1 ?_; refine wp_step_udiv64 hgnz2 ?_
  refine wp_step_umulw64 ?_
  refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
  · intro hh1B
    dsimp only [Arg.val, CmpOp.evalBits] at hh1B
    have hh1 := Classical.not_not.mp (of_decide_eq_false hh1B)
    refine wp_step_umulw64 ?_
    refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
    · intro hh2B
      dsimp only [Arg.val, CmpOp.evalBits] at hh2B
      have hh2 := Classical.not_not.mp (of_decide_eq_false hh2B)
      refine wp_step_umulw64 ?_
      refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
      · intro hhdB
        dsimp only [Arg.val, CmpOp.evalBits] at hhdB
        have hhd := Classical.not_not.mp (of_decide_eq_false hhdB)
        obtain ⟨hrd, hs1, hs2, hsame, hge, hlt⟩ := frat_i64_add_cross haSlot hbSlot hh1 hh2 hhd
        exact frat_i64_add_after_gcd_wp hGcd hsp2 hspLen hxsLen61 hinv hs1 hs2 hrd
          hsame hge hlt hm hQ

private theorem xor_sign_is_neq {s1 s2 : BitVec 64}
    (hs1 : s1 = 0#64 ∨ s1 = 1#64) (hs2 : s2 = 0#64 ∨ s2 = 1#64) :
    (s1 ^^^ s2 = 0#64 ∨ s1 ^^^ s2 = 1#64) ∧
      ((s1 ^^^ s2 == 1#64) = ((s1 == 1#64) != (s2 == 1#64))) := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> decide

private theorem rat_div_mul_nat (a b c d : Nat) :
    ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) =
      (((a * c : Nat) : Rat) / ((b * d : Nat) : Rat)) := by
  have h1 : (a : Rat) / (b : Rat) = Rat.divInt (a : Int) (b : Int) := (Rat.divInt_eq_div a b).symm
  have h2 : (c : Rat) / (d : Rat) = Rat.divInt (c : Int) (d : Int) := (Rat.divInt_eq_div c d).symm
  rw [h1, h2, Rat.divInt_mul_divInt, Rat.divInt_eq_div, ← Int.natCast_mul, ← Int.natCast_mul]
  rfl

private theorem rat_neg_div (a b : Rat) : -a / b = -(a / b) := by
  rw [Rat.div_def, Rat.neg_mul, ← Rat.div_def]

private theorem rat_one_div_one : (1 : Rat) / (1 : Rat) = 1 := by
  rw [Rat.div_def]; exact Rat.mul_inv_cancel 1 (by decide)

private theorem rat_div_pow (a b k : Nat) :
    ((a : Rat) / (b : Rat)) ^ k = ((a ^ k : Nat) : Rat) / ((b ^ k : Nat) : Rat) := by
  induction k with
  | zero => rw [Rat.pow_zero, Nat.pow_zero, Nat.pow_zero]; exact rat_one_div_one.symm
  | succ k ih => rw [Rat.pow_succ, ih, rat_div_mul_nat, Nat.pow_succ, Nat.pow_succ]

private theorem ratOfSigned_mul_gcd {isNeg1 isNeg2 : Bool} {n1 d1 n2 d2 g1 g2 : Nat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hg1 : g1 = n1.gcd d2) (hg2 : g2 = n2.gcd d1)
    (hn1 : 0 < n1) (hn2 : 0 < n2) :
    ratOfSigned isNeg1 n1 d1 * ratOfSigned isNeg2 n2 d2 =
      ratOfSigned (isNeg1 != isNeg2) ((n1 / g1) * (n2 / g2)) ((d1 / g2) * (d2 / g1)) := by
  have hg1_pos : 0 < g1 := hg1 ▸ Nat.gcd_pos_of_pos_left _ hn1
  have hg2_pos : 0 < g2 := hg2 ▸ Nat.gcd_pos_of_pos_left _ hn2
  have hd1' : 0 < d1 / g2 := Nat.div_pos (hg2 ▸ Nat.gcd_le_right _ hd1) hg2_pos
  have hd2' : 0 < d2 / g1 := Nat.div_pos (hg1 ▸ Nat.gcd_le_right _ hd2) hg1_pos
  have hn1_eq : n1 = (n1 / g1) * g1 := (Nat.div_mul_cancel (hg1 ▸ Nat.gcd_dvd_left _ _)).symm
  have hd2_eq : d2 = (d2 / g1) * g1 := (Nat.div_mul_cancel (hg1 ▸ Nat.gcd_dvd_right _ _)).symm
  have hn2_eq : n2 = (n2 / g2) * g2 := (Nat.div_mul_cancel (hg2 ▸ Nat.gcd_dvd_left _ _)).symm
  have hd1_eq : d1 = (d1 / g2) * g2 := (Nat.div_mul_cancel (hg2 ▸ Nat.gcd_dvd_right _ _)).symm
  have hd12 : 0 < (d1 / g2) * (d2 / g1) := Nat.mul_pos hd1' hd2'
  have hg12_pos : 0 < g1 * g2 := Nat.mul_pos hg1_pos hg2_pos
  have hn_mul : n1 * n2 = ((n1 / g1) * (n2 / g2)) * (g1 * g2) := by
    calc n1 * n2 = (n1 / g1 * g1) * (n2 / g2 * g2) := congr (congrArg (· * ·) hn1_eq) hn2_eq
      _ = ((n1 / g1) * (n2 / g2)) * (g1 * g2) := by ac_rfl
  have hd_mul : d1 * d2 = ((d1 / g2) * (d2 / g1)) * (g1 * g2) := by
    calc d1 * d2 = (d1 / g2 * g2) * (d2 / g1 * g1) := congr (congrArg (· * ·) hd1_eq) hd2_eq
      _ = ((d1 / g2) * (d2 / g1)) * (g1 * g2) := by ac_rfl
  have hdvd_n : g1 * g2 ∣ n1 * n2 := ⟨(n1 / g1) * (n2 / g2), by rw [hn_mul, Nat.mul_comm]⟩
  have hdvd_d : g1 * g2 ∣ d1 * d2 := ⟨(d1 / g2) * (d2 / g1), by rw [hd_mul, Nat.mul_comm]⟩
  have hdiv_n : (n1 * n2) / (g1 * g2) = (n1 / g1) * (n2 / g2) := by
    rw [hn_mul]; exact Nat.mul_div_cancel _ hg12_pos
  have hdiv_d : (d1 * d2) / (g1 * g2) = (d1 / g2) * (d2 / g1) := by
    rw [hd_mul]; exact Nat.mul_div_cancel _ hg12_pos
  have hpos : ((n1 : Rat) / d1) * ((n2 : Rat) / d2) =
      ratOfSigned false ((n1 / g1) * (n2 / g2)) ((d1 / g2) * (d2 / g1)) := by
    rw [rat_div_mul_nat]
    have hmul : (((n1 * n2 : Nat) : Rat) / ((d1 * d2 : Nat) : Rat)) =
        ratOfSigned false (n1 * n2) (d1 * d2) := by
      unfold ratOfSigned
      rw [ite_eq_right (Nat.ne_of_gt (Nat.mul_pos hd1 hd2)), ite_eq_right (by decide)]; rfl
    rw [hmul, ← ratOfSigned_div_gcd false (Nat.mul_pos hd1 hd2) hg12_pos hdvd_n hdvd_d,
      hdiv_n, hdiv_d]
  unfold ratOfSigned at hpos ⊢
  simp only [Nat.ne_of_gt hd1, Nat.ne_of_gt hd2, Nat.ne_of_gt hd12, Bool.false_eq_true,
    ↓reduceIte] at hpos ⊢
  cases isNeg1 <;> cases isNeg2 <;>
    simp only [Bool.false_eq_true, bne_self_eq_false, Bool.bne_false, Bool.false_bne,
      ↓reduceIte, rat_neg_div, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at *
  · exact hpos
  · exact congrArg Neg.neg hpos
  · exact congrArg Neg.neg hpos
  · exact hpos

private theorem frat_i64_mul_core_wp {Γ : Env}
    (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost}
    {stkPtr sp s1 n1 d1 s2 n2 d2 : Val i64} {xs : List (BitVec 64)}
    {b a : Rat} {rest : List Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsp2 : 2 ≤ sp.toNat) (hspLen : 3 * sp.toNat ≤ xs.length) (hxsLen61 : xs.length ≤ 2 ^ 61)
    (hinv : I64StackInv xs sp.toNat (b :: a :: rest))
    (ha : I64SlotInv s1 n1 d1 a) (hb : I64SlotInv s2 n2 d2 b)
    (hm : (array64 stkPtr xs ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length →
      rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) ((a * b) :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    let p3 := stkPtr + 24#64 * (sp - 2#64)
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons
          (fun (_ : Tup Val []) =>
            Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p =>
            Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p.fst)) fun p =>
            Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p.fst)
            (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p =>
             Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p.fst)) fun p =>
             Expr.store (Arg.imm (t := i64) 0#64) (Arg.var p.fst)
             (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
              Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p.fst)) fun p =>
              Expr.store (Arg.imm (t := i64) 1#64) (Arg.var p.fst) (Expr.ret (Arg.imm 1#64, ())))))
          Blocks.nil)
        fun Js =>
        Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var n1) (Arg.imm 0#64)) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ())
          (Expr.let_ (op2 (.cmp CmpOp.eq i64 Ty.bool) (Arg.var n2) (Arg.imm 0#64)) fun p =>
           Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ())
             (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                (Arg.var n1, Arg.var d2, ()) fun p =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                (Arg.var n2, Arg.var d1, ()) fun p_17 =>
              Expr.let_ (op2 (.udiv 64) (Arg.var n1) (Arg.var p.fst)) fun p_18 =>
              Expr.let_ (op2 (.udiv 64) (Arg.var d2) (Arg.var p.fst)) fun p =>
              Expr.let_ (op2 (.udiv 64) (Arg.var n2) (Arg.var p_17.fst)) fun p_19 =>
              Expr.let_ (op2 (.udiv 64) (Arg.var d1) (Arg.var p_17.fst)) fun p_20 =>
              Expr.let_ (op2 (.umulw 64) (Arg.var p_18.fst) (Arg.var p_19.fst)) fun p_21 =>
              Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p_21.snd.fst) (Arg.imm 0#64))
                fun p_22 =>
              Expr.jnz (Arg.var p_22.fst) (Expr.ret (Arg.imm 2#64, ()))
                (Expr.let_ (op2 (.umulw 64) (Arg.var p_20.fst) (Arg.var p.fst)) fun p =>
                 Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.snd.fst) (Arg.imm 0#64))
                   fun p_23 =>
                 Expr.jnz (Arg.var p_23.fst) (Expr.ret (Arg.imm 2#64, ()))
                   (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_24 =>
                    Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p_24.fst)) fun p_25 =>
                    Expr.let_ (op2 (.xor i64) (Arg.var s1) (Arg.var s2)) fun p_26 =>
                    Expr.store (Arg.var p_26.fst) (Arg.var p_25.fst)
                    (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p_27 =>
                     Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p_27.fst)) fun p_28 =>
                     Expr.store (Arg.var p_21.fst) (Arg.var p_28.fst)
                     (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p_29 =>
                      Expr.let_ (op2 (.add i64) (Arg.var p3) (Arg.var p_29.fst)) fun p_30 =>
                      Expr.store (Arg.var p.fst) (Arg.var p_30.fst)
                        (Expr.ret (Arg.imm 1#64, ()))))))))) m := by
  dsimp only
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hZero : a * b = 0 → J () m := by
    intro hz; apply hJ () m
    have hslot0 : I64SlotInv 0#64 0#64 1#64 (a * b) :=
      ⟨by decide, Or.inl rfl, by rw [hz, BitVec.toNat_zero, ratOfSigned_zero_num]⟩
    refine wp_store3_i64_slot (R := R) (v0 := Arg.imm 0#64) (v1 := Arg.imm 0#64)
      (v2 := Arg.imm 1#64) hsp2 hspLen hxsLen61 hm ?_
    intro pk1 pk2 pk3 mPost hpk1 hpk2 hpk3 hmPost
    exact finish_pop2_store3 hsp2 hspLen hinv hslot0 hpk1 hpk2 hpk3 hmPost hQ
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hn1zB
    dsimp only [Arg.val, CmpOp.evalBits] at hn1zB
    rw [wp_jump]; apply hZero
    rw [ha.2.2, of_decide_eq_true hn1zB, BitVec.toNat_zero, ratOfSigned_zero_num, Rat.zero_mul]
  · intro hn1nzB
    dsimp only [Arg.val, CmpOp.evalBits] at hn1nzB
    have hn1nz : n1 ≠ 0#64 := of_decide_eq_false hn1nzB
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hn2zB
      dsimp only [Arg.val, CmpOp.evalBits] at hn2zB
      rw [wp_jump]; apply hZero
      rw [hb.2.2, of_decide_eq_true hn2zB, BitVec.toNat_zero, ratOfSigned_zero_num, Rat.mul_zero]
    · intro hn2nzB
      dsimp only [Arg.val, CmpOp.evalBits] at hn2nzB
      have hn2nz : n2 ≠ 0#64 := of_decide_eq_false hn2nzB
      refine ⟨fun p m1 => m = m1 ∧ p.1 = BitVec.ofNat 64 (Nat.gcd n1.toNat d2.toNat), X,
        hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
      rintro ⟨g1, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
      refine ⟨fun p m2 => m = m2 ∧ p.1 = BitVec.ofNat 64 (Nat.gcd n2.toNat d1.toNat), X,
        hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
      rintro ⟨g2, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
      have hg1_nz := u64_gcd_ne_zero_left n1 d2 hn1nz
      have hg2_nz := u64_gcd_ne_zero_left n2 d1 hn2nz
      refine wp_step_udiv64 hg1_nz ?_; refine wp_step_udiv64 hg1_nz ?_
      refine wp_step_udiv64 hg2_nz ?_; refine wp_step_udiv64 hg2_nz ?_
      rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
      refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
      · intro hhi1B
        dsimp only [Arg.val, CmpOp.evalBits] at hhi1B
        have hhi1 := Classical.not_not.mp (of_decide_eq_false hhi1B)
        rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
        refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
        · intro hhi2B
          dsimp only [Arg.val, CmpOp.evalBits] at hhi2B
          have hhi2 := Classical.not_not.mp (of_decide_eq_false hhi2B)
          have ha0 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 0)
            (by decide) hsp2 (by decide) hspLen hxsLen61
          have ha1 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 1)
            (by decide) hsp2 (by decide) hspLen hxsLen61
          have ha2 := stk_addr24_add (stkPtr := stkPtr) (sp := sp) (k := 2) (off := 2)
            (by decide) hsp2 (by decide) hspLen hxsLen61
          rw [Nat.add_zero] at ha0
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_; refine wp_step_xor_i64 ?_
          refine wp_store_array64 ha0 (slot_idx_pop2_lt (off := 0) hsp2 (by decide) hspLen) hm
            fun m1 hm1 => ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_store_array64 ha1
            (by rw [List.length_set]; exact slot_idx_pop2_lt (off := 1) hsp2 (by decide) hspLen)
            hm1 fun m2 hm2 => ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_store_array64 ha2
            (by rw [List.length_set, List.length_set]
                exact slot_idx_pop2_lt (off := 2) hsp2 (by decide) hspLen)
            hm2 fun m3 hm3 => ?_
          rw [wp_ret]
          have hn1Pos := bv64_toNat_pos_of_ne hn1nz
          have hn2Pos := bv64_toNat_pos_of_ne hn2nz
          have hd1Pos := bv64_toNat_pos_of_ne ha.1
          have hd2Pos := bv64_toNat_pos_of_ne hb.1
          have hg1Pos : 0 < Nat.gcd n1.toNat d2.toNat := Nat.gcd_pos_of_pos_left _ hn1Pos
          have hg2Pos : 0 < Nat.gcd n2.toNat d1.toNat := Nat.gcd_pos_of_pos_left _ hn2Pos
          have hn1p := udiv_gcd_toNat (a := n1) (g := BitVec.ofNat 64 (n1.toNat.gcd d2.toNat))
            rfl (Nat.gcd_le_left _ hn1Pos) hg1Pos
          have hd2p := udiv_gcd_toNat (a := d2) (g := BitVec.ofNat 64 (n1.toNat.gcd d2.toNat))
            rfl (Nat.gcd_le_right _ hd2Pos) hg1Pos
          have hn2p := udiv_gcd_toNat (a := n2) (g := BitVec.ofNat 64 (n2.toNat.gcd d1.toNat))
            rfl (Nat.gcd_le_left _ hn2Pos) hg2Pos
          have hd1p := udiv_gcd_toNat (a := d1) (g := BitVec.ofNat 64 (n2.toNat.gcd d1.toNat))
            rfl (Nat.gcd_le_right _ hd1Pos) hg2Pos
          have hpn := umulw_hi_eq_zero hhi1
          have hpd := umulw_hi_eq_zero hhi2
          have hxs := xor_sign_is_neq (ha.2.1.elim Or.inl (fun h => Or.inr h.1))
            (hb.2.1.elim Or.inl (fun h => Or.inr h.1))
          have hpn_nz := bv64_ne_of_toNat_ne
            (Nat.ne_of_gt (by rw [hpn.2]; exact Nat.mul_pos hn1p.2 hn2p.2))
          have hpd_nz := bv64_ne_of_toNat_ne
            (Nat.ne_of_gt (by rw [hpd.2]; exact Nat.mul_pos hd1p.2 hd2p.2))
          have hslot : I64SlotInv (s1 ^^^ s2)
              (n1 / BitVec.ofNat 64 (n1.toNat.gcd d2.toNat) *
                (n2 / BitVec.ofNat 64 (n2.toNat.gcd d1.toNat)))
              (d1 / BitVec.ofNat 64 (n2.toNat.gcd d1.toNat) *
                (d2 / BitVec.ofNat 64 (n1.toNat.gcd d2.toNat))) (a * b) := by
            refine ⟨hpd_nz, hxs.1.elim Or.inl (fun h => Or.inr ⟨h, hpn_nz⟩), ?_⟩
            rw [ha.2.2, hb.2.2, ratOfSigned_mul_gcd hd1Pos hd2Pos rfl rfl hn1Pos hn2Pos,
              ← hn1p.1, ← hn2p.1, ← hd1p.1, ← hd2p.1, ← hpn.2, ← hpd.2, hxs.2]
          exact finish_pop2_store3 hsp2 hspLen hinv hslot rfl rfl rfl hm3 hQ

public theorem frat_i64_mul_wp (Γ : Env) (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec) :
    ∀ xs m Q X, fratI64MulSpec xs m Q X →
      Func.wp Γ frat_i64_mul.body xs m Q X := by
  rintro ⟨stkPtr, sp, ⟨⟩⟩ m Q X ⟨xs, rstk, b, a, rest, R, hsp2, hrstk, hinv, hm, hQ⟩
  subst hrstk
  have hxsLen61 : xs.length ≤ 2 ^ 61 := array64_length_le_pow61 hm
  have hspLen : 3 * sp.toNat ≤ xs.length := hinv.1
  have hsp1 : 1 ≤ sp.toNat := Nat.le_trans (by decide) hsp2
  obtain ⟨haSlot, hbSlot⟩ := top2_slot_invs hsp2 hinv
  dsimp only [Func.wp, frat_i64_mul, frat_i64_mul_body]
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_stk_slot 2 0 (by decide) hsp2 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 2 1 (by decide) hsp2 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 2 2 (by decide) hsp2 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 1 0 (by decide) hsp1 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 1 1 (by decide) hsp1 (by decide) hspLen hxsLen61 hm ?_
  refine wp_load_stk_slot 1 2 (by decide) hsp1 (by decide) hspLen hxsLen61 hm ?_
  exact frat_i64_mul_core_wp hGcd hsp2 hspLen hxsLen61 hinv haSlot hbSlot hm hQ

private theorem wp_store3_slot0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {slotPtr : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {v0 v1 v2 : Arg Val i64}
    (hlen3 : 3 ≤ xs.length) (hm : (array64 slotPtr xs ⋆ R) m)
    (hk : ∀ m3, (array64 slotPtr (((xs.set 0 v0.val).set 1 v1.val).set 2 v2.val) ⋆ R) m3 →
      Q (1#64, ()) m3) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p =>
       Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p.fst)) fun p =>
       Expr.store v0 (Arg.var p.fst)
       (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p =>
        Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p.fst)) fun p =>
        Expr.store v1 (Arg.var p.fst)
        (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p =>
         Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p.fst)) fun p =>
         Expr.store v2 (Arg.var p.fst) (Expr.ret (Arg.imm 1#64, ()))))) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 0) (by dsimp only [Arg.val]; rfl)
    (Nat.lt_of_lt_of_le (by decide) hlen3) hm fun m1 hm1 => ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 1) (by dsimp only [Arg.val]; rfl)
    (by rw [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) hlen3) hm1 fun m2 hm2 => ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 2) (by dsimp only [Arg.val]; rfl)
    (by rw [List.length_set, List.length_set]; exact Nat.lt_of_lt_of_le (by decide) hlen3)
    hm2 fun m3 hm3 => ?_
  rw [wp_ret]; exact hk m3 hm3

private theorem set3_slot0_inv {xs : List (BitVec 64)} {v0 v1 v2 : BitVec 64} {q : Rat}
    (hlen3 : 3 ≤ xs.length) (hslot : I64SlotInv v0 v1 v2 q) :
    let xs' := ((xs.set 0 v0).set 1 v1).set 2 v2
    xs'.length = xs.length ∧ I64SlotInv xs'[0]! xs'[1]! xs'[2]! q := by
  have hlen3' : (((xs.set 0 v0).set 1 v1).set 2 v2).length = xs.length := by
    rw [List.length_set, List.length_set, List.length_set]
  refine ⟨hlen3', ?_⟩
  have h0 : (((xs.set 0 v0).set 1 v1).set 2 v2)[0]! = v0 := by
    rw [getElem!_pos _ 0 (hlen3'.symm ▸ Nat.lt_of_lt_of_le (by decide) hlen3),
      List.getElem_set_ne (by decide), List.getElem_set_ne (by decide), List.getElem_set_self]
  have h1 : (((xs.set 0 v0).set 1 v1).set 2 v2)[1]! = v1 := by
    rw [getElem!_pos _ 1 (hlen3'.symm ▸ Nat.lt_of_lt_of_le (by decide) hlen3),
      List.getElem_set_ne (by decide), List.getElem_set_self]
  have h2 : (((xs.set 0 v0).set 1 v1).set 2 v2)[2]! = v2 := by
    rw [getElem!_pos _ 2 (hlen3'.symm ▸ Nat.lt_of_lt_of_le (by decide) hlen3),
      List.getElem_set_self]
  rwa [h0, h1, h2]

private theorem rat_pow_sq_pow (q : Rat) (k : Nat) : (q * q) ^ k = q ^ (2 * k) := by
  induction k with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, ih, show 2 * (k + 1) = (2 * k + 1) + 1 from rfl,
      Rat.pow_succ, Rat.pow_succ, ← Rat.mul_assoc]

private theorem pow_step_even_rat {rn rd bn bd : Nat} {k : Nat} :
    ((rn : Rat) / rd) * ((((bn * bn : Nat) : Rat) / ((bd * bd : Nat) : Rat)) ^ k) =
      ((rn : Rat) / rd) * ((bn : Rat) / bd) ^ (2 * k) := by
  rw [← rat_div_mul_nat bn bd bn bd, rat_pow_sq_pow]

private theorem bv64_and1_mod2 (e : BitVec 64) : (e &&& 1#64).toNat = e.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem bv64_mod2_eq1_of_and_ne0 {e : BitVec 64} (h : e &&& 1#64 ≠ 0#64) :
    e.toNat % 2 = 1 := by
  have hne : (e &&& 1#64).toNat ≠ 0 := fun h0 =>
    h (BitVec.eq_of_toNat_eq (h0.trans BitVec.toNat_zero.symm))
  rw [bv64_and1_mod2] at hne
  rcases Nat.mod_two_eq_zero_or_one e.toNat with h0 | h1
  · exact absurd h0 hne
  · exact h1

private theorem bv64_mod2_eq0_of_and_eq0 {e : BitVec 64} (h : e &&& 1#64 = 0#64) :
    e.toNat % 2 = 0 := by
  rw [← bv64_and1_mod2, h, BitVec.toNat_zero]

private theorem frat_i64_pow_core_wp {Γ : Env}
    (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost}
    {slotPtr exp s0 n0 d0 : Val i64} {xs : List (BitVec 64)}
    {a : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen3 : 3 ≤ xs.length) (hexp_nz : exp ≠ 0#64) (hn0nz : n0 ≠ 0#64)
    (ha : I64SlotInv s0 n0 d0 a) (hm : (array64 slotPtr xs ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (xs' : List (BitVec 64)) (m' : Mem 64),
      xs'.length = xs.length → rc = 1#64 ∨ rc = 2#64 →
      (rc = 1#64 → I64SlotInv xs'[0]! xs'[1]! xs'[2]! (a ^ BitVec.toNat exp)) →
      (array64 slotPtr xs' ⋆ R) m' → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons
          (fun (p_9 : Tup Val [i64]) =>
            Expr.group
              (fun Js => Blocks.cons
                (fun (p_10 : Tup Val [i64, i64, i64, i64, i64]) =>
                  Expr.let_
                    (op2 (.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p_10.fst) (Arg.imm 0#64))
                    fun p_11 =>
                  Expr.jnz (Arg.var p_11.fst)
                    (Expr.group
                      (fun _ => Blocks.cons
                        (fun (p : Tup Val [i64, i64]) =>
                          Expr.let_ (op1 (.sext 32 64) (Arg.imm (t := .bits 32) 1#32))
                            fun p_12 =>
                          Expr.let_ (op2 (.lshr i64) (Arg.var p_10.fst) (Arg.var p_12.fst))
                            fun p_13 =>
                          Expr.group
                            (fun _ => Blocks.cons
                              (fun (p_14 : Tup Val [i64, i64]) =>
                                Expr.jump Js.fst (Arg.var p_13.fst, Arg.var p_14.fst,
                                  Arg.var p_14.snd.fst, Arg.var p.fst, Arg.var p.snd.fst, ()))
                              Blocks.nil)
                            fun Js =>
                            Expr.let_
                              (op2 (.cmp CmpOp.ugt i64 Ty.bool) (Arg.var p_13.fst) (Arg.imm 0#64))
                              fun p =>
                            Expr.jnz (Arg.var p.fst)
                              (Expr.let_
                                 (op2 (.umulw 64) (Arg.var p_10.snd.fst) (Arg.var p_10.snd.fst))
                                 fun p =>
                               Expr.let_
                                 (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.snd.fst)
                                   (Arg.imm 0#64)) fun p_14 =>
                               Expr.jnz (Arg.var p_14.fst) (Expr.ret (Arg.imm 2#64, ()))
                                 (Expr.let_
                                    (op2 (.umulw 64) (Arg.var p_10.snd.snd.fst)
                                      (Arg.var p_10.snd.snd.fst)) fun p_15 =>
                                  Expr.let_
                                    (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p_15.snd.fst)
                                      (Arg.imm 0#64)) fun p_16 =>
                                  Expr.jnz (Arg.var p_16.fst) (Expr.ret (Arg.imm 2#64, ()))
                                    (Expr.jump Js.fst (Arg.var p.fst, Arg.var p_15.fst, ()))))
                              (Expr.jump Js.fst
                                (Arg.var p_10.snd.fst, Arg.var p_10.snd.snd.fst, ())))
                        Blocks.nil)
                      fun Js =>
                      Expr.let_ (op2 (.and i64) (Arg.var p_10.fst) (Arg.imm 1#64)) fun p =>
                      Expr.let_
                        (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (Expr.let_
                           (op2 (.umulw 64) (Arg.var p_10.snd.snd.snd.fst) (Arg.var p_10.snd.fst))
                           fun p =>
                         Expr.let_
                           (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.snd.fst) (Arg.imm 0#64))
                           fun p_12 =>
                         Expr.jnz (Arg.var p_12.fst) (Expr.ret (Arg.imm 2#64, ()))
                           (Expr.let_
                              (op2 (.umulw 64) (Arg.var p_10.snd.snd.snd.snd.fst)
                                (Arg.var p_10.snd.snd.fst)) fun p_13 =>
                            Expr.let_
                              (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p_13.snd.fst)
                                (Arg.imm 0#64)) fun p_14 =>
                            Expr.jnz (Arg.var p_14.fst) (Expr.ret (Arg.imm 2#64, ()))
                              (Expr.jump Js.fst (Arg.var p.fst, Arg.var p_13.fst, ()))))
                        (Expr.jump Js.fst
                          (Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst, ())))
                    (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                      (Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst, ())
                      fun p_12 =>
                      Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_13 =>
                      Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p_13.fst)) fun p_14 =>
                      Expr.store (Arg.var p_9.fst) (Arg.var p_14.fst)
                      (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun p_15 =>
                       Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p_15.fst)) fun p_16 =>
                       Expr.let_
                         (op2 (.udiv 64) (Arg.var p_10.snd.snd.snd.fst) (Arg.var p_12.fst))
                         fun p_17 =>
                       Expr.store (Arg.var p_17.fst) (Arg.var p_16.fst)
                       (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun p_18 =>
                        Expr.let_ (op2 (.add i64) (Arg.var slotPtr) (Arg.var p_18.fst)) fun p =>
                        Expr.let_
                          (op2 (.udiv 64) (Arg.var p_10.snd.snd.snd.snd.fst) (Arg.var p_12.fst))
                          fun p_19 =>
                        Expr.store (Arg.var p_19.fst) (Arg.var p.fst)
                          (Expr.ret (Arg.imm 1#64, ()))))))
                Blocks.nil)
              fun Js => Expr.jump Js.fst
                (Arg.var exp, Arg.var n0, Arg.var d0, Arg.imm 1#64, Arg.imm 1#64, ()))
          Blocks.nil)
        fun Js =>
        Expr.let_ (op2 (.and i64) (Arg.var exp) (Arg.imm 1#64)) fun p =>
        Expr.let_ (op2 (.cmp CmpOp.ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var s0, ()))
          (Expr.jump Js.fst (Arg.imm 0#64, ()))) m := by
  intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩
  have hSignOk : ∀ rs : BitVec 64, (rs = 0#64 ∨ rs = 1#64) →
      ((rs == 1#64) = ((s0 == 1#64) && decide (exp.toNat % 2 = 1))) → Jsign (rs, ()) m := by
    intro rs hrs hrsBool
    apply hJsign (rs, ()) m
    refine wp_while_record_pure
      (fun st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 =>
        (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, ()))
      (fun st => st.1.toNat)
      (fun st =>
        st.2.1 ≠ 0#64 ∧ st.2.2.1 ≠ 0#64 ∧ st.2.2.2.1 ≠ 0#64 ∧ st.2.2.2.2 ≠ 0#64 ∧
        ((st.2.2.2.1.toNat : Rat) / st.2.2.2.2.toNat) *
          ((st.2.1.toNat : Rat) / st.2.2.1.toNat) ^ st.1.toNat =
          ((n0.toNat : Rat) / d0.toNat) ^ exp.toNat)
      ?_ ?_
    · intro J hJ
      exact hJ (exp, n0, d0, 1#64, 1#64)
        ⟨hn0nz, ha.1, show (1#64 : BitVec 64) ≠ 0#64 from by decide,
          show (1#64 : BitVec 64) ≠ 0#64 from by decide, by
          rw [show (1#64 : BitVec 64).toNat = 1 from rfl, show ((1 : Nat) : Rat) = 1 from rfl,
            rat_one_div_one, Rat.one_mul]⟩
    · intro J ⟨e, bn, bd, rn, rd⟩ ⟨hbn, hbd, hrn, hrd, hpowEq⟩ ih
      dsimp only [Blocks.get]
      refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
      · intro hePosB
        dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hePosB
        have hePos : 0 < e.toNat := of_decide_eq_true hePosB
        intro ⟨J1, ⟨⟩⟩ ⟨hJ1, _⟩
        have hJ1Ok : ∀ rn' rd' : BitVec 64, rn' ≠ 0#64 → rd' ≠ 0#64 →
            ((rn'.toNat : Rat) / rd'.toNat) *
              ((bn.toNat : Rat) / bd.toNat) ^ (2 * (e.toNat / 2)) =
              ((n0.toNat : Rat) / d0.toNat) ^ exp.toNat →
            J1 (rn', rd', ()) m := by
          intro rn' rd' hrn' hrd' hpow'
          apply hJ1 (rn', rd', ()) m
          refine wp_step_sext32_64 ?_
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val, Ty.hasFloat, i64, lift2]
          have hsh : e >>> ((BitVec.signExtend 64 1#32).toNat % 64) = e >>> 1 := rfl
          have he'Eq : (e >>> 1).toNat = e.toNat / 2 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have he'Lt : (e >>> 1).toNat < e.toNat := he'Eq ▸ Nat.div_lt_self hePos (by decide)
          rw [hsh]
          intro ⟨J2, ⟨⟩⟩ ⟨hJ2, _⟩
          have hJ2Ok : ∀ bn' bd' : BitVec 64, bn' ≠ 0#64 → bd' ≠ 0#64 →
              ((rn'.toNat : Rat) / rd'.toNat) *
                ((bn'.toNat : Rat) / bd'.toNat) ^ (e >>> 1).toNat =
                ((n0.toNat : Rat) / d0.toNat) ^ exp.toNat →
              J2 (bn', bd', ()) m := fun bn' bd' hbn' hbd' hpow'' =>
            hJ2 (bn', bd', ()) m
              (ih (e >>> 1, bn', bd', rn', rd') he'Lt ⟨hbn', hbd', hrn', hrd', hpow''⟩)
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _
            rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
            refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
            · intro hhiB
              dsimp only [Arg.val, CmpOp.evalBits] at hhiB
              have hbn2 := umulw_hi_eq_zero (Classical.not_not.mp (of_decide_eq_false hhiB))
              rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
              refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
              · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
              · intro hhi2B
                dsimp only [Arg.val, CmpOp.evalBits] at hhi2B
                have hbd2 := umulw_hi_eq_zero (Classical.not_not.mp (of_decide_eq_false hhi2B))
                rw [wp_jump]
                have hbn'Nz := bv64_ne_of_toNat_ne
                  (by rw [hbn2.2]
                      exact Nat.ne_of_gt
                        (Nat.mul_pos (bv64_toNat_pos_of_ne hbn) (bv64_toNat_pos_of_ne hbn)))
                have hbd'Nz := bv64_ne_of_toNat_ne
                  (by rw [hbd2.2]
                      exact Nat.ne_of_gt
                        (Nat.mul_pos (bv64_toNat_pos_of_ne hbd) (bv64_toNat_pos_of_ne hbd)))
                apply hJ2Ok (bn * bn) (bd * bd) hbn'Nz hbd'Nz
                rw [hbn2.2, hbd2.2, he'Eq, pow_step_even_rat]; exact hpow'
          · intro he'ZeroB
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at he'ZeroB
            have he'Zero : (e >>> 1).toNat = 0 :=
              Nat.eq_zero_of_not_pos (of_decide_eq_false he'ZeroB)
            rw [wp_jump]; apply hJ2Ok bn bd hbn hbd
            rw [he'Zero]
            rw [show e.toNat / 2 = 0 from he'Eq ▸ he'Zero, Nat.mul_zero] at hpow'
            exact hpow'
        refine wp_step_and_i64 ?_; refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
        · intro hoddB
          dsimp only [Arg.val, CmpOp.evalBits] at hoddB
          have hodd : e.toNat % 2 = 1 := bv64_mod2_eq1_of_and_ne0 (of_decide_eq_true hoddB)
          rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
          refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
          · intro hhi1B
            dsimp only [Arg.val, CmpOp.evalBits] at hhi1B
            have hrn' := umulw_hi_eq_zero (Classical.not_not.mp (of_decide_eq_false hhi1B))
            rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
            refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hQ 2#64 xs m rfl (Or.inr rfl) (fun h => by cases h) hm
            · intro hhi2B
              dsimp only [Arg.val, CmpOp.evalBits] at hhi2B
              have hrd' := umulw_hi_eq_zero (Classical.not_not.mp (of_decide_eq_false hhi2B))
              rw [wp_jump]
              have hrn'Nz := bv64_ne_of_toNat_ne
                (by rw [hrn'.2]
                    exact Nat.ne_of_gt
                      (Nat.mul_pos (bv64_toNat_pos_of_ne hrn) (bv64_toNat_pos_of_ne hbn)))
              have hrd'Nz := bv64_ne_of_toNat_ne
                (by rw [hrd'.2]
                    exact Nat.ne_of_gt
                      (Nat.mul_pos (bv64_toNat_pos_of_ne hrd) (bv64_toNat_pos_of_ne hbd)))
              apply hJ1Ok (rn * bn) (rd * bd) hrn'Nz hrd'Nz
              rw [hrn'.2, hrd'.2, ← rat_div_mul_nat rn.toNat rd.toNat bn.toNat bd.toNat,
                Rat.mul_assoc, Rat.mul_comm ((bn.toNat : Rat) / bd.toNat) _,
                ← Rat.pow_succ, ← hodd, Nat.div_add_mod e.toNat 2]
              exact hpowEq
        · intro hevenB
          dsimp only [Arg.val, CmpOp.evalBits] at hevenB
          have heven : e.toNat % 2 = 0 :=
            bv64_mod2_eq0_of_and_eq0 (Classical.not_not.mp (of_decide_eq_false hevenB))
          rw [wp_jump]; apply hJ1Ok rn rd hrn hrd
          have h2 : 2 * (e.toNat / 2) = e.toNat := by
            have := Nat.div_add_mod e.toNat 2; rw [heven, Nat.add_zero] at this; exact this
          rw [h2]; exact hpowEq
      · intro he0B
        dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at he0B
        have he0 : e.toNat = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false he0B)
        rw [he0, Rat.pow_zero, Rat.mul_one] at hpowEq
        refine ⟨fun p m' => m = m' ∧ p.1 = BitVec.ofNat 64 (Nat.gcd rn.toNat rd.toNat), X,
          hGcd _ m _ X ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
        rintro ⟨g, ⟨⟩⟩ m' ⟨rfl, rfl⟩
        have hg_nz := u64_gcd_ne_zero_left rn rd hrn
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 0) (by dsimp only [Arg.val]; rfl)
          (Nat.lt_of_lt_of_le (by decide) hlen3) hm fun m1 hm1 => ?_
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_; refine wp_step_udiv64 hg_nz ?_
        refine wp_store_array64 (i := 1) (by dsimp only [Arg.val]; rfl)
          (by rw [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) hlen3)
          hm1 fun m2 hm2 => ?_
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_; refine wp_step_udiv64 hg_nz ?_
        refine wp_store_array64 (i := 2) (by dsimp only [Arg.val]; rfl)
          (by rw [List.length_set, List.length_set]; exact Nat.lt_of_lt_of_le (by decide) hlen3)
          hm2 fun m3 hm3 => ?_
        rw [wp_ret]
        have haExp : a ^ exp.toNat = ratOfSigned (rs == 1#64) rn.toNat rd.toNat := by
          have hd0Pos := bv64_toNat_pos_of_ne ha.1
          have hexpPos := bv64_toNat_pos_of_ne hexp_nz
          rw [ha.2.2, ratOfSigned_pow (s0 == 1#64) hd0Pos exp.toNat,
            ite_eq_right (Nat.ne_of_gt hexpPos)]
          have hd_pos : 0 < d0.toNat ^ exp.toNat := Nat.pow_pos hd0Pos
          have hr_pos : 0 < rd.toNat := bv64_toNat_pos_of_ne hrd
          have hmag : ((n0.toNat ^ exp.toNat : Nat) : Rat) / ((d0.toNat ^ exp.toNat : Nat) : Rat) =
              ((rn.toNat : Rat) / rd.toNat) := by rw [← rat_div_pow]; exact hpowEq.symm
          unfold ratOfSigned
          rw [ite_eq_right (Nat.ne_of_gt hd_pos), ite_eq_right (Nat.ne_of_gt hr_pos), hrsBool]
          cases (s0 == 1#64) <;> cases decide (exp.toNat % 2 = 1) <;>
            simp only [Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte, rat_neg_div]
          · exact hmag
          · exact hmag
          · exact hmag
          · exact congrArg Neg.neg hmag
        have hset := set3_slot0_inv hlen3 (u64_gcd_div_slot hrs hrn hrd haExp)
        exact hQ 1#64 _ m3 hset.1 (Or.inl rfl) (fun _ => hset.2) hm3
  refine wp_step_and_i64 ?_; refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]
  have hs0_01 : s0 = 0#64 ∨ s0 = 1#64 := ha.2.1.elim Or.inl (fun h => Or.inr h.1)
  constructor
  · intro hoddB
    dsimp only [Arg.val, CmpOp.evalBits] at hoddB
    have hodd := bv64_mod2_eq1_of_and_ne0 (of_decide_eq_true hoddB)
    rw [wp_jump]; exact hSignOk s0 hs0_01 (by simp [hodd])
  · intro hevenB
    dsimp only [Arg.val, CmpOp.evalBits] at hevenB
    have heven := bv64_mod2_eq0_of_and_eq0 (Classical.not_not.mp (of_decide_eq_false hevenB))
    rw [wp_jump]; exact hSignOk 0#64 (Or.inl rfl) (by simp [heven])

public theorem frat_i64_pow_wp (Γ : Env) (hGcd : Γ.Has "frat_u64_gcd" fratU64GcdSpec) :
    ∀ xs m Q X, fratI64PowSpec xs m Q X →
      Func.wp Γ frat_i64_pow.body xs m Q X := by
  rintro ⟨slotPtr, exp, ⟨⟩⟩ m Q X ⟨xs, a, R, hlen3, haSlot, hm, hQ⟩
  dsimp only [Func.wp, frat_i64_pow, frat_i64_pow_body]
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hexp0B
    dsimp only [Arg.val, CmpOp.evalBits] at hexp0B
    rw [of_decide_eq_true hexp0B, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
      Rat.pow_zero] at hQ
    refine wp_store3_slot0 (v0 := Arg.imm 0#64) (v1 := Arg.imm 1#64) (v2 := Arg.imm 1#64)
      hlen3 hm fun m3 hm3 => ?_
    have hslot1 : I64SlotInv 0#64 1#64 1#64 1 := by
      refine ⟨by decide, Or.inl rfl, ?_⟩
      unfold ratOfSigned; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      exact rat_one_div_one.symm
    have hset := set3_slot0_inv hlen3 hslot1
    exact hQ 1#64 _ m3 hset.1 (Or.inl rfl) (fun _ => hset.2) hm3
  · intro hexpNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hexpNzB
    have hexpNz : exp ≠ 0#64 := of_decide_eq_false hexpNzB
    have h0lt : 0 < xs.length := Nat.lt_of_lt_of_le (by decide) hlen3
    have h1lt : 1 < xs.length := Nat.lt_of_lt_of_le (by decide) hlen3
    have h2lt : 2 < xs.length := Nat.lt_of_lt_of_le (by decide) hlen3
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 0) (by dsimp only [Arg.val]; rfl) h0lt hm ?_
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 1) (by dsimp only [Arg.val]; rfl) h1lt hm ?_
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 2) (by dsimp only [Arg.val]; rfl) h2lt hm ?_
    rw [getElem!_pos xs 0 h0lt, getElem!_pos xs 1 h1lt, getElem!_pos xs 2 h2lt] at haSlot
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hn0zB
      dsimp only [Arg.val, CmpOp.evalBits] at hn0zB
      have ha0 : a = 0 := by
        rw [haSlot.2.2, of_decide_eq_true hn0zB, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
          ratOfSigned_zero_num]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (bv64_toNat_pos_of_ne hexpNz))
      have hapow : a ^ exp.toNat = 0 := by rw [ha0, hk, Rat.pow_succ, Rat.mul_zero]
      rw [hapow] at hQ
      refine wp_store3_slot0 (v0 := Arg.imm 0#64) (v1 := Arg.imm 0#64) (v2 := Arg.imm 1#64)
        hlen3 hm fun m3 hm3 => ?_
      have hslot0 : I64SlotInv 0#64 0#64 1#64 0 :=
        ⟨by decide, Or.inl rfl, by rw [BitVec.toNat_zero, ratOfSigned_zero_num]⟩
      have hset := set3_slot0_inv hlen3 hslot0
      exact hQ 1#64 _ m3 hset.1 (Or.inl rfl) (fun _ => hset.2) hm3
    · intro hn0nzB
      dsimp only [Arg.val, CmpOp.evalBits] at hn0nzB
      exact frat_i64_pow_core_wp hGcd hlen3 hexpNz (of_decide_eq_false hn0nzB) haSlot hm hQ

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
