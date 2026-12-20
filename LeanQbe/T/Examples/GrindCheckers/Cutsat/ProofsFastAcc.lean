/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# FrameCalc WP Proofs for Mode 0 `i128` Accumulators (`GrindCheckers.Cutsat.ProofsFastAcc`)

Proves (`set_option framecalc.check true`, `<= std3`):
- `lia_acc128_mul_add_wp`
- `lia_acc128_finish_wp`
- `lia_acc128_finish_mod_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 0. Compact Head-Only WP & `u128` Arithmetic Combinators -/

private theorem ofNat_add_eq (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem ofNat_sub_eq {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := Int.ofNat_sub h

private theorem lt4 {a b c d : BitVec 64} {k : Nat} (hk : k < 4) : k < [a, b, c, d].length := hk

private theorem acc128Val_list4 (a0 a1 a2 a3 : BitVec 64) :
    acc128Val [a0, a1, a2, a3] 0 =
      Int.ofNat (a0.toNat + 2 ^ 64 * a1.toNat) - Int.ofNat (a2.toNat + 2 ^ 64 * a3.toNat) := rfl

private theorem u128_lt_of_hi_lt {lo1 hi1 lo2 hi2 : BitVec 64} (h : hi1.toNat < hi2.toNat) :
    lo1.toNat + 2 ^ 64 * hi1.toNat < lo2.toNat + 2 ^ 64 * hi2.toNat := by
  have h1 : lo1.toNat + 2 ^ 64 * hi1.toNat < 2 ^ 64 * (hi1.toNat + 1) := by
    rw [Nat.mul_succ, Nat.add_comm (2 ^ 64 * hi1.toNat)]
    exact Nat.add_lt_add_right lo1.isLt _
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_left (2 ^ 64) h) (Nat.le_add_left _ _))

private theorem wp_step_umulw64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    (hk : ∀ plo phi : BitVec 64,
      plo = a.val * b.val → phi = BitVec.ofNat 64 (a.val.toNat * b.val.toNat / 2 ^ 64) →
      wp Γ Q X (k (plo, phi, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.umulw 64) (a, b, ())) k) m := by
  rw [wp_let_umulw_eq]; exact hk _ _ rfl rfl

private theorem wp_step_addc64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {c : Arg Val .bool} {k : Tup Val [i64, .bool] → Expr Val Cont rs}
    (hk : ∀ s co, s = a.val + b.val + BitVec.ofNat 64 c.val.toNat →
      co = decide (2 ^ 64 ≤ a.val.toNat + b.val.toNat + c.val.toNat) →
      wp Γ Q X (k (s, co, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.addc 64) (a, b, c, ())) k) m := by
  rw [wp_let_addc_eq]; exact hk _ _ rfl rfl

private theorem wp_step_subb64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {c : Arg Val .bool} {k : Tup Val [i64, .bool] → Expr Val Cont rs}
    (hk : ∀ d bo, d = a.val - b.val - BitVec.ofNat 64 c.val.toNat →
      bo = decide (a.val.toNat < b.val.toNat + c.val.toNat) →
      wp Γ Q X (k (d, bo, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.subb 64) (a, b, c, ())) k) m := by
  rw [wp_let_subb_eq]; exact hk _ _ rfl rfl

private theorem wp_step_urem64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : wp Γ Q X (k (a.val % b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.urem 64) (a, b, ())) k) m := by
  rw [wp_let_urem_eq]; exact ⟨hb, hk⟩

private theorem wp_jnz_bool {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Bool} {t e : Expr Val Cont rs}
    (ht : b = true → wp Γ Q X t m) (he : b = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var b) t e) m := by
  rw [wp_jnz]; exact ⟨ht, he⟩

private theorem wp_neg_if_ne0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {flag x : BitVec 64} {body : Tup Val [i64] → Expr Val Cont [i64]} {m : Mem 64}
    (hBody : ∀ v : BitVec 64, v = (if flag ≠ 0#64 then 0#64 - x else x) →
      wp Γ Q X (body (v, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil) fun Js =>
        .let_ (opCmp .ne (.var flag) (.imm 0)) fun p =>
        .jnz (.var p.1)
          (.let_ (Op.mk (.sub i64) (.imm 0, .var x, ())) fun q => .jump Js.1 (.var q.1, ()))
          (.jump Js.1 (.var x, ()))) m :=
  gc_wp_join_tup _ _ (fun ⟨v, ()⟩ m1 => m1 = m ∧ v = if flag ≠ 0#64 then 0#64 - x else x)
    (fun ⟨v, ⟨⟩⟩ _ ⟨rfl, hv⟩ => hBody v hv)
    (fun _ hJ => wp_jnz_ne
      (fun hne => wp_step_sub_i64 (hJ (0#64 - x, ()) m ⟨rfl, (ite_eq_left hne).symm⟩))
      (fun heq => hJ (x, ()) m ⟨rfl, (ite_eq_right (fun h => h heq)).symm⟩))

private theorem wp_load4_acc {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {acc a0 a1 a2 a3 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64]}
    (hm : (array64 acc [a0, a1, a2, a3] ⋆ R) m) (hk : wp Γ Q X (k a0 a1 a2 a3) m) :
    wp Γ Q X
      (.let_ (opMul (.imm 0) (.imm 8)) fun p0 =>
       .let_ (opAdd (.var acc) (.var p0.1)) fun q0 => .load i64 (.var q0.1) fun l0 =>
       .let_ (opMul (.imm 1) (.imm 8)) fun p1 =>
       .let_ (opAdd (.var acc) (.var p1.1)) fun q1 => .load i64 (.var q1.1) fun l1 =>
       .let_ (opMul (.imm 2) (.imm 8)) fun p2 =>
       .let_ (opAdd (.var acc) (.var p2.1)) fun q2 => .load i64 (.var q2.1) fun l2 =>
       .let_ (opMul (.imm 3) (.imm 8)) fun p3 =>
       .let_ (opAdd (.var acc) (.var p3.1)) fun q3 => .load i64 (.var q3.1) fun l3 =>
         k l0 l1 l2 l3) m :=
  wp_load_imm 0 (lt4 (by decide)) hm (wp_load_imm 1 (lt4 (by decide)) hm
    (wp_load_imm 2 (lt4 (by decide)) hm (wp_load_imm 3 (lt4 (by decide)) hm hk)))

private theorem wp_acc128_cmp_branch {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {plo phi nlo nhi : BitVec 64} {posBody negBody : Tup Val [] → Expr Val Cont [i64]}
    (hPos : nlo.toNat + 2 ^ 64 * nhi.toNat ≤ plo.toNat + 2 ^ 64 * phi.toNat →
      wp Γ Q X (posBody ()) m)
    (hNeg : plo.toNat + 2 ^ 64 * phi.toNat ≤ nlo.toNat + 2 ^ 64 * nhi.toNat →
      wp Γ Q X (negBody ()) m) :
    wp Γ Q X
      (.group (sig := [[]]) (fun _ => Blocks.cons posBody Blocks.nil) fun Js =>
        .let_ (opCmp .ugt (.var phi) (.var nhi)) fun p1 =>
        .jnz (.var p1.1) (.jump Js.1 ())
          (.group (sig := [[]]) (fun _ => Blocks.cons negBody Blocks.nil) fun Js1 =>
            .let_ (opCmp .eq (.var phi) (.var nhi)) fun p2 =>
            .jnz (.var p2.1)
              (.let_ (opCmp .uge (.var plo) (.var nlo)) fun p3 =>
                .jnz (.var p3.1) (.jump Js.1 ()) (.jump Js1.1 ()))
              (.jump Js1.1 ()))) m := by
  refine gc_wp_join_tup _ _
    (fun _ m' => m' = m ∧ nlo.toNat + 2 ^ 64 * nhi.toNat ≤ plo.toNat + 2 ^ 64 * phi.toNat)
    (fun _ _ ⟨rfl, h⟩ => hPos h) fun _ hJp => wp_jnz_ugt
    (fun hgt => hJp () m ⟨rfl, Nat.le_of_lt (u128_lt_of_hi_lt hgt)⟩) fun hle =>
    gc_wp_join_tup _ _
      (fun _ m' => m' = m ∧ plo.toNat + 2 ^ 64 * phi.toNat ≤ nlo.toNat + 2 ^ 64 * nhi.toNat)
      (fun _ _ ⟨rfl, h⟩ => hNeg h) (fun _ hJn => wp_jnz_eq
        (fun heq => by
          have hhi : phi = nhi := heq
          exact wp_jnz_uge
            (fun hge => hJp () m ⟨rfl, hhi ▸ Nat.add_le_add_right hge _⟩)
            (fun hlt => hJn () m ⟨rfl, hhi ▸ Nat.add_le_add_right (Nat.le_of_lt hlt) _⟩))
        (fun hne => hJn () m ⟨rfl, Nat.le_of_lt (u128_lt_of_hi_lt
          (Nat.lt_of_le_of_ne hle fun h => hne (BitVec.eq_of_toNat_eq h)))⟩))

/-! ## 1. `lia_acc128_mul_add_wp` -/

private theorem add128_no_ovf_eq (lo hi plo phi slo shi : BitVec 64) (c1 : Bool)
    (hslo : slo = lo + plo + BitVec.ofNat 64 (Bool.toNat false))
    (hc1 : c1 = decide (2 ^ 64 ≤ lo.toNat + plo.toNat + 0))
    (hshi : shi = hi + phi + BitVec.ofNat 64 c1.toNat)
    (hnc2 : decide (2 ^ 64 ≤ hi.toNat + phi.toNat + c1.toNat) = false) :
    slo.toNat + 2 ^ 64 * shi.toNat =
      (lo.toNat + 2 ^ 64 * hi.toNat) + (plo.toNat + 2 ^ 64 * phi.toNat) := by
  subst hslo hc1 hshi
  have h1 := bv64_addc_eq lo plo false
  have h2 := bv64_addc_eq hi phi (decide (2 ^ 64 ≤ lo.toNat + plo.toNat + 0))
  rw [Bool.toNat_false, Nat.add_zero] at h1
  rw [hnc2, Bool.toNat_false, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h2
  rw [Bool.toNat_false, Nat.add_zero]
  change (lo + plo + 0#64).toNat + 2 ^ 64 * _ = _
  rw [h2, Nat.mul_add, Nat.mul_add, Nat.add_comm (2 ^ 64 * hi.toNat + 2 ^ 64 * phi.toNat),
    ← Nat.add_assoc, Nat.add_comm (lo + plo + 0#64).toNat, Nat.mul_comm (2 ^ 64), h1,
    Nat.add_assoc lo.toNat, Nat.add_left_comm plo.toNat, ← Nat.add_assoc]

private theorem bv64_signed_mul_cases (w a : BitVec 64)
    (hneW : w ≠ 0x8000000000000000#64) (hneA : a ≠ 0x8000000000000000#64) :
    let wneg := w >>> 63#64; let aneg := a >>> 63#64
    let wmag := if wneg ≠ 0#64 then 0#64 - w else w
    let amag := if aneg ≠ 0#64 then 0#64 - a else a
    ((wneg ^^^ aneg) * 2#64 = 0#64 ∨ (wneg ^^^ aneg) * 2#64 = 2#64) ∧
    w.toInt * a.toInt =
      if (wneg ^^^ aneg) * 2#64 = 0#64 then Int.ofNat (wmag.toNat * amag.toNat)
      else -Int.ofNat (wmag.toNat * amag.toNat) := by
  have ⟨hwNeg, _, hwInt⟩ := bv64_signed_mag w hneW
  have ⟨haNeg, _, haInt⟩ := bv64_signed_mag a hneA
  dsimp only; rw [hwInt, haInt]
  have h1ne0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h2ne0 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  rcases hwNeg with h1 | h1 <;> rcases haNeg with h2 | h2 <;> rw [h1, h2]
  · refine ⟨Or.inl (by decide), ?_⟩
    simp only [↓reduceIte, ne_eq, not_true_eq_false,
      show (0#64 ^^^ 0#64 : BitVec 64) * 2#64 = 0#64 by decide]; rfl
  · refine ⟨Or.inr (by decide), ?_⟩
    simp only [↓reduceIte, h1ne0, ne_eq, not_true_eq_false, not_false_eq_true,
      show (0#64 ^^^ 1#64 : BitVec 64) * 2#64 = 2#64 by decide, h2ne0, Int.mul_neg]; rfl
  · refine ⟨Or.inr (by decide), ?_⟩
    simp only [↓reduceIte, h1ne0, ne_eq, not_true_eq_false, not_false_eq_true,
      show (1#64 ^^^ 0#64 : BitVec 64) * 2#64 = 2#64 by decide, h2ne0, Int.neg_mul]; rfl
  · refine ⟨Or.inl (by decide), ?_⟩
    simp only [↓reduceIte, h1ne0, ne_eq, not_false_eq_true,
      show (1#64 ^^^ 1#64 : BitVec 64) * 2#64 = 0#64 by decide, Int.neg_mul, Int.mul_neg,
      Int.neg_neg]; rfl

private theorem wp_acc128_add_slot {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {acc slot plo phi : BitVec 64} {as : List (BitVec 64)} {R : Mem 64 → Prop}
    (s : Nat) (hs : slot = BitVec.ofNat 64 s) (hloLt : s < as.length) (hhiLt : s + 1 < as.length)
    (hs64 : s + 1 < 2 ^ 64) (hm : (array64 acc as ⋆ R) m) (hFail : Q (0#64, ()) m)
    (hOk : ∀ slo shi m',
      slo.toNat + 2 ^ 64 * shi.toNat =
        ((as[s]'hloLt).toNat + 2 ^ 64 * (as[s + 1]'hhiLt).toNat) +
        (plo.toNat + 2 ^ 64 * phi.toNat) →
      (array64 acc ((as.set s slo).set (s + 1) shi) ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (.let_ (opMul (.var slot) (.imm 8)) fun p0 =>
       .let_ (opAdd (.var acc) (.var p0.1)) fun q0 => .load i64 (.var q0.1) fun lo =>
       .let_ (opAdd (.var slot) (.imm 1)) fun p1 =>
       .let_ (opMul (.var p1.1) (.imm 8)) fun p2 =>
       .let_ (opAdd (.var acc) (.var p2.1)) fun q1 => .load i64 (.var q1.1) fun hi =>
       .let_ (Op.mk (.addc 64) (.var lo, .var plo, .imm false, ())) fun r1 =>
       .let_ (Op.mk (.addc 64) (.var hi, .var phi, .var r1.2.1, ())) fun r2 =>
       .jnz (.var r2.2.1) (.ret (.imm 0, ()))
         (.let_ (opMul (.var slot) (.imm 8)) fun p3 =>
          .let_ (opAdd (.var acc) (.var p3.1)) fun q3 => .store (.var r1.1) (.var q3.1)
            (.let_ (opAdd (.var slot) (.imm 1)) fun p4 =>
             .let_ (opMul (.var p4.1) (.imm 8)) fun p5 =>
             .let_ (opAdd (.var acc) (.var p5.1)) fun q4 =>
               .store (.var r2.1) (.var q4.1) (.ret (.imm 1, ()))))) m := by
  have hsn : slot.toNat = s := hs ▸ toNat_ofNat_lt64 (Nat.lt_trans (Nat.lt_succ_self s) hs64)
  have ha0 : acc + slot * 8#64 = acc + BitVec.ofNat 64 (8 * s) := addr_mul8 acc slot s hsn
  have ha1 : acc + (slot + 1#64) * 8#64 = acc + BitVec.ofNat 64 (8 * (s + 1)) :=
    addr_mul8 acc (slot + 1#64) (s + 1) (hsn ▸ bv64_add1_toNat slot (hsn.symm ▸ hs64))
  exact wp_mul_add (wp_load_array64 ha0 hloLt hm
    (wp_add_mul_add (wp_load_array64 ha1 hhiLt hm
      (wp_step_addc64 fun slo c1 hslo hc1 => wp_step_addc64 fun shi c2 hshi hc2 =>
        wp_jnz_bool (fun _ => hFail) fun hnc2 =>
          wp_mul_add (wp_store_array64 ha0 hloLt hm fun m1 hm1 =>
            wp_add_mul_add (wp_store_array64 ha1 (set_lt hhiLt) hm1 fun m2 hm2 =>
              hOk slo shi m2
                (add128_no_ovf_eq _ _ plo phi slo shi c1 hslo hc1 hshi (hc2 ▸ hnc2)) hm2))))))

/-- WP proof for `lia_acc128_mul_add(acc, w, a)`. -/
public theorem lia_acc128_mul_add_wp (Γ : Env) :
    ∀ xs m Q X, liaAcc128MulAddSpec xs m Q X → Func.wp Γ lia_acc128_mul_add_body xs m Q X := by
  rintro ⟨acc, w, a, ⟨⟩⟩ m Q X ⟨as, R, hlen, hm, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  have hFail : Q (0#64, ()) m :=
    hQ 0#64 [a0, a1, a2, a3] m (Or.inl rfl) rfl hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_acc128_mul_add_body]
  refine wp_jnz_eq (fun _ => hFail) fun hneW => wp_jnz_eq (fun _ => hFail) fun hneA =>
    wp_step_lshr_i64 (wp_neg_if_ne0 fun wmag hwmag => wp_step_lshr_i64
      (wp_neg_if_ne0 fun amag hamag => wp_step_umulw64 fun plo phi hplo hphi =>
        wp_step_xor_i64 (wp_step_mul_i64 ?_)))
  have ⟨hslot, hmul⟩ := bv64_signed_mul_cases w a hneW hneA
  have hmulSplit : plo.toNat + 2 ^ 64 * phi.toNat = wmag.toNat * amag.toNat := by
    have hlt : wmag.toNat * amag.toNat / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' wmag.isLt amag.isLt)
    rw [hplo, hphi]; dsimp only [Arg.val]
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.add_comm]
    exact Nat.div_add_mod _ _
  rcases hslot with h0 | h2
  · refine wp_acc128_add_slot 0 h0 (lt4 (by decide)) (lt4 (by decide)) (by decide)
      hm hFail fun slo shi m' hadd hm' => hQ 1#64 _ m' (Or.inr rfl) rfl hm' fun _ => ?_
    change slo.toNat + 2 ^ 64 * shi.toNat =
      a0.toNat + 2 ^ 64 * a1.toNat + (plo.toNat + 2 ^ 64 * phi.toNat) at hadd
    change acc128Val [slo, shi, a2, a3] 0 = _
    rw [hmul, ite_eq_left h0, acc128Val_list4, acc128Val_list4, hadd, hmulSplit, hwmag, hamag,
      ofNat_add_eq (a0.toNat + 2 ^ 64 * a1.toNat), Int.sub_eq_add_neg, Int.add_right_comm,
      ← Int.sub_eq_add_neg]
    rfl
  · refine wp_acc128_add_slot 2 h2 (lt4 (by decide)) (lt4 (by decide)) (by decide)
      hm hFail fun slo shi m' hadd hm' => hQ 1#64 _ m' (Or.inr rfl) rfl hm' fun _ => ?_
    change slo.toNat + 2 ^ 64 * shi.toNat =
      a2.toNat + 2 ^ 64 * a3.toNat + (plo.toNat + 2 ^ 64 * phi.toNat) at hadd
    change acc128Val [a0, a1, slo, shi] 0 = _
    rw [hmul, ite_eq_right (by rw [h2]; decide), acc128Val_list4, acc128Val_list4, hadd, hmulSplit,
      hwmag, hamag, ofNat_add_eq (a2.toNat + 2 ^ 64 * a3.toNat), Int.sub_eq_add_neg, Int.neg_add,
      ← Int.add_assoc, ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]
    rfl

/-! ## 2. `lia_acc128_finish_wp` & `lia_acc128_finish_mod_wp` -/

private theorem sub128_dlo_eq (plo phi nlo nhi dlo dhi : BitVec 64) (b1 : Bool)
    (hge : nlo.toNat + 2 ^ 64 * nhi.toNat ≤ plo.toNat + 2 ^ 64 * phi.toNat)
    (hdlo : dlo = plo - nlo - BitVec.ofNat 64 (Bool.toNat false))
    (hb1 : b1 = decide (plo.toNat < nlo.toNat + 0))
    (hdhi : dhi = phi - nhi - BitVec.ofNat 64 b1.toNat) (hdhi0 : dhi = 0#64) :
    dlo.toNat = (plo.toNat + 2 ^ 64 * phi.toNat) - (nlo.toNat + 2 ^ 64 * nhi.toNat) := by
  subst hdlo hb1 hdhi
  have h1 := bv64_subb_eq plo nlo false
  have h2 := bv64_subb_eq phi nhi (decide (plo.toNat < nlo.toNat + 0))
  have hb2 : decide (phi.toNat < nhi.toNat +
      Bool.toNat (decide (plo.toNat < nlo.toNat + 0))) = false := by
    rw [decide_eq_false_iff_not, Nat.not_lt]
    by_cases hlt : plo.toNat < nlo.toNat
    · rw [Nat.add_zero, decide_eq_true hlt, Bool.toNat_true]
      exact Nat.gt_of_not_le fun hle =>
        Nat.not_lt_of_ge hge (Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_left _ hle))
    · rw [Nat.add_zero, decide_eq_false hlt, Bool.toNat_false, Nat.add_zero]
      exact Nat.le_of_not_lt fun hlt2 => Nat.not_lt_of_ge hge (u128_lt_of_hi_lt hlt2)
  rw [hb2, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at h2
  rw [Bool.toNat_false, Nat.add_zero] at h1
  rw [Bool.toNat_false]
  have hdhiN : (phi - nhi - BitVec.ofNat 64 (decide (plo.toNat < nlo.toNat + 0)).toNat).toNat = 0 :=
    by rw [hdhi0]; rfl
  let b1 := (decide (plo.toNat < nlo.toNat + 0)).toNat
  have h2' : nhi.toNat + b1 = phi.toNat := by
    change (phi - nhi - BitVec.ofNat 64 b1).toNat + nhi.toNat + b1 = phi.toNat at h2
    rwa [hdhiN, Nat.zero_add] at h2
  apply Nat.eq_sub_of_add_eq
  change (plo - nlo - 0#64).toNat + (nlo.toNat + 2 ^ 64 * nhi.toNat) = _
  apply Nat.add_right_cancel (m := 2 ^ 64 * b1)
  calc
    _ = ((plo - nlo - 0#64).toNat + nlo.toNat) + 2 ^ 64 * (nhi.toNat + b1) := by
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_assoc _ (2 ^ 64 * nhi.toNat)]
    _ = (plo.toNat + b1 * 2 ^ 64) + 2 ^ 64 * phi.toNat := by rw [h1, h2']
    _ = plo.toNat + 2 ^ 64 * phi.toNat + 2 ^ 64 * b1 := by rw [Nat.mul_comm b1, Nat.add_right_comm]

private theorem wp_sub128_guard {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {lo1 hi1 lo2 hi2 : BitVec 64} {k : Tup Val [i64, .bool] → Expr Val Cont [i64]}
    (hge : lo2.toNat + 2 ^ 64 * hi2.toNat ≤ lo1.toNat + 2 ^ 64 * hi1.toNat)
    (hFail : Q (0#64, ()) m)
    (hk : ∀ dlo b1,
      dlo.toNat = (lo1.toNat + 2 ^ 64 * hi1.toNat) - (lo2.toNat + 2 ^ 64 * hi2.toNat) →
      wp Γ Q X (k (dlo, b1, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.subb 64) (.var lo1, .var lo2, .imm false, ())) fun r1 =>
       .let_ (Op.mk (.subb 64) (.var hi1, .var hi2, .var r1.2.1, ())) fun r2 =>
       .let_ (opCmp .ne (.var r2.1) (.imm 0)) fun p =>
       .jnz (.var p.1) (.ret (.imm 0, ())) (k r1)) m := by
  refine wp_step_subb64 fun dlo b1 hdlo hb1 => wp_step_subb64 fun dhi _ hdhi _ =>
    wp_jnz_ne (fun _ => hFail) fun hdhi0 =>
      hk dlo b1 (sub128_dlo_eq lo1 hi1 lo2 hi2 dlo dhi b1 hge hdlo hb1 hdhi hdhi0)

/-- WP proof for `lia_acc128_finish(acc, out_p)`. -/
public theorem lia_acc128_finish_wp (Γ : Env) :
    ∀ xs m Q X, liaAcc128FinishSpec xs m Q X → Func.wp Γ lia_acc128_finish_body xs m Q X := by
  rintro ⟨acc, outP, ⟨⟩⟩ m Q X ⟨as, v0, R, hlen, hm, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  have hFail : Q (0#64, ()) m := hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_acc128_finish_body]
  refine wp_load4_acc (sep2_1 hm) (wp_acc128_cmp_branch (fun hge => ?_) (fun hge => ?_))
  · refine wp_sub128_guard hge hFail fun dlo _ hdlo =>
      wp_jnz_uge (fun _ => hFail) fun hlt => wp_store_cell64 (sep2_2 hm) fun m' hm' =>
        hQ 1#64 dlo m' (Or.inr rfl) (sep2_2_back hm') fun _ => by
          rw [bv64_toInt_of_lt_pow63 dlo hlt, hdlo, ofNat_sub_eq hge]; rfl
  · refine wp_sub128_guard hge hFail fun dlo _ hdlo =>
      wp_jnz_uge (fun _ => hFail) fun hlt => wp_step_sub_i64
        (wp_store_cell64 (sep2_2 hm) fun m' hm' =>
          hQ 1#64 (0#64 - dlo) m' (Or.inr rfl) (sep2_2_back hm') fun _ => by
            rw [bv64_neg_mag_toInt dlo hlt, hdlo, ofNat_sub_eq hge, Int.neg_sub]; rfl)

private theorem finish_mod_pos_post (a0 a1 a2 a3 d dlo : BitVec 64)
    (hdPos : 0 < d.toNat) (hdLt : d.toNat < 2 ^ 63)
    (hge : a2.toNat + 2 ^ 64 * a3.toNat ≤ a0.toNat + 2 ^ 64 * a1.toNat)
    (hdlo : dlo.toNat = (a0.toNat + 2 ^ 64 * a1.toNat) - (a2.toNat + 2 ^ 64 * a3.toNat)) :
    0 < d.toNat ∧ d.toNat < 2 ^ 63 ∧
    (dlo % d).toInt = (acc128Val [a0, a1, a2, a3] 0).emod (Int.ofNat d.toNat) ∧
    (dlo % d).toNat < d.toNat := by
  have hrem : (dlo % d).toNat = dlo.toNat % d.toNat := BitVec.toNat_umod
  have hremLt : (dlo % d).toNat < d.toNat := hrem ▸ Nat.mod_lt _ hdPos
  refine ⟨hdPos, hdLt, ?_, hremLt⟩
  rw [bv64_toInt_of_lt_pow63 _ (Nat.lt_trans hremLt hdLt), hrem, acc128Val_list4,
    ← ofNat_sub_eq hge, ← hdlo]; rfl

private theorem finish_mod_neg_post (a0 a1 a2 a3 d dlo : BitVec 64)
    (hdPos : 0 < d.toNat) (hdLt : d.toNat < 2 ^ 63)
    (hge : a0.toNat + 2 ^ 64 * a1.toNat ≤ a2.toNat + 2 ^ 64 * a3.toNat)
    (hdlo : dlo.toNat = (a2.toNat + 2 ^ 64 * a3.toNat) - (a0.toNat + 2 ^ 64 * a1.toNat)) :
    (dlo % d = 0#64 → 0 < d.toNat ∧ d.toNat < 2 ^ 63 ∧
      (0#64 : BitVec 64).toInt = (acc128Val [a0, a1, a2, a3] 0).emod (Int.ofNat d.toNat) ∧
      (0#64 : BitVec 64).toNat < d.toNat) ∧
    (dlo % d ≠ 0#64 → 0 < d.toNat ∧ d.toNat < 2 ^ 63 ∧
      (d - dlo % d).toInt = (acc128Val [a0, a1, a2, a3] 0).emod (Int.ofNat d.toNat) ∧
      (d - dlo % d).toNat < d.toNat) := by
  have hval : acc128Val [a0, a1, a2, a3] 0 = -Int.ofNat dlo.toNat := by
    rw [acc128Val_list4, hdlo, ofNat_sub_eq hge, Int.neg_sub]
  have hrem : (dlo % d).toNat = dlo.toNat % d.toNat := BitVec.toNat_umod
  rw [hval, neg_emod_eq dlo.toNat d.toNat hdPos]
  refine ⟨fun hr0 => ?_, fun hrne => ?_⟩
  · have hm0 : dlo.toNat % d.toNat = 0 := by rw [← hrem, hr0]; rfl
    rw [ite_eq_left hm0]; exact ⟨hdPos, hdLt, rfl, hdPos⟩
  · have hmNe : dlo.toNat % d.toNat ≠ 0 := fun hc => hrne (BitVec.eq_of_toNat_eq (hrem.trans hc))
    have hdiff : (d - dlo % d).toNat = d.toNat - dlo.toNat % d.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hrem ▸ Nat.le_of_lt (Nat.mod_lt _ hdPos))),
        hrem]
    have hdiffLt : (d - dlo % d).toNat < d.toNat :=
      hdiff ▸ Nat.sub_lt hdPos (Nat.pos_of_ne_zero hmNe)
    rw [ite_eq_right hmNe]
    exact ⟨hdPos, hdLt, by rw [bv64_toInt_of_lt_pow63 _ (Nat.lt_trans hdiffLt hdLt), hdiff],
      hdiffLt⟩

/-- WP proof for `lia_acc128_finish_mod(acc, d, out_p)`. -/
public theorem lia_acc128_finish_mod_wp (Γ : Env) :
    ∀ xs m Q X, liaAcc128FinishModSpec xs m Q X →
      Func.wp Γ lia_acc128_finish_mod_body xs m Q X := by
  rintro ⟨acc, d, outP, ⟨⟩⟩ m Q X ⟨as, v0, R, hlen, hm, hQ⟩
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen)
  have hFail : Q (0#64, ()) m := hQ 0#64 v0 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_acc128_finish_mod_body]
  refine wp_jnz_eq (fun _ => hFail) fun hdNe0 => wp_jnz_uge (fun _ => hFail) fun hdLt => ?_
  have hdPos : 0 < d.toNat := bv64_pos_of_ne0 hdNe0
  refine wp_load4_acc (sep2_1 hm) (wp_acc128_cmp_branch (fun hge => ?_) (fun hge => ?_))
  · refine wp_sub128_guard hge hFail fun dlo _ hdlo =>
      wp_step_urem64 hdNe0 (wp_store_cell64 (sep2_2 hm) fun m' hm' =>
        hQ 1#64 _ m' (Or.inr rfl) (sep2_2_back hm') fun _ =>
          finish_mod_pos_post a0 a1 a2 a3 d dlo hdPos hdLt hge hdlo)
  · refine wp_sub128_guard hge hFail fun dlo _ hdlo =>
      wp_step_urem64 hdNe0 (gc_wp_join_tup _ _ (fun ⟨v, ()⟩ m' => m' = m ∧
        (0 < d.toNat ∧ d.toNat < 2 ^ 63 ∧
          v.toInt = (acc128Val [a0, a1, a2, a3] 0).emod (Int.ofNat d.toNat) ∧ v.toNat < d.toNat))
        (fun ⟨_, ⟨⟩⟩ _ ⟨rfl, hpost⟩ => wp_store_cell64 (sep2_2 hm) fun m' hm' =>
          hQ 1#64 _ m' (Or.inr rfl) (sep2_2_back hm') fun _ => hpost)
        (fun _ hJ =>
          let ⟨hZ, hNz⟩ := finish_mod_neg_post a0 a1 a2 a3 d dlo hdPos hdLt hge hdlo
          wp_jnz_eq (fun hr0 => hJ (0#64, ()) m ⟨rfl, hZ hr0⟩)
            (fun hrne => wp_step_sub_i64 (hJ _ m ⟨rfl, hNz hrne⟩))))

end LeanQbe.T.Examples.GrindCheckers.Cutsat
