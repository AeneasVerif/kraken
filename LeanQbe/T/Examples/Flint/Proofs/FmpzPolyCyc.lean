/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcd
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proof for FLINT `fmpz_poly_cyclotomic` (`Flint/Proofs/FmpzPolyCyc.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for function `29` (`fmpz_poly_cyclotomic`) using FLINT's squarefree-radical inflation algorithm
and our verified `cyclotomicPhi_*` family in `FmpzPolyAlgMath.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Elementary Prime-Factorization & Cyclotomic Step Lemmas -/

theorem euclid_prime_of_no_small_dvd {p : Nat} (hp : 1 < p)
    (hmin : ∀ q, 1 < q → q < p → ¬ q ∣ p) :
    ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  intro a b hab
  have hgcd : ∀ x : Nat, Nat.gcd p x = 1 ∨ p ∣ x := by
    intro x
    have hdvd : Nat.gcd p x ∣ p := Nat.gcd_dvd_left p x
    have hle : Nat.gcd p x ≤ p := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < Nat.gcd p x := Nat.gcd_pos_of_pos_left x (by omega)
    by_cases h1 : Nat.gcd p x = 1
    · exact Or.inl h1
    · by_cases hlt : Nat.gcd p x < p
      · exact absurd hdvd (hmin (Nat.gcd p x) (by omega) hlt)
      · have heq : Nat.gcd p x = p := by omega
        exact Or.inr (heq ▸ Nat.gcd_dvd_right p x)
  rcases hgcd a with hcop | hda
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hcop hab)
  · exact Or.inl hda

theorem prime_of_least_divisor {m p : Nat} (hp : 1 < p) (hpm : p ∣ m)
    (hno : ∀ q, 1 < q → q < p → ¬ q ∣ m) :
    ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b :=
  euclid_prime_of_no_small_dvd hp fun q hq1 hqp hqpDvd =>
    hno q hq1 hqp (Nat.dvd_trans hqpDvd hpm)

theorem prime_of_gt_sqrt {m p : Nat} (hm : 1 < m) (hp : 1 ≤ p) (hgt : m / p < p)
    (hno : ∀ q, 1 < q → q < p → ¬ q ∣ m) :
    ∀ a b : Nat, m ∣ a * b → m ∣ a ∨ m ∣ b := by
  apply euclid_prime_of_no_small_dvd hm
  intro q hq1 hqm hqd
  by_cases hqp : q < p
  · exact hno q hq1 hqp hqd
  · obtain ⟨k, hk⟩ := hqd
    have hk1 : 1 < k := by
      cases k with
      | zero => simp at hk; omega
      | succ k' =>
        cases k' with
        | zero => simp at hk; omega
        | succ _ => omega
    have hkp : k < p := by
      have h1 : m < p * p := by
        have hdm := Nat.div_add_mod m p
        have hml : m % p < p := Nat.mod_lt m (by omega)
        have h2 : m / p + 1 ≤ p := by omega
        have h3 : (m / p + 1) * p ≤ p * p := Nat.mul_le_mul_right p h2
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m / p) p] at h3; omega
      exact Nat.lt_of_not_ge fun hge => by
        have : p * p ≤ q * k := Nat.mul_le_mul (by omega) hge
        omega
    exact hno k hk1 hkp ⟨q, by rw [Nat.mul_comm]; exact hk⟩

theorem cyclotomic_step_eq {rad p : Nat} {Qp : FmpzPoly}
    (hrad : 1 ≤ rad) (hp : 1 < p)
    (hpr : ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b) (hndvd : ¬ p ∣ rad)
    (hQnorm : zPolyIsNormal Qp)
    (hmul : zPolyMul Qp (cyclotomicPhi rad) = zPolyInflate (cyclotomicPhi rad) p) :
    Qp = cyclotomicPhi (rad * p) := by
  have hphi := cyclotomicPhi_mul_prime_not_dvd hp hpr hrad hndvd
  have hradNe : zPolyNormalise (cyclotomicPhi rad) ≠ [] := by
    rw [← (cyclotomicPhi_props rad hrad).1.1]; exact (cyclotomicPhi_props rad hrad).1.2.1
  have hEq : zPolyMul Qp (cyclotomicPhi rad) =
      zPolyMul (cyclotomicPhi (p * rad)) (cyclotomicPhi rad) := hmul.trans hphi.symm
  have hcan := zPolyMul_cancel_right hradNe hEq
  rw [← hQnorm, ← (cyclotomicPhi_props (p * rad) (Nat.mul_pos (by omega) hrad)).1.1,
    Nat.mul_comm p rad] at hcan
  exact hcan

theorem cyclotomic_inflate_len_bound {rad p n : Nat} (hrad : 1 ≤ rad) (hle : rad * p ≤ n) :
    ((cyclotomicPhi rad).length - 1) * p + 1 ≤ n + 1 := by
  have hlen := cyclotomicPhi_length_le hrad
  by_cases hr1 : rad = 1
  · subst hr1; rw [cyclotomicPhi_one]; simp at hle ⊢; omega
  · have hdeg : (cyclotomicPhi rad).length - 1 ≤ rad := by omega
    have hmul : ((cyclotomicPhi rad).length - 1) * p ≤ rad * p := Nat.mul_le_mul_right p hdeg
    omega

end

/-! ## 2. Private AST Builders & Modular WP Helpers -/

private abbrev cycAlloc6Expr (arena savedTop capBv : BitVec 64)
    (onOk : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
            Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 24, ()) fun pCur =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 24, ()) fun pExp =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 24, ()) fun pNxt =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var capBv, Arg.imm 8, ()) } fun sCb =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var sCb.1, ()) fun pCb =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var capBv, Arg.imm 8, ()) } fun sEb =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var sEb.1, ()) fun pEb =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var capBv, Arg.imm 8, ()) } fun sNb =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var sNb.1, ()) fun pNb =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jFail =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var pCur.1, Arg.imm 0, ()) } fun b1 =>
  .jnz (Arg.var b1.1) (.jump jFail.1 ())
    (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var pExp.1, Arg.imm 0, ()) } fun b2 =>
     .jnz (Arg.var b2.1) (.jump jFail.1 ())
       (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var pNxt.1, Arg.imm 0, ()) } fun b3 =>
        .jnz (Arg.var b3.1) (.jump jFail.1 ())
          (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var pCb.1, Arg.imm 0, ()) } fun b4 =>
           .jnz (Arg.var b4.1) (.jump jFail.1 ())
             (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var pEb.1, Arg.imm 0, ()) } fun b5 =>
              .jnz (Arg.var b5.1) (.jump jFail.1 ())
                (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var pNb.1, Arg.imm 0, ()) } fun b6 =>
                 .jnz (Arg.var b6.1) (.jump jFail.1 ())
                   (onOk pCur pExp pNxt pCb pEb pNb))))))

private theorem cyc_alloc6_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    {arena : BitVec 64} {ar1 : ArenaState} {capN : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    {onOk : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
            Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (har1 : ar1.Wf) (hcapPos : 1 ≤ capN) (hcapLt : capN < 2 ^ 58)
    (hm0 : (FlintArenaAt arena ar1 ⋆ R) m0)
    (hFail : ∀ mF, (FlintArenaAt arena ar1 ⋆ R) mF → Q (0#64, ()) mF)
    (hOk : ∀ (curP expP nxtP cbP ebP nbP : BitVec 64) (arF : ArenaState) (mF : Mem 64),
      let dCur : BitVec 64 → Prop := fun k => inRange curP 24 k ∨ inRange cbP (8 * capN) k
      let dExp : BitVec 64 → Prop := fun k => inRange expP 24 k ∨ inRange ebP (8 * capN) k
      let dNxt : BitVec 64 → Prop := fun k => inRange nxtP 24 k ∨ inRange nbP (8 * capN) k
      ArenaFrameInv ar1 arF (fun k => dCur k ∨ dExp k ∨ dNxt k) →
      (FlintArenaAt arena arF ⋆ region curP 24 ⋆ region expP 24 ⋆ region nxtP 24 ⋆
       region cbP (8 * capN) ⋆ region ebP (8 * capN) ⋆ region nbP (8 * capN) ⋆
       MemDom ar1.retired ⋆ R) mF →
      wp Γ Q X (onOk (curP, ()) (expP, ()) (nxtP, ()) (cbP, ()) (ebP, ()) (nbP, ())) mF) :
    wp Γ Q X (cycAlloc6Expr arena (BitVec.ofNat 64 ar1.top) (BitVec.ofNat 64 capN) onOk) m0 := by
  have hcapNat : (BitVec.ofNat 64 capN).toNat = capN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul8 : (BitVec.ofNat 64 capN * 8).toNat = 8 * capN := by
    rw [BitVec.toNat_mul, hcapNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have h24N : (24 : BitVec 64).toNat = 24 := rfl
  have h24al : (((if 24 = 0 then 8 else 24) + 7) / 8) * 8 = 24 := rfl
  have hsz8C : (((if 8 * capN = 0 then 8 else 8 * capN) + 7) / 8) * 8 = 8 * capN := by
    split <;> omega
  have hstep := fun {arA : ArenaState} {D : BitVec 64 → Prop} {mA : Mem 64}
      {P1 : Mem 64 → Prop} {sz : BitVec 64} (hI : ArenaFrameInv ar1 arA D)
      (hmA : (FlintArenaAt arena arA ⋆ MemDom D ⋆ P1) mA)
      {K : BitVec 64 → Mem 64 → Prop}
      (hK : ∀ p mB arB,
        let al := (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8
        arB = (if p = 0#64 then arA else arA.bump al) →
        ArenaFrameInv ar1 arB
          (fun k => D k ∨ (if p = 0#64 then fun _ => False else inRange p al) k) →
        (p = 0#64 ∨ p = arA.bufPtr + BitVec.ofNat 64 arA.top) →
        (FlintArenaAt arena arB ⋆
          MemDom (fun k => D k ∨ (if p = 0#64 then fun _ => False else inRange p al) k) ⋆
          P1) mB →
        K p mB) =>
    (⟨arA, MemDom D ⋆ P1, hI.1, by framecalc using hmA, fun p mB hR => by
      have hR' : (p = 0#64 ∧ (FlintArenaAt arena arA ⋆ MemDom D ⋆ P1) mB) ∨
          (p = arA.bufPtr + BitVec.ofNat 64 arA.top ∧ p ≠ 0#64 ∧
           (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8 ≤ arA.cap - arA.top ∧
           (arA.bump ((((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8)).Wf ∧
           arA.Extends (arA.bump ((((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8)) ∧
           (FlintArenaAt arena (arA.bump ((((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8)) ⋆
            region p ((((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8) ⋆
            MemDom D ⋆ P1) mB) := by
        rcases hR with ⟨h0, h1⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
        · exact Or.inl ⟨h0, by framecalc using h1⟩
        · exact Or.inr ⟨h1, h2, h3, h4, h5, by framecalc using h6⟩
      obtain ⟨hIn, hmB⟩ := arena_alloc_track hI hR'
      have hmM := memDom_merge (m := mB) (by framecalc using hmB)
      have hpOr : p = 0#64 ∨ p = arA.bufPtr + BitVec.ofNat 64 arA.top := by
        rcases hR' with ⟨h0, _⟩ | ⟨hpeq, _⟩
        · exact Or.inl h0
        · exact Or.inr hpeq
      exact hK p mB _ rfl hIn hpOr (by framecalc using hmM)⟩ :
      fmpzPolyArenaAllocSpec (arena, sz, ()) mA (fun (p, ()) mB => K p mB) X)
  have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar1) hm0
  have h0Inv := arenaFrameInv_init har1
  have hmFrm0 : (FlintArenaAt arena ar1.clearRetired ⋆ MemDom (fun _ => False) ⋆
      (MemDom ar1.retired ⋆ R)) m0 := by rw [memDom_empty]; framecalc using hmFrm
  unfold cycAlloc6Expr
  refine wp_call_spec hAlloc (hstep h0Inv hmFrm0 fun curP m1 ar_1 har_1 hI1 hp1 hm1 => ?_)
  refine wp_call_spec hAlloc (hstep hI1 hm1 fun expP m2 ar_2 har_2 hI2 hp2 hm2 => ?_)
  refine wp_call_spec hAlloc (hstep hI2 hm2 fun nxtP m3 ar_3 har_3 hI3 hp3 hm3 => ?_)
  wp_unfold
  refine wp_call_spec hAlloc (hstep hI3 hm3 fun cbP m4 ar_4 har_4 hI4 hp4 hm4 => ?_)
  wp_unfold
  refine wp_call_spec hAlloc (hstep hI4 hm4 fun ebP m5 ar_5 har_5 hI5 hp5 hm5 => ?_)
  wp_unfold
  refine wp_call_spec hAlloc (hstep hI5 hm5 fun nbP m6 ar_6 har_6 hI6 hp6 hm6 => ?_)
  refine wp_join0 (fun mF => ∃ D, ArenaFrameInv ar1 ar_6 D ∧
      (FlintArenaAt arena ar_6 ⋆ MemDom D ⋆ MemDom ar1.retired ⋆ R) mF) ?_ ?_
  · rintro _ mF ⟨D, hID, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hstTop, hmRel⟩ := arena_release_of_inv (m := mF) hID (by framecalc using hmF)
    exact ⟨hstTop, hFail _ hmRel⟩
  · intro jF hjF
    have hfailM : ∃ D, ArenaFrameInv ar1 ar_6 D ∧
        (FlintArenaAt arena ar_6 ⋆ MemDom D ⋆ MemDom ar1.retired ⋆ R) m6 :=
      ⟨_, hI6, by framecalc using hm6⟩
    fbranch hc0 hcNz; · exact hjF m6 hfailM
    fbranch he0 heNz; · exact hjF m6 hfailM
    fbranch hn0 hnNz; · exact hjF m6 hfailM
    fbranch hcb0 hcbNz; · exact hjF m6 hfailM
    fbranch heb0 hebNz; · exact hjF m6 hfailM
    fbranch hnb0 hnbNz; · exact hjF m6 hfailM
    have hcNz : curP ≠ 0#64 := hcNz; have heNz : expP ≠ 0#64 := heNz
    have hnNz : nxtP ≠ 0#64 := hnNz; have hcbNz : cbP ≠ 0#64 := hcbNz
    have hebNz : ebP ≠ 0#64 := hebNz; have hnbNz : nbP ≠ 0#64 := hnbNz
    dsimp only [Arg.val, lift2] at har_1 har_2 har_3 har_4 har_5 har_6 hI6 hm6
    have hcurEq := hp1.resolve_left hcNz; have hexpEq := hp2.resolve_left heNz
    have hnxtEq := hp3.resolve_left hnNz; have hcbEq := hp4.resolve_left hcbNz
    have hebEq := hp5.resolve_left hebNz; have hnbEq := hp6.resolve_left hnbNz
    let arF := ar1.clearRetired.bump 24 |>.bump 24 |>.bump 24
      |>.bump (8 * capN) |>.bump (8 * capN) |>.bump (8 * capN)
    have harEq : ar_6 = arF := by
      subst har_6 har_5 har_4 har_3 har_2 har_1
      simp only [hcNz, heNz, hnNz, hcbNz, hebNz, hnbNz, ↓reduceIte, arF, h24N, hmul8, h24al, hsz8C]
    have hI6F : ArenaFrameInv ar1 arF (fun k =>
        (inRange curP 24 k ∨ inRange cbP (8 * capN) k) ∨
        (inRange expP 24 k ∨ inRange ebP (8 * capN) k) ∨
        (inRange nxtP 24 k ∨ inRange nbP (8 * capN) k)) := by
      obtain ⟨hwfF, hbufF, hcapF, htopF, hretF, hcovF⟩ := harEq ▸ hI6
      simp only [hcNz, heNz, hnNz, hcbNz, hebNz, hnbNz, ↓reduceIte] at hcovF
      exact ⟨hwfF, hbufF, hcapF, htopF, hretF, fun k => by have := hcovF k; grind⟩
    have hm6Raw : (FlintArenaAt arena arF ⋆ region curP 24 ⋆ region expP 24 ⋆ region nxtP 24 ⋆
        region cbP (8 * capN) ⋆ region ebP (8 * capN) ⋆ region nbP (8 * capN) ⋆
        MemDom ar1.retired ⋆ R) m6 := by
      have hAll := harEq ▸ hm6
      have hcov := hI6.2.2.2.2.2
      rw [memDom_congr hcov, harEq,
        ← region_eq_memDom (by have := hI6F.1.2.1; have := hI6F.1.1; omega)] at hAll
      have hsum : arF.top - ar1.top = 24 + (24 + (24 + (8 * capN + (8 * capN + 8 * capN)))) := by
        simp only [arF, ArenaState.bump, ArenaState.clearRetired]; omega
      rw [hsum] at hAll
      repeat rw [region_split (by omega)] at hAll
      have hpC : curP = ar1.bufPtr + BitVec.ofNat 64 ar1.top := hcurEq
      have hpE : expP = curP + BitVec.ofNat 64 24 := by
        rw [hexpEq, hpC, har_1]; simp [hcNz, ArenaState.bump, ArenaState.clearRetired,
          BitVec.add_assoc, BitVec.ofNat_add]
      have hpN : nxtP = expP + BitVec.ofNat 64 24 := by
        rw [hnxtEq, hpE, hpC, har_2, har_1]; simp [hcNz, heNz, ArenaState.bump,
          ArenaState.clearRetired, BitVec.add_assoc, BitVec.ofNat_add]
      have hpCb : cbP = nxtP + BitVec.ofNat 64 24 := by
        rw [hcbEq, hpN, hpE, hpC, har_3, har_2, har_1]; simp [hcNz, heNz, hnNz,
          ArenaState.bump, ArenaState.clearRetired, BitVec.add_assoc, BitVec.ofNat_add]
      have hpEb : ebP = cbP + BitVec.ofNat 64 (8 * capN) := by
        rw [hebEq, hpCb, hpN, hpE, hpC, har_4, har_3, har_2, har_1]
        simp only [hcNz, heNz, hnNz, hcbNz, ↓reduceIte, h24N, h24al, hmul8, hsz8C,
          ArenaState.bump, ArenaState.clearRetired, BitVec.ofNat_add, BitVec.add_assoc]
      have hpNb : nbP = ebP + BitVec.ofNat 64 (8 * capN) := by
        rw [hnbEq, hpEb, hpCb, hpN, hpE, hpC, har_5, har_4, har_3, har_2, har_1]
        simp only [hcNz, heNz, hnNz, hcbNz, hebNz, ↓reduceIte, h24N, h24al, hmul8, hsz8C,
          ArenaState.bump, ArenaState.clearRetired, BitVec.ofNat_add, BitVec.add_assoc]
      rw [← hpC, ← hpE, ← hpN, ← hpCb, ← hpEb, ← hpNb] at hAll
      framecalc using hAll
    exact hOk curP expP nxtP cbP ebP nbP arF m6 hI6F hm6Raw

private abbrev cycPrimeStepExpr (ctx arena curP expP nxtP q savedTop loopTop : BitVec 64)
    (onOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jFail =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_inflate"
    (Arg.var arena, Arg.var expP, Arg.var curP, Arg.var q, ()) fun r1 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
  .jnz (Arg.var b1.1) (.jump jFail.1 ())
    (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_divexact"
       (Arg.var ctx, Arg.var nxtP, Arg.var expP, Arg.var curP, ()) fun r2 =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
     .jnz (Arg.var b2.1) (.jump jFail.1 ())
       (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
          (Arg.var arena, Arg.var curP, Arg.var nxtP, ()) fun r3 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
        .jnz (Arg.var b3.1) (.jump jFail.1 ())
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var arena, Arg.imm 8, ()) } fun pa2 =>
           .store (Arg.var (t := i64) loopTop) (Arg.var pa2.1) onOk)))

private theorem cyc_prime_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInf : Γ.Has "fmpz_poly_inflate" fmpzPolyInflateCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    {ctx pool arena curP expP nxtP q : BitVec 64} {st0 : PoolState} {ar1 arF : ArenaState}
    {radN nN : Nat} {dCur dExp dNxt : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {onOk : Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hInvF : ArenaFrameInv ar1 arF (fun k => dCur k ∨ dExp k ∨ dNxt k))
    (hradPos : 1 ≤ radN) (hqGt1 : 1 < q.toNat)
    (hqPrime : ∀ a b, q.toNat ∣ a * b → q.toNat ∣ a ∨ q.toNat ∣ b)
    (hqNotRad : ¬ q.toNat ∣ radN) (hprodLe : radN * q.toNat ≤ nN)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆
      WithDom (FmpzPolyAtCap st0 curP (cyclotomicPhi radN) (nN + 1)) dCur ⋆
      WithDom (FmpzPolySlotCap expP (nN + 1)) dExp ⋆
      WithDom (FmpzPolySlotCap nxtP (nN + 1)) dNxt ⋆ MemDom ar1.retired ⋆ R) m0)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆ R) mF → Q (0#64, ()) mF)
    (hOk : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolyAtCap stF curP (cyclotomicPhi (radN * q.toNat)) (nN + 1)) dCur ⋆
       WithDom (FmpzPolySlotCap expP (nN + 1)) dExp ⋆
       WithDom (FmpzPolySlotCap nxtP (nN + 1)) dNxt ⋆ MemDom ar1.retired ⋆ R) mF →
      wp Γ Q X onOk mF) :
    wp Γ Q X (cycPrimeStepExpr ctx arena curP expP nxtP q (BitVec.ofNat 64 ar1.top)
      (BitVec.ofNat 64 arF.top) onOk) m0 := by
  unfold cycPrimeStepExpr
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st0.Extends stF ∧
    (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
     WithDom (FmpzPolySlotCap curP (nN + 1)) dCur ⋆
     WithDom (FmpzPolySlotCap expP (nN + 1)) dExp ⋆
     WithDom (FmpzPolySlotCap nxtP (nN + 1)) dNxt ⋆ MemDom ar1.retired ⋆ R) mF) ?_ ?_
  · rintro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hstTop, hmRel⟩ := arena_release_3polys hInvF hmF
    exact ⟨hstTop, hFail stF _ hwfF hExtF hmRel⟩
  · intro jFail hjFail
    have hctx0 := flintPolyCtxPtrs_unpack (m := m0) (by framecalc using hm0)
    have hneEC : expP ≠ curP := fmpzPolySlotCap_atCap_ne (m := m0) (by framecalc using hctx0)
    refine wp_call_spec hInf ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, arF, cyclotomicPhi radN, nN + 1, nN + 1, dExp, dCur, _, hwf0, hInvF.1, by omega,
      by unfold FmpzPolyUnaryCapPre; simp only [hneEC, ↓reduceIte]; framecalc using hctx0, ?_⟩
    dsimp only; intro rc1 ar1' al1' d1' m1 _ _ _ _ hNoRe1
    obtain ⟨har1e, hd1e, hal1e⟩ := hNoRe1 (by
      have hne0 := (cyclotomicPhi_props radN hradPos).1.2.1
      simp only [hne0, ↓reduceIte]; exact cyclotomic_inflate_len_bound hradPos hprodLe)
    subst ar1' d1' al1'
    constructor
    · intro h1 hm1; fbranch h10 h1Nz; · exact absurd h10 (by decide)
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1; simp only [hneEC, ↓reduceIte] at hm1
      have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
        (st := st0) (ar := arF) (m := m1) (by framecalc using hm1)
      have hneNE : nxtP ≠ expP := fmpzPolySlotCap_atCap_ne (m := m1) (by framecalc using hctx1)
      have hneNC : nxtP ≠ curP := fmpzPolySlotCap_atCap_ne (m := m1) (by framecalc using hctx1)
      refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st0, arF, zPolyInflate (cyclotomicPhi radN) q.toNat,
        cyclotomicPhi radN, nN + 1, nN + 1, nN + 1, dNxt, dExp, dCur, _, hwf0, hInvF.1,
        by unfold FmpzPolyBinCapPre; simp only [hneNE, hneNC, hneEC, ↓reduceIte]
           framecalc using hctx1, ?_⟩
      dsimp only; intro rc2 st2 ar2' al2' d2' m2 _ hwf2 hExt02 _ _ _ hNoRe2
      obtain ⟨har2e, hd2e, hal2e⟩ := hNoRe2 (by
        split
        · exact Nat.zero_le _
        · have hlenInf := zPolyInflate_length_eq (n := q.toNat)
            (cyclotomicPhi_props radN hradPos).1.1
            (cyclotomicPhi_props radN hradPos).1.2.1 (by omega)
          have hbd := cyclotomic_inflate_len_bound hradPos hprodLe
          have hradGe : 1 ≤ (cyclotomicPhi radN).length := by
            cases h : cyclotomicPhi radN with
            | nil => exact absurd h (cyclotomicPhi_props radN hradPos).1.2.1
            | cons _ _ => simp
          rw [hlenInf]; omega)
      subst ar2' d2' al2'
      constructor
      · intro h2 Qp _ hQmul hm2; fbranch h20 h2Nz; · exact absurd h20 (by decide)
        unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm2
        simp only [hneNE, hneNC, hneEC, ↓reduceIte] at hm2
        obtain ⟨_, _, _, hQnorm, _⟩ := fmpzPolyAtCap_reads (withDom_elim
          (by framecalc using hm2 :
            (WithDom (FmpzPolyAtCap st2 nxtP Qp (nN + 1)) dNxt ⋆ _) m2))
        have hQeq : Qp = cyclotomicPhi (radN * q.toNat) :=
          cyclotomic_step_eq hradPos hqGt1 hqPrime hqNotRad hQnorm hQmul
        rw [hQeq] at hm2
        have hctx2 := flintPolyCtxPtrs_unpack (m := m2) (by framecalc using hm2)
        have hm2C := withDom_mono_pred (P' := FmpzPolySlotCap curP (nN + 1))
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hctx2 : (WithDom (FmpzPolyAtCap st2 curP _ (nN + 1)) dCur ⋆ _) m2)
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, arF, cyclotomicPhi (radN * q.toNat), nN + 1, nN + 1, dCur, dNxt, _,
          hwf2, hInvF.1,
          by unfold FmpzPolyUnaryCapPre; simp only [hneNC.symm, ↓reduceIte]
             framecalc using hm2C, ?_⟩
        dsimp only; intro rc3 ar3' al3' d3' m3 _ _ _ _ hNoRe3
        obtain ⟨har3e, hd3e, hal3e⟩ := hNoRe3
          (Nat.le_trans (cyclotomicPhi_length_le (n := radN * q.toNat)
            (Nat.mul_pos hradPos (by omega))) (Nat.add_le_add_right hprodLe 1))
        subst ar3' d3' al3'
        constructor
        · intro h3 hm3; fbranch h30 h3Nz; · exact absurd h30 (by decide)
          unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm3
          simp only [hneNC.symm, ↓reduceIte] at hm3
          obtain ⟨hstLoop, hm4⟩ := store_cell64 (BitVec.ofNat 64 arF.top)
            (by unfold FlintArenaAt at hm3; framecalc using hm3 :
              (cell64 (arena + 8#64) (BitVec.ofNat 64 arF.top) ⋆ _) m3)
          have hctx4 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := st2) (ar := arF) (m := storeMem m3 i64 (arena + 8#64) (BitVec.ofNat 64 arF.top))
            (by unfold FlintArenaAt; framecalc using hm4)
          have hm4E := withDom_mono_pred (P' := FmpzPolySlotCap expP (nN + 1))
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hctx4 : (WithDom (FmpzPolyAtCap st2 expP _ (nN + 1)) dExp ⋆ _)
              (storeMem m3 i64 (arena + 8#64) (BitVec.ofNat 64 arF.top)))
          have hm4N := withDom_mono_pred (P' := FmpzPolySlotCap nxtP (nN + 1))
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hm4E : (WithDom (FmpzPolyAtCap st2 nxtP _ (nN + 1)) dNxt ⋆ _)
              (storeMem m3 i64 (arena + 8#64) (BitVec.ofNat 64 arF.top)))
          wp_unfold; exact ⟨hstLoop, hOk st2 _ hwf2 hExt02 (by framecalc using hm4N)⟩
        · intro h30 hmF; fbranch h30' h3Nz; rotate_left 1; · exact absurd rfl h3Nz
          unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
          simp only [hneNC.symm, ↓reduceIte] at hmF
          have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := st2) (ar := arF) (m := m3) (by framecalc using hmF)
          have hmFE := withDom_mono_pred (P' := FmpzPolySlotCap expP (nN + 1))
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hctxF : (WithDom (FmpzPolyAtCap st2 expP _ (nN + 1)) dExp ⋆ _) m3)
          have hmFN := withDom_mono_pred (P' := FmpzPolySlotCap nxtP (nN + 1))
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hmFE : (WithDom (FmpzPolyAtCap st2 nxtP _ (nN + 1)) dNxt ⋆ _) m3)
          exact hjFail m3 ⟨st2, hwf2, hExt02, by framecalc using hmFN⟩
      · intro h20 hmF; fbranch h20' h2Nz; rotate_left 1; · exact absurd rfl h2Nz
        unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hmF
        simp only [hneNE, hneNC, hneEC, ↓reduceIte] at hmF
        have hmFE := withDom_mono_pred (P' := FmpzPolySlotCap expP (nN + 1))
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmF : (WithDom (FmpzPolyAtCap st2 expP _ (nN + 1)) dExp ⋆ _) m2)
        have hmFC := withDom_mono_pred (P' := FmpzPolySlotCap curP (nN + 1))
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmFE : (WithDom (FmpzPolyAtCap st2 curP _ (nN + 1)) dCur ⋆ _) m2)
        exact hjFail m2 ⟨st2, hwf2, hExt02, by framecalc using hmFC⟩
    · intro h10 hmF; fbranch h10' h1Nz; rotate_left 1; · exact absurd rfl h1Nz
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF; simp only [hneEC, ↓reduceIte] at hmF
      have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
        (st := st0) (ar := arF) (m := m1) (by framecalc using hmF)
      have hmFC := withDom_mono_pred (P' := FmpzPolySlotCap curP (nN + 1))
        (fun _ h => fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hctxF : (WithDom (FmpzPolyAtCap st0 curP _ (nN + 1)) dCur ⋆ _) m1)
      exact hjFail m1 ⟨st0, hwf0, PoolState.Extends.refl st0, by framecalc using hmFC⟩

private theorem cyc_init_polys_m {st : PoolState} {curP expP nxtP cbP ebP nbP : BitVec 64}
    {capN : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hcap2 : 2 ≤ capN) (hcapLt : capN < 2 ^ 58)
    (hm0 : (region curP 24 ⋆ region expP 24 ⋆ region nxtP 24 ⋆
      region cbP (8 * capN) ⋆ region ebP (8 * capN) ⋆ region nbP (8 * capN) ⋆ R) m0) :
    let m1 := storeMem m0 i64 curP cbP
    let m2 := storeMem m1 i64 (curP + 16) (BitVec.ofNat 64 capN)
    let m3 := storeMem m2 i64 (cbP + 0 * 8) 18446744073709551615
    let m4 := storeMem m3 i64 (cbP + 1 * 8) 3
    let m5 := storeMem m4 i64 (curP + 8) 2
    let m6 := storeMem m5 i64 expP ebP
    let m7 := storeMem m6 i64 (expP + 16) (BitVec.ofNat 64 capN)
    let m8 := storeMem m7 i64 (expP + 8) 0
    let m9 := storeMem m8 i64 nxtP nbP
    let m10 := storeMem m9 i64 (nxtP + 16) (BitVec.ofNat 64 capN)
    let m11 := storeMem m10 i64 (nxtP + 8) 0
    ∃ mF : Mem 64, mF = m11 ∧
    storeOk m0 i64 curP ∧ storeOk m1 i64 (curP + 16) ∧ loadVal m2 i64 curP = some cbP ∧
    storeOk m2 i64 (cbP + 0 * 8) ∧ loadVal m3 i64 curP = some cbP ∧
    storeOk m3 i64 (cbP + 1 * 8) ∧
    storeOk m4 i64 (curP + 8) ∧ storeOk m5 i64 expP ∧ storeOk m6 i64 (expP + 16) ∧
    storeOk m7 i64 (expP + 8) ∧ storeOk m8 i64 nxtP ∧ storeOk m9 i64 (nxtP + 16) ∧
    storeOk m10 i64 (nxtP + 8) ∧
    (WithDom (FmpzPolyAtCap st curP (cyclotomicPhi 1) capN)
      (fun k => inRange curP 24 k ∨ inRange cbP (8 * capN) k) ⋆
     WithDom (FmpzPolySlotCap expP capN)
      (fun k => inRange expP 24 k ∨ inRange ebP (8 * capN) k) ⋆
     WithDom (FmpzPolySlotCap nxtP capN)
      (fun k => inRange nxtP 24 k ∨ inRange nbP (8 * capN) k) ⋆ R) mF := by
  obtain ⟨cw0, cw1, cw2, h1⟩ := region_to_fmpzPolyHdr_sep
    (by framecalc using hm0 : (region curP 24 ⋆ _) m0)
  obtain ⟨ew0, ew1, ew2, h2⟩ := region_to_fmpzPolyHdr_sep
    (by framecalc using h1 : (region expP 24 ⋆ _) m0)
  obtain ⟨nw0, nw1, nw2, h3⟩ := region_to_fmpzPolyHdr_sep
    (by framecalc using h2 : (region nxtP 24 ⋆ _) m0)
  obtain ⟨cbWs, hcbL, h4⟩ := region_to_array64_sep (n := capN) (by omega)
    (by framecalc using h3 : (region cbP (8 * capN) ⋆ _) m0)
  obtain ⟨ebWs, hebL, h5⟩ := region_to_array64_sep (n := capN) (by omega)
    (by framecalc using h4 : (region ebP (8 * capN) ⋆ _) m0)
  obtain ⟨nbWs, hnbL, h6⟩ := region_to_array64_sep (n := capN) (by omega)
    (by framecalc using h5 : (region nbP (8 * capN) ⋆ _) m0)
  have hst := fun {a old : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} (v : BitVec 64)
      (hm : (cell64 a old ⋆ P) m) =>
    (⟨storeMem m i64 a v, rfl, store_cell64 v hm⟩ :
      ∃ m', m' = storeMem m i64 a v ∧ storeOk m i64 a ∧ (cell64 a v ⋆ P) m')
  obtain ⟨m1, hm1e, hs1, hi1⟩ := hst cbP (by framecalc using h6 : (cell64 curP cw0 ⋆ _) m0)
  obtain ⟨m2, hm2e, hs2, hi2⟩ := hst (BitVec.ofNat 64 capN)
    (by framecalc using hi1 : (cell64 (curP + 16#64) cw2 ⋆ _) m1)
  have hld2 : loadVal m2 i64 curP = some cbP := loadVal_cell64 (by framecalc using hi2)
  have hstA := fun {arr : BitVec 64} {ws : List (BitVec 64)} {P : Mem 64 → Prop} {m : Mem 64}
      (i v : BitVec 64) (hi : i.toNat < ws.length) (hm : (array64 arr ws ⋆ P) m) =>
    (⟨storeMem m i64 (arr + i * 8#64) v, rfl, array64_store_idx hi hm⟩ :
      ∃ m', m' = storeMem m i64 (arr + i * 8#64) v ∧ storeOk m i64 (arr + i * 8#64) ∧
        (array64 arr (ws.set i.toNat v) ⋆ P) m')
  obtain ⟨m3, hm3e, hs3, hi3⟩ := hstA 0#64 biNegOne
    (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
    (by framecalc using hi2 : (array64 cbP cbWs ⋆ _) m2)
  have hld3 : loadVal m3 i64 curP = some cbP := loadVal_cell64 (by framecalc using hi3)
  obtain ⟨m4, hm4e, hs4, hi4⟩ := hstA 1#64 3#64
    (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; simp [hcbL]; omega)
    (by framecalc using hi3 : (array64 cbP (cbWs.set 0 biNegOne) ⋆ _) m3)
  obtain ⟨m5, hm5e, hs5, hi5⟩ := hst 2#64
    (by framecalc using hi4 : (cell64 (curP + 8#64) cw1 ⋆ _) m4)
  obtain ⟨m6, hm6e, hs6, hi6⟩ := hst ebP (by framecalc using hi5 : (cell64 expP ew0 ⋆ _) m5)
  obtain ⟨m7, hm7e, hs7, hi7⟩ := hst (BitVec.ofNat 64 capN)
    (by framecalc using hi6 : (cell64 (expP + 16#64) ew2 ⋆ _) m6)
  obtain ⟨m8, hm8e, hs8, hi8⟩ := hst 0#64
    (by framecalc using hi7 : (cell64 (expP + 8#64) ew1 ⋆ _) m7)
  obtain ⟨m9, hm9e, hs9, hi9⟩ := hst nbP (by framecalc using hi8 : (cell64 nxtP nw0 ⋆ _) m8)
  obtain ⟨m10, hm10e, hs10, hi10⟩ := hst (BitVec.ofNat 64 capN)
    (by framecalc using hi9 : (cell64 (nxtP + 16#64) nw2 ⋆ _) m9)
  obtain ⟨m11, hm11e, hs11, hi11⟩ := hst 0#64
    (by framecalc using hi10 : (cell64 (nxtP + 8#64) nw1 ⋆ _) m10)
  have hcbSp : (cbWs.set 0 biNegOne).set 1 3#64 = [biNegOne, 3#64] ++ cbWs.drop 2 := by
    rcases cbWs with _ | ⟨a0, _ | ⟨a1, tl⟩⟩ <;> (simp at hcbL ⊢; try omega)
  have hdNeg1 : BigInt.Denotes st biNegOne (-1) :=
    Or.inl ⟨by unfold isInlineInt; omega, by unfold biNegOne encodeInline; decide⟩
  have hCur0 := fmpzPolyAtCap_withDom_pack (st := st) (p := curP) (cPtr := cbP)
    (P := cyclotomicPhi 1) (hs := [biNegOne, 3#64]) (tail := cbWs.drop 2) (alloc := capN)
    (D := fun k => inRange curP 24 k ∨ inRange cbP (8 * capN) k) (m := m11)
    (cyclotomicPhi_props 1 (Nat.le_refl 1)).1.1 (by rw [cyclotomicPhi_one]; rfl)
    (by simp [hcbL]; omega) hcapLt
    (by rw [cyclotomicPhi_one]; exact ⟨hdNeg1, BigInt.Denotes.one st, trivial⟩)
    (fun _ => Iff.rfl) (by rw [← hcbSp, cyclotomicPhi_one]; framecalc using hi11)
  have hExp0 := fmpzPolySlotCap_withDom_pack (p := expP) (cPtr := ebP) (n := 0) (alloc := capN)
    (ws := ebWs) (D := fun k => inRange expP 24 k ∨ inRange ebP (8 * capN) k) (m := m11)
    (Nat.zero_le _) hebL hcapLt (fun _ => Iff.rfl) (by framecalc using hCur0)
  have hNxt0 := fmpzPolySlotCap_withDom_pack (p := nxtP) (cPtr := nbP) (n := 0) (alloc := capN)
    (ws := nbWs) (D := fun k => inRange nxtP 24 k ∨ inRange nbP (8 * capN) k) (m := m11)
    (Nat.zero_le _) hnbL hcapLt (fun _ => Iff.rfl) (by framecalc using hExp0)
  have hne1 : biNegOne = 18446744073709551615#64 := rfl
  subst hm11e hm10e hm9e hm8e hm7e hm6e hm5e hm4e hm3e hm2e hm1e
  simp only [hne1] at hs3 hld3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hNxt0
  exact ⟨_, rfl, hs1, hs2, hld2, hs3, hld3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11,
    by framecalc using hNxt0⟩

public section

/-! ## 3. `fmpz_poly_cyclotomic` (`29`) -/

/-- `fmpz_poly_cyclotomic(ctx, res, n) -> {0, 1}`: `FlintPolyCtxPtrs`-preserving `Φ_n(x)`. -/
theorem fmpz_poly_cyclotomic_cap_wp (Γ : Env)
    (hOne : Γ.Has "fmpz_poly_one" fmpzPolyOneSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInf : Γ.Has "fmpz_poly_inflate" fmpzPolyInflateCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec) :
    ∀ xs m Q X,
      ((fun (ctxPtr, resPtr, n, ()) m Q _ =>
        ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (alloc : Nat)
          (dRes : BitVec 64 → Prop) (R : Mem 64 → Prop),
          st.Wf ∧ ar.Wf ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
           WithDom (FmpzPolySlotCap resPtr alloc) dRes ⋆ R) m ∧
          ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
            (dRes' : BitVec 64 → Prop) (m' : Mem 64),
            (rc = 0#64 ∨ rc = 1#64) →
            st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
            (n.toNat + 1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
            (rc = 1#64 →
              ∀ Phi : FmpzPoly, IsCyclotomic n.toNat Phi →
                (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
                 WithDom (FmpzPolyAtCap st' resPtr Phi alloc') dRes' ⋆ R) m' →
                  Q (1#64, ()) m') ∧
            (rc = 0#64 →
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
               WithDom (FmpzPolySlotCap resPtr alloc') dRes' ⋆ R) m' → Q (0#64, ()) m')) :
        Spec [i64, i64, i64] [i64]) xs m Q X →
      Func.wp Γ fmpz_poly_cyclotomic.body xs m Q X := by
  rintro ⟨ctx, res, n, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  have hctx := flintPolyCtxPtrs_unpack
    (by framecalc using hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hctx)
  dsimp only [Func.wp, fmpz_poly_cyclotomic, fmpz_poly_cyclotomic_body]
  wp_unfold; refine ⟨arena, hldAr, ?_⟩
  fbranch hn0 hnNz
  · have hnZero : n.toNat = 0 := by rw [hn0]; rfl
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, alloc, dRes,
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
      hwf, harWf, by framecalc using hctx, ?_⟩
    dsimp only; intro rc ar1 al1 d1 m1 hrc har1 hExt1 hCons1 hNoRe1
    constructor
    · intro h1 hm1; wp_unfold
      have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
        (st := st) (ar := ar1) (m := m1) (by framecalc using hm1)
      exact (hQ rc st ar1 al1 d1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExt1 hCons1
        (by rw [hnZero]; exact hNoRe1)).1 h1 zPolyOne
        ⟨cyclotomicPhi, cyclotomicPhi_family, by rw [hnZero]; exact cyclotomicPhi_family.1⟩
        (by framecalc using hctx1)
    · intro h0 hm1; wp_unfold
      have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
        (st := st) (ar := ar1) (m := m1) (by framecalc using hm1)
      exact (hQ rc st ar1 al1 d1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExt1 hCons1
        (by rw [hnZero]; exact hNoRe1)).2 h0 (by framecalc using hctx1)
  · have hnPos : 1 ≤ n.toNat := Nat.pos_of_ne_zero fun h => hnNz (BitVec.eq_of_toNat_eq h)
    fbranch hbig hsmall
    · exact (hQ 0#64 st ar alloc dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
        (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hm
    · have hnLe : n.toNat ≤ 0x0FFFFFFF := by
        rw [show (268435455 : BitVec 64).toNat = 0x0FFFFFFF from rfl] at hsmall; omega
      let capN := n.toNat + 1
      have hcapBv : n + 1 = BitVec.ofNat 64 capN := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hcapNat : (BitVec.ofNat 64 capN).toNat = capN := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨cR0, nR0, wsR0, hnR0le, hwsR0Len, hltR0, hdRes0, hflatR0⟩ :=
        fmpzPolySlotCap_withDom_unpack (by framecalc using hctx :
          (WithDom (FmpzPolySlotCap res alloc) dRes ⋆ _) m)
      have hbuf0 : (FlintArenaAt arena ar ⋆ WithDom (FmpzPolyBufAt res nR0 wsR0) dRes ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m := by
        have hb := fmpzPolyBufAt_withDom_pack (p := res) (cPtr := cR0) (n := nR0) (ws := wsR0)
          (D := dRes) (by omega) (by omega) (by simpa [hwsR0Len] using hdRes0)
          (by simpa [hwsR0Len] using hflatR0)
        framecalc using hb
      rw [hcapBv]
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, nR0, wsR0, dRes, _, harWf, hbuf0, ?_⟩
      dsimp only; intro rcF ar1 ws1 dRes1 m1 _ har1 hExtAr1 hCons1 hNoRe1
      constructor; rotate_left 1
      · intro hrcF0 har1e hd1e hm1; subst ar1 dRes1
        fbranch hrcF0' hrcFNz; rotate_left 1; · exact absurd rfl hrcFNz
        have hsp := withDom_mono_pred (P' := FmpzPolySlotCap res wsR0.length)
          (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res nR0 wsR0) dRes ⋆ _) m1)
        rw [hwsR0Len] at hsp
        have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
          (st := st) (ar := ar) (m := m1) (by framecalc using hsp)
        exact (hQ 0#64 st ar alloc dRes m1 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl (by framecalc using hctx1)
      · intro hrcF1 _ hgeCap _ hm1
        fbranch hrcF0 hrcFNz; · exact absurd hrcF0 (by decide)
        rw [hcapNat] at hgeCap
        have hnoR : capN ≤ alloc → ar1 = ar ∧ dRes1 = dRes ∧ ws1.length = alloc := fun h => by
          obtain ⟨ha, hd, hw⟩ := hNoRe1 (by rw [hcapNat, hwsR0Len]; exact h)
          exact ⟨ha, hd, by rw [hw, hwsR0Len]⟩
        have hm1Slot := withDom_mono_pred (P' := FmpzPolySlotCap res ws1.length)
          (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res nR0 ws1) dRes1 ⋆ _) m1)
        have hldTop1 : loadVal m1 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
          loadVal_cell64 (by unfold FlintArenaAt at hm1Slot; framecalc using hm1Slot)
        wp_unfold; refine ⟨BitVec.ofNat 64 ar1.top, hldTop1, ?_⟩
        refine cyc_alloc6_wp (capN := capN) hAlloc har1 (by omega) (by omega)
          (by framecalc using hm1Slot)
          (fun mF hmF => (hQ 0#64 st ar1 ws1.length dRes1 mF (Or.inl rfl) hwf
            (PoolState.Extends.refl st) har1 hExtAr1 hCons1 hnoR).2 rfl
            (by have := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := st) (ar := ar1) (m := mF) (by framecalc using hmF)
                framecalc using this))
          ?_
        intro curP expP nxtP cbP ebP nbP arF m6 dCur dExp dNxt hInvF hm6
        obtain ⟨mInit, hmInitE, hs1, hs2, hld2, hs3, hld3, hs4, hs5, hs6, hs7, hs8, hs9, hs10,
          hs11, hmInit⟩ := cyc_init_polys_m (st := st) (capN := capN) (m0 := m6)
            (by omega) (by omega) (by framecalc using hm6)
        have hldLT : loadVal mInit i64 (arena + 8#64) = some (BitVec.ofNat 64 arF.top) :=
          loadVal_cell64 (by unfold FlintArenaAt at hmInit; framecalc using hmInit)
        have hctxInit := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
          (arenaPtr := arena) (st := st) (ar := arF) (m := mInit) (by framecalc using hmInit)
        wp_unfold
        refine ⟨hs1, hs2, cbP, hld2, hs3, cbP, hld3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11,
          BitVec.ofNat 64 arF.top, by rw [← hmInitE]; exact hldLT, ?_⟩
        rw [← hmInitE]
        refine wp_loop_vars3 (fun _ _ p => n.toNat + 2 - p.toNat)
          (fun mV radV pV mL => ∃ stL : PoolState,
            stL.Wf ∧ st.Extends stL ∧
            1 ≤ mV.toNat ∧ 1 ≤ radV.toNat ∧ 2 ≤ pV.toNat ∧ pV.toNat ≤ n.toNat + 2 ∧
            (pV.toNat = 2 ∨ pV.toNat % 2 = 1) ∧
            radV.toNat ∣ n.toNat ∧ mV.toNat ∣ n.toNat ∧ Nat.gcd radV.toNat mV.toNat = 1 ∧
            radV.toNat * mV.toNat ≤ n.toNat ∧
            (∀ q, 1 < q → q < pV.toNat → ¬ q ∣ mV.toNat) ∧
            (∀ q, 1 < q → (∀ a b, q ∣ a * b → q ∣ a ∨ q ∣ b) → q ∣ n.toNat →
              q ∣ radV.toNat ∨ q ∣ mV.toNat) ∧
            (FlintPolyCtxPtrs ctx pool arena stL arF ⋆
             WithDom (FmpzPolyAtCap stL curP (cyclotomicPhi radV.toNat) capN) dCur ⋆
             WithDom (FmpzPolySlotCap expP capN) dExp ⋆
             WithDom (FmpzPolySlotCap nxtP capN) dNxt ⋆ MemDom ar1.retired ⋆
             WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆ R) mL) ?_ ?_
        · rintro _ mV radV pV mL hBack ⟨stL, hwfL, hExtL, hmPos, hradPos, hpGe2, hpLe, hpPar,
            hradDvd, hmDvd, hcop, hprodLe, hnoSmall, hsupp, hmL⟩
          dsimp only [Blocks.get_here]
          have hpNz : pV ≠ 0#64 := fun h => by rw [h] at hpGe2; simp at hpGe2
          have hFailL : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → stL.Extends stF →
              (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆
                (WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆ R)) mF → Q (0#64, ()) mF :=
            fun stF mF hwfF hExtLF hmF => (hQ 0#64 stF ar1 ws1.length dRes1 mF (Or.inl rfl) hwfF
              (PoolState.Extends.trans hExtL hExtLF) har1 hExtAr1 hCons1 hnoR).2 rfl
              (by framecalc using hmF)
          refine wp_udiv_of hpNz ?_
          fbranch hpLeDiv hpGtDiv
          · have hmLeN : mV.toNat ≤ n.toNat := Nat.le_of_dvd (by omega) hmDvd
            have hpLeN : pV.toNat ≤ n.toNat := by
              have := Nat.div_le_self mV.toNat pV.toNat
              dsimp only [Arg.val] at hpLeDiv; rw [BitVec.toNat_udiv] at hpLeDiv; omega
            have hpNext : (if pV = 2#64 then 3#64 else pV + 2#64).toNat =
                if pV.toNat = 2 then 3 else pV.toNat + 2 := by
              by_cases h2 : pV = 2#64
              · subst h2; rfl
              · have hne2 : pV.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq
                  (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; exact h))
                rw [ite_eq_right h2, ite_eq_right hne2, BitVec.toNat_add,
                  show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
            refine wp_join_vars2 (t1 := i64) (t2 := i64) (fun mN radN mJ =>
              ∃ stJ : PoolState, stJ.Wf ∧ st.Extends stJ ∧ 1 ≤ mN.toNat ∧ 1 ≤ radN.toNat ∧
                radN.toNat ∣ n.toNat ∧ mN.toNat ∣ n.toNat ∧ Nat.gcd radN.toNat mN.toNat = 1 ∧
                radN.toNat * mN.toNat ≤ n.toNat ∧
                (∀ q, 1 < q → q ≤ pV.toNat → ¬ q ∣ mN.toNat) ∧
                (∀ q, 1 < q → (∀ a b, q ∣ a * b → q ∣ a ∨ q ∣ b) → q ∣ n.toNat →
                  q ∣ radN.toNat ∨ q ∣ mN.toNat) ∧
                (FlintPolyCtxPtrs ctx pool arena stJ arF ⋆
                 WithDom (FmpzPolyAtCap stJ curP (cyclotomicPhi radN.toNat) capN) dCur ⋆
                 WithDom (FmpzPolySlotCap expP capN) dExp ⋆
                 WithDom (FmpzPolySlotCap nxtP capN) dNxt ⋆ MemDom ar1.retired ⋆
                 WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆ R) mJ) ?_ ?_
            · rintro _ mN radN mJ ⟨stJ, hwfJ, hExtJ, hmNpos, hradNpos, hradNDvd, hmNDvd, hcopN,
                hprodN, hnoN, hsuppN, hmJ⟩
              dsimp only [Blocks.get_here]
              refine wp_join_vars1 (t1 := i64) (fun pN mK =>
                pN = (if pV = 2#64 then 3#64 else pV + 2#64) ∧ mK = mJ) ?_ ?_
              · rintro _ pN mK ⟨hpNeq, hmKeq⟩; subst pN mK; dsimp only [Blocks.get_here]
                refine hBack mN radN (if pV = 2#64 then 3#64 else pV + 2#64) mJ
                  (by rw [hpNext]; split <;> omega)
                  ⟨stJ, hwfJ, hExtJ, hmNpos, hradNpos, by rw [hpNext]; split <;> omega,
                   by rw [hpNext]; split <;> omega, by rw [hpNext]; split <;> omega,
                   hradNDvd, hmNDvd, hcopN, hprodN, fun q hq1 hqlt hqm => ?_, hsuppN, hmJ⟩
                rw [hpNext] at hqlt
                by_cases hle : q ≤ pV.toNat
                · exact hnoN q hq1 hle hqm
                · have h2lt : 2 < pV.toNat := by split at hqlt <;> omega
                  have hqeq : q = pV.toNat + 1 := by split at hqlt <;> omega
                  have hpOdd : pV.toNat % 2 = 1 := hpPar.resolve_left (by omega)
                  have h2dvd : 2 ∣ q := by omega
                  exact hnoN 2 (by decide) (by omega) (Nat.dvd_trans h2dvd hqm)
              · intro jP hjP; fbranch hpEq2 hpNe2
                · exact hjP 3#64 mJ ⟨by change pV = 2#64 at hpEq2; simp [hpEq2], rfl⟩
                · exact hjP (pV + 2#64) mJ ⟨by change pV ≠ 2#64 at hpNe2; simp [hpNe2], rfl⟩
            · intro jIf hjIf
              refine wp_urem_of hpNz ?_
              fbranch hdvd hndvd
              · have hpDvdM : pV.toNat ∣ mV.toNat := by
                  have h0 := congrArg BitVec.toNat hdvd
                  rw [BitVec.toNat_umod] at h0; exact Nat.dvd_of_mod_eq_zero h0
                have hpPrime := prime_of_least_divisor hpGe2 hpDvdM hnoSmall
                have hpNotRad : ¬ pV.toNat ∣ radV.toNat := fun hpr => by
                  have := Nat.dvd_gcd hpr hpDvdM; rw [hcop] at this
                  have := Nat.le_of_dvd (by decide) this; omega
                have hradPLe : radV.toNat * pV.toNat ≤ n.toNat := by
                  have := Nat.mul_le_mul_left radV.toNat (Nat.le_of_dvd (by omega) hpDvdM); omega
                have hradPBv : (radV * pV).toNat = radV.toNat * pV.toNat := by
                  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
                refine wp_loop_vars1 (fun m' => m'.toNat)
                  (fun m' mm => mm = mL ∧ 1 ≤ m'.toNat ∧ m'.toNat ∣ mV.toNat ∧
                    (∀ q, 1 < q → (∀ a b, q ∣ a * b → q ∣ a ∨ q ∣ b) →
                      q ∣ mV.toNat → q = pV.toNat ∨ q ∣ m'.toNat)) ?_ ?_
                · rintro _ m' mm hBack' ⟨hmmEq, hm'Pos, hm'Dvd, hm'Supp⟩
                  subst mm; dsimp only [Blocks.get_here]
                  refine wp_urem_of hpNz ?_
                  fbranch hdivP hndivP
                  · have hpDvd' : pV.toNat ∣ m'.toNat := by
                      have h0 := congrArg BitVec.toNat hdivP
                      rw [BitVec.toNat_umod] at h0; exact Nat.dvd_of_mod_eq_zero h0
                    have hdivNat : (m' / pV).toNat = m'.toNat / pV.toNat := BitVec.toNat_udiv
                    have hdivPos : 1 ≤ m'.toNat / pV.toNat := by
                      obtain ⟨k, hk⟩ := hpDvd'
                      have : 0 < k := by cases k with | zero => simp at hk; omega | succ _ => omega
                      rw [hk, Nat.mul_div_cancel_left _ (by omega)]; exact this
                    have hdivDvd : m'.toNat / pV.toNat ∣ m'.toNat := by
                      obtain ⟨k, hk⟩ := hpDvd'
                      refine ⟨pV.toNat, ?_⟩
                      rw [hk, Nat.mul_div_cancel_left _ (by omega), Nat.mul_comm]
                    refine wp_udiv_of hpNz ?_
                    refine hBack' (m' / pV) mL
                      (by rw [hdivNat]; exact Nat.div_lt_self (by omega) hpGe2)
                      ⟨rfl, by rw [hdivNat]; exact hdivPos,
                       by rw [hdivNat]; exact Nat.dvd_trans hdivDvd hm'Dvd,
                       fun q hq1 hqpr hqM => ?_⟩
                    rcases hm'Supp q hq1 hqpr hqM with rfl | hq'
                    · exact Or.inl rfl
                    · rw [hdivNat]; obtain ⟨k, hk⟩ := hpDvd'; rw [hk] at hq'
                      rcases hqpr pV.toNat k hq' with hqp | hqk
                      · have hlt := Nat.le_of_dvd (by omega) hqp
                        by_cases heq : q = pV.toNat
                        · exact Or.inl heq
                        · exact absurd (Nat.dvd_trans hqp hpDvdM) (hnoSmall q hq1 (by omega))
                      · right; rwa [hk, Nat.mul_div_cancel_left _ (by omega)]
                  · have hpNotM' : ¬ pV.toNat ∣ m'.toNat := fun hd => hndivP (BitVec.eq_of_toNat_eq
                      (by rw [BitVec.toNat_umod]; exact Nat.mod_eq_zero_of_dvd hd))
                    have hcop' : Nat.gcd (radV.toNat * pV.toNat) m'.toNat = 1 := by
                      have h1 : Nat.gcd radV.toNat m'.toNat = 1 := by
                        apply Nat.eq_one_of_dvd_one; rw [← hcop]
                        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
                          (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hm'Dvd)
                      have h2 : Nat.gcd pV.toNat m'.toNat = 1 := by
                        have hd := Nat.gcd_dvd_left pV.toNat m'.toNat
                        have hle := Nat.le_of_dvd (by omega) hd
                        have hpos := Nat.gcd_pos_of_pos_left (m := pV.toNat) m'.toNat (by omega)
                        by_cases hg1 : Nat.gcd pV.toNat m'.toNat = 1
                        · exact hg1
                        · by_cases hlt : Nat.gcd pV.toNat m'.toNat < pV.toNat
                          · exact absurd (Nat.dvd_trans hd hpDvdM) (hnoSmall _ (by omega) hlt)
                          · have heq : Nat.gcd pV.toNat m'.toNat = pV.toNat := by omega
                            exact absurd (heq ▸ Nat.gcd_dvd_right _ _) hpNotM'
                      exact Nat.Coprime.mul_left h1 h2
                    have hradPDvdN : radV.toNat * pV.toNat ∣ n.toNat := by
                      have hcopP : Nat.gcd radV.toNat pV.toNat = 1 := by
                        apply Nat.eq_one_of_dvd_one; rw [← hcop]
                        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
                          (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hpDvdM)
                      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopP hradDvd
                        (Nat.dvd_trans hpDvdM hmDvd)
                    have hm'DvdN : m'.toNat ∣ n.toNat := Nat.dvd_trans hm'Dvd hmDvd
                    have hprodLe' : (radV.toNat * pV.toNat) * m'.toNat ≤ n.toNat :=
                      Nat.le_of_dvd (by omega)
                        (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop' hradPDvdN hm'DvdN)
                    refine cyc_prime_step_wp hInf hDivex hSet hwfL hInvF hradPos hpGe2 hpPrime
                      hpNotRad hradPLe (by framecalc using hmL) hFailL ?_
                    intro st2 m2 hwf2 hExtL2 hm2; wp_unfold
                    refine hjIf m' (radV * pV) m2 ⟨st2, hwf2, PoolState.Extends.trans hExtL hExtL2,
                      hm'Pos, by rw [hradPBv]; exact Nat.mul_pos hradPos (by omega),
                      by rw [hradPBv]; exact hradPDvdN, hm'DvdN,
                      by rw [hradPBv]; exact hcop', by rw [hradPBv]; exact hprodLe',
                      fun q hq1 hqle hqm' => ?_, fun q hq1 hqpr hqn => ?_,
                      by rw [hradPBv]; framecalc using hm2⟩
                    · by_cases hqp : q < pV.toNat
                      · exact hnoSmall q hq1 hqp (Nat.dvd_trans hqm' hm'Dvd)
                      · have hqe : q = pV.toNat := by omega
                        subst hqe; exact hpNotM' hqm'
                    · rcases hsupp q hq1 hqpr hqn with hqr | hqm
                      · rw [hradPBv]; exact Or.inl (Nat.dvd_mul_right_of_dvd hqr _)
                      · rcases hm'Supp q hq1 hqpr hqm with rfl | hqm'
                        · rw [hradPBv]; exact Or.inl (Nat.dvd_mul_left _ _)
                        · exact Or.inr hqm'
                · intro jIn hjIn; wp_unfold
                  exact hjIn mV mL ⟨rfl, hmPos, Nat.dvd_refl _, fun _ _ _ h => Or.inr h⟩
              · have hpNotM : ¬ pV.toNat ∣ mV.toNat := fun hd => hndvd (BitVec.eq_of_toNat_eq
                  (by rw [BitVec.toNat_umod]; exact Nat.mod_eq_zero_of_dvd hd))
                exact hjIf mV radV mL ⟨stL, hwfL, hExtL, hmPos, hradPos, hradDvd, hmDvd, hcop,
                  hprodLe, fun q hq1 hqle hqm => by
                    by_cases hqp : q < pV.toNat
                    · exact hnoSmall q hq1 hqp hqm
                    · have hqe : q = pV.toNat := by omega
                      subst hqe; exact hpNotM hqm, hsupp, hmL⟩
          · have hgtSqrt : mV.toNat / pV.toNat < pV.toNat := by
              dsimp only [Arg.val] at hpGtDiv; rw [BitVec.toNat_udiv] at hpGtDiv; omega
            refine wp_join_vars1 (t1 := i64) (fun radF mF =>
              ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧ 1 ≤ radF.toNat ∧ radF.toNat ∣ n.toNat ∧
                (∀ q, 1 < q → (∀ a b, q ∣ a * b → q ∣ a ∨ q ∣ b) → q ∣ n.toNat → q ∣ radF.toNat) ∧
                (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
                 WithDom (FmpzPolyAtCap stF curP (cyclotomicPhi radF.toNat) capN) dCur ⋆
                 WithDom (FmpzPolySlotCap expP capN) dExp ⋆
                 WithDom (FmpzPolySlotCap nxtP capN) dNxt ⋆ MemDom ar1.retired ⋆
                 WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆ R) mF) ?_ ?_
            · rintro _ radF mF ⟨stF, hwfF, hExtF, hradFPos, hradFDvd, hsuppF, hmF⟩
              dsimp only [Blocks.get_here]
              have hradFNz : radF ≠ 0#64 := fun h => by rw [h] at hradFPos; simp at hradFPos
              have hmultNat : (n / radF).toNat = n.toNat / radF.toNat := BitVec.toNat_udiv
              have hradFMul : radF.toNat * (n.toNat / radF.toNat) = n.toNat :=
                Nat.mul_div_cancel' hradFDvd
              have hmultPos : 1 ≤ n.toNat / radF.toNat := by
                cases h : n.toNat / radF.toNat with
                | zero => rw [h, Nat.mul_zero] at hradFMul; omega
                | succ _ => omega
              have hPhiFin : zPolyInflate (cyclotomicPhi radF.toNat) (n.toNat / radF.toNat) =
                  cyclotomicPhi n.toNat := by
                have h := (cyclotomicPhi_mul_rad hradFPos hmultPos fun q hq1 hqpr hqMult =>
                  hsuppF q hq1 hqpr (Nat.dvd_trans hqMult
                    ⟨radF.toNat, by rw [Nat.mul_comm, hradFMul]⟩)).symm
                rwa [hradFMul] at h
              refine wp_udiv_of hradFNz ?_
              have hctxF := flintPolyCtxPtrs_unpack (m := mF) (by framecalc using hmF)
              have hneRC : res ≠ curP :=
                fmpzPolySlotCap_atCap_ne (m := mF) (by framecalc using hctxF)
              refine wp_call_spec hInf ?_; dsimp only [vals, Arg.val]
              refine ⟨stF, arF, cyclotomicPhi radF.toNat, ws1.length, capN, dRes1, dCur, _,
                hwfF, hInvF.1, by rw [hmultNat]; exact hmultPos,
                by unfold FmpzPolyUnaryCapPre; simp only [hneRC, ↓reduceIte]; framecalc using hctxF,
                ?_⟩
              dsimp only; intro ok arO alO dO mO _ _ _ _ hNoReO
              obtain ⟨harOe, hdOe, halOe⟩ := hNoReO (by
                have hne0 := (cyclotomicPhi_props radF.toNat hradFPos).1.2.1
                simp only [hne0, ↓reduceIte, hmultNat]
                exact Nat.le_trans
                  (cyclotomic_inflate_len_bound hradFPos (Nat.le_of_eq hradFMul)) hgeCap)
              subst arO dO alO
              constructor
              · intro _ hmO
                unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmO
                simp only [hneRC, ↓reduceIte] at hmO
                rw [hmultNat, hPhiFin] at hmO
                have hctxO := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stF) (ar := arF) (m := mO) (by framecalc using hmO)
                have hmOC := withDom_mono_pred (P' := FmpzPolySlotCap curP capN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hctxO : (WithDom (FmpzPolyAtCap stF curP _ capN) dCur ⋆ _) mO)
                obtain ⟨hstTop, hmRel⟩ := arena_release_3polys (m := mO) hInvF
                  (by framecalc using hmOC)
                wp_unfold; exact ⟨hstTop, (hQ 1#64 stF ar1 ws1.length dRes1 _ (Or.inr rfl)
                  hwfF hExtF har1 hExtAr1 hCons1 hnoR).1 rfl (cyclotomicPhi n.toNat)
                  ⟨cyclotomicPhi, cyclotomicPhi_family, rfl⟩ (by framecalc using hmRel)⟩
              · intro _ hmO
                unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmO
                simp only [hneRC, ↓reduceIte] at hmO
                have hctxO := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stF) (ar := arF) (m := mO) (by framecalc using hmO)
                have hmOC := withDom_mono_pred (P' := FmpzPolySlotCap curP capN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hctxO : (WithDom (FmpzPolyAtCap stF curP _ capN) dCur ⋆ _) mO)
                obtain ⟨hstTop, hmRel⟩ := arena_release_3polys (m := mO) hInvF
                  (by framecalc using hmOC)
                wp_unfold; exact ⟨hstTop, (hQ 0#64 stF ar1 ws1.length dRes1 _ (Or.inl rfl)
                  hwfF hExtF har1 hExtAr1 hCons1 hnoR).2 rfl (by framecalc using hmRel)⟩
            · intro jTail hjTail; fbranch hmGt1 hmLe1
              · have hm1Lt : 1 < mV.toNat := by
                  rw [show (1 : BitVec 64).toNat = 1 from rfl] at hmGt1; exact hmGt1
                have hmPrime := prime_of_gt_sqrt hm1Lt (by omega) hgtSqrt hnoSmall
                have hmNotRad : ¬ mV.toNat ∣ radV.toNat := fun hmr => by
                  have := Nat.dvd_gcd hmr (Nat.dvd_refl mV.toNat); rw [hcop] at this
                  have := Nat.le_of_dvd (by decide) this; omega
                have hradMDvdN : radV.toNat * mV.toNat ∣ n.toNat :=
                  Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hradDvd hmDvd
                have hradMBv : (radV * mV).toNat = radV.toNat * mV.toNat := by
                  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
                refine cyc_prime_step_wp hInf hDivex hSet hwfL hInvF hradPos hm1Lt hmPrime
                  hmNotRad hprodLe (by framecalc using hmL) hFailL ?_
                intro st2 m2 hwf2 hExtL2 hm2; wp_unfold
                refine hjTail (radV * mV) m2 ⟨st2, hwf2, PoolState.Extends.trans hExtL hExtL2,
                  by rw [hradMBv]; exact Nat.mul_pos hradPos (by omega),
                  by rw [hradMBv]; exact hradMDvdN, fun q hq1 hqpr hqn => ?_,
                  by rw [hradMBv]; framecalc using hm2⟩
                rw [hradMBv]
                rcases hsupp q hq1 hqpr hqn with hqr | hqm
                · exact Nat.dvd_mul_right_of_dvd hqr _
                · have hqle := Nat.le_of_dvd (by omega) hqm
                  by_cases hqe : q = mV.toNat
                  · subst hqe; exact Nat.dvd_mul_left _ _
                  · exfalso; obtain ⟨k, hk⟩ := hqm
                    have hk1 : 1 < k := by
                      cases k with
                      | zero => simp at hk; omega
                      | succ k' => cases k' with | zero => simp at hk; omega | succ _ => omega
                    have hkm : k < mV.toNat := by
                      have : 2 * k ≤ q * k := Nat.mul_le_mul_right k (by omega); omega
                    rcases hmPrime q k (by rw [← hk]; exact Nat.dvd_refl _) with hmq | hmk
                    · exact absurd (Nat.le_of_dvd (by omega) hmq) (by omega)
                    · exact absurd (Nat.le_of_dvd (by omega) hmk) (by omega)
              · have hmEq1 : mV.toNat = 1 := by
                  rw [show (1 : BitVec 64).toNat = 1 from rfl] at hmLe1; omega
                refine hjTail radV mL ⟨stL, hwfL, hExtL, hradPos, hradDvd,
                  fun q hq1 hqpr hqn => ?_, hmL⟩
                rcases hsupp q hq1 hqpr hqn with hqr | hqm
                · exact hqr
                · rw [hmEq1] at hqm; have := Nat.le_of_dvd (by decide) hqm; omega
        · intro jL hjL; wp_unfold
          exact hjL n 1#64 2#64 _ ⟨st, hwf, PoolState.Extends.refl st, hnPos, by decide,
            by decide, by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega,
            Or.inl rfl, Nat.one_dvd _, Nat.dvd_refl _, Nat.gcd_one_left _,
            by rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_mul]; exact Nat.le_refl _,
            fun _ h1 h2 => by rw [show (2#64 : BitVec 64).toNat = 2 from rfl] at h2; omega,
            fun _ _ _ h => Or.inr h, by framecalc using hctxInit⟩

/-- `fmpz_poly_cyclotomic(ctx, res, n) -> {0, 1}`: exact `n`-th cyclotomic polynomial `Φ_n(x)`. -/
theorem fmpz_poly_cyclotomic_wp (Γ : Env)
    (hOne : Γ.Has "fmpz_poly_one" fmpzPolyOneSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInf : Γ.Has "fmpz_poly_inflate" fmpzPolyInflateCapSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec) :
    ∀ xs m Q X, fmpzPolyCyclotomicSpec xs m Q X →
      Func.wp Γ fmpz_poly_cyclotomic.body xs m Q X := by
  rintro ⟨ctx, res, n, ⟨⟩⟩ m Q X ⟨st, ar, alloc, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ := flintPolyCtx_unpack
    (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hptrs := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
    (st := st) (ar := ar) (m := m) (by framecalc using hctx)
  refine fmpz_poly_cyclotomic_cap_wp Γ hOne hFit hAlloc hInf hDivex hSet (ctx, res, n, ()) m Q X
    ⟨pool, arena, st, ar, alloc, dRes, R, hwf, harWf, by framecalc using hptrs,
      fun rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe =>
        ⟨fun h1 Phi hPhi hm' => ?_, fun h0 hm' => ?_⟩⟩
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).1 h1 Phi hPhi
      (by framecalc using h1')
  · have h1' := flintPolyCtxPtrs_to_at
      (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    exact (hQ rc st' ar' alloc' dRes' m' hrc hwf' hExt hAr' hExtAr hCons hNoRe).2 h0
      (by framecalc using h1')

end

end LeanQbe.T.Examples.Flint.Proofs
