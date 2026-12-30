/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiWpHelpers
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Grind
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs: Curve Evaluation & Böhm Knot Insertion (`10`–`17`, Exports 1 & 2)
  (`BRep/Proofs/NurbsSsiCurveWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) Tier-1 total-correctness
WP proofs for Functions `10`–`17` of `NativeBRepNurbsSsi`:
10. `nurbsSsi_eval_deg1_wp`
11. `nurbsSsi_eval_deg2_wp`
12. `nurbsSsi_deg3_q_comp_wp`
13. `nurbsSsi_eval_deg3_wp`
14. `nurbsSsi_eval_rat_curve_wp` (**[EXPORT 1]**)
15. `nurbsSsi_insert_knots_wp`
16. `nurbsSsi_insert_ctrl_wp`
17. `nurbsSsi_knot_insert_curve_wp` (**[EXPORT 2]**)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 0. Private BitVec, Bound, Load/Store & Range Helpers -/

private theorem nsc_bv64_add_nat {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [← ns_bv64_ofInt_ofNat, ← ns_bv64_ofInt_ofNat, ns_bv64_ofInt_add,
      ← Int.natCast_add, ns_bv64_ofInt_ofNat]

private theorem nsc_bv64_sub_nat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  rw [← ns_bv64_ofInt_ofNat, ← ns_bv64_ofInt_ofNat, ns_bv64_ofInt_sub,
      ← Int.ofNat_sub h, ns_bv64_ofInt_ofNat]

private theorem nsc_bv64_mul_nat {a b : Nat} :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  rw [← ns_bv64_ofInt_ofNat, ← ns_bv64_ofInt_ofNat, ns_bv64_ofInt_mul,
      ← Int.natCast_mul, ns_bv64_ofInt_ofNat]

private theorem nsc_bv64_shl2 {k : Nat} (hk : k < 2 ^ 60) :
    BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (k * 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      ns_bv64_ofNat_toNat (n := k) (by omega), ns_bv64_ofNat_toNat (n := k * 4) (by omega),
      Nat.mod_eq_of_lt (by omega)]

private theorem nsc_bv64_ushr2 {k comp : Nat} (hk : k < 2 ^ 60) (hc : comp < 4) :
    BitVec.ofNat 64 (k * 4 + comp) >>> 2 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      ns_bv64_ofNat_toNat (n := k * 4 + comp) (by omega),
      ns_bv64_ofNat_toNat (n := k) (by omega)]
  omega

private theorem nsc_bv64_and3 {k comp : Nat} {m3 : BitVec 64}
    (hk : k < 2 ^ 60) (hc : comp < 4) (hm3 : m3 = 3#64 := by rfl) :
    BitVec.ofNat 64 (k * 4 + comp) &&& m3 = BitVec.ofNat 64 comp := by
  subst hm3
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, ns_bv64_ofNat_toNat (n := k * 4 + comp) (by omega),
      ns_bv64_ofNat_toNat (n := comp) (by omega),
      show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem nsc_bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem nsc_bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem nsc_bv64_sub1_eq (x : BitVec 64) (hx : 1 ≤ x.toNat) :
    x - 1 = BitVec.ofNat 64 (x.toNat - 1) := by
  conv => lhs; rw [nsc_bv64_eq_ofNat_toNat x, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    nsc_bv64_sub_nat hx]

private theorem nsc_bv64_add_ofNat_eq (x : BitVec 64) (d : Nat) :
    x + BitVec.ofNat 64 d = BitVec.ofNat 64 (x.toNat + d) := by
  conv => lhs; rw [nsc_bv64_eq_ofNat_toNat x, nsc_bv64_add_nat]

private theorem nsc_addr_knot_eq (p : BitVec 64) {iBv : BitVec 64} {j : Nat}
    (h : iBv = BitVec.ofNat 64 j) :
    p + 544#64 + iBv * 8#64 = p + BitVec.ofNat 64 (544 + 8 * j) := by
  subst h
  rw [BitVec.add_assoc, show (544#64 : BitVec 64) = BitVec.ofNat 64 544 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      nsc_bv64_mul_nat, nsc_bv64_add_nat, Nat.mul_comm]

private theorem nsc_addr_knot_base_eq (p : BitVec 64) {iBv : BitVec 64} {j : Nat}
    (h : iBv = BitVec.ofNat 64 j) :
    p + 544#64 + iBv * 8#64 = p + 544#64 + BitVec.ofNat 64 (8 * j) := by
  subst h
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, nsc_bv64_mul_nat, Nat.mul_comm]

private theorem nsc_addr_ctrl_eq (p : BitVec 64) {iBv : BitVec 64} {i : Nat}
    (h : iBv = BitVec.ofNat 64 i) :
    p + 32#64 + iBv * 32#64 = p + BitVec.ofNat 64 (32 + 32 * i) := by
  subst h
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      nsc_bv64_mul_nat, nsc_bv64_add_nat, Nat.mul_comm]

private theorem nsc_addr_ctrl_base_eq (p : BitVec 64) {iBv : BitVec 64} {i : Nat}
    (h : iBv = BitVec.ofNat 64 i) :
    p + 32#64 + iBv * 32#64 = p + 32#64 + BitVec.ofNat 64 (32 * i) := by
  subst h
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, nsc_bv64_mul_nat, Nat.mul_comm]

private theorem nsc_addr_ctrl_off_eq (p : BitVec 64) {iBv : BitVec 64} {i : Nat}
    (off : BitVec 64) (h : iBv = BitVec.ofNat 64 i) :
    p + 32#64 + iBv * 32#64 + off = p + BitVec.ofNat 64 (32 + 32 * i) + off :=
  congrArg (· + off) (nsc_addr_ctrl_eq p h)

private theorem nsc_addr_ctrl_base_off_eq (p : BitVec 64) {iBv : BitVec 64} {i : Nat}
    (off : BitVec 64) (h : iBv = BitVec.ofNat 64 i) :
    p + 32#64 + iBv * 32#64 + off = p + 32#64 + BitVec.ofNat 64 (32 * i) + off :=
  congrArg (· + off) (nsc_addr_ctrl_base_eq p h)

private theorem nsc_wp_load64_eq {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a a' v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (ha : a' = a) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a') k) m :=
  ⟨v, ha ▸ h, hk⟩

private theorem nsc_wp_store64_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a a' v v' : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (ha : a' = a) (hv : v' = v)
    (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v') (Arg.var a') k) m :=
  ⟨ha ▸ hok, ha ▸ hv ▸ hk⟩

private theorem nsc_wp_store64_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a a' v : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (ha : a' = a)
    (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var a') k) m :=
  ⟨ha ▸ hok, ha ▸ hk⟩

private theorem nsc_mul_inSym {a b : Int} (A B : Int)
    (ha : nurbsSsiInSym a A) (hb : nurbsSsiInSym b B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    nurbsSsiInSym (a * b) (A * B) := by
  have ha' : a.natAbs ≤ A.toNat := by unfold nurbsSsiInSym at ha; omega
  have hb' : b.natAbs ≤ B.toNat := by unfold nurbsSsiInSym at hb; omega
  have hm : (a * b).natAbs ≤ A.toNat * B.toNat := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha' hb'
  have hAB : ((A.toNat * B.toNat : Nat) : Int) = A * B := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB]
  unfold nurbsSsiInSym; omega

private theorem nsc_add_inSym {a b A B : Int}
    (ha : nurbsSsiInSym a A) (hb : nurbsSsiInSym b B) :
    nurbsSsiInSym (a + b) (A + B) := by
  unfold nurbsSsiInSym at *; omega

private theorem nsc_sub_inSym {a b A B : Int}
    (ha : nurbsSsiInSym a A) (hb : nurbsSsiInSym b B) :
    nurbsSsiInSym (a - b) (A + B) := by
  unfold nurbsSsiInSym at *; omega

private theorem nsc_knots_mono {c : NurbsSsiCurveModel} {mc : Nat} {cb wb : Int}
    (hc : NurbsSsiCurveValid c mc cb wb) :
    ∀ a b, a ≤ b → b < c.nCtrl + c.deg + 1 →
      nurbsSsiKnotAt c.knots a ≤ nurbsSsiKnotAt c.knots b := by
  intro a b hab hb
  induction b with
  | zero => rw [show a = 0 by omega]; exact Int.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact Int.le_refl _
    · exact Int.le_trans (ih (by omega) (by omega))
        ((hc.2.2.2.2.2.2.2.2.2.1 (b + 1) hb).2.2.2.2 (by omega))

private theorem nsc_store_evalOut {p : BitVec 64} (o : NurbsSsiEvalOutModel)
    (hx : NurbsSsiInI64 o.x) (hy : NurbsSsiInI64 o.y) (hz : NurbsSsiInI64 o.z)
    (hw : NurbsSsiInI64 o.w) (hdx : NurbsSsiInI64 o.dx) (hdy : NurbsSsiInI64 o.dy)
    (hdz : NurbsSsiInI64 o.dz) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (NurbsSsiEvalOutSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 o.x)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 o.y)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 o.z)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 o.w)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 o.dx)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofInt 64 o.dy)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 o.dz)
    let m8 := storeMem m7 i64 (p + 56#64) 0#64
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (NurbsSsiEvalOutAt p o ⋆ R) m8 := by
  dsimp only
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hC⟩ := ns_word64Slots_unpack8 hm
  obtain ⟨ok0, s1⟩ := store_cell64 (BitVec.ofInt 64 o.x) (fperm% hC : (cell64 p w0 ⋆ _) m)
  obtain ⟨ok1, s2⟩ := store_cell64 (BitVec.ofInt 64 o.y) (fperm% s1 : (cell64 (p + 8#64) w1 ⋆ _) _)
  obtain ⟨ok2, s3⟩ := store_cell64 (BitVec.ofInt 64 o.z)
    (fperm% s2 : (cell64 (p + 16#64) w2 ⋆ _) _)
  obtain ⟨ok3, s4⟩ := store_cell64 (BitVec.ofInt 64 o.w)
    (fperm% s3 : (cell64 (p + 24#64) w3 ⋆ _) _)
  obtain ⟨ok4, s5⟩ := store_cell64 (BitVec.ofInt 64 o.dx)
    (fperm% s4 : (cell64 (p + 32#64) w4 ⋆ _) _)
  obtain ⟨ok5, s6⟩ := store_cell64 (BitVec.ofInt 64 o.dy)
    (fperm% s5 : (cell64 (p + 40#64) w5 ⋆ _) _)
  obtain ⟨ok6, s7⟩ := store_cell64 (BitVec.ofInt 64 o.dz)
    (fperm% s6 : (cell64 (p + 48#64) w6 ⋆ _) _)
  obtain ⟨ok7, s8⟩ := store_cell64 0#64 (fperm% s7 : (cell64 (p + 56#64) w7 ⋆ _) _)
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
  refine ns_sep_weaken_l (P := cell64 p (BitVec.ofInt 64 o.x) ⋆
    cell64 (p + 8#64) (BitVec.ofInt 64 o.y) ⋆ cell64 (p + 16#64) (BitVec.ofInt 64 o.z) ⋆
    cell64 (p + 24#64) (BitVec.ofInt 64 o.w) ⋆ cell64 (p + 32#64) (BitVec.ofInt 64 o.dx) ⋆
    cell64 (p + 40#64) (BitVec.ofInt 64 o.dy) ⋆ cell64 (p + 48#64) (BitVec.ofInt 64 o.dz) ⋆
    cell64 (p + 56#64) 0#64) (by fperm s8) fun _ hc => ⟨hx, hy, hz, hw, hdx, hdy, hdz, hc⟩

private theorem nsc_word64Slots_to_knotRange (base : BitVec 64) (ks : List Int) :
    ∀ rem idx,
      NurbsSsiWord64Slots (base + BitVec.ofNat 64 (8 * idx)) rem =
        NurbsSsiKnotRangeAt base ks (fun _ => false) idx rem
  | 0, _ => rfl
  | rem + 1, idx => by
    simp only [NurbsSsiWord64Slots, NurbsSsiKnotRangeAt, Bool.false_eq_true, ↓reduceIte]
    have hnext : base + BitVec.ofNat 64 (8 * idx) + 8#64 =
        base + BitVec.ofNat 64 (8 * (idx + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          nsc_bv64_add_nat, show 8 * idx + 8 = 8 * (idx + 1) by omega]
    rw [hnext, nsc_word64Slots_to_knotRange base ks rem (idx + 1)]

private theorem nsc_knotRange_congr {base : BitVec 64} {ks : List Int} {a1 a2 : Nat → Bool} :
    ∀ rem start, (∀ j, start ≤ j → j < start + rem → a1 j = a2 j) →
      NurbsSsiKnotRangeAt base ks a1 start rem = NurbsSsiKnotRangeAt base ks a2 start rem
  | 0, _, _ => rfl
  | rem + 1, start, heq => by
    simp only [NurbsSsiKnotRangeAt]
    rw [heq start (Nat.le_refl _) (by omega),
        nsc_knotRange_congr rem (start + 1) (fun j h1 h2 => heq j (by omega) (by omega))]

private theorem nsc_knotRange_store {base : BitVec 64} {ks : List Int}
    {active : Nat → Bool} {start rem idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlo : start ≤ idx) (hhi : idx < start + rem)
    (hIn : NurbsSsiInI64 (nurbsSsiKnotAt ks idx))
    (hm : (NurbsSsiKnotRangeAt base ks active start rem ⋆ R) m) :
    storeOk m i64 (base + BitVec.ofNat 64 (8 * idx)) ∧
    (NurbsSsiKnotRangeAt base ks (fun j => if j = idx then true else active j) start rem ⋆ R)
      (storeMem m i64 (base + BitVec.ofNat 64 (8 * idx))
        (BitVec.ofInt 64 (nurbsSsiKnotAt ks idx))) := by
  induction rem generalizing start R with
  | zero => omega
  | succ rem ih =>
    unfold NurbsSsiKnotRangeAt at hm ⊢
    by_cases heq : idx = start
    · subst heq
      have hTailEq := nsc_knotRange_congr (base := base) (ks := ks) (a1 := active)
        (a2 := fun j => if j = idx then true else active j) rem (idx + 1)
        (fun j h1 _ => by simp [show j ≠ idx by omega])
      have hHd : ((fun mx => if active idx then
            NurbsSsiInI64 (nurbsSsiKnotAt ks idx) ∧
            cell64 (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofInt 64 (nurbsSsiKnotAt ks idx)) mx
          else ∃ w, cell64 (base + BitVec.ofNat 64 (8 * idx)) w mx) ⋆
          (NurbsSsiKnotRangeAt base ks active (idx + 1) rem ⋆ R)) m := by fperm hm
      have hEx : ((fun mx => ∃ w, cell64 (base + BitVec.ofNat 64 (8 * idx)) w mx) ⋆
          (NurbsSsiKnotRangeAt base ks active (idx + 1) rem ⋆ R)) m := by
        refine ns_sep_weaken_l hHd fun mx hx => ?_
        cases hact : active idx <;> simp only [hact, ↓reduceIte, Bool.false_eq_true] at hx
        · exact hx
        · exact ⟨_, hx.2⟩
      obtain ⟨w0, hC⟩ := ns_sep_ex_l hEx
      obtain ⟨ok, hm'⟩ := store_cell64 (BitVec.ofInt 64 (nurbsSsiKnotAt ks idx)) hC
      refine ⟨ok, ?_⟩
      rw [← hTailEq]
      have hUp := ns_sep_weaken_l hm'
        (P' := fun mx => if (if idx = idx then true else active idx) then
          NurbsSsiInI64 (nurbsSsiKnotAt ks idx) ∧
          cell64 (base + BitVec.ofNat 64 (8 * idx)) (BitVec.ofInt 64 (nurbsSsiKnotAt ks idx)) mx
        else ∃ w, cell64 (base + BitVec.ofNat 64 (8 * idx)) w mx)
        fun mx hx => by simp only [↓reduceIte]; exact ⟨hIn, hx⟩
      fperm hUp
    · let hdPred : Mem 64 → Prop := fun mx => if active start then
        NurbsSsiInI64 (nurbsSsiKnotAt ks start) ∧
        cell64 (base + BitVec.ofNat 64 (8 * start))
          (BitVec.ofInt 64 (nurbsSsiKnotAt ks start)) mx
      else ∃ w, cell64 (base + BitVec.ofNat 64 (8 * start)) w mx
      have hStep := ih (start := start + 1) (R := hdPred ⋆ R) (by omega) (by omega) (by fperm hm)
      refine ⟨hStep.1, ?_⟩
      have hNe : start ≠ idx := fun h => heq h.symm
      have h2 := hStep.2
      dsimp only [hdPred] at h2
      simp only [hNe, ↓reduceIte]
      fperm h2

private theorem nsc_slotArray_to_ctrlRange (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel) :
    ∀ rem idx,
      NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * idx)) rem =
        NurbsSsiCtrlRangeAt base pts (fun _ => false) idx rem
  | 0, _ => rfl
  | rem + 1, idx => by
    simp only [NurbsSsiSlotArray, NurbsSsiCtrlRangeAt, Bool.false_eq_true, ↓reduceIte]
    have hnext : base + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 32 =
        base + BitVec.ofNat 64 (32 * (idx + 1)) := by
      rw [BitVec.add_assoc, nsc_bv64_add_nat, show 32 * idx + 32 = 32 * (idx + 1) by omega]
    rw [hnext, nsc_slotArray_to_ctrlRange base pts rem (idx + 1)]

private theorem nsc_ctrlRange_congr {base : BitVec 64} {pts : List NurbsSsiCtrlPtModel}
    {a1 a2 : Nat → Bool} :
    ∀ rem start, (∀ i, start ≤ i → i < start + rem → a1 i = a2 i) →
      NurbsSsiCtrlRangeAt base pts a1 start rem = NurbsSsiCtrlRangeAt base pts a2 start rem
  | 0, _, _ => rfl
  | rem + 1, start, heq => by
    simp only [NurbsSsiCtrlRangeAt]
    rw [heq start (Nat.le_refl _) (by omega),
        nsc_ctrlRange_congr rem (start + 1) (fun i h1 h2 => heq i (by omega) (by omega))]

private theorem nsc_ctrlRange_store {base inPtr : BitVec 64} {c : NurbsSsiCurveModel}
    {pts : List NurbsSsiCtrlPtModel} {active : Nat → Bool} {start rem idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlo : start ≤ idx) (hhi : idx < start + rem)
    (hCurveRo : ∀ mR, R mR → NurbsSsiCurveRoAt inPtr c mR)
    (hpt : let pt := nurbsSsiCtrlAt pts idx
           NurbsSsiInI64 pt.wx ∧ NurbsSsiInI64 pt.wy ∧
           NurbsSsiInI64 pt.wz ∧ NurbsSsiInI64 pt.w)
    (hm : (NurbsSsiCtrlRangeAt base pts active start rem ⋆ R) m) :
    let a := base + BitVec.ofNat 64 (32 * idx)
    let pt := nurbsSsiCtrlAt pts idx
    let m1 := storeMem m i64 a (BitVec.ofInt 64 pt.wx)
    let m2 := storeMem m1 i64 (a + 8#64) (BitVec.ofInt 64 pt.wy)
    let m3 := storeMem m2 i64 (a + 16#64) (BitVec.ofInt 64 pt.wz)
    let m4 := storeMem m3 i64 (a + 24#64) (BitVec.ofInt 64 pt.w)
    storeOk m i64 a ∧ storeOk m1 i64 (a + 8#64) ∧
    storeOk m2 i64 (a + 16#64) ∧ storeOk m3 i64 (a + 24#64) ∧
    NurbsSsiCurveRoAt inPtr c m1 ∧ NurbsSsiCurveRoAt inPtr c m2 ∧
    NurbsSsiCurveRoAt inPtr c m3 ∧
    (NurbsSsiCtrlRangeAt base pts (fun j => if j = idx then true else active j) start rem ⋆ R)
      m4 := by
  dsimp only
  induction rem generalizing start R with
  | zero => omega
  | succ rem ih =>
    unfold NurbsSsiCtrlRangeAt at hm ⊢
    by_cases heq : idx = start
    · subst heq
      let a := base + BitVec.ofNat 64 (32 * idx)
      let pt := nurbsSsiCtrlAt pts idx
      have hTailEq := nsc_ctrlRange_congr (base := base) (pts := pts) (a1 := active)
        (a2 := fun j => if j = idx then true else active j) rem (idx + 1)
        (fun j h1 _ => by simp [show j ≠ idx by omega])
      have hSlot : (NurbsSsiCtrlPtSlot a ⋆
          (NurbsSsiCtrlRangeAt base pts active (idx + 1) rem ⋆ R)) m := by
        have hHd : ((fun mx => if active idx then NurbsSsiCtrlPtAt a pt mx
            else NurbsSsiCtrlPtSlot a mx) ⋆
            (NurbsSsiCtrlRangeAt base pts active (idx + 1) rem ⋆ R)) m := by fperm hm
        refine ns_sep_weaken_l hHd fun mx hx => ?_
        cases hact : active idx <;> simp only [hact, ↓reduceIte, Bool.false_eq_true] at hx
        · exact hx
        · rcases hx with ⟨_, _, _, _, hC⟩
          simp only [NurbsSsiCtrlPtSlot, NurbsSsiWord64Slots]
          rw [show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl,
              show a + 16#64 + 8#64 = a + 24#64 by rw [BitVec.add_assoc]; rfl]
          have h0 : (cell64 a (BitVec.ofInt 64 pt.wx) ⋆
              (cell64 (a + 8#64) (BitVec.ofInt 64 pt.wy) ⋆
               (cell64 (a + 16#64) (BitVec.ofInt 64 pt.wz) ⋆
                (cell64 (a + 24#64) (BitVec.ofInt 64 pt.w) ⋆ emp)))) mx := by fperm hC
          refine ns_w64 (ns_sep_weaken_r h0 fun _ h1 => ?_)
          refine ns_w64 (ns_sep_weaken_r h1 fun _ h2 => ?_)
          refine ns_w64 (ns_sep_weaken_r h2 fun _ h3 => ns_w64 h3)
      obtain ⟨w0, w1, w2, w3, hC⟩ := ns_word64Slots_unpack4 hSlot
      obtain ⟨ok0, s1⟩ := store_cell64 (BitVec.ofInt 64 pt.wx) (fperm% hC : (cell64 a w0 ⋆ _) m)
      obtain ⟨ok1, s2⟩ := store_cell64 (BitVec.ofInt 64 pt.wy)
        (fperm% s1 : (cell64 (a + 8#64) w1 ⋆ _) _)
      obtain ⟨ok2, s3⟩ := store_cell64 (BitVec.ofInt 64 pt.wz)
        (fperm% s2 : (cell64 (a + 16#64) w2 ⋆ _) _)
      obtain ⟨ok3, s4⟩ := store_cell64 (BitVec.ofInt 64 pt.w)
        (fperm% s3 : (cell64 (a + 24#64) w3 ⋆ _) _)
      refine ⟨ok0, ok1, ok2, ok3,
        ns_frame_curve (fperm% s1 : (_ ⋆ R) _) hCurveRo,
        ns_frame_curve (fperm% s2 : (_ ⋆ R) _) hCurveRo,
        ns_frame_curve (fperm% s3 : (_ ⋆ R) _) hCurveRo, ?_⟩
      rw [← hTailEq]
      have hUp := ns_sep_weaken_l
        (P := cell64 a (BitVec.ofInt 64 pt.wx) ⋆ cell64 (a + 8#64) (BitVec.ofInt 64 pt.wy) ⋆
          cell64 (a + 16#64) (BitVec.ofInt 64 pt.wz) ⋆ cell64 (a + 24#64) (BitVec.ofInt 64 pt.w))
        (P' := fun mx => if (if idx = idx then true else active idx) then
          NurbsSsiCtrlPtAt a pt mx else NurbsSsiCtrlPtSlot a mx)
        (Q := NurbsSsiCtrlRangeAt base pts active (idx + 1) rem ⋆ R) (by fperm s4)
        fun _ hc => by simp only [↓reduceIte]; exact ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2, hc⟩
      fperm hUp
    · let hdPred : Mem 64 → Prop := fun mx => if active start then
        NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (32 * start)) (nurbsSsiCtrlAt pts start) mx
      else NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * start)) mx
      have hStep := ih (start := start + 1) (R := hdPred ⋆ R) (by omega) (by omega)
        (fun mR hR => ns_frame_curve hR hCurveRo) (by fperm hm)
      refine ⟨hStep.1, hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hStep.2.2.2.2.1,
        hStep.2.2.2.2.2.1, hStep.2.2.2.2.2.2.1, ?_⟩
      have hNe : start ≠ idx := fun h => heq h.symm
      have h2 := hStep.2.2.2.2.2.2.2
      dsimp only [hdPred] at h2
      simp only [hNe, ↓reduceIte]
      fperm h2

/-! ## 1. `NurbsSsiInI64` Bound Lemmas for Curve Eval & Knot Insertion -/

private theorem nsc_evalDeg1_inI64 {c : NurbsSsiCurveModel} {k : Nat} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 16 65536 2048) (hd : c.deg = 1)
    (hk1 : 1 ≤ k) (hkn : k < c.nCtrl)
    (htd1 : 1 ≤ tDen) (htd10 : tDen ≤ 10) (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen) :
    let o := nurbsSsiEvalDeg1 c k tNum tDen
    NurbsSsiInI64 o.x ∧ NurbsSsiInI64 o.y ∧ NurbsSsiInI64 o.z ∧ NurbsSsiInI64 o.w ∧
    NurbsSsiInI64 o.dx ∧ NurbsSsiInI64 o.dy ∧ NurbsSsiInI64 o.dz := by
  obtain ⟨_, _, _, _, _, _, hks1, hks8, hctrl, hknots, _⟩ := hc
  have htau : nurbsSsiInSym (c.knotScale * tNum) 80 :=
    nsc_mul_inSym 8 10 (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
      (by decide) (by decide)
  have huk := (hknots k (by omega)).2.2
  have huk1 := (hknots (k + 1) (by omega)).2.2
  have ha0 : nurbsSsiInSym (tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) 160 :=
    nsc_sub_inSym (nsc_mul_inSym 10 8 (by unfold nurbsSsiInSym; omega)
      (by unfold nurbsSsiInSym; omega) (by decide) (by decide)) htau
  have ha1 : nurbsSsiInSym (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) 160 :=
    nsc_sub_inSym htau (nsc_mul_inSym 10 8 (by unfold nurbsSsiInSym; omega)
      (by unfold nurbsSsiInSym; omega) (by decide) (by decide))
  have hp0 := hctrl (k - 1) (by omega); have hp1 := hctrl k (by omega)
  have hw0 : nurbsSsiInSym (nurbsSsiCtrlAt c.ctrl (k - 1)).w 2048 := by unfold nurbsSsiInSym; omega
  have hw1 : nurbsSsiInSym (nurbsSsiCtrlAt c.ctrl k).w 2048 := by unfold nurbsSsiInSym; omega
  have hC {u v : Int} (hu : nurbsSsiInSym u 65536) (hv : nurbsSsiInSym v 65536) :
      NurbsSsiInI64 ((tDen * nurbsSsiKnotAt c.knots (k + 1) - c.knotScale * tNum) * u +
        (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots k) * v) :=
    ns_inI64_of_sym (nsc_add_inSym (nsc_mul_inSym 160 65536 ha0 hu (by decide) (by decide))
      (nsc_mul_inSym 160 65536 ha1 hv (by decide) (by decide))) (by decide)
  have hD {u v : Int} (hu : nurbsSsiInSym u 65536) (hv : nurbsSsiInSym v 65536) :
      NurbsSsiInI64 ((nurbsSsiCtrlAt c.ctrl (k - 1)).w * v - u * (nurbsSsiCtrlAt c.ctrl k).w) :=
    ns_inI64_of_sym (nsc_sub_inSym (nsc_mul_inSym 2048 65536 hw0 hv (by decide) (by decide))
      (nsc_mul_inSym 65536 2048 hu hw1 (by decide) (by decide))) (by decide)
  exact ⟨hC hp0.1 hp1.1, hC hp0.2.1 hp1.2.1, hC hp0.2.2.1 hp1.2.2.1,
    ns_inI64_of_sym (nsc_add_inSym (nsc_mul_inSym 160 2048 ha0 hw0 (by decide) (by decide))
      (nsc_mul_inSym 160 2048 ha1 hw1 (by decide) (by decide))) (by decide),
    hD hp0.1 hp1.1, hD hp0.2.1 hp1.2.1, hD hp0.2.2.1 hp1.2.2.1⟩

private theorem nsc_evalDeg2_inI64 {c : NurbsSsiCurveModel} {k : Nat} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 16 65536 2048) (hd : c.deg = 2)
    (hk2 : 2 ≤ k) (hkn : k < c.nCtrl)
    (htd1 : 1 ≤ tDen) (htd10 : tDen ≤ 10) (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen) :
    let o := nurbsSsiEvalDeg2 c k tNum tDen
    NurbsSsiInI64 o.x ∧ NurbsSsiInI64 o.y ∧ NurbsSsiInI64 o.z ∧ NurbsSsiInI64 o.w ∧
    NurbsSsiInI64 o.dx ∧ NurbsSsiInI64 o.dy ∧ NurbsSsiInI64 o.dz := by
  obtain ⟨_, _, _, _, _, _, hks1, hks8, hctrl, hknots, _⟩ := hc
  let tauQ := c.knotScale * tNum
  let ukm1 := nurbsSsiKnotAt c.knots (k - 1); let uk := nurbsSsiKnotAt c.knots k
  let ukp1 := nurbsSsiKnotAt c.knots (k + 1); let ukp2 := nurbsSsiKnotAt c.knots (k + 2)
  have hkm1 := (hknots (k - 1) (by omega)).2.2; have hk0 := (hknots k (by omega)).2.2
  have hkp1 := (hknots (k + 1) (by omega)).2.2; have hkp2 := (hknots (k + 2) (by omega)).2.2
  have htau : nurbsSsiInSym tauQ 80 :=
    nsc_mul_inSym 8 10 (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
      (by decide) (by decide)
  have htu (u : Int) (hu0 : 0 ≤ u) (hu8 : u ≤ c.knotScale) : nurbsSsiInSym (tDen * u) 80 :=
    nsc_mul_inSym 10 8 (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
      (by decide) (by decide)
  have hr00 : nurbsSsiInSym (tDen * ukp1 - tauQ) 160 :=
    nsc_sub_inSym (htu ukp1 hkp1.1 hkp1.2.1) htau
  have hr01 : nurbsSsiInSym (tauQ - tDen * ukm1) 160 :=
    nsc_sub_inSym htau (htu ukm1 hkm1.1 hkm1.2.1)
  have hr10 : nurbsSsiInSym (tDen * ukp2 - tauQ) 160 :=
    nsc_sub_inSym (htu ukp2 hkp2.1 hkp2.2.1) htau
  have hr11 : nurbsSsiInSym (tauQ - tDen * uk) 160 := nsc_sub_inSym htau (htu uk hk0.1 hk0.2.1)
  have hc0 : nurbsSsiInSym ((tDen * ukp1 - tauQ) * (ukp2 - uk)) 2560 :=
    nsc_mul_inSym 160 16 hr00 (by unfold nurbsSsiInSym; omega) (by decide) (by decide)
  have hc1 : nurbsSsiInSym ((tauQ - tDen * uk) * (ukp1 - ukm1)) 2560 :=
    nsc_mul_inSym 160 16 hr11 (by unfold nurbsSsiInSym; omega) (by decide) (by decide)
  have hp0 := hctrl (k - 2) (by omega); have hp1 := hctrl (k - 1) (by omega)
  have hp2 := hctrl k (by omega)
  have hw0 : nurbsSsiInSym (nurbsSsiCtrlAt c.ctrl (k - 2)).w 2048 := by unfold nurbsSsiInSym; omega
  have hw1 : nurbsSsiInSym (nurbsSsiCtrlAt c.ctrl (k - 1)).w 2048 := by unfold nurbsSsiInSym; omega
  have hw2 : nurbsSsiInSym (nurbsSsiCtrlAt c.ctrl k).w 2048 := by unfold nurbsSsiInSym; omega
  have hq0w : nurbsSsiInSym ((tDen * ukp1 - tauQ) * (nurbsSsiCtrlAt c.ctrl (k - 2)).w +
      (tauQ - tDen * ukm1) * (nurbsSsiCtrlAt c.ctrl (k - 1)).w) 655360 :=
    nsc_add_inSym (nsc_mul_inSym 160 2048 hr00 hw0 (by decide) (by decide))
      (nsc_mul_inSym 160 2048 hr01 hw1 (by decide) (by decide))
  have hq1w : nurbsSsiInSym ((tDen * ukp2 - tauQ) * (nurbsSsiCtrlAt c.ctrl (k - 1)).w +
      (tauQ - tDen * uk) * (nurbsSsiCtrlAt c.ctrl k).w) 655360 :=
    nsc_add_inSym (nsc_mul_inSym 160 2048 hr10 hw1 (by decide) (by decide))
      (nsc_mul_inSym 160 2048 hr11 hw2 (by decide) (by decide))
  have hq0c {a b : Int} (ha : nurbsSsiInSym a 65536) (hb : nurbsSsiInSym b 65536) :
      nurbsSsiInSym ((tDen * ukp1 - tauQ) * a + (tauQ - tDen * ukm1) * b) 20971520 :=
    nsc_add_inSym (nsc_mul_inSym 160 65536 hr00 ha (by decide) (by decide))
      (nsc_mul_inSym 160 65536 hr01 hb (by decide) (by decide))
  have hq1c {a b : Int} (ha : nurbsSsiInSym a 65536) (hb : nurbsSsiInSym b 65536) :
      nurbsSsiInSym ((tDen * ukp2 - tauQ) * a + (tauQ - tDen * uk) * b) 20971520 :=
    nsc_add_inSym (nsc_mul_inSym 160 65536 hr10 ha (by decide) (by decide))
      (nsc_mul_inSym 160 65536 hr11 hb (by decide) (by decide))
  have hPos {q0 q1 : Int} (hq0 : nurbsSsiInSym q0 20971520) (hq1 : nurbsSsiInSym q1 20971520) :
      NurbsSsiInI64 (((tDen * ukp1 - tauQ) * (ukp2 - uk)) * q0 +
        ((tauQ - tDen * uk) * (ukp1 - ukm1)) * q1) :=
    ns_inI64_of_sym (nsc_add_inSym (nsc_mul_inSym 2560 20971520 hc0 hq0 (by decide) (by decide))
      (nsc_mul_inSym 2560 20971520 hc1 hq1 (by decide) (by decide))) (by decide)
  have hTan {q0 q1 : Int} (hq0 : nurbsSsiInSym q0 20971520) (hq1 : nurbsSsiInSym q1 20971520) :
      NurbsSsiInI64 (((tDen * ukp1 - tauQ) * (nurbsSsiCtrlAt c.ctrl (k - 2)).w +
        (tauQ - tDen * ukm1) * (nurbsSsiCtrlAt c.ctrl (k - 1)).w) * q1 -
        q0 * ((tDen * ukp2 - tauQ) * (nurbsSsiCtrlAt c.ctrl (k - 1)).w +
        (tauQ - tDen * uk) * (nurbsSsiCtrlAt c.ctrl k).w)) :=
    ns_inI64_of_sym (nsc_sub_inSym (nsc_mul_inSym 655360 20971520 hq0w hq1 (by decide) (by decide))
      (nsc_mul_inSym 20971520 655360 hq0 hq1w (by decide) (by decide))) (by decide)
  exact ⟨hPos (hq0c hp0.1 hp1.1) (hq1c hp1.1 hp2.1),
    hPos (hq0c hp0.2.1 hp1.2.1) (hq1c hp1.2.1 hp2.2.1),
    hPos (hq0c hp0.2.2.1 hp1.2.2.1) (hq1c hp1.2.2.1 hp2.2.2.1),
    ns_inI64_of_sym (nsc_add_inSym (nsc_mul_inSym 2560 655360 hc0 hq0w (by decide) (by decide))
      (nsc_mul_inSym 2560 655360 hc1 hq1w (by decide) (by decide))) (by decide),
    hTan (hq0c hp0.1 hp1.1) (hq1c hp1.1 hp2.1),
    hTan (hq0c hp0.2.1 hp1.2.1) (hq1c hp1.2.1 hp2.2.1),
    hTan (hq0c hp0.2.2.1 hp1.2.2.1) (hq1c hp1.2.2.1 hp2.2.2.1)⟩

private theorem nsc_deg3_lin_bound {u0 u1 u3 u4 tDen T : Int}
    (hu0 : 0 ≤ u0) (hu01 : u0 ≤ u1) (hu13 : u1 ≤ u3) (hu34 : u3 ≤ u4) (hu4 : u4 ≤ 8)
    (htd1 : 1 ≤ tDen) (htd10 : tDen ≤ 10) (hT0 : 0 ≤ T) (hT8 : T ≤ 8 * tDen) :
    ((tDen * u3 - T).natAbs : Int) * (u4 - u1) + ((T - tDen * u1).natAbs : Int) * (u3 - u0) ≤
      640 := by
  have hstep : ((tDen * u3 - T).natAbs : Int) * (u4 - u1) +
      ((T - tDen * u1).natAbs : Int) * (u3 - u0) ≤
      ((tDen * u3 - T).natAbs : Int) * (8 - u1) + ((T - tDen * u1).natAbs : Int) * u3 := by
    have h1 := Int.mul_le_mul_of_nonneg_left (show u4 - u1 ≤ 8 - u1 by omega)
      (Int.natCast_nonneg (tDen * u3 - T).natAbs)
    have h2 := Int.mul_le_mul_of_nonneg_left (show u3 - u0 ≤ u3 by omega)
      (Int.natCast_nonneg (T - tDen * u1).natAbs)
    omega
  have hmain : ((tDen * u3 - T).natAbs : Int) * (8 - u1) +
      ((T - tDen * u1).natAbs : Int) * u3 ≤ 64 * tDen := by
    by_cases h1 : T ≤ tDen * u1
    · have hU13 : tDen * u1 ≤ tDen * u3 := Int.mul_le_mul_of_nonneg_left hu13 (by omega)
      rw [show ((tDen * u3 - T).natAbs : Int) = tDen * u3 - T by omega,
          show ((T - tDen * u1).natAbs : Int) = tDen * u1 - T by omega]
      have hId : (tDen * u3 - T) * (8 - u1) + (tDen * u1 - T) * u3 =
          8 * (tDen * u3) - T * (8 + u3 - u1) := by grind
      rw [hId]
      have hTn : 0 ≤ T * (8 + u3 - u1) := Int.mul_nonneg hT0 (by omega)
      have hU3 : tDen * u3 ≤ tDen * 8 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · by_cases h2 : T ≤ tDen * u3
      · rw [show ((tDen * u3 - T).natAbs : Int) = tDen * u3 - T by omega,
            show ((T - tDen * u1).natAbs : Int) = T - tDen * u1 by omega]
        have hA := Int.mul_le_mul_of_nonneg_left (show 8 - u1 ≤ 8 by omega)
          (by omega : 0 ≤ tDen * u3 - T)
        have hB := Int.mul_le_mul_of_nonneg_left (show u3 ≤ 8 by omega)
          (by omega : 0 ≤ T - tDen * u1)
        have hSum : (tDen * u3 - T) * 8 + (T - tDen * u1) * 8 = tDen * (u3 - u1) * 8 := by grind
        have hU : tDen * (u3 - u1) ≤ tDen * 8 :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have hU13 : tDen * u1 ≤ tDen * u3 := Int.mul_le_mul_of_nonneg_left hu13 (by omega)
        rw [show ((tDen * u3 - T).natAbs : Int) = T - tDen * u3 by omega,
            show ((T - tDen * u1).natAbs : Int) = T - tDen * u1 by omega]
        have hId : (T - tDen * u3) * (8 - u1) + (T - tDen * u1) * u3 =
            T * (8 + u3 - u1) - 8 * (tDen * u3) := by grind
        rw [hId]
        have hTle : T * (8 + u3 - u1) ≤ (8 * tDen) * (8 + u3 - u1) :=
          Int.mul_le_mul_of_nonneg_right hT8 (by omega)
        have hRhs : (8 * tDen) * (8 + u3 - u1) - 8 * (tDen * u3) = 8 * (tDen * (8 - u1)) := by
          grind
        have hU1 : tDen * (8 - u1) ≤ tDen * 8 :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
  omega

private theorem nsc_deg3_q_inSym {c : NurbsSsiCurveModel} {k comp : Nat} {tNum tDen P : Int}
    {isQ1 : Bool} (hc : NurbsSsiCurveValid c 16 65536 2048) (hd : c.deg = 3)
    (hk3 : 3 ≤ k) (hkn : k < c.nCtrl) (hP : 0 ≤ P)
    (htd1 : 1 ≤ tDen) (htd10 : tDen ≤ 10) (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen)
    (hpBnd : ∀ j, j < c.nCtrl → nurbsSsiInSym (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl j) comp) P) :
    nurbsSsiInSym (nurbsSsiDeg3QComp c k comp tNum tDen isQ1) (102400 * P) := by
  have hmono := nsc_knots_mono hc
  obtain ⟨_, _, _, _, _, _, hks1, hks8, _, hknots, _⟩ := hc
  unfold nurbsSsiDeg3QComp; dsimp only
  let base := if !isQ1 then k - 3 else k - 2; let kb := if !isQ1 then k - 2 else k - 1
  have hbase2 : base + 2 < c.nCtrl := by dsimp [base]; cases isQ1 <;> simp <;> omega
  have hkb4 : kb + 4 < c.nCtrl + c.deg + 1 := by dsimp [kb]; cases isQ1 <;> simp <;> omega
  let tauQ := c.knotScale * tNum
  let u0 := nurbsSsiKnotAt c.knots kb; let u1 := nurbsSsiKnotAt c.knots (kb + 1)
  let u3 := nurbsSsiKnotAt c.knots (kb + 3); let u4 := nurbsSsiKnotAt c.knots (kb + 4)
  have hu0 : 0 ≤ u0 := (hknots kb (by omega)).2.2.1
  have hu4 : u4 ≤ 8 := by have := (hknots (kb + 4) hkb4).2.2.2.1; omega
  have hu01 : u0 ≤ u1 := hmono kb (kb + 1) (by omega) (by omega)
  have hu13 : u1 ≤ u3 := hmono (kb + 1) (kb + 3) (by omega) (by omega)
  have hu34 : u3 ≤ u4 := hmono (kb + 3) (kb + 4) (by omega) hkb4
  have hT0 : 0 ≤ tauQ := Int.mul_nonneg (by omega) ht0
  have hT8 : tauQ ≤ 8 * tDen := by have := Int.mul_le_mul hks8 ht1 ht0 (by decide); omega
  have hlin := nsc_deg3_lin_bound hu0 hu01 hu13 hu34 hu4 htd1 htd10 hT0 hT8
  have hdiff (u : Int) (h0 : 0 ≤ u) (h8 : u ≤ 8) : nurbsSsiInSym (tDen * u - tauQ) 80 := by
    have := Int.mul_nonneg (show 0 ≤ tDen by omega) h0
    have := Int.mul_le_mul htd10 h8 h0 (by decide); unfold nurbsSsiInSym; omega
  have hdiffR (u : Int) (h0 : 0 ≤ u) (h8 : u ≤ 8) : nurbsSsiInSym (tauQ - tDen * u) 80 := by
    have := hdiff u h0 h8; unfold nurbsSsiInSym at *; omega
  let p0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl base) comp
  let p1 := nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 1)) comp
  let p2 := nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 2)) comp
  have h160 : 80 * P + 80 * P = 160 * P := by omega
  have hra : nurbsSsiInSym ((tDen * u3 - tauQ) * p0 + (tauQ - tDen * u0) * p1) (160 * P) := by
    have h := nsc_add_inSym
      (nsc_mul_inSym 80 P (hdiff u3 (by omega) (by omega)) (hpBnd base (by omega)) (by decide) hP)
      (nsc_mul_inSym 80 P (hdiffR u0 hu0 (by omega)) (hpBnd (base + 1) (by omega)) (by decide) hP)
    rwa [h160] at h
  have hrb : nurbsSsiInSym ((tDen * u4 - tauQ) * p1 + (tauQ - tDen * u1) * p2) (160 * P) := by
    have h := nsc_add_inSym
      (nsc_mul_inSym 80 P (hdiff u4 (by omega) hu4) (hpBnd (base + 1) (by omega)) (by decide) hP)
      (nsc_mul_inSym 80 P (hdiffR u1 (by omega) (by omega)) (hpBnd (base + 2) hbase2)
        (by decide) hP)
    rwa [h160] at h
  have h160P : 0 ≤ 160 * P := Int.mul_nonneg (by decide) hP
  have hA := nsc_mul_inSym (((tDen * u3 - tauQ).natAbs : Int) * (u4 - u1)) (160 * P)
    (nsc_mul_inSym (a := tDen * u3 - tauQ) (b := u4 - u1)
      ((tDen * u3 - tauQ).natAbs : Int) (u4 - u1)
      (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
      (Int.natCast_nonneg _) (by omega))
    hra (Int.mul_nonneg (Int.natCast_nonneg _) (by omega)) h160P
  have hB := nsc_mul_inSym (((tauQ - tDen * u1).natAbs : Int) * (u3 - u0)) (160 * P)
    (nsc_mul_inSym (a := tauQ - tDen * u1) (b := u3 - u0)
      ((tauQ - tDen * u1).natAbs : Int) (u3 - u0)
      (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
      (Int.natCast_nonneg _) (by omega))
    hrb (Int.mul_nonneg (Int.natCast_nonneg _) (by omega)) h160P
  have hSum := nsc_add_inSym hA hB
  have hBndLe : (((tDen * u3 - tauQ).natAbs : Int) * (u4 - u1)) * (160 * P) +
      (((tauQ - tDen * u1).natAbs : Int) * (u3 - u0)) * (160 * P) ≤ 102400 * P := by
    rw [← Int.add_mul]
    have hm := Int.mul_le_mul_of_nonneg_right hlin h160P
    have h640 : 640 * (160 * P) = 102400 * P := by omega
    omega
  change nurbsSsiInSym ((tDen * u3 - tauQ) * (u4 - u1) * ((tDen * u3 - tauQ) * p0 +
      (tauQ - tDen * u0) * p1) + (tauQ - tDen * u1) * (u3 - u0) * ((tDen * u4 - tauQ) * p1 +
      (tauQ - tDen * u1) * p2)) (102400 * P)
  unfold nurbsSsiInSym at hSum ⊢; omega

private theorem nsc_evalDeg3_inI64 {c : NurbsSsiCurveModel} {k : Nat} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 16 65536 2048) (hd : c.deg = 3)
    (hk3 : 3 ≤ k) (hkn : k < c.nCtrl)
    (htd1 : 1 ≤ tDen) (htd10 : tDen ≤ 10) (ht0 : 0 ≤ tNum) (ht1 : tNum ≤ tDen) :
    let o := nurbsSsiEvalDeg3 c k tNum tDen
    NurbsSsiInI64 o.x ∧ NurbsSsiInI64 o.y ∧ NurbsSsiInI64 o.z ∧ NurbsSsiInI64 o.w ∧
    NurbsSsiInI64 o.dx ∧ NurbsSsiInI64 o.dy ∧ NurbsSsiInI64 o.dz := by
  have hqC (comp : Nat) (hcomp : comp < 3) (isQ1 : Bool) :
      nurbsSsiInSym (nurbsSsiDeg3QComp c k comp tNum tDen isQ1) (102400 * 65536) :=
    nsc_deg3_q_inSym hc hd hk3 hkn (by decide) htd1 htd10 ht0 ht1 fun j hj => by
      have hp := hc.2.2.2.2.2.2.2.2.1 j hj; unfold nurbsSsiCtrlComp
      rcases (by omega : comp = 0 ∨ comp = 1 ∨ comp = 2) with rfl | rfl | rfl <;>
        simp [hp.1, hp.2.1, hp.2.2.1]
  have hqW (isQ1 : Bool) :
      nurbsSsiInSym (nurbsSsiDeg3QComp c k 3 tNum tDen isQ1) (102400 * 2048) :=
    nsc_deg3_q_inSym hc hd hk3 hkn (by decide) htd1 htd10 ht0 ht1 fun j hj => by
      have hp := hc.2.2.2.2.2.2.2.2.1 j hj
      simp only [nurbsSsiCtrlComp, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
      unfold nurbsSsiInSym; omega
  obtain ⟨_, _, _, _, _, _, hks1, hks8, _, hknots, _⟩ := hc
  let tauQ := c.knotScale * tNum
  have htau0 : 0 ≤ tauQ := Int.mul_nonneg (by omega) ht0
  have htau80 : tauQ ≤ 80 := by
    have := Int.mul_le_mul hks8 (by omega : tNum ≤ 10) ht0 (by decide); omega
  have hkB {j : Nat} (hj : j < c.nCtrl + c.deg + 1) :
      0 ≤ nurbsSsiKnotAt c.knots j ∧ nurbsSsiKnotAt c.knots j ≤ 8 := by
    have := (hknots j hj).2.2; omega
  have hkm2 := hkB (j := k - 2) (by omega); have hkm1 := hkB (j := k - 1) (by omega)
  have hk0 := hkB (j := k) (by omega); have hkp1 := hkB (j := k + 1) (by omega)
  have hkp2 := hkB (j := k + 2) (by omega); have hkp3 := hkB (j := k + 3) (by omega)
  have hc0 : nurbsSsiInSym ((tDen * nurbsSsiKnotAt c.knots (k + 1) - tauQ) *
      ((nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k) *
       (nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots k))) 5120 :=
    nsc_mul_inSym 80 64 (by
      have := Int.mul_nonneg (show 0 ≤ tDen by omega) hkp1.1
      have := Int.mul_le_mul htd10 hkp1.2 hkp1.1 (by decide); unfold nurbsSsiInSym; omega)
      (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
        (by decide) (by decide)) (by decide) (by decide)
  have hc1 : nurbsSsiInSym ((tauQ - tDen * nurbsSsiKnotAt c.knots k) *
      ((nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 2)) *
       (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1)))) 5120 :=
    nsc_mul_inSym 80 64 (by
      have := Int.mul_nonneg (show 0 ≤ tDen by omega) hk0.1
      have := Int.mul_le_mul htd10 hk0.2 hk0.1 (by decide); unfold nurbsSsiInSym; omega)
      (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
        (by decide) (by decide)) (by decide) (by decide)
  have hPos (comp : Nat) (hcomp : comp < 3) :
      NurbsSsiInI64 (((tDen * nurbsSsiKnotAt c.knots (k + 1) - tauQ) *
        ((nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k) *
         (nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots k))) *
        nurbsSsiDeg3QComp c k comp tNum tDen false +
        ((tauQ - tDen * nurbsSsiKnotAt c.knots k) *
        ((nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 2)) *
         (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k - 1)))) *
        nurbsSsiDeg3QComp c k comp tNum tDen true) :=
    ns_inI64_of_sym (nsc_add_inSym
      (nsc_mul_inSym 5120 (102400 * 65536) hc0 (hqC comp hcomp false) (by decide) (by decide))
      (nsc_mul_inSym 5120 (102400 * 65536) hc1 (hqC comp hcomp true) (by decide) (by decide)))
      (by decide)
  have hTan (comp : Nat) (hcomp : comp < 3) :
      NurbsSsiInI64 (nurbsSsiDeg3QComp c k 3 tNum tDen false *
          nurbsSsiDeg3QComp c k comp tNum tDen true -
        nurbsSsiDeg3QComp c k comp tNum tDen false *
          nurbsSsiDeg3QComp c k 3 tNum tDen true) :=
    ns_inI64_of_sym (nsc_sub_inSym
      (nsc_mul_inSym (102400 * 2048) (102400 * 65536) (hqW false) (hqC comp hcomp true)
        (by decide) (by decide))
      (nsc_mul_inSym (102400 * 65536) (102400 * 2048) (hqC comp hcomp false) (hqW true)
        (by decide) (by decide))) (by decide)
  exact ⟨hPos 0 (by decide), hPos 1 (by decide), hPos 2 (by decide),
    ns_inI64_of_sym (nsc_add_inSym
      (nsc_mul_inSym 5120 (102400 * 2048) hc0 (hqW false) (by decide) (by decide))
      (nsc_mul_inSym 5120 (102400 * 2048) hc1 (hqW true) (by decide) (by decide))) (by decide),
    hTan 0 (by decide), hTan 1 (by decide), hTan 2 (by decide)⟩

private theorem nsc_insertKnot_inI64 {c : NurbsSsiCurveModel} {k j : Nat} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 15 4096 256) (_hdk : c.deg ≤ k) (hkn : k < c.nCtrl)
    (htd1 : 1 ≤ tDen) (htd8 : tDen ≤ 8) (ht0 : 0 < tNum) (ht1 : tNum < tDen)
    (hj : j < c.nCtrl + c.deg + 2) :
    NurbsSsiInI64 (nurbsSsiInsertKnotAt c k tNum tDen j) := by
  obtain ⟨_, _, _, _, _, _, hks1, hks8, _, hknots, _⟩ := hc
  unfold nurbsSsiInsertKnotAt
  split
  · have := (hknots j (by omega)).2.2
    exact ns_inI64_of_sym (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega)
      (by unfold nurbsSsiInSym; omega) (by decide) (by decide)) (by decide)
  · split
    · exact ns_inI64_of_sym (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega)
        (by unfold nurbsSsiInSym; omega) (by decide) (by decide)) (by decide)
    · have := (hknots (j - 1) (by omega)).2.2
      exact ns_inI64_of_sym (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega)
        (by unfold nurbsSsiInSym; omega) (by decide) (by decide)) (by decide)

private theorem nsc_insertCtrl_inI64 {c : NurbsSsiCurveModel} {k i : Nat} {tNum tDen : Int}
    (hc : NurbsSsiCurveValid c 15 4096 256) (hdk : c.deg ≤ k) (hkn : k < c.nCtrl)
    (htd1 : 1 ≤ tDen) (htd8 : tDen ≤ 8) (ht0 : 0 < tNum) (ht1 : tNum < tDen)
    (hi : i ≤ c.nCtrl) :
    let pt := nurbsSsiInsertCtrlAt c k tNum tDen i
    NurbsSsiInI64 pt.wx ∧ NurbsSsiInI64 pt.wy ∧ NurbsSsiInI64 pt.wz ∧ NurbsSsiInI64 pt.w := by
  obtain ⟨_, _, hd1, hd3, hdn, _, hks1, hks8, hctrl, hknots, _⟩ := hc
  unfold nurbsSsiInsertCtrlAt; dsimp only
  have hkB {j : Nat} (hj : j < c.nCtrl + c.deg + 1) :
      0 ≤ nurbsSsiKnotAt c.knots j ∧ nurbsSsiKnotAt c.knots j ≤ 8 := by
    have := (hknots j hj).2.2; omega
  have hd0 : nurbsSsiInSym (nurbsSsiKnotAt c.knots (k + 1) -
      nurbsSsiKnotAt c.knots (k + 1 - c.deg)) 8 := by
    have := hkB (j := k + 1) (by omega); have := hkB (j := k + 1 - c.deg) (by omega)
    unfold nurbsSsiInSym; omega
  have hd1B : nurbsSsiInSym (if 2 ≤ c.deg then
      nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg) else 1) 8 := by
    split
    · have := hkB (j := k + 2) (by omega); have := hkB (j := k + 2 - c.deg) (by omega)
      unfold nurbsSsiInSym; omega
    · unfold nurbsSsiInSym; omega
  have hd2B : nurbsSsiInSym (if c.deg = 3 then
      nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1) 8 := by
    split
    · have := hkB (j := k + 3) (by omega); have := hkB (j := k) (by omega)
      unfold nurbsSsiInSym; omega
    · unfold nurbsSsiInSym; omega
  let dAll := tDen * (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
    (if 2 ≤ c.deg then nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg)
      else 1) *
    (if c.deg = 3 then nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1)
  have hdAll : nurbsSsiInSym dAll 4096 :=
    nsc_mul_inSym 512 8 (nsc_mul_inSym 64 8 (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega)
      hd0 (by decide) (by decide)) hd1B (by decide) (by decide)) hd2B (by decide) (by decide)
  have hScalePt {idx : Nat} (hidx : idx < c.nCtrl) :
      let p := nurbsSsiCtrlAt c.ctrl idx
      NurbsSsiInI64 (dAll * p.wx) ∧ NurbsSsiInI64 (dAll * p.wy) ∧
      NurbsSsiInI64 (dAll * p.wz) ∧ NurbsSsiInI64 (dAll * p.w) := by
    have hp := hctrl idx hidx
    have hw : nurbsSsiInSym (nurbsSsiCtrlAt c.ctrl idx).w 4096 := by unfold nurbsSsiInSym; omega
    exact ⟨ns_inI64_of_sym (nsc_mul_inSym 4096 4096 hdAll hp.1 (by decide) (by decide)) (by decide),
      ns_inI64_of_sym (nsc_mul_inSym 4096 4096 hdAll hp.2.1 (by decide) (by decide)) (by decide),
      ns_inI64_of_sym (nsc_mul_inSym 4096 4096 hdAll hp.2.2.1 (by decide) (by decide)) (by decide),
      ns_inI64_of_sym (nsc_mul_inSym 4096 4096 hdAll hw (by decide) (by decide)) (by decide)⟩
  by_cases h1 : i < k + 1 - c.deg
  · simp only [h1, ↓reduceIte]; exact hScalePt (by omega)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i ≤ k
    · simp only [h2, ↓reduceIte]
      let oth := if i - (k + 1 - c.deg) = 0 then
          (if 2 ≤ c.deg then nurbsSsiKnotAt c.knots (k + 2) -
            nurbsSsiKnotAt c.knots (k + 2 - c.deg) else 1) *
          (if c.deg = 3 then nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1)
        else if i - (k + 1 - c.deg) = 1 then
          (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
          (if c.deg = 3 then nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1)
        else
          (nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots (k + 1 - c.deg)) *
          (if 2 ≤ c.deg then nurbsSsiKnotAt c.knots (k + 2) -
            nurbsSsiKnotAt c.knots (k + 2 - c.deg) else 1)
      have hoth : nurbsSsiInSym oth 64 := by
        dsimp only [oth]; split
        · exact nsc_mul_inSym 8 8 hd1B hd2B (by decide) (by decide)
        · split
          · exact nsc_mul_inSym 8 8 hd0 hd2B (by decide) (by decide)
          · exact nsc_mul_inSym 8 8 hd0 hd1B (by decide) (by decide)
      have htau : nurbsSsiInSym (c.knotScale * tNum) 64 :=
        nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
          (by decide) (by decide)
      have := hkB (j := i) (by omega); have := hkB (j := i + c.deg) (by omega)
      have hrem : nurbsSsiInSym (tDen * nurbsSsiKnotAt c.knots (i + c.deg) -
          c.knotScale * tNum) 128 :=
        nsc_sub_inSym (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega)
          (by unfold nurbsSsiInSym; omega) (by decide) (by decide)) htau
      have hnum : nurbsSsiInSym (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots i) 128 :=
        nsc_sub_inSym htau (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega)
          (by unfold nurbsSsiInSym; omega) (by decide) (by decide))
      have hpm := hctrl (i - 1) (by omega); have hpi := hctrl i (by omega)
      have hwm : nurbsSsiInSym (nurbsSsiCtrlAt c.ctrl (i - 1)).w 4096 := by
        unfold nurbsSsiInSym; omega
      have hwi : nurbsSsiInSym (nurbsSsiCtrlAt c.ctrl i).w 4096 := by unfold nurbsSsiInSym; omega
      have hComb {a b : Int} (ha : nurbsSsiInSym a 4096) (hb : nurbsSsiInSym b 4096) :
          NurbsSsiInI64 (oth * ((tDen * nurbsSsiKnotAt c.knots (i + c.deg) -
            c.knotScale * tNum) * a +
            (c.knotScale * tNum - tDen * nurbsSsiKnotAt c.knots i) * b)) :=
        ns_inI64_of_sym (nsc_mul_inSym 64 (128 * 4096 + 128 * 4096) hoth (nsc_add_inSym
          (nsc_mul_inSym 128 4096 hrem ha (by decide) (by decide))
          (nsc_mul_inSym 128 4096 hnum hb (by decide) (by decide)))
          (by decide) (by decide)) (by decide)
      exact ⟨hComb hpm.1 hpi.1, hComb hpm.2.1 hpi.2.1, hComb hpm.2.2.1 hpi.2.2.1, hComb hwm hwi⟩
    · simp only [h2, ↓reduceIte]; exact hScalePt (by omega)

/-! ## 2. Functions `10`–`14`: Curve Evaluation & Export 1 -/

/-- 10. `brep_nurbs_eval_deg1`: exact degree-1 de Boor evaluator + hodograph tangent. -/
public theorem nurbsSsi_eval_deg1_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiEvalDeg1Spec xs m Q X → Func.wp Γ brep_nurbs_eval_deg1.body xs m Q X := by
  dsimp only [brep_nurbs_eval_deg1, nurbsSsiEvalDeg1Spec]
  rintro ⟨cPtr, kBv, tNumBv, tDenBv, outPtr, ⟨⟩⟩ m Q X
    ⟨c, k, tNum, tDen, R, hcv, hdeg, hk1, hkn, htd1, htd10, ht0, ht1,
      rfl, rfl, rfl, hSlot, hCurveRo, hQ⟩
  dsimp only at *
  have hRo := ns_frame_curve hSlot hCurveRo
  have hIn := nsc_evalDeg1_inI64 hcv hdeg hk1 hkn htd1 htd10 ht0 ht1
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
    nsc_store_evalOut (nurbsSsiEvalDeg1 c k tNum tDen)
      hIn.1 hIn.2.1 hIn.2.2.1 hIn.2.2.2.1 hIn.2.2.2.2.1 hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2 hSlot
  clear hSlot
  have hn16 : c.nCtrl ≤ 16 := hcv.2.2.2.2.2.1
  have hP0 := hRo.2.2.2.2.2.2.2.2.1 (k - 1) (by omega)
  have hP1 := hRo.2.2.2.2.2.2.2.2.1 k (by omega)
  have hKm1Bv := nsc_bv64_sub_nat (a := k) (b := 1) hk1
  dsimp only [Func.wp, brep_nurbs_eval_deg1_body]
  sym =>
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hRo.2.2.2.2.2.2.2.1 rfl
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 (k + 1) (by omega)).2
      (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := k) (b := 1)))
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 k (by omega)).2 (nsc_addr_knot_eq cPtr rfl)
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hP0.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP0.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP0.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP0.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 hKm1Bv)
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hP1.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok0 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok1 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok2 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok3 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok4 rfl (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok5 rfl (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok6 rfl (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic => apply nsc_wp_store64_imm ok7 rfl
  fsteps_nogrp; ftactic => first | exact hm8 | exact hQ _ hm8

/-- 11. `brep_nurbs_eval_deg2`: exact degree-2 de Boor evaluator + hodograph tangent. -/
public theorem nurbsSsi_eval_deg2_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiEvalDeg2Spec xs m Q X → Func.wp Γ brep_nurbs_eval_deg2.body xs m Q X := by
  dsimp only [brep_nurbs_eval_deg2, nurbsSsiEvalDeg2Spec]
  rintro ⟨cPtr, kBv, tNumBv, tDenBv, outPtr, ⟨⟩⟩ m Q X
    ⟨c, k, tNum, tDen, R, hcv, hdeg, hk2, hkn, htd1, htd10, ht0, ht1,
      rfl, rfl, rfl, hSlot, hCurveRo, hQ⟩
  dsimp only at *
  have hRo := ns_frame_curve hSlot hCurveRo
  have hIn := nsc_evalDeg2_inI64 hcv hdeg hk2 hkn htd1 htd10 ht0 ht1
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
    nsc_store_evalOut (nurbsSsiEvalDeg2 c k tNum tDen)
      hIn.1 hIn.2.1 hIn.2.2.1 hIn.2.2.2.1 hIn.2.2.2.2.1 hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2 hSlot
  clear hSlot
  have hn16 : c.nCtrl ≤ 16 := hcv.2.2.2.2.2.1
  have hP0 := hRo.2.2.2.2.2.2.2.2.1 (k - 2) (by omega)
  have hP1 := hRo.2.2.2.2.2.2.2.2.1 (k - 1) (by omega)
  have hP2 := hRo.2.2.2.2.2.2.2.2.1 k (by omega)
  have hKm2Bv := nsc_bv64_sub_nat (a := k) (b := 2) hk2
  have hKm1Bv := nsc_bv64_sub_nat (a := k) (b := 1) (by omega)
  dsimp only [Func.wp, brep_nurbs_eval_deg2_body]
  sym =>
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hRo.2.2.2.2.2.2.2.1 rfl
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 (k - 1) (by omega)).2
      (nsc_addr_knot_eq cPtr hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 k (by omega)).2 (nsc_addr_knot_eq cPtr rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 (k + 1) (by omega)).2
      (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := k) (b := 1)))
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 (k + 2) (by omega)).2
      (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := k) (b := 2)))
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hP0.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr hKm2Bv)
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hP1.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP0.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 hKm2Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP0.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 hKm2Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP0.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 hKm2Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 hKm1Bv)
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hP1.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr hKm1Bv)
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hP2.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP2.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP1.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hP2.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok0 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok1 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok2 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok3 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok4 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok5 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok6 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic => apply nsc_wp_store64_imm ok7 rfl
  fsteps_nogrp; ftactic => first | exact hm8 | exact hQ _ hm8

/-- 12. `brep_nurbs_deg3_q_comp`: exact degree-3 level-2 de Boor component. -/
public theorem nurbsSsi_deg3_q_comp_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiDeg3QCompSpec xs m Q X →
      Func.wp Γ brep_nurbs_deg3_q_comp.body xs m Q X := by
  dsimp only [brep_nurbs_deg3_q_comp, nurbsSsiDeg3QCompSpec]
  rintro ⟨cPtr, kcBv, tNumBv, tDenBv, q1Bv, ⟨⟩⟩ m Q X
    ⟨c, k, comp, tNum, tDen, isQ1, hcv, hdeg, hk3, hkn, hcomp, htd1, htd10, ht0, ht1,
      rfl, rfl, rfl, rfl, hRo, hQ⟩
  dsimp only at *
  have hn16 : c.nCtrl ≤ 16 := hcv.2.2.2.2.2.1
  let base := if !isQ1 then k - 3 else k - 2
  let kb := if !isQ1 then k - 2 else k - 1
  have hbase2 : base + 2 < 16 := by dsimp [base]; cases isQ1 <;> simp <;> omega
  have hkb4 : kb + 4 < 20 := by dsimp [kb]; cases isQ1 <;> simp <;> omega
  have hShift : BitVec.ofNat 64 (k * 4 + comp) >>> 2 = BitVec.ofNat 64 k :=
    nsc_bv64_ushr2 (by omega) hcomp
  dsimp only [Func.wp, brep_nurbs_deg3_q_comp_body]
  sym =>
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hRo.2.2.2.2.2.2.2.1 rfl
  fsteps_nogrp; ftactic =>
  rw [hShift, nsc_bv64_and3 (by omega) hcomp]
  apply wp_join_group (ts := [i64]) (P := fun (baseBv, ()) ml =>
    m = ml ∧ baseBv = BitVec.ofNat 64 base)
  · rintro _ ⟨baseBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    apply wp_join_group (ts := [i64]) (P := fun (p0Bv, ()) ml =>
      m = ml ∧ p0Bv = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl base) comp))
    · rintro _ ⟨p0Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      apply wp_join_group (ts := [i64]) (P := fun (p1Bv, ()) ml =>
        m = ml ∧ p1Bv = BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 1)) comp))
      · rintro _ ⟨p1Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        apply wp_join_group (ts := [i64]) (P := fun (p2Bv, ()) ml =>
          m = ml ∧ p2Bv = BitVec.ofInt 64
            (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 2)) comp))
        · rintro _ ⟨p2Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          apply wp_join_group (ts := [i64]) (P := fun (kbBv, ()) ml =>
            m = ml ∧ kbBv = BitVec.ofNat 64 kb)
          · rintro _ ⟨kbBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
            sym =>
            fsteps_nogrp; ftactic =>
              apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 kb (by omega)).2
                (nsc_addr_knot_eq cPtr rfl)
            fsteps_nogrp; ftactic =>
              apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 (kb + 1) (by omega)).2
                (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := kb) (b := 1)))
            fsteps_nogrp; ftactic =>
              apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 (kb + 3) (by omega)).2
                (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := kb) (b := 3)))
            fsteps_nogrp; ftactic =>
              apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 (kb + 4) hkb4).2
                (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := kb) (b := 4)))
            fsteps_nogrp; ftactic =>
              have hRes :
                  (BitVec.ofInt 64 tDen * BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kb + 3)) -
                    BitVec.ofInt 64 c.knotScale * BitVec.ofInt 64 tNum) *
                    (BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kb + 4)) -
                      BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kb + 1))) *
                    ((BitVec.ofInt 64 tDen * BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kb + 3)) -
                        BitVec.ofInt 64 c.knotScale * BitVec.ofInt 64 tNum) *
                      BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl base) comp) +
                      (BitVec.ofInt 64 c.knotScale * BitVec.ofInt 64 tNum -
                        BitVec.ofInt 64 tDen * BitVec.ofInt 64 (nurbsSsiKnotAt c.knots kb)) *
                      BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 1)) comp)) +
                  (BitVec.ofInt 64 c.knotScale * BitVec.ofInt 64 tNum -
                    BitVec.ofInt 64 tDen * BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kb + 1))) *
                    (BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kb + 3)) -
                      BitVec.ofInt 64 (nurbsSsiKnotAt c.knots kb)) *
                    ((BitVec.ofInt 64 tDen * BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kb + 4)) -
                        BitVec.ofInt 64 c.knotScale * BitVec.ofInt 64 tNum) *
                      BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 1)) comp) +
                      (BitVec.ofInt 64 c.knotScale * BitVec.ofInt 64 tNum -
                        BitVec.ofInt 64 tDen * BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kb + 1))) *
                      BitVec.ofInt 64 (nurbsSsiCtrlComp (nurbsSsiCtrlAt c.ctrl (base + 2)) comp)) =
                  BitVec.ofInt 64 (nurbsSsiDeg3QComp c k comp tNum tDen isQ1) := by
                simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl
              rwa [hRes]
          · intro _ _
            cases isQ1 with
            | false =>
              sym => fsteps_nogrp; ftactic =>
                exact ⟨rfl, nsc_bv64_sub_nat (a := k) (b := 2) (by omega)⟩
            | true =>
              sym => fsteps_nogrp; ftactic =>
                exact ⟨rfl, nsc_bv64_sub_nat (a := k) (b := 1) (by omega)⟩
        · intro _ _
          have hP := hRo.2.2.2.2.2.2.2.2.1 (base + 2) hbase2
          have hAdd := nsc_bv64_add_nat (a := base) (b := 2)
          rcases (by omega : comp = 0 ∨ comp = 1 ∨ comp = 2 ∨ comp = 3) with rfl | rfl | rfl | rfl
          · sym =>
            fsteps_nogrp; ftactic =>
              apply nsc_wp_load64_eq hP.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr hAdd)
            fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
              m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 2)).wy)
            · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
            · intro _ _; sym =>
              fsteps_nogrp; ftactic =>
                apply nsc_wp_load64_eq hP.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 hAdd)
              fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
              m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 2)).wz)
            · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
            · intro _ _; sym => fsteps_nogrp; ftactic =>
              apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
                m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 2)).wz)
              · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
              · intro _ _; sym =>
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_load64_eq hP.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 hAdd)
                fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
              m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 2)).w)
            · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
            · intro _ _; sym => fsteps_nogrp; ftactic =>
              apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
                m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 2)).w)
              · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
              · intro _ _; sym =>
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_load64_eq hP.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 hAdd)
                fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
      · intro _ _
        have hP := hRo.2.2.2.2.2.2.2.2.1 (base + 1) (by omega)
        have hAdd := nsc_bv64_add_nat (a := base) (b := 1)
        rcases (by omega : comp = 0 ∨ comp = 1 ∨ comp = 2 ∨ comp = 3) with rfl | rfl | rfl | rfl
        · sym =>
          fsteps_nogrp; ftactic =>
            apply nsc_wp_load64_eq hP.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr hAdd)
          fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
        · sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
            m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 1)).wy)
          · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · intro _ _; sym =>
            fsteps_nogrp; ftactic =>
              apply nsc_wp_load64_eq hP.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 hAdd)
            fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
        · sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
            m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 1)).wz)
          · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · intro _ _; sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
              m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 1)).wz)
            · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
            · intro _ _; sym =>
              fsteps_nogrp; ftactic =>
                apply nsc_wp_load64_eq hP.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 hAdd)
              fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
        · sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
            m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 1)).w)
          · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · intro _ _; sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
              m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl (base + 1)).w)
            · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
            · intro _ _; sym =>
              fsteps_nogrp; ftactic =>
                apply nsc_wp_load64_eq hP.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 hAdd)
              fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
    · intro _ _
      have hP := hRo.2.2.2.2.2.2.2.2.1 base (by omega)
      rcases (by omega : comp = 0 ∨ comp = 1 ∨ comp = 2 ∨ comp = 3) with rfl | rfl | rfl | rfl
      · sym =>
        fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hP.2.2.2.2.1 (nsc_addr_ctrl_eq cPtr rfl)
        fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
      · sym => fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
          m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl base).wy)
        · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
        · intro _ _; sym =>
          fsteps_nogrp; ftactic =>
            apply nsc_wp_load64_eq hP.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 8#64 rfl)
          fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
      · sym => fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
          m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl base).wz)
        · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
        · intro _ _; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
            m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl base).wz)
          · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · intro _ _; sym =>
            fsteps_nogrp; ftactic =>
              apply nsc_wp_load64_eq hP.2.2.2.2.2.2.1 (nsc_addr_ctrl_off_eq cPtr 16#64 rfl)
            fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
      · sym => fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
          m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl base).w)
        · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
        · intro _ _; sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
            m = ml ∧ v = BitVec.ofInt 64 (nurbsSsiCtrlAt c.ctrl base).w)
          · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · intro _ _; sym =>
            fsteps_nogrp; ftactic =>
              apply nsc_wp_load64_eq hP.2.2.2.2.2.2.2 (nsc_addr_ctrl_off_eq cPtr 24#64 rfl)
            fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
  · intro _ _
    cases isQ1 with
    | false =>
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, nsc_bv64_sub_nat (a := k) (b := 3) hk3⟩
    | true =>
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, nsc_bv64_sub_nat (a := k) (b := 2) (by omega)⟩

/-- 13. `brep_nurbs_eval_deg3`: exact degree-3 de Boor evaluator + hodograph tangent. -/
public theorem nurbsSsi_eval_deg3_wp (Γ : Env)
    (hQComp : Γ.Has "brep_nurbs_deg3_q_comp" nurbsSsiDeg3QCompSpec) :
    ∀ xs m Q X, nurbsSsiEvalDeg3Spec xs m Q X → Func.wp Γ brep_nurbs_eval_deg3.body xs m Q X := by
  dsimp only [brep_nurbs_eval_deg3, nurbsSsiEvalDeg3Spec]
  rintro ⟨cPtr, kBv, tNumBv, tDenBv, outPtr, ⟨⟩⟩ m Q X
    ⟨c, k, tNum, tDen, R, hcv, hdeg, hk3, hkn, htd1, htd10, ht0, ht1,
      rfl, rfl, rfl, hSlot, hCurveRo, hQ⟩
  dsimp only at *
  have hRo := ns_frame_curve hSlot hCurveRo
  have hIn := nsc_evalDeg3_inI64 hcv hdeg hk3 hkn htd1 htd10 ht0 ht1
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
    nsc_store_evalOut (nurbsSsiEvalDeg3 c k tNum tDen)
      hIn.1 hIn.2.1 hIn.2.2.1 hIn.2.2.2.1 hIn.2.2.2.2.1 hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2 hSlot
  clear hSlot
  have hn16 : c.nCtrl ≤ 16 := hcv.2.2.2.2.2.1
  have hKm2 := (hRo.2.2.2.2.2.2.2.2.2 (k - 2) (by omega)).2
  have hKm1 := (hRo.2.2.2.2.2.2.2.2.2 (k - 1) (by omega)).2
  have hK0 := (hRo.2.2.2.2.2.2.2.2.2 k (by omega)).2
  have hKp1 := (hRo.2.2.2.2.2.2.2.2.2 (k + 1) (by omega)).2
  have hKp2 := (hRo.2.2.2.2.2.2.2.2.2 (k + 2) (by omega)).2
  have hKp3 := (hRo.2.2.2.2.2.2.2.2.2 (k + 3) (by omega)).2
  have hKm2Bv := nsc_bv64_sub_nat (a := k) (b := 2) (by omega)
  have hKm1Bv := nsc_bv64_sub_nat (a := k) (b := 1) (by omega)
  dsimp only [Func.wp, brep_nurbs_eval_deg3_body]
  sym =>
  fsteps_nogrp; ftactic =>
  rw [nsc_bv64_shl2 (by omega)]
  apply wp_call_of_spec; apply hQComp
  refine ⟨c, k, 0, tNum, tDen, false, hcv, hdeg, hk3, hkn, by decide, htd1, htd10, ht0, ht1,
    rfl, rfl, rfl, rfl, hRo, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hQComp
  refine ⟨c, k, 1, tNum, tDen, false, hcv, hdeg, hk3, hkn, by decide, htd1, htd10, ht0, ht1,
    by dsimp only [vals, Arg.val]; exact nsc_bv64_add_nat (a := k * 4) (b := 1),
    rfl, rfl, rfl, hRo, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hQComp
  refine ⟨c, k, 2, tNum, tDen, false, hcv, hdeg, hk3, hkn, by decide, htd1, htd10, ht0, ht1,
    by dsimp only [vals, Arg.val]; exact nsc_bv64_add_nat (a := k * 4) (b := 2),
    rfl, rfl, rfl, hRo, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hQComp
  refine ⟨c, k, 3, tNum, tDen, false, hcv, hdeg, hk3, hkn, by decide, htd1, htd10, ht0, ht1,
    by dsimp only [vals, Arg.val]; exact nsc_bv64_add_nat (a := k * 4) (b := 3),
    rfl, rfl, rfl, hRo, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hQComp
  refine ⟨c, k, 0, tNum, tDen, true, hcv, hdeg, hk3, hkn, by decide, htd1, htd10, ht0, ht1,
    rfl, rfl, rfl, rfl, hRo, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hQComp
  refine ⟨c, k, 1, tNum, tDen, true, hcv, hdeg, hk3, hkn, by decide, htd1, htd10, ht0, ht1,
    by dsimp only [vals, Arg.val]; exact nsc_bv64_add_nat (a := k * 4) (b := 1),
    rfl, rfl, rfl, hRo, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hQComp
  refine ⟨c, k, 2, tNum, tDen, true, hcv, hdeg, hk3, hkn, by decide, htd1, htd10, ht0, ht1,
    by dsimp only [vals, Arg.val]; exact nsc_bv64_add_nat (a := k * 4) (b := 2),
    rfl, rfl, rfl, hRo, ?_⟩
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hQComp
  refine ⟨c, k, 3, tNum, tDen, true, hcv, hdeg, hk3, hkn, by decide, htd1, htd10, ht0, ht1,
    by dsimp only [vals, Arg.val]; exact nsc_bv64_add_nat (a := k * 4) (b := 3),
    rfl, rfl, rfl, hRo, ?_⟩
  sym =>
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hRo.2.2.2.2.2.2.2.1 rfl
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hKp1 (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := k) (b := 1)))
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hKm2 (nsc_addr_knot_eq cPtr hKm2Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hKp3 (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := k) (b := 3)))
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hK0 (nsc_addr_knot_eq cPtr rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hKp1 (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := k) (b := 1)))
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hKm1 (nsc_addr_knot_eq cPtr hKm1Bv)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hKp2 (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := k) (b := 2)))
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hK0 (nsc_addr_knot_eq cPtr rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq hKp1 (nsc_addr_knot_eq cPtr (nsc_bv64_add_nat (a := k) (b := 1)))
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hK0 (nsc_addr_knot_eq cPtr rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok0 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok1 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok2 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok3 rfl
      (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok4 rfl (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok5 rfl (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic =>
    apply nsc_wp_store64_ok ok6 rfl (by simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]; rfl)
  fsteps_nogrp; ftactic => apply nsc_wp_store64_imm ok7 rfl
  fsteps_nogrp; ftactic => first | exact hm8 | exact hQ _ hm8

/-- 14. **[EXPORT 1]** `brep_nurbs_eval_rat_curve`: two-way total-correctness WP proof. -/
public theorem nurbsSsi_eval_rat_curve_wp (Γ : Env)
    (hCheck : Γ.Has "brep_nurbs_check_curve" nurbsSsiCheckCurveSpec)
    (hSpan : Γ.Has "brep_nurbs_find_span" nurbsSsiFindSpanSpec)
    (hD1 : Γ.Has "brep_nurbs_eval_deg1" nurbsSsiEvalDeg1Spec)
    (hD2 : Γ.Has "brep_nurbs_eval_deg2" nurbsSsiEvalDeg2Spec)
    (hD3 : Γ.Has "brep_nurbs_eval_deg3" nurbsSsiEvalDeg3Spec) :
    ∀ xs m Q X, nurbsSsiEvalRatCurveSpec xs m Q X →
      Func.wp Γ brep_nurbs_eval_rat_curve.body xs m Q X := by
  dsimp only [brep_nurbs_eval_rat_curve, nurbsSsiEvalRatCurveSpec]
  rintro ⟨cPtr, tNumBv, tDenBv, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only at *
  dsimp only [Func.wp, brep_nurbs_eval_rat_curve_body]
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨c, tNum, tDen, R, hCNe, hOutNe, htNI, htDI, rfl, rfl, hSlot, hCurveRo, hQ⟩
  · sym =>
    fsteps_nogrp
    ftactic =>
      have hC0 : cPtr = 0#64 := hNull.resolve_right (by assumption)
      subst hC0
      apply wp_call_of_spec; apply hCheck
      exact Or.inl ⟨rfl, by sym => fsteps_nogrp⟩
  · have hFail (hN : ¬(NurbsSsiCurveValid c 16 65536 2048 ∧
        1 ≤ tDen ∧ tDen ≤ 10 ∧ 0 ≤ tNum ∧ tNum ≤ tDen)) : Q (0#64, ()) m :=
      hQ 0#64 m (ns_fail0_iff hN) (Or.inl rfl)
        (fun h => absurd h (by decide)) (fun _ => hSlot)
    have h1I : NurbsSsiInI64 1 := by unfold NurbsSsiInI64; omega
    have h10I : NurbsSsiInI64 10 := by unfold NurbsSsiInI64; omega
    have h0I : NurbsSsiInI64 0 := by unfold NurbsSsiInI64; omega
    sym =>
    fsteps_nogrp
    ftactic =>
        apply wp_call_of_spec; apply hCheck
        refine Or.inr ⟨c, 16, 65536, 2048, hCNe, by decide, by decide, by decide,
          rfl, rfl, rfl, ns_frame_curve hSlot hCurveRo, fun rc hrcIff _ => ?_⟩
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hne : rc ≠ 1#64 := by assumption
            exact hFail (fun h => hne (hrcIff.mpr h.1))
        · ftactic =>
            have h := (by assumption : BitVec.slt (BitVec.ofInt 64 tDen) 1 = true)
            rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
                ns_bv64_slt_iff htDI h1I] at h
            have := of_decide_eq_true h; exact hFail (fun hx => by omega)
        · ftactic =>
            have h := (by assumption : BitVec.slt 10 (BitVec.ofInt 64 tDen) = true)
            rw [show (10 : BitVec 64) = BitVec.ofInt 64 10 from rfl,
                ns_bv64_slt_iff h10I htDI] at h
            have := of_decide_eq_true h; exact hFail (fun hx => by omega)
        · ftactic =>
            have h := (by assumption : BitVec.slt (BitVec.ofInt 64 tNum) 0 = true)
            rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                ns_bv64_slt_iff htNI h0I] at h
            have := of_decide_eq_true h; exact hFail (fun hx => by omega)
        · ftactic =>
            have h := (by assumption :
              BitVec.slt (BitVec.ofInt 64 tDen) (BitVec.ofInt 64 tNum) = true)
            rw [ns_bv64_slt_iff htDI htNI] at h
            have := of_decide_eq_true h; exact hFail (fun hx => by omega)
        · ftactic =>
            have hValid : NurbsSsiCurveValid c 16 65536 2048 := hrcIff.mp (by assumption)
            have htd1 : 1 ≤ tDen := by
              have h := (by assumption : BitVec.slt (BitVec.ofInt 64 tDen) 1 = false)
              rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
                  ns_bv64_slt_iff htDI h1I] at h
              have := of_decide_eq_false h; omega
            have htd10 : tDen ≤ 10 := by
              have h := (by assumption : BitVec.slt 10 (BitVec.ofInt 64 tDen) = false)
              rw [show (10 : BitVec 64) = BitVec.ofInt 64 10 from rfl,
                  ns_bv64_slt_iff h10I htDI] at h
              have := of_decide_eq_false h; omega
            have ht0 : 0 ≤ tNum := by
              have h := (by assumption : BitVec.slt (BitVec.ofInt 64 tNum) 0 = false)
              rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                  ns_bv64_slt_iff htNI h0I] at h
              have := of_decide_eq_false h; omega
            have ht1 : tNum ≤ tDen := by
              have h := (by assumption :
                BitVec.slt (BitVec.ofInt 64 tDen) (BitVec.ofInt 64 tNum) = false)
              rw [ns_bv64_slt_iff htDI htNI] at h
              have := of_decide_eq_false h; omega
            have hRo := ns_frame_curve hSlot hCurveRo
            have hSp := nurbsSsi_findSpan_spec hValid (by omega) ht0 ht1
            let k := nurbsSsiFindSpan c tNum tDen
            have hOkIff : (1#64 : BitVec 64) = 1#64 ↔
                NurbsSsiCurveValid c 16 65536 2048 ∧
                1 ≤ tDen ∧ tDen ≤ 10 ∧ 0 ≤ tNum ∧ tNum ≤ tDen :=
              ⟨fun _ => ⟨hValid, htd1, htd10, ht0, ht1⟩, fun _ => rfl⟩
            apply wp_call_of_spec; apply hSpan
            refine ⟨c, 16, 65536, 2048, tNum, tDen, hValid, by decide,
              htd1, htd10, ht0, ht1, rfl, rfl, hRo, ?_⟩
            apply nsc_wp_load64_eq hRo.2.2.2.2.2.1 rfl
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hd1 : c.deg = 1 := by
                  have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 c.deg = 1#64)
                  rw [ns_bv64_ofNat_toNat (by have := hValid.2.2.2.1; omega)] at h; exact h
                apply wp_call_of_spec; apply hD1
                refine ⟨c, k, tNum, tDen, R, hValid, hd1, by have := hSp.1; omega, hSp.2.1,
                  htd1, htd10, ht0, ht1, rfl, rfl, rfl, hSlot, hCurveRo, fun m' hm' => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  exact hQ 1#64 m' hOkIff (Or.inr rfl)
                    (fun _ => by
                      unfold nurbsSsiEvalCurve; simp only [hd1, ↓reduceIte]; exact hm')
                    (fun h => absurd h (by decide))
            · ftactic =>
                have hdNe1 : c.deg ≠ 1 := fun h =>
                  (by assumption : BitVec.ofNat 64 c.deg ≠ 1#64) (by rw [h])
                have hd2 : c.deg = 2 := by
                  have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 c.deg = 2#64)
                  rw [ns_bv64_ofNat_toNat (by have := hValid.2.2.2.1; omega)] at h; exact h
                apply wp_call_of_spec; apply hD2
                refine ⟨c, k, tNum, tDen, R, hValid, hd2, by have := hSp.1; omega, hSp.2.1,
                  htd1, htd10, ht0, ht1, rfl, rfl, rfl, hSlot, hCurveRo, fun m' hm' => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  exact hQ 1#64 m' hOkIff (Or.inr rfl)
                    (fun _ => by
                      unfold nurbsSsiEvalCurve; simp only [hd2, ↓reduceIte]; exact hm')
                    (fun h => absurd h (by decide))
            · ftactic =>
                have hdNe1 : c.deg ≠ 1 := fun h =>
                  (by assumption : BitVec.ofNat 64 c.deg ≠ 1#64) (by rw [h])
                have hdNe2 : c.deg ≠ 2 := fun h =>
                  (by assumption : BitVec.ofNat 64 c.deg ≠ 2#64) (by rw [h])
                have hd3 : c.deg = 3 := by
                  have := hValid.2.2.1; have := hValid.2.2.2.1; omega
                apply wp_call_of_spec; apply hD3
                refine ⟨c, k, tNum, tDen, R, hValid, hd3, by have := hSp.1; omega, hSp.2.1,
                  htd1, htd10, ht0, ht1, rfl, rfl, rfl, hSlot, hCurveRo, fun m' hm' => ?_⟩
                sym => fsteps_nogrp; ftactic =>
                  exact hQ 1#64 m' hOkIff (Or.inr rfl)
                    (fun _ => by
                      unfold nurbsSsiEvalCurve; simp only [hdNe1, hdNe2, ↓reduceIte]; exact hm')
                    (fun h => absurd h (by decide))

/-! ## 3. Functions `15`–`17`: Böhm Knot Insertion & Export 2 -/

/-- 15. `brep_nurbs_insert_knots`: exact scaled inserted knot-vector writer. -/
public theorem nurbsSsi_insert_knots_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiInsertKnotsSpec xs m Q X →
      Func.wp Γ brep_nurbs_insert_knots.body xs m Q X := by
  dsimp only [brep_nurbs_insert_knots, nurbsSsiInsertKnotsSpec]
  rintro ⟨inPtr, kBv, tNumBv, tDenBv, outPtr, ⟨⟩⟩ m Q X
    ⟨c, k, tNum, tDen, R, hcv, hdk, hkn, htd1, htd8, ht0, ht1, hkEq,
      rfl, rfl, rfl, hSlot, hCurveRo, hQ⟩
  dsimp only at *
  have hn15 : c.nCtrl ≤ 15 := hcv.2.2.2.2.2.1
  have hd3 : c.deg ≤ 3 := hcv.2.2.2.1
  let ksNew := (nurbsSsiKnotInsert c tNum tDen).knots
  let mLen := c.nCtrl + c.deg + 1
  have hKsAt : ∀ j, j < mLen + 1 →
      nurbsSsiKnotAt ksNew j = nurbsSsiInsertKnotAt c k tNum tDen j := fun j hj => by
    have hj20 : j < 20 := by omega
    have hjNew : j < c.nCtrl + c.deg + 2 := by omega
    simp only [ksNew, nurbsSsiKnotInsert, nurbsSsiKnotAt, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hj20, ↓reduceDIte, Option.getD_some, hjNew, ↓reduceIte, hkEq]
  have hInitRange : (NurbsSsiKnotRangeAt (outPtr + 544#64) ksNew
      (fun j => decide (j < 0)) 0 20 ⋆ R) m := by
    have h0 := nsc_word64Slots_to_knotRange (outPtr + 544#64) ksNew 20 0
    simp only [Nat.mul_zero, BitVec.add_zero] at h0
    have hEq := nsc_knotRange_congr (base := outPtr + 544#64) (ks := ksNew)
      (a1 := fun _ => false) (a2 := fun j => decide (j < 0)) 20 0 (fun _ _ _ => rfl)
    rw [h0, hEq] at hSlot; exact hSlot
  clear hSlot
  have hRo0 := ns_frame_curve hInitRange hCurveRo
  dsimp only [Func.wp, brep_nurbs_insert_knots_body]
  apply nsc_wp_load64_eq hRo0.2.2.2.2.2.2.1 rfl
  apply nsc_wp_load64_eq hRo0.2.2.2.2.2.1 rfl
  sym =>
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hRo0.2.2.2.2.2.2.2.1 rfl
  fsteps_nogrp; ftactic =>
  have hmBv : BitVec.ofNat 64 c.nCtrl + BitVec.ofNat 64 c.deg + 1 = BitVec.ofNat 64 mLen := by
    rw [nsc_bv64_add_nat, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, nsc_bv64_add_nat]
  rw [hmBv]
  floop_inv
    (inv := fun (iBv, ()) ml =>
      iBv.toNat ≤ k + 1 ∧
      (NurbsSsiKnotRangeAt (outPtr + 544#64) ksNew
        (fun j => decide (j < iBv.toNat)) 0 20 ⋆ R) ml)
    (μ := fun (iBv, ()) => k + 1 - iBv.toNat)
  · fjump; exact ⟨by simp, by simpa using hInitRange⟩
  rename_i hIH1 hiLe1 hRange1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLeK : iBv.toNat ≤ k := by omega
      have hRo := ns_frame_curve hRange1 hCurveRo
      have hiBvEq : iBv = BitVec.ofNat 64 iBv.toNat := nsc_bv64_eq_ofNat_toNat iBv
      have hIn : NurbsSsiInI64 (nurbsSsiKnotAt ksNew iBv.toNat) := by
        rw [hKsAt iBv.toNat (by omega)]
        exact nsc_insertKnot_inI64 hcv hdk hkn htd1 htd8 ht0 ht1 (by omega)
      have hValEq : nurbsSsiKnotAt ksNew iBv.toNat =
          nurbsSsiKnotAt c.knots iBv.toNat * tDen := by
        rw [hKsAt iBv.toNat (by omega)]; unfold nurbsSsiInsertKnotAt; simp [hiLeK]
      obtain ⟨okSt, hNext⟩ := nsc_knotRange_store (Nat.zero_le _) (by omega) hIn hRange1
      rw [nsc_knotRange_congr (base := outPtr + 544#64) (ks := ksNew)
        (a1 := fun j => if j = iBv.toNat then true else decide (j < iBv.toNat))
        (a2 := fun j => decide (j < iBv.toNat + 1)) 20 0 (fun j _ _ => by
          by_cases hj : j = iBv.toNat
          · subst hj; simp
          · simp only [hj, ↓reduceIte, show (j < iBv.toNat + 1) ↔ (j < iBv.toNat) by omega])]
        at hNext
      clear hRange1
      have hi1ToNat := nsc_bv64_add1_toNat (x := iBv) (by omega)
      sym =>
      fsteps_nogrp; ftactic =>
        apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 iBv.toNat (by omega)).2
          (nsc_addr_knot_eq inPtr hiBvEq)
      fsteps_nogrp; ftactic =>
        apply nsc_wp_store64_ok (v := BitVec.ofInt 64 (nurbsSsiKnotAt ksNew iBv.toNat))
          okSt (nsc_addr_knot_base_eq outPtr hiBvEq)
          (by dsimp only; rw [ns_bv64_ofInt_mul, ← hValEq])
      fsteps_nogrp
      · ftactic => rw [hi1ToNat]; omega
      · ftactic => exact ⟨by rw [hi1ToNat]; omega, by rwa [hi1ToNat]⟩
  · ftactic =>
      have hiEqK1 : iBv.toNat = k + 1 := by omega
      rw [hiEqK1] at hRange1
      have hInMid : NurbsSsiInI64 (nurbsSsiKnotAt ksNew (k + 1)) := by
        rw [hKsAt (k + 1) (by omega)]
        exact nsc_insertKnot_inI64 hcv hdk hkn htd1 htd8 ht0 ht1 (by omega)
      have hMidEq : nurbsSsiKnotAt ksNew (k + 1) = c.knotScale * tNum := by
        rw [hKsAt (k + 1) (by omega)]; unfold nurbsSsiInsertKnotAt
        simp [show ¬(k + 1 ≤ k) by omega]
      obtain ⟨okMid, hMidRange⟩ := nsc_knotRange_store (Nat.zero_le _) (by omega) hInMid hRange1
      rw [nsc_knotRange_congr (base := outPtr + 544#64) (ks := ksNew)
        (a1 := fun j => if j = k + 1 then true else decide (j < k + 1))
        (a2 := fun j => decide (j < k + 2)) 20 0 (fun j _ _ => by
          by_cases hj : j = k + 1
          · subst hj; simp
          · simp only [hj, ↓reduceIte, show (j < k + 2) ↔ (j < k + 1) by omega])] at hMidRange
      clear hRange1
      sym =>
      fsteps_nogrp; ftactic =>
        apply nsc_wp_store64_ok (v := BitVec.ofInt 64 (nurbsSsiKnotAt ksNew (k + 1)))
          okMid (nsc_addr_knot_base_eq outPtr (nsc_bv64_add_nat (a := k) (b := 1)))
          (by dsimp only; rw [ns_bv64_ofInt_mul, ← hMidEq])
      fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (jBv, ()) ml2 =>
          k + 2 ≤ jBv.toNat ∧ jBv.toNat ≤ mLen + 1 ∧
          (NurbsSsiKnotRangeAt (outPtr + 544#64) ksNew
            (fun j => decide (j < jBv.toNat)) 0 20 ⋆ R) ml2)
        (μ := fun (jBv, ()) => mLen + 1 - jBv.toNat)
      · have hK2ToNat : (BitVec.ofNat 64 k + 2).toNat = k + 2 := by
          rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              nsc_bv64_add_nat, ns_bv64_ofNat_toNat (by omega)]
        fjump; exact ⟨by rw [hK2ToNat]; omega, by rw [hK2ToNat]; omega, by rwa [hK2ToNat]⟩
      rename_i hIH2 hjLo hjHi hRange2
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hjLeM : jBv.toNat ≤ mLen := by omega
          have hRo := ns_frame_curve hRange2 hCurveRo
          have hjBvEq : jBv = BitVec.ofNat 64 jBv.toNat := nsc_bv64_eq_ofNat_toNat jBv
          have hjSubEq : jBv - 1 = BitVec.ofNat 64 (jBv.toNat - 1) :=
            nsc_bv64_sub1_eq jBv (by omega)
          have hIn : NurbsSsiInI64 (nurbsSsiKnotAt ksNew jBv.toNat) := by
            rw [hKsAt jBv.toNat (by omega)]
            exact nsc_insertKnot_inI64 hcv hdk hkn htd1 htd8 ht0 ht1 (by omega)
          have hValEq : nurbsSsiKnotAt ksNew jBv.toNat =
              nurbsSsiKnotAt c.knots (jBv.toNat - 1) * tDen := by
            rw [hKsAt jBv.toNat (by omega)]; unfold nurbsSsiInsertKnotAt
            simp [show ¬(jBv.toNat ≤ k) by omega, show jBv.toNat ≠ k + 1 by omega]
          obtain ⟨okSt, hNext⟩ := nsc_knotRange_store (Nat.zero_le _) (by omega) hIn hRange2
          rw [nsc_knotRange_congr (base := outPtr + 544#64) (ks := ksNew)
            (a1 := fun j => if j = jBv.toNat then true else decide (j < jBv.toNat))
            (a2 := fun j => decide (j < jBv.toNat + 1)) 20 0 (fun j _ _ => by
              by_cases hj : j = jBv.toNat
              · subst hj; simp
              · simp only [hj, ↓reduceIte, show (j < jBv.toNat + 1) ↔ (j < jBv.toNat) by omega])]
            at hNext
          clear hRange2
          have hj1ToNat := nsc_bv64_add1_toNat (x := jBv) (by omega)
          sym =>
          fsteps_nogrp; ftactic =>
            apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 (jBv.toNat - 1) (by omega)).2
              (nsc_addr_knot_eq inPtr hjSubEq)
          fsteps_nogrp; ftactic =>
            apply nsc_wp_store64_ok (v := BitVec.ofInt 64 (nurbsSsiKnotAt ksNew jBv.toNat))
              okSt (nsc_addr_knot_base_eq outPtr hjBvEq)
              (by dsimp only; rw [ns_bv64_ofInt_mul, ← hValEq])
          fsteps_nogrp
          · ftactic => rw [hj1ToNat]; omega
          · ftactic => exact ⟨by rw [hj1ToNat]; omega, by rw [hj1ToNat]; omega, by rwa [hj1ToNat]⟩
      · ftactic =>
          have hjEq : jBv.toNat = c.nCtrl + c.deg + 2 := by omega
          rw [hjEq] at hRange2; first | exact hRange2 | exact hQ _ hRange2

/-- 16. `brep_nurbs_insert_ctrl`: exact Böhm-inserted weighted control-polygon writer. -/
public theorem nurbsSsi_insert_ctrl_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiInsertCtrlSpec xs m Q X →
      Func.wp Γ brep_nurbs_insert_ctrl.body xs m Q X := by
  dsimp only [brep_nurbs_insert_ctrl, nurbsSsiInsertCtrlSpec]
  rintro ⟨inPtr, kBv, tNumBv, tDenBv, outPtr, ⟨⟩⟩ m Q X
    ⟨c, k, tNum, tDen, R, hcv, hdk, hkn, htd1, htd8, ht0, ht1, hkEq,
      rfl, rfl, rfl, hSlot, hCurveRo, hQ⟩
  dsimp only at *
  have hd1 : 1 ≤ c.deg := hcv.2.2.1; have hd3 : c.deg ≤ 3 := hcv.2.2.2.1
  have hn15 : c.nCtrl ≤ 15 := hcv.2.2.2.2.2.1
  let ctrlNew := (nurbsSsiKnotInsert c tNum tDen).ctrl
  have hCtrlAt : ∀ i, i ≤ c.nCtrl →
      nurbsSsiCtrlAt ctrlNew i = nurbsSsiInsertCtrlAt c k tNum tDen i := fun i hi => by
    have hi16 : i < 16 := by omega
    simp only [ctrlNew, nurbsSsiKnotInsert, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hi16, ↓reduceDIte, Option.getD_some, hi, ↓reduceIte, hkEq]
  have hInitRange : (NurbsSsiCtrlRangeAt (outPtr + 32#64) ctrlNew
      (fun j => decide (j < 0)) 0 16 ⋆ R) m := by
    have h0 := nsc_slotArray_to_ctrlRange (outPtr + 32#64) ctrlNew 16 0
    simp only [Nat.mul_zero, BitVec.add_zero] at h0
    have hEq := nsc_ctrlRange_congr (base := outPtr + 32#64) (pts := ctrlNew)
      (a1 := fun _ => false) (a2 := fun j => decide (j < 0)) 16 0 (fun _ _ _ => rfl)
    rw [h0, hEq] at hSlot; exact hSlot
  clear hSlot
  have hRo0 := ns_frame_curve hInitRange hCurveRo
  let firstAff := k + 1 - c.deg
  let d0Val := nurbsSsiKnotAt c.knots (k + 1) - nurbsSsiKnotAt c.knots firstAff
  let d1Val := if 2 ≤ c.deg then
    nurbsSsiKnotAt c.knots (k + 2) - nurbsSsiKnotAt c.knots (k + 2 - c.deg) else 1
  let d2Val := if c.deg = 3 then
    nurbsSsiKnotAt c.knots (k + 3) - nurbsSsiKnotAt c.knots k else 1
  let dAllVal := tDen * d0Val * d1Val * d2Val
  have hK1Deg : BitVec.ofNat 64 k + 1 - BitVec.ofNat 64 c.deg = BitVec.ofNat 64 firstAff := by
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        nsc_bv64_add_nat, nsc_bv64_sub_nat (by omega)]
  dsimp only [Func.wp, brep_nurbs_insert_ctrl_body]
  apply nsc_wp_load64_eq hRo0.2.2.2.2.2.1 rfl
  apply nsc_wp_load64_eq hRo0.2.2.2.2.2.2.1 rfl
  sym =>
  fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hRo0.2.2.2.2.2.2.2.1 rfl
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq (hRo0.2.2.2.2.2.2.2.2.2 (k + 1) (by omega)).2
      (nsc_addr_knot_eq inPtr (nsc_bv64_add_nat (a := k) (b := 1)))
  fsteps_nogrp; ftactic =>
    apply nsc_wp_load64_eq (hRo0.2.2.2.2.2.2.2.2.2 firstAff (by omega)).2
      (nsc_addr_knot_eq inPtr hK1Deg)
  fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := [i64]) (P := fun (d1Bv, ()) ml =>
    m = ml ∧ d1Bv = BitVec.ofInt 64 d1Val)
  · rintro _ ⟨d1Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
    apply wp_join_group (ts := [i64]) (P := fun (d2Bv, ()) ml =>
      m = ml ∧ d2Bv = BitVec.ofInt 64 d2Val)
    · rintro _ ⟨d2Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      sym =>
      fsteps_nogrp; ftactic =>
      have hd0Eq : BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (k + 1)) -
          BitVec.ofInt 64 (nurbsSsiKnotAt c.knots firstAff) = BitVec.ofInt 64 d0Val :=
        ns_bv64_ofInt_sub _ _
      have hdAllEq : BitVec.ofInt 64 tDen * BitVec.ofInt 64 d0Val *
          BitVec.ofInt 64 d1Val * BitVec.ofInt 64 d2Val = BitVec.ofInt 64 dAllVal := by
        simp only [ns_bv64_ofInt_mul]; rfl
      rw [hK1Deg, hd0Eq, hdAllEq]
      floop_inv
        (inv := fun (iBv, ()) ml =>
          iBv.toNat ≤ c.nCtrl + 1 ∧
          (NurbsSsiCtrlRangeAt (outPtr + 32#64) ctrlNew
            (fun j => decide (j < iBv.toNat)) 0 16 ⋆ R) ml)
        (μ := fun (iBv, ()) => c.nCtrl + 1 - iBv.toNat)
      · fjump; exact ⟨by simp, by simpa using hInitRange⟩
      rename_i ml hIH hiLe hRange
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hiLeN : iBv.toNat ≤ c.nCtrl := by omega
          have hRo := ns_frame_curve hRange hCurveRo
          have hiBvEq : iBv = BitVec.ofNat 64 iBv.toNat := nsc_bv64_eq_ofNat_toNat iBv
          have hPtIn : let pt := nurbsSsiCtrlAt ctrlNew iBv.toNat
              NurbsSsiInI64 pt.wx ∧ NurbsSsiInI64 pt.wy ∧
              NurbsSsiInI64 pt.wz ∧ NurbsSsiInI64 pt.w := by
            dsimp only; rw [hCtrlAt iBv.toNat hiLeN]
            exact nsc_insertCtrl_inI64 hcv hdk hkn htd1 htd8 ht0 ht1 hiLeN
          obtain ⟨ok0, ok1, ok2, ok3, hRo1, hRo2, hRo3, hNext⟩ :=
            nsc_ctrlRange_store (Nat.zero_le _) (by omega) hCurveRo hPtIn hRange
          rw [nsc_ctrlRange_congr (base := outPtr + 32#64) (pts := ctrlNew)
            (a1 := fun j => if j = iBv.toNat then true else decide (j < iBv.toNat))
            (a2 := fun j => decide (j < iBv.toNat + 1)) 16 0 (fun j _ _ => by
              by_cases hj : j = iBv.toNat
              · subst hj; simp
              · simp only [hj, ↓reduceIte, show (j < iBv.toNat + 1) ↔ (j < iBv.toNat) by omega])]
            at hNext
          clear hRange
          apply wp_join_group (ts := []) (P := fun () ml' =>
            (NurbsSsiCtrlRangeAt (outPtr + 32#64) ctrlNew
              (fun j => decide (j < iBv.toNat + 1)) 0 16 ⋆ R) ml')
          · rintro _ ⟨⟩ ml' hRng'
            have hi1ToNat := nsc_bv64_add1_toNat (x := iBv) (by omega)
            sym =>
            fsteps_nogrp
            · ftactic => rw [hi1ToNat]; omega
            · ftactic => exact ⟨by rw [hi1ToNat]; omega, by rwa [hi1ToNat]⟩
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : iBv.toNat < firstAff := by omega
                have hPtEq : nurbsSsiCtrlAt ctrlNew iBv.toNat =
                    let p := nurbsSsiCtrlAt c.ctrl iBv.toNat
                    ⟨dAllVal * p.wx, dAllVal * p.wy, dAllVal * p.wz, dAllVal * p.w⟩ := by
                  rw [hCtrlAt iBv.toNat hiLeN]; unfold nurbsSsiInsertCtrlAt
                  simp only [show iBv.toNat < k + 1 - c.deg by omega, ↓reduceIte]; rfl
                have hIn0 := hRo.2.2.2.2.2.2.2.2.1 iBv.toNat (by omega)
                have hIn1 := hRo1.2.2.2.2.2.2.2.2.1 iBv.toNat (by omega)
                have hIn2 := hRo2.2.2.2.2.2.2.2.2.1 iBv.toNat (by omega)
                have hIn3 := hRo3.2.2.2.2.2.2.2.2.1 iBv.toNat (by omega)
                sym =>
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_load64_eq hIn0.2.2.2.2.1 (nsc_addr_ctrl_eq inPtr hiBvEq)
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_store64_ok
                    (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wx)
                    ok0 (nsc_addr_ctrl_base_eq outPtr hiBvEq)
                    (by dsimp only; rw [ns_bv64_ofInt_mul, hPtEq])
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_load64_eq hIn1.2.2.2.2.2.1
                    (nsc_addr_ctrl_off_eq inPtr 8#64 hiBvEq)
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_store64_ok
                    (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wy)
                    ok1 (nsc_addr_ctrl_base_off_eq outPtr 8#64 hiBvEq)
                    (by dsimp only; rw [ns_bv64_ofInt_mul, hPtEq])
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_load64_eq hIn2.2.2.2.2.2.2.1
                    (nsc_addr_ctrl_off_eq inPtr 16#64 hiBvEq)
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_store64_ok
                    (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wz)
                    ok2 (nsc_addr_ctrl_base_off_eq outPtr 16#64 hiBvEq)
                    (by dsimp only; rw [ns_bv64_ofInt_mul, hPtEq])
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_load64_eq hIn3.2.2.2.2.2.2.2
                    (nsc_addr_ctrl_off_eq inPtr 24#64 hiBvEq)
                fsteps_nogrp; ftactic =>
                  apply nsc_wp_store64_ok
                    (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).w)
                    ok3 (nsc_addr_ctrl_base_off_eq outPtr 24#64 hiBvEq)
                    (by dsimp only; rw [ns_bv64_ofInt_mul, hPtEq])
                fsteps_nogrp; ftactic => exact hNext
            · ftactic =>
                have hiGe : firstAff ≤ iBv.toNat := by omega
                apply wp_join_group (ts := []) (P := fun () ml' =>
                  (NurbsSsiCtrlRangeAt (outPtr + 32#64) ctrlNew
                    (fun j => decide (j < iBv.toNat + 1)) 0 16 ⋆ R) ml')
                · rintro _ ⟨⟩ ml' hRng'; sym => fsteps_nogrp; ftactic => exact hRng'
                · intro _ _
                  sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hiLeK : iBv.toNat ≤ k := by omega
                      let off := iBv.toNat - firstAff
                      let othVal := if off = 0 then d1Val * d2Val
                        else if off = 1 then d0Val * d2Val else d0Val * d1Val
                      have hoffBv : iBv - BitVec.ofNat 64 firstAff = BitVec.ofNat 64 off := by
                        conv => lhs; rw [nsc_bv64_eq_ofNat_toNat iBv, nsc_bv64_sub_nat hiGe]
                      have hPtEq : nurbsSsiCtrlAt ctrlNew iBv.toNat =
                          let tauQ := c.knotScale * tNum
                          let rem := tDen * nurbsSsiKnotAt c.knots (iBv.toNat + c.deg) - tauQ
                          let num := tauQ - tDen * nurbsSsiKnotAt c.knots iBv.toNat
                          let pm := nurbsSsiCtrlAt c.ctrl (iBv.toNat - 1)
                          let pi := nurbsSsiCtrlAt c.ctrl iBv.toNat
                          ⟨othVal * (rem * pm.wx + num * pi.wx),
                           othVal * (rem * pm.wy + num * pi.wy),
                           othVal * (rem * pm.wz + num * pi.wz),
                           othVal * (rem * pm.w  + num * pi.w)⟩ := by
                        rw [hCtrlAt iBv.toNat hiLeN]; unfold nurbsSsiInsertCtrlAt
                        simp only [show ¬(iBv.toNat < k + 1 - c.deg) by omega, hiLeK, ↓reduceIte]
                        rfl
                      rw [hoffBv]
                      apply wp_join_group (ts := [i64]) (P := fun (othBv, ()) ml' =>
                        ml = ml' ∧ othBv = BitVec.ofInt 64 othVal)
                      · rintro _ ⟨othBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                        have hiDegEq : iBv + BitVec.ofNat 64 c.deg =
                            BitVec.ofNat 64 (iBv.toNat + c.deg) :=
                          nsc_bv64_add_ofNat_eq iBv c.deg
                        have hiSubEq : iBv - 1 = BitVec.ofNat 64 (iBv.toNat - 1) :=
                          nsc_bv64_sub1_eq iBv (by omega)
                        have hPm0 := hRo.2.2.2.2.2.2.2.2.1 (iBv.toNat - 1) (by omega)
                        have hPi0 := hRo.2.2.2.2.2.2.2.2.1 iBv.toNat (by omega)
                        have hPm1 := hRo1.2.2.2.2.2.2.2.2.1 (iBv.toNat - 1) (by omega)
                        have hPi1 := hRo1.2.2.2.2.2.2.2.2.1 iBv.toNat (by omega)
                        have hPm2 := hRo2.2.2.2.2.2.2.2.2.1 (iBv.toNat - 1) (by omega)
                        have hPi2 := hRo2.2.2.2.2.2.2.2.2.1 iBv.toNat (by omega)
                        have hPm3 := hRo3.2.2.2.2.2.2.2.2.1 (iBv.toNat - 1) (by omega)
                        have hPi3 := hRo3.2.2.2.2.2.2.2.2.1 iBv.toNat (by omega)
                        sym =>
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq
                            (hRo.2.2.2.2.2.2.2.2.2 (iBv.toNat + c.deg) (by omega)).2
                            (nsc_addr_knot_eq inPtr hiDegEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq (hRo.2.2.2.2.2.2.2.2.2 iBv.toNat (by omega)).2
                            (nsc_addr_knot_eq inPtr hiBvEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq hPm0.2.2.2.2.1 (nsc_addr_ctrl_eq inPtr hiSubEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq hPi0.2.2.2.2.1 (nsc_addr_ctrl_eq inPtr hiBvEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_store64_ok
                            (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wx)
                            ok0 (nsc_addr_ctrl_base_eq outPtr hiBvEq)
                            (by dsimp only; simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add,
                                  ns_bv64_ofInt_sub, hPtEq])
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq hPm1.2.2.2.2.2.1
                            (nsc_addr_ctrl_off_eq inPtr 8#64 hiSubEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq hPi1.2.2.2.2.2.1
                            (nsc_addr_ctrl_off_eq inPtr 8#64 hiBvEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_store64_ok
                            (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wy)
                            ok1 (nsc_addr_ctrl_base_off_eq outPtr 8#64 hiBvEq)
                            (by dsimp only; simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add,
                                  ns_bv64_ofInt_sub, hPtEq])
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq hPm2.2.2.2.2.2.2.1
                            (nsc_addr_ctrl_off_eq inPtr 16#64 hiSubEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq hPi2.2.2.2.2.2.2.1
                            (nsc_addr_ctrl_off_eq inPtr 16#64 hiBvEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_store64_ok
                            (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wz)
                            ok2 (nsc_addr_ctrl_base_off_eq outPtr 16#64 hiBvEq)
                            (by dsimp only; simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add,
                                  ns_bv64_ofInt_sub, hPtEq])
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq hPm3.2.2.2.2.2.2.2
                            (nsc_addr_ctrl_off_eq inPtr 24#64 hiSubEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_load64_eq hPi3.2.2.2.2.2.2.2
                            (nsc_addr_ctrl_off_eq inPtr 24#64 hiBvEq)
                        fsteps_nogrp; ftactic =>
                          apply nsc_wp_store64_ok
                            (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).w)
                            ok3 (nsc_addr_ctrl_base_off_eq outPtr 24#64 hiBvEq)
                            (by dsimp only; simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add,
                                  ns_bv64_ofInt_sub, hPtEq])
                        fsteps_nogrp; ftactic => exact hNext
                      · intro _ _
                        rcases (by omega : off = 0 ∨ off = 1 ∨ off = 2) with hoff0 | hoff1 | hoff2
                        · rw [hoff0]; sym => fsteps_nogrp; ftactic =>
                            exact ⟨rfl, by simp [othVal, hoff0, ns_bv64_ofInt_mul]⟩
                        · rw [hoff1]; sym => fsteps_nogrp; ftactic =>
                          apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml' =>
                            ml = ml' ∧ v = BitVec.ofInt 64 othVal)
                          · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                            sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
                          · intro _ _; sym => fsteps_nogrp; ftactic =>
                              exact ⟨rfl, by
                                simp only [othVal, hoff1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte,
                                  ns_bv64_ofInt_mul]⟩
                        · rw [hoff2]; sym => fsteps_nogrp; ftactic =>
                          apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml' =>
                            ml = ml' ∧ v = BitVec.ofInt 64 othVal)
                          · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                            sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
                          · intro _ _; sym => fsteps_nogrp; ftactic =>
                              exact ⟨rfl, by
                                simp only [othVal, hoff2, show (2 : Nat) ≠ 0 by decide,
                                  show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
                                  ns_bv64_ofInt_mul]⟩
                  · ftactic =>
                      have hiGtK : ¬(iBv.toNat ≤ k) := by omega
                      have hiSubEq : iBv - 1 = BitVec.ofNat 64 (iBv.toNat - 1) :=
                        nsc_bv64_sub1_eq iBv (by omega)
                      have hPtEq : nurbsSsiCtrlAt ctrlNew iBv.toNat =
                          let p := nurbsSsiCtrlAt c.ctrl (iBv.toNat - 1)
                          ⟨dAllVal * p.wx, dAllVal * p.wy, dAllVal * p.wz, dAllVal * p.w⟩ := by
                        rw [hCtrlAt iBv.toNat hiLeN]; unfold nurbsSsiInsertCtrlAt
                        simp only [show ¬(iBv.toNat < k + 1 - c.deg) by omega, hiGtK, ↓reduceIte]
                        rfl
                      have hIn0 := hRo.2.2.2.2.2.2.2.2.1 (iBv.toNat - 1) (by omega)
                      have hIn1 := hRo1.2.2.2.2.2.2.2.2.1 (iBv.toNat - 1) (by omega)
                      have hIn2 := hRo2.2.2.2.2.2.2.2.2.1 (iBv.toNat - 1) (by omega)
                      have hIn3 := hRo3.2.2.2.2.2.2.2.2.1 (iBv.toNat - 1) (by omega)
                      sym =>
                      fsteps_nogrp; ftactic =>
                        apply nsc_wp_load64_eq hIn0.2.2.2.2.1 (nsc_addr_ctrl_eq inPtr hiSubEq)
                      fsteps_nogrp; ftactic =>
                        apply nsc_wp_store64_ok
                          (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wx)
                          ok0 (nsc_addr_ctrl_base_eq outPtr hiBvEq)
                          (by dsimp only; rw [ns_bv64_ofInt_mul, hPtEq])
                      fsteps_nogrp; ftactic =>
                        apply nsc_wp_load64_eq hIn1.2.2.2.2.2.1
                          (nsc_addr_ctrl_off_eq inPtr 8#64 hiSubEq)
                      fsteps_nogrp; ftactic =>
                        apply nsc_wp_store64_ok
                          (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wy)
                          ok1 (nsc_addr_ctrl_base_off_eq outPtr 8#64 hiBvEq)
                          (by dsimp only; rw [ns_bv64_ofInt_mul, hPtEq])
                      fsteps_nogrp; ftactic =>
                        apply nsc_wp_load64_eq hIn2.2.2.2.2.2.2.1
                          (nsc_addr_ctrl_off_eq inPtr 16#64 hiSubEq)
                      fsteps_nogrp; ftactic =>
                        apply nsc_wp_store64_ok
                          (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).wz)
                          ok2 (nsc_addr_ctrl_base_off_eq outPtr 16#64 hiBvEq)
                          (by dsimp only; rw [ns_bv64_ofInt_mul, hPtEq])
                      fsteps_nogrp; ftactic =>
                        apply nsc_wp_load64_eq hIn3.2.2.2.2.2.2.2
                          (nsc_addr_ctrl_off_eq inPtr 24#64 hiSubEq)
                      fsteps_nogrp; ftactic =>
                        apply nsc_wp_store64_ok
                          (v := BitVec.ofInt 64 (nurbsSsiCtrlAt ctrlNew iBv.toNat).w)
                          ok3 (nsc_addr_ctrl_base_off_eq outPtr 24#64 hiBvEq)
                          (by dsimp only; rw [ns_bv64_ofInt_mul, hPtEq])
                      fsteps_nogrp; ftactic => exact hNext
      · ftactic =>
          have hiEq : iBv.toNat = c.nCtrl + 1 := by omega
          rw [hiEq] at hRange; first | exact hRange | exact hQ _ hRange
    · intro _ _
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hdeg3 : c.deg = 3 := by
            have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 c.deg = 3#64)
            rw [ns_bv64_ofNat_toNat (by omega)] at h; exact h
          sym =>
          fsteps_nogrp; ftactic =>
            apply nsc_wp_load64_eq (hRo0.2.2.2.2.2.2.2.2.2 (k + 3) (by omega)).2
              (nsc_addr_knot_eq inPtr (nsc_bv64_add_nat (a := k) (b := 3)))
          fsteps_nogrp; ftactic =>
            apply nsc_wp_load64_eq (hRo0.2.2.2.2.2.2.2.2.2 k (by omega)).2
              (nsc_addr_knot_eq inPtr rfl)
          fsteps_nogrp; ftactic => exact ⟨rfl, by simp [d2Val, hdeg3, ns_bv64_ofInt_sub]⟩
      · ftactic =>
          have hdegNe3 : c.deg ≠ 3 := fun h =>
            (by assumption : BitVec.ofNat 64 c.deg ≠ 3#64) (by rw [h])
          exact ⟨rfl, by simp [d2Val, hdegNe3]⟩
  · intro _ _
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hdeg2 : 2 ≤ c.deg := by
          have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
          simp only [h2] at *; omega
        have hK2Deg : BitVec.ofNat 64 k + 2 - BitVec.ofNat 64 c.deg =
            BitVec.ofNat 64 (k + 2 - c.deg) := by
          rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              nsc_bv64_add_nat, nsc_bv64_sub_nat (by omega)]
        sym =>
        fsteps_nogrp; ftactic =>
          apply nsc_wp_load64_eq (hRo0.2.2.2.2.2.2.2.2.2 (k + 2) (by omega)).2
            (nsc_addr_knot_eq inPtr (nsc_bv64_add_nat (a := k) (b := 2)))
        fsteps_nogrp; ftactic =>
          apply nsc_wp_load64_eq (hRo0.2.2.2.2.2.2.2.2.2 (k + 2 - c.deg) (by omega)).2
            (nsc_addr_knot_eq inPtr hK2Deg)
        fsteps_nogrp; ftactic => exact ⟨rfl, by simp [d1Val, hdeg2, ns_bv64_ofInt_sub]⟩
    · ftactic =>
        have hdegLt2 : ¬(2 ≤ c.deg) := by
          have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
          simp only [h2] at *; omega
        exact ⟨rfl, by simp [d1Val, hdegLt2]⟩

private theorem nsc_store_curve_hdr {p inPtr : BitVec 64} {c : NurbsSsiCurveModel}
    (deg nCtrl : Nat) (ks : Int) {R : Mem 64 → Prop} {m : Mem 64}
    (hCurveRo : ∀ mR, R mR → NurbsSsiCurveRoAt inPtr c mR)
    (hm : (NurbsSsiWord64Slots p 4 ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 deg)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 nCtrl)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 ks)
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    storeOk m2 i64 (p + 16#64) ∧ storeOk m3 i64 (p + 24#64) ∧
    NurbsSsiCurveRoAt inPtr c m1 ∧ NurbsSsiCurveRoAt inPtr c m2 ∧
    ((cell64 p (BitVec.ofNat 64 deg) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 nCtrl) ⋆
      cell64 (p + 16#64) (BitVec.ofInt 64 ks) ⋆ cell64 (p + 24#64) 0#64) ⋆ R) m4 := by
  dsimp only
  obtain ⟨w0, w1, w2, w3, hC⟩ := ns_word64Slots_unpack4 hm
  obtain ⟨ok0, s1⟩ := store_cell64 (BitVec.ofNat 64 deg) (fperm% hC : (cell64 p w0 ⋆ _) m)
  obtain ⟨ok1, s2⟩ := store_cell64 (BitVec.ofNat 64 nCtrl)
    (fperm% s1 : (cell64 (p + 8#64) w1 ⋆ _) _)
  obtain ⟨ok2, s3⟩ := store_cell64 (BitVec.ofInt 64 ks)
    (fperm% s2 : (cell64 (p + 16#64) w2 ⋆ _) _)
  obtain ⟨ok3, s4⟩ := store_cell64 0#64 (fperm% s3 : (cell64 (p + 24#64) w3 ⋆ _) _)
  exact ⟨ok0, ok1, ok2, ok3,
    ns_frame_curve (fperm% s1 : (_ ⋆ R) _) hCurveRo,
    ns_frame_curve (fperm% s2 : (_ ⋆ R) _) hCurveRo, by fperm s4⟩

/-- 17. **[EXPORT 2]** `brep_nurbs_knot_insert_curve`: two-way total-correctness WP proof. -/
public theorem nurbsSsi_knot_insert_curve_wp (Γ : Env)
    (hCheck : Γ.Has "brep_nurbs_check_curve" nurbsSsiCheckCurveSpec)
    (hSpan : Γ.Has "brep_nurbs_find_span" nurbsSsiFindSpanSpec)
    (hKnots : Γ.Has "brep_nurbs_insert_knots" nurbsSsiInsertKnotsSpec)
    (hCtrl : Γ.Has "brep_nurbs_insert_ctrl" nurbsSsiInsertCtrlSpec) :
    ∀ xs m Q X, nurbsSsiKnotInsertCurveSpec xs m Q X →
      Func.wp Γ brep_nurbs_knot_insert_curve.body xs m Q X := by
  dsimp only [brep_nurbs_knot_insert_curve, nurbsSsiKnotInsertCurveSpec]
  rintro ⟨inPtr, tNumBv, tDenBv, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only at *
  dsimp only [Func.wp, brep_nurbs_knot_insert_curve_body]
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨c, tNum, tDen, R, hInNe, hOutNe, htNI, htDI, rfl, rfl, hSlot, hCurveRo, hQ⟩
  · sym =>
    fsteps_nogrp
    ftactic =>
      have hIn0 : inPtr = 0#64 := hNull.resolve_right (by assumption)
      subst hIn0
      apply wp_call_of_spec; apply hCheck
      exact Or.inl ⟨rfl, by sym => fsteps_nogrp⟩
  · have hFail (hN : ¬(NurbsSsiCurveValid c 15 4096 256 ∧
        1 ≤ tDen ∧ tDen ≤ 8 ∧ 0 < tNum ∧ tNum < tDen)) : Q (0#64, ()) m :=
      hQ 0#64 m (ns_fail0_iff hN) (Or.inl rfl)
        (fun h => absurd h (by decide)) (fun _ => hSlot)
    have h1I : NurbsSsiInI64 1 := by unfold NurbsSsiInI64; omega
    have h8I : NurbsSsiInI64 8 := by unfold NurbsSsiInI64; omega
    have h0I : NurbsSsiInI64 0 := by unfold NurbsSsiInI64; omega
    sym =>
    fsteps_nogrp
    ftactic =>
        apply wp_call_of_spec; apply hCheck
        refine Or.inr ⟨c, 15, 4096, 256, hInNe, by decide, by decide, by decide,
          rfl, rfl, rfl, ns_frame_curve hSlot hCurveRo, fun rc hrcIff _ => ?_⟩
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hne : rc ≠ 1#64 := by assumption
            exact hFail (fun h => hne (hrcIff.mpr h.1))
        · ftactic =>
            have h := (by assumption : BitVec.slt (BitVec.ofInt 64 tDen) 1 = true)
            rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
                ns_bv64_slt_iff htDI h1I] at h
            have := of_decide_eq_true h; exact hFail (fun hx => by omega)
        · ftactic =>
            have h := (by assumption : BitVec.slt 8 (BitVec.ofInt 64 tDen) = true)
            rw [show (8 : BitVec 64) = BitVec.ofInt 64 8 from rfl,
                ns_bv64_slt_iff h8I htDI] at h
            have := of_decide_eq_true h; exact hFail (fun hx => by omega)
        · ftactic =>
            have h := (by assumption : BitVec.sle (BitVec.ofInt 64 tNum) 0 = true)
            rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                ns_bv64_sle_iff htNI h0I] at h
            have := of_decide_eq_true h; exact hFail (fun hx => by omega)
        · ftactic =>
            have h := (by assumption :
              BitVec.sle (BitVec.ofInt 64 tDen) (BitVec.ofInt 64 tNum) = true)
            rw [ns_bv64_sle_iff htDI htNI] at h
            have := of_decide_eq_true h; exact hFail (fun hx => by omega)
        · ftactic =>
            have hValid : NurbsSsiCurveValid c 15 4096 256 := hrcIff.mp (by assumption)
            have htd1 : 1 ≤ tDen := by
              have h := (by assumption : BitVec.slt (BitVec.ofInt 64 tDen) 1 = false)
              rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
                  ns_bv64_slt_iff htDI h1I] at h
              have := of_decide_eq_false h; omega
            have htd8 : tDen ≤ 8 := by
              have h := (by assumption : BitVec.slt 8 (BitVec.ofInt 64 tDen) = false)
              rw [show (8 : BitVec 64) = BitVec.ofInt 64 8 from rfl,
                  ns_bv64_slt_iff h8I htDI] at h
              have := of_decide_eq_false h; omega
            have ht0 : 0 < tNum := by
              have h := (by assumption : BitVec.sle (BitVec.ofInt 64 tNum) 0 = false)
              rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
                  ns_bv64_sle_iff htNI h0I] at h
              have := of_decide_eq_false h; omega
            have ht1 : tNum < tDen := by
              have h := (by assumption :
                BitVec.sle (BitVec.ofInt 64 tDen) (BitVec.ofInt 64 tNum) = false)
              rw [ns_bv64_sle_iff htDI htNI] at h
              have := of_decide_eq_false h; omega
            have hRo0 := ns_frame_curve hSlot hCurveRo
            have ht0' : 0 ≤ tNum := by omega
            have ht1' : tNum ≤ tDen := by omega
            have hSp := nurbsSsi_findSpan_spec hValid (by omega) ht0' ht1'
            let k := nurbsSsiFindSpan c tNum tDen
            let cNew := nurbsSsiKnotInsert c tNum tDen
            let R' := NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (outPtr + 32#64) 16 ⋆
              NurbsSsiWord64Slots (outPtr + 544#64) 20 ⋆ R
            have hSlotSplit : (NurbsSsiWord64Slots outPtr 4 ⋆ R') m := by
              unfold NurbsSsiCurveSlot at hSlot; dsimp only [R']; fperm hSlot
            obtain ⟨ok0, ok1, ok2, ok3, hRo1, hRo2, hm4⟩ :=
              nsc_store_curve_hdr (R := R') c.deg (c.nCtrl + 1) (c.knotScale * tDen)
                (fun _ hR => ns_frame_curve (fperm% hR : ((NurbsSsiSlotArray 32
                  NurbsSsiCtrlPtSlot (outPtr + 32#64) 16 ⋆
                  NurbsSsiWord64Slots (outPtr + 544#64) 20) ⋆ R) _) hCurveRo) hSlotSplit
            clear hSlot hSlotSplit
            apply wp_call_of_spec; apply hSpan
            refine ⟨c, 15, 4096, 256, tNum, tDen, hValid, by decide,
              htd1, by omega, by omega, by omega, rfl, rfl, hRo0, ?_⟩
            apply nsc_wp_load64_eq hRo0.2.2.2.2.2.1 rfl
            apply nsc_wp_store64_ok ok0 rfl rfl
            sym =>
            fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hRo1.2.2.2.2.2.2.1 rfl
            fsteps_nogrp; ftactic =>
              apply nsc_wp_store64_ok (v := BitVec.ofNat 64 (c.nCtrl + 1)) ok1 rfl
                (by dsimp only
                    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, nsc_bv64_add_nat])
            fsteps_nogrp; ftactic => apply nsc_wp_load64_eq hRo2.2.2.2.2.2.2.2.1 rfl
            fsteps_nogrp; ftactic =>
              apply nsc_wp_store64_ok (v := BitVec.ofInt 64 (c.knotScale * tDen)) ok2 rfl
                (by dsimp only; rw [ns_bv64_ofInt_mul])
            fsteps_nogrp; ftactic => apply nsc_wp_store64_imm ok3 rfl
            fsteps_nogrp; ftactic =>
            let Hdr := cell64 outPtr (BitVec.ofNat 64 c.deg) ⋆
              cell64 (outPtr + 8#64) (BitVec.ofNat 64 (c.nCtrl + 1)) ⋆
              cell64 (outPtr + 16#64) (BitVec.ofInt 64 (c.knotScale * tDen)) ⋆
              cell64 (outPtr + 24#64) 0#64
            apply wp_call_of_spec; apply hKnots
            refine ⟨c, k, tNum, tDen,
              Hdr ⋆ NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (outPtr + 32#64) 16 ⋆ R,
              hValid, hSp.1, hSp.2.1, htd1, htd8, ht0, ht1, rfl, rfl, rfl, rfl,
              by fperm hm4,
              fun _ hR => ns_frame_curve hR hCurveRo, fun m5 hm5 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hCtrl
            refine ⟨c, k, tNum, tDen,
              Hdr ⋆ NurbsSsiKnotRangeAt (outPtr + 544#64) cNew.knots
                (fun j => decide (j < c.nCtrl + c.deg + 2)) 0 20 ⋆ R,
              hValid, hSp.1, hSp.2.1, htd1, htd8, ht0, ht1, rfl, rfl, rfl, rfl,
              by fperm hm5,
              fun _ hR => ns_frame_curve hR hCurveRo, fun m6 hm6 => ?_⟩
            sym => fsteps_nogrp; ftactic =>
            have hWritten : (NurbsSsiCurveWrittenAt outPtr cNew ⋆ R) m6 := by
              have hKeq : NurbsSsiKnotRangeAt (outPtr + 544#64) cNew.knots
                  (fun j => decide (j < c.nCtrl + c.deg + 2)) 0 20 =
                  NurbsSsiKnotRangeAt (outPtr + 544#64) cNew.knots
                    (fun j => decide (j < cNew.nCtrl + cNew.deg + 1)) 0 20 :=
                nsc_knotRange_congr 20 0 (fun j _ _ => by
                  have hSum : c.nCtrl + 1 + c.deg + 1 = c.nCtrl + c.deg + 2 := by omega
                  simp [cNew, nurbsSsiKnotInsert, hSum])
              have hDeg64 : cNew.deg < 2 ^ 64 := by
                have := hValid.2.2.2.1; dsimp [cNew, nurbsSsiKnotInsert]; omega
              have hN64 : cNew.nCtrl < 2 ^ 64 := by
                have := hValid.2.2.2.2.2.1; dsimp [cNew, nurbsSsiKnotInsert]; omega
              have hKsI : NurbsSsiInI64 cNew.knotScale := by
                have := hValid.2.2.2.2.2.2.1; have := hValid.2.2.2.2.2.2.2.1
                dsimp [cNew, nurbsSsiKnotInsert]
                exact ns_inI64_of_sym (nsc_mul_inSym 8 8 (by unfold nurbsSsiInSym; omega)
                  (by unfold nurbsSsiInSym; omega) (by decide) (by decide)) (by decide)
              refine ns_sep_weaken_l (P := cell64 outPtr (BitVec.ofNat 64 cNew.deg) ⋆
                cell64 (outPtr + 8#64) (BitVec.ofNat 64 cNew.nCtrl) ⋆
                cell64 (outPtr + 16#64) (BitVec.ofInt 64 cNew.knotScale) ⋆
                cell64 (outPtr + 24#64) 0#64 ⋆
                NurbsSsiCtrlRangeAt (outPtr + 32#64) cNew.ctrl
                  (fun i => decide (i < cNew.nCtrl)) 0 16 ⋆
                NurbsSsiKnotRangeAt (outPtr + 544#64) cNew.knots
                  (fun j => decide (j < cNew.nCtrl + cNew.deg + 1)) 0 20) ?_
                fun _ hc => ⟨hDeg64, hN64, hKsI, hc⟩
              rw [← hKeq]; dsimp only [cNew, nurbsSsiKnotInsert, Hdr] at hm6 ⊢; fperm hm6
            exact hQ 1#64 m6
              ⟨fun _ => ⟨hValid, htd1, htd8, ht0, ht1⟩, fun _ => rfl⟩
              (Or.inr rfl) (fun _ => hWritten) (fun h => absurd h (by decide))

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_eval_deg1_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_eval_deg2_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_deg3_q_comp_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_eval_deg3_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_eval_rat_curve_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_insert_knots_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_insert_ctrl_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_knot_insert_curve_wp

end LeanQbe.T.Examples.BRep.Proofs
