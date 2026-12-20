/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 0 WP Proof: `lia_dvdtight_fast` (`GrindCheckers.Cutsat.ProofsFastTight`)

Complete FrameCalc WP soundness proof (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`/`i128`) divisibility tightening (`OP_DVD_TIGHT`: `dvd_le_tight_mod`),
unified onto `RuleSemantics` (`GrindScalarCoeff.i64`, `dvdtight_rule_holds`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic, List & `acc128` WP Helpers -/

private theorem maxFacts_stride_lt35 {nVars maxFacts stride : Nat}
    (hnv : nVars ≤ 65536) (hmf : maxFacts ≤ 65536) (hs : stride = nVars + 3) :
    maxFacts * stride < 2 ^ 35 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hmf (hs ▸ Nat.add_le_add_right hnv 3)) (by decide)

private theorem slot_lt58 {id maxFacts stride : Nat}
    (hid : id < maxFacts) (hmax : maxFacts * stride < 2 ^ 35) : id * stride < 2 ^ 58 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right stride (Nat.le_of_lt hid)) hmax)
    (by decide)

private theorem slot_add_k_lt {base k nVars stride len : Nat}
    (hbnd : base + stride ≤ len) (hs : stride = nVars + 3) (hk : k < 3) : base + k < len :=
  Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk (Nat.le_add_left 3 nVars)) base) (hs ▸ hbnd)

private theorem slot_add3_v_lt {base v nVars stride len : Nat}
    (hbnd : base + stride ≤ len) (hs : stride = nVars + 3) (hv : v < nVars) :
    base + 3 + v < len :=
  Nat.lt_of_lt_of_le
    (Nat.add_assoc base 3 v ▸ Nat.add_comm 3 v ▸
      Nat.add_lt_add_left (Nat.add_lt_add_right hv 3) base) (hs ▸ hbnd)

private theorem off_add_k_lt {off k len : Nat} (h4 : off + 4 ≤ len) (hk : k < 4) :
    off + k < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) h4

private theorem bv64_addk_toNat {bBv : BitVec 64} {base k : Nat}
    (hb : bBv.toNat = base) (hblt : base < 2 ^ 58) (hk : k < 8) :
    (bBv + BitVec.ofNat 64 k).toNat = base + k := by
  rw [bv64_add_k_toNat bBv k (hb ▸ Nat.lt_trans (Nat.add_lt_add hblt hk) (by decide)), hb]

private theorem bv64_add3v_toNat {bBv v : BitVec 64} {base nVars : Nat}
    (hb : bBv.toNat = base) (hblt : base < 2 ^ 58) (hnv : nVars ≤ 65536) (hv : v.toNat < nVars) :
    (bBv + 3#64 + v).toNat = base + 3 + v.toNat := by
  have h1 : (bBv + 3#64).toNat = base + 3 := bv64_addk_toNat hb hblt (by decide)
  rw [bv64_add_toNat (bBv + 3#64) v (h1 ▸
    Nat.lt_of_lt_of_le
      (Nat.add_lt_add (Nat.add_lt_add_right hblt 3) (Nat.lt_of_lt_of_le hv hnv)) (by decide)), h1]

private theorem bv64_v_add1_toNat {v : BitVec 64} {nVars : Nat}
    (hnv : nVars ≤ 65536) (hv : v.toNat < nVars) : (v + 1#64).toNat = v.toNat + 1 :=
  bv64_add1_toNat v
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hv hnv) 1) (by decide))

private theorem decodeFastFact_coeff_getD (fs : List (BitVec 64)) (nVars stride idx u : Nat)
    (hu : u < nVars) :
    (decodeFastFact fs nVars stride idx).coeffs.getD u 0 =
      (fs.getD (idx * stride + 3 + u) 0#64).toInt := by
  dsimp only [decodeFastFact]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
  rfl

private theorem acc0_zero_val_drop (as : List (BitVec 64)) (hlen : 4 ≤ as.length) :
    let a4 := (((as.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64
    acc128Val (a4.take 4) 0 = 0 ∧ a4.drop 4 = as.drop 4 := by
  rcases as with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
  all_goals first | exact ⟨rfl, rfl⟩ | exact absurd hlen (by decide)

private theorem acc128_sub_eq {s0 s1 s2 : List (BitVec 64)} {t a b : BitVec 64}
    (hz : acc128Val s0 0 = 0) (ht : t ≠ 0x8000000000000000#64)
    (h1 : acc128Val s1 0 = acc128Val s0 0 + (1 : BitVec 64).toInt * a.toInt)
    (h2 : acc128Val s2 0 = acc128Val s1 0 + (0#64 - t).toInt * b.toInt) :
    acc128Val s2 0 = a.toInt - t.toInt * b.toInt := by
  rw [h2, h1, hz, bv64_neg_toInt t ht, show (1 : BitVec 64).toInt = 1 from rfl,
    Int.zero_add, Int.one_mul, Int.neg_mul]
  exact Int.sub_eq_add_neg.symm

private theorem bv64_dvd_of_umod_zero (d g : BitVec 64) (h : d % g = 0#64) :
    Int.ofNat g.toNat ∣ Int.ofNat d.toNat := by
  have h0 : d.toNat % g.toNat = 0 := by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_umod] at this; exact this
  exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h0)

private theorem bv64_delta_toInt (r g : BitVec 64)
    (hgLt : g.toNat < 2 ^ 63) (hrLt : r.toNat < g.toNat) :
    (if r = 0#64 then 0#64 else g - r).toInt =
      if r.toInt = 0 then 0 else Int.ofNat g.toNat - r.toInt := by
  have hrInt : r.toInt = Int.ofNat r.toNat := bv64_toInt_of_lt_pow63 r (Nat.lt_trans hrLt hgLt)
  by_cases hr0 : r = 0#64
  · subst hr0; rfl
  · have hrNe0 : r.toNat ≠ 0 := fun h0 => hr0 (BitVec.eq_of_toNat_eq h0)
    have hrIntNe : r.toInt ≠ 0 := fun h0 => hrNe0 (Int.ofNat.inj (hrInt ▸ h0))
    rw [ite_eq_right (fun h => absurd h hr0), ite_eq_right (fun h => absurd h hrIntNe)]
    have hsubNat : (g - r).toNat = g.toNat - r.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hrLt))
    have hsubLt : (g - r).toNat < 2 ^ 63 :=
      hsubNat ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hgLt
    rw [bv64_toInt_of_lt_pow63 (g - r) hsubLt, hsubNat, hrInt]
    exact Int.ofNat_sub (Nat.le_of_lt hrLt)

private theorem getElem_append_head {α : Type _} :
    ∀ (xs ys : List α) (x : α) (n : Nat), xs.length = n → ∀ (hlt : n < (xs ++ x :: ys).length),
      (xs ++ x :: ys)[n]'hlt = x
  | [], _, _, 0, _, _ => rfl
  | _ :: xs, ys, x, n + 1, h, _ => getElem_append_head xs ys x n (Nat.succ.inj h) _

private theorem pull_facts_acc {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D ⋆ E ⋆ R))) m) : (E ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ R)) m := by fperm h

private theorem pull_fin_in {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D ⋆ (E ⋆ (F ⋆ G)) ⋆ R))) m) :
    (A ⋆ E ⋆ (F ⋆ G ⋆ B ⋆ C ⋆ D ⋆ R)) m := by fperm h

private theorem pull_fin_out {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ E ⋆ (F ⋆ G ⋆ B ⋆ C ⋆ D ⋆ R)) m) :
    (C ⋆ D ⋆ (E ⋆ (F ⋆ G)) ⋆ (A ⋆ B) ⋆ R) m := by fperm h

private theorem wp_load_meta {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr : BitVec 64} {ms : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < ms.length) (hm : (array64 mPtr ms ⋆ R) m)
    {k : Val i64 → Expr Val Cont [i64]} (hk : wp Γ Q X (k (ms.getD i 0#64)) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 i)) (Arg.imm 8#64)) fun p1 =>
       Expr.let_ (op2 (.add i64) (Arg.var mPtr) (Arg.var p1.fst)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) k) m :=
  wp_load_imm i hi hm (getD0_eq_getElem ms i hi ▸ hk)

private theorem wp_load_var {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arr idxBv : BitVec 64} {idx : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [i64]} (hidx : idxBv.toNat = idx) (hi : idx < xs.length)
    (hm : (array64 arr xs ⋆ R) m) (hc : wp Γ Q X (cont (xs[idx]'hi)) m) :
    wp Γ Q X
      (Expr.let_ (opMul (.var idxBv) (.imm 8)) fun p1 =>
       Expr.let_ (opAdd (.var arr) (.var p1.fst)) fun p2 =>
       Expr.load i64 (.var p2.fst) cont) m :=
  wp_mul_add (wp_load_array64 (addr_mul8 arr idxBv idx hidx) hi hm hc)

private theorem wp_load_add {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arr bBv kBv : BitVec 64} {idx : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [i64]} (hidx : (bBv + kBv).toNat = idx) (hi : idx < xs.length)
    (hm : (array64 arr xs ⋆ R) m) (hc : wp Γ Q X (cont (xs[idx]'hi)) m) :
    wp Γ Q X
      (Expr.let_ (opAdd (.var bBv) (.imm kBv)) fun p1 =>
       Expr.let_ (opMul (.var p1.fst) (.imm 8)) fun p2 =>
       Expr.let_ (opAdd (.var arr) (.var p2.fst)) fun p3 =>
       Expr.load i64 (.var p3.fst) cont) m :=
  wp_add_mul_add (wp_load_array64 (addr_mul8 arr (bBv + kBv) idx hidx) hi hm hc)

private noncomputable abbrev eAccZero4
    (acc : BitVec 64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opMul (.imm 0) (.imm 8)) fun a0a =>
  Expr.let_ (opAdd (.var acc) (.var a0a.fst)) fun a0 =>
  Expr.store (t := i64) (.imm 0) (.var a0.fst)
  (Expr.let_ (opMul (.imm 1) (.imm 8)) fun a1a =>
  Expr.let_ (opAdd (.var acc) (.var a1a.fst)) fun a1 =>
  Expr.store (t := i64) (.imm 0) (.var a1.fst)
  (Expr.let_ (opMul (.imm 2) (.imm 8)) fun a2a =>
  Expr.let_ (opAdd (.var acc) (.var a2a.fst)) fun a2 =>
  Expr.store (t := i64) (.imm 0) (.var a2.fst)
  (Expr.let_ (opMul (.imm 3) (.imm 8)) fun a3a =>
  Expr.let_ (opAdd (.var acc) (.var a3a.fst)) fun a3 =>
  Expr.store (t := i64) (.imm 0) (.var a3.fst) k)))

private noncomputable abbrev eAccFinModTail (acc gVal ok1 ok2 : BitVec 64)
    (cont : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opCmp .eq (.var ok1) (.imm 0)) fun o1z =>
  Expr.jnz (.var o1z.fst) eDivRet0
  (Expr.let_ (opCmp .eq (.var ok2) (.imm 0)) fun o2z =>
  Expr.jnz (.var o2z.fst) eDivRet0
  (Expr.let_ (opMul (.imm 4) (.imm 8)) fun a4a =>
  Expr.let_ (opAdd (.var acc) (.var a4a.fst)) fun a4 =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_finish_mod"
    (.var acc, .var gVal, .var a4.fst, ()) fun ok3 =>
  Expr.let_ (opCmp .eq (.var ok3.fst) (.imm 0)) fun o3z =>
  Expr.jnz (.var o3z.fst) eDivRet0
  (Expr.let_ (opMul (.imm 4) (.imm 8)) fun r4a =>
  Expr.let_ (opAdd (.var acc) (.var r4a.fst)) fun r4 =>
  Expr.load i64 (.var r4.fst) cont)))

private theorem wp_acc_zero4 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {acc : BitVec 64} {as : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]} (has4 : 4 ≤ as.length) (hm : (array64 acc as ⋆ R) m)
    (hk : ∀ sl0 m4, sl0.length = 4 → acc128Val sl0 0 = 0 →
      (array64 acc sl0 ⋆ (array64 (acc + BitVec.ofNat 64 (8 * 4)) (as.drop 4) ⋆ R)) m4 →
      wp Γ Q X k m4) :
    wp Γ Q X (eAccZero4 acc k) m := by
  dsimp only [eAccZero4]
  refine wp_mul_add (wp_store_array64 (addr_mul8_imm acc 0)
    (Nat.lt_of_lt_of_le (by decide) has4) hm fun m1 hm1 =>
    wp_mul_add (wp_store_array64 (addr_mul8_imm acc 1)
      (set_lt (Nat.lt_of_lt_of_le (by decide) has4)) hm1 fun m2 hm2 =>
    wp_mul_add (wp_store_array64 (addr_mul8_imm acc 2)
      (set_lt (set_lt (Nat.lt_of_lt_of_le (by decide) has4))) hm2 fun m3 hm3 =>
    wp_mul_add (wp_store_array64 (addr_mul8_imm acc 3)
      (set_lt (set_lt (set_lt (Nat.lt_of_lt_of_le (by decide) has4)))) hm3 fun m4 hm4 => ?_))))
  have ⟨hz, hdrop⟩ := acc0_zero_val_drop as has4
  have hlen4 : 4 ≤ ((((as.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64).length := by
    rw [List.length_set, List.length_set, List.length_set, List.length_set]; exact has4
  change (array64 acc ((((as.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64) ⋆ R) m4 at hm4
  rw [array64_split_at acc _ 4 hlen4, hdrop] at hm4
  exact hk _ m4 (List.length_take_of_le hlen4) hz (sep2_1 hm4)

private theorem wp_acc_mul_add_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {acc wVal xVal : BitVec 64} {w x : Arg Val i64} (hw : w.val = wVal) (hx : x.val = xVal)
    {sl : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hsl : sl.length = 4) (hm : (array64 acc sl ⋆ R) m)
    (hk : ∀ ok sl' m', (ok = 0#64 ∨ ok = 1#64) → sl'.length = 4 → (array64 acc sl' ⋆ R) m' →
      (ok = 1#64 → acc128Val sl' 0 = acc128Val sl 0 + wVal.toInt * xVal.toInt) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
      (.var acc, w, x, ()) k) m :=
  call_step hMulAdd ⟨sl, R, hsl, hm, fun ok sl' m' h1 h2 h3 h4 =>
    hk ok sl' m' h1 h2 h3 (by rw [← hw, ← hx]; exact h4)⟩

private theorem wp_acc_fin_mod_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec)
    {acc gVal ok1 ok2 : BitVec 64} {sl2 asRest : List (BitVec 64)}
    {R : Mem 64 → Prop} {m6 : Mem 64} {cont : BitVec 64 → Expr Val Cont [i64]}
    (hsl2 : sl2.length = 4) (hrest1 : 1 ≤ asRest.length)
    (hok1 : ok1 = 0#64 ∨ ok1 = 1#64) (hok2 : ok2 = 0#64 ∨ ok2 = 1#64)
    (hm6 : (array64 acc sl2 ⋆ (array64 (acc + BitVec.ofNat 64 (8 * 4)) asRest ⋆ R)) m6)
    (hFail : ∀ as' m', as'.length = 4 + asRest.length → (array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hCont : ∀ rVal as7 m7, ok1 = 1#64 → ok2 = 1#64 → as7.length = 4 + asRest.length →
      (array64 acc as7 ⋆ R) m7 →
      0 < gVal.toNat ∧ gVal.toNat < 2 ^ 63 ∧
      rVal.toInt = (acc128Val sl2 0).emod (Int.ofNat gVal.toNat) ∧ rVal.toNat < gVal.toNat →
      wp Γ Q X (cont rVal) m7) :
    wp Γ Q X (eAccFinModTail acc gVal ok1 ok2 cont) m6 := by
  have hm6Re : (array64 acc (sl2 ++ asRest) ⋆ R) m6 := by
    rw [array64_append, hsl2]; exact sep2_1_back hm6
  have hlenRe : (sl2 ++ asRest).length = 4 + asRest.length := by rw [List.length_append, hsl2]
  dsimp only [eAccFinModTail, eDivRet0]
  refine wp_eq_imm_jnz (fun _ => hFail (sl2 ++ asRest) m6 hlenRe hm6Re) fun hne1 =>
    wp_eq_imm_jnz (fun _ => hFail (sl2 ++ asRest) m6 hlenRe hm6Re) fun hne2 => ?_
  have hok1E := bv64_eq1 hok1 hne1; have hok2E := bv64_eq1 hok2 hne2
  rcases asRest with _ | ⟨v4, tail⟩
  · exact absurd hrest1 (by decide)
  have hm6Sp : (array64 acc sl2 ⋆ cell64 (acc + 4#64 * 8#64) v4 ⋆
      (array64 (acc + 32#64 + 8#64) tail ⋆ R)) m6 := by
    change (array64 acc sl2 ⋆ ((cell64 (acc + 32#64) v4 ⋆ array64 (acc + 32#64 + 8#64) tail) ⋆
      R)) m6 at hm6
    change (array64 acc sl2 ⋆ cell64 (acc + 32#64) v4 ⋆
      (array64 (acc + 32#64 + 8#64) tail ⋆ R)) m6
    clear hm6Re; fperm hm6
  clear hm6 hm6Re
  refine wp_mul_add (call_step hFinMod
    ⟨sl2, v4, array64 (acc + 32#64 + 8#64) tail ⋆ R, hsl2, hm6Sp, ?_⟩)
  intro ok3 rVal m7 hok3 hm7 hmod
  let as7 := sl2 ++ rVal :: tail
  have has7Len : as7.length = 4 + (v4 :: tail).length := by rw [List.length_append, hsl2]; rfl
  have hm7Re : (array64 acc as7 ⋆ R) m7 := by
    have h1 :
        (array64 acc sl2 ⋆ array64 (acc + BitVec.ofNat 64 (8 * 4)) (rVal :: tail) ⋆ R) m7 := by
      change (array64 acc sl2 ⋆ (cell64 (acc + 32#64) rVal ⋆
        array64 (acc + 32#64 + 8#64) tail) ⋆ R) m7
      change (array64 acc sl2 ⋆ cell64 (acc + 32#64) rVal ⋆
        (array64 (acc + 32#64 + 8#64) tail ⋆ R)) m7 at hm7
      fperm hm7
    dsimp only [as7]; rw [array64_append, hsl2]; exact h1
  clear hm7
  refine wp_eq_imm_jnz (fun _ => hFail as7 m7 has7Len hm7Re) fun hne3 => ?_
  have h4lt : 4 < as7.length := has7Len ▸ Nat.lt_add_of_pos_right (Nat.succ_pos tail.length)
  have hrGet : as7[4]'h4lt = rVal := getElem_append_head sl2 tail rVal 4 hsl2 h4lt
  exact wp_load_imm 4 h4lt hm7Re
    (hrGet ▸ hCont rVal as7 m7 hok1E hok2E has7Len hm7Re (hmod (bv64_eq1 hok3 hne3)))

/-! ## 2. `lia_dvdtight_fast_wp` -/

/-- WP soundness of `lia_dvdtight_fast`. -/
public theorem lia_dvdtight_fast_wp (Γ : Env)
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec) :
    ∀ xs m Q X, liaStepFastAccSpec xs m Q X → Func.wp Γ lia_dvdtight_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, _, _,
      hstrEq, hfsLen, hasLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  have has5 : 5 ≤ as.length :=
    hasLen ▸ Nat.le_trans (by decide : 5 ≤ 4 * 1 + 4)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.succ_pos nVars)) 4)
  have hFail0 : ∀ (fs' as' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' as' m' hfl hal hm' =>
      hQ 0#64 ms fs' as' m' (Or.inl rfl) hmsLen hfl hal hm' (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_dvdtight_fast_body]
  have hmM := sep4_2 hm
  refine wp_load_meta 0 (hmsLen ▸ by decide) hmM (wp_load_meta 1 (hmsLen ▸ by decide) hmM
    (wp_load_meta 2 (hmsLen ▸ by decide) hmM (wp_load_meta 5 (hmsLen ▸ by decide) hmM
      (wp_load_meta 6 (hmsLen ▸ by decide) hmM ?_))))
  refine wp_jnz_uge (fun _ => hFail0 fs as m rfl rfl hm) fun hnfLt =>
    wp_step_add_i64 (wp_jnz_ugt (fun _ => hFail0 fs as m rfl rfl hm) fun hoff4Bv => ?_)
  have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
  have hoffN : (ms.getD 6 0#64 + 4#64).toNat = off0 + 4 :=
    bv64_addk_toNat rfl hoffLt58 (k := 4) (by decide)
  have hoff4 : off0 + 4 ≤ cs.length := hoffN ▸ hcwords ▸ hoff4Bv
  have ho0 : off0 < cs.length := off_add_k_lt hoff4 (k := 0) (by decide)
  have ho1 : off0 + 1 < cs.length := off_add_k_lt hoff4 (k := 1) (by decide)
  have ho2 : off0 + 2 < cs.length := off_add_k_lt hoff4 (k := 2) (by decide)
  have ho3 : off0 + 3 < cs.length := off_add_k_lt hoff4 (k := 3) (by decide)
  have hmC := sep4_1 hm
  refine wp_load_var rfl ho0 hmC
    (wp_load_add (bv64_addk_toNat rfl hoffLt58 (k := 1) (by decide)) ho1 hmC
    (wp_load_add (bv64_addk_toNat rfl hoffLt58 (k := 2) (by decide)) ho2 hmC
    (wp_load_add (bv64_addk_toNat rfl hoffLt58 (k := 3) (by decide)) ho3 hmC
    (wp_step_add_i64 ?_))))
  let idDvd := cs[off0]'ho0; let idLe := cs[off0 + 1]'ho1
  let tVal := cs[off0 + 2]'ho2; let gVal := cs[off0 + 3]'ho3
  refine wp_jnz_uge (fun _ => hFail0 fs as m rfl rfl hm) fun hidDvdLt =>
    wp_jnz_uge (fun _ => hFail0 fs as m rfl rfl hm) fun hidLeLt =>
    wp_jnz_eq (fun _ => hFail0 fs as m rfl rfl hm) fun htNeMin =>
    wp_jnz_eq (fun _ => hFail0 fs as m rfl rfl hm) fun hgNe0 =>
    wp_jnz_uge (fun _ => hFail0 fs as m rfl rfl hm) fun hgLt63 => ?_
  have hgPos : 0 < gVal.toNat := bv64_pos_of_ne0 hgNe0
  have hgLt63' : gVal.toNat < 2 ^ 63 := hgLt63
  refine wp_step_mul_i64 (wp_step_mul_i64 ?_)
  have hmaxLt := maxFacts_stride_lt35 hnvLe hmfLe hstrEq
  have hidDvdMax := Nat.lt_trans hidDvdLt hnfLt
  have hidLeMax := Nat.lt_trans hidLeLt hnfLt
  have ⟨hbdEq, hbdBnd, _, _, _⟩ := fast_slot_mul_props idDvd (ms.getD 5 0#64)
    nVars idDvd.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq hidDvdMax hfsLen rfl rfl
  have ⟨hblEq, hblBnd, _, _, _⟩ := fast_slot_mul_props idLe (ms.getD 5 0#64)
    nVars idLe.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq hidLeMax hfsLen rfl rfl
  have hbdLt58 := slot_lt58 hidDvdMax hmaxLt
  have hblLt58 := slot_lt58 hidLeMax hmaxLt
  have hmF := sep4_3 hm
  have hbd0Lt : idDvd.toNat * stride < fs.length := slot_add_k_lt hbdBnd hstrEq (k := 0) (by decide)
  have hbl0Lt : idLe.toNat * stride < fs.length := slot_add_k_lt hblBnd hstrEq (k := 0) (by decide)
  have hbd1Lt := slot_add_k_lt hbdBnd hstrEq (k := 1) (by decide)
  refine wp_load_var hbdEq hbd0Lt hmF
    (wp_jnz_ne (fun _ => hFail0 fs as m rfl rfl hm) fun hDvdK =>
    wp_load_var hblEq hbl0Lt hmF
    (wp_jnz_ne (fun _ => hFail0 fs as m rfl rfl hm) fun hLeK =>
    wp_load_add (bv64_addk_toNat hbdEq hbdLt58 (k := 1) (by decide)) hbd1Lt hmF
    (wp_urem _ _ _ hgNe0 fun _ hrEq =>
    wp_jnz_ne (fun _ => hFail0 fs as m rfl rfl hm) fun hMod0 => wp_step_sub_i64 ?_)))
  have hDvdKind : fs.getD (idDvd.toNat * stride) 0#64 = 2#64 :=
    (getD0_eq_getElem _ _ hbd0Lt).trans hDvdK
  have hLeKind : fs.getD (idLe.toNat * stride) 0#64 = 0#64 :=
    (getD0_eq_getElem _ _ hbl0Lt).trans hLeK
  have hgd : Int.ofNat gVal.toNat ∣ Int.ofNat (fs.getD (idDvd.toNat * stride + 1) 0#64).toNat := by
    rw [getD0_eq_getElem _ _ hbd1Lt]
    exact bv64_dvd_of_umod_zero _ gVal (hrEq ▸ hMod0)
  clear hmM hmC hmF hDvdK hLeK hrEq hMod0 hgLt63
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
    ∃ asV : List (BitVec 64), asV.length = as.length ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asV ⋆ R) mV ∧
      v.toNat ≤ nVars ∧ ∀ u, u < v.toNat →
        Int.ofNat gVal.toNat ∣ ((fs.getD (idLe.toNat * stride + 3 + u) 0#64).toInt -
          tVal.toInt * (fs.getD (idDvd.toNat * stride + 3 + u) 0#64).toInt)
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m ⟨as, rfl, hm, Nat.zero_le _,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨asV, hasVLen, hmV, _, hVDvd⟩ hVRec
  dsimp only [Blocks.get, id_eq]
  have hasV5 : 5 ≤ asV.length := hasVLen ▸ has5
  have hasV4 : 4 ≤ asV.length := Nat.le_trans (by decide) hasV5
  have hasVDrop1 : 1 ≤ (asV.drop 4).length := by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hasV5
  have hLenDrop : ∀ {n}, n = 4 + (asV.drop 4).length → n = as.length := fun h =>
    h.trans (by rw [List.length_drop, Nat.add_sub_of_le hasV4, hasVLen])
  refine wp_ult_jnz (a := v) (fun hvLt => ?_) (fun hvNot => ?_)
  · have hlv := bv64_add3v_toNat hblEq hblLt58 hnvLe hvLt
    have hdv := bv64_add3v_toNat hbdEq hbdLt58 hnvLe hvLt
    have hlvLt := slot_add3_v_lt hblBnd hstrEq hvLt
    have hdvLt := slot_add3_v_lt hbdBnd hstrEq hvLt
    refine wp_acc_zero4 hasV4 (sep4_4 hmV) fun sl0 m4 hsl0 hzero hm4 =>
      wp_add2_mul_add (wp_load_array64 (addr_mul8 facts _ _ hlv) hlvLt (pull_facts_acc hm4)
      (wp_acc_mul_add_call hMulAdd (arg_val_imm _) (arg_val_var _) hsl0 hm4
        fun ok1 sl1 m5 hok1 hsl1 hm5 hval1 =>
      wp_add2_mul_add (wp_load_array64 (addr_mul8 facts _ _ hdv) hdvLt (pull_facts_acc hm5)
      (wp_acc_mul_add_call hMulAdd (arg_val_var _) (arg_val_var _) hsl1 hm5
        fun ok2 sl2 m6 hok2 hsl2 hm6 hval2 =>
      wp_acc_fin_mod_tail hFinMod hsl2 hasVDrop1 hok1 hok2 hm6
        (fun as' m' hal hm' => hFail0 fs as' m' rfl (hLenDrop hal) (sep4_4_back hm'))
        fun rVal as7 m7 hok1E hok2E has7Len hm7 ⟨_, _, hmodEq, _⟩ =>
      wp_ne_imm_jnz (fun _ => hFail0 fs as7 m7 rfl (hLenDrop has7Len) (sep4_4_back hm7))
        fun hr0 => ?_))))
    have hsum := acc128_sub_eq hzero htNeMin (hval1 hok1E) (hval2 hok2E)
    rw [← getD0_eq_getElem _ _ hlvLt, ← getD0_eq_getElem _ _ hdvLt] at hsum
    rw [hr0, hsum] at hmodEq
    have hdvdV := dvd_of_emod_zero hmodEq.symm
    have hv1 := bv64_v_add1_toNat hnvLe hvLt
    refine wp_step_add_i64 (hVRec (v + 1#64, ()) m7
      (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
      ⟨as7, hLenDrop has7Len, sep4_4_back hm7, hv1 ▸ hvLt, fun u hu => ?_⟩)
    by_cases heq : u = v.toNat
    · exact heq ▸ hdvdV
    · rw [hv1] at hu; exact hVDvd u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) heq)
  · have hVDvdAll : ∀ u, u < nVars →
        Int.ofNat gVal.toNat ∣ ((fs.getD (idLe.toNat * stride + 3 + u) 0#64).toInt -
          tVal.toInt * (fs.getD (idDvd.toNat * stride + 3 + u) 0#64).toInt) :=
      fun u hu => hVDvd u (Nat.lt_of_lt_of_le hu hvNot)
    have hlc := bv64_addk_toNat hblEq hblLt58 (k := 2) (by decide)
    have hdc := bv64_addk_toNat hbdEq hbdLt58 (k := 2) (by decide)
    have hlcLt := slot_add_k_lt hblBnd hstrEq (k := 2) (by decide)
    have hdcLt := slot_add_k_lt hbdBnd hstrEq (k := 2) (by decide)
    refine wp_acc_zero4 hasV4 (sep4_4 hmV) fun sl0 m4 hsl0 hzero hm4 =>
      wp_load_add hlc hlcLt (pull_facts_acc hm4)
      (wp_acc_mul_add_call hMulAdd (arg_val_imm _) (arg_val_var _) hsl0 hm4
        fun okc1 sl1 m5 hokc1 hsl1 hm5 hval1 =>
      wp_load_add hdc hdcLt (pull_facts_acc hm5)
      (wp_acc_mul_add_call hMulAdd (arg_val_var _) (arg_val_var _) hsl1 hm5
        fun okc2 sl2 m6 hokc2 hsl2 hm6 hval2 =>
      wp_acc_fin_mod_tail hFinMod hsl2 hasVDrop1 hokc1 hokc2 hm6
        (fun as' m' hal hm' => hFail0 fs as' m' rfl (hLenDrop hal) (sep4_4_back hm'))
        fun rVal as7 m7 hokc1E hokc2E has7Len hm7 ⟨_, _, hrModEq, hrLtG⟩ => ?_))
    have hcSum := acc128_sub_eq hzero htNeMin (hval1 hokc1E) (hval2 hokc2E)
    rw [← getD0_eq_getElem _ _ hlcLt, ← getD0_eq_getElem _ _ hdcLt] at hcSum
    rw [hcSum] at hrModEq
    have has7Len' : as7.length = as.length := hLenDrop has7Len
    have has7_4 : 4 ≤ as7.length := Nat.le_trans (by decide) (has7Len' ▸ has5)
    refine gc_wp_join_tup _ _ (fun ⟨dlt, ()⟩ mD => mD = m7 ∧
      dlt = if rVal = 0#64 then 0#64 else gVal - rVal) ?_
      (fun Jd hJd => wp_eq_imm_jnz
        (fun h0 => hJd (0#64, ()) m7 ⟨rfl, by rw [h0]; rfl⟩)
        (fun hne => wp_step_sub_i64 (hJd (gVal - rVal, ()) m7
          ⟨rfl, (ite_eq_right (fun h => absurd h hne)).symm⟩)))
    rintro ⟨dlt, ⟨⟩⟩ mD ⟨rfl, hdlt⟩
    have ⟨hdstEq, hdstBnd, _, _, _⟩ := fast_slot_mul_props (ms.getD 1 0#64) (ms.getD 5 0#64)
      nVars nFacts maxFacts stride fs.length hnvLe hmfLe hstrEq hnfLt hfsLen rfl rfl
    have hdstLt58 := slot_lt58 hnfLt hmaxLt
    have hdst0Lt : nFacts * stride < fs.length := slot_add_k_lt hdstBnd hstrEq (k := 0) (by decide)
    have hdst1Lt := slot_add_k_lt hdstBnd hstrEq (k := 1) (by decide)
    have hdst2Lt := slot_add_k_lt hdstBnd hstrEq (k := 2) (by decide)
    refine wp_acc_zero4 has7_4 hm7 fun sl0 m4 hsl0 hzero2 hm4 =>
      wp_load_add hlc hlcLt (pull_facts_acc hm4)
      (wp_acc_mul_add_call hMulAdd (arg_val_imm _) (arg_val_var _) hsl0 hm4
        fun oks1 sll1 m8 hoks1 hsll1 hm8 hvals1 =>
      wp_acc_mul_add_call hMulAdd (arg_val_imm _) (arg_val_var _) hsll1 hm8
        fun oks2 sll2 m9 hoks2 hsll2 hm9 hvals2 => ?_)
    let as9 := sll2 ++ as7.drop 4
    have has9Len : as9.length = as.length := by
      rw [List.length_append, hsll2, List.length_drop, Nat.add_sub_of_le has7_4, has7Len']
    have hm9Re :
        (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as9 ⋆ R) m9 := by
      dsimp only [as9]; rw [array64_append, hsll2]; exact sep4_4_back (sep2_1_back hm9)
    refine wp_eq_imm_jnz (fun _ => hFail0 fs as9 m9 rfl has9Len hm9Re) fun hne1 =>
      wp_eq_imm_jnz (fun _ => hFail0 fs as9 m9 rfl has9Len hm9Re) fun hne2 => ?_
    have hoks1E := bv64_eq1 hoks1 hne1; have hoks2E := bv64_eq1 hoks2 hne2
    have hdst2Addr : facts + (ms.getD 1 0#64 * ms.getD 5 0#64) * (8 : BitVec 64) +
        (2 : BitVec 64) * (8 : BitVec 64) =
        facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2)) := by
      rw [addr_mul8 facts _ (nFacts * stride) hdstEq]
      exact addr_mul8_add facts (nFacts * stride) 2#64 2 hdstLt58 rfl (by decide)
    rw [array64_cell_out facts fs (nFacts * stride + 2) hdst2Lt] at hm9
    have hm9Fin := pull_fin_in hm9
    clear hm9 hm9Re
    refine wp_step_mul_i64 (wp_mul_add (wp_mul_add (call_step hFin ?_)))
    dsimp only [liaAcc128FinishSpec, vals, Tup.map, Arg.val]; rw [hdst2Addr]
    refine ⟨sll2, fs[nFacts * stride + 2]'hdst2Lt, _, hsll2, hm9Fin, ?_⟩
    intro oks3 newC m10 hoks3 hm10 hnewC
    let fs10 := fs.set (nFacts * stride + 2) newC
    have hfs10Len : fs10.length = fs.length := List.length_set ..
    have hm10Re :
        (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs10 ⋆ array64 acc as9 ⋆ R) m10 := by
      dsimp only [fs10, as9]
      rw [← array64_cell_in facts fs (nFacts * stride + 2) newC hdst2Lt, array64_append, hsll2]
      exact pull_fin_out hm10
    clear hm10
    refine wp_eq_imm_jnz (fun _ => hFail0 fs10 as9 m10 hfs10Len has9Len hm10Re) fun hne3 => ?_
    have hoks3E := bv64_eq1 hoks3 hne3
    have hdst1 := bv64_addk_toNat hdstEq hdstLt58 (k := 1) (by decide)
    refine wp_mul_add (wp_store_array64 (addr_mul8 facts _ _ hdstEq) (hfs10Len ▸ hdst0Lt)
      (sep4_3 hm10Re) fun mf1 hmf1 =>
      wp_add_mul_add (wp_store_array64 (addr_mul8 facts _ _ hdst1) (len_set hfs10Len ▸ hdst1Lt)
        hmf1 fun mf2 hmf2 => ?_))
    have hnewCInt : newC.toInt =
        (fs.getD (idLe.toNat * stride + 2) 0#64).toInt +
          let r := ((fs.getD (idLe.toNat * stride + 2) 0#64).toInt -
            tVal.toInt * (fs.getD (idDvd.toNat * stride + 2) 0#64).toInt).emod
            (Int.ofNat gVal.toNat)
          if r = 0 then 0 else Int.ofNat gVal.toNat - r := by
      have h1 := hvals1 hoks1E; have h2 := hvals2 hoks2E; have h3 := hnewC hoks3E
      rw [hzero2] at h1
      rw [h3, h2, h1, show (1 : BitVec 64).toInt = 1 from rfl, Int.zero_add, Int.one_mul,
        Int.one_mul, ← getD0_eq_getElem _ _ hlcLt, hdlt,
        bv64_delta_toInt rVal gVal hgLt63' hrLtG, hrModEq]; rfl
    let ff2 := (fs10.set (nFacts * stride) 0#64).set (nFacts * stride + 1) 0#64
    let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v2, ()⟩ m2 =>
      ∃ fs2 : List (BitVec 64), fs2.length = fs.length ∧
        (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs2 ⋆ array64 acc as9 ⋆ R) m2 ∧
        v2.toNat ≤ nVars ∧
        (∀ idx, idx < nFacts →
          decodeFastFact fs2 nVars stride idx = decodeFastFact fs nVars stride idx) ∧
        fs2.getD (nFacts * stride) 0#64 = 0#64 ∧
        fs2.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
        fs2.getD (nFacts * stride + 2) 0#64 = newC ∧
        ∀ u, u < v2.toNat →
          fs2.getD (nFacts * stride + 3 + u) 0#64 = fs.getD (idLe.toNat * stride + 3 + u) 0#64
    refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v2
      (fun J2 hJ2 => hJ2 (0#64, ()) mf2 ⟨ff2, len_set (len_set hfs10Len), sep4_3_back hmf2,
        Nat.zero_le _, fun idx hidx => by
          dsimp only [ff2, fs10]
          rw [decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_add_right _ 1) idx hidx,
            decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_refl _) idx hidx,
            decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_add_right _ 2) idx hidx],
        by dsimp only [ff2]; rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)),
            getD0_set_self _ _ _ (hfs10Len ▸ hdst0Lt)],
        getD0_set_self _ _ _ (len_set hfs10Len ▸ hdst1Lt),
        by dsimp only [ff2, fs10]; rw [
            getD0_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) _)),
            getD0_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))),
            getD0_set_self _ _ _ hdst2Lt],
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
    rintro J2 ⟨v2, ⟨⟩⟩ m2 ⟨fs2, hfs2Len, hm2, _, h2Pre, h2k, h2d, h2c, h2cp⟩ h2Rec
    dsimp only [Blocks.get, id_eq]
    refine wp_ult_jnz (a := v2) (fun hv2Lt => ?_) (fun hv2Not => ?_)
    · have hbl2 := bv64_add3v_toNat hblEq hblLt58 hnvLe hv2Lt
      have hdt2 := bv64_add3v_toNat hdstEq hdstLt58 hnvLe hv2Lt
      have hbl2Lt : idLe.toNat * stride + 3 + v2.toNat < fs2.length :=
        hfs2Len ▸ slot_add3_v_lt hblBnd hstrEq hv2Lt
      have hdt2Lt : nFacts * stride + 3 + v2.toNat < fs2.length :=
        hfs2Len ▸ slot_add3_v_lt hdstBnd hstrEq hv2Lt
      have hv21 := bv64_v_add1_toNat hnvLe hv2Lt
      refine wp_add2_mul_add (wp_add2_mul_add
        (wp_load_array64 (addr_mul8 facts _ _ hbl2) hbl2Lt (sep4_3 hm2)
          (wp_store_array64 (addr_mul8 facts _ _ hdt2) hdt2Lt (sep4_3 hm2)
            fun m' hm' => wp_step_add_i64 ?_)))
      have hsrcEq : fs2[idLe.toNat * stride + 3 + v2.toNat]'hbl2Lt =
          fs.getD (idLe.toNat * stride + 3 + v2.toNat) 0#64 := by
        have hget := congrArg (fun f => f.coeffs.getD v2.toNat 0) (h2Pre idLe.toNat hidLeLt)
        rw [decodeFastFact_coeff_getD _ _ _ _ _ hv2Lt,
          decodeFastFact_coeff_getD _ _ _ _ _ hv2Lt] at hget
        rw [← BitVec.eq_of_toInt_eq hget, getD0_eq_getElem _ _ hbl2Lt]
      rw [hsrcEq] at hm'
      refine h2Rec (v2 + 1#64, ()) m' (Nat.sub_lt_sub_left hv2Lt (hv21 ▸ Nat.lt_succ_self _))
        ⟨_, len_set hfs2Len, sep4_3_back hm', hv21 ▸ hv2Lt, ?_, ?_, ?_, ?_, ?_⟩
      · intro idx hidx
        rw [decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq
          (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ _)) idx hidx]
        exact h2Pre idx hidx
      · rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _)))]
        exact h2k
      · rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) (Nat.le_add_right _ _)))]
        exact h2d
      · rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) (Nat.le_add_right _ _)))]
        exact h2c
      · intro u hu
        by_cases heq : u = v2.toNat
        · rw [heq, getD0_set_self _ _ _ hdt2Lt]; rfl
        · rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]
          rw [hv21] at hu; exact h2cp u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) heq)
    · refine wp_mul_add (wp_step_add_i64
        (wp_store_array64 (addr_mul8_imm mPtr 1) (hmsLen ▸ by decide) (sep4_2 hm2) fun m3 hm3 =>
        wp_store_imm 6 (len_set hmsLen ▸ by decide) hm3 fun m4 hm4 => ?_))
      let ms' := (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 (ms.getD 6 0#64 + 4#64)
      refine hQ 1#64 ms' fs2 as9 m4 (Or.inr rfl) (len_set (len_set hmsLen)) hfs2Len has9Len
        (sep4_2_back hm4) fun _ => ?_
      have ⟨hCfg, h3, h1, h6Ge, h6Le⟩ := fast_meta_set16_post ms ms'
        (ms.getD 6 0#64 + 4#64) nFacts maxFacts cs.length hmsLen rfl hnfLt hmfLe
        (hoffN.symm ▸ Nat.le_add_right off0 4) (hoffN.symm ▸ hoff4)
        (by dsimp only [ms']; rw [getD0_eq_getElem ms 1 (hmsLen ▸ by decide)])
      refine ⟨⟨len_set (len_set hmsLen), hCfg.1, hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2⟩,
        h3, h1, hnfLt, h6Ge, h6Le, h2Pre, fun ctx hAll => ?_⟩
      refine (GrindScalarCoeff.i64 nVars 0 0 stride).dvdtight_rule_holds ctx fs fs2
        idDvd.toNat idLe.toNat nFacts tVal.toInt (Int.ofNat gVal.toNat) (Int.ofNat_lt.mpr hgPos)
        (by dsimp only [GrindScalarCoeff.i64, decodeFastFact]; rw [hDvdKind]; rfl)
        (by dsimp only [GrindScalarCoeff.i64, decodeFastFact]; rw [hLeKind]; rfl)
        (by dsimp only [GrindScalarCoeff.i64, decodeFastFact]; rw [h2k]; rfl)
        (hAll idDvd.toNat hidDvdLt) (hAll idLe.toNat hidLeLt)
        (by dsimp only [GrindScalarCoeff.i64, decodeFastFact]; exact hgd)
        (fun u hu => by
          dsimp only [GrindScalarCoeff.i64] at hu ⊢
          rw [decodeFastFact_coeff_getD _ _ _ _ _ hu, decodeFastFact_coeff_getD _ _ _ _ _ hu]
          exact congrArg BitVec.toInt (h2cp u (Nat.lt_of_lt_of_le hu hv2Not)))
        (fun u hu => by
          dsimp only [GrindScalarCoeff.i64] at hu ⊢
          rw [decodeFastFact_coeff_getD _ _ _ _ _ hu, decodeFastFact_coeff_getD _ _ _ _ _ hu]
          exact hVDvdAll u hu)
        (by dsimp only [GrindScalarCoeff.i64, decodeFastFact]; rw [h2c]; exact hnewCInt)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
