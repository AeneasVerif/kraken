/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Mag
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Proofs.MagMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Closed FrameCalc WP Soundness Proofs for FLINT / Arb `mag` (`Flint/Proofs/Mag.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for all `30` functions in `Flint/Src/Mag.lean`, closed to:
* `flintMagMod_ok : ModuleOk flintMagEnv flintMagMod` (`0` externs, `0` exits, acyclic, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private `MagSlot` / `MagAt` & BitVec Helpers -/

private theorem magSlot_store_pair {p : BitVec 64} (man exp : BitVec 64)
    (hwf : MagWord.Wf man exp) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagSlot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p man) i64 (p + 8#64) ∧
    (MagAt p (MagWord.val man exp) ⋆ R)
      (storeMem (storeMem m i64 p man) i64 (p + 8#64) exp) := by
  obtain ⟨m1, m2, hu, hd, ⟨w0, w1, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hflat : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ R)) m := by framecalc using h0
  obtain ⟨hok0, hm1'⟩ := store_cell64 man hflat
  have hrot : (cell64 (p + 8#64) w1 ⋆ (cell64 p man ⋆ R)) (storeMem m i64 p man) := by
    framecalc using hm1'
  obtain ⟨hok1, hm2'⟩ := store_cell64 exp hrot
  have hback : ((cell64 p man ⋆ cell64 (p + 8#64) exp) ⋆ R)
      (storeMem (storeMem m i64 p man) i64 (p + 8#64) exp) := by
    framecalc using hm2'
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hback
  exact ⟨hok0, hok1, sep_iff.mpr ⟨ma, mb, hua, hda, ⟨man, exp, hwf, rfl, hma⟩, hmb⟩⟩

private theorem magSlot_store_pair_val {p : BitVec 64} (man exp : BitVec 64) {v : Option Rat}
    (hwf : MagWord.Wf man exp) (hval : MagWord.val man exp = v)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagSlot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p man) i64 (p + 8#64) ∧
    (MagAt p v ⋆ R) (storeMem (storeMem m i64 p man) i64 (p + 8#64) exp) := by
  obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair man exp hwf hm
  exact ⟨hok0, hok1, hval ▸ hm'⟩

private theorem magAt_load_pair {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagAt p v ⋆ R) m) :
    ∃ man exp : BitVec 64,
      MagWord.Wf man exp ∧ MagWord.val man exp = v ∧
      loadVal m i64 p = some man ∧ loadVal m i64 (p + 8#64) = some exp ∧
      (MagSlot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨man, exp, hwf, hval, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p man ⋆ cell64 (p + 8#64) exp) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hflat : (cell64 p man ⋆ (cell64 (p + 8#64) exp ⋆ R)) m := by framecalc using h0
  have hld0 : loadVal m i64 p = some man := loadVal_cell64 hflat
  have hrot : (cell64 (p + 8#64) exp ⋆ (cell64 p man ⋆ R)) m := by framecalc using hflat
  have hld1 : loadVal m i64 (p + 8#64) = some exp := loadVal_cell64 hrot
  have hslot : (MagSlot p ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, ⟨man, exp, hm1⟩, hm2⟩
  exact ⟨man, exp, hwf, hval, hld0, hld1, hslot⟩

private theorem bv64_slt_iff {a b : BitVec 64} : BitVec.slt a b = true ↔ a.toInt < b.toInt := by
  simp [BitVec.slt]

private theorem bv64_slt_false_iff {a b : BitVec 64} :
    BitVec.slt a b = false ↔ b.toInt ≤ a.toInt := by
  simp [BitVec.slt]

private theorem bv64_sle_iff {a b : BitVec 64} : BitVec.sle a b = true ↔ a.toInt ≤ b.toInt := by
  simp [BitVec.sle]

private theorem bv64_sle_false_iff {a b : BitVec 64} :
    BitVec.sle a b = false ↔ b.toInt < a.toInt := by
  simp [BitVec.sle]

private theorem bv64_ult_iff {a b : BitVec 64} : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

private theorem bv64_ult_false_iff {a b : BitVec 64} :
    BitVec.ult a b = false ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

private theorem bv64_ule_iff {a b : BitVec 64} : BitVec.ule a b = true ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

private theorem bv64_ule_false_iff {a b : BitVec 64} :
    BitVec.ule a b = false ↔ b.toNat < a.toNat := by
  simp [BitVec.ule]

private theorem magExpBound_eq : magExpBound = 0x0400000000000000 := rfl
private theorem magLimbMin_eq : magLimbMin = 0x20000000 := rfl
private theorem magLimbTop_eq : magLimbTop = 0x40000000 := rfl
private theorem magInfMan_toNat_eq : magInfMan.toNat = 0xFFFFFFFF := rfl

private theorem wp_mag_store_ret {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p man exp : BitVec 64}
    (hok0 : storeOk m i64 p)
    (hok1 : storeOk (storeMem m i64 p man) i64 (p + 8#64))
    (hQ : Q () (storeMem (storeMem m i64 p man) i64 (p + 8#64) exp)) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var man) (Arg.var p)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8, ()) }
          fun p1 => Expr.store (t := i64) (Arg.var exp) (Arg.var p1.fst) (Expr.ret ()))) m := by
  rw [wp_store]; refine ⟨hok0, ?_⟩
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_store]; refine ⟨hok1, ?_⟩
  rw [wp_ret]; exact hQ

private theorem wp_mag_store_imm_ret {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p man exp : BitVec 64}
    (hok0 : storeOk m i64 p)
    (hok1 : storeOk (storeMem m i64 p man) i64 (p + 8#64))
    (hQ : Q () (storeMem (storeMem m i64 p man) i64 (p + 8#64) exp)) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.imm man) (Arg.var p)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8, ()) }
          fun p1 => Expr.store (t := i64) (Arg.var exp) (Arg.var p1.fst) (Expr.ret ()))) m := by
  rw [wp_store]; refine ⟨hok0, ?_⟩
  rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  rw [wp_store]; refine ⟨hok1, ?_⟩
  rw [wp_ret]; exact hQ

private theorem sdivDefined_two (a : BitVec 64) :
    sdivDefined a (BitVec.signExtend 64 (2 : BitVec 32)) = true := by
  rw [bv64_sext32_2]; unfold sdivDefined
  have hne0 : ((2#64 : BitVec 64) != 0) = true := by decide
  have hne1 : ((2#64 : BitVec 64) == BitVec.allOnes 64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_allOnes] at ht
    change 2 = 2 ^ 64 - 1 at ht; omega
  rw [hne0, hne1]
  simp only [Bool.and_false, Bool.not_false, Bool.and_true]

private theorem bv64_sext32_zero_toInt :
    (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 := bv64_sext32_0_toInt

private theorem bv64_sext32_one_toInt :
    (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 := bv64_sext32_1_toInt

private theorem val_neg_bound_toInt :
    ((0 : BitVec 64) - 288230376151711744).toInt = -magExpBound := bv64_val_neg_bound_toInt

private theorem val_bound_toInt :
    (288230376151711744 : BitVec 64).toInt = magExpBound := bv64_val_bound_toInt

private theorem val_neg_bound64_toInt :
    ((0 : BitVec 64) - 288230376151711744 - BitVec.signExtend 64 (64 : BitVec 32)).toInt =
      -magExpBound - 64 := bv64_val_neg_bound64_toInt

/-! ## 1. Constructors, Predicates, & Normalization (`mag_zero`..`mag_set_ui_lower`) -/

public section

theorem mag_zero_wp (Γ : Env) :
    ∀ xs m Q X, magZeroSpec xs m Q X → Func.wp Γ mag_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, mag_zero, mag_zero_body]
  wp_unfold
  obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair 0#64 0#64 magWord_wf_zero hm
  rw [magWord_val_zero] at hm'
  exact ⟨hok0, hok1, hQ _ hm'⟩

theorem mag_one_wp (Γ : Env) :
    ∀ xs m Q X, magOneSpec xs m Q X → Func.wp Γ mag_one.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, mag_one, mag_one_body]
  wp_unfold
  obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair (BitVec.ofNat 64 magLimbMin) 1#64
    magWord_wf_one hm
  rw [magWord_val_one] at hm'
  exact ⟨hok0, hok1, hQ _ hm'⟩

theorem mag_inf_wp (Γ : Env) :
    ∀ xs m Q X, magInfSpec xs m Q X → Func.wp Γ mag_inf.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, mag_inf, mag_inf_body]
  wp_unfold
  obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair magInfMan 0#64 magWord_wf_inf hm
  rw [magWord_val_inf] at hm'
  exact ⟨hok0, hok1, hQ _ hm'⟩

theorem mag_is_zero_wp (Γ : Env) :
    ∀ xs m Q X, magIsZeroSpec xs m Q X → Func.wp Γ mag_is_zero.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  obtain ⟨man, exp, hwf, hval, hld0, _, _⟩ := magAt_load_pair hm
  have hiff := magWord_val_is_zero_iff hwf
  dsimp only [Func.wp, mag_is_zero, mag_is_zero_body]
  refine wp_join_group (fun st m' => m = m' ∧ st.1 = if v = some 0 then 1#64 else 0#64) ?_ ?_
  · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
    dsimp only [Blocks.get_here] at hr ⊢; wp_unfold; rwa [hr]
  · intro J hJ
    refine ⟨man, hld0, ?_⟩
    wp_unfold
    refine ⟨fun hz => ?_, fun hnz => ?_⟩
    · have hv : v = some 0 := hval ▸ hiff.mpr hz
      exact hJ _ m ⟨rfl, by simp [hv]⟩
    · have hv : v ≠ some 0 := fun h => hnz (hiff.mp (hval.trans h))
      exact hJ _ m ⟨rfl, by simp [hv]⟩

theorem mag_is_inf_wp (Γ : Env) :
    ∀ xs m Q X, magIsInfSpec xs m Q X → Func.wp Γ mag_is_inf.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  obtain ⟨man, exp, hwf, hval, hld0, _, _⟩ := magAt_load_pair hm
  have hiff := magWord_val_is_inf_iff hwf
  dsimp only [Func.wp, mag_is_inf, mag_is_inf_body]
  refine wp_join_group (fun st m' => m = m' ∧ st.1 = if v = none then 1#64 else 0#64) ?_ ?_
  · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
    dsimp only [Blocks.get_here] at hr ⊢; wp_unfold; rwa [hr]
  · intro J hJ
    refine ⟨man, hld0, ?_⟩
    wp_unfold
    refine ⟨fun hi => ?_, fun hni => ?_⟩
    · have hv : v = none := hval ▸ hiff.mpr hi
      exact hJ _ m ⟨rfl, by simp [hv]⟩
    · have hv : v ≠ none := fun h => hni (hiff.mp (hval.trans h))
      exact hJ _ m ⟨rfl, by simp [hv]⟩

theorem mag_is_finite_wp (Γ : Env) :
    ∀ xs m Q X, magIsFiniteSpec xs m Q X → Func.wp Γ mag_is_finite.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  obtain ⟨man, exp, hwf, hval, hld0, _, _⟩ := magAt_load_pair hm
  have hiff := magWord_val_is_inf_iff hwf
  dsimp only [Func.wp, mag_is_finite, mag_is_finite_body]
  refine wp_join_group (fun st m' => m = m' ∧ st.1 = if v ≠ none then 1#64 else 0#64) ?_ ?_
  · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
    dsimp only [Blocks.get_here] at hr ⊢; wp_unfold; rwa [hr]
  · intro J hJ
    refine ⟨man, hld0, ?_⟩
    wp_unfold
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hv : v ≠ none := fun h => hne (hiff.mp (hval.trans h))
      exact hJ _ m ⟨rfl, by simp [hv]⟩
    · have hv : v = none := hval ▸ hiff.mpr heq
      exact hJ _ m ⟨rfl, by simp [hv]⟩

theorem mag_set_wp (Γ : Env) :
    ∀ xs m Q X, magSetSpec xs m Q X → Func.wp Γ mag_set.body xs m Q X := by
  rintro ⟨res, x, ⟨⟩⟩ m Q X ⟨xm, xe, R, hld0, hld1, hwf, hm, hQ⟩
  dsimp only [Func.wp, mag_set, mag_set_body]
  refine ⟨xm, hld0, ?_⟩
  wp_unfold
  refine ⟨xe, hld1, ?_⟩
  obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair xm xe hwf hm
  exact ⟨hok0, hok1, hQ _ hm'⟩

theorem mag_norm_u64_up_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec) :
    ∀ xs m Q X, magNormU64UpSpec xs m Q X → Func.wp Γ mag_norm_u64_up.body xs m Q X := by
  rintro ⟨res, x, esh, ⟨⟩⟩ m Q X ⟨R, heshLo, heshHi, hm, hQ⟩
  dsimp only [Func.wp, mag_norm_u64_up, mag_norm_u64_up_body]
  wp_unfold
  refine ⟨fun hx0 => ?_, fun hxnz => ?_⟩
  · subst hx0
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hZero (res, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold
    refine hQ (some 0) m' ?_ (fun _ => rfl) hm'
    show dyadicVal ((0#64 : BitVec 64).toNat : Int) esh.toInt ≤ 0
    rw [show ((0#64 : BitVec 64).toNat : Int) = 0 by decide, dyadicVal_zero_mant]
    exact Rat.le_refl
  · have hcb := bv64_clz_bits_bounds hxnz
    let bits : Nat := 64 - x.clz.toNat
    have hbitsB : ((64 : BitVec 64) - x.clz).toNat = bits := hcb.2.2.2.2
    have hbitsI : ((64 : BitVec 64) - x.clz).toInt = (bits : Int) :=
      (bv64_toInt_eq_toNat_of_lt (by omega)).trans (by rw [hbitsB])
    have he0I : (esh + ((64 : BitVec 64) - x.clz)).toInt = esh.toInt + (bits : Int) := by
      rw [bv64_toInt_add_small (by omega) (by omega), hbitsI]
    let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun st m' =>
      m = m' ∧ magLimbMin ≤ st.2.1.toNat ∧ st.2.1.toNat < magLimbTop ∧
      esh.toInt + (bits : Int) ≤ st.1.toInt ∧ st.1.toInt ≤ esh.toInt + (bits : Int) + 1 ∧
      dyadicVal (x.toNat : Int) esh.toInt ≤ dyadicVal (st.2.1.toNat : Int) (st.1.toInt - 30)
    refine wp_join_group Inv ?_ ?_
    · rintro _ ⟨ev, mv, ⟨⟩⟩ m' ⟨rfl, hmLo, hmHi, heLo, heHi, hle⟩
      dsimp only [Blocks.get_here] at hmLo hmHi heLo heHi hle ⊢
      wp_unfold
      refine ⟨fun hgt => ?_, fun hleMax => ?_⟩
      · apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hInf (res, ()) m _ X ⟨R, hm, fun m1 hm1 => ?_⟩
        dsimp only; wp_unfold
        exact hQ none m1 (magLe_none _) (fun h => absurd h hxnz) hm1
      · refine ⟨fun hlt => ?_, fun hgeMin => ?_⟩
        · have hltI : ev.toInt < -magExpBound := by
            have := bv64_slt_iff.mp hlt; rwa [val_neg_bound_toInt] at this
          obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair (536870912 : BitVec 64)
            ((0 : BitVec 64) - 288230376151711744) magLimbMin_wf_underflow hm
          refine ⟨hok0, hok1, hQ _ _ ?_ (fun h => absurd h hxnz) hm'⟩
          rw [magLimbMin_val_underflow]
          exact magNormUp_underflow_le hcb.2.2.2.1 heLo hltI
        · have heMax : ev.toInt ≤ magExpBound := by
            have := bv64_slt_false_iff.mp hleMax; rwa [val_bound_toInt] at this
          have heMin : -magExpBound ≤ ev.toInt := by
            have := bv64_slt_false_iff.mp hgeMin; rwa [val_neg_bound_toInt] at this
          obtain ⟨hwf, hval⟩ := magWord_wf_val_of_norm hmLo hmHi heMin heMax
          obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair mv ev hwf hm
          refine ⟨hok0, hok1, hQ _ _ ?_ (fun h => absurd h hxnz) hm'⟩
          rw [hval]; exact hle
    · intro J hJ; wp_unfold
      refine ⟨fun hle30 => ?_, fun hgt30 => ?_⟩
      · have hb30 : bits ≤ 30 := by
          have := bv64_ule_iff.mp hle30; rwa [hbitsB] at this
        have hsh : ((30 : BitVec 64) - (64 - x.clz)).toNat = 30 - bits := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; rw [hbitsB]; exact hb30), hbitsB]; rfl
        have hpow : 2 ^ bits * 2 ^ (30 - bits) = magLimbTop := by
          rw [← Nat.pow_add, show bits + (30 - bits) = 30 by omega]; decide
        have hpowLo : 2 ^ (bits - 1) * 2 ^ (30 - bits) = magLimbMin := by
          rw [← Nat.pow_add, show bits - 1 + (30 - bits) = 29 by omega]; decide
        have hfit : x.toNat * 2 ^ (30 - bits) < 2 ^ 64 := by
          have : x.toNat * 2 ^ (30 - bits) < magLimbTop := by
            rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcb.2.2.2.1 (Nat.two_pow_pos _)
          unfold magLimbTop at this; omega
        have hmEq : (x <<< (((30 : BitVec 64) - (64 - x.clz)).toNat % 64)).toNat =
            x.toNat * 2 ^ (30 - bits) := by
          rw [hsh, Nat.mod_eq_of_lt (by omega)]; exact bv64_shl_toNat_eq hfit
        refine hJ _ m ⟨rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega, ?_⟩
        · dsimp only; rw [hmEq, ← hpowLo]; exact Nat.mul_le_mul_right _ hcb.2.2.1
        · dsimp only; rw [hmEq, ← hpow]
          exact Nat.mul_lt_mul_of_pos_right hcb.2.2.2.1 (Nat.two_pow_pos _)
        · dsimp only; rw [hmEq, he0I]
          have hshEq := dyadicVal_shift_left x.toNat (30 - bits) esh.toInt
          rw [show esh.toInt + (bits : Int) - 30 = esh.toInt - ((30 - bits : Nat) : Int) by omega,
            hshEq]
          exact Rat.le_refl
      · have hbGt : 30 < bits := by
          have := bv64_ule_false_iff.mp hgt30; rwa [hbitsB] at this
        let sh : Nat := bits - 30
        have hshB : ((64 : BitVec 64) - x.clz - 30).toNat = sh := by
          rw [BitVec.toNat_sub_of_le
            (by rw [BitVec.le_def]; change 30 ≤ ((64 : BitVec 64) - x.clz).toNat; omega), hbitsB]
          rfl
        have hm0Eq : (x >>> (((64 : BitVec 64) - x.clz - 30).toNat % 64)).toNat =
            x.toNat / 2 ^ sh := by
          rw [hshB, Nat.mod_eq_of_lt (by omega)]; exact bv64_shr_toNat_eq x sh
        have hpowLo : magLimbMin * 2 ^ sh = 2 ^ (bits - 1) := by
          rw [show magLimbMin = 2 ^ 29 by decide, ← Nat.pow_add]; congr 1; omega
        have hpowHi : magLimbTop * 2 ^ sh = 2 ^ bits := by
          rw [show magLimbTop = 2 ^ 30 by decide, ← Nat.pow_add]; congr 1; omega
        have hm0Lo : magLimbMin ≤ x.toNat / 2 ^ sh := by
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos sh), hpowLo]; exact hcb.2.2.1
        have hm0Hi : x.toNat / 2 ^ sh < magLimbTop := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh), hpowHi]; exact hcb.2.2.2.1
        have hremEq :
            (x &&& (((1 : BitVec 64) <<< (((64 : BitVec 64) - x.clz - 30).toNat % 64)) - 1)).toNat =
            x.toNat % 2 ^ sh :=
          (bv64_and_mask_toNat (x := x) (sh := (64 : BitVec 64) - x.clz - 30) (by omega)).trans
            (by rw [hshB])
        refine wp_join_group Inv ?_ ?_
        · rintro _ st m' hInv; dsimp only [Blocks.get_here]; wp_unfold; exact hJ st m' hInv
        · intro J1 hJ1; wp_unfold
          refine ⟨fun hremNz => ?_, fun hrem0 => ?_⟩
          · have hmodNz : x.toNat % 2 ^ sh ≠ 0 := by
              intro h0; exact hremNz (BitVec.eq_of_toNat_eq (by rw [hremEq, h0]; rfl))
            have hm1Eq : ((x >>> (((64 : BitVec 64) - x.clz - 30).toNat % 64)) + 1).toNat =
                x.toNat / 2 ^ sh + 1 := by
              rw [BitVec.toNat_add, hm0Eq, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by unfold magLimbTop at hm0Hi; omega)]
            have hceil : x.toNat ≤ (x.toNat / 2 ^ sh + 1) * 2 ^ sh := by
              have := nat_div_pow2_ceil_ge x.toNat sh; simpa [hmodNz] using this
            have hle1 : dyadicVal (x.toNat : Int) esh.toInt ≤
                dyadicVal ((x.toNat / 2 ^ sh + 1 : Nat) : Int) (esh.toInt + (bits : Int) - 30) := by
              have h1 := dyadicVal_mono_mant (Int.ofNat_le.mpr hceil) esh.toInt
              have h2 := dyadicVal_shift_left (x.toNat / 2 ^ sh + 1) sh
                (esh.toInt + (bits : Int) - 30)
              rw [show esh.toInt + (bits : Int) - 30 - (sh : Int) = esh.toInt by omega] at h2
              exact h2 ▸ h1
            refine wp_join_group Inv ?_ ?_
            · rintro _ st m' hInv; dsimp only [Blocks.get_here]; wp_unfold; exact hJ1 st m' hInv
            · intro J2 hJ2; wp_unfold
              refine ⟨fun hgeTop => ?_, fun hltTop => ?_⟩
              · have hmEqTop : x.toNat / 2 ^ sh + 1 = magLimbTop := by
                  have hge : magLimbTop ≤ x.toNat / 2 ^ sh + 1 := by
                    have := bv64_ule_iff.mp hgeTop; rw [hm1Eq] at this; exact this
                  omega
                have he1I :
                    (esh + ((64 : BitVec 64) - x.clz) +
                      BitVec.signExtend 64 (1 : BitVec 32)).toInt =
                    esh.toInt + (bits : Int) + 1 := by
                  have hs1 : (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 := by decide
                  rw [bv64_toInt_add_small (by omega) (by omega), he0I, hs1]
                refine hJ2 _ m ⟨rfl, by dsimp only; decide, by dsimp only; decide,
                  by dsimp only; omega, by dsimp only; omega, ?_⟩
                dsimp only; rw [he1I]
                have hmn : (536870912 : BitVec 64).toNat = magLimbMin := by decide
                rw [hmn]
                have hshift : dyadicVal (magLimbTop : Int) (esh.toInt + (bits : Int) - 30) =
                    dyadicVal (magLimbMin : Int) (esh.toInt + (bits : Int) + 1 - 30) := by
                  have ht : (magLimbTop : Int) = ((magLimbMin * 2 ^ 1 : Nat) : Int) := by decide
                  rw [ht, show esh.toInt + (bits : Int) - 30 =
                    (esh.toInt + (bits : Int) + 1 - 30) - (1 : Nat) by omega]
                  exact dyadicVal_shift_left magLimbMin 1 _
                rw [hmEqTop] at hle1; exact hshift ▸ hle1
              · have hmLtTop : x.toNat / 2 ^ sh + 1 < magLimbTop := by
                  have := bv64_ule_false_iff.mp hltTop; rwa [hm1Eq] at this
                refine hJ2 _ m ⟨rfl, by dsimp only; omega, by dsimp only; omega,
                  by dsimp only; omega, by dsimp only; omega, ?_⟩
                dsimp only; rwa [hm1Eq, he0I]
          · have hmod0 : x.toNat % 2 ^ sh = 0 := by
              have h0 := congrArg BitVec.toNat hrem0
              rw [hremEq] at h0; exact h0
            refine hJ1 _ m ⟨rfl, by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega, ?_⟩
            dsimp only; rw [hm0Eq, he0I]
            have hceil := nat_div_pow2_ceil_ge x.toNat sh
            simp only [hmod0, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero] at hceil
            have h1 : dyadicVal (x.toNat : Int) esh.toInt ≤
                dyadicVal (((x.toNat / 2 ^ sh) * 2 ^ sh : Nat) : Int) esh.toInt :=
              dyadicVal_mono_mant (Int.ofNat_le.mpr hceil) esh.toInt
            have h2 : dyadicVal (((x.toNat / 2 ^ sh) * 2 ^ sh : Nat) : Int) esh.toInt =
                dyadicVal ((x.toNat / 2 ^ sh : Nat) : Int) (esh.toInt + (bits : Int) - 30) := by
              have hs := dyadicVal_shift_left (x.toNat / 2 ^ sh) sh
                (esh.toInt + (bits : Int) - 30)
              simpa [show esh.toInt + (bits : Int) - 30 - (sh : Int) = esh.toInt by omega] using hs
            exact h2 ▸ h1

theorem mag_norm_u64_down_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec) :
    ∀ xs m Q X, magNormU64DownSpec xs m Q X → Func.wp Γ mag_norm_u64_down.body xs m Q X := by
  rintro ⟨res, x, esh, ⟨⟩⟩ m Q X ⟨R, heshLo, heshHi, hm, hQ⟩
  dsimp only [Func.wp, mag_norm_u64_down, mag_norm_u64_down_body]
  wp_unfold
  refine ⟨fun hx0 => ?_, fun hxnz => ?_⟩
  · subst hx0
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hZero (res, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold
    refine hQ (some 0) m' ?_ hm'
    show 0 ≤ dyadicVal ((0#64 : BitVec 64).toNat : Int) esh.toInt
    rw [show ((0#64 : BitVec 64).toNat : Int) = 0 by decide, dyadicVal_zero_mant]
    exact Rat.le_refl
  · have hcb := bv64_clz_bits_bounds hxnz
    let bits : Nat := 64 - x.clz.toNat
    have hbitsB : ((64 : BitVec 64) - x.clz).toNat = bits := hcb.2.2.2.2
    have hbitsI : ((64 : BitVec 64) - x.clz).toInt = (bits : Int) :=
      (bv64_toInt_eq_toNat_of_lt (by omega)).trans (by rw [hbitsB])
    have he0I : (esh + ((64 : BitVec 64) - x.clz)).toInt = esh.toInt + (bits : Int) := by
      rw [bv64_toInt_add_small (by omega) (by omega), hbitsI]
    refine wp_join_group (fun st m' =>
      m = m' ∧ magLimbMin ≤ st.1.toNat ∧ st.1.toNat < magLimbTop ∧
      dyadicVal (st.1.toNat : Int) (esh.toInt + (bits : Int) - 30) ≤
        dyadicVal (x.toNat : Int) esh.toInt) ?_ ?_
    · rintro _ ⟨mv, ⟨⟩⟩ m' ⟨rfl, hmLo, hmHi, hle⟩
      dsimp only [Blocks.get_here] at hmLo hmHi hle ⊢
      wp_unfold
      refine ⟨fun hlt => ?_, fun hgeMin => ?_⟩
      · apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hZero (res, ()) m _ X ⟨R, hm, fun m1 hm1 => ?_⟩
        dsimp only; wp_unfold
        exact hQ (some 0) m1 (dyadicVal_nonneg (by omega) _) hm1
      · refine ⟨fun hgt => ?_, fun hleMax => ?_⟩
        · have hgtI : magExpBound < esh.toInt + (bits : Int) := by
            have := bv64_slt_iff.mp hgt; rwa [val_bound_toInt, he0I] at this
          obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair (1073741823 : BitVec 64)
            (288230376151711744 : BitVec 64) magLimbMax_wf_overflow hm
          refine ⟨hok0, hok1, hQ _ _ ?_ hm'⟩
          rw [magLimbMax_val_overflow]
          exact magNormDown_overflow_le hcb.2.2.1 hcb.1 hgtI
        · have heMax : (esh + ((64 : BitVec 64) - x.clz)).toInt ≤ magExpBound := by
            have := bv64_slt_false_iff.mp hleMax; rwa [val_bound_toInt] at this
          have heMin : -magExpBound ≤ (esh + ((64 : BitVec 64) - x.clz)).toInt := by
            have := bv64_slt_false_iff.mp hgeMin; rwa [val_neg_bound_toInt] at this
          obtain ⟨hwf, hval⟩ := magWord_wf_val_of_norm hmLo hmHi heMin heMax
          obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair mv (esh + ((64 : BitVec 64) - x.clz))
            hwf hm
          refine ⟨hok0, hok1, hQ _ _ ?_ hm'⟩
          rw [hval, he0I]; exact hle
    · intro J hJ; wp_unfold
      refine ⟨fun hle30 => ?_, fun hgt30 => ?_⟩
      · have hb30 : bits ≤ 30 := by
          have := bv64_ule_iff.mp hle30; rwa [hbitsB] at this
        have hsh : ((30 : BitVec 64) - (64 - x.clz)).toNat = 30 - bits := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; rw [hbitsB]; exact hb30), hbitsB]; rfl
        have hpow : 2 ^ bits * 2 ^ (30 - bits) = magLimbTop := by
          rw [← Nat.pow_add, show bits + (30 - bits) = 30 by omega]; decide
        have hpowLo : 2 ^ (bits - 1) * 2 ^ (30 - bits) = magLimbMin := by
          rw [← Nat.pow_add, show bits - 1 + (30 - bits) = 29 by omega]; decide
        have hfit : x.toNat * 2 ^ (30 - bits) < 2 ^ 64 := by
          have : x.toNat * 2 ^ (30 - bits) < magLimbTop := by
            rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hcb.2.2.2.1 (Nat.two_pow_pos _)
          unfold magLimbTop at this; omega
        have hmEq : (x <<< (((30 : BitVec 64) - (64 - x.clz)).toNat % 64)).toNat =
            x.toNat * 2 ^ (30 - bits) := by
          rw [hsh, Nat.mod_eq_of_lt (by omega)]; exact bv64_shl_toNat_eq hfit
        refine hJ _ m ⟨rfl, ?_, ?_, ?_⟩
        · dsimp only; rw [hmEq, ← hpowLo]; exact Nat.mul_le_mul_right _ hcb.2.2.1
        · dsimp only; rw [hmEq, ← hpow]
          exact Nat.mul_lt_mul_of_pos_right hcb.2.2.2.1 (Nat.two_pow_pos _)
        · dsimp only; rw [hmEq]
          have hshEq := dyadicVal_shift_left x.toNat (30 - bits) esh.toInt
          rw [show esh.toInt + (bits : Int) - 30 = esh.toInt - ((30 - bits : Nat) : Int) by omega,
            hshEq]
          exact Rat.le_refl
      · have hbGt : 30 < bits := by
          have := bv64_ule_false_iff.mp hgt30; rwa [hbitsB] at this
        let sh : Nat := bits - 30
        have hshB : ((64 : BitVec 64) - x.clz - 30).toNat = sh := by
          rw [BitVec.toNat_sub_of_le
            (by rw [BitVec.le_def]; change 30 ≤ ((64 : BitVec 64) - x.clz).toNat; omega), hbitsB]
          rfl
        have hm0Eq : (x >>> (((64 : BitVec 64) - x.clz - 30).toNat % 64)).toNat =
            x.toNat / 2 ^ sh := by
          rw [hshB, Nat.mod_eq_of_lt (by omega)]; exact bv64_shr_toNat_eq x sh
        have hpowLo : magLimbMin * 2 ^ sh = 2 ^ (bits - 1) := by
          rw [show magLimbMin = 2 ^ 29 by decide, ← Nat.pow_add]; congr 1; omega
        have hpowHi : magLimbTop * 2 ^ sh = 2 ^ bits := by
          rw [show magLimbTop = 2 ^ 30 by decide, ← Nat.pow_add]; congr 1; omega
        have hm0Lo : magLimbMin ≤ x.toNat / 2 ^ sh := by
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos sh), hpowLo]; exact hcb.2.2.1
        have hm0Hi : x.toNat / 2 ^ sh < magLimbTop := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh), hpowHi]; exact hcb.2.2.2.1
        refine hJ _ m ⟨rfl, by dsimp only; omega, by dsimp only; omega, ?_⟩
        dsimp only; rw [hm0Eq]
        have hfl := nat_div_pow2_floor_le x.toNat sh
        have h1 : dyadicVal (((x.toNat / 2 ^ sh) * 2 ^ sh : Nat) : Int) esh.toInt ≤
            dyadicVal (x.toNat : Int) esh.toInt :=
          dyadicVal_mono_mant (Int.ofNat_le.mpr hfl) esh.toInt
        have h2 := dyadicVal_shift_left (x.toNat / 2 ^ sh) sh (esh.toInt + (bits : Int) - 30)
        rw [show esh.toInt + (bits : Int) - 30 - (sh : Int) = esh.toInt by omega] at h2
        exact h2 ▸ h1

theorem mag_set_ui_wp (Γ : Env)
    (hNorm : Γ.Has "mag_norm_u64_up" magNormU64UpSpec) :
    ∀ xs m Q X, magSetUiSpec xs m Q X → Func.wp Γ mag_set_ui.body xs m Q X := by
  rintro ⟨res, x, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, mag_set_ui, mag_set_ui_body]
  wp_unfold
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hNorm (res, x, BitVec.signExtend 64 0#32, ()) m _ X
    ⟨R, by decide, by decide, hm, fun v m' hle hz hm' => ?_⟩
  dsimp only; wp_unfold
  rw [show (BitVec.signExtend 64 0#32).toInt = 0 by decide,
    dyadicVal_zero_exp, Rat.intCast_natCast] at hle
  exact hQ v m' hle hz hm'

theorem mag_set_ui_2exp_si_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hNorm : Γ.Has "mag_norm_u64_up" magNormU64UpSpec) :
    ∀ xs m Q X, magSetUi2ExpSiSpec xs m Q X → Func.wp Γ mag_set_ui_2exp_si.body xs m Q X := by
  rintro ⟨res, x, e, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, mag_set_ui_2exp_si, mag_set_ui_2exp_si_body]
  wp_unfold
  refine ⟨fun hx0 => ?_, fun hxnz => ?_⟩
  · subst hx0
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hZero (res, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold
    refine hQ (some 0) m' ?_ (fun _ => rfl) hm'
    show dyadicVal ((0#64 : BitVec 64).toNat : Int) e.toInt ≤ 0
    rw [show ((0#64 : BitVec 64).toNat : Int) = 0 by decide, dyadicVal_zero_mant]
    exact Rat.le_refl
  · refine ⟨fun hgt => ?_, fun hleMax => ?_⟩
    · apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hInf (res, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold
      exact hQ none m' (magLe_none _) (fun h => absurd h hxnz) hm'
    · refine ⟨fun hlt => ?_, fun hgeMin => ?_⟩
      · have hltI : e.toInt < -magExpBound - 64 := by
          have := bv64_slt_iff.mp hlt; rwa [val_neg_bound64_toInt] at this
        obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair (536870912 : BitVec 64)
          ((0 : BitVec 64) - 288230376151711744) magLimbMin_wf_underflow hm
        refine ⟨hok0, hok1, hQ _ _ ?_ (fun h => absurd h hxnz) hm'⟩
        rw [magLimbMin_val_underflow]
        exact magSetUi2Exp_underflow_le x.isLt hltI
      · have heMax : e.toInt ≤ magExpBound := by
          have := bv64_slt_false_iff.mp hleMax; rwa [val_bound_toInt] at this
        have heMin : -magExpBound - 64 ≤ e.toInt := by
          have := bv64_slt_false_iff.mp hgeMin; rwa [val_neg_bound64_toInt] at this
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hNorm (res, x, e, ()) m _ X
          ⟨R, by have := magExpBound_eq; omega, by have := magExpBound_eq; omega, hm,
            fun v m' hle hz hm' => ?_⟩
        dsimp only; wp_unfold
        exact hQ v m' hle hz hm'

theorem mag_set_ui_lower_wp (Γ : Env)
    (hNorm : Γ.Has "mag_norm_u64_down" magNormU64DownSpec) :
    ∀ xs m Q X, magSetUiLowerSpec xs m Q X → Func.wp Γ mag_set_ui_lower.body xs m Q X := by
  rintro ⟨res, x, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, mag_set_ui_lower, mag_set_ui_lower_body]
  wp_unfold
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hNorm (res, x, BitVec.signExtend 64 0#32, ()) m _ X
    ⟨R, by decide, by decide, hm, fun v m' hle hm' => ?_⟩
  dsimp only; wp_unfold
  rw [show (BitVec.signExtend 64 0#32).toInt = 0 by decide,
    dyadicVal_zero_exp, Rat.intCast_natCast] at hle
  exact hQ v m' hle hm'

end

/-! ## 2. Ordering, Scaling, Addition, Subtraction, Multiplication, & Division (`13` Fns) -/

private theorem magWord_norm_of_ne {man exp : BitVec 64} (hwf : MagWord.Wf man exp)
    (hni : man ≠ magInfMan) (hnz : man ≠ 0#64) :
    magLimbMin ≤ man.toNat ∧ man.toNat < magLimbTop ∧
    -magExpBound ≤ exp.toInt ∧ exp.toInt ≤ magExpBound ∧
    MagWord.val man exp = some (dyadicVal (man.toNat : Int) (exp.toInt - 30)) := by
  rcases hwf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd rfl hnz
  · exact absurd rfl hni
  · exact ⟨h1, h2, h3, h4, by unfold MagWord.val; simp [hni, hnz]⟩

private theorem magWord_val_of_inf {man : BitVec 64} (exp : BitVec 64) (h : man = magInfMan) :
    MagWord.val man exp = none := by
  unfold MagWord.val; simp [h]

private theorem magWord_val_of_zero {man : BitVec 64} (exp : BitVec 64) (h : man = 0#64) :
    MagWord.val man exp = some 0 := by
  unfold MagWord.val
  have hne : (0#64 : BitVec 64) ≠ magInfMan := by decide
  simp [h, hne]

private theorem magCmpVal_toInt_ofInt (a b : Option Rat) :
    (BitVec.ofInt 64 (magCmpVal a b)).toInt = magCmpVal a b := by
  have hb : -1 ≤ magCmpVal a b ∧ magCmpVal a b ≤ 1 := by
    cases a <;> cases b <;> simp [magCmpVal]
    · split
      · omega
      · split <;> omega
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem mag_add_comm_opt (a b : Option Rat) : magAddOpt a b = magAddOpt b a := by
  cases a <;> cases b <;> simp [magAddOpt]
  exact Rat.add_comm ..

private theorem rat_not_lt_zero_of_pos {q : Rat} (h : 0 < q) : ¬ q < 0 := by grind

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by grind

private theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by grind

public section

private theorem bv64_sext32_ofInt_eq (z : Int) (h1 : -1 ≤ z) (h2 : z ≤ 1) :
    BitVec.signExtend 64 (BitVec.ofInt 32 z) = BitVec.ofInt 64 z := by
  have hc : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hc with rfl | rfl | rfl <;> decide

private theorem magCmpVal_bounds (a b : Option Rat) :
    -1 ≤ magCmpVal a b ∧ magCmpVal a b ≤ 1 := by
  cases a <;> cases b <;> simp [magCmpVal]
  · split
    · omega
    · split <;> omega

theorem mag_cmp_wp (Γ : Env) :
    ∀ xs m Q X, magCmpSpec xs m Q X → Func.wp Γ mag_cmp.body xs m Q X := by
  rintro ⟨x, y, ⟨⟩⟩ m Q X ⟨xm, xe, ym, ye, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hQ⟩
  have hcb := magCmpVal_bounds (MagWord.val xm xe) (MagWord.val ym ye)
  have hsext := bv64_sext32_ofInt_eq (magCmpVal (MagWord.val xm xe) (MagWord.val ym ye)) hcb.1 hcb.2
  dsimp only [Func.wp, mag_cmp, mag_cmp_body]
  refine ⟨xm, hldx0, ?_⟩
  refine ⟨ym, hldy0, ?_⟩
  wp_unfold
  refine ⟨fun hxInf => ?_, fun hxNInf => ?_⟩
  · have hvx := magWord_val_of_inf xe hxInf
    refine wp_join_group (fun st m' =>
      m = m' ∧ st.1 = BitVec.ofInt 32 (magCmpVal (MagWord.val xm xe) (MagWord.val ym ye))) ?_ ?_
    · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
      dsimp only [Blocks.get_here] at hr ⊢; wp_unfold; rw [hr, hsext]; exact hQ
    · intro J hJ; wp_unfold
      refine ⟨fun hyInf => ?_, fun hyNInf => ?_⟩
      · have hvy := magWord_val_of_inf ye hyInf
        exact hJ _ m ⟨rfl, by rw [hvx, hvy]; decide⟩
      · have hvy : MagWord.val ym ye ≠ none := fun h => hyNInf ((magWord_val_is_inf_iff hwfy).mp h)
        cases hvyE : MagWord.val ym ye with
        | none => exact absurd hvyE hvy
        | some qy => exact hJ _ m ⟨rfl, by rw [hvx, hvyE]; simp [magCmpVal]⟩
  · have hvxN : MagWord.val xm xe ≠ none := fun h => hxNInf ((magWord_val_is_inf_iff hwfx).mp h)
    refine ⟨fun hyInf => ?_, fun hyNInf => ?_⟩
    · have hvy := magWord_val_of_inf ye hyInf
      cases hvxE : MagWord.val xm xe with
      | none => exact absurd hvxE hvxN
      | some qx => rw [hvxE, hvy] at hQ; exact hQ
    · refine ⟨fun hx0 => ?_, fun hxNz => ?_⟩
      · have hvx := magWord_val_of_zero xe hx0
        refine wp_join_group (fun st m' =>
          m = m' ∧ st.1 = BitVec.ofInt 32 (magCmpVal (MagWord.val xm xe) (MagWord.val ym ye))) ?_ ?_
        · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
          dsimp only [Blocks.get_here] at hr ⊢; wp_unfold; rw [hr, hsext]; exact hQ
        · intro J hJ; wp_unfold
          refine ⟨fun hy0 => ?_, fun hyNz => ?_⟩
          · have hvy := magWord_val_of_zero ye hy0
            exact hJ _ m ⟨rfl, by rw [hvx, hvy]; decide⟩
          · obtain ⟨hyl, hyh, _, _, hvy⟩ := magWord_norm_of_ne hwfy hyNInf hyNz
            have hpos := magVal_pos_of_norm (exp := ye) hyl hyh
            exact hJ _ m ⟨rfl, by rw [hvx, hvy]; simp [magCmpVal, hpos]⟩
      · obtain ⟨hxl, hxh, _, _, hvx⟩ := magWord_norm_of_ne hwfx hxNInf hxNz
        refine ⟨fun hy0 => ?_, fun hyNz => ?_⟩
        · have hvy := magWord_val_of_zero ye hy0
          have hpos := magVal_pos_of_norm (exp := xe) hxl hxh
          have hnlt : ¬ dyadicVal (xm.toNat : Int) (xe.toInt - 30) < 0 :=
            rat_not_lt_zero_of_pos hpos
          rw [hvx, hvy] at hQ; simp only [magCmpVal, hnlt, hpos, ↓reduceIte] at hQ; exact hQ
        · obtain ⟨hyl, hyh, _, _, hvy⟩ := magWord_norm_of_ne hwfy hyNInf hyNz
          have hcmp := magCmpVal_fin_eq (xe := xe.toInt) (ye := ye.toInt) hxl hxh hyl hyh
          refine ⟨xe, hldx1, ?_⟩
          refine ⟨ye, hldy1, ?_⟩
          refine ⟨fun hltE => ?_, fun hgeE => ?_⟩
          · have h1 := bv64_slt_iff.mp hltE
            rw [hvx, hvy, hcmp] at hQ; simp only [h1, ↓reduceIte] at hQ; exact hQ
          · have h1 := bv64_slt_false_iff.mp hgeE
            refine ⟨xe, hldx1, ?_⟩
            refine ⟨ye, hldy1, ?_⟩
            refine ⟨fun hgtE => ?_, fun hleE => ?_⟩
            · have h2 := bv64_slt_iff.mp hgtE
              have hn1 : ¬ xe.toInt < ye.toInt := by omega
              rw [hvx, hvy, hcmp] at hQ; simp only [hn1, h2, ↓reduceIte] at hQ; exact hQ
            · have h2 := bv64_slt_false_iff.mp hleE
              have hn1 : ¬ xe.toInt < ye.toInt := by omega
              have hn2 : ¬ ye.toInt < xe.toInt := by omega
              refine ⟨fun hltM => ?_, fun hgeM => ?_⟩
              · have h3 := bv64_ult_iff.mp hltM
                rw [hvx, hvy, hcmp] at hQ; simp only [hn1, hn2, h3, ↓reduceIte] at hQ; exact hQ
              · have h3 := bv64_ult_false_iff.mp hgeM
                have hn3 : ¬ xm.toNat < ym.toNat := by omega
                refine ⟨fun hgtM => ?_, fun hleM => ?_⟩
                · have h4 := bv64_ult_iff.mp hgtM
                  rw [hvx, hvy, hcmp] at hQ; simp only [hn1, hn2, hn3, h4, ↓reduceIte] at hQ
                  exact hQ
                · have h4 := bv64_ult_false_iff.mp hleM
                  have hn4 : ¬ ym.toNat < xm.toNat := by omega
                  rw [hvx, hvy, hcmp] at hQ; simp only [hn1, hn2, hn3, hn4, ↓reduceIte] at hQ
                  exact hQ

theorem mag_max_wp (Γ : Env)
    (hCmp : Γ.Has "mag_cmp" magCmpSpec)
    (hSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, magMaxSpec xs m Q X → Func.wp Γ mag_max.body xs m Q X := by
  rintro ⟨z, x, y, ⟨⟩⟩ m Q X ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_max, mag_max_body]
  refine wp_join_group (fun _ m' => Q () m') ?_ ?_
  · rintro _ ⟨⟩ m' hq; dsimp only [Blocks.get_here]; wp_unfold; exact hq
  · intro J hJ
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hCmp (x, y, ()) m _ X ⟨xm, xe, ym, ye, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, ?_⟩
    dsimp only; wp_unfold
    have hcI := magCmpVal_toInt_ofInt (MagWord.val xm xe) (MagWord.val ym ye)
    refine ⟨fun hge => ?_, fun hlt => ?_⟩
    · have hle : magLe (MagWord.val ym ye) (MagWord.val xm xe) := by
        have h1 := bv64_sle_iff.mp hge
        rw [hcI, show (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 by decide] at h1
        exact (magCmpVal_nonneg_iff _ _).mp h1
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hSet (z, x, ()) m _ X ⟨xm, xe, R, hldx0, hldx1, hwfx, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold
      exact hJ () m' (hQ _ m' (magLe_refl _) hle (Or.inl rfl) hm')
    · have hle : magLe (MagWord.val xm xe) (MagWord.val ym ye) := by
        have h1 := bv64_sle_false_iff.mp hlt
        rw [hcI, show (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 by decide] at h1
        exact (magCmpVal_nonpos_iff _ _).mp (by omega)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hSet (z, y, ()) m _ X ⟨ym, ye, R, hldy0, hldy1, hwfy, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold
      exact hJ () m' (hQ _ m' hle (magLe_refl _) (Or.inr rfl) hm')

theorem mag_min_wp (Γ : Env)
    (hCmp : Γ.Has "mag_cmp" magCmpSpec)
    (hSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, magMinSpec xs m Q X → Func.wp Γ mag_min.body xs m Q X := by
  rintro ⟨z, x, y, ⟨⟩⟩ m Q X ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_min, mag_min_body]
  refine wp_join_group (fun _ m' => Q () m') ?_ ?_
  · rintro _ ⟨⟩ m' hq; dsimp only [Blocks.get_here]; wp_unfold; exact hq
  · intro J hJ
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hCmp (x, y, ()) m _ X ⟨xm, xe, ym, ye, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, ?_⟩
    dsimp only; wp_unfold
    have hcI := magCmpVal_toInt_ofInt (MagWord.val xm xe) (MagWord.val ym ye)
    refine ⟨fun hle0 => ?_, fun hgt0 => ?_⟩
    · have hle : magLe (MagWord.val xm xe) (MagWord.val ym ye) := by
        have h1 := bv64_sle_iff.mp hle0
        rw [hcI, show (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 by decide] at h1
        exact (magCmpVal_nonpos_iff _ _).mp h1
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hSet (z, x, ()) m _ X ⟨xm, xe, R, hldx0, hldx1, hwfx, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold
      exact hJ () m' (hQ _ m' (magLe_refl _) hle (Or.inl rfl) hm')
    · have hle : magLe (MagWord.val ym ye) (MagWord.val xm xe) := by
        have h1 := bv64_sle_false_iff.mp hgt0
        rw [hcI, show (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 by decide] at h1
        exact (magCmpVal_nonneg_iff _ _).mp (by omega)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hSet (z, y, ()) m _ X ⟨ym, ye, R, hldy0, hldy1, hwfy, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold
      exact hJ () m' (hQ _ m' hle (magLe_refl _) (Or.inr rfl) hm')

private theorem mag_mul_2exp_si_neg_branch {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {z xm xe e emin : BitVec 64} {R : Mem 64 → Prop}
    (hxl : magLimbMin ≤ xm.toNat) (hxh : xm.toNat < magLimbTop)
    (hxeLo : -magExpBound ≤ xe.toInt) (hxeHi : xe.toInt ≤ magExpBound)
    (hvx : MagWord.val xm xe = some (dyadicVal (xm.toNat : Int) (xe.toInt - 30)))
    (heLt0I : e.toInt < 0)
    (hsub : (emin - xe).toInt = -magExpBound - xe.toInt)
    (hwfU : MagWord.Wf (536870912 : BitVec 64) emin)
    (hleU : xe.toInt + e.toInt < -magExpBound →
      magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt)
        (MagWord.val (536870912 : BitVec 64) emin))
    (hm : (MagSlot z ⋆ R) m)
    (hQ : ∀ vz m', magLe (magMul2ExpOpt (MagWord.val xm xe) e.toInt) vz →
      (MagAt z vz ⋆ R) m' → Q () m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var emin, Arg.var xe, ()) }
        fun diff =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64,
              args := (Arg.var e, Arg.var diff.fst, ()) }
          fun c =>
            Expr.jnz (Arg.var c.fst)
              (Expr.store (t := i64) (Arg.imm 536870912) (Arg.var z)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var z, Arg.imm 8, ()) }
                fun p => Expr.store (t := i64) (Arg.var emin) (Arg.var p.fst) (Expr.ret ())))
              (Expr.store (t := i64) (Arg.var xm) (Arg.var z)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var xe, Arg.var e, ()) }
                fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var z, Arg.imm 8, ()) }
                  fun p1 =>
                    Expr.store (t := i64) (Arg.var p.fst) (Arg.var p1.fst) (Expr.ret ()))))
      m := by
  rw [wp_let_sub_eq]; dsimp only [Arg.val, lift2]; rw [wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · rw [cast_eq] at hlt; dsimp only [Arg.val, liftCmp] at hlt; rw [evalBits_slt_eq] at hlt
    have hlt : e.toInt < -magExpBound - xe.toInt := by
      have := bv64_slt_iff.mp hlt; rwa [hsub] at this
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair (536870912 : BitVec 64) emin hwfU hm
    rw [wp_store]; refine ⟨hok0, ?_⟩
    rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
    rw [wp_store]; refine ⟨hok1, ?_⟩
    rw [wp_ret]; exact hQ _ _ (hleU (by omega)) hm'
  · rw [cast_eq] at hge; dsimp only [Arg.val, liftCmp] at hge; rw [evalBits_slt_eq] at hge
    have hge : -magExpBound - xe.toInt ≤ e.toInt := by
      have := bv64_slt_false_iff.mp hge; rwa [hsub] at this
    obtain ⟨hwf', hle'⟩ := magMul2Exp_in_range (e := e) hxl hxh
      (by have := magExpBound_eq; omega) (by have := magExpBound_eq; omega) hvx
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair xm (xe + e) hwf' hm
    rw [wp_store]; refine ⟨hok0, ?_⟩
    rw [wp_let_add_eq, wp_let_add_eq]; dsimp only [Arg.val, lift2]
    rw [wp_store]; refine ⟨hok1, ?_⟩
    rw [wp_ret]; exact hQ _ _ hle' hm'

theorem mag_mul_2exp_si_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec) :
    ∀ xs m Q X, magMul2ExpSiSpec xs m Q X → Func.wp Γ mag_mul_2exp_si.body xs m Q X := by
  rintro ⟨z, x, e, ⟨⟩⟩ m Q X ⟨xm, xe, R, hld0, hld1, hwf, hm, hQ⟩
  dsimp only [Func.wp, mag_mul_2exp_si, mag_mul_2exp_si_body]
  refine ⟨xm, hld0, ?_⟩
  dsimp only; rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  refine ⟨xe, hld1, ?_⟩
  dsimp only
  rw [wp_let_cmp_eq, wp_jnz]
  simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨fun hx0 => ?_, fun hxNz => ?_⟩
  · have hvx := magWord_val_of_zero xe hx0
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hZero (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold
    exact hQ _ m' (by rw [hvx]; simp [magMul2ExpOpt, magLe]) hm'
  · rw [wp_let_cmp_eq, wp_jnz]
    simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨fun _ => ?_, fun hxNInf => ?_⟩
    · apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hInf (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold
      exact hQ none m' (magLe_none _) hm'
    · obtain ⟨hxl, hxh, hxeLo, hxeHi, hvx⟩ := magWord_norm_of_ne hwf hxNInf hxNz
      rw [wp_let_sub_eq]; dsimp only [Arg.val, lift2]
      rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
      rw [wp_let_cmp_eq, wp_jnz]
      refine ⟨fun heGt0 => ?_, fun heLe0 => ?_⟩
      · rw [cast_eq] at heGt0; dsimp only [Arg.val, liftCmp] at heGt0
        rw [evalBits_sgt_eq] at heGt0
        have heGt0I : 0 < e.toInt := by
          have := bv64_slt_iff.mp heGt0; rwa [bv64_sext32_zero_toInt] at this
        have hsub := bv64_bound_sub_toInt hxeLo hxeHi
        rw [wp_let_sub_eq]; dsimp only [Arg.val, lift2]; rw [wp_let_cmp_eq, wp_jnz]
        refine ⟨fun _ => ?_, fun hle => ?_⟩
        · apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hInf (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
          dsimp only; wp_unfold; exact hQ none m' (magLe_none _) hm'
        · rw [cast_eq] at hle; dsimp only [Arg.val, liftCmp] at hle
          rw [evalBits_sgt_eq] at hle
          have hle : e.toInt ≤ magExpBound - xe.toInt := by
            have := bv64_slt_false_iff.mp hle; rwa [hsub] at this
          obtain ⟨hwf', hle'⟩ := magMul2Exp_in_range (e := e) hxl hxh
            (by have := magExpBound_eq; omega) (by have := magExpBound_eq; omega) hvx
          obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair xm (xe + e) hwf' hm
          rw [wp_store]; refine ⟨hok0, ?_⟩
          rw [wp_let_add_eq, wp_let_add_eq]; dsimp only [Arg.val, lift2]
          rw [wp_store]; refine ⟨hok1, ?_⟩
          rw [wp_ret]; exact hQ _ _ hle' hm'
      · rw [cast_eq] at heLe0; dsimp only [Arg.val, liftCmp] at heLe0
        rw [evalBits_sgt_eq] at heLe0
        have heLe0I : e.toInt ≤ 0 := by
          have := bv64_slt_false_iff.mp heLe0; rwa [bv64_sext32_zero_toInt] at this
        rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
        rw [wp_let_cmp_eq, wp_jnz]
        refine ⟨fun heLt0 => ?_, fun heGe0 => ?_⟩
        · rw [cast_eq] at heLt0; dsimp only [Arg.val, liftCmp] at heLt0
          rw [evalBits_slt_eq] at heLt0
          have heLt0I : e.toInt < 0 := by
            have := bv64_slt_iff.mp heLt0; rwa [bv64_sext32_zero_toInt] at this
          exact mag_mul_2exp_si_neg_branch hxl hxh hxeLo hxeHi hvx heLt0I
            (bv64_neg_bound_sub_toInt hxeLo hxeHi) magLimbMin_wf_underflow
            (fun h => magMul2Exp_underflow_word hxl hxh h hvx) hm hQ
        · rw [cast_eq] at heGe0; dsimp only [Arg.val, liftCmp] at heGe0
          rw [evalBits_slt_eq] at heGe0
          have h0le : 0 ≤ e.toInt := by
            have := bv64_slt_false_iff.mp heGe0; rwa [bv64_sext32_zero_toInt] at this
          have heEq0 : e.toInt = 0 := Int.le_antisymm heLe0I h0le
          obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair xm xe hwf hm
          exact wp_mag_store_ret hok0 hok1 (hQ _ _ (magMul2Exp_zero_exp heEq0) hm')

theorem mag_add_raw_wp (Γ : Env)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hNorm : Γ.Has "mag_norm_u64_up" magNormU64UpSpec) :
    ∀ xs m Q X, magAddRawSpec xs m Q X → Func.wp Γ mag_add_raw.body xs m Q X := by
  rintro ⟨z, xm, xe, ym, ye, ⟨⟩⟩ m Q X ⟨R, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_add_raw, mag_add_raw_body]
  let doInf : wp Γ Q X (Expr.call (as := [i64]) (rs := []) "mag_inf" (Arg.var z, ())
      fun _ => Expr.ret ()) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hInf (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold; exact hQ none m' (magLe_none _) hm'
  refine wp_join_group (fun _ m' => m = m') ?_ ?_
  · rintro _ ⟨⟩ m' rfl; dsimp only [Blocks.get_here]; exact doInf
  · intro Jinf hJinf
    rw [wp_let_cmp_eq, wp_jnz]
    simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨fun _ => by rw [wp_jump]; exact hJinf () m rfl, fun hxNInf => ?_⟩
    rw [wp_let_cmp_eq, wp_jnz]
    simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨fun _ => by rw [wp_jump]; exact hJinf () m rfl, fun hyNInf => ?_⟩
    rw [wp_let_cmp_eq, wp_jnz]
    simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨fun hx0 => ?_, fun hxNz => ?_⟩
    · have hvx := magWord_val_of_zero xe hx0
      obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair ym ye hwfy hm
      refine wp_mag_store_ret hok0 hok1 (hQ _ _ ?_ hm')
      rw [hvx]; cases MagWord.val ym ye <;> simp [magAddOpt, magLe] <;> grind
    · rw [wp_let_cmp_eq, wp_jnz]
      simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
      refine ⟨fun hy0 => ?_, fun hyNz => ?_⟩
      · have hvy := magWord_val_of_zero ye hy0
        obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair xm xe hwfx hm
        refine wp_mag_store_ret hok0 hok1 (hQ _ _ ?_ hm')
        rw [hvy]; cases MagWord.val xm xe <;> simp [magAddOpt, magLe] <;> grind
      · obtain ⟨hxl, hxh, hxeLo, hxeHi, hvx⟩ := magWord_norm_of_ne hwfx hxNInf hxNz
        obtain ⟨hyl, hyh, hyeLo, hyeHi, hvy⟩ := magWord_norm_of_ne hwfy hyNInf hyNz
        let SwapInv : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop := fun st m' =>
          m = m' ∧
          magLimbMin ≤ st.1.toNat ∧ st.1.toNat < magLimbTop ∧
          -magExpBound ≤ st.2.1.toInt ∧ st.2.1.toInt ≤ magExpBound ∧
          magLimbMin ≤ st.2.2.1.toNat ∧ st.2.2.1.toNat < magLimbTop ∧
          -magExpBound ≤ st.2.2.2.1.toInt ∧ st.2.2.2.1.toInt ≤ magExpBound ∧
          st.2.2.2.1.toInt ≤ st.2.1.toInt ∧
          magAddOpt (MagWord.val xm xe) (MagWord.val ym ye) =
            some (dyadicVal (st.1.toNat : Int) (st.2.1.toInt - 30) +
              dyadicVal (st.2.2.1.toNat : Int) (st.2.2.2.1.toInt - 30))
        refine wp_join_group SwapInv ?_ ?_
        · rintro _ ⟨ax, aex, ay, aey, ⟨⟩⟩ m'
            ⟨rfl, haxL, haxH, haeL, haeH, hayL, hayH, hbeL, hbeH, hge, haddEq⟩
          dsimp only [Blocks.get_here] at haxL haxH haeL haeH hayL hayH hbeL hbeH hge haddEq ⊢
          wp_unfold
          obtain ⟨hdiffN, hdiffI⟩ := bv64_exp_diff_toNat haeL haeH hbeL hbeH hge
          refine ⟨fun hge30 => ?_, fun hlt30 => ?_⟩
          · have hd30 : 30 ≤ aex.toInt - aey.toInt := by
              have := bv64_ule_iff.mp hge30; change 30 ≤ (aex - aey).toNat at this; omega
            have hleBig := mag_add_large_diff_le (xm := ax.toNat) hayH hd30
            have hm1N : (ax + 1).toNat = ax.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by have := magLimbTop_eq; omega)]
            let BigInv : Tup Val [i64, i64] → Mem 64 → Prop := fun st m'' =>
              m = m'' ∧ magLimbMin ≤ st.1.toNat ∧ st.1.toNat < magLimbTop ∧
              -magExpBound ≤ st.2.1.toInt ∧ st.2.1.toInt ≤ magExpBound + 1 ∧
              dyadicVal ((ax.toNat + 1 : Nat) : Int) (aex.toInt - 30) ≤
                dyadicVal (st.1.toNat : Int) (st.2.1.toInt - 30)
            refine wp_join_group BigInv ?_ ?_
            · rintro _ ⟨mv, ev, ⟨⟩⟩ m'' ⟨rfl, hml, hmh, hel, heh, hleM⟩
              dsimp only [Blocks.get_here] at hml hmh hel heh hleM ⊢
              wp_unfold
              refine ⟨fun _ => doInf, fun hleMax => ?_⟩
              have heMax : ev.toInt ≤ magExpBound := by
                have := bv64_slt_false_iff.mp hleMax; rwa [val_bound_toInt] at this
              obtain ⟨hwf', hval'⟩ := magWord_wf_val_of_norm hml hmh hel heMax
              obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair mv ev hwf' hm
              refine ⟨hok0, hok1, hQ _ _ ?_ hm'⟩
              rw [haddEq, hval']; exact Rat.le_trans hleBig hleM
            · intro Jb hJb; wp_unfold
              refine ⟨fun htop => ?_, fun hntop => ?_⟩
              · have heqTop : ax.toNat + 1 = magLimbTop := by
                  have h1 := bv64_ule_iff.mp htop; rw [hm1N] at h1
                  have := magLimbTop_eq; change 1073741824 ≤ ax.toNat + 1 at h1; omega
                have he1I : (aex + BitVec.signExtend 64 (1 : BitVec 32)).toInt =
                    aex.toInt + 1 := by
                  rw [bv64_toInt_add_small
                    (by rw [bv64_sext32_1_toInt]; have := magExpBound_eq; omega)
                    (by rw [bv64_sext32_1_toInt]; have := magExpBound_eq; omega),
                    bv64_sext32_1_toInt]
                refine hJb _ m ⟨rfl, by dsimp only; decide, by dsimp only; decide,
                  by dsimp only; omega, by dsimp only; omega, ?_⟩
                dsimp only; rw [he1I, heqTop]
                have hmn : (536870912 : BitVec 64).toNat = magLimbMin := by decide
                rw [hmn, mag_add_carry_shift aex.toInt]; exact Rat.le_refl
              · have hltTop : ax.toNat + 1 < magLimbTop := by
                  have := bv64_ule_false_iff.mp hntop; rwa [hm1N] at this
                refine hJb _ m ⟨rfl, by dsimp only; omega, by dsimp only; omega,
                  by dsimp only; omega, by dsimp only; omega, ?_⟩
                dsimp only; rw [hm1N]; exact Rat.le_refl
          · have hdLt : (aex - aey).toNat < 30 := bv64_ule_false_iff.mp hlt30
            let d : Nat := (aex - aey).toNat
            have hyeEq : aey.toInt = aex.toInt - (d : Int) := by omega
            refine wp_join_group (fun st m'' =>
              m = m'' ∧ (st.1 ≠ 0#64 ↔ ay.toNat % 2 ^ d ≠ 0)) ?_ ?_
            · rintro _ ⟨yrem, ⟨⟩⟩ m'' ⟨rfl, hyremIff⟩
              dsimp only [Blocks.get_here] at hyremIff ⊢
              wp_unfold
              refine wp_join_group (fun st m3 =>
                m = m3 ∧ st.1.toNat = if ay.toNat % 2 ^ d ≠ 0 then 1 else 0) ?_ ?_
              · rintro _ ⟨inc, ⟨⟩⟩ m3 ⟨rfl, hincEq⟩
                dsimp only [Blocks.get_here] at hincEq ⊢
                wp_unfold
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                have hsumN := mag_sum_small_toNat haxH hayH hdLt hincEq
                obtain ⟨heshEq, heshLo, heshHi⟩ := bv64_exp_sub30_bounds haeL haeH
                refine hNorm _ m _ X ⟨R, heshLo, heshHi, hm, fun vz m' hle _ hm' => ?_⟩
                dsimp only; wp_unfold
                refine hQ vz m' ?_ hm'
                rw [haddEq]
                refine magLe_trans ?_ hle
                simp only [magLe, hsumN, heshEq]
                exact mag_add_small_diff_le hyeEq
              · intro Ji hJi; wp_unfold
                refine ⟨fun hnz => hJi _ m ⟨rfl, by
                  have h1 := hyremIff.mp hnz; simp [h1]⟩,
                  fun hz => hJi _ m ⟨rfl, by
                  have h1 : ay.toNat % 2 ^ d = 0 := by
                    by_cases hne : ay.toNat % 2 ^ d = 0
                    · exact hne
                    · exact absurd hz (hyremIff.mpr hne)
                  simp [h1]⟩⟩
            · intro Jr hJr; wp_unfold
              refine ⟨fun hd0 => ?_, fun hdNz => ?_⟩
              · have hd0N : d = 0 := by
                  have := congrArg BitVec.toNat hd0; simpa [d] using this
                exact hJr _ m ⟨rfl, by simp [hd0N, Nat.mod_one]⟩
              · have hremN : (ay &&& (((1 : BitVec 64) <<< (d % 64)) - 1)).toNat =
                    ay.toNat % 2 ^ d :=
                  bv64_and_mask_toNat (x := ay) (sh := aex - aey) (by omega)
                refine hJr _ m ⟨rfl, ?_⟩
                dsimp only
                constructor
                · intro hnz h0; exact hnz (BitVec.eq_of_toNat_eq (by rw [hremN, h0]; rfl))
                · intro hnz h0; exact hnz (by have := congrArg BitVec.toNat h0; rw [hremN] at this
                                              exact this)
        · intro Js hJs; wp_unfold
          refine ⟨fun hlt => ?_, fun hge => ?_⟩
          · have hltI := bv64_slt_iff.mp hlt
            refine hJs _ m
              ⟨rfl, hyl, hyh, hyeLo, hyeHi, hxl, hxh, hxeLo, hxeHi, by dsimp only; omega, ?_⟩
            rw [mag_add_comm_opt, hvx, hvy]; rfl
          · have hgeI := bv64_slt_false_iff.mp hge
            refine hJs _ m ⟨rfl, hxl, hxh, hxeLo, hxeHi, hyl, hyh, hyeLo, hyeHi, hgeI, ?_⟩
            rw [hvx, hvy]; rfl

theorem mag_add_wp (Γ : Env)
    (hRaw : Γ.Has "mag_add_raw" magAddRawSpec) :
    ∀ xs m Q X, magAddSpec xs m Q X → Func.wp Γ mag_add.body xs m Q X := by
  rintro ⟨z, x, y, ⟨⟩⟩ m Q X ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_add, mag_add_body]
  refine ⟨xm, hldx0, ?_⟩; wp_unfold
  refine ⟨xe, hldx1, ?_⟩
  refine ⟨ym, hldy0, ?_⟩
  refine ⟨ye, hldy1, ?_⟩
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hRaw (z, xm, xe, ym, ye, ()) m _ X ⟨R, hwfx, hwfy, hm, fun vz m' hle hm' => ?_⟩
  dsimp only; wp_unfold; exact hQ vz m' hle hm'

theorem mag_add_ui_2exp_si_wp (Γ : Env)
    (hSet : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hRaw : Γ.Has "mag_add_raw" magAddRawSpec) :
    ∀ xs m Q X, magAddUi2ExpSiSpec xs m Q X → Func.wp Γ mag_add_ui_2exp_si.body xs m Q X := by
  rintro ⟨z, x, c, e, ⟨⟩⟩ m Q X ⟨xm, xe, R, hld0, hld1, hwfx, hm, hQ⟩
  dsimp only [Func.wp, mag_add_ui_2exp_si, mag_add_ui_2exp_si_body]
  refine ⟨xm, hld0, ?_⟩; wp_unfold
  refine ⟨xe, hld1, ?_⟩
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hSet (z, c, e, ()) m _ X ⟨R, hm, fun vy m1 hleY _ hm1 => ?_⟩
  dsimp only
  obtain ⟨ym, ye, hwfy, hvy, hldy0, hldy1, hslot1⟩ := magAt_load_pair hm1
  refine ⟨ym, hldy0, ?_⟩; wp_unfold
  refine ⟨ye, hldy1, ?_⟩
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hRaw (z, xm, xe, ym, ye, ()) m1 _ X ⟨R, hwfx, hwfy, hslot1, fun vz m2 hleZ hm2 => ?_⟩
  dsimp only; wp_unfold
  rw [hvy] at hleZ
  exact hQ vz m2 (magLe_trans (magAddOpt_mono_right hleY) hleZ) hm2

theorem mag_sub_lower_raw_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hNorm : Γ.Has "mag_norm_u64_down" magNormU64DownSpec) :
    ∀ xs m Q X, magSubLowerRawSpec xs m Q X → Func.wp Γ mag_sub_lower_raw.body xs m Q X := by
  rintro ⟨z, xm, xe, ym, ye, ⟨⟩⟩ m Q X ⟨R, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_sub_lower_raw, mag_sub_lower_raw_body]
  let doZero : magLe (some 0) (magSubLowerOpt (MagWord.val xm xe) (MagWord.val ym ye)) →
      wp Γ Q X (Expr.call (as := [i64]) (rs := []) "mag_zero" (Arg.var z, ())
        fun _ => Expr.ret ()) m := fun hle => by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hZero (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold; exact hQ (some 0) m' hle hm'
  rw [wp_let_cmp_eq, wp_jnz]
  simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨fun hyInf => ?_, fun hyNInf => ?_⟩
  · have hvy := magWord_val_of_inf ye hyInf
    exact doZero (by rw [hvy]; cases MagWord.val xm xe <;> simp [magSubLowerOpt, magLe])
  · rw [wp_let_cmp_eq, wp_jnz]
    simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨fun hxInf => ?_, fun hxNInf => ?_⟩
    · have hvx := magWord_val_of_inf xe hxInf
      have hvyN : MagWord.val ym ye ≠ none := fun h => hyNInf ((magWord_val_is_inf_iff hwfy).mp h)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hInf (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold
      cases hvyE : MagWord.val ym ye with
      | none => exact absurd hvyE hvyN
      | some qy => exact hQ none m' (by rw [hvx, hvyE]; simp [magSubLowerOpt, magLe]) hm'
    · rw [wp_let_cmp_eq, wp_jnz]
      simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
      refine ⟨fun hy0 => ?_, fun hyNz => ?_⟩
      · have hvy := magWord_val_of_zero ye hy0
        obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair xm xe hwfx hm
        refine wp_mag_store_ret hok0 hok1 (hQ _ _ ?_ hm')
        cases hvxE : MagWord.val xm xe with
        | none => exact absurd hvxE (fun h => hxNInf ((magWord_val_is_inf_iff hwfx).mp h))
        | some qx =>
          rw [hvy]; simp only [magSubLowerOpt, magLe]
          have hsub0 : qx - 0 = qx := by grind
          rw [hsub0]; exact rat_le_max_right 0 qx
      · rw [wp_let_cmp_eq, wp_jnz]
        simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
        refine ⟨fun hx0 => ?_, fun hxNz => ?_⟩
        · have hvx := magWord_val_of_zero xe hx0
          obtain ⟨hyl, hyh, _, _, hvy⟩ := magWord_norm_of_ne hwfy hyNInf hyNz
          exact doZero (by
            rw [hvx, hvy]; simp only [magSubLowerOpt, magLe]; exact rat_le_max_left 0 _)
        · obtain ⟨hxl, hxh, hxeLo, hxeHi, hvx⟩ := magWord_norm_of_ne hwfx hxNInf hxNz
          obtain ⟨hyl, hyh, hyeLo, hyeHi, hvy⟩ := magWord_norm_of_ne hwfy hyNInf hyNz
          have hzeroLe :
              magLe (some 0) (magSubLowerOpt (MagWord.val xm xe) (MagWord.val ym ye)) := by
            rw [hvx, hvy]; simp only [magSubLowerOpt, magLe]; exact rat_le_max_left 0 _
          refine wp_join_group (fun _ m' => m = m') ?_ ?_
          · rintro _ ⟨⟩ m' rfl; dsimp only [Blocks.get_here]; exact doZero hzeroLe
          · intro Jz hJz
            rw [wp_let_cmp_eq, wp_jnz]
            refine ⟨fun _ => by rw [wp_jump]; exact hJz () m rfl, fun hgeE => ?_⟩
            rw [cast_eq] at hgeE; dsimp only [Arg.val, liftCmp] at hgeE
            rw [evalBits_slt_eq] at hgeE
            have hgeEI := bv64_slt_false_iff.mp hgeE
            refine wp_join_group (fun _ m' => m = m' ∧ ye.toInt ≤ xe.toInt) ?_ ?_
            · rintro _ ⟨⟩ m' ⟨rfl, hgeEI⟩
              dsimp only [Blocks.get_here]
              wp_unfold
              obtain ⟨hdiffN, hdiffI⟩ := bv64_exp_diff_toNat hxeLo hxeHi hyeLo hyeHi hgeEI
              obtain ⟨heshEq, heshLo, heshHi⟩ := bv64_exp_sub30_bounds hxeLo hxeHi
              refine ⟨fun hge30 => ?_, fun hlt30 => ?_⟩
              · have hd30 : 30 ≤ xe.toInt - ye.toInt := by
                  have := bv64_ule_iff.mp hge30; change 30 ≤ (xe - ye).toNat at this; omega
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                have hxmSub : (xm - 1).toNat = xm.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; have := magLimbMin_eq
                                                 change 1 ≤ xm.toNat; omega)]; rfl
                refine hNorm _ m _ X ⟨R, heshLo, heshHi, hm, fun vz m' hle hm' => ?_⟩
                dsimp only; wp_unfold
                refine hQ vz m' (magLe_trans hle ?_) hm'
                rw [hvx, hvy]; simp only [magSubLowerOpt, magLe, hxmSub, heshEq]
                have hsub := mag_sub_large_diff_ge (xm := xm.toNat)
                  (by have := magLimbMin_eq; omega) hyh hd30
                exact Rat.le_trans hsub (rat_le_max_right 0 _)
              · have hdLt : (xe - ye).toNat < 30 := bv64_ule_false_iff.mp hlt30
                let d : Nat := (xe - ye).toNat
                have hyeEq : ye.toInt = xe.toInt - (d : Int) := by omega
                refine wp_join_group (fun st m' =>
                  m = m' ∧ (st.1 ≠ 0#64 ↔ ym.toNat % 2 ^ d ≠ 0)) ?_ ?_
                · rintro _ ⟨yrem, ⟨⟩⟩ m' ⟨rfl, hyremIff⟩
                  dsimp only [Blocks.get_here] at hyremIff ⊢
                  refine wp_join_group (fun st m'' =>
                    m = m'' ∧ st.1.toNat = if ym.toNat % 2 ^ d ≠ 0 then 1 else 0) ?_ ?_
                  · rintro _ ⟨inc, ⟨⟩⟩ m'' ⟨rfl, hincEq⟩
                    dsimp only [Blocks.get_here] at hincEq ⊢
                    wp_unfold
                    have hyupN := mag_yup_small_toNat hyh hdLt hincEq
                    refine ⟨fun _ => doZero hzeroLe, fun hgtUp => ?_⟩
                    have hltUp : ym.toNat / 2 ^ d + (if ym.toNat % 2 ^ d ≠ 0 then 1 else 0) <
                        xm.toNat := by
                      have := bv64_ule_false_iff.mp hgtUp; rwa [hyupN] at this
                    have hdiffM : (xm - ((ym >>> (d % 64)) + inc)).toNat =
                        xm.toNat -
                          (ym.toNat / 2 ^ d + if ym.toNat % 2 ^ d ≠ 0 then 1 else 0) := by
                      rw [BitVec.toNat_sub_of_le
                        (by rw [BitVec.le_def, hyupN]; exact Nat.le_of_lt hltUp), hyupN]
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hNorm _ m _ X ⟨R, heshLo, heshHi, hm, fun vz m' hle hm' => ?_⟩
                    dsimp only; wp_unfold
                    refine hQ vz m' (magLe_trans hle ?_) hm'
                    rw [hvx, hvy]; simp only [magSubLowerOpt, magLe, heshEq]
                    change dyadicVal (((xm - ((ym >>> (d % 64)) + inc)).toNat : Nat) : Int) _ ≤ _
                    rw [hdiffM]
                    have hsub := mag_sub_small_diff_ge (xm := xm.toNat) (ym := ym.toNat) hyeEq
                      (by omega)
                    exact Rat.le_trans hsub (rat_le_max_right 0 _)
                  · intro Ji hJi; wp_unfold
                    refine ⟨fun hnz => hJi _ m ⟨rfl, by have h1 := hyremIff.mp hnz; simp [h1]⟩,
                      fun hz => hJi _ m ⟨rfl, by
                        have h1 : ym.toNat % 2 ^ d = 0 := by
                          by_cases hne : ym.toNat % 2 ^ d = 0
                          · exact hne
                          · exact absurd hz (hyremIff.mpr hne)
                        simp [h1]⟩⟩
                · intro Jr hJr; wp_unfold
                  refine ⟨fun hd0 => ?_, fun hdNz => ?_⟩
                  · have hd0N : d = 0 := by
                      have := congrArg BitVec.toNat hd0; simpa [d] using this
                    exact hJr _ m ⟨rfl, by simp [hd0N, Nat.mod_one]⟩
                  · have hremN : (ym &&& (((1 : BitVec 64) <<< (d % 64)) - 1)).toNat =
                        ym.toNat % 2 ^ d :=
                      bv64_and_mask_toNat (x := ym) (sh := xe - ye) (by omega)
                    refine hJr _ m ⟨rfl, ?_⟩
                    dsimp only
                    constructor
                    · intro hnz h0; exact hnz (BitVec.eq_of_toNat_eq (by rw [hremN, h0]; rfl))
                    · intro hnz h0; exact hnz (by have := congrArg BitVec.toNat h0
                                                  rw [hremN] at this; exact this)
            · intro Jc hJc; wp_unfold
              refine ⟨fun _ => ?_, fun _ => hJc () m ⟨rfl, hgeEI⟩⟩
              refine ⟨fun _ => hJz () m rfl, fun _ => hJc () m ⟨rfl, hgeEI⟩⟩

theorem mag_sub_lower_wp (Γ : Env)
    (hRaw : Γ.Has "mag_sub_lower_raw" magSubLowerRawSpec) :
    ∀ xs m Q X, magSubLowerSpec xs m Q X → Func.wp Γ mag_sub_lower.body xs m Q X := by
  rintro ⟨z, x, y, ⟨⟩⟩ m Q X ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_sub_lower, mag_sub_lower_body]
  refine ⟨xm, hldx0, ?_⟩; wp_unfold
  refine ⟨xe, hldx1, ?_⟩
  refine ⟨ym, hldy0, ?_⟩
  refine ⟨ye, hldy1, ?_⟩
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hRaw (z, xm, xe, ym, ye, ()) m _ X ⟨R, hwfx, hwfy, hm, fun vz m' hle hm' => ?_⟩
  dsimp only; wp_unfold; exact hQ vz m' hle hm'

theorem mag_mul_raw_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hNorm : Γ.Has "mag_norm_u64_up" magNormU64UpSpec) :
    ∀ xs m Q X, magMulRawSpec xs m Q X → Func.wp Γ mag_mul_raw.body xs m Q X := by
  rintro ⟨z, xm, xe, ym, ye, ⟨⟩⟩ m Q X ⟨R, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_mul_raw, mag_mul_raw_body]
  let doZero : magLe (magMulOpt (MagWord.val xm xe) (MagWord.val ym ye)) (some 0) →
      wp Γ Q X (Expr.call (as := [i64]) (rs := []) "mag_zero" (Arg.var z, ())
        fun _ => Expr.ret ()) m := fun hle => by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hZero (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold; exact hQ (some 0) m' hle hm'
  let doInf : wp Γ Q X (Expr.call (as := [i64]) (rs := []) "mag_inf" (Arg.var z, ())
      fun _ => Expr.ret ()) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hInf (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold; exact hQ none m' (magLe_none _) hm'
  refine wp_join_group (fun _ m' => m = m' ∧ (xm = 0#64 ∨ ym = 0#64)) ?_ ?_
  · rintro _ ⟨⟩ m' ⟨rfl, h0⟩; dsimp only [Blocks.get_here]
    apply doZero
    rcases h0 with hx0 | hy0
    · rw [magWord_val_of_zero xe hx0]; cases MagWord.val ym ye <;> simp [magMulOpt, magLe]
    · rw [magWord_val_of_zero ye hy0]; cases MagWord.val xm xe <;> simp [magMulOpt, magLe]
  · intro Jz hJz; wp_unfold
    refine ⟨fun hx0 => hJz () m ⟨rfl, Or.inl hx0⟩, fun hxNz => ?_⟩
    refine ⟨fun hy0 => hJz () m ⟨rfl, Or.inr hy0⟩, fun hyNz => ?_⟩
    refine wp_join_group (fun _ m' => m = m') ?_ ?_
    · rintro _ ⟨⟩ m' rfl; dsimp only [Blocks.get_here]; exact doInf
    · intro Ji hJi; wp_unfold
      refine ⟨fun _ => hJi () m rfl, fun hxNInf => ?_⟩
      refine ⟨fun _ => hJi () m rfl, fun hyNInf => ?_⟩
      obtain ⟨hxl, hxh, hxeLo, hxeHi, hvx⟩ := magWord_norm_of_ne hwfx hxNInf hxNz
      obtain ⟨hyl, hyh, hyeLo, hyeHi, hvy⟩ := magWord_norm_of_ne hwfy hyNInf hyNz
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      have hprodN := mag_mul_prod_toNat hxh hyh
      obtain ⟨heshI, heshLo, heshHi⟩ := bv64_exp_add_sub60_bounds hxeLo hxeHi hyeLo hyeHi
      refine hNorm _ m _ X ⟨R, heshLo, heshHi, hm, fun vz m' hle _ hm' => ?_⟩
      dsimp only; wp_unfold
      refine hQ vz m' ?_ hm'
      rw [hvx, hvy]; simp only [magMulOpt]
      rw [dyadicVal_mul, show (xe.toInt - 30) + (ye.toInt - 30) = xe.toInt + ye.toInt - 60 by omega]
      rw [hprodN, heshI] at hle
      simpa [Int.natCast_mul] using hle

theorem mag_mul_wp (Γ : Env)
    (hRaw : Γ.Has "mag_mul_raw" magMulRawSpec) :
    ∀ xs m Q X, magMulSpec xs m Q X → Func.wp Γ mag_mul.body xs m Q X := by
  rintro ⟨z, x, y, ⟨⟩⟩ m Q X ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_mul, mag_mul_body]
  refine ⟨xm, hldx0, ?_⟩; wp_unfold
  refine ⟨xe, hldx1, ?_⟩
  refine ⟨ym, hldy0, ?_⟩
  refine ⟨ye, hldy1, ?_⟩
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hRaw (z, xm, xe, ym, ye, ()) m _ X ⟨R, hwfx, hwfy, hm, fun vz m' hle hm' => ?_⟩
  dsimp only; wp_unfold; exact hQ vz m' hle hm'

theorem mag_div_raw_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hNorm : Γ.Has "mag_norm_u64_up" magNormU64UpSpec) :
    ∀ xs m Q X, magDivRawSpec xs m Q X → Func.wp Γ mag_div_raw.body xs m Q X := by
  rintro ⟨z, xm, xe, ym, ye, ⟨⟩⟩ m Q X ⟨R, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_div_raw, mag_div_raw_body]
  let doInf : wp Γ Q X (Expr.call (as := [i64]) (rs := []) "mag_inf" (Arg.var z, ())
      fun _ => Expr.ret ()) m := by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hInf (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold; exact hQ none m' (magLe_none _) hm'
  let doZero : magLe (magDivOpt (MagWord.val xm xe) (MagWord.val ym ye)) (some 0) →
      wp Γ Q X (Expr.call (as := [i64]) (rs := []) "mag_zero" (Arg.var z, ())
        fun _ => Expr.ret ()) m := fun hle => by
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hZero (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold; exact hQ (some 0) m' hle hm'
  refine wp_join_group (fun _ m' => m = m') ?_ ?_
  · rintro _ ⟨⟩ m' rfl; dsimp only [Blocks.get_here]; exact doInf
  · intro Ji hJi; wp_unfold
    refine ⟨fun _ => hJi () m rfl, fun hxNInf => ?_⟩
    refine ⟨fun _ => hJi () m rfl, fun hyNz => ?_⟩
    refine wp_join_group (fun _ m' => m = m' ∧ (xm = 0#64 ∨ ym = magInfMan)) ?_ ?_
    · rintro _ ⟨⟩ m' ⟨rfl, h0⟩; dsimp only [Blocks.get_here]
      apply doZero
      rcases h0 with hx0 | hyInf
      · rw [magWord_val_of_zero xe hx0]
        cases hvyE : MagWord.val ym ye with
        | none => simp [magDivOpt, magLe]
        | some qy =>
          have hne : qy ≠ 0 := fun h =>
            hyNz ((magWord_val_is_zero_iff hwfy).mp (hvyE.trans (by rw [h])))
          simp [magDivOpt, hne, magLe]; grind
      · rw [magWord_val_of_inf ye hyInf]
        cases hvxE : MagWord.val xm xe with
        | none => exact absurd hvxE (fun h => hxNInf ((magWord_val_is_inf_iff hwfx).mp h))
        | some _ => simp [magDivOpt, magLe]
    · intro Jz hJz; wp_unfold
      refine ⟨fun hx0 => hJz () m ⟨rfl, Or.inl hx0⟩, fun hxNz => ?_⟩
      refine ⟨fun hyInf => hJz () m ⟨rfl, Or.inr hyInf⟩, fun hyNInf => ?_⟩
      obtain ⟨hxl, hxh, hxeLo, hxeHi, hvx⟩ := magWord_norm_of_ne hwfx hxNInf hxNz
      obtain ⟨hyl, hyh, hyeLo, hyeHi, hvy⟩ := magWord_norm_of_ne hwfy hyNInf hyNz
      obtain ⟨hymPos, hnumN, hqLt⟩ := mag_div_num_and_q_bounds hxh hyl
      rw [wp_let_udiv_eq]; refine ⟨hyNz, ?_⟩
      rw [wp_let_urem_eq]; refine ⟨hyNz, ?_⟩
      dsimp only [Arg.val]
      refine wp_join_group (fun st m' =>
        m = m' ∧ st.1.toNat = xm.toNat * 2 ^ 31 / ym.toNat +
          if (xm.toNat * 2 ^ 31) % ym.toNat ≠ 0 then 1 else 0) ?_ ?_
      · rintro _ ⟨qv, ⟨⟩⟩ m' ⟨rfl, hqEq⟩
        dsimp only [Blocks.get_here] at hqEq ⊢
        wp_unfold
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        obtain ⟨heshI, heshLo, heshHi⟩ := bv64_exp_sub_sub31_bounds hxeLo hxeHi hyeLo hyeHi
        refine hNorm _ m _ X ⟨R, heshLo, heshHi, hm, fun vz m'' hle _ hm'' => ?_⟩
        dsimp only; wp_unfold
        refine hQ vz m'' ?_ hm''
        have hposY := magVal_pos_of_norm (exp := ye) hyl hyh
        have hneY : dyadicVal (ym.toNat : Int) (ye.toInt - 30) ≠ 0 := Rat.ne_of_gt hposY
        rw [hvx, hvy]; simp only [magDivOpt, hneY, ↓reduceIte]
        refine magLe_trans ?_ hle
        simp only [magLe, hqEq, heshI]
        exact mag_div_fin_le hymPos
      · intro Jq hJq; wp_unfold
        have hremEq : ((xm <<< 31) % ym).toNat = (xm.toNat * 2 ^ 31) % ym.toNat := by
          rw [BitVec.toNat_umod]
          change (xm <<< ((31 : BitVec 64).toNat % 64)).toNat % ym.toNat = _
          rw [hnumN]
        have hq0Eq : ((xm <<< 31) / ym).toNat = (xm.toNat * 2 ^ 31) / ym.toNat := by
          rw [BitVec.toNat_udiv]
          change (xm <<< ((31 : BitVec 64).toNat % 64)).toNat / ym.toNat = _
          rw [hnumN]
        refine ⟨fun hrNz => ?_, fun hr0 => ?_⟩
        · have hmodNz : (xm.toNat * 2 ^ 31) % ym.toNat ≠ 0 := by
            intro h0; exact hrNz (BitVec.eq_of_toNat_eq (by rw [hremEq, h0]; rfl))
          refine hJq _ m ⟨rfl, ?_⟩
          dsimp only
          rw [BitVec.toNat_add, hq0Eq, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
          simp [hmodNz]
        · have hmod0 : (xm.toNat * 2 ^ 31) % ym.toNat = 0 := by
            have h0 := congrArg BitVec.toNat hr0; rw [hremEq] at h0; exact h0
          refine hJq _ m ⟨rfl, ?_⟩
          dsimp only; rw [hq0Eq]; simp [hmod0]

theorem mag_div_wp (Γ : Env)
    (hRaw : Γ.Has "mag_div_raw" magDivRawSpec) :
    ∀ xs m Q X, magDivSpec xs m Q X → Func.wp Γ mag_div.body xs m Q X := by
  rintro ⟨z, x, y, ⟨⟩⟩ m Q X ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm, hQ⟩
  dsimp only [Func.wp, mag_div, mag_div_body]
  refine ⟨xm, hldx0, ?_⟩; wp_unfold
  refine ⟨xe, hldx1, ?_⟩
  refine ⟨ym, hldy0, ?_⟩
  refine ⟨ye, hldy1, ?_⟩
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hRaw (z, xm, xe, ym, ye, ()) m _ X ⟨R, hwfx, hwfy, hm, fun vz m' hle hm' => ?_⟩
  dsimp only; wp_unfold; exact hQ vz m' hle hm'

/-! ## 3. Square Root, Power, Geometric Series, & Closed `flintMagMod_ok` (`5` Fns) -/

theorem mag_isqrt_ceil_wp (Γ : Env) :
    ∀ xs m Q X, magIsqrtCeilSpec xs m Q X → Func.wp Γ mag_isqrt_ceil.body xs m Q X := by
  rintro ⟨u, ⟨⟩⟩ m Q X ⟨huLo, huHi, hQ⟩
  dsimp only [Func.wp, mag_isqrt_ceil, mag_isqrt_ceil_body]
  rw [wp_let_shl_eq]; dsimp only [Arg.val, lift2]
  obtain ⟨hr0Eq, hr0Ne, hnxt0Pos⟩ := mag_isqrt_init_pos huLo huHi
  rw [wp_let_udiv_eq]; refine ⟨hr0Ne, ?_⟩
  dsimp only [Arg.val]
  rw [wp_let_add_eq, wp_let_lshr_eq]; dsimp only [Arg.val, lift2]
  let r0 : BitVec 64 := (1 : BitVec 64) <<< ((31 : BitVec 64).toNat % 64)
  let nxt0 : BitVec 64 := (r0 + u / r0) >>> ((1 : BitVec 64).toNat % 64)
  refine wp_loop_group (fun k st ml =>
    m = ml ∧ 0 < st.1.toNat ∧ st.1.toNat ≤ 2 ^ 31 ∧ 0 < st.2.1.toNat ∧ k = st.1.toNat) ?_ ?_
  · rintro J1 _ ⟨r1, nc, ⟨⟩⟩ ml hBack1 ⟨rfl, hr1Pos, hr1Le, hncPos, rfl⟩
    dsimp only [Blocks.get_here] at hr1Pos hr1Le hncPos ⊢
    rw [wp_let_cmp_eq, wp_jnz]
    simp only [Arg.val, evalBits_ult_eq, liftCmp, cast_eq]
    refine ⟨fun hlt1 => ?_, fun _ => ?_⟩
    · have hltN : nc.toNat < r1.toNat := bv64_ult_iff.mp hlt1
      obtain ⟨hncNe, hnxtPos⟩ := mag_isqrt_loop1_step huLo huHi hncPos (by omega)
      rw [wp_let_udiv_eq]; refine ⟨hncNe, ?_⟩
      dsimp only [Arg.val]; wp_unfold
      exact hBack1 nc.toNat (nc, (nc + u / nc) >>> ((1 : BitVec 64).toNat % 64), ()) m
        (by dsimp only; omega) ⟨rfl, hncPos, by dsimp only; omega, hnxtPos, rfl⟩
    · refine wp_loop_group (fun k st ml =>
        m = ml ∧ st.1.toNat ≤ 2 ^ 31 ∧ k = 2 ^ 31 - st.1.toNat) ?_ ?_
      · rintro J2 _ ⟨r2, ⟨⟩⟩ ml hBack2 ⟨rfl, hr2Le, rfl⟩
        dsimp only [Blocks.get_here] at hr2Le ⊢
        rw [wp_let_add_eq, wp_let_add_eq, wp_let_mul_eq, wp_let_cmp_eq, wp_jnz]
        simp only [Arg.val, evalBits_ule_eq, lift2, liftCmp, cast_eq]
        obtain ⟨hp1N, hsqN⟩ := mag_isqrt_loop2_sq hr2Le
        refine ⟨fun hle2 => ?_, fun hgt2 => ?_⟩
        · have hleN : (r2.toNat + 1) * (r2.toNat + 1) ≤ u.toNat := by
            have := bv64_ule_iff.mp hle2; rwa [hsqN] at this
          have hp1Lt := mag_isqrt_loop2_lt huHi hleN
          wp_unfold
          exact hBack2 (2 ^ 31 - (r2 + 1).toNat) (r2 + 1, ()) m (by dsimp only; omega)
            ⟨rfl, by dsimp only; omega, rfl⟩
        · have hr2Gt : u.toNat < (r2.toNat + 1) * (r2.toNat + 1) := by
            have := bv64_ule_false_iff.mp hgt2; rwa [hsqN] at this
          refine wp_loop_group (fun k st ml =>
            m = ml ∧ st.1.toNat ≤ 2 ^ 31 ∧ u.toNat < (st.1.toNat + 1) * (st.1.toNat + 1) ∧
            k = st.1.toNat) ?_ ?_
          · rintro J3 _ ⟨r3, ⟨⟩⟩ ml hBack3 ⟨rfl, hr3Le, hr3Gt, rfl⟩
            dsimp only [Blocks.get_here] at hr3Le hr3Gt ⊢
            rw [wp_let_mul_eq, wp_let_cmp_eq, wp_jnz]
            simp only [Arg.val, evalBits_ugt_eq, lift2, liftCmp, cast_eq]
            have hsq3N := mag_isqrt_loop3_sq hr3Le
            refine ⟨fun hgt3 => ?_, fun hle3 => ?_⟩
            · have hgtN : u.toNat < r3.toNat * r3.toNat := by
                have := bv64_ult_iff.mp hgt3; rwa [hsq3N] at this
              have hr3Pos := mag_isqrt_loop3_pos huLo hgtN
              have hsubN : (r3 - 1).toNat = r3.toNat - 1 := by
                rw [BitVec.toNat_sub_of_le
                  (by rw [BitVec.le_def]; change 1 ≤ r3.toNat; omega)]; rfl
              wp_unfold
              refine hBack3 (r3 - 1).toNat (r3 - 1, ()) m (by dsimp only; omega)
                ⟨rfl, by dsimp only; omega, ?_, rfl⟩
              dsimp only; rw [hsubN, Nat.sub_add_cancel hr3Pos]; exact hgtN
            · have hr3SqLe : r3.toNat * r3.toNat ≤ u.toNat := by
                have := bv64_ult_false_iff.mp hle3; rwa [hsq3N] at this
              have hr3Lt := mag_isqrt_loop3_lt huHi hr3Le hr3SqLe
              refine wp_join_group (fun st m' =>
                m = m' ∧ u.toNat ≤ st.1.toNat * st.1.toNat ∧
                (st.1.toNat - 1) * (st.1.toNat - 1) < u.toNat ∧ st.1.toNat < 2 ^ 31) ?_ ?_
              · rintro _ ⟨s, ⟨⟩⟩ m4 ⟨rfl, hsGe, hsPrev, hsLt⟩
                dsimp only [Blocks.get_here] at hsGe hsPrev hsLt ⊢
                wp_unfold; exact hQ s ⟨hsGe, hsPrev, hsLt⟩
              · intro Jf hJf; wp_unfold
                refine ⟨fun hlt => ?_, fun hge => ?_⟩
                · have hltN : r3.toNat * r3.toNat < u.toNat := by
                    have := bv64_ult_iff.mp hlt; rwa [hsq3N] at this
                  have hr3Bound := mag_isqrt_final_lt_bound huHi hr3Lt hltN
                  have hr3p1 : (r3 + 1).toNat = r3.toNat + 1 :=
                    (mag_isqrt_loop2_sq hr3Le).1
                  refine hJf _ m ⟨rfl, ?_, ?_, ?_⟩
                  · dsimp only; rw [hr3p1]; omega
                  · dsimp only; rw [hr3p1, Nat.add_sub_cancel]; exact hltN
                  · dsimp only; rw [hr3p1]; exact hr3Bound
                · have hgeN : u.toNat ≤ r3.toNat * r3.toNat := by
                    have := bv64_ult_false_iff.mp hge; rwa [hsq3N] at this
                  exact hJf _ m ⟨rfl, hgeN, mag_isqrt_final_ge_prev huLo hr3SqLe hgeN, hr3Lt⟩
          · intro J3 hJ3; rw [wp_jump]
            exact hJ3 r2.toNat (r2, ()) m ⟨rfl, hr2Le, hr2Gt, rfl⟩
      · intro J2 hJ2; rw [wp_jump]
        exact hJ2 (2 ^ 31 - r1.toNat) (r1, ()) m ⟨rfl, hr1Le, rfl⟩
  · intro J1 hJ1; rw [wp_jump]
    exact hJ1 r0.toNat (r0, nxt0, ()) m
      ⟨rfl, by dsimp only; rw [hr0Eq]; omega, by dsimp only; rw [hr0Eq]; omega, hnxt0Pos, rfl⟩

theorem mag_sqrt_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hIsqrt : Γ.Has "mag_isqrt_ceil" magIsqrtCeilSpec)
    (hNorm : Γ.Has "mag_norm_u64_up" magNormU64UpSpec) :
    ∀ xs m Q X, magSqrtSpec xs m Q X → Func.wp Γ mag_sqrt.body xs m Q X := by
  rintro ⟨z, x, ⟨⟩⟩ m Q X ⟨xm, xe, R, hld0, hld1, hwf, hm, hQ⟩
  dsimp only [Func.wp, mag_sqrt, mag_sqrt_body]
  refine ⟨xm, hld0, ?_⟩
  dsimp only; rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  refine ⟨xe, hld1, ?_⟩
  dsimp only
  rw [wp_let_cmp_eq, wp_jnz]
  simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨fun hx0 => ?_, fun hxNz => ?_⟩
  · have hvx := magWord_val_of_zero xe hx0
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hZero (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold
    exact hQ (some 0) m' (by rw [hvx]; simp [magSqrtUpper]) hm'
  · rw [wp_let_cmp_eq, wp_jnz]
    simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨fun _ => ?_, fun hxNInf => ?_⟩
    · apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hInf (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold; exact hQ none m' (by simp [magSqrtUpper]) hm'
    · obtain ⟨hxl, hxh, hxeLo, hxeHi, hvx⟩ := magWord_norm_of_ne hwf hxNInf hxNz
      rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
      rw [wp_let_sub_eq, wp_let_and_eq]
      dsimp only [Arg.val, lift2, Ty.hasFloat]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
      let e2 : BitVec 64 := xe - BitVec.signExtend 64 (30 : BitVec 32)
      obtain ⟨he2I, _, _⟩ := bv64_exp_sub30_bounds hxeLo hxeHi
      have he2B : -(2 ^ 61 : Int) ≤ e2.toInt ∧ e2.toInt ≤ 2 ^ 61 := by
        dsimp only [e2]; have := magExpBound_eq; omega
      refine wp_join_group (fun (st : Tup Val [i64, i64]) m' =>
        m = m' ∧ 2 ^ 59 ≤ st.1.toNat ∧ st.1.toNat < 2 ^ 61 ∧
        -(2 ^ 59 : Int) ≤ st.2.1.toInt ∧ st.2.1.toInt ≤ 2 ^ 59 ∧
        ∀ s : Nat, st.1.toNat ≤ s * s →
          dyadicVal (xm.toNat : Int) (xe.toInt - 30) ≤
            dyadicVal (s : Int) (st.2.1.toInt - 15) *
              dyadicVal (s : Int) (st.2.1.toInt - 15)) ?_ ?_
      · rintro _ ⟨uv, kv, ⟨⟩⟩ m' ⟨rfl, huLo, huHi, hkLo, hkHi, hsqOk⟩
        dsimp only [Blocks.get_here] at huLo huHi hkLo hkHi hsqOk ⊢
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIsqrt (uv, ()) m _ X ⟨huLo, huHi, fun s hs => ?_⟩
        dsimp only; wp_unfold
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        obtain ⟨hk15, hkLo15, hkHi15⟩ := bv64_exp_sub15_bounds hkLo hkHi
        refine hNorm _ m _ X ⟨R, hkLo15, hkHi15, hm, fun vz m'' hle _ hm'' => ?_⟩
        dsimp only; wp_unfold
        refine hQ vz m'' ?_ hm''
        cases vz with
        | none => simp [magSqrtUpper]
        | some qz =>
          rw [hvx]; simp only [magSqrtUpper]; simp only [magLe, hk15] at hle
          exact Rat.le_trans (hsqOk s.toNat hs.1)
            (mag_sqrt_sq_mono (dyadicVal_nonneg (by omega) _) hle)
      · intro J hJ; wp_unfold
        refine ⟨fun heven => ?_, fun hodd => ?_⟩
        · rw [wp_let_sdiv_eq]; refine ⟨sdivDefined_two e2, ?_⟩
          dsimp only [Arg.val]; wp_unfold
          have hkEq : 2 * (e2.sdiv (BitVec.signExtend 64 (2 : BitVec 32))).toInt =
              xe.toInt - 30 := by
            rw [bv64_sext32_2]; exact (bv64_sdiv2_even he2B heven).trans he2I
          obtain ⟨huEq, huLo, huHi⟩ := mag_sqrt_u_even hxl hxh
          have hkLoE : -(2 ^ 59 : Int) ≤
              (e2.sdiv (BitVec.signExtend 64 (2 : BitVec 32))).toInt := by
            have := magExpBound_eq; omega
          have hkHiE : (e2.sdiv (BitVec.signExtend 64 (2 : BitVec 32))).toInt ≤
              (2 ^ 59 : Int) := by
            have := magExpBound_eq; omega
          refine hJ _ m ⟨rfl, huLo, huHi, hkLoE, hkHiE, fun s hs => ?_⟩
          dsimp only at hs ⊢
          rw [show (30 : Nat) = ((30 : BitVec 64).toNat % 64) from rfl, huEq] at hs
          exact mag_sqrt_upper_of_sq (odd := false) hkEq hs
        · rw [wp_let_sdiv_eq]
          refine ⟨sdivDefined_two (e2 - BitVec.signExtend 64 (1 : BitVec 32)), ?_⟩
          dsimp only [Arg.val]; wp_unfold
          have hkEq : 2 * ((e2 - BitVec.signExtend 64 (1 : BitVec 32)).sdiv
              (BitVec.signExtend 64 (2 : BitVec 32))).toInt + 1 = xe.toInt - 30 := by
            rw [bv64_sext32_1, bv64_sext32_2]; exact (bv64_sdiv2_odd he2B hodd).trans he2I
          obtain ⟨huEq, huLo, huHi⟩ := mag_sqrt_u_odd hxl hxh
          have hkLoO : -(2 ^ 59 : Int) ≤ ((e2 - BitVec.signExtend 64 (1 : BitVec 32)).sdiv
              (BitVec.signExtend 64 (2 : BitVec 32))).toInt := by
            have := magExpBound_eq; omega
          have hkHiO : ((e2 - BitVec.signExtend 64 (1 : BitVec 32)).sdiv
              (BitVec.signExtend 64 (2 : BitVec 32))).toInt ≤ (2 ^ 59 : Int) := by
            have := magExpBound_eq; omega
          refine hJ _ m ⟨rfl, huLo, huHi, hkLoO, hkHiO, fun s hs => ?_⟩
          dsimp only at hs ⊢
          rw [show (31 : Nat) = ((31 : BitVec 64).toNat % 64) from rfl, huEq] at hs
          exact mag_sqrt_upper_of_sq (odd := true) hkEq hs

theorem mag_pow_ui_raw_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hOne : Γ.Has "mag_one" magOneSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hMul : Γ.Has "mag_mul_raw" magMulRawSpec) :
    ∀ xs m Q X, magPowUiRawSpec xs m Q X → Func.wp Γ mag_pow_ui_raw.body xs m Q X := by
  rintro ⟨z, xm, xe, e, ⟨⟩⟩ m Q X ⟨R, hwfx, hm, hQ⟩
  dsimp only [Func.wp, mag_pow_ui_raw, mag_pow_ui_raw_body]
  rw [wp_let_cmp_eq, wp_jnz]
  simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨fun he0 => ?_, fun heNz => ?_⟩
  · have he0N : e.toNat = 0 := by have := congrArg BitVec.toNat he0; exact this
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hOne (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
    dsimp only; wp_unfold
    exact hQ (some 1) m' (by rw [he0N]; simp [magPowOpt, magLe]) hm'
  · rw [wp_let_cmp_eq, wp_jnz]
    simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
    refine ⟨fun hx0 => ?_, fun hxNz => ?_⟩
    · have hvx := magWord_val_of_zero xe hx0
      have hePos : e.toNat ≠ 0 := fun h => heNz (BitVec.eq_of_toNat_eq h)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hZero (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold
      refine hQ (some 0) m' ?_ hm'
      rw [hvx]; simp only [magPowOpt, hePos, ↓reduceIte, magLe]
      cases h : e.toNat with
      | zero => exact absurd h hePos
      | succ k => rw [Rat.pow_succ, Rat.mul_zero]; exact Rat.le_refl
    · rw [wp_let_cmp_eq, wp_jnz]
      simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
      refine ⟨fun hxInf => ?_, fun hxNInf => ?_⟩
      · apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hInf (z, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
        dsimp only; wp_unfold
        exact hQ none m' (magLe_none _) hm'
      · rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
        -- while (e != 0): loop state tuple in decl order (er, am, ae, bm, be)
        refine wp_loop_group (fun k st ml =>
          (MagSlot z ⋆ R) ml ∧ MagWord.Wf st.2.1 st.2.2.1 ∧
          MagWord.Wf st.2.2.2.1 st.2.2.2.2.1 ∧
          magLe (magPowOpt (MagWord.val xm xe) e.toNat)
            (magMulOpt (MagWord.val st.2.1 st.2.2.1)
              (magPowOpt (MagWord.val st.2.2.2.1 st.2.2.2.2.1) st.1.toNat)) ∧
          k = st.1.toNat) ?_ ?_
        · rintro J _ ⟨er, am, ae, bm, be, ⟨⟩⟩ ml hBack ⟨hslot, hwfA, hwfB, hinv, rfl⟩
          dsimp only [Blocks.get_here] at hslot hwfA hwfB hinv ⊢
          rw [wp_let_cmp_eq, wp_jnz]
          simp only [Arg.val, evalBits_ne_bne, liftCmp, cast_eq, bne_iff_ne, bne_eq_false_iff_eq]
          refine ⟨fun herNz => ?_, fun her0 => ?_⟩
          · have herPos : 0 < er.toNat := by
              apply Nat.pos_of_ne_zero; intro h0; exact herNz (BitVec.eq_of_toNat_eq h0)
            have hstep := magPowOpt_step (MagWord.val bm be) herPos
            have hbitEq : (er &&& 1).toNat = er.toNat % 2 := by
              rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod]
            -- Step 1: if ((er & 1) != 0) am = am * bm
            refine wp_join_group (fun st m1 =>
              (MagSlot z ⋆ R) m1 ∧ MagWord.Wf st.1 st.2.1 ∧
              magLe (magMulOpt (MagWord.val am ae)
                (if er.toNat % 2 = 1 then MagWord.val bm be else some 1))
                (MagWord.val st.1 st.2.1)) ?_ ?_
            · rintro _ ⟨am1, ae1, ⟨⟩⟩ m1 ⟨hslot1, hwfA1, hleA1⟩
              dsimp only [Blocks.get_here] at hslot1 hwfA1 hleA1 ⊢
              rw [wp_let_lshr_eq]; dsimp only [Arg.val, lift2]
              let er' : BitVec 64 := er >>> ((1 : BitVec 64).toNat % 64)
              have her'N : er'.toNat = er.toNat / 2 := by
                dsimp only [er']
                rw [show ((1 : BitVec 64).toNat % 64) = 1 by decide, bv64_shr_toNat_eq]
              -- Step 2: if (er' != 0) bm = bm * bm
              refine wp_join_group (fun st m2 =>
                (MagSlot z ⋆ R) m2 ∧ MagWord.Wf st.1 st.2.1 ∧
                magLe (magPowOpt (magMulOpt (MagWord.val bm be) (MagWord.val bm be)) er'.toNat)
                  (magPowOpt (MagWord.val st.1 st.2.1) er'.toNat)) ?_ ?_
              · rintro _ ⟨bm1, be1, ⟨⟩⟩ m2 ⟨hslot2, hwfB1, hleB1⟩
                dsimp only [Blocks.get_here] at hslot2 hwfB1 hleB1 ⊢
                rw [wp_jump]
                refine hBack er'.toNat (er', am1, ae1, bm1, be1, ()) m2 (by dsimp only; omega)
                  ⟨hslot2, hwfA1, hwfB1, ?_, rfl⟩
                dsimp only
                have hnnA : ∀ q, MagWord.val am ae = some q → 0 ≤ q :=
                  fun _ h => magVal_nonneg hwfA h
                have hnnB : ∀ q, MagWord.val bm be = some q → 0 ≤ q :=
                  fun _ h => magVal_nonneg hwfB h
                have hnnA1 : ∀ q, MagWord.val am1 ae1 = some q → 0 ≤ q :=
                  fun _ h => magVal_nonneg hwfA1 h
                have hnnB1 : ∀ q, MagWord.val bm1 be1 = some q → 0 ≤ q :=
                  fun _ h => magVal_nonneg hwfB1 h
                have hnnBit : ∀ q, (if er.toNat % 2 = 1 then MagWord.val bm be else some 1) =
                    some q → 0 ≤ q := by
                  split
                  · exact hnnB
                  · intro q hq; cases hq; decide
                have hcomb : magLe
                    (magMulOpt (MagWord.val am ae) (magPowOpt (MagWord.val bm be) er.toNat))
                    (magMulOpt (MagWord.val am1 ae1)
                      (magPowOpt (MagWord.val bm1 be1) er'.toNat)) := by
                  rw [hstep, ← magMulOpt_assoc, ← her'N]
                  exact magMulOpt_mono
                    (magMulOpt_nonneg hnnA hnnBit)
                    (magPowOpt_nonneg (magMulOpt_nonneg hnnB hnnB) _)
                    hnnA1 (magPowOpt_nonneg hnnB1 _) hleA1 hleB1
                exact magLe_trans hinv hcomb
              · intro J2 hJ2
                rw [wp_let_cmp_eq, wp_jnz]
                simp only [Arg.val, evalBits_ne_bne, liftCmp, cast_eq,
                  bne_iff_ne, bne_eq_false_iff_eq]
                refine ⟨fun her'Nz => ?_, fun her'0 => ?_⟩
                · apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  refine hMul (z, bm, be, bm, be, ()) m1 _ X
                    ⟨R, hwfB, hwfB, hslot1, fun vb m2 hleB hm2 => ?_⟩
                  dsimp only
                  obtain ⟨bm1, be1, hwfB1, hvb, hldb0, hldb1, hslot2⟩ := magAt_load_pair hm2
                  refine ⟨bm1, hldb0, ?_⟩
                  dsimp only; rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
                  refine ⟨be1, hldb1, ?_⟩
                  dsimp only; rw [wp_jump]
                  rw [← hvb] at hleB
                  have hnnB : ∀ q, MagWord.val bm be = some q → 0 ≤ q :=
                    fun _ h => magVal_nonneg hwfB h
                  have hnnB1 : ∀ q, MagWord.val bm1 be1 = some q → 0 ≤ q :=
                    fun _ h => magVal_nonneg hwfB1 h
                  exact hJ2 (bm1, be1, ()) m2 ⟨hslot2, hwfB1,
                    magPowOpt_mono er'.toNat (magMulOpt_nonneg hnnB hnnB) hnnB1 hleB⟩
                · rw [wp_jump]
                  have her'0N : er'.toNat = 0 := by
                    have := congrArg BitVec.toNat her'0; exact this
                  exact hJ2 (bm, be, ()) m1
                    ⟨hslot1, hwfB, by rw [her'0N]; simp [magPowOpt, magLe]⟩
            · intro J1 hJ1
              rw [wp_let_and_eq, wp_let_cmp_eq, wp_jnz]
              simp only [Arg.val, evalBits_ne_bne, lift2, liftCmp, cast_eq,
                bne_iff_ne, bne_eq_false_iff_eq]
              refine ⟨fun hodd => ?_, fun heven => ?_⟩
              · have hmod1 : er.toNat % 2 = 1 := by
                  have hne : er.toNat % 2 ≠ 0 := by
                    intro h0; exact hodd (BitVec.eq_of_toNat_eq (by rw [hbitEq, h0]; rfl))
                  omega
                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                refine hMul (z, am, ae, bm, be, ()) ml _ X
                  ⟨R, hwfA, hwfB, hslot, fun va m1 hleA hm1 => ?_⟩
                dsimp only
                obtain ⟨am1, ae1, hwfA1, hva, hlda0, hlda1, hslot1⟩ := magAt_load_pair hm1
                refine ⟨am1, hlda0, ?_⟩
                dsimp only; rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
                refine ⟨ae1, hlda1, ?_⟩
                dsimp only; rw [wp_jump]
                rw [← hva] at hleA
                exact hJ1 (am1, ae1, ()) m1 ⟨hslot1, hwfA1, by simp [hmod1, hleA]⟩
              · have hmod0 : er.toNat % 2 = 0 := by
                  have := congrArg BitVec.toNat heven; rw [hbitEq] at this; exact this
                rw [wp_jump]
                exact hJ1 (am, ae, ()) ml ⟨hslot, hwfA, by
                  simp [hmod0, magMulOpt_one_right, magLe_refl]⟩
          · have her0N : er.toNat = 0 := by have := congrArg BitVec.toNat her0; exact this
            rw [her0N] at hinv; simp only [magPowOpt, ↓reduceIte, magMulOpt_one_right] at hinv
            obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair am ae hwfA hslot
            exact wp_mag_store_ret hok0 hok1 (hQ _ _ hinv hm')
        · intro J hJ; rw [wp_jump]
          have h1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
          have hwf1 : MagWord.Wf (536870912 : BitVec 64)
              (BitVec.signExtend 64 (1 : BitVec 32)) := by
            rw [h1]; exact magWord_wf_one
          have hval1 : MagWord.val (536870912 : BitVec 64)
              (BitVec.signExtend 64 (1 : BitVec 32)) = some 1 := by
            rw [h1]; exact magWord_val_one
          refine hJ e.toNat (e, 536870912, BitVec.signExtend 64 1, xm, xe, ()) m
            ⟨hm, hwf1, hwfx, ?_, rfl⟩
          dsimp only; rw [hval1, magMulOpt_one_left]; exact magLe_refl _

theorem mag_pow_ui_wp (Γ : Env)
    (hRaw : Γ.Has "mag_pow_ui_raw" magPowUiRawSpec) :
    ∀ xs m Q X, magPowUiSpec xs m Q X → Func.wp Γ mag_pow_ui.body xs m Q X := by
  rintro ⟨z, x, e, ⟨⟩⟩ m Q X ⟨xm, xe, R, hld0, hld1, hwfx, hm, hQ⟩
  dsimp only [Func.wp, mag_pow_ui, mag_pow_ui_body]
  refine ⟨xm, hld0, ?_⟩
  dsimp only; rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  refine ⟨xe, hld1, ?_⟩
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hRaw (z, xm, xe, e, ()) m _ X ⟨R, hwfx, hm, fun vz m' hle hm' => ?_⟩
  dsimp only; wp_unfold; exact hQ vz m' hle hm'

theorem mag_geom_series_wp (Γ : Env)
    (hZero : Γ.Has "mag_zero" magZeroSpec)
    (hOne : Γ.Has "mag_one" magOneSpec)
    (hInf : Γ.Has "mag_inf" magInfSpec)
    (hSub : Γ.Has "mag_sub_lower_raw" magSubLowerRawSpec)
    (hPow : Γ.Has "mag_pow_ui_raw" magPowUiRawSpec)
    (hDiv : Γ.Has "mag_div_raw" magDivRawSpec) :
    ∀ xs m Q X, magGeomSeriesSpec xs m Q X → Func.wp Γ mag_geom_series.body xs m Q X := by
  rintro ⟨res, x, n, ⟨⟩⟩ m Q X ⟨xm, xe, R, hld0, hld1, hwfx, hm, hQ⟩
  dsimp only [Func.wp, mag_geom_series, mag_geom_series_body]
  refine ⟨xm, hld0, ?_⟩
  dsimp only; rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
  refine ⟨xe, hld1, ?_⟩
  dsimp only
  rw [wp_let_cmp_eq, wp_jnz]
  simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨fun hx0 => ?_, fun hxNz => ?_⟩
  · have hvx := magWord_val_of_zero xe hx0
    refine wp_join_group (fun _ m' => Q () m') ?_ ?_
    · rintro _ ⟨⟩ m' hq; dsimp only [Blocks.get_here]; wp_unfold; exact hq
    · intro J0 hJ0
      rw [wp_let_cmp_eq, wp_jnz]
      simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
      refine ⟨fun hn0 => ?_, fun hnNz => ?_⟩
      · have hn0N : n.toNat = 0 := by have := congrArg BitVec.toNat hn0; exact this
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hOne (res, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
        dsimp only; rw [wp_jump]
        exact hJ0 () m' (hQ (some 1) m' (by rw [hvx, hn0N]; simp [magGeomOpt, magLe]) hm')
      · have hnPos : n.toNat ≠ 0 := fun h => hnNz (BitVec.eq_of_toNat_eq h)
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hZero (res, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
        dsimp only; rw [wp_jump]
        exact hJ0 () m' (hQ (some 0) m' (by rw [hvx]; simp [magGeomOpt, hnPos, magLe]) hm')
  · refine wp_join_group (fun _ m' => m = m') ?_ ?_
    · rintro _ ⟨⟩ m' rfl
      dsimp only [Blocks.get_here]
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hInf (res, ()) m _ X ⟨R, hm, fun m' hm' => ?_⟩
      dsimp only; wp_unfold; exact hQ none m' (magLe_none _) hm'
    · intro Ji hJi
      rw [wp_let_cmp_eq, wp_jnz]
      simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
      refine ⟨fun _ => by rw [wp_jump]; exact hJi () m rfl, fun hxNInf => ?_⟩
      rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
      rw [wp_let_cmp_eq, wp_jnz]
      simp only [Arg.val, evalBits_sge_eq, liftCmp, cast_eq]
      refine ⟨fun _ => by rw [wp_jump]; exact hJi () m rfl, fun hlt1 => ?_⟩
      obtain ⟨hxl, hxh, _, _, hvx⟩ := magWord_norm_of_ne hwfx hxNInf hxNz
      have hxeLe0 : xe.toInt ≤ 0 := by
        have := bv64_sle_false_iff.mp hlt1; rw [bv64_sext32_one_toInt] at this; omega
      have hxPos : 0 < dyadicVal (xm.toNat : Int) (xe.toInt - 30) :=
        magVal_pos_of_norm (exp := xe) hxl hxh
      have hxLt1 : dyadicVal (xm.toNat : Int) (xe.toInt - 30) < 1 :=
        (mag_lt_one_iff_exp_le_zero hxl hxh).mpr hxeLe0
      have hxNe0 : dyadicVal (xm.toNat : Int) (xe.toInt - 30) ≠ 0 := Rat.ne_of_gt hxPos
      rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
      have h1Eq : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      have hwf1 : MagWord.Wf (536870912 : BitVec 64)
          (BitVec.signExtend 64 (1 : BitVec 32)) := by rw [h1Eq]; exact magWord_wf_one
      have hval1 : MagWord.val (536870912 : BitVec 64)
          (BitVec.signExtend 64 (1 : BitVec 32)) = some 1 := by rw [h1Eq]; exact magWord_val_one
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hSub (res, 536870912, BitVec.signExtend 64 1, xm, xe, ()) m _ X
        ⟨R, hwf1, hwfx, hm, fun vd m1 hleD hm1 => ?_⟩
      dsimp only
      obtain ⟨dm, de, hwfD, hvd, hldd0, hldd1, hslot1⟩ := magAt_load_pair hm1
      refine ⟨dm, hldd0, ?_⟩
      dsimp only; rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
      refine ⟨de, hldd1, ?_⟩
      dsimp only
      rw [wp_let_cmp_eq, wp_jnz]
      simp only [Arg.val, evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
      refine ⟨fun hdm0 => ?_, fun hdmNz => ?_⟩
      · apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hInf (res, ()) m1 _ X ⟨R, hslot1, fun m2 hm2 => ?_⟩
        dsimp only; wp_unfold; exact hQ none m2 (magLe_none _) hm2
      · rw [hval1, hvx] at hleD
        have hdVal : ∃ qd : Rat, vd = some qd ∧ 0 < qd ∧
            qd ≤ 1 - dyadicVal (xm.toNat : Int) (xe.toInt - 30) := by
          cases hvdE : vd with
          | none =>
            rw [hvdE] at hleD; simp [magSubLowerOpt, magLe] at hleD
          | some qd =>
            have hqLe : qd ≤ max 0 (1 - dyadicVal (xm.toNat : Int) (xe.toInt - 30)) := by
              rw [hvdE] at hleD; simpa [magSubLowerOpt, magLe] using hleD
            have hmaxEq : max (0 : Rat) (1 - dyadicVal (xm.toNat : Int) (xe.toInt - 30)) =
                1 - dyadicVal (xm.toNat : Int) (xe.toInt - 30) := by
              have h0 : 0 ≤ 1 - dyadicVal (xm.toNat : Int) (xe.toInt - 30) := by
                have := Rat.le_of_lt hxLt1; grind
              change (if (0 : Rat) ≤ 1 - _ then 1 - _ else 0) = _
              simp [h0]
            have hqdNe : qd ≠ 0 := fun h0 =>
              hdmNz ((magWord_val_is_zero_iff hwfD).mp (hvd.trans (hvdE.trans (by rw [h0]))))
            have hqdNn : 0 ≤ qd := magVal_nonneg hwfD (hvd.trans hvdE)
            exact ⟨qd, rfl, Rat.lt_of_le_of_ne hqdNn (Ne.symm hqdNe), hmaxEq ▸ hqLe⟩
        obtain ⟨qd, hvdS, hqdPos, hqdLe⟩ := hdVal
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hPow (res, xm, xe, n, ()) m1 _ X ⟨R, hwfx, hslot1, fun vn m2 hleN hm2 => ?_⟩
        dsimp only
        obtain ⟨nm, ne, hwfN, hvn, hldn0, hldn1, hslot2⟩ := magAt_load_pair hm2
        refine ⟨nm, hldn0, ?_⟩
        dsimp only; rw [wp_let_add_eq]; dsimp only [Arg.val, lift2]
        refine ⟨ne, hldn1, ?_⟩
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hDiv (res, nm, ne, dm, de, ()) m2 _ X
          ⟨R, hwfN, hwfD, hslot2, fun vz m3 hleZ hm3 => ?_⟩
        dsimp only; wp_unfold
        refine hQ vz m3 ?_ hm3
        rw [hvx]; simp only [magGeomOpt, hxNe0, hxLt1, ↓reduceIte]
        rw [hvn, hvd, hvdS] at hleZ
        rw [hvx] at hleN
        have hpowLe : magLe (some (dyadicVal (xm.toNat : Int) (xe.toInt - 30) ^ n.toNat)) vn := by
          by_cases hn0 : n.toNat = 0
          · rw [hn0] at hleN ⊢; simpa [magPowOpt, Rat.pow_zero] using hleN
          · simpa [magPowOpt, hn0] using hleN
        exact magLe_trans
          (magGeom_of_bounds (Rat.le_of_lt hxPos) hxLt1 hqdPos hqdLe hpowLe) hleZ

/-! ## 4. Closed Whole-Module Soundness (`flintMagMod_ok`, `30` Fns, `<= std3`) -/

theorem flintMagMod_checkAcyclic : flintMagMod.checkAcyclic = true := by decide

private theorem flintMag_allFns_wf : AllFns Fn.Wf flintMagMod.fns := by
  simp only [flintMagMod, flintMag_fns, AllFns]
  exact ⟨mag_zero_wf, mag_one_wf, mag_inf_wf, mag_is_zero_wf, mag_is_inf_wf, mag_is_finite_wf,
    mag_set_wf, mag_norm_u64_up_wf, mag_norm_u64_down_wf, mag_set_ui_wf, mag_set_ui_2exp_si_wf,
    mag_set_ui_lower_wf, mag_cmp_wf, mag_max_wf, mag_min_wf, mag_mul_2exp_si_wf, mag_add_raw_wf,
    mag_add_wf, mag_add_ui_2exp_si_wf, mag_sub_lower_raw_wf, mag_sub_lower_wf, mag_mul_raw_wf,
    mag_mul_wf, mag_div_raw_wf, mag_div_wf, mag_isqrt_ceil_wf, mag_sqrt_wf, mag_pow_ui_raw_wf,
    mag_pow_ui_wf, mag_geom_series_wf, trivial⟩

private theorem flintMagSpecs_sigs :
    flintMagSpecs.map (fun e => (e.name, e.as, e.rs)) =
      flintMagMod.fns.map (fun f => (f.name, f.as, f.rs)) := rfl

/-- Closed whole-module FrameCalc soundness for all `30` FLINT / Arb `mag` C0 functions
(`<= std3`, `0` externs, `0` exits, acyclic). -/
theorem flintMagMod_ok : ModuleOk flintMagEnv flintMagMod := by
  refine ModuleOk.ofCanonicalSigs flintMagMod_checkAcyclic flintMag_allFns_wf
    flintMagSpecs_sigs (fun Γ hSat => ?_)
  have hZero : Γ.Has "mag_zero" magZeroSpec :=
    hSat.has (e := ⟨"mag_zero", [i64], [], magZeroSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hOne : Γ.Has "mag_one" magOneSpec :=
    hSat.has (e := ⟨"mag_one", [i64], [], magOneSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hInf : Γ.Has "mag_inf" magInfSpec :=
    hSat.has (e := ⟨"mag_inf", [i64], [], magInfSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hSet : Γ.Has "mag_set" magSetSpec :=
    hSat.has (e := ⟨"mag_set", [i64, i64], [], magSetSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hNormUp : Γ.Has "mag_norm_u64_up" magNormU64UpSpec :=
    hSat.has (e := ⟨"mag_norm_u64_up", [i64, i64, i64], [], magNormU64UpSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hNormDown : Γ.Has "mag_norm_u64_down" magNormU64DownSpec :=
    hSat.has (e := ⟨"mag_norm_u64_down", [i64, i64, i64], [], magNormU64DownSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hSetUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec :=
    hSat.has (e := ⟨"mag_set_ui_2exp_si", [i64, i64, i64], [], magSetUi2ExpSiSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hCmp : Γ.Has "mag_cmp" magCmpSpec :=
    hSat.has (e := ⟨"mag_cmp", [i64, i64], [i64], magCmpSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hAddRaw : Γ.Has "mag_add_raw" magAddRawSpec :=
    hSat.has (e := ⟨"mag_add_raw", [i64, i64, i64, i64, i64], [], magAddRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hSubRaw : Γ.Has "mag_sub_lower_raw" magSubLowerRawSpec :=
    hSat.has (e := ⟨"mag_sub_lower_raw", [i64, i64, i64, i64, i64], [], magSubLowerRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMulRaw : Γ.Has "mag_mul_raw" magMulRawSpec :=
    hSat.has (e := ⟨"mag_mul_raw", [i64, i64, i64, i64, i64], [], magMulRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hDivRaw : Γ.Has "mag_div_raw" magDivRawSpec :=
    hSat.has (e := ⟨"mag_div_raw", [i64, i64, i64, i64, i64], [], magDivRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hIsqrt : Γ.Has "mag_isqrt_ceil" magIsqrtCeilSpec :=
    hSat.has (e := ⟨"mag_isqrt_ceil", [i64], [i64], magIsqrtCeilSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hPowRaw : Γ.Has "mag_pow_ui_raw" magPowUiRawSpec :=
    hSat.has (e := ⟨"mag_pow_ui_raw", [i64, i64, i64, i64], [], magPowUiRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  simp only [TableImpl, flintMagMod, flintMag_fns, flintMagSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, mag_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_one_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_inf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_is_inf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_is_finite_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_norm_u64_up_wp Γ hZero hInf⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_norm_u64_down_wp Γ hZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_wp Γ hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_2exp_si_wp Γ hZero hInf hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_lower_wp Γ hNormDown⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_max_wp Γ hCmp hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_min_wp Γ hCmp hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_mul_2exp_si_wp Γ hZero hInf⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_add_raw_wp Γ hInf hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_add_wp Γ hAddRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_add_ui_2exp_si_wp Γ hSetUi2Exp hAddRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sub_lower_raw_wp Γ hZero hInf hNormDown⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sub_lower_wp Γ hSubRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_mul_raw_wp Γ hZero hInf hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_mul_wp Γ hMulRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_div_raw_wp Γ hZero hInf hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_div_wp Γ hDivRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_isqrt_ceil_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sqrt_wp Γ hZero hInf hIsqrt hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_pow_ui_raw_wp Γ hZero hOne hInf hMulRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_pow_ui_wp Γ hPowRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_geom_series_wp Γ hZero hOne hInf hSubRaw hPowRaw hDivRaw⟩,
    trivial⟩

#assert_std3 flintMagMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
