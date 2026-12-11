/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for `ca_sqrt_denest_nf`, `ca_sqrt`, `ca_abs` (`CaSqrtExt.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fns 41–43 of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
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
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Shared Algebraic & Heap Helpers -/

private theorem bigInt_denotes_zero_iff_se {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro heq; subst heq; exact bigInt_denotes_one_eq_zero hd
  · intro hz; subst hz
    rcases hd with ⟨_, heq⟩ | ⟨hni, _⟩
    · rw [heq]; unfold encodeInline; decide
    · exact absurd (by unfold isInlineInt; omega) hni

private theorem cmpInt64_eq_zero_iff_se {a b : Int} : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64; split
  · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
  · split
    · exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem bigRat_mkNorm_eq_ofRat (zn zd : Int) (hzd : zd ≠ 0) :
    BigRat.mkNorm zn zd hzd = BigRat.ofRat ((zn : Rat) / (zd : Rat)) := by
  let n' : Int := if zd < 0 then -zn else zn
  let d' : Nat := zd.natAbs
  let g : Nat := Nat.gcd n'.natAbs d'
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hzd)
  have hgn : (g : Int) ∣ n' :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  have hgd : g ∣ d' := Nat.gcd_dvd_right _ _
  have hmul1 : n'.tdiv (g : Int) * (g : Int) = n' := by
    have := Int.tdiv_mul_cancel_of_dvd hgn; simpa [Int.mul_comm] using this
  have hmul2 : (d' / g) * g = d' := Nat.div_mul_cancel hgd
  have hmul : (BigRat.mkNorm zn zd hzd).num * zd = zn * ((BigRat.mkNorm zn zd hzd).den : Int) := by
    change n'.tdiv (g : Int) * zd = zn * ((d' / g : Nat) : Int)
    have h1 : n'.tdiv (g : Int) * (d' : Int) = n' * ((d' / g : Nat) : Int) := by
      have hgNe : (g : Int) ≠ 0 := by omega
      apply Int.eq_of_mul_eq_mul_right hgNe
      calc n'.tdiv (g : Int) * (d' : Int) * (g : Int)
          = (n'.tdiv (g : Int) * (g : Int)) * (d' : Int) := by grind
        _ = n' * (d' : Int) := by rw [hmul1]
        _ = n' * (((d' / g) * g : Nat) : Int) := by rw [hmul2]
        _ = n' * ((d' / g : Nat) : Int) * (g : Int) := by rw [Int.natCast_mul]; grind
    by_cases hlt : zd < 0
    · have hnd : n' = -zn := by simp [n', hlt]
      have hdd : (d' : Int) = -zd := by dsimp only [d']; omega
      rw [hnd, hdd] at h1; rw [hnd]; grind
    · have hnd : n' = zn := by simp [n', hlt]
      have hdd : (d' : Int) = zd := by dsimp only [d']; omega
      rw [hnd, hdd] at h1; rw [hnd]; exact h1
  have hq : ((BigRat.mkNorm zn zd hzd).num : Rat) / ((BigRat.mkNorm zn zd hzd).den : Rat) =
      (zn : Rat) / (zd : Rat) := by
    have hd1 : ((BigRat.mkNorm zn zd hzd).den : Rat) ≠ 0 := by
      have := Rat.natCast_pos.mpr (BigRat.mkNorm zn zd hzd).den_pos; grind
    have hd2 : (zd : Rat) ≠ 0 := by
      intro h; rw [← Rat.intCast_zero] at h; exact hzd (Rat.intCast_inj.mp h)
    have hm : ((BigRat.mkNorm zn zd hzd).num : Rat) * (zd : Rat) =
        (zn : Rat) * ((BigRat.mkNorm zn zd hzd).den : Rat) := by
      have := congrArg (fun x : Int => (x : Rat)) hmul
      simpa only [Rat.intCast_mul, Rat.intCast_natCast] using this
    rw [Rat.div_def, Rat.div_def]; grind
  let r : Rat := (BigRat.mkNorm zn zd hzd).toRat
  have hrEq : r = (zn : Rat) / (zd : Rat) := by
    have h1 : r = (r.num : Rat) / (r.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    rw [h1]; exact hq
  apply BigRat.ext
  · change r.num = (BigRat.ofRat ((zn : Rat) / (zd : Rat))).num
    rw [← hrEq]; rfl
  · change r.den = (BigRat.ofRat ((zn : Rat) / (zd : Rat))).den
    rw [← hrEq]; rfl

private theorem rat_lt_zero_iff_num {q : Rat} : q < 0 ↔ q.num < 0 := by
  have hqEq : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hdPos : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
  constructor
  · intro hlt
    by_cases hge : 0 ≤ q.num
    · exfalso
      have hnn : (0 : Rat) ≤ q := by
        rw [hqEq, Rat.div_def]
        exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hge) (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
      grind
    · omega
  · intro hlt
    rw [hqEq, Rat.div_def]
    have h1 : (q.num : Rat) < 0 := by simpa using Rat.intCast_lt_intCast.mpr hlt
    have h2 := Rat.mul_pos (show (0 : Rat) < -(q.num : Rat) by grind) (Rat.inv_pos.mpr hdPos)
    grind

private theorem rat_eq_zero_iff_num {q : Rat} : q = 0 ↔ q.num = 0 := by
  constructor
  · intro h; subst h; rfl
  · intro h
    have hd1 : q.den = 1 := by have hr := q.reduced; rw [h] at hr; simpa using hr
    exact Rat.ext h hd1

private theorem bigRatAtRat_to_reads {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (BigRat.AtRat st p q ⋆ R) m) :
    BigRatReads st m p q := by
  obtain ⟨m1, _, rfl, hd, h1, _⟩ := sep_iff.mp h
  exact ⟨m1, memSub_union_left hd, h1⟩

private theorem bigRatAtRat_load_num {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (BigRat.AtRat st p q ⋆ R) m) :
    ∃ qnH : BitVec 64, loadVal m i64 p = some qnH ∧ BigInt.Denotes st qnH q.num := by
  obtain ⟨m1, m2, rfl, hd, ⟨qn, qd, hc, hn, _⟩, _⟩ := sep_iff.mp h
  exact ⟨qn, loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (by framecalc using hc)), hn⟩

private theorem bigRatAtRat_ne_of_sep {st : PoolState} {p1 p2 : BitVec 64} {q1 q2 : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.AtRat st p1 q1 ⋆ BigRat.AtRat st p2 q2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, ⟨qn1, _, hc1, _, _⟩, h2⟩ := sep_iff.mp
    (by framecalc using h : (BigRat.AtRat st p1 q1 ⋆ (BigRat.AtRat st p1 q2 ⋆ R)) m)
  obtain ⟨m2a, m2b, rfl, hd2, ⟨qn2, _, hc2, _, _⟩, _⟩ := sep_iff.mp h2
  have hm1 : p1 ∈ m1 := by
    have hv := loadVal_cell64 (by framecalc using hc1 : (cell64 p1 qn1 ⋆ _) m1)
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  have hm2 : p1 ∈ m2a.union m2b := by
    have hv := loadVal_of_memSub (memSub_union_left hd2)
      (loadVal_cell64 (by framecalc using hc2 : (cell64 p1 qn2 ⋆ _) m2a))
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  exact (eq_empty_iff_forall_not_mem.mp hd p1) (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hm2⟩)

private theorem bigRatSlot_ne_atRat {st : PoolState} {p1 p2 : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.Slot p1 ⋆ BigRat.AtRat st p2 q ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, ⟨w0, _, hc1⟩, h2⟩ := sep_iff.mp
    (by framecalc using h : (BigRat.Slot p1 ⋆ (BigRat.AtRat st p1 q ⋆ R)) m)
  obtain ⟨m2a, m2b, rfl, hd2, ⟨qn2, _, hc2, _, _⟩, _⟩ := sep_iff.mp h2
  have hm1 : p1 ∈ m1 := by
    have hv := loadVal_cell64 (by framecalc using hc1 : (cell64 p1 w0 ⋆ _) m1)
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  have hm2 : p1 ∈ m2a.union m2b := by
    have hv := loadVal_of_memSub (memSub_union_left hd2)
      (loadVal_cell64 (by framecalc using hc2 : (cell64 p1 qn2 ⋆ _) m2a))
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  exact (eq_empty_iff_forall_not_mem.mp hd p1) (by rw [inter_eq, mem_inter_iff]; exact ⟨hm1, hm2⟩)

private theorem caFieldArrayAt_split_se {st : PoolState} {p : BitVec 64} {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaFieldArrayAt] at h1
  exact ⟨_, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0⟩

private theorem caExtArrayAt_split_se {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ F) m := by
  have hsp : es = es.take i ++ (es[i]'hi) :: es.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaExtArrayAt] at h1
  exact ⟨_, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0⟩

private theorem bv64_mul_96_se (n : Nat) :
    BitVec.ofNat 64 n * 96 = BitVec.ofNat 64 (96 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96 : BitVec 64).toNat = 96 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem bv64_mul_224_se (n : Nat) :
    BitVec.ofNat 64 n * 224 = BitVec.ofNat 64 (224 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (224 : BitVec 64).toNat = 224 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem caBrBin_disj_pre {poolPtr out a b : BitVec 64} {st : PoolState}
    {qa qb : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BiPool.At poolPtr st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
           BigRat.AtRat st b qb ⋆ R) m) :
    ((if out = a then if out = b then fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0
      else BigRat.AtRat st out qa
     else if out = b then BigRat.AtRat st out qb else BigRat.Slot out) ⋆ BiPool.At poolPtr st ⋆
     (fun mR => (out ≠ a → BigRatReads st mR a qa) ∧ (out ≠ b → BigRatReads st mR b qb) ∧
       (BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ R) mR)) m := by
  have hneA : out ≠ a :=
    bigRatSlot_ne_atRat (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ _) m)
  have hneB : out ≠ b :=
    bigRatSlot_ne_atRat (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st b qb ⋆ _) m)
  simp only [hneA, hneB, ↓reduceIte]
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp (by framecalc using hm :
    ((BigRat.Slot out ⋆ BiPool.At poolPtr st) ⋆
      (BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ R)) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hd, hL,
    ⟨fun _ => bigRatAtRat_to_reads (R := BigRat.AtRat st b qb ⋆ R) (by framecalc using hR),
     fun _ => bigRatAtRat_to_reads (R := BigRat.AtRat st a qa ⋆ R) (by framecalc using hR), hR⟩⟩

private theorem caBrBin_same_pre {poolPtr out b : BitVec 64} {st : PoolState}
    {qa qb : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BiPool.At poolPtr st ⋆ BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ R) m) :
    ((if out = out then if out = b then fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0
      else BigRat.AtRat st out qa
     else if out = b then BigRat.AtRat st out qb else BigRat.Slot out) ⋆ BiPool.At poolPtr st ⋆
     (fun mR => (out ≠ out → BigRatReads st mR out qa) ∧ (out ≠ b → BigRatReads st mR b qb) ∧
       (BigRat.AtRat st b qb ⋆ R) mR)) m := by
  have hneB : out ≠ b :=
    bigRatAtRat_ne_of_sep
      (by framecalc using hm : (BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ _) m)
  simp only [hneB, ↓reduceIte]
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp (by framecalc using hm :
    ((BigRat.AtRat st out qa ⋆ BiPool.At poolPtr st) ⋆ (BigRat.AtRat st b qb ⋆ R)) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hd, hL,
    ⟨fun h => absurd rfl h, fun _ => bigRatAtRat_to_reads (R := R) hR, hR⟩⟩

private theorem caBrBin_sq_pre {poolPtr out a : BitVec 64} {st : PoolState}
    {qa : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BiPool.At poolPtr st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m) :
    ((if out = a then if out = a then fun m0 => qa = qa ∧ BigRat.AtRat st out qa m0
      else BigRat.AtRat st out qa
     else if out = a then BigRat.AtRat st out qa else BigRat.Slot out) ⋆ BiPool.At poolPtr st ⋆
     (fun mR => (out ≠ a → BigRatReads st mR a qa) ∧ (out ≠ a → BigRatReads st mR a qa) ∧
       (BigRat.AtRat st a qa ⋆ R) mR)) m := by
  have hneA : out ≠ a :=
    bigRatSlot_ne_atRat (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ _) m)
  simp only [hneA, ↓reduceIte]
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp (by framecalc using hm :
    ((BigRat.Slot out ⋆ BiPool.At poolPtr st) ⋆ (BigRat.AtRat st a qa ⋆ R)) m)
  exact sep_iff.mpr ⟨mL, mR, hu, hd, hL,
    ⟨fun _ => bigRatAtRat_to_reads (R := R) hR,
     fun _ => bigRatAtRat_to_reads (R := R) hR, hR⟩⟩

private theorem caSqrtDenest_quad_principal {a b c d : Rat}
    (hd : 0 ≤ d) (ha : 0 < a) (hc : 0 ≤ c) (hamc : 0 ≤ (a - c) / 2)
    (hnorm : c * c = a * a - d * (b * b)) :
    let u := cSqrt (CReal.ofRat ((a + c) / 2))
    let v := cSqrt (CReal.ofRat ((a - c) / 2))
    let w : CReal := if b < 0 then u - v else u + v
    (w, 0) = caComplexSqrt (CReal.ofRat a + CReal.ofRat b * cSqrt (CReal.ofRat d), 0) := by
  intro u v w
  have hu_ge_v : v ≤ u := by
    have hle : CReal.ofRat ((a - c) / 2) ≤ CReal.ofRat ((a + c) / 2) :=
      (CReal.ofRat_le_iff _ _).mpr (by grind)
    have hnn1 : (0 : CReal) ≤ CReal.ofRat ((a - c) / 2) := (CReal.ofRat_le_iff 0 _).mpr hamc
    have hnn2 : (0 : CReal) ≤ CReal.ofRat ((a + c) / 2) := (CReal.ofRat_le_iff 0 _).mpr (by grind)
    rcases CReal.le_total v u with h | h
    · exact h
    · have hsq : u * u ≤ v * v :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h (cSqrt_nonneg _))
          (CReal.mul_le_mul_of_nonneg_right h (cSqrt_nonneg _))
      rw [cSqrt_mul_self hnn1, cSqrt_mul_self hnn2] at hsq
      have heq := CReal.le_antisymm hle hsq
      have : u = v := CReal.eq_of_sq_eq (cSqrt_nonneg _) (cSqrt_nonneg _)
        (by rw [cSqrt_mul_self hnn2, cSqrt_mul_self hnn1, heq])
      rw [this]; exact CReal.le_refl _
  have hw_nn : 0 ≤ w := by
    dsimp only [w]; split
    · grind
    · exact CReal.add_nonneg (cSqrt_nonneg _) (cSqrt_nonneg _)
  have hw_sq : w * w = CReal.ofRat a + CReal.ofRat b * cSqrt (CReal.ofRat d) := by
    by_cases hd0 : d = 0
    · subst hd0
      have hcEq : c = a := by
        have h1 : (c - a) * (c + a) = 0 := by grind
        grind
      have hdZero : cSqrt (CReal.ofRat 0) = 0 :=
        CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
          (by rw [cSqrt_mul_self (by rw [CReal.ofRat_zero]; exact CReal.le_refl _),
            CReal.ofRat_zero, CReal.zero_mul])
      have hv0 : v = 0 := by
        dsimp only [v]; rw [hcEq, show (a - a) / 2 = 0 by grind]; exact hdZero
      have hu2 : u * u = CReal.ofRat a := by
        dsimp only [u]; rw [hcEq, show (a + a) / 2 = a by grind]
        exact cSqrt_mul_self ((CReal.ofRat_le_iff 0 a).mpr (by grind))
      rw [hdZero]; dsimp only [w]; rw [hv0]; split <;> grind
    · exact caSqrt_denest_quad_sq (by grind) ha hc hamc hnorm
  have hrad_nn : 0 ≤ CReal.ofRat a + CReal.ofRat b * cSqrt (CReal.ofRat d) := by
    rw [← hw_sq]; exact CReal.mul_nonneg hw_nn hw_nn
  rw [caComplexSqrt_real_nonneg hrad_nn]
  congr 1
  exact CReal.eq_of_sq_eq hw_nn (cSqrt_nonneg _) (by rw [hw_sq, cSqrt_mul_self hrad_nn])

/-! ## 2. `ca_sqrt_denest_nf_wp` (Fn 41) -/


private abbrev caSqrtDenestCase1Expr
    (poolPtr arenaPtr ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64) : Expr Val Cont [i64] :=
  (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
     (Arg.var poolPtr, Arg.var hpP, Arg.var cP, Arg.var aP, ()) fun p1 =>
   .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p1.1, Arg.imm 0, ()) } fun pb1 =>
   .jnz (Arg.var pb1.1) (.ret (Arg.imm 0, ()))
     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var poolPtr, Arg.var hpP, Arg.var hpP, Arg.var twoP, ()) fun p2 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p2.1, Arg.imm 0, ()) } fun pb2 =>
      .jnz (Arg.var pb2.1) (.ret (Arg.imm 0, ()))
        (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
           (Arg.var poolPtr, Arg.var hmP, Arg.var cP, Arg.var aP, ()) fun p3 =>
         .let_
           { code := .cmp .eq i64 .bool rfl, args := (Arg.var p3.1, Arg.imm 0, ()) } fun pb3 =>
         .jnz (Arg.var pb3.1) (.ret (Arg.imm 0, ()))
           (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
              (Arg.var poolPtr, Arg.var hmP, Arg.var hmP, Arg.var twoP, ()) fun p4 =>
            .let_
              { code := .cmp .eq i64 .bool rfl, args := (Arg.var p4.1, Arg.imm 0, ()) }
                fun pb4 =>
            .jnz (Arg.var pb4.1) (.ret (Arg.imm 0, ()))
              (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                 (Arg.var arenaPtr, Arg.imm 144, ()) fun uP =>
               .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                 (Arg.var arenaPtr, Arg.imm 144, ()) fun vP =>
               .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                 (Arg.var arenaPtr, Arg.imm 144, ()) fun icP =>
               .let_
                 { code := .cmp .eq i64 .bool rfl, args := (Arg.var uP.1, Arg.imm 0, ()) }
                   fun bu =>
               .jnz (Arg.var bu.1) (.ret (Arg.imm 0, ()))
                 (.let_
                   { code := .cmp .eq i64 .bool rfl, args := (Arg.var vP.1, Arg.imm 0, ()) }
                     fun bv =>
                  .jnz (Arg.var bv.1) (.ret (Arg.imm 0, ()))
                    (.let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var icP.1, Arg.imm 0, ()) }
                        fun bic =>
                     .jnz (Arg.var bic.1) (.ret (Arg.imm 0, ()))
                       (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
                          (Arg.var ctx, Arg.var uP.1, Arg.var hpP, ()) fun rU =>
                        .let_
                          { code := .cmp .eq i64 .bool rfl, args :=
                            (Arg.var rU.1, Arg.imm 0, ()) } fun bU =>
                        .jnz (Arg.var bU.1) (.ret (Arg.imm 0, ()))
                          (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
                             (Arg.var ctx, Arg.var vP.1, Arg.var hmP, ()) fun rV =>
                           .let_
                             { code := .cmp .eq i64 .bool rfl, args :=
                               (Arg.var rV.1, Arg.imm 0, ()) } fun bV =>
                           .jnz (Arg.var bV.1) (.ret (Arg.imm 0, ()))
                             (.call (as := [i64, i64]) (bs := [i64]) "ca_i"
                                (Arg.var ctx, Arg.var icP.1, ()) fun rI =>
                              .let_
                                { code := .cmp .eq i64 .bool rfl, args :=
                                  (Arg.var rI.1, Arg.imm 0, ()) } fun bI =>
                              .jnz (Arg.var bI.1) (.ret (Arg.imm 0, ()))
                                (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                                   (Arg.var ctx, Arg.var vP.1, Arg.var vP.1, Arg.var icP.1, ())
                                     fun rM =>
                                 .let_
                                   { code := .cmp .eq i64 .bool rfl, args :=
                                     (Arg.var rM.1, Arg.imm 0, ()) } fun bM =>
                                 .jnz (Arg.var bM.1) (.ret (Arg.imm 0, ()))
                                   (.group (sig := [[]]) (fun _Js =>
                                     Blocks.cons (fun _ =>
                                       .call (as := [i64, i64, i64])
                                         (bs := [i64]) "ca_certify_sqrt_sign"
                                         (Arg.var ctx, Arg.var resPtr, Arg.var xPtr, ())
                                           fun rC =>
                                       .ret (Arg.var rC.1, ())) Blocks.nil)
                                    fun Jcert =>
                                    .load i64 (Arg.var bP) fun bNum =>
                                    .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
                                      (Arg.var poolPtr, Arg.var bNum, ()) fun rNeg =>
                                    .let_
                                      { code := .cmp .ne i64 .bool rfl, args :=
                                        (Arg.var rNeg.1, Arg.imm 0, ()) } fun bNeg =>
                                    .jnz (Arg.var bNeg.1)
                                      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_sub"
                                         (Arg.var ctx, Arg.var resPtr, Arg.var uP.1,
                                           Arg.var vP.1, ()) fun rS =>
                                       .let_
                                         { code := .cmp .eq i64 .bool rfl, args :=
                                           (Arg.var rS.1, Arg.imm 0, ()) } fun bS =>
                                       .jnz (Arg.var bS.1) (.ret (Arg.imm 0, ()))
                                         (.jump Jcert.1 ()))
                                      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
                                         (Arg.var ctx, Arg.var resPtr, Arg.var uP.1,
                                           Arg.var vP.1, ()) fun rA =>
                                       .let_
                                         { code := .cmp .eq i64 .bool rfl, args :=
                                           (Arg.var rA.1, Arg.imm 0, ()) } fun bA =>
                                       .jnz (Arg.var bA.1) (.ret (Arg.imm 0, ()))
                                         (.jump Jcert.1 ()))))))))))))))

private abbrev caSqrtDenestCase2Expr
    (poolPtr arenaPtr ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64) : Expr Val Cont [i64] :=
  (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
     (Arg.var poolPtr, Arg.var hpP, Arg.var aP, Arg.var cP, ()) fun p1 =>
   .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p1.1, Arg.imm 0, ()) } fun pb1 =>
   .jnz (Arg.var pb1.1) (.ret (Arg.imm 0, ()))
     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var poolPtr, Arg.var hpP, Arg.var hpP, Arg.var twoP, ()) fun p2 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p2.1, Arg.imm 0, ()) } fun pb2 =>
      .jnz (Arg.var pb2.1) (.ret (Arg.imm 0, ()))
        (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
           (Arg.var poolPtr, Arg.var hmP, Arg.var aP, Arg.var cP, ()) fun p3 =>
         .let_
           { code := .cmp .eq i64 .bool rfl, args := (Arg.var p3.1, Arg.imm 0, ()) } fun pb3 =>
         .jnz (Arg.var pb3.1) (.ret (Arg.imm 0, ()))
           (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
              (Arg.var poolPtr, Arg.var hmP, Arg.var hmP, Arg.var twoP, ()) fun p4 =>
            .let_
              { code := .cmp .eq i64 .bool rfl, args := (Arg.var p4.1, Arg.imm 0, ()) }
                fun pb4 =>
            .jnz (Arg.var pb4.1) (.ret (Arg.imm 0, ()))
              (.load i64 (Arg.var hmP) fun hmNum =>
               .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
                 (Arg.var poolPtr, Arg.var hmNum, ()) fun rHN =>
               .let_
                 { code := .cmp .ne i64 .bool rfl, args := (Arg.var rHN.1, Arg.imm 0, ()) }
                   fun bHN =>
               .jnz (Arg.var bHN.1) (.ret (Arg.imm 0, ()))
                 (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                    (Arg.var arenaPtr, Arg.imm 144, ()) fun uP =>
                  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
                    (Arg.var arenaPtr, Arg.imm 144, ()) fun vP =>
                  .let_
                    { code := .cmp .eq i64 .bool rfl, args := (Arg.var uP.1, Arg.imm 0, ()) }
                      fun bu =>
                  .jnz (Arg.var bu.1) (.ret (Arg.imm 0, ()))
                    (.let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var vP.1, Arg.imm 0, ()) }
                        fun bv =>
                     .jnz (Arg.var bv.1) (.ret (Arg.imm 0, ()))
                       (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
                          (Arg.var ctx, Arg.var uP.1, Arg.var hpP, ()) fun rU =>
                        .let_
                          { code := .cmp .eq i64 .bool rfl, args :=
                            (Arg.var rU.1, Arg.imm 0, ()) } fun bU =>
                        .jnz (Arg.var bU.1) (.ret (Arg.imm 0, ()))
                          (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
                             (Arg.var ctx, Arg.var vP.1, Arg.var hmP, ()) fun rV =>
                           .let_
                             { code := .cmp .eq i64 .bool rfl, args :=
                               (Arg.var rV.1, Arg.imm 0, ()) } fun bV =>
                           .jnz (Arg.var bV.1) (.ret (Arg.imm 0, ()))
                             (.group (sig := [[]]) (fun _Js =>
                               Blocks.cons (fun _ =>
                                 .call (as := [i64, i64, i64])
                                   (bs := [i64]) "ca_certify_sqrt_sign"
                                   (Arg.var ctx, Arg.var resPtr, Arg.var xPtr, ()) fun rC =>
                                 .ret (Arg.var rC.1, ())) Blocks.nil)
                              fun Jcert =>
                              .load i64 (Arg.var bP) fun bNum =>
                              .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
                                (Arg.var poolPtr, Arg.var bNum, ()) fun rNeg =>
                              .let_
                                { code := .cmp .ne i64 .bool rfl, args :=
                                  (Arg.var rNeg.1, Arg.imm 0, ()) } fun bNeg =>
                              .jnz (Arg.var bNeg.1)
                                (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_sub"
                                   (Arg.var ctx, Arg.var resPtr, Arg.var uP.1, Arg.var vP.1, ())
                                     fun rS =>
                                 .let_
                                   { code := .cmp .eq i64 .bool rfl, args :=
                                     (Arg.var rS.1, Arg.imm 0, ()) } fun bS =>
                                 .jnz (Arg.var bS.1) (.ret (Arg.imm 0, ())) (.jump Jcert.1 ()))
                                (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
                                   (Arg.var ctx, Arg.var resPtr, Arg.var uP.1, Arg.var vP.1, ())
                                     fun rA =>
                                 .let_
                                   { code := .cmp .eq i64 .bool rfl, args :=
                                     (Arg.var rA.1, Arg.imm 0, ()) } fun bA =>
                                 .jnz (Arg.var bA.1) (.ret (Arg.imm 0, ()))
                                   (.jump Jcert.1 ()))))))))))))

private abbrev caSqrtDenestBrComputeExpr
    (poolPtr arenaPtr ctx resPtr xPtr dBi aP bP dRP a2P b2P db2P normP cP hpP hmP twoP :
      BitVec 64) : Expr Val Cont [i64] :=
  (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 32, ()) } fun p1 =>
   .load i64 (Arg.var p1.1) fun cPtr0 =>
   .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun p2 =>
   .let_ { code := .add i64, args := (Arg.var cPtr0, Arg.var p2.1, ()) } fun p3 =>
   .load i64 (Arg.var p3.1) fun h0 =>
   .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 40, ()) } fun p4 =>
   .load i64 (Arg.var p4.1) fun den0 =>
   .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
     (Arg.var poolPtr, Arg.var aP, Arg.var h0, Arg.var den0, ()) fun r1 =>
   .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
   .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
     (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 32, ()) } fun p5 =>
      .load i64 (Arg.var p5.1) fun cPtr1 =>
      .let_ { code := .mul i64, args := (Arg.imm 1, Arg.imm 8, ()) } fun p6 =>
      .let_ { code := .add i64, args := (Arg.var cPtr1, Arg.var p6.1, ()) } fun p7 =>
      .load i64 (Arg.var p7.1) fun h1 =>
      .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 40, ()) } fun p8 =>
      .load i64 (Arg.var p8.1) fun den1 =>
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
        (Arg.var poolPtr, Arg.var bP, Arg.var h1, Arg.var den1, ()) fun r2 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
      .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ()))
        (.let_ { code := .sext 32 64, args := (Arg.imm 2, ()) } fun twoI =>
         .call (as := [i64, i64, i64]) (bs := [i64]) "br_from_i64"
           (Arg.var poolPtr, Arg.var twoP, Arg.var twoI.1, ()) fun r3 =>
         .let_
           { code := .cmp .eq i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
         .jnz (Arg.var b3.1) (.ret (Arg.imm 0, ()))
           (.store (t := i64) (Arg.var dBi) (Arg.var dRP)
            (.let_ { code := .add i64, args := (Arg.var dRP, Arg.imm 8, ()) } fun pd8 =>
             .store (t := i64) (Arg.imm 3) (Arg.var pd8.1)
             (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
                (Arg.var poolPtr, Arg.var a2P, Arg.var aP, Arg.var aP, ()) fun r4 =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var r4.1, Arg.imm 0, ()) }
                  fun b4 =>
              .jnz (Arg.var b4.1) (.ret (Arg.imm 0, ()))
                (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
                   (Arg.var poolPtr, Arg.var b2P, Arg.var bP, Arg.var bP, ()) fun r5 =>
                 .let_
                   { code := .cmp .eq i64 .bool rfl, args := (Arg.var r5.1, Arg.imm 0, ()) }
                     fun b5 =>
                 .jnz (Arg.var b5.1) (.ret (Arg.imm 0, ()))
                   (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
                      (Arg.var poolPtr, Arg.var db2P, Arg.var dRP, Arg.var b2P, ()) fun r6 =>
                    .let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var r6.1, Arg.imm 0, ()) }
                        fun b6 =>
                    .jnz (Arg.var b6.1) (.ret (Arg.imm 0, ()))
                      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
                         (Arg.var poolPtr, Arg.var normP, Arg.var a2P, Arg.var db2P, ())
                           fun r7 =>
                       .let_
                         { code := .cmp .eq i64 .bool rfl, args :=
                           (Arg.var r7.1, Arg.imm 0, ()) } fun b7 =>
                       .jnz (Arg.var b7.1) (.ret (Arg.imm 0, ()))
                         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_br_sqrt_exact"
                            (Arg.var ctx, Arg.var cP, Arg.var normP, ()) fun r8 =>
                          .let_
                            { code := .cmp .eq i64 .bool rfl, args :=
                              (Arg.var r8.1, Arg.imm 0, ()) } fun b8 =>
                          .jnz (Arg.var b8.1) (.ret (Arg.imm 0, ()))
                            (.call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
                               (Arg.var poolPtr, Arg.var dBi, Arg.imm 0xFFFFFFFFFFFFFFFF, ())
                                 fun rCmp =>
                             .let_ { code := .sext 32 64, args := (Arg.imm 0, ()) } fun z0 =>
                             .let_
                               { code := .cmp .eq i64 .bool rfl, args :=
                                 (Arg.var rCmp.1, Arg.var z0.1, ()) } fun bCmp =>
                             .jnz (Arg.var bCmp.1)
      (caSqrtDenestCase1Expr poolPtr arenaPtr ctx resPtr xPtr aP bP cP hpP hmP twoP)
     (.call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
        (Arg.var poolPtr, Arg.var dBi, ()) fun rDN =>
      .let_
        { code := .cmp .eq i64 .bool rfl, args := (Arg.var rDN.1, Arg.imm 0, ()) } fun bDN =>
      .jnz (Arg.var bDN.1)
        (.load i64 (Arg.var aP) fun aNum1 =>
         .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
           (Arg.var poolPtr, Arg.var aNum1, ()) fun rAN =>
         .let_
           { code := .cmp .eq i64 .bool rfl, args := (Arg.var rAN.1, Arg.imm 0, ()) } fun bAN =>
         .jnz (Arg.var bAN.1)
           (.load i64 (Arg.var aP) fun aNum2 =>
            .let_
              { code := .cmp .ne i64 .bool rfl, args := (Arg.var aNum2, Arg.imm 1, ()) } fun bAZ =>
            .jnz (Arg.var bAZ.1)
              (caSqrtDenestCase2Expr poolPtr arenaPtr ctx resPtr xPtr aP bP cP hpP hmP twoP)
              (.ret (Arg.imm 0, ())))
           (.ret (Arg.imm 0, ())))
        (.ret (Arg.imm 0, ()))))))))))))))

private theorem caSqrtDenest_norm_nonneg {qa qb qc : Rat} (hqcNN : 0 ≤ qc)
    (hNorm : qc * qc = qa * qa + qb * qb) :
    (0 : CReal) ≤ CReal.ofRat ((qc + qa) / 2) ∧ (0 : CReal) ≤ CReal.ofRat ((qc - qa) / 2) := by
  have hqbSqNN : 0 ≤ qb * qb := by
    by_cases h : 0 ≤ qb
    · exact Rat.mul_nonneg h h
    · have h2 : 0 ≤ -qb := by grind
      have := Rat.mul_nonneg h2 h2; grind
  constructor
  · apply (CReal.ofRat_le_iff 0 _).mpr
    have h1 : (qc - qa) * (qc + qa) = qb * qb := by grind
    by_cases hlt : qc + qa < 0
    · exfalso
      have hpos := Rat.mul_pos (show 0 < qc - qa by grind) (show 0 < -(qc + qa) by grind); grind
    · grind
  · apply (CReal.ofRat_le_iff 0 _).mpr
    have h1 : (qc - qa) * (qc + qa) = qb * qb := by grind
    by_cases hlt : qc - qa < 0
    · exfalso
      have hpos := Rat.mul_pos (show 0 < -(qc - qa) by grind) (show 0 < qc + qa by grind); grind
    · grind

private theorem caSqrtDenest_cert_pre {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {stC : PoolState} {arC : ArenaState} {csC : CaCtxState} {resE x : CaElemRef}
    {R P' : Mem 64 → Prop} {mC : Mem 64}
    (hmC : (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC resPtr resE ⋆
      CaReadPre L stC csC xPtr x R ⋆ P') mC) :
    (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC resPtr resE ⋆
      CaReadPre L stC csC xPtr x (CaReadPre L stC csC xPtr x R ⋆ P')) mC := by
  obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hmC :
    ((CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC resPtr resE) ⋆
     (CaReadPre L stC csC xPtr x R ⋆ P')) mC)
  obtain ⟨_, _, huX, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp hO
  exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
    ⟨CaReadable.mono_mem (by rw [← huX]; exact memSub_union_left hdX) hRdX, hO⟩⟩

private theorem caSqrtDenest_case1 (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec)
    (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {qa qb qc : Rat} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L) (hwfX : CaElemWf cs x)
    (hqcNN : 0 ≤ qc) (hNorm : qc * qc = qa * qa + qb * qb)
    (hDenX : ∀ z, caDen cs.toRef x = some z → cs.CanonQuad → z = (CReal.ofRat qa, CReal.ofRat qb))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
            BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
            CaFullSlot resPtr ⋆ CaReadPre L st0 cs xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z,
        caDen cs.toRef x = some z → cs.CanonQuad → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
        CaReadPre L st' cs' xPtr x R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (caSqrtDenestCase1Expr L.poolPtr L.arenaPtr ctx resPtr xPtr aP bP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestCase1Expr]
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ _) m0)
  have hFailP : ∀ (st' : PoolState) (P : Mem 64 → Prop) (m' : Mem 64),
      CaPoolStep st0 st' →
      (BiPool.At L.poolPtr st' ⋆ Fp st0 ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st0 cs xPtr x R) m' → Q (0#64, ()) m' := fun st' P m' hPS' hm' => by
    have s1 := sep_mono (P' := Fp st') (fun _ h => hMoP st0 st' _ hPS'.2 h)
      (by framecalc using hm' : (Fp st0 ⋆ _) m')
    have s2 := hReP st' _ m' (by framecalc using s1)
    have s3 := sep_mono (P' := CaReadPre L st' cs xPtr x R)
      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hPS'.2 (CaCtxState.Extends.refl cs) hr, hR⟩)
      (by framecalc using s2 : (CaReadPre L st0 cs xPtr x R ⋆ _) m')
    exact hFail st' ar0 cs _ m' (CaStep.trans hStep0 (CaStep.of_pool hPS' hStep0.2.2.1))
      (by framecalc using s3)
  have h2Ne : (2 : Rat) ≠ 0 := by decide
  -- 1. `br_add(hp, c, a)` -> `br_div(hp, hp, 2)` -> `br_sub(hm, c, a)` -> `br_div(hm, hm, 2)`
  refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, qc, qa, _, hStep0.1, trivial, caBrBin_disj_pre (by framecalc using hSpP),
    fun rc1 st1 m1 hrc1 hPS1 => ?_⟩
  dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hm1' := sep_mono (P' := BigRat.AtRat st1 twoP 2) (fun _ h => BigRat.At.mono hPS1.2 h)
      (by framecalc using hm1 : (BigRat.AtRat st0 twoP 2 ⋆ _) m1)
    refine wp_call_spec hBrDiv ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, qc + qa, 2, _, hPS1.1, h2Ne, caBrBin_same_pre (by framecalc using hm1'),
      fun rc2 st2 m2 hrc2 hPS2 => ?_⟩
    dsimp only; refine ⟨fun h12 hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hPS02 : CaPoolStep st0 st2 := ⟨hPS2.1, PoolState.Extends.trans hPS1.2 hPS2.2⟩
      have hm2' : (BiPool.At L.poolPtr st2 ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st2 cP qc ⋆
          BigRat.AtRat st2 aP qa ⋆ BigRat.AtRat st2 hpP ((qc + qa) / 2) ⋆
          BigRat.AtRat st2 twoP 2 ⋆ BigRat.AtRat st0 bP qb ⋆ Fp st0 ⋆
          CaFullSlot resPtr ⋆ CaReadPre L st0 cs xPtr x R ⋆ PExtra) m2 := by
        have s1 := sep_mono (P' := BigRat.AtRat st2 cP qc) (fun _ h => BigRat.At.mono hPS02.2 h)
          (by framecalc using hm2 : (BigRat.AtRat st0 cP qc ⋆ _) m2)
        have s2 := sep_mono (P' := BigRat.AtRat st2 aP qa) (fun _ h => BigRat.At.mono hPS02.2 h)
          (by framecalc using s1 : (BigRat.AtRat st0 aP qa ⋆ _) m2)
        have s3 := sep_mono (P' := BigRat.AtRat st2 twoP 2) (fun _ h => BigRat.At.mono hPS2.2 h)
          (by framecalc using s2 : (BigRat.AtRat st1 twoP 2 ⋆ _) m2)
        framecalc using s3
      refine wp_call_spec hBrSub ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, qc, qa, _, hPS2.1, trivial, caBrBin_disj_pre (by framecalc using hm2'),
        fun rc3 st3 m3 hrc3 hPS3 => ?_⟩
      dsimp only; refine ⟨fun h13 hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hPS03 : CaPoolStep st0 st3 := ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩
        have hm3' := sep_mono (P' := BigRat.AtRat st3 twoP 2) (fun _ h => BigRat.At.mono hPS3.2 h)
          (by framecalc using hm3 : (BigRat.AtRat st2 twoP 2 ⋆ _) m3)
        refine wp_call_spec hBrDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨st3, qc - qa, 2, _, hPS3.1, h2Ne, caBrBin_same_pre (by framecalc using hm3'),
          fun rc4 st4 m4 hrc4 hPS4 => ?_⟩
        dsimp only; refine ⟨fun h14 hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hPS04 : CaPoolStep st0 st4 := ⟨hPS4.1, PoolState.Extends.trans hPS03.2 hPS4.2⟩
          have hStep04 := CaStep.trans hStep0 (CaStep.of_pool hPS04 hStep0.2.2.1)
          have hm4Ctx : (CaCtxFullAt L ctx st4 ar0 cs ⋆
              BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ BigRat.AtRat st4 hmP ((qc - qa) / 2) ⋆
              BigRat.AtRat st4 bP qb ⋆ BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆
              BigRat.AtRat st4 twoP 2 ⋆ CaFullSlot resPtr ⋆
              CaReadPre L st4 cs xPtr x R ⋆ PExtra) m4 := by
            have s1 := sep_mono (P' := Fp st4) (fun _ h => hMoP st0 st4 _ hPS04.2 h)
              (by framecalc using hm4 : (Fp st0 ⋆ _) m4)
            have s2 := hReP st4 _ m4 (by framecalc using s1)
            have s3 := sep_mono (P' := BigRat.AtRat st4 hpP ((qc + qa) / 2))
              (fun _ h => BigRat.At.mono (PoolState.Extends.trans hPS3.2 hPS4.2) h)
              (by framecalc using s2 : (BigRat.AtRat st2 hpP ((qc + qa) / 2) ⋆ _) m4)
            have s4 := sep_mono (P' := BigRat.AtRat st4 bP qb) (fun _ h => BigRat.At.mono hPS04.2 h)
              (by framecalc using s3 : (BigRat.AtRat st0 bP qb ⋆ _) m4)
            have s5 := sep_mono (P' := BigRat.AtRat st4 aP qa)
              (fun _ h => BigRat.At.mono (PoolState.Extends.trans hPS3.2 hPS4.2) h)
              (by framecalc using s4 : (BigRat.AtRat st2 aP qa ⋆ _) m4)
            have s6 := sep_mono (P' := BigRat.AtRat st4 cP qc)
              (fun _ h => BigRat.At.mono (PoolState.Extends.trans hPS3.2 hPS4.2) h)
              (by framecalc using s5 : (BigRat.AtRat st2 cP qc ⋆ _) m4)
            have s7 := sep_mono (P' := CaReadPre L st4 cs xPtr x R)
              (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hPS04.2 (CaCtxState.Extends.refl cs) hr, hR⟩)
              (by framecalc using s6 : (CaReadPre L st0 cs xPtr x R ⋆ _) m4)
            have s8 := sep_mono (P' := BigRat.AtRat st4 twoP 2) (fun _ h => BigRat.At.mono hPS4.2 h)
              (by framecalc using s7 : (BigRat.AtRat st3 twoP 2 ⋆ _) m4)
            framecalc using s8
          -- 2. Allocate `u`, `v`, `ic`
          refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStep04.2.2.1 rfl 144#64 rfl (by decide)
            (by framecalc using hm4Ctx) (fun uP ar1 m5 har1 hExt1 hm5 => ?_)
          refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
            (by framecalc using hm5) (fun vP ar2 m6 har2 hExt2 hm6 => ?_)
          refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
            (by framecalc using hm6) (fun icP ar3 m7 har3 hExt3 hm7 => ?_)
          have hStep07 := CaStep.trans hStep04
            (CaStep.of_arena hStep04.1 har3
              (ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)))
          have hFailA : Q (0#64, ()) m7 := hFail st4 ar3 cs _ m7 hStep07 (by framecalc using hm7)
          fbranch hu0 huNz; · exact hFailA
          fbranch hv0 hvNz; · exact hFailA
          fbranch hic0 hicNz; · exact hFailA
          simp only [show uP ≠ 0#64 from huNz, show vP ≠ 0#64 from hvNz,
            show icP ≠ 0#64 from hicNz, ↓reduceIte] at hm7
          have hm7Sl : (CaCtxFullAt L ctx st4 ar3 cs ⋆ CaFullSlot uP ⋆ CaFullSlot vP ⋆
              CaFullSlot icP ⋆ BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆
              BigRat.AtRat st4 hmP ((qc - qa) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
              BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
              CaFullSlot resPtr ⋆ CaReadPre L st4 cs xPtr x R ⋆ PExtra) m7 := by
            have s1 := sep_mono (P' := CaFullSlot uP) (fun _ h => caHdrSlot_to_caFullSlot h)
              (by framecalc using hm7 : (region uP 144 ⋆ _) m7)
            have s2 := sep_mono (P' := CaFullSlot vP) (fun _ h => caHdrSlot_to_caFullSlot h)
              (by framecalc using s1 : (region vP 144 ⋆ _) m7)
            have s3 := sep_mono (P' := CaFullSlot icP) (fun _ h => caHdrSlot_to_caFullSlot h)
              (by framecalc using s2 : (region icP 144 ⋆ _) m7)
            framecalc using s3
          -- 3. `ca_sqrt_rat(u, half_p)`
          have hPreU : (CaCtxFullAt L ctx st4 ar3 cs ⋆ CaFullSlot uP ⋆
              (fun mR => BigRatReads st4 mR hpP ((qc + qa) / 2) ∧
                (CaFullSlot vP ⋆ CaFullSlot icP ⋆ BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆
                 BigRat.AtRat st4 hmP ((qc - qa) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
                 BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
                 CaFullSlot resPtr ⋆ CaReadPre L st4 cs xPtr x R ⋆ PExtra) mR)) m7 := by
            obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm7Sl :
              ((CaCtxFullAt L ctx st4 ar3 cs ⋆ CaFullSlot uP) ⋆
               (CaFullSlot vP ⋆ CaFullSlot icP ⋆ BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆
                BigRat.AtRat st4 hmP ((qc - qa) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
                BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
                CaFullSlot resPtr ⋆ CaReadPre L st4 cs xPtr x R ⋆ PExtra)) m7)
            exact sep_iff.mpr
              ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
          refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar3, cs, (qc + qa) / 2, _, hStep07.1, har3, hPreU,
            fun rcU stU arU csU uE mU hrcU hStepU => ?_⟩
          dsimp only; refine ⟨fun h1U hwfU hscU hDenU hmU => ?_, fun h0U hmU => ?_⟩
          · subst h1U; fbranch hbadU _hokU; · exact absurd hbadU (by decide)
            have hStep0U := CaStep.trans hStep07 hStepU
            have hcsUWf : csU.Wf L :=
              (caCtxFullAt_unpack
                (by framecalc using hmU : (CaCtxFullAt L ctx stU arU csU ⋆ _) mU)).1
            have hmU' : (CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP ⋆
                (fun mR => BigRatReads stU mR hmP ((qc - qa) / 2) ∧
                  (CaFullAt stU uP uE ⋆ CaFullSlot icP ⋆ BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆
                   BigRat.AtRat stU bP qb ⋆ CaFullSlot resPtr ⋆
                   CaReadPre L stU csU xPtr x R ⋆ BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆
                   BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
                     PExtra) mR)) mU := by
              have s1 := sep_mono (P' := BigRat.AtRat stU hmP ((qc - qa) / 2))
                (fun _ h => BigRat.At.mono hStepU.2.1 h)
                  (by framecalc using hmU : (BigRat.AtRat st4 hmP _ ⋆ _) mU)
              have s2 := sep_mono (P' := BigRat.AtRat stU bP qb)
                (fun _ h => BigRat.At.mono hStepU.2.1 h)
                  (by framecalc using s1 : (BigRat.AtRat st4 bP qb ⋆ _) mU)
              have s3 := sep_mono (P' := CaReadPre L stU csU xPtr x R)
                (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepU.2.1 hStepU.2.2.2.2.1 hr, hR⟩)
                (by framecalc using s2 : (CaReadPre L st4 cs xPtr x R ⋆ _) mU)
              obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using s3 :
                ((CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP) ⋆
                 (CaFullAt stU uP uE ⋆ CaFullSlot icP ⋆ BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆
                  BigRat.AtRat stU bP qb ⋆ CaFullSlot resPtr ⋆ CaReadPre L stU csU xPtr x R ⋆
                  BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ BigRat.AtRat st4 aP qa ⋆
                  BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆ PExtra)) mU)
              exact sep_iff.mpr
                ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
            -- 4. `ca_sqrt_rat(v, half_m)` -> `ca_i(ic)` -> `ca_mul(v, v, ic)`
            refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stU, arU, csU, (qc - qa) / 2, _, hStep0U.1, hStep0U.2.2.1, hmU',
              fun rcV stV arV csV vE mV hrcV hStepV => ?_⟩
            dsimp only; refine ⟨fun h1V hwfV hscV hDenV hmV => ?_, fun h0V hmV => ?_⟩
            · subst h1V; fbranch hbadV _hokV; · exact absurd hbadV (by decide)
              have hStep0V := CaStep.trans hStep0U hStepV
              have hcsVWf : csV.Wf L :=
                (caCtxFullAt_unpack
                  (by framecalc using hmV : (CaCtxFullAt L ctx stV arV csV ⋆ _) mV)).1
              refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stV, arV, csV, _, hStep0V.1, hStep0V.2.2.1, by framecalc using hmV,
                fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
              dsimp only; refine ⟨fun h1I hwfI hscI hDenI hmI => ?_, fun h0I hmI => ?_⟩
              · subst h1I; fbranch hbadI _hokI; · exact absurd hbadI (by decide)
                have hStep0I := CaStep.trans hStep0V hStepI
                have hcsIWf : csI.Wf L :=
                  (caCtxFullAt_unpack
                    (by framecalc using hmI : (CaCtxFullAt L ctx stI arI csI ⋆ _) mI)).1
                have hmI1 :=
                  sep_mono (P' := CaFullAt stI vP vE) (fun _ h => CaFullAt.mono hStepI.2.1 h)
                  (by framecalc using hmI : (CaFullAt stV vP vE ⋆ _) mI)
                let RestI := CaFullAt stU uP uE ⋆ BigRat.AtRat stU bP qb ⋆
                  CaFullSlot resPtr ⋆ CaReadPre L stU csU xPtr x R ⋆
                  BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆ BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆
                  BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆ PExtra
                have hMulPre : (CaCtxFullAt L ctx stI arI csI ⋆ CaBinPre L stI csI vP vP icP vE icE
                    (CaFullAt stI icP icE ⋆ RestI)) mI := by
                  obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ :=
                    sep_iff.mp (by dsimp only [RestI]; framecalc using hmI1 :
                    (CaCtxFullAt L ctx stI arI csI ⋆
                      (CaFullAt stI vP vE ⋆ CaFullAt stI icP icE ⋆ RestI)) mI)
                  exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
                    caFullAt_caReads_to_binPre_self (L := L) (st := stI) (cs := csI)
                      (by framecalc using hO)
                      (fun mR hR => caFullAt_to_caReads (R := RestI) (by framecalc using hR))⟩
                have hscVI : caFieldScale csI (caElemFieldIdx vE) = 1 := by
                  rw [caFieldScale_elem_mono hcsVWf hStepI.2.2.2.2.1 hwfV]; exact hscV
                refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stI, arI, csI, vE, icE, _, hStep0I.1, hStep0I.2.2.1,
                  caElemWf_mono_ctx hStepI.2.2.2.2.1 hwfV, hwfI, hMulPre,
                  fun rcM stM arM csM viE mM hrcM hStepM => ?_⟩
                dsimp only; refine ⟨fun h1M hwfVI hscVI' hDenVI _ hmM => ?_, fun h0M hmM => ?_⟩
                · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
                  dsimp only [RestI] at hmM
                  have hStep0M := CaStep.trans hStep0I hStepM
                  have hStepUM := CaStep.trans (CaStep.trans hStepV hStepI) hStepM
                  have hcsMWf : csM.Wf L :=
                    (caCtxFullAt_unpack
                      (by framecalc using hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)).1
                  have hmM' : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullAt stM uP uE ⋆
                      CaFullAt stM vP viE ⋆ BigRat.AtRat stM bP qb ⋆ CaFullSlot resPtr ⋆
                      CaReadPre L stM csM xPtr x R ⋆ CaFullAt stI icP icE ⋆
                      BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆ BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆
                      BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
                        PExtra) mM := by
                    have s1 :=
                      sep_mono (P' := CaFullAt stM uP uE) (fun _ h => CaFullAt.mono hStepUM.2.1 h)
                      (by framecalc using hmM : (CaFullAt stU uP uE ⋆ _) mM)
                    have s2 :=
                      sep_mono (P' := BigRat.AtRat stM bP qb)
                        (fun _ h => BigRat.At.mono hStepUM.2.1 h)
                      (by framecalc using s1 : (BigRat.AtRat stU bP qb ⋆ _) mM)
                    have s3 := sep_mono (P' := CaReadPre L stM csM xPtr x R)
                      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepUM.2.1 hStepUM.2.2.2.2.1 hr, hR⟩)
                      (by framecalc using s2 : (CaReadPre L stU csU xPtr x R ⋆ _) mM)
                    framecalc using s3
                  obtain ⟨hPNN, hMNN⟩ := caSqrtDenest_norm_nonneg hqcNN hNorm
                  have hDenU' : caDen csM.toRef uE =
                    some (cSqrt (CReal.ofRat ((qc + qa) / 2)), 0) := by
                    rw [caDen_mono_ctx hcsUWf hStepUM.2.2.2.2.1 hDenU,
                      caComplexSqrt_real_nonneg hPNN]
                  have hDenVI' : caDen csM.toRef viE =
                    some (0, cSqrt (CReal.ofRat ((qc - qa) / 2))) := by
                    rw [(hDenVI (caFieldCompatible_of_scale_one hscVI hscI)).1 _ _
                      (caDen_mono_ctx hcsVWf hStepI.2.2.2.2.1 hDenV) hDenI,
                      caComplexSqrt_real_nonneg hMNN]
                    congr 1; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
                  have hscUM : caFieldScale csM (caElemFieldIdx uE) = 1 := by
                    rw [caFieldScale_elem_mono hcsUWf hStepUM.2.2.2.2.1 hwfU]; exact hscU
                  have hscVIM : caFieldScale csM (caElemFieldIdx viE) = 1 := hscVI' hscVI hscI
                  -- 5. Join `Jcert`: `return ca_certify_sqrt_sign(ctx, res, x)`
                  refine wp_join0 (fun mC => ∃ stC arC csC resE P',
                      CaStep st stC ar arC cs csC ∧ CaElemWf csC resE ∧
                      caFieldScale csC (caElemFieldIdx resE) = 1 ∧
                      caDen csC.toRef resE = some (caComplexSqrt (CReal.ofRat qa, CReal.ofRat qb)) ∧
                      (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC resPtr resE ⋆
                       CaReadPre L stC csC xPtr x R ⋆ P') mC)
                    (fun _ mC ⟨stC, arC, csC, resE, P', hStepC, hwfR, hscR, hDenR, hmC⟩ => by
                      simp only [Blocks.get]
                      have hCertPre := caSqrtDenest_cert_pre (mC := mC) hmC
                      refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
                      refine ⟨L, stC, arC, csC, resE, x, _, hStepC.1, hStepC.2.2.1, hwfR,
                        caElemWf_mono_ctx hStepC.2.2.2.2.1 hwfX, hCertPre,
                        fun rcC stC' arC' csC' resE' mC' hrcC hStepC' => ?_⟩
                      dsimp only; refine
                                    ⟨fun h1C hwfR' hscR' _ hKeepSqrt _ hmC' => ?_, fun h0C hmC' =>
                                      ?_⟩
                      · subst h1C; wp_unfold
                        have s1 := sep_mono (P' := CaReadPre L stC' csC' xPtr x R)
                          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepC'.2.1 hStepC'.2.2.2.2.1 hr, hR⟩)
                          (by framecalc using hmC' : (CaReadPre L stC csC xPtr x R ⋆ _) mC')
                        refine hSucc stC' arC' csC' resE' _ mC' (CaStep.trans hStepC hStepC') hwfR'
                          (hscR' hscR) (fun z hz hcq => ?_) (by framecalc using s1)
                        have hzEq := hDenX z hz hcq
                        rw [hzEq]
                        exact hKeepSqrt (CReal.ofRat qa, CReal.ofRat qb)
                          (by rw [← hzEq]; exact caDen_mono_ctx hcsWf hStepC.2.2.2.2.1 hz) hDenR
                      · subst h0C; wp_unfold
                        have s1 := sep_mono (P' := CaReadPre L stC' csC' xPtr x R)
                          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepC'.2.1 hStepC'.2.2.2.2.1 hr, hR⟩)
                          (by framecalc using hmC' : (CaReadPre L stC csC xPtr x R ⋆ _) mC')
                        exact hFail stC' arC' csC' _ mC' (CaStep.trans hStepC hStepC')
                          (by framecalc using s1))
                    (fun Jcert hJcert => ?_)
                  wp_unfold
                  obtain ⟨bNumH, hldBN, hDenBN⟩ :=
                    bigRatAtRat_load_num (by framecalc using hmM' : (BigRat.AtRat stM bP qb ⋆ _) mM)
                  obtain ⟨FpM, hSpPM, _, _⟩ :=
                    caCtxFullAt_split_pool
                      (by framecalc using hmM' : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)
                  refine ⟨bNumH, hldBN, ?_⟩
                  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
                  refine ⟨stM, qb.num, _, hStep0M.1, hDenBN, by framecalc using hSpPM, ?_⟩
                  dsimp only; wp_unfold
                  let RestM := BigRat.AtRat stM bP qb ⋆ CaReadPre L stM csM xPtr x R ⋆
                    CaFullAt stI icP icE ⋆ BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆
                    BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ BigRat.AtRat st4 aP qa ⋆
                    BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆ PExtra
                  have hBinPre : (CaCtxFullAt L ctx stM arM csM ⋆
                      CaBinPre L stM csM resPtr uP vP uE viE
                        (CaFullAt stM uP uE ⋆ CaFullAt stM vP viE ⋆ RestM)) mM :=
                    caFullSlot_readable_to_binPre_ctx (by dsimp only [RestM]; framecalc using hmM')
                      (fun _ hR =>
                        Or.inl
                          (caFullAt_to_caReads (R := CaFullAt stM vP viE ⋆ RestM)
                            (by framecalc using hR)))
                      (fun _ hR =>
                        Or.inl
                          (caFullAt_to_caReads (R := CaFullAt stM uP uE ⋆ RestM)
                            (by framecalc using hR)))
                  fbranch hNegB hPosB
                  · have hqbLt : qb < 0 := rat_lt_zero_iff_num.mpr (by
                      by_cases h : qb.num < 0
                      · exact h
                      · simp only [h, ↓reduceIte] at hNegB; exact absurd rfl hNegB)
                    refine wp_call_spec hCaSub ?_; dsimp only [vals, Arg.val]
                    refine ⟨L, stM, arM, csM, uE, viE, _, hStep0M.1, hStep0M.2.2.1,
                      caElemWf_mono_ctx hStepUM.2.2.2.2.1 hwfU, hwfVI, hBinPre,
                      fun rcS stS arS csS resE mS hrcS hStepS => ?_⟩
                    dsimp only; refine ⟨fun h1S hwfR hscR hDenR _ hmS => ?_, fun h0S hmS => ?_⟩
                    · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
                      dsimp only [RestM] at hmS
                      have s1 := sep_mono (P' := CaReadPre L stS csS xPtr x R)
                        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepS.2.1 hStepS.2.2.2.2.1 hr, hR⟩)
                        (by framecalc using hmS : (CaReadPre L stM csM xPtr x R ⋆ _) mS)
                      refine hJcert mS ⟨stS, arS, csS, resE, _, CaStep.trans hStep0M hStepS, hwfR,
                        hscR hscUM hscVIM, ?_, by framecalc using s1⟩
                      rw [hDenR
                        (caFieldCompatible_of_scale_one hscUM hscVIM) _ _ hDenU' hDenVI' trivial]
                      have hg := caSqrt_denest_gauss_sq hqcNN hNorm
                      simp only [hqbLt, ↓reduceIte] at hg
                      rw [← hg]; congr 1
                      apply CComplex.ext <;> dsimp only [CComplex.cSub] <;> grind
                    · subst h0S; fbranch _hokS hbadS
                      · wp_unfold; dsimp only [RestM] at hmS
                        have s1 := sep_mono (P' := CaReadPre L stS csS xPtr x R)
                          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepS.2.1 hStepS.2.2.2.2.1 hr, hR⟩)
                          (by framecalc using hmS : (CaReadPre L stM csM xPtr x R ⋆ _) mS)
                        exact hFail stS arS csS _ mS (CaStep.trans hStep0M hStepS)
                          (by framecalc using s1)
                      · exact absurd rfl hbadS
                  · have hqbGe : ¬ qb < 0 := fun hlt => by
                      have hn := rat_lt_zero_iff_num.mp hlt
                      simp only [hn, ↓reduceIte] at hPosB; exact absurd hPosB (by decide)
                    refine wp_call_spec hCaAdd ?_; dsimp only [vals, Arg.val]
                    refine ⟨L, stM, arM, csM, uE, viE, _, hStep0M.1, hStep0M.2.2.1,
                      caElemWf_mono_ctx hStepUM.2.2.2.2.1 hwfU, hwfVI, hBinPre,
                      fun rcA stA arA csA resE mA hrcA hStepA => ?_⟩
                    dsimp only; refine ⟨fun h1A hwfR hscR hDenR _ hmA => ?_, fun h0A hmA => ?_⟩
                    · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
                      dsimp only [RestM] at hmA
                      have s1 := sep_mono (P' := CaReadPre L stA csA xPtr x R)
                        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepA.2.1 hStepA.2.2.2.2.1 hr, hR⟩)
                        (by framecalc using hmA : (CaReadPre L stM csM xPtr x R ⋆ _) mA)
                      refine hJcert mA ⟨stA, arA, csA, resE, _, CaStep.trans hStep0M hStepA, hwfR,
                        hscR hscUM hscVIM, ?_, by framecalc using s1⟩
                      rw [hDenR
                        (caFieldCompatible_of_scale_one hscUM hscVIM) _ _ hDenU' hDenVI' trivial]
                      have hg := caSqrt_denest_gauss_sq hqcNN hNorm
                      simp only [hqbGe, ↓reduceIte] at hg
                      rw [← hg]; congr 1
                      apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
                    · subst h0A; fbranch _hokA hbadA
                      · wp_unfold; dsimp only [RestM] at hmA
                        have s1 := sep_mono (P' := CaReadPre L stA csA xPtr x R)
                          (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepA.2.1 hStepA.2.2.2.2.1 hr, hR⟩)
                          (by framecalc using hmA : (CaReadPre L stM csM xPtr x R ⋆ _) mA)
                        exact hFail stA arA csA _ mA (CaStep.trans hStep0M hStepA)
                          (by framecalc using s1)
                      · exact absurd rfl hbadA
                · subst h0M; fbranch _hokM hbadM
                  · wp_unfold; dsimp only [RestI] at hmM
                    have hStepUM := CaStep.trans (CaStep.trans hStepV hStepI) hStepM
                    have s1 := sep_mono (P' := CaReadPre L stM csM xPtr x R)
                      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepUM.2.1 hStepUM.2.2.2.2.1 hr, hR⟩)
                      (by framecalc using hmM : (CaReadPre L stU csU xPtr x R ⋆ _) mM)
                    exact hFail stM arM csM _ mM (CaStep.trans hStep0I hStepM)
                      (by framecalc using s1)
                  · exact absurd rfl hbadM
              · subst h0I; fbranch _hokI hbadI
                · wp_unfold
                  have hStepUI := CaStep.trans hStepV hStepI
                  have s1 := sep_mono (P' := CaReadPre L stI csI xPtr x R)
                    (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepUI.2.1 hStepUI.2.2.2.2.1 hr, hR⟩)
                    (by framecalc using hmI : (CaReadPre L stU csU xPtr x R ⋆ _) mI)
                  exact hFail stI arI csI _ mI (CaStep.trans hStep0V hStepI) (by framecalc using s1)
                · exact absurd rfl hbadI
            · subst h0V; fbranch _hokV hbadV
              · wp_unfold
                have s1 := sep_mono (P' := CaReadPre L stV csV xPtr x R)
                  (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepV.2.1 hStepV.2.2.2.2.1 hr, hR⟩)
                  (by framecalc using hmV : (CaReadPre L stU csU xPtr x R ⋆ _) mV)
                exact hFail stV arV csV _ mV (CaStep.trans hStep0U hStepV) (by framecalc using s1)
              · exact absurd rfl hbadV
          · subst h0U; fbranch _hokU hbadU
            · wp_unfold
              have s1 := sep_mono (P' := CaReadPre L stU csU xPtr x R)
                (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepU.2.1 hStepU.2.2.2.2.1 hr, hR⟩)
                (by framecalc using hmU : (CaReadPre L st4 cs xPtr x R ⋆ _) mU)
              exact hFail stU arU csU _ mU (CaStep.trans hStep07 hStepU) (by framecalc using s1)
            · exact absurd rfl hbadU
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold
            exact hFailP st4 _ m4 ⟨hPS4.1, PoolState.Extends.trans hPS03.2 hPS4.2⟩
              (by framecalc using hm4)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold
          exact hFailP st3 _ m3 ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩
            (by framecalc using hm3)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        exact hFailP st2 _ m2 ⟨hPS2.1, PoolState.Extends.trans hPS1.2 hPS2.2⟩
          (by framecalc using hm2)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFailP st1 _ m1 hPS1 (by framecalc using hm1)
    · exact absurd rfl hbad1
private theorem caSqrtDenest_case2 (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec)
    (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {qa qb qc : Rat} {d : Int} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L) (hwfX : CaElemWf cs x)
    (hdGe0 : 0 ≤ d) (hqaPos : 0 < qa) (hqcNN : 0 ≤ qc)
    (hNorm : qc * qc = qa * qa - (d : Rat) * (qb * qb))
    (hDenX : ∀ z, caDen cs.toRef x = some z → cs.CanonQuad →
      z = (CReal.ofRat qa + CReal.ofRat qb * cSqrt (CReal.ofRat (d : Rat)), 0))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
            BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
            CaFullSlot resPtr ⋆ CaReadPre L st0 cs xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z,
        caDen cs.toRef x = some z → cs.CanonQuad → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
        CaReadPre L st' cs' xPtr x R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (caSqrtDenestCase2Expr L.poolPtr L.arenaPtr ctx resPtr xPtr aP bP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestCase2Expr]
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ _) m0)
  have hFailP : ∀ (st' : PoolState) (P : Mem 64 → Prop) (m' : Mem 64),
      CaPoolStep st0 st' →
      (BiPool.At L.poolPtr st' ⋆ Fp st0 ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st0 cs xPtr x R) m' → Q (0#64, ()) m' := fun st' P m' hPS' hm' => by
    have s1 := sep_mono (P' := Fp st') (fun _ h => hMoP st0 st' _ hPS'.2 h)
      (by framecalc using hm' : (Fp st0 ⋆ _) m')
    have s2 := hReP st' _ m' (by framecalc using s1)
    have s3 := sep_mono (P' := CaReadPre L st' cs xPtr x R)
      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hPS'.2 (CaCtxState.Extends.refl cs) hr, hR⟩)
      (by framecalc using s2 : (CaReadPre L st0 cs xPtr x R ⋆ _) m')
    exact hFail st' ar0 cs _ m' (CaStep.trans hStep0 (CaStep.of_pool hPS' hStep0.2.2.1))
      (by framecalc using s3)
  have h2Ne : (2 : Rat) ≠ 0 := by decide
  refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, qa, qc, _, hStep0.1, trivial, caBrBin_disj_pre (by framecalc using hSpP),
    fun rc1 st1 m1 hrc1 hPS1 => ?_⟩
  dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hm1' := sep_mono (P' := BigRat.AtRat st1 twoP 2) (fun _ h => BigRat.At.mono hPS1.2 h)
      (by framecalc using hm1 : (BigRat.AtRat st0 twoP 2 ⋆ _) m1)
    refine wp_call_spec hBrDiv ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, qa + qc, 2, _, hPS1.1, h2Ne, caBrBin_same_pre (by framecalc using hm1'),
      fun rc2 st2 m2 hrc2 hPS2 => ?_⟩
    dsimp only; refine ⟨fun h12 hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hPS02 : CaPoolStep st0 st2 := ⟨hPS2.1, PoolState.Extends.trans hPS1.2 hPS2.2⟩
      have hm2' : (BiPool.At L.poolPtr st2 ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st2 aP qa ⋆
          BigRat.AtRat st2 cP qc ⋆ BigRat.AtRat st2 hpP ((qa + qc) / 2) ⋆
          BigRat.AtRat st2 twoP 2 ⋆ BigRat.AtRat st0 bP qb ⋆ Fp st0 ⋆
          CaFullSlot resPtr ⋆ CaReadPre L st0 cs xPtr x R ⋆ PExtra) m2 := by
        have s1 := sep_mono (P' := BigRat.AtRat st2 aP qa) (fun _ h => BigRat.At.mono hPS02.2 h)
          (by framecalc using hm2 : (BigRat.AtRat st0 aP qa ⋆ _) m2)
        have s2 := sep_mono (P' := BigRat.AtRat st2 cP qc) (fun _ h => BigRat.At.mono hPS02.2 h)
          (by framecalc using s1 : (BigRat.AtRat st0 cP qc ⋆ _) m2)
        have s3 := sep_mono (P' := BigRat.AtRat st2 twoP 2) (fun _ h => BigRat.At.mono hPS2.2 h)
          (by framecalc using s2 : (BigRat.AtRat st1 twoP 2 ⋆ _) m2)
        framecalc using s3
      refine wp_call_spec hBrSub ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, qa, qc, _, hPS2.1, trivial, caBrBin_disj_pre (by framecalc using hm2'),
        fun rc3 st3 m3 hrc3 hPS3 => ?_⟩
      dsimp only; refine ⟨fun h13 hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hPS03 : CaPoolStep st0 st3 := ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩
        have hm3' := sep_mono (P' := BigRat.AtRat st3 twoP 2) (fun _ h => BigRat.At.mono hPS3.2 h)
          (by framecalc using hm3 : (BigRat.AtRat st2 twoP 2 ⋆ _) m3)
        refine wp_call_spec hBrDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨st3, qa - qc, 2, _, hPS3.1, h2Ne, caBrBin_same_pre (by framecalc using hm3'),
          fun rc4 st4 m4 hrc4 hPS4 => ?_⟩
        dsimp only; refine ⟨fun h14 hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hPS04 : CaPoolStep st0 st4 := ⟨hPS4.1, PoolState.Extends.trans hPS03.2 hPS4.2⟩
          have hStep04 := CaStep.trans hStep0 (CaStep.of_pool hPS04 hStep0.2.2.1)
          obtain ⟨hmNumH, hldHMN, hDenHMN⟩ :=
            bigRatAtRat_load_num (by framecalc using hm4 : (BigRat.AtRat st4 hmP _ ⋆ _) m4)
          refine ⟨hmNumH, hldHMN, ?_⟩
          refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨st4, ((qa - qc) / 2).num, _, hPS4.1, hDenHMN, by framecalc using hm4, ?_⟩
          dsimp only; wp_unfold
          fbranch hNegHM hNNHM
          · exact hFailP st4 _ m4 hPS04 (by framecalc using hm4)
          have hHMNN : 0 ≤ (qa - qc) / 2 := by
            by_cases hlt : ((qa - qc) / 2) < 0
            · have hn := rat_lt_zero_iff_num.mp hlt
              simp only [hn, ↓reduceIte] at hNNHM; exact absurd hNNHM (by decide)
            · grind
          have hm4Ctx : (CaCtxFullAt L ctx st4 ar0 cs ⋆
              BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆ BigRat.AtRat st4 hmP ((qa - qc) / 2) ⋆
              BigRat.AtRat st4 bP qb ⋆ BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆
              BigRat.AtRat st4 twoP 2 ⋆ CaFullSlot resPtr ⋆
              CaReadPre L st4 cs xPtr x R ⋆ PExtra) m4 := by
            have s1 := sep_mono (P' := Fp st4) (fun _ h => hMoP st0 st4 _ hPS04.2 h)
              (by framecalc using hm4 : (Fp st0 ⋆ _) m4)
            have s2 := hReP st4 _ m4 (by framecalc using s1)
            have s3 := sep_mono (P' := BigRat.AtRat st4 hpP ((qa + qc) / 2))
              (fun _ h => BigRat.At.mono (PoolState.Extends.trans hPS3.2 hPS4.2) h)
              (by framecalc using s2 : (BigRat.AtRat st2 hpP ((qa + qc) / 2) ⋆ _) m4)
            have s4 := sep_mono (P' := BigRat.AtRat st4 bP qb) (fun _ h => BigRat.At.mono hPS04.2 h)
              (by framecalc using s3 : (BigRat.AtRat st0 bP qb ⋆ _) m4)
            have s5 := sep_mono (P' := BigRat.AtRat st4 aP qa)
              (fun _ h => BigRat.At.mono (PoolState.Extends.trans hPS3.2 hPS4.2) h)
              (by framecalc using s4 : (BigRat.AtRat st2 aP qa ⋆ _) m4)
            have s6 := sep_mono (P' := BigRat.AtRat st4 cP qc)
              (fun _ h => BigRat.At.mono (PoolState.Extends.trans hPS3.2 hPS4.2) h)
              (by framecalc using s5 : (BigRat.AtRat st2 cP qc ⋆ _) m4)
            have s7 := sep_mono (P' := CaReadPre L st4 cs xPtr x R)
              (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hPS04.2 (CaCtxState.Extends.refl cs) hr, hR⟩)
              (by framecalc using s6 : (CaReadPre L st0 cs xPtr x R ⋆ _) m4)
            have s8 := sep_mono (P' := BigRat.AtRat st4 twoP 2) (fun _ h => BigRat.At.mono hPS4.2 h)
              (by framecalc using s7 : (BigRat.AtRat st3 twoP 2 ⋆ _) m4)
            framecalc using s8
          refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStep04.2.2.1 rfl 144#64 rfl (by decide)
            (by framecalc using hm4Ctx) (fun uP ar1 m5 har1 hExt1 hm5 => ?_)
          refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
            (by framecalc using hm5) (fun vP ar2 m6 har2 hExt2 hm6 => ?_)
          have hStep06 := CaStep.trans hStep04
            (CaStep.of_arena hStep04.1 har2 (ArenaState.Extends.trans hExt1 hExt2))
          have hFailA : Q (0#64, ()) m6 := hFail st4 ar2 cs _ m6 hStep06 (by framecalc using hm6)
          fbranch hu0 huNz; · exact hFailA
          fbranch hv0 hvNz; · exact hFailA
          simp only [show uP ≠ 0#64 from huNz, show vP ≠ 0#64 from hvNz, ↓reduceIte] at hm6
          have hm6Sl : (CaCtxFullAt L ctx st4 ar2 cs ⋆ CaFullSlot uP ⋆ CaFullSlot vP ⋆
              BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆ BigRat.AtRat st4 hmP ((qa - qc) / 2) ⋆
              BigRat.AtRat st4 bP qb ⋆ BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆
              BigRat.AtRat st4 twoP 2 ⋆ CaFullSlot resPtr ⋆
              CaReadPre L st4 cs xPtr x R ⋆ PExtra) m6 := by
            have s1 := sep_mono (P' := CaFullSlot uP) (fun _ h => caHdrSlot_to_caFullSlot h)
              (by framecalc using hm6 : (region uP 144 ⋆ _) m6)
            have s2 := sep_mono (P' := CaFullSlot vP) (fun _ h => caHdrSlot_to_caFullSlot h)
              (by framecalc using s1 : (region vP 144 ⋆ _) m6)
            framecalc using s2
          have hPreU : (CaCtxFullAt L ctx st4 ar2 cs ⋆ CaFullSlot uP ⋆
              (fun mR => BigRatReads st4 mR hpP ((qa + qc) / 2) ∧
                (CaFullSlot vP ⋆ BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆
                 BigRat.AtRat st4 hmP ((qa - qc) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
                 BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
                 CaFullSlot resPtr ⋆ CaReadPre L st4 cs xPtr x R ⋆ PExtra) mR)) m6 := by
            obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm6Sl :
              ((CaCtxFullAt L ctx st4 ar2 cs ⋆ CaFullSlot uP) ⋆
               (CaFullSlot vP ⋆ BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆
                BigRat.AtRat st4 hmP ((qa - qc) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
                BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
                CaFullSlot resPtr ⋆ CaReadPre L st4 cs xPtr x R ⋆ PExtra)) m6)
            exact sep_iff.mpr
              ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
          refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar2, cs, (qa + qc) / 2, _, hStep06.1, har2, hPreU,
            fun rcU stU arU csU uE mU hrcU hStepU => ?_⟩
          dsimp only; refine ⟨fun h1U hwfU hscU hDenU hmU => ?_, fun h0U hmU => ?_⟩
          · subst h1U; fbranch hbadU _hokU; · exact absurd hbadU (by decide)
            have hStep0U := CaStep.trans hStep06 hStepU
            have hcsUWf : csU.Wf L :=
              (caCtxFullAt_unpack
                (by framecalc using hmU : (CaCtxFullAt L ctx stU arU csU ⋆ _) mU)).1
            have hmU' : (CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP ⋆
                (fun mR => BigRatReads stU mR hmP ((qa - qc) / 2) ∧
                  (CaFullAt stU uP uE ⋆ BigRat.AtRat stU hmP ((qa - qc) / 2) ⋆
                   BigRat.AtRat stU bP qb ⋆ CaFullSlot resPtr ⋆ CaReadPre L stU csU xPtr x R ⋆
                   BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆ BigRat.AtRat st4 aP qa ⋆
                   BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆ PExtra) mR)) mU := by
              have s1 := sep_mono (P' := BigRat.AtRat stU hmP ((qa - qc) / 2))
                (fun _ h => BigRat.At.mono hStepU.2.1 h)
                  (by framecalc using hmU : (BigRat.AtRat st4 hmP _ ⋆ _) mU)
              have s2 := sep_mono (P' := BigRat.AtRat stU bP qb)
                (fun _ h => BigRat.At.mono hStepU.2.1 h)
                  (by framecalc using s1 : (BigRat.AtRat st4 bP qb ⋆ _) mU)
              have s3 := sep_mono (P' := CaReadPre L stU csU xPtr x R)
                (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepU.2.1 hStepU.2.2.2.2.1 hr, hR⟩)
                (by framecalc using s2 : (CaReadPre L st4 cs xPtr x R ⋆ _) mU)
              obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using s3 :
                ((CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP) ⋆
                 (CaFullAt stU uP uE ⋆ BigRat.AtRat stU hmP ((qa - qc) / 2) ⋆
                  BigRat.AtRat stU bP qb ⋆ CaFullSlot resPtr ⋆ CaReadPre L stU csU xPtr x R ⋆
                  BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆ BigRat.AtRat st4 aP qa ⋆
                  BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆ PExtra)) mU)
              exact sep_iff.mpr
                ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
            refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stU, arU, csU, (qa - qc) / 2, _, hStep0U.1, hStep0U.2.2.1, hmU',
              fun rcV stV arV csV vE mV hrcV hStepV => ?_⟩
            dsimp only; refine ⟨fun h1V hwfV hscV hDenV hmV => ?_, fun h0V hmV => ?_⟩
            · subst h1V; fbranch hbadV _hokV; · exact absurd hbadV (by decide)
              have hStep0V := CaStep.trans hStep0U hStepV
              have hmV' : (CaCtxFullAt L ctx stV arV csV ⋆ CaFullAt stV uP uE ⋆
                  CaFullAt stV vP vE ⋆ BigRat.AtRat stV bP qb ⋆ CaFullSlot resPtr ⋆
                  CaReadPre L stV csV xPtr x R ⋆ BigRat.AtRat stU hmP ((qa - qc) / 2) ⋆
                  BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆ BigRat.AtRat st4 aP qa ⋆
                  BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆ PExtra) mV := by
                have s1 :=
                  sep_mono (P' := CaFullAt stV uP uE) (fun _ h => CaFullAt.mono hStepV.2.1 h)
                  (by framecalc using hmV : (CaFullAt stU uP uE ⋆ _) mV)
                have s2 :=
                  sep_mono (P' := BigRat.AtRat stV bP qb) (fun _ h => BigRat.At.mono hStepV.2.1 h)
                  (by framecalc using s1 : (BigRat.AtRat stU bP qb ⋆ _) mV)
                have s3 := sep_mono (P' := CaReadPre L stV csV xPtr x R)
                  (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepV.2.1 hStepV.2.2.2.2.1 hr, hR⟩)
                  (by framecalc using s2 : (CaReadPre L stU csU xPtr x R ⋆ _) mV)
                framecalc using s3
              have hPNN : (0 : CReal) ≤ CReal.ofRat ((qa + qc) / 2) :=
                (CReal.ofRat_le_iff 0 _).mpr (by grind)
              have hMNN : (0 : CReal) ≤ CReal.ofRat ((qa - qc) / 2) :=
                (CReal.ofRat_le_iff 0 _).mpr hHMNN
              have hDenU' : caDen csV.toRef uE = some (cSqrt (CReal.ofRat ((qa + qc) / 2)), 0) := by
                rw [caDen_mono_ctx hcsUWf hStepV.2.2.2.2.1 hDenU, caComplexSqrt_real_nonneg hPNN]
              have hDenV' : caDen csV.toRef vE = some (cSqrt (CReal.ofRat ((qa - qc) / 2)), 0) := by
                rw [hDenV, caComplexSqrt_real_nonneg hMNN]
              have hscUV : caFieldScale csV (caElemFieldIdx uE) = 1 := by
                rw [caFieldScale_elem_mono hcsUWf hStepV.2.2.2.2.1 hwfU]; exact hscU
              have hdNNR : (0 : Rat) ≤ (d : Rat) := Rat.intCast_nonneg.mpr hdGe0
              refine wp_join0 (fun mC => ∃ stC arC csC resE P',
                  CaStep st stC ar arC cs csC ∧ CaElemWf csC resE ∧
                  caFieldScale csC (caElemFieldIdx resE) = 1 ∧
                  caDen csC.toRef resE =
                    some
                      (caComplexSqrt
                        (CReal.ofRat qa + CReal.ofRat qb * cSqrt (CReal.ofRat (d : Rat)), 0)) ∧
                  (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC resPtr resE ⋆
                   CaReadPre L stC csC xPtr x R ⋆ P') mC)
                (fun _ mC ⟨stC, arC, csC, resE, P', hStepC, hwfR, hscR, hDenR, hmC⟩ => by
                  simp only [Blocks.get]
                  have hCertPre : (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC resPtr resE ⋆
                      CaReadPre L stC csC xPtr x (CaReadPre L stC csC xPtr x R ⋆ P')) mC := by
                    obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hmC :
                      ((CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC resPtr resE) ⋆
                       (CaReadPre L stC csC xPtr x R ⋆ P')) mC)
                    obtain ⟨mX, mP, huX, hdX, ⟨hRdX, _⟩, _⟩ := sep_iff.mp hO
                    exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
                      ⟨CaReadable.mono_mem (by rw [← huX]; exact memSub_union_left hdX) hRdX, hO⟩⟩
                  refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, stC, arC, csC, resE, x, _, hStepC.1, hStepC.2.2.1, hwfR,
                    caElemWf_mono_ctx hStepC.2.2.2.2.1 hwfX, hCertPre,
                    fun rcC stC' arC' csC' resE' mC' hrcC hStepC' => ?_⟩
                  dsimp only; refine
                                ⟨fun h1C hwfR' hscR' _ hKeepSqrt _ hmC' => ?_, fun h0C hmC' => ?_⟩
                  · subst h1C; wp_unfold
                    have s1 := sep_mono (P' := CaReadPre L stC' csC' xPtr x R)
                      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepC'.2.1 hStepC'.2.2.2.2.1 hr, hR⟩)
                      (by framecalc using hmC' : (CaReadPre L stC csC xPtr x R ⋆ _) mC')
                    refine hSucc stC' arC' csC' resE' _ mC' (CaStep.trans hStepC hStepC') hwfR'
                      (hscR' hscR) (fun z hz hcq => ?_) (by framecalc using s1)
                    have hzEq := hDenX z hz hcq
                    rw [hzEq]
                    exact hKeepSqrt _
                      (by rw [← hzEq]; exact caDen_mono_ctx hcsWf hStepC.2.2.2.2.1 hz) hDenR
                  · subst h0C; wp_unfold
                    have s1 := sep_mono (P' := CaReadPre L stC' csC' xPtr x R)
                      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepC'.2.1 hStepC'.2.2.2.2.1 hr, hR⟩)
                      (by framecalc using hmC' : (CaReadPre L stC csC xPtr x R ⋆ _) mC')
                    exact hFail stC' arC' csC' _ mC' (CaStep.trans hStepC hStepC')
                      (by framecalc using s1))
                (fun Jcert hJcert => ?_)
              wp_unfold
              obtain ⟨bNumH, hldBN, hDenBN⟩ :=
                bigRatAtRat_load_num (by framecalc using hmV' : (BigRat.AtRat stV bP qb ⋆ _) mV)
              obtain ⟨FpV, hSpPV, _, _⟩ :=
                caCtxFullAt_split_pool
                  (by framecalc using hmV' : (CaCtxFullAt L ctx stV arV csV ⋆ _) mV)
              refine ⟨bNumH, hldBN, ?_⟩
              refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨stV, qb.num, _, hStep0V.1, hDenBN, by framecalc using hSpPV, ?_⟩
              dsimp only; wp_unfold
              let RestV := BigRat.AtRat stV bP qb ⋆ CaReadPre L stV csV xPtr x R ⋆
                BigRat.AtRat stU hmP ((qa - qc) / 2) ⋆ BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆
                BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆ PExtra
              have hBinPre : (CaCtxFullAt L ctx stV arV csV ⋆
                  CaBinPre L stV csV resPtr uP vP uE vE
                    (CaFullAt stV uP uE ⋆ CaFullAt stV vP vE ⋆ RestV)) mV :=
                caFullSlot_readable_to_binPre_ctx (by dsimp only [RestV]; framecalc using hmV')
                  (fun _ hR =>
                    Or.inl
                      (caFullAt_to_caReads (R := CaFullAt stV vP vE ⋆ RestV)
                        (by framecalc using hR)))
                  (fun _ hR =>
                    Or.inl
                      (caFullAt_to_caReads (R := CaFullAt stV uP uE ⋆ RestV)
                        (by framecalc using hR)))
              fbranch hNegB hPosB
              · have hqbLt : qb < 0 := rat_lt_zero_iff_num.mpr (by
                  by_cases h : qb.num < 0
                  · exact h
                  · simp only [h, ↓reduceIte] at hNegB; exact absurd rfl hNegB)
                refine wp_call_spec hCaSub ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stV, arV, csV, uE, vE, _, hStep0V.1, hStep0V.2.2.1,
                  caElemWf_mono_ctx hStepV.2.2.2.2.1 hwfU, hwfV, hBinPre,
                  fun rcS stS arS csS resE mS hrcS hStepS => ?_⟩
                dsimp only; refine ⟨fun h1S hwfR hscR hDenR _ hmS => ?_, fun h0S hmS => ?_⟩
                · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
                  dsimp only [RestV] at hmS
                  have s1 := sep_mono (P' := CaReadPre L stS csS xPtr x R)
                    (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepS.2.1 hStepS.2.2.2.2.1 hr, hR⟩)
                    (by framecalc using hmS : (CaReadPre L stV csV xPtr x R ⋆ _) mS)
                  refine hJcert mS ⟨stS, arS, csS, resE, _, CaStep.trans hStep0V hStepS, hwfR,
                    hscR hscUV hscV, ?_, by framecalc using s1⟩
                  rw [hDenR (caFieldCompatible_of_scale_one hscUV hscV) _ _ hDenU' hDenV' trivial]
                  have hqp := caSqrtDenest_quad_principal hdNNR hqaPos hqcNN hHMNN hNorm
                  simp only [hqbLt, ↓reduceIte] at hqp
                  rw [← hqp]; congr 1; apply CComplex.ext <;> dsimp only [CComplex.cSub] <;> grind
                · subst h0S; fbranch _hokS hbadS
                  · wp_unfold; dsimp only [RestV] at hmS
                    have s1 := sep_mono (P' := CaReadPre L stS csS xPtr x R)
                      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepS.2.1 hStepS.2.2.2.2.1 hr, hR⟩)
                      (by framecalc using hmS : (CaReadPre L stV csV xPtr x R ⋆ _) mS)
                    exact hFail stS arS csS _ mS (CaStep.trans hStep0V hStepS)
                      (by framecalc using s1)
                  · exact absurd rfl hbadS
              · have hqbGe : ¬ qb < 0 := fun hlt => by
                  have hn := rat_lt_zero_iff_num.mp hlt
                  simp only [hn, ↓reduceIte] at hPosB; exact absurd hPosB (by decide)
                refine wp_call_spec hCaAdd ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stV, arV, csV, uE, vE, _, hStep0V.1, hStep0V.2.2.1,
                  caElemWf_mono_ctx hStepV.2.2.2.2.1 hwfU, hwfV, hBinPre,
                  fun rcA stA arA csA resE mA hrcA hStepA => ?_⟩
                dsimp only; refine ⟨fun h1A hwfR hscR hDenR _ hmA => ?_, fun h0A hmA => ?_⟩
                · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
                  dsimp only [RestV] at hmA
                  have s1 := sep_mono (P' := CaReadPre L stA csA xPtr x R)
                    (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepA.2.1 hStepA.2.2.2.2.1 hr, hR⟩)
                    (by framecalc using hmA : (CaReadPre L stV csV xPtr x R ⋆ _) mA)
                  refine hJcert mA ⟨stA, arA, csA, resE, _, CaStep.trans hStep0V hStepA, hwfR,
                    hscR hscUV hscV, ?_, by framecalc using s1⟩
                  rw [hDenR (caFieldCompatible_of_scale_one hscUV hscV) _ _ hDenU' hDenV' trivial]
                  have hqp := caSqrtDenest_quad_principal hdNNR hqaPos hqcNN hHMNN hNorm
                  simp only [hqbGe, ↓reduceIte] at hqp
                  rw [← hqp]; congr 1; apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
                · subst h0A; fbranch _hokA hbadA
                  · wp_unfold; dsimp only [RestV] at hmA
                    have s1 := sep_mono (P' := CaReadPre L stA csA xPtr x R)
                      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepA.2.1 hStepA.2.2.2.2.1 hr, hR⟩)
                      (by framecalc using hmA : (CaReadPre L stV csV xPtr x R ⋆ _) mA)
                    exact hFail stA arA csA _ mA (CaStep.trans hStep0V hStepA)
                      (by framecalc using s1)
                  · exact absurd rfl hbadA
            · subst h0V; fbranch _hokV hbadV
              · wp_unfold
                have s1 := sep_mono (P' := CaReadPre L stV csV xPtr x R)
                  (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepV.2.1 hStepV.2.2.2.2.1 hr, hR⟩)
                  (by framecalc using hmV : (CaReadPre L stU csU xPtr x R ⋆ _) mV)
                exact hFail stV arV csV _ mV (CaStep.trans hStep0U hStepV) (by framecalc using s1)
              · exact absurd rfl hbadV
          · subst h0U; fbranch _hokU hbadU
            · wp_unfold
              have s1 := sep_mono (P' := CaReadPre L stU csU xPtr x R)
                (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hStepU.2.1 hStepU.2.2.2.2.1 hr, hR⟩)
                (by framecalc using hmU : (CaReadPre L st4 cs xPtr x R ⋆ _) mU)
              exact hFail stU arU csU _ mU (CaStep.trans hStep06 hStepU) (by framecalc using s1)
            · exact absurd rfl hbadU
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold
            exact hFailP st4 _ m4 ⟨hPS4.1, PoolState.Extends.trans hPS03.2 hPS4.2⟩
              (by framecalc using hm4)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold
          exact hFailP st3 _ m3 ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩
            (by framecalc using hm3)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        exact hFailP st2 _ m2 ⟨hPS2.1, PoolState.Extends.trans hPS1.2 hPS2.2⟩
          (by framecalc using hm2)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFailP st1 _ m1 hPS1 (by framecalc using hm1)
    · exact absurd rfl hbad1

private theorem qPolyOfZPoly_pair {c0 c1 : Int} {den : Nat} (hden : 0 < den)
    (hNorm : zPolyIsNormal [c0, c1]) :
    qPolyOfZPoly [c0, c1] den = [(c0 : Rat) / (den : Rat), (c1 : Rat) / (den : Rat)] := by
  have hc1Ne : c1 ≠ 0 := by
    intro h0; subst h0
    have : zPolyNormalise [c0, 0] = if c0 = 0 then [] else [c0] := rfl
    unfold zPolyIsNormal at hNorm; rw [this] at hNorm
    split at hNorm <;> cases hNorm
  have hq1Ne : (c1 : Rat) / (den : Rat) ≠ 0 := by
    intro h0
    have hdNe : (den : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hden; grind
    have hmul := congrArg (· * (den : Rat)) h0
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one, Rat.zero_mul] at hmul
    rw [← Rat.intCast_zero] at hmul
    exact hc1Ne (Rat.intCast_inj.mp hmul)
  have h1 : qPolyNormalise [(c1 : Rat) / (den : Rat)] = [(c1 : Rat) / (den : Rat)] := by
    change (if (c1 : Rat) / (den : Rat) = 0 then [] else [(c1 : Rat) / (den : Rat)]) = _
    simp only [hq1Ne, ↓reduceIte]
  unfold qPolyOfZPoly
  simp only [List.map_cons, List.map_nil]
  change (match qPolyNormalise [(c1 : Rat) / (den : Rat)] with
    | [] => if (c0 : Rat) / (den : Rat) = 0 then [] else [(c0 : Rat) / (den : Rat)]
    | cs' => (c0 : Rat) / (den : Rat) :: cs') = _
  rw [h1]

private theorem qPolyOfZPoly_length_eq {cs : FmpzPoly} {den : Nat} (hden : 0 < den)
    (hNorm : zPolyIsNormal cs) : (qPolyOfZPoly cs den).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      have haNe : a ≠ 0 := by
        intro h0; subst h0; unfold zPolyIsNormal at hNorm
        change [0] = [] at hNorm; cases hNorm
      have hqNe : (a : Rat) / (den : Rat) ≠ 0 := by
        intro h0
        have hdNe : (den : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hden; grind
        have hmul := congrArg (· * (den : Rat)) h0
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one, Rat.zero_mul,
          ← Rat.intCast_zero] at hmul
        exact haNe (Rat.intCast_inj.mp hmul)
      unfold qPolyOfZPoly
      simp only
        [List.map_cons, List.map_nil, qPolyNormalise, hqNe, ↓reduceIte, List.length_singleton]
    | cons b bs =>
      have hNormR : zPolyIsNormal (b :: bs) := by
        unfold zPolyIsNormal at hNorm ⊢
        unfold zPolyNormalise at hNorm
        cases hEq : zPolyNormalise (b :: bs) with
        | nil =>
          rw [hEq] at hNorm
          by_cases ha0 : a = 0 <;> simp [ha0] at hNorm
        | cons r rs => rw [hEq] at hNorm; injection hNorm
      have hLenR := ih hNormR
      have hRNe : qPolyOfZPoly (b :: bs) den ≠ [] := by
        intro h0; rw [h0] at hLenR; simp at hLenR
      unfold qPolyOfZPoly at hRNe hLenR ⊢
      simp only [List.map_cons] at hRNe hLenR ⊢
      change
        (match qPolyNormalise (List.map (fun c : Int => (c : Rat) / (den : Rat)) (b :: bs)) with
        | [] => if (a : Rat) / (den : Rat) = 0 then [] else [(a : Rat) / (den : Rat)]
        | cs' => (a : Rat) / (den : Rat) :: cs').length = _
      cases hq : qPolyNormalise (List.map (fun c : Int => (c : Rat) / (den : Rat)) (b :: bs)) with
      | nil => exact absurd hq hRNe
      | cons r rs =>
        simp only [List.map_cons] at hq
        rw [hq] at hLenR; simp [List.length_cons, hLenR]

private theorem caSqrtDenest_br_compute (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBrFromI64 : Γ.Has "br_from_i64" CaDeps.brFromI64OomSpec)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec)
    (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrMul : Γ.Has "br_mul" CaDeps.brMulOomSpec)
    (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec)
    (hBrSqrt : Γ.Has "ca_br_sqrt_exact" caBrSqrtExactFullSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dBi aP bP dRP a2P b2P db2P normP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {fi : Nat} {poly : FmpqPoly} {qa qb : Rat} {d : Int}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L)
    (hwfX : CaElemWf cs (.nf fi poly)) (hDenD : BigInt.Denotes st0 dBi d)
    (hDenG1 : d = -1 → ∀ z, caDen cs.toRef (.nf fi poly) = some z → cs.CanonQuad →
      z = (CReal.ofRat qa, CReal.ofRat qb))
    (hDenG2 : 0 ≤ d → ∀ z, caDen cs.toRef (.nf fi poly) = some z → cs.CanonQuad →
      z = (CReal.ofRat qa + CReal.ofRat qb * cSqrt (CReal.ofRat (d : Rat)), 0))
    (hLoadX : ∀ {st' : PoolState} {m' : Mem 64} {F' : Mem 64 → Prop},
      st0.Extends st' →
        (CaCtxFullAt L ctx st' ar0 cs ⋆ CaReadPre L st' cs xPtr (.nf fi poly) R ⋆ F') m' →
      ∃ (cPtr denH h0 h1 : BitVec 64) (c0 c1 den : Int), 0 < den ∧
        qa = (c0 : Rat) / (den : Rat) ∧ qb = (c1 : Rat) / (den : Rat) ∧
        loadVal m' i64 (xPtr + 32#64) = some cPtr ∧ loadVal m' i64 (xPtr + 40#64) = some denH ∧
        loadVal m' i64 cPtr = some h0 ∧ loadVal m' i64 (cPtr + 8#64) = some h1 ∧
        BigInt.Denotes st' denH den ∧ BigInt.Denotes st' h0 c0 ∧ BigInt.Denotes st' h1 c1)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.Slot aP ⋆ BigRat.Slot bP ⋆ BigRat.Slot dRP ⋆
            BigRat.Slot a2P ⋆ BigRat.Slot b2P ⋆ BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆
            BigRat.Slot cP ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.Slot twoP ⋆
            CaFullSlot resPtr ⋆ CaReadPre L st0 cs xPtr (.nf fi poly) R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st' cs' xPtr (.nf fi poly) R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef (.nf fi poly) = some z → cs.CanonQuad →
        caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
        CaReadPre L st' cs' xPtr (.nf fi poly) R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (caSqrtDenestBrComputeExpr L.poolPtr L.arenaPtr ctx resPtr xPtr dBi aP bP dRP a2P b2P db2P
        normP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestBrComputeExpr]
  wp_unfold
  obtain
    ⟨cPtr0, denH0, h0, _, c0, _, den0, hden0Pos, hqaEq, _, hldC0, hldD0, hldH0, _, hDenD0, hDenH0,
      _⟩ :=
    hLoadX (PoolState.Extends.refl st0)
      (by framecalc using hm0 :
        (CaCtxFullAt L ctx st0 ar0 cs ⋆ CaReadPre L st0 cs xPtr (.nf fi poly) R ⋆ _) m0)
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ _) m0)
  have hFailP : ∀ (st' : PoolState) (P : Mem 64 → Prop) (m' : Mem 64), CaPoolStep st0 st' →
      (BiPool.At L.poolPtr st' ⋆ Fp st0 ⋆ P ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st0 cs xPtr (.nf fi poly) R) m' → Q (0#64, ()) m' := fun st' P m' hPS' hm' => by
    have s1 := sep_mono (P' := Fp st') (fun _ h => hMoP st0 st' _ hPS'.2 h)
      (by framecalc using hm' : (Fp st0 ⋆ _) m')
    have s2 := hReP st' _ m' (by framecalc using s1)
    have s3 := sep_mono (P' := CaReadPre L st' cs xPtr (.nf fi poly) R)
      (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hPS'.2 (CaCtxState.Extends.refl cs) hr, hR⟩)
      (by framecalc using s2 : (CaReadPre L st0 cs xPtr (.nf fi poly) R ⋆ _) m')
    exact hFail st' ar0 cs _ m' (CaStep.trans hStep0 (CaStep.of_pool hPS' hStep0.2.2.1))
      (by framecalc using s3)
  refine
    ⟨cPtr0, hldC0, h0, by
        simpa only [show (0 : BitVec 64) * 8 = 0#64 by decide, BitVec.add_zero] using hldH0,
    denH0, hldD0, ?_⟩
  refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, c0, den0, _, hStep0.1, hDenH0, hDenD0, by framecalc using hSpP,
    fun rc1 st1 m1 hrc1 hst1 hExt1 => ?_⟩
  dsimp only; refine ⟨fun h11 hzd1 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    wp_unfold
    have hPS01 : CaPoolStep st0 st1 := ⟨hst1, hExt1⟩
    rw [bigRat_mkNorm_eq_ofRat c0 den0 hzd1, ← hqaEq] at hm1
    have hm1S3 := by
      have s1 := sep_mono (P' := Fp st1) (fun _ h => hMoP st0 st1 _ hExt1 h)
        (by framecalc using hm1 : (Fp st0 ⋆ _) m1)
      have s2 := hReP st1 _ m1 (by framecalc using s1)
      exact sep_mono (P' := CaReadPre L st1 cs xPtr (.nf fi poly) R)
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hExt1 (CaCtxState.Extends.refl cs) hr, hR⟩)
        (by framecalc using s2 : (CaReadPre L st0 cs xPtr (.nf fi poly) R ⋆ _) m1)
    obtain
      ⟨cPtr1, denH1, _, h1, _, c1, den1, hden1Pos, _, hqbEq, hldC1, hldD1, _, hldH1, hDenD1, _,
        hDenH1⟩ :=
      hLoadX hExt1 (by framecalc using hm1S3 :
        (CaCtxFullAt L ctx st1 ar0 cs ⋆ CaReadPre L st1 cs xPtr (.nf fi poly) R ⋆ _) m1)
    refine ⟨cPtr1, hldC1, h1, by simpa only [show (1 : BitVec 64) * 8 = 8#64 by decide] using hldH1,
      denH1, hldD1, ?_⟩
    refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, c1, den1, _, hst1, hDenH1, hDenD1, by framecalc using hm1,
      fun rc2 st2 m2 hrc2 hst2 hExt2 => ?_⟩
    dsimp only; refine ⟨fun h12 hzd2 hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      wp_unfold
      have hPS02 : CaPoolStep st0 st2 := ⟨hst2, PoolState.Extends.trans hExt1 hExt2⟩
      rw [bigRat_mkNorm_eq_ofRat c1 den1 hzd2, ← hqbEq] at hm2
      refine wp_call_spec hBrFromI64 ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, _, hst2, by framecalc using hm2, fun rc3 st3 m3 hrc3 hPS3 => ?_⟩
      dsimp only; refine ⟨fun h13 hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        wp_unfold
        have hPS03 : CaPoolStep st0 st3 := ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩
        have hTwo2 : ((BitVec.signExtend 64 (2 : BitVec 32)).toInt : Rat) = 2 := by decide
        rw [hTwo2] at hm3
        -- Store `d_r->num = d_bi; d_r->den = 3`
        obtain ⟨mDR, mODR, huDR, hdDR, ⟨w0, w1, hDR⟩, hODR⟩ := sep_iff.mp
          (by framecalc using hm3 : (BigRat.Slot dRP ⋆ _) m3)
        have hm3DR := sep_iff.mpr ⟨mDR, mODR, huDR, hdDR, hDR, hODR⟩
        obtain ⟨hstDR1, hmDR1⟩ :=
          store_cell64 (m := m3) dBi (by framecalc using hm3DR : (cell64 dRP w0 ⋆ _) m3)
        refine ⟨hstDR1, ?_⟩; generalize storeMem m3 i64 dRP dBi = ms1 at hmDR1 ⊢
        obtain ⟨hstDR2, hmDR2⟩ :=
          store_cell64 3#64 (by framecalc using hmDR1 : (cell64 (dRP + 8#64) w1 ⋆ _) ms1)
        refine ⟨hstDR2, ?_⟩; generalize storeMem ms1 i64 (dRP + 8#64) 3#64 = ms2 at hmDR2 ⊢
        have hmDRAt : (BiPool.At L.poolPtr st3 ⋆ BigRat.AtRat st3 aP qa ⋆ BigRat.AtRat st3 bP qb ⋆
            BigRat.AtRat st3 dRP (d : Rat) ⋆ BigRat.AtRat st3 twoP 2 ⋆ BigRat.Slot a2P ⋆
            BigRat.Slot b2P ⋆ BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆ BigRat.Slot cP ⋆
            BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ Fp st0 ⋆ CaFullSlot resPtr ⋆
            CaReadPre L st0 cs xPtr (.nf fi poly) R ⋆ PExtra) ms2 := by
          obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by framecalc using hmDR2 :
            ((cell64 dRP dBi ⋆ cell64 (dRP + 8#64) 3#64) ⋆ _) ms2)
          have hAtD : BigRat.AtRat st3 dRP (d : Rat) m1 := by
            have hOneD : BigInt.Denotes st3 3#64 1 :=
              Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
            refine ⟨dBi, 3#64, h1, ?_, ?_⟩
            · simpa [BigRat.ofRat] using BigInt.Denotes.mono hPS03.2 hDenD
            · simpa [BigRat.ofRat] using hOneD
          have s0 := sep_iff.mpr ⟨m1, m2, hu, hd, hAtD, h2⟩
          have s1 := sep_mono (P' := BigRat.AtRat st3 aP qa)
            (fun _ h => BigRat.At.mono (PoolState.Extends.trans hExt2 hPS3.2) h)
            (by framecalc using s0 : (BigRat.At st1 aP (BigRat.ofRat qa) ⋆ _) ms2)
          have s2 := sep_mono (P' := BigRat.AtRat st3 bP qb) (fun _ h => BigRat.At.mono hPS3.2 h)
            (by framecalc using s1 : (BigRat.At st2 bP (BigRat.ofRat qb) ⋆ _) ms2)
          framecalc using s2
        -- `br_mul(a2, a, a)` -> `br_mul(b2, b, b)` -> `br_mul(db2, d_r, b2)` -> `br_sub(norm, a2,
        -- db2)`
        refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
        refine ⟨st3, qa, qa, _, hPS3.1, trivial, caBrBin_sq_pre (by framecalc using hmDRAt),
          fun rc4 st4 m4 hrc4 hPS4 => ?_⟩
        dsimp only; refine ⟨fun h14 hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hPS04 : CaPoolStep st0 st4 := ⟨hPS4.1, PoolState.Extends.trans hPS03.2 hPS4.2⟩
          have hm4' := sep_mono (P' := BigRat.AtRat st4 bP qb) (fun _ h => BigRat.At.mono hPS4.2 h)
            (by framecalc using hm4 : (BigRat.AtRat st3 bP qb ⋆ _) m4)
          refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
          refine ⟨st4, qb, qb, _, hPS4.1, trivial, caBrBin_sq_pre (by framecalc using hm4'),
            fun rc5 st5 m5 hrc5 hPS5 => ?_⟩
          dsimp only; refine ⟨fun h15 hm5 => ?_, fun h05 hm5 => ?_⟩
          · subst h15; fbranch hbad5 _hok5; · exact absurd hbad5 (by decide)
            have hPS05 : CaPoolStep st0 st5 := ⟨hPS5.1, PoolState.Extends.trans hPS04.2 hPS5.2⟩
            have hm5' := sep_mono (P' := BigRat.AtRat st5 dRP (d : Rat))
              (fun _ h => BigRat.At.mono (PoolState.Extends.trans hPS4.2 hPS5.2) h)
              (by framecalc using hm5 : (BigRat.AtRat st3 dRP (d : Rat) ⋆ _) m5)
            refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
            refine
              ⟨st5, (d : Rat), qb * qb, _, hPS5.1, trivial,
                caBrBin_disj_pre (by framecalc using hm5'),
              fun rc6 st6 m6 hrc6 hPS6 => ?_⟩
            dsimp only; refine ⟨fun h16 hm6 => ?_, fun h06 hm6 => ?_⟩
            · subst h16; fbranch hbad6 _hok6; · exact absurd hbad6 (by decide)
              have hPS06 : CaPoolStep st0 st6 := ⟨hPS6.1, PoolState.Extends.trans hPS05.2 hPS6.2⟩
              have hm6' := sep_mono (P' := BigRat.AtRat st6 a2P (qa * qa))
                (fun _ h => BigRat.At.mono (PoolState.Extends.trans hPS5.2 hPS6.2) h)
                (by framecalc using hm6 : (BigRat.AtRat st4 a2P (qa * qa) ⋆ _) m6)
              refine wp_call_spec hBrSub ?_; dsimp only [vals, Arg.val]
              refine ⟨st6, qa * qa, (d : Rat) * (qb * qb), _, hPS6.1, trivial,
                caBrBin_disj_pre (by framecalc using hm6'), fun rc7 st7 m7 hrc7 hPS7 => ?_⟩
              dsimp only; refine ⟨fun h17 hm7 => ?_, fun h07 hm7 => ?_⟩
              · subst h17; fbranch hbad7 _hok7; · exact absurd hbad7 (by decide)
                have hPS07 : CaPoolStep st0 st7 := ⟨hPS7.1, PoolState.Extends.trans hPS06.2 hPS7.2⟩
                have hStep07 := CaStep.trans hStep0 (CaStep.of_pool hPS07 hStep0.2.2.1)
                have hm7Ctx : (CaCtxFullAt L ctx st7 ar0 cs ⋆ BigRat.Slot cP ⋆
                    (fun mR => BigRatReads st7 mR normP (qa * qa - (d : Rat) * (qb * qb)) ∧
                      (BigRat.AtRat st7 normP (qa * qa - (d : Rat) * (qb * qb)) ⋆
                       BigRat.AtRat st7 aP qa ⋆ BigRat.AtRat st7 bP qb ⋆ BigRat.AtRat st7 twoP 2 ⋆
                       BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st5 dRP (d : Rat) ⋆
                       BigRat.AtRat st6 a2P (qa * qa) ⋆ BigRat.AtRat st5 b2P (qb * qb) ⋆
                       BigRat.AtRat st6 db2P ((d : Rat) * (qb * qb)) ⋆
                       CaFullSlot resPtr ⋆ CaReadPre L st7 cs xPtr (.nf fi poly) R ⋆
                         PExtra) mR)) m7 := by
                  have s1 := sep_mono (P' := Fp st7) (fun _ h => hMoP st0 st7 _ hPS07.2 h)
                    (by framecalc using hm7 : (Fp st0 ⋆ _) m7)
                  have s2 := hReP st7 _ m7 (by framecalc using s1)
                  have s3 := sep_mono (P' := BigRat.AtRat st7 aP qa)
                    (fun _ h =>
                      BigRat.At.mono
                        (PoolState.Extends.trans hPS4.2
                          (PoolState.Extends.trans hPS5.2 (PoolState.Extends.trans hPS6.2 hPS7.2)))
                            h)
                    (by framecalc using s2 : (BigRat.AtRat st3 aP qa ⋆ _) m7)
                  have s4 := sep_mono (P' := BigRat.AtRat st7 bP qb)
                    (fun _ h =>
                      BigRat.At.mono
                        (PoolState.Extends.trans hPS5.2 (PoolState.Extends.trans hPS6.2 hPS7.2)) h)
                    (by framecalc using s3 : (BigRat.AtRat st4 bP qb ⋆ _) m7)
                  have s5 := sep_mono (P' := BigRat.AtRat st7 twoP 2)
                    (fun _ h =>
                      BigRat.At.mono
                        (PoolState.Extends.trans hPS4.2
                          (PoolState.Extends.trans hPS5.2 (PoolState.Extends.trans hPS6.2 hPS7.2)))
                            h)
                    (by framecalc using s4 : (BigRat.AtRat st3 twoP 2 ⋆ _) m7)
                  have s6 := sep_mono (P' := CaReadPre L st7 cs xPtr (.nf fi poly) R)
                    (fun _ ⟨hr, hR⟩ =>
                      ⟨CaReadable.mono hPS07.2 (CaCtxState.Extends.refl cs) hr, hR⟩)
                    (by framecalc using s5 : (CaReadPre L st0 cs xPtr (.nf fi poly) R ⋆ _) m7)
                  obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using s6 :
                    ((CaCtxFullAt L ctx st7 ar0 cs ⋆ BigRat.Slot cP) ⋆
                     (BigRat.AtRat st7 normP (qa * qa - (d : Rat) * (qb * qb)) ⋆
                      BigRat.AtRat st7 aP qa ⋆ BigRat.AtRat st7 bP qb ⋆ BigRat.AtRat st7 twoP 2 ⋆
                      BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st5 dRP (d : Rat) ⋆
                      BigRat.AtRat st6 a2P (qa * qa) ⋆ BigRat.AtRat st5 b2P (qb * qb) ⋆
                      BigRat.AtRat st6 db2P ((d : Rat) * (qb * qb)) ⋆
                      CaFullSlot resPtr ⋆ CaReadPre L st7 cs xPtr (.nf fi poly) R ⋆ PExtra)) m7)
                  exact sep_iff.mpr
                    ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
                -- `ca_br_sqrt_exact(ctx, c, norm)`
                refine wp_call_spec hBrSqrt ?_; dsimp only [vals, Arg.val]
                refine ⟨L, st7, ar0, cs, qa * qa - (d : Rat) * (qb * qb), _, hPS7.1, hStep0.2.2.1,
                  hm7Ctx, fun rc8 st8 qc m8 hrc8 hPS8 => ?_⟩
                dsimp only; refine ⟨fun h18 hqcNN hqcSq hm8 => ?_, fun h08 hm8 => ?_⟩
                · subst h18; fbranch hbad8 _hok8; · exact absurd hbad8 (by decide)
                  have hPS08 : CaPoolStep st0 st8 :=
                    ⟨hPS8.1, PoolState.Extends.trans hPS07.2 hPS8.2⟩
                  have hStep08 := CaStep.trans hStep0 (CaStep.of_pool hPS08 hStep0.2.2.1)
                  have hm8' : (CaCtxFullAt L ctx st8 ar0 cs ⋆ BigRat.AtRat st8 aP qa ⋆
                      BigRat.AtRat st8 bP qb ⋆ BigRat.AtRat st8 cP qc ⋆ BigRat.Slot hpP ⋆
                      BigRat.Slot hmP ⋆ BigRat.AtRat st8 twoP 2 ⋆ CaFullSlot resPtr ⋆
                      CaReadPre L st8 cs xPtr (.nf fi poly) R ⋆
                      (BigRat.AtRat st7 normP (qa * qa - (d : Rat) * (qb * qb)) ⋆
                       BigRat.AtRat st5 dRP (d : Rat) ⋆ BigRat.AtRat st6 a2P (qa * qa) ⋆
                       BigRat.AtRat st5 b2P (qb * qb) ⋆
                         BigRat.AtRat st6 db2P ((d : Rat) * (qb * qb)) ⋆
                       PExtra)) m8 := by
                    have s1 :=
                      sep_mono (P' := BigRat.AtRat st8 aP qa) (fun _ h => BigRat.At.mono hPS8.2 h)
                      (by framecalc using hm8 : (BigRat.AtRat st7 aP qa ⋆ _) m8)
                    have s2 :=
                      sep_mono (P' := BigRat.AtRat st8 bP qb) (fun _ h => BigRat.At.mono hPS8.2 h)
                      (by framecalc using s1 : (BigRat.AtRat st7 bP qb ⋆ _) m8)
                    have s3 :=
                      sep_mono (P' := BigRat.AtRat st8 twoP 2) (fun _ h => BigRat.At.mono hPS8.2 h)
                      (by framecalc using s2 : (BigRat.AtRat st7 twoP 2 ⋆ _) m8)
                    have s4 := sep_mono (P' := CaReadPre L st8 cs xPtr (.nf fi poly) R)
                      (fun _ ⟨hr, hR⟩ =>
                        ⟨CaReadable.mono hPS8.2 (CaCtxState.Extends.refl cs) hr, hR⟩)
                      (by framecalc using s3 : (CaReadPre L st7 cs xPtr (.nf fi poly) R ⋆ _) m8)
                    framecalc using s4
                  -- `if (bi_cmp(pool, d_bi, BI_NEG_ONE) == 0)` -> Case 1 else Case 2
                  obtain ⟨Fp8, hSpP8, _, _⟩ :=
                    caCtxFullAt_split_pool
                      (by framecalc using hm8' : (CaCtxFullAt L ctx st8 ar0 cs ⋆ _) m8)
                  have hNeg1Den : BigInt.Denotes st8 0xFFFFFFFFFFFFFFFF#64 (-1) :=
                    Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
                  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
                  refine ⟨st8, d, -1, _, hPS8.1, BigInt.Denotes.mono hPS08.2 hDenD, hNeg1Den,
                    by framecalc using hSpP8, ?_⟩
                  dsimp only; wp_unfold
                  fbranch hdNeg1 hdNeNeg1
                  · have hdEqM1 : d = -1 := cmpInt64_eq_zero_iff_se.mp hdNeg1
                    have hNorm1 : qc * qc = qa * qa + qb * qb := by
                      rw [hdEqM1, Rat.intCast_neg, Rat.intCast_one] at hqcSq; grind
                    exact caSqrtDenest_case1 Γ hAlloc hBrAdd hBrSub hBrDiv hSqrtRat hI hCaMul
                      hIsNeg hCaSub hCaAdd hCert hStep08 hcsWf hwfX hqcNN hNorm1 (hDenG1 hdEqM1)
                      hm8' hFail hSucc
                  · -- Case 2: `bi_is_neg(d_bi) == 0 && bi_is_neg(a->num) == 0 && a->num != BI_ZERO`
                    refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
                    refine ⟨st8, d, _, hPS8.1, BigInt.Denotes.mono hPS08.2 hDenD,
                      by framecalc using hSpP8, ?_⟩
                    dsimp only; wp_unfold
                    fbranch hdNN hdNeg
                    · have hdGe0 : 0 ≤ d := by
                        by_cases hlt : d < 0
                        · simp only [hlt, ↓reduceIte] at hdNN; exact absurd hdNN (by decide)
                        · omega
                      obtain ⟨aNumH, hldAN, hDenAN⟩ :=
                        bigRatAtRat_load_num
                          (by framecalc using hm8' : (BigRat.AtRat st8 aP qa ⋆ _) m8)
                      refine ⟨aNumH, hldAN, ?_⟩
                      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
                      refine ⟨st8, qa.num, _, hPS8.1, hDenAN, by framecalc using hSpP8, ?_⟩
                      dsimp only; wp_unfold
                      fbranch haNN haNeg
                      · refine ⟨aNumH, hldAN, ?_⟩
                        fbranch haNz haZ
                        · have hqaPos : 0 < qa := by
                            have haGe0 : 0 ≤ qa.num := by
                              by_cases hlt : qa.num < 0
                              · simp only [hlt, ↓reduceIte] at haNN; exact absurd haNN (by decide)
                              · omega
                            have haNe0 : qa.num ≠ 0 := fun h =>
                              haNz ((bigInt_denotes_zero_iff_se hDenAN).mpr h)
                            have h1 : ¬ qa < 0 := fun h => by
                              have := rat_lt_zero_iff_num.mp h; omega
                            have h2 : qa ≠ 0 := fun h => haNe0 (rat_eq_zero_iff_num.mp h)
                            grind
                          exact caSqrtDenest_case2 Γ hAlloc hBrAdd hBrSub hBrDiv hIsNeg hSqrtRat
                            hCaSub hCaAdd hCert hStep08 hcsWf hwfX hdGe0 hqaPos hqcNN hqcSq
                            (hDenG2 hdGe0) hm8' hFail hSucc
                        · exact hFail st8 ar0 cs _ m8 hStep08 (by framecalc using hm8')
                      · exact hFail st8 ar0 cs _ m8 hStep08 (by framecalc using hm8')
                    · exact hFail st8 ar0 cs _ m8 hStep08 (by framecalc using hm8')
                · subst h08; fbranch _hok8 hbad8
                  · wp_unfold
                    have hPS08 : CaPoolStep st0 st8 :=
                      ⟨hPS8.1, PoolState.Extends.trans hPS07.2 hPS8.2⟩
                    have s1 := sep_mono (P' := CaReadPre L st8 cs xPtr (.nf fi poly) R)
                      (fun _ ⟨hr, hR⟩ =>
                        ⟨CaReadable.mono hPS8.2 (CaCtxState.Extends.refl cs) hr, hR⟩)
                      (by framecalc using hm8 : (CaReadPre L st7 cs xPtr (.nf fi poly) R ⋆ _) m8)
                    exact hFail st8 ar0 cs _ m8
                      (CaStep.trans hStep0 (CaStep.of_pool hPS08 hStep0.2.2.1))
                      (by framecalc using s1)
                  · exact absurd rfl hbad8
              · subst h07; fbranch _hok7 hbad7
                · wp_unfold
                  exact hFailP st7 _ m7 ⟨hPS7.1, PoolState.Extends.trans hPS06.2 hPS7.2⟩
                    (by framecalc using hm7)
                · exact absurd rfl hbad7
            · subst h06; fbranch _hok6 hbad6
              · wp_unfold
                exact hFailP st6 _ m6 ⟨hPS6.1, PoolState.Extends.trans hPS05.2 hPS6.2⟩
                  (by framecalc using hm6)
              · exact absurd rfl hbad6
          · subst h05; fbranch _hok5 hbad5
            · wp_unfold
              exact hFailP st5 _ m5 ⟨hPS5.1, PoolState.Extends.trans hPS04.2 hPS5.2⟩
                (by framecalc using hm5)
            · exact absurd rfl hbad5
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold
            exact hFailP st4 _ m4 ⟨hPS4.1, PoolState.Extends.trans hPS03.2 hPS4.2⟩
              (by framecalc using hm4)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold
          exact hFailP st3 _ m3 ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩
            (by framecalc using hm3)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold
        exact hFailP st2 _ m2 ⟨hst2, PoolState.Extends.trans hExt1 hExt2⟩ (by framecalc using hm2)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFailP st1 _ m1 ⟨hst1, hExt1⟩ (by framecalc using hm1)
    · exact absurd rfl hbad1

set_option maxHeartbeats 400000 in
theorem ca_sqrt_denest_nf_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBrFromI64 : Γ.Has "br_from_i64" CaDeps.brFromI64OomSpec)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec)
    (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrMul : Γ.Has "br_mul" CaDeps.brMulOomSpec)
    (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec)
    (hBrSqrt : Γ.Has "ca_br_sqrt_exact" caBrSqrtExactFullSpec)
    (hSqrtRat : Γ.Has "ca_sqrt_rat" caSqrtRatFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hCaMul : Γ.Has "ca_mul" caMulFullSpec)
    (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec) :
    ∀ xs m Q X, caSqrtDenestNfFullSpec xs m Q X →
      Func.wp Γ ca_sqrt_denest_nf.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, _, _, hNotSp, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ CaReadPre L st' cs' xPtr x R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
    obtain ⟨mL, mR0, hu, hd, hL, ⟨_, hR0⟩⟩ := sep_iff.mp (by framecalc using hmF :
      ((CaCtxFullAt L ctx st' arF cs' ⋆ CaFullSlot resPtr) ⋆ CaReadPre L st' cs' xPtr x R) m')
    exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl
      (by have ht := sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z,
        caDen cs.toRef x = some z → cs.CanonQuad → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆
        CaReadPre L st' cs' xPtr x R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      obtain ⟨mL, mR0, hu, hd, hL, ⟨_, hR0⟩⟩ := sep_iff.mp (by framecalc using hmF :
        ((CaCtxFullAt L ctx st' arF cs' ⋆ CaFullAt st' resPtr xr) ⋆ CaReadPre L st' cs' xPtr x R)
          m')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfR hscR hDenR
        (by have ht := sep_iff.mpr ⟨mL, mR0, hu, hd, hL, hR0⟩; framecalc using ht)
  dsimp only [Func.wp, ca_sqrt_denest_nf, ca_sqrt_denest_nf_body]
  wp_unfold
  have hRdX0 : CaReads st m xPtr x := by
    obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm :
      ((CaCtxFullAt L ctx st ar cs ⋆ CaReadPre L st cs xPtr x R) ⋆ _) m)
    exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
  have hStepRefl : CaStep st st ar ar cs cs :=
    ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar,
     CaCtxState.Extends.refl cs, id, id⟩
  have hRet0 : Q (0#64, ()) m := hFail st ar cs emp m hStepRefl (by framecalc using hm)
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    refine ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm), 0#64, hRdX0.1, ?_⟩
    rw [show (0#64 : BitVec 64) * 96 = 0#64 by decide, BitVec.add_zero]
    have h0Lt : 0 < cs.fields.length := (List.getElem?_eq_some_iff.mp hcsWf.2.2.2.2.1).1
    obtain ⟨_, hUnp⟩ :=
      caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    obtain ⟨_, hF0⟩ := caFieldArrayAt_split_se h0Lt
      (by framecalc using hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
    have hGet0 : cs.fields[0]'h0Lt = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem h0Lt).symm.trans hcsWf.2.2.2.2.1)
    rw [hGet0, show BitVec.ofNat 64 (96 * 0) = 0#64 by decide, BitVec.add_zero] at hF0
    unfold CaFieldFullAt at hF0; dsimp only at hF0
    refine ⟨0#64, loadVal_cell64 (by framecalc using hF0), ?_⟩
    fbranch _hNe hEq
    · exact hRet0
    · exact absurd hEq (by decide)
  | mpolyQ fi Nx Dx =>
    obtain ⟨es, ideal, isVieta, sc, vp, hGetF, _, _, _, _, _⟩ := hwfX
    have hfiLt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hGetF).1
    refine
      ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm), BitVec.ofNat 64 fi, hRdX0.1,
        ?_⟩
    rw [bv64_mul_96_se]
    obtain ⟨_, hUnp⟩ :=
      caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    obtain ⟨_, hF⟩ := caFieldArrayAt_split_se hfiLt
      (by framecalc using hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
    have hFEq : cs.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, mOF, huF, hdF, ⟨_, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hF
    refine ⟨2#64, loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
      (loadVal_cell64 (by framecalc using hFCells)), ?_⟩
    fbranch _hNe hEq
    · exact hRet0
    · exact absurd hEq (by decide)
  | nf fi poly =>
    obtain ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, hNormPoly⟩ := hwfX
    refine
      ⟨L.fieldsPtr, caCtxFullAt_load_fields (by framecalc using hm), BitVec.ofNat 64 fi, hRdX0.1,
        ?_⟩
    rw [bv64_mul_96_se]
    obtain ⟨_, hUnp⟩ :=
      caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    obtain ⟨_, hF⟩ := caFieldArrayAt_split_se hfiLt
      (by framecalc using hUnp : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
    have hFEq : cs.fields[fi]'hfiLt = .nf extIdx nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hGetF)
    rw [hFEq] at hF; unfold CaFieldFullAt at hF
    obtain ⟨mF, mOF, huF, hdF, ⟨extPtr, hFCells⟩, _⟩ := sep_iff.mp hF
    have hSubF : memSub mF m := by rw [← huF]; exact memSub_union_left hdF
    have hldKind : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) = some 1#64 :=
      loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
    refine ⟨1#64, hldKind, ?_⟩
    fbranch hbadK _hokK; · exact absurd hbadK (by decide)
    -- Load `x->nf.length` (`xPtr + 48`)
    obtain ⟨mX, hSubX, xcs, xden, hxDenPos, hxNormCs, _, _, hxPolyEq,
      xcPtr, xdenH, xhs, xcTail, _, hxLen, hxAllocLt, hxHsD, hxDenD, hxCells⟩ := hRdX0.2.2.2
    have hldXLen : loadVal m i64 (xPtr + 48#64) = some (BitVec.ofNat 64 xcs.length) := by
      have hv := loadVal_of_memSub hSubX
        (loadVal_cell64
          (by framecalc using hxCells :
            (cell64 (xPtr + 32#64 + 16#64) (BitVec.ofNat 64 xcs.length) ⋆ _) mX))
      rwa [show xPtr + 32#64 + 16#64 = xPtr + 48#64 by rw [BitVec.add_assoc]; rfl] at hv
    refine ⟨BitVec.ofNat 64 xcs.length, hldXLen, ?_⟩
    fbranch hLenNe2 hLenEq2; · exact hRet0
    have hxCsLen2 : xcs.length = 2 := by
      have h1 := congrArg BitVec.toNat hLenEq2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xcs.length < 2 ^ 64),
        show (2 : BitVec 64).toNat = 2 from rfl] at h1; exact h1
    rcases xcs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hxCsLen2
    let qa : Rat := (c0 : Rat) / (xden : Rat)
    let qb : Rat := (c1 : Rat) / (xden : Rat)
    have hPolyDef : poly = [qa, qb] := by
      rw [hxPolyEq]; exact qPolyOfZPoly_pair hxDenPos hxNormCs
    -- Load `e = &ctx->exts[f->ext_idxs[0]]`
    have hFWf := hcsWf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
    obtain ⟨P, zVal, ent, hGetE, hKindE, _, _, _⟩ := hFWf.2
    have hExtLt : extIdx < cs.exts.length := (List.getElem?_eq_some_iff.mp hGetE).1
    have hldExtPtr : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) =
      some extPtr :=
      loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
    have hldExt0 : loadVal m i64 extPtr = some (BitVec.ofNat 64 extIdx) := by
      obtain ⟨mA, mOA, huA, hdA, hA, _⟩ := sep_iff.mp
        (by framecalc using hFCells : (array64 extPtr [BitVec.ofNat 64 extIdx] ⋆ _) mF)
      simp only [array64] at hA
      exact loadVal_of_memSub (memSub_trans (by rw [← huA]; exact memSub_union_left hdA) hSubF)
        (loadVal_cell64 (by framecalc using hA))
    refine ⟨L.extsPtr, caCtxFullAt_load_exts (by framecalc using hm), extPtr, hldExtPtr,
      BitVec.ofNat 64 extIdx,
        by
          simpa only [show (0 : BitVec 64) * 8 = 0#64 by decide, BitVec.add_zero] using hldExt0, ?_⟩
    rw [bv64_mul_224_se]
    obtain ⟨_, hE⟩ := caExtArrayAt_split_se hExtLt
      (by framecalc using hUnp : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
    have hEEq : cs.exts[extIdx]'hExtLt = ent :=
      Option.some.inj ((List.getElem?_eq_getElem hExtLt).symm.trans hGetE)
    rw [hEEq] at hE; unfold CaExtFullAt at hE
    rw [hKindE] at hE; dsimp only [caExtTag] at hE
    obtain ⟨mE, mOE, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hE
    have hSubE : memSub mE m := by rw [← huE]; exact memSub_union_left hdE
    refine ⟨0#64, loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells)), ?_⟩
    fbranch hbadEK _hokEK; · exact absurd hbadEK (by decide)
    -- Load `e->qqbar.poly.length` (`ePtr + 40`)
    obtain ⟨mP, mOP, huP, hdP, ⟨hNormP, pcPtr, phs, pcTail, hpLen, hpAllocLt, hpHsD, hpCells⟩, _⟩ :=
      sep_iff.mp
        (by framecalc using hECells :
          (FmpzPolyAt st (L.extsPtr + BitVec.ofNat 64 (224 * extIdx) + 32#64) P ⋆ _) mE)
    have hSubP : memSub mP m := memSub_trans (by rw [← huP]; exact memSub_union_left hdP) hSubE
    have hldPLen : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx) + 40#64) =
        some (BitVec.ofNat 64 P.length) := by
      have hv := loadVal_of_memSub hSubP (loadVal_cell64 (by framecalc using hpCells :
        (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx) + 32#64 + 8#64)
          (BitVec.ofNat 64 P.length) ⋆ _) mP))
      rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide] at hv
    refine ⟨BitVec.ofNat 64 P.length, hldPLen, ?_⟩
    fbranch hPNe3 hPEq3; · exact hRet0
    have hPLen3 : P.length = 3 := by
      have h1 := congrArg BitVec.toNat hPEq3
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : P.length < 2 ^ 64),
        show (3 : BitVec 64).toNat = 3 from rfl] at h1; exact h1
    rcases P with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> simp at hPLen3
    rcases phs with _ | ⟨ph0, _ | ⟨ph1, _ | ⟨ph2, _ | _⟩⟩⟩ <;> simp at hpLen
    obtain ⟨hDenP0, hDenP1, hDenP2, _⟩ := hpHsD
    have hldPC : loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * extIdx) + 32#64) = some pcPtr :=
      loadVal_of_memSub hSubP (loadVal_cell64 (by framecalc using hpCells))
    obtain ⟨mAP, mOAP, huAP, hdAP, hAP, _⟩ := sep_iff.mp (by framecalc using hpCells :
      (array64 pcPtr ([ph0, ph1, ph2] ++ pcTail) ⋆ _) mP)
    simp only [List.cons_append, List.nil_append, array64, BitVec.add_assoc] at hAP
    have hSubAP : memSub mAP m := memSub_trans (by rw [← huAP]; exact memSub_union_left hdAP) hSubP
    have hldP0 : loadVal m i64 pcPtr = some ph0 :=
      loadVal_of_memSub hSubAP (loadVal_cell64 (by framecalc using hAP))
    have hldP1 : loadVal m i64 (pcPtr + 8#64) = some ph1 :=
      loadVal_of_memSub hSubAP (loadVal_cell64 (by framecalc using hAP))
    have hldP2 : loadVal m i64 (pcPtr + 16#64) = some ph2 :=
      loadVal_of_memSub hSubAP (loadVal_cell64 (by framecalc using hAP))
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
      L.poolPtr, caCtxFullAt_load_pool (by framecalc using hm),
      pcPtr, hldPC, ph1, by simpa only [show (1 : BitVec 64) * 8 = 8#64 by decide] using hldP1, ?_⟩
    fbranch hp1Nz hp1Z; · exact hRet0
    have hp1Eq0 : p1 = 0 := (bigInt_denotes_zero_iff_se hDenP1).mp hp1Z
    subst hp1Eq0
    refine
      ⟨pcPtr, hldPC, ph2, by
          simpa only [show (2 : BitVec 64) * 8 = 16#64 by decide] using hldP2, ?_⟩
    obtain ⟨Fp0, hSpP0, hMoP0, hReP0⟩ :=
      caCtxFullAt_split_pool (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have hOneD0 : BigInt.Denotes st 3#64 1 :=
      Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st, p2, 1, _, hst, hDenP2, hOneD0, by framecalc using hSpP0, ?_⟩
    dsimp only; wp_unfold
    fbranch hp2Ne1 hp2Eq1; · exact hRet0
    have hp2E1 : p2 = 1 := cmpInt64_eq_zero_iff_se.mp hp2Eq1
    subst hp2E1
    -- `d_bi = bi_neg(pool, e->qqbar.poly.coeffs[0])`
    refine
      ⟨pcPtr, hldPC, ph0, by
          simpa only [show (0 : BitVec 64) * 8 = 0#64 by decide, BitVec.add_zero] using hldP0, ?_⟩
    refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
    refine
      ⟨st, p0, _, hst, hDenP0, by
          framecalc using hSpP0, fun dBi st1 m1 hst1 hExt1 hNegRes hm1 => ?_⟩
    dsimp only; wp_unfold
    have hPS1 : CaPoolStep st st1 := ⟨hst1, hExt1⟩
    have hm1Ctx : (CaCtxFullAt L ctx st1 ar cs ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st1 cs xPtr (.nf fi poly) R) m1 := by
      have s1 := sep_mono (P' := Fp0 st1) (fun _ h => hMoP0 st st1 _ hExt1 h)
        (by framecalc using hm1 : (Fp0 st ⋆ _) m1)
      have s2 := hReP0 st1 _ m1 (by framecalc using s1)
      have s3 := sep_mono (P' := CaReadPre L st1 cs xPtr (.nf fi poly) R)
        (fun _ ⟨hr, hR⟩ => ⟨CaReadable.mono hExt1 (CaCtxState.Extends.refl cs) hr, hR⟩)
        (by framecalc using s2 : (CaReadPre L st cs xPtr (.nf fi poly) R ⋆ _) m1)
      framecalc using s3
    fbranch hdb0 hdbNz
    · exact hFail st1 ar cs emp m1 (CaStep.of_pool hPS1 har) (by framecalc using hm1Ctx)
    rcases hNegRes with h0 | hDenD
    · exact absurd h0 hdbNz
    -- Allocate 11 `BigRat`s (16 bytes each)
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm1Ctx),
      L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm1Ctx), ?_⟩
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har rfl 16#64 rfl (by decide)
      (by framecalc using hm1Ctx) (fun aP ar1 mA1 har1 hE1 hmA1 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har1 rfl 16#64 rfl (by decide)
      (by framecalc using hmA1) (fun bP ar2 mA2 har2 hE2 hmA2 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har2 rfl 16#64 rfl (by decide)
      (by framecalc using hmA2) (fun dRP ar3 mA3 har3 hE3 hmA3 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har3 rfl 16#64 rfl (by decide)
      (by framecalc using hmA3) (fun a2P ar4 mA4 har4 hE4 hmA4 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har4 rfl 16#64 rfl (by decide)
      (by framecalc using hmA4) (fun b2P ar5 mA5 har5 hE5 hmA5 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har5 rfl 16#64 rfl (by decide)
      (by framecalc using hmA5) (fun db2P ar6 mA6 har6 hE6 hmA6 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har6 rfl 16#64 rfl (by decide)
      (by framecalc using hmA6) (fun normP ar7 mA7 har7 hE7 hmA7 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har7 rfl 16#64 rfl (by decide)
      (by framecalc using hmA7) (fun cP ar8 mA8 har8 hE8 hmA8 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har8 rfl 16#64 rfl (by decide)
      (by framecalc using hmA8) (fun hpP ar9 mA9 har9 hE9 hmA9 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har9 rfl 16#64 rfl (by decide)
      (by framecalc using hmA9) (fun hmP ar10 mA10 har10 hE10 hmA10 => ?_)
    refine wp_ca_arena_alloc_opt (al := 16) hAlloc har10 rfl 16#64 rfl (by decide)
      (by framecalc using hmA10) (fun twoP ar11 mA11 har11 hE11 hmA11 => ?_)
    have hEAll : ar.Extends ar11 :=
      ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 (ArenaState.Extends.trans hE3
        (ArenaState.Extends.trans hE4 (ArenaState.Extends.trans hE5 (ArenaState.Extends.trans hE6
          (ArenaState.Extends.trans hE7 (ArenaState.Extends.trans hE8 (ArenaState.Extends.trans hE9
            (ArenaState.Extends.trans hE10 hE11)))))))))
    have hStep11 : CaStep st st1 ar ar11 cs cs := CaStep.of_poly ⟨hst1, hExt1, har11, hEAll⟩
    have hFailA : Q (0#64, ()) mA11 := hFail st1 ar11 cs _ mA11 hStep11 (by framecalc using hmA11)
    fbranch ha0 haNz; · exact hFailA
    fbranch hb0 hbNz; · exact hFailA
    fbranch hdr0 hdrNz; · exact hFailA
    fbranch ha20 ha2Nz; · exact hFailA
    fbranch hb20 hb2Nz; · exact hFailA
    fbranch hdb20 hdb2Nz; · exact hFailA
    fbranch hnm0 hnmNz; · exact hFailA
    fbranch hc0 hcNz; · exact hFailA
    fbranch hhp0 hhpNz; · exact hFailA
    fbranch hhm0 hhmNz; · exact hFailA
    fbranch htw0 htwNz; · exact hFailA
    simp only [show aP ≠ 0#64 from haNz, show bP ≠ 0#64 from hbNz, show dRP ≠ 0#64 from hdrNz,
      show a2P ≠ 0#64 from ha2Nz, show b2P ≠ 0#64 from hb2Nz, show db2P ≠ 0#64 from hdb2Nz,
      show normP ≠ 0#64 from hnmNz, show cP ≠ 0#64 from hcNz, show hpP ≠ 0#64 from hhpNz,
      show hmP ≠ 0#64 from hhmNz, show twoP ≠ 0#64 from htwNz, ↓reduceIte] at hmA11
    have hm11Sl :
      (CaCtxFullAt L ctx st1 ar11 cs ⋆ BigRat.Slot aP ⋆ BigRat.Slot bP ⋆ BigRat.Slot dRP ⋆
        BigRat.Slot a2P ⋆ BigRat.Slot b2P ⋆ BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆ BigRat.Slot cP ⋆
        BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.Slot twoP ⋆ CaFullSlot resPtr ⋆
        CaReadPre L st1 cs xPtr (.nf fi poly) R ⋆ emp) mA11 := by
      have s1 :=
        sep_mono (P' := BigRat.Slot aP) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using hmA11 : (region aP 16 ⋆ _) mA11)
      have s2 :=
        sep_mono (P' := BigRat.Slot bP) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s1 : (region bP 16 ⋆ _) mA11)
      have s3 :=
        sep_mono (P' := BigRat.Slot dRP) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s2 : (region dRP 16 ⋆ _) mA11)
      have s4 :=
        sep_mono (P' := BigRat.Slot a2P) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s3 : (region a2P 16 ⋆ _) mA11)
      have s5 :=
        sep_mono (P' := BigRat.Slot b2P) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s4 : (region b2P 16 ⋆ _) mA11)
      have s6 :=
        sep_mono (P' := BigRat.Slot db2P) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s5 : (region db2P 16 ⋆ _) mA11)
      have s7 :=
        sep_mono (P' := BigRat.Slot normP) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s6 : (region normP 16 ⋆ _) mA11)
      have s8 :=
        sep_mono (P' := BigRat.Slot cP) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s7 : (region cP 16 ⋆ _) mA11)
      have s9 :=
        sep_mono (P' := BigRat.Slot hpP) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s8 : (region hpP 16 ⋆ _) mA11)
      have s10 :=
        sep_mono (P' := BigRat.Slot hmP) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s9 : (region hmP 16 ⋆ _) mA11)
      have s11 :=
        sep_mono (P' := BigRat.Slot twoP) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using s10 : (region twoP 16 ⋆ _) mA11)
      framecalc using s11
    -- Call `caSqrtDenest_br_compute`!
    have hDenG1 : -p0 = -1 → ∀ z, caDen cs.toRef (.nf fi poly) = some z → cs.CanonQuad →
        z = (CReal.ofRat qa, CReal.ofRat qb) := by
      intro hdM1 z hz hcq
      have hp0Eq1 : p0 = 1 := by omega
      have hEntCQ := hcq ent (List.mem_of_getElem? hGetE)
      unfold CaExtEntry.CanonQuad at hEntCQ; rw [hKindE, hp0Eq1] at hEntCQ
      have hzVal : zVal = (0, 1) := hEntCQ.1 rfl
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some,
        CaFieldEntry.toRef, CaFieldRef.env, hGetE, hKindE, hPolyDef, evalQPolyC, CaExtKind.denote,
          hzVal,
        List.getElem?_cons_zero] at hz
      have hzEq := Option.some.inj hz
      rw [← hzEq]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
    have hDenG2 : 0 ≤ -p0 → ∀ z, caDen cs.toRef (.nf fi poly) = some z → cs.CanonQuad →
        z = (CReal.ofRat qa + CReal.ofRat qb * cSqrt (CReal.ofRat ((-p0 : Int) : Rat)), 0) := by
      intro hdNN z hz hcq
      have hzVal : zVal = (cSqrt (CReal.ofRat ((-p0 : Int) : Rat)), 0) := by
        by_cases hd0 : -p0 = 0
        · have hp0Z : p0 = 0 := by omega
          have heWf := (hcsWf.2.2.2.2.2.1 extIdx hExtLt)
          rw [hEEq] at heWf
          have hR := heWf.1; rw [hKindE, hp0Z] at hR
          have hsq0 : CComplex.cMul zVal zVal = (0, 0) := by
            have hE0 := hR.2; simp only [evalZPolyC] at hE0
            have h0 : CReal.ofRat ((0 : Int) : Rat) = 0 := by
              rw [Rat.intCast_zero, CReal.ofRat_zero]
            have h1 : CReal.ofRat ((1 : Int) : Rat) = 1 := by rw [Rat.intCast_one, CReal.ofRat_one]
            rw [h0, h1] at hE0
            apply CComplex.ext
            · have := congrArg Prod.fst hE0; dsimp only [CComplex.cAdd, CComplex.cMul] at this ⊢
              grind
            · have := congrArg Prod.snd hE0; dsimp only [CComplex.cAdd, CComplex.cMul] at this ⊢
              grind
          have hz0 : zVal = (0, 0) := by
            rcases CComplex.cMul_eq_zero_iff.mp hsq0 with h | h <;> exact h
          rw [hz0, hd0, Rat.intCast_zero, CReal.ofRat_zero]
          congr 1
          exact (CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
            (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])).symm
        · have hEntCQ := hcq ent (List.mem_of_getElem? hGetE)
          unfold CaExtEntry.CanonQuad at hEntCQ; rw [hKindE] at hEntCQ
          exact hEntCQ.2 (-p0) (by omega) (by simp [show - -p0 = p0 by omega])
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some,
        CaFieldEntry.toRef, CaFieldRef.env, hGetE, hKindE, hPolyDef, evalQPolyC, CaExtKind.denote,
          hzVal,
        List.getElem?_cons_zero] at hz
      have hzEq := Option.some.inj hz
      rw [← hzEq]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
    have hLoadX : ∀ {st' : PoolState} {m' : Mem 64} {F' : Mem 64 → Prop},
        st1.Extends st' →
          (CaCtxFullAt L ctx st' ar11 cs ⋆ CaReadPre L st' cs xPtr (.nf fi poly) R ⋆ F') m' →
        ∃ (cPtr denH h0 h1 : BitVec 64) (c0' c1' den' : Int), 0 < den' ∧
          qa = (c0' : Rat) / (den' : Rat) ∧ qb = (c1' : Rat) / (den' : Rat) ∧
          loadVal m' i64 (xPtr + 32#64) = some cPtr ∧ loadVal m' i64 (xPtr + 40#64) = some denH ∧
          loadVal m' i64 cPtr = some h0 ∧ loadVal m' i64 (cPtr + 8#64) = some h1 ∧
          BigInt.Denotes st' denH den' ∧ BigInt.Denotes st' h0 c0' ∧ BigInt.Denotes st' h1 c1' := by
      intro st' m' F' _ hm'
      have hRd' : CaReads st' m' xPtr (.nf fi poly) := by
        obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm' :
          ((CaCtxFullAt L ctx st' ar11 cs ⋆ CaReadPre L st' cs xPtr (.nf fi poly) R) ⋆ _) m')
        exact CaReads.mono_mem (memSub_union_left hdO) (caReadable_to_caReads_full hL)
      obtain ⟨mX', hSubX', cs', den', hDenPos', hNorm', _, _, hPolyEq',
        cPtr', denH', hs', cTail', _, hLen', _, hHsD', hDenD', hCells'⟩ := hRd'.2.2.2
      have hCsLen' : cs'.length = 2 := by
        have h1 := qPolyOfZPoly_length_eq hDenPos' hNorm'
        rw [← hPolyEq', hPolyDef] at h1; exact h1.symm
      rcases cs' with _ | ⟨c0', _ | ⟨c1', _ | _⟩⟩ <;> simp at hCsLen'
      rcases hs' with _ | ⟨h0', _ | ⟨h1', _ | _⟩⟩ <;> simp at hLen'
      obtain ⟨hDen0', hDen1', _⟩ := hHsD'
      have hPairEq := qPolyOfZPoly_pair hDenPos' hNorm'
      rw [← hPolyEq', hPolyDef] at hPairEq
      injection hPairEq with hqa' htl'; injection htl' with hqb' _
      obtain ⟨mArr', mOArr', huArr', hdArr', hArr', _⟩ := sep_iff.mp (by framecalc using hCells' :
        (array64 cPtr' ([h0', h1'] ++ cTail') ⋆ _) mX')
      simp only [List.cons_append, List.nil_append, array64] at hArr'
      have hSubArr' : memSub mArr' m' :=
        memSub_trans (by rw [← huArr']; exact memSub_union_left hdArr') hSubX'
      have hldC' : loadVal m' i64 (xPtr + 32#64) = some cPtr' :=
        loadVal_of_memSub hSubX' (loadVal_cell64 (by framecalc using hCells'))
      have hldD' : loadVal m' i64 (xPtr + 40#64) = some denH' := by
        have hv := loadVal_of_memSub hSubX' (loadVal_cell64 (by framecalc using hCells' :
          (cell64 (xPtr + 32#64 + 8#64) denH' ⋆ _) mX'))
        rwa [BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 by decide] at hv
      exact ⟨cPtr', denH', h0', h1', c0', c1', (den' : Int), Int.natCast_pos.mpr hDenPos',
        by simpa only [Rat.intCast_natCast] using hqa',
        by simpa only [Rat.intCast_natCast] using hqb',
        hldC', hldD',
        loadVal_of_memSub hSubArr' (loadVal_cell64 (by framecalc using hArr')),
        loadVal_of_memSub hSubArr' (loadVal_cell64 (by framecalc using hArr')),
        hDenD', hDen0', hDen1'⟩
    exact caSqrtDenest_br_compute Γ hCmp hIsNeg hAlloc hBrNorm hBrFromI64 hBrAdd hBrSub hBrMul
      hBrDiv hBrSqrt hSqrtRat hI hCaMul hCaSub hCaAdd hCert hStep11 hcsWf
      ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, hNormPoly⟩ hDenD hDenG1 hDenG2 hLoadX hm11Sl hFail hSucc

#assert_std3 ca_sqrt_denest_nf_wp

end

end LeanQbe.T.Examples.Flint.Proofs
