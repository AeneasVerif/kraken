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

private theorem bigRat_ne_of_sep_aux {p : BitVec 64} {m1 m2 : Mem 64}
    (hd : m1.inter m2 = ∅) (h1 : p ∈ m1) (h2 : p ∈ m2) : False :=
  (eq_empty_iff_forall_not_mem.mp hd p) (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩)

private theorem mem_of_load64_se {m : Mem 64} {p v : BitVec 64} (hv : loadVal m i64 p = some v) :
    p ∈ m := by
  simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
  obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)

private theorem bigRatAtRat_ne_of_sep {st : PoolState} {p1 p2 : BitVec 64} {q1 q2 : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.AtRat st p1 q1 ⋆ BigRat.AtRat st p2 q2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, ⟨qn1, _, hc1, _, _⟩, h2⟩ := sep_iff.mp
    (by framecalc using h : (BigRat.AtRat st p1 q1 ⋆ (BigRat.AtRat st p1 q2 ⋆ R)) m)
  obtain ⟨m2a, m2b, rfl, hd2, ⟨qn2, _, hc2, _, _⟩, _⟩ := sep_iff.mp h2
  exact bigRat_ne_of_sep_aux hd
    (mem_of_load64_se (loadVal_cell64 (by framecalc using hc1 : (cell64 p1 qn1 ⋆ _) m1)))
    (mem_of_load64_se (loadVal_of_memSub (memSub_union_left hd2)
      (loadVal_cell64 (by framecalc using hc2 : (cell64 p1 qn2 ⋆ _) m2a))))

private theorem bigRatSlot_ne_atRat {st : PoolState} {p1 p2 : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.Slot p1 ⋆ BigRat.AtRat st p2 q ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, ⟨w0, _, hc1⟩, h2⟩ := sep_iff.mp
    (by framecalc using h : (BigRat.Slot p1 ⋆ (BigRat.AtRat st p1 q ⋆ R)) m)
  obtain ⟨m2a, m2b, rfl, hd2, ⟨qn2, _, hc2, _, _⟩, _⟩ := sep_iff.mp h2
  exact bigRat_ne_of_sep_aux hd
    (mem_of_load64_se (loadVal_cell64 (by framecalc using hc1 : (cell64 p1 w0 ⋆ _) m1)))
    (mem_of_load64_se (loadVal_of_memSub (memSub_union_left hd2)
      (loadVal_cell64 (by framecalc using hc2 : (cell64 p1 qn2 ⋆ _) m2a))))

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

private theorem caArbNeg_contains_se {v : ArbVal} {x : CReal} (h : v.contains x) :
    (caArbNeg v).contains (-x) := by
  cases v with
  | indet => trivial
  | ball b =>
    obtain ⟨hlo, hhi⟩ := h
    refine ⟨?_, ?_⟩
    · have : CReal.ofRat (-b.mid - b.rad) = -CReal.ofRat (b.mid + b.rad) := by
        rw [← CReal.ofRat_neg]; congr 1; grind
      rw [this]; grind
    · have : CReal.ofRat (-b.mid + b.rad) = -CReal.ofRat (b.mid - b.rad) := by
        rw [← CReal.ofRat_neg]; congr 1; grind
      rw [this]; grind

private theorem caExtArrayAt_split_enc {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} {e : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    (hGet : es[i]? = some e) (hKind : e.kind = .qqbar P zVal) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (AcbAt st (p + BitVec.ofNat 64 (224 * i) + 136#64) e.enc ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      (∀ s' R' m0,
        (AcbAt s' (p + BitVec.ofNat 64 (224 * i) + 136#64) e.enc ⋆ F s' ⋆ R') m0 →
        (CaExtArrayAt s' p es ⋆ R') m0) := by
  have hi : i < es.length := (List.getElem?_eq_some_iff.mp hGet).1
  have heEq : es[i]'hi = e := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hGet)
  have hsp : es = es.take i ++ e :: es.drop (i + 1) := by
    rw [← heEq, ← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  have htk : (es.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  obtain ⟨m1, m2, hu12, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, htk] at h1; simp only [CaExtArrayAt] at h1
  obtain ⟨mPre, mSuf, huPS, hdPS, hPre, hSuf⟩ := sep_iff.mp h1
  obtain ⟨mE, mDrop, huED, hdED, ⟨hash, auxFlag, hE⟩, hDrop⟩ := sep_iff.mp hSuf
  rw [hKind] at hE; dsimp only [caExtTag] at hE
  let ePtr := p + BitVec.ofNat 64 (224 * i)
  let argW : BitVec 64 := e.argIdx.elim 0xFFFFFFFFFFFFFFFF#64 (BitVec.ofNat 64)
  have hE' : (cell64 ePtr 0#64 ⋆ cell64 (ePtr + 8#64) (BitVec.ofNat 64 e.prec) ⋆
      cell64 (ePtr + 16#64) argW ⋆ cell64 (ePtr + 24#64) hash ⋆
      (FmpzPolyAt st (ePtr + 32#64) P ⋆ AcbAt st (ePtr + 56#64) e.qEnc) ⋆
      AcbAt st (ePtr + 136#64) e.enc ⋆ cell64 (ePtr + 216#64) auxFlag) mE := by
    dsimp only [ePtr, argW]; cases hAI : e.argIdx <;> simpa only [hAI, Option.elim] using hE
  let F : PoolState → Mem 64 → Prop := fun s =>
    CaExtArrayAt s p (es.take i) ⋆ CaExtArrayAt s (ePtr + 224#64) (es.drop (i + 1)) ⋆
    cell64 ePtr 0#64 ⋆ cell64 (ePtr + 8#64) (BitVec.ofNat 64 e.prec) ⋆
    cell64 (ePtr + 16#64) argW ⋆ cell64 (ePtr + 24#64) hash ⋆
    FmpzPolyAt s (ePtr + 32#64) P ⋆ AcbAt s (ePtr + 56#64) e.qEnc ⋆
    cell64 (ePtr + 216#64) auxFlag
  refine ⟨F, ?_, ?_, ?_⟩
  · have hAll := sep_iff.mpr ⟨m1, m2, hu12, hd,
      sep_iff.mpr ⟨mPre, mSuf, huPS, hdPS, hPre,
        sep_iff.mpr ⟨mE, mDrop, huED, hdED, hE', hDrop⟩⟩, h2⟩
    dsimp only [F, ePtr] at hAll ⊢; framecalc using hAll
  · intro s1 s2 m0 hExt hF; dsimp only [F] at hF ⊢
    have s1' := sep_mono (P' := CaExtArrayAt s2 p (es.take i))
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF : (CaExtArrayAt s1 p (es.take i) ⋆ _) m0)
    have s2' := sep_mono (P' := CaExtArrayAt s2 (ePtr + 224#64) (es.drop (i + 1)))
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using s1' : (CaExtArrayAt s1 (ePtr + 224#64) (es.drop (i + 1)) ⋆ _) m0)
    have s3' := sep_mono (P' := FmpzPolyAt s2 (ePtr + 32#64) P)
      (fun _ h => FmpzPolyAt.mono hExt h) (by framecalc using s2' : (FmpzPolyAt s1 _ _ ⋆ _) m0)
    have s4' := sep_mono (P' := AcbAt s2 (ePtr + 56#64) e.qEnc)
      (fun _ h => AcbAt.mono hExt h) (by framecalc using s3' : (AcbAt s1 _ _ ⋆ _) m0)
    framecalc using s4'
  · intro s' R' m0 hm0; dsimp only [F, ePtr] at hm0
    obtain ⟨mA, mB, hu, hd0, hA, hB⟩ := sep_iff.mp (by framecalc using hm0 :
      ((CaExtArrayAt s' p (es.take i) ⋆
        ((cell64 (p + BitVec.ofNat 64 (224 * i)) 0#64 ⋆
          cell64 (p + BitVec.ofNat 64 (224 * i) + 8#64) (BitVec.ofNat 64 e.prec) ⋆
          cell64 (p + BitVec.ofNat 64 (224 * i) + 16#64) argW ⋆
          cell64 (p + BitVec.ofNat 64 (224 * i) + 24#64) hash ⋆
          (FmpzPolyAt s' (p + BitVec.ofNat 64 (224 * i) + 32#64) P ⋆
           AcbAt s' (p + BitVec.ofNat 64 (224 * i) + 56#64) e.qEnc) ⋆
          AcbAt s' (p + BitVec.ofNat 64 (224 * i) + 136#64) e.enc ⋆
          cell64 (p + BitVec.ofNat 64 (224 * i) + 216#64) auxFlag) ⋆
         CaExtArrayAt s' (p + BitVec.ofNat 64 (224 * i) + 224#64) (es.drop (i + 1)))) ⋆ R') m0)
    obtain ⟨m1', m2', rfl, hd1', h1', h2'⟩ := sep_iff.mp hA
    obtain ⟨mE', mD', rfl, hd2', hE'', hD'⟩ := sep_iff.mp h2'
    have hPack : CaExtArrayAt s' p es (m1'.union (mE'.union mD')) := by
      rw [hsp, caExtArrayAt_append, htk]; simp only [CaExtArrayAt]
      refine sep_iff.mpr ⟨m1', mE'.union mD', rfl, hd1', h1',
        sep_iff.mpr ⟨mE', mD', rfl, hd2', ⟨hash, auxFlag, ?_⟩, hD'⟩⟩
      rw [hKind]; dsimp only [caExtTag]; dsimp only [argW] at hE''
      cases hAI : e.argIdx <;> simpa only [hAI, Option.elim] using hE''
    exact sep_iff.mpr ⟨m1'.union (mE'.union mD'), mB, hu, hd0, hPack, hB⟩

private theorem caCtxFullAt_split_pool_extEnc {L : CaCtxLayout} {ctx : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {ei : Nat} {e : CaExtEntry}
    {P : FmpzPoly} {zVal : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    (hGetE : cs.exts[ei]? = some e) (hKind : e.kind = .qqbar P zVal)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆
        AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * ei) + 136#64) e.enc ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      (∀ s' R' m0,
        (BiPool.At L.poolPtr s' ⋆
          AcbAt s' (L.extsPtr + BitVec.ofNat 64 (224 * ei) + 136#64) e.enc ⋆ F s' ⋆ R') m0 →
        (CaCtxFullAt L ctx s' ar cs ⋆ R') m0) := by
  obtain ⟨hwf, hUnp⟩ := caCtxFullAt_unpack hm
  obtain ⟨hq1, hq2, hq3, hQ⟩ := caQqbarCtxPtrs_unpack (by framecalc using hUnp :
    (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆ _)
      m)
  obtain ⟨Fe, hSpE, hMoE, hReE⟩ := caExtArrayAt_split_enc hGetE hKind
    (by framecalc using hQ : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  let F : PoolState → Mem 64 → Prop := fun s =>
    Fe s ⋆ cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctx L.polyPtr ⋆ cell64 (ctx + 8#64) L.arbPtr ⋆
    cell64 (ctx + 16#64) L.qctxPtr ⋆ cell64 (ctx + 24#64) L.extsPtr ⋆
    cell64 (ctx + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctx + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctx + 48#64) L.fieldsPtr ⋆
    cell64 (ctx + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctx + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctx + 72#64) L.argsPtr ⋆
    cell64 (ctx + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctx + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctx + 96#64) cs.precLim ⋆
    cell64 (ctx + 104#64) cs.vietaLim ⋆ cell64 (ctx + 112#64) cs.trigForm ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, by dsimp only [F]; framecalc using hSpE, ?_, ?_⟩
  · intro s1 s2 m0 hExt hF
    dsimp only [F] at hF ⊢
    have s1' := sep_mono (P' := Fe s2) (fun _ h => hMoE s1 s2 _ hExt h)
      (by framecalc using hF : (Fe s1 ⋆ _) m0)
    have s2' := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using s1' : (CaFieldArrayAt s1 L.fieldsPtr cs.fields ⋆ _) m0)
    have s3' := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using s2' : (CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap ⋆ _) m0)
    framecalc using s3'
  · intro s' R' m0 hm0
    dsimp only [F] at hm0
    have h1 := hReE s' _ m0 (by framecalc using hm0)
    have h2 := caQqbarCtxPtrs_pack hq1 hq2 hq3 (by framecalc using h1 :
      (cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
       cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
       cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
       cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
       BiPool.At L.poolPtr s' ⋆ FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆ _) m0)
    exact caCtxFullAt_pack hwf (by framecalc using h2)

private theorem caSqrtDenest_root_gauss {zVal : CComplex}
    (hRoot : evalZPolyC [1, 0, 1] zVal = (0, 0)) : zVal = (0, 1) ∨ zVal = (0, -1) := by
  have hsq : CComplex.cMul zVal zVal = (-1, 0) := by
    simp only [evalZPolyC, Rat.intCast_one, Rat.intCast_zero, CReal.ofRat_one, CReal.ofRat_zero]
      at hRoot
    apply CComplex.ext
    · have := congrArg Prod.fst hRoot; dsimp only [CComplex.cAdd, CComplex.cMul] at this ⊢; grind
    · have := congrArg Prod.snd hRoot; dsimp only [CComplex.cAdd, CComplex.cMul] at this ⊢; grind
  have hsqM1 : caComplexSqrt (-1, 0) = (0, 1) := by
    have hlt : (-1 : CReal) < 0 := by
      simpa only [CReal.ofRat_neg, CReal.ofRat_one, CReal.ofRat_zero] using
        (cReal_ofRat_lt_iff (-1) 0).mpr (by decide)
    have h01 : (0 : CReal) ≤ 1 := by
      simpa only [CReal.ofRat_zero, CReal.ofRat_one] using (CReal.ofRat_le_iff 0 1).mpr (by decide)
    rw [caComplexSqrt_real_neg hlt]
    congr 1; rw [show -(-1 : CReal) = 1 by grind]
    exact CReal.eq_of_sq_eq (cSqrt_nonneg _) h01 (by rw [cSqrt_mul_self h01, CReal.mul_one])
  rcases sq_eq_iff_pm_caComplexSqrt.mp hsq with h | h
  · left; rwa [hsqM1] at h
  · right; rw [h, hsqM1]; apply CComplex.ext <;> dsimp only [CComplex.cNeg] <;> grind

private theorem caSqrtDenest_root_quad {d : Int} {zVal : CComplex} (hd : 0 ≤ d)
    (hRoot : evalZPolyC [-d, 0, 1] zVal = (0, 0)) :
    zVal = (cSqrt (CReal.ofRat (d : Rat)), 0) ∨ zVal = (-cSqrt (CReal.ofRat (d : Rat)), 0) := by
  have hsq : CComplex.cMul zVal zVal = (CReal.ofRat (d : Rat), 0) := by
    simp only [evalZPolyC, Rat.intCast_neg, Rat.intCast_one, Rat.intCast_zero,
      CReal.ofRat_neg, CReal.ofRat_one, CReal.ofRat_zero] at hRoot
    apply CComplex.ext
    · have := congrArg Prod.fst hRoot; dsimp only [CComplex.cAdd, CComplex.cMul] at this ⊢; grind
    · have := congrArg Prod.snd hRoot; dsimp only [CComplex.cAdd, CComplex.cMul] at this ⊢; grind
  have hdNN : (0 : CReal) ≤ CReal.ofRat (d : Rat) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.intCast_nonneg.mpr hd)
  rcases sq_eq_iff_pm_caComplexSqrt.mp hsq with h | h
  · left; rwa [caComplexSqrt_real_nonneg hdNN] at h
  · right; rw [h, caComplexSqrt_real_nonneg hdNN]
    apply CComplex.ext <;> dsimp only [CComplex.cNeg] <;> grind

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

private theorem caSqrtDenest_effNeg_iff {qb : Rat} {genNeg bNeg : BitVec 64}
    (hqb0 : qb ≠ 0) (hGen : genNeg = 0#64 ∨ genNeg = 1#64)
    (hBNeg : (bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)) :
    (bNeg ^^^ genNeg ≠ 0#64) ↔ (if genNeg = 1#64 then -qb else qb) < 0 := by
  rcases hGen with rfl | rfl <;> rcases hBNeg with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩
  · exact ⟨fun _ => by simpa [show (0#64 : BitVec 64) ≠ 1#64 by decide] using hlt,
      fun _ => by decide⟩
  · exact ⟨fun h => absurd rfl h, fun h => by
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at h; exact absurd h hge⟩
  · exact ⟨fun h => absurd rfl h, fun h => by simp only [↓reduceIte] at h; grind⟩
  · exact ⟨fun _ => by simp only [↓reduceIte]; grind, fun _ => by decide⟩

private theorem caSqrtDenest_gauss_cand_sq {qa qb qc : Rat} {genNeg bNeg : BitVec 64}
    (hqcNN : 0 ≤ qc) (hNorm : qc * qc = qa * qa + qb * qb)
    (hGen : genNeg = 0#64 ∨ genNeg = 1#64)
    (hBNeg : (bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)) :
    let u : CComplex := (cSqrt (CReal.ofRat ((qc + qa) / 2)), 0)
    let vi : CComplex := (0, cSqrt (CReal.ofRat ((qc - qa) / 2)))
    let w : CComplex := if bNeg ^^^ genNeg ≠ 0#64 then CComplex.cSub u vi else CComplex.cAdd u vi
    let qbEff : Rat := if genNeg = 1#64 then -qb else qb
    CComplex.cMul w w = (CReal.ofRat qa, CReal.ofRat qbEff) := by
  intro u vi w qbEff
  have hNormEff : qc * qc = qa * qa + qbEff * qbEff := by
    dsimp only [qbEff]; rcases hGen with rfl | rfl <;> simp <;> grind
  by_cases hqb0 : qb = 0
  · subst hqb0
    have hEff0 : qbEff = 0 := by dsimp only [qbEff]; split <;> grind
    obtain ⟨hPNN, hMNN⟩ := caSqrtDenest_norm_nonneg hqcNN hNorm
    have hu2 := cSqrt_mul_self hPNN
    have hv2 := cSqrt_mul_self hMNN
    have huv0 : cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2)) = 0 := by
      have hsq : (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) *
          (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) = 0 := by
        have h1 : (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) *
            (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) =
            (cSqrt (CReal.ofRat ((qc + qa) / 2)) * cSqrt (CReal.ofRat ((qc + qa) / 2))) *
            (cSqrt (CReal.ofRat ((qc - qa) / 2)) * cSqrt (CReal.ofRat ((qc - qa) / 2))) := by grind
        rw [h1, hu2, hv2, ← CReal.ofRat_mul]
        rw [show ((qc + qa) / 2) * ((qc - qa) / 2) = 0 by grind, CReal.ofRat_zero]
      grind
    rw [hEff0]; dsimp only [w, u, vi]
    have hdiff : CReal.ofRat ((qc + qa) / 2) - CReal.ofRat ((qc - qa) / 2) = CReal.ofRat qa := by
      rw [← CReal.ofRat_sub]; congr 1; grind
    split <;> (apply CComplex.ext <;>
      dsimp only [CComplex.cMul, CComplex.cSub, CComplex.cAdd] <;> grind)
  · have hEffEq := caSqrtDenest_effNeg_iff hqb0 hGen hBNeg
    have hg := caSqrt_denest_gauss_sq (a := qa) (b := qbEff) (c := qc) hqcNN hNormEff
    have hwEq : w = caComplexSqrt (CReal.ofRat qa, CReal.ofRat qbEff) := by
      rw [← hg]; dsimp only [w, u, vi]
      by_cases hlt : qbEff < 0
      · have hne : bNeg ^^^ genNeg ≠ 0#64 := hEffEq.mpr hlt
        rw [ite_eq_left_iff.mpr (fun h => absurd hne h),
          ite_eq_left_iff.mpr (fun h => absurd hlt h)]
        apply CComplex.ext <;> dsimp only [CComplex.cSub] <;> grind
      · have heq : ¬ bNeg ^^^ genNeg ≠ 0#64 := fun h => hlt (hEffEq.mp h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h heq),
          ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
    rw [hwEq]; exact sq_eq_iff_pm_caComplexSqrt.mpr (Or.inl rfl)

private theorem caSqrtDenest_quad_cand_sq {qa qb qc : Rat} {d : Int} {genNeg bNeg : BitVec 64}
    (hd : 0 < d) (ha : 0 < qa) (hc : 0 ≤ qc) (hamc : 0 ≤ (qa - qc) / 2)
    (hNorm : qc * qc = qa * qa - (d : Rat) * (qb * qb))
    (hGen : genNeg = 0#64 ∨ genNeg = 1#64)
    (hBNeg : (bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)) :
    let u : CComplex := (cSqrt (CReal.ofRat ((qa + qc) / 2)), 0)
    let v : CComplex := (cSqrt (CReal.ofRat ((qa - qc) / 2)), 0)
    let w : CComplex := if bNeg ^^^ genNeg ≠ 0#64 then CComplex.cSub u v else CComplex.cAdd u v
    let qbEff : Rat := if genNeg = 1#64 then -qb else qb
    CComplex.cMul w w = (CReal.ofRat qa + CReal.ofRat qbEff * cSqrt (CReal.ofRat (d : Rat)), 0) :=
      by
  intro u v w qbEff
  have hNormEff : qc * qc = qa * qa - (d : Rat) * (qbEff * qbEff) := by
    dsimp only [qbEff]; rcases hGen with rfl | rfl <;> simp <;> grind
  by_cases hqb0 : qb = 0
  · subst hqb0
    have hEff0 : qbEff = 0 := by dsimp only [qbEff]; split <;> grind
    have hcEq : qc = qa := by
      have : (qc - qa) * (qc + qa) = 0 := by grind
      grind
    have hv0 : cSqrt (CReal.ofRat ((qa - qc) / 2)) = 0 := by
      rw [hcEq, show (qa - qa) / 2 = 0 by grind, CReal.ofRat_zero]
      exact CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
        (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])
    have hu2 : cSqrt (CReal.ofRat ((qa + qc) / 2)) * cSqrt (CReal.ofRat ((qa + qc) / 2)) =
        CReal.ofRat qa := by
      rw [hcEq, show (qa + qa) / 2 = qa by grind]
      exact cSqrt_mul_self ((CReal.ofRat_le_iff 0 qa).mpr (by grind))
    rw [hEff0, CReal.ofRat_zero]; dsimp only [w, u, v]; rw [hv0]
    split <;> (apply CComplex.ext <;>
      dsimp only [CComplex.cMul, CComplex.cSub, CComplex.cAdd] <;> grind)
  · have hEffEq := caSqrtDenest_effNeg_iff hqb0 hGen hBNeg
    have hdPosQ : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
    have hq := caSqrt_denest_quad_sq hdPosQ ha hc hamc hNormEff
    dsimp only at hq; dsimp only [w, u, v]
    by_cases hlt : qbEff < 0
    · have hne : bNeg ^^^ genNeg ≠ 0#64 := hEffEq.mpr hlt
      rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
      rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)] at hq
      apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cSub] <;> grind
    · have heq : ¬ bNeg ^^^ genNeg ≠ 0#64 := fun h => hlt (hEffEq.mp h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)] at hq
      apply CComplex.ext <;> dsimp only [CComplex.cMul, CComplex.cAdd] <;> grind

/-! ## 2. `ca_sqrt_denest_nf_wp` (Fn 41) -/

private abbrev caSqrtDenestGenSignExpr (isImag : Bool)
    (poolPtr ePtr negP : BitVec 64) (Jgen : Cont [i64]) : Expr Val Cont [i64] :=
  (.let_ { code := .add i64, args := (Arg.var ePtr, Arg.imm (if isImag then 176 else 136), ()) }
     fun p1 =>
   .call (as := [i64, i64]) (bs := [i64]) "arb_is_positive"
     (Arg.var poolPtr, Arg.var p1.1, ()) fun r1 =>
   .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
   .jnz (Arg.var b1.1) (.jump Jgen (Arg.imm 0, ()))
     (.let_ { code := .add i64, args := (Arg.var ePtr, Arg.imm 136, ()) } fun p2 =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "acb_neg"
        (Arg.var poolPtr, Arg.var negP, Arg.var p2.1, ()) fun r2 =>
      .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
      .jnz (Arg.var b2.1)
        (if isImag then
          .let_ { code := .add i64, args := (Arg.var negP, Arg.imm 40, ()) } fun p3 =>
          .call (as := [i64, i64]) (bs := [i64]) "arb_is_positive"
            (Arg.var poolPtr, Arg.var p3.1, ()) fun r3 =>
          .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
          .jnz (Arg.var b3.1) (.jump Jgen (Arg.imm 1, ())) (.ret (Arg.imm 0, ()))
        else
          .call (as := [i64, i64]) (bs := [i64]) "arb_is_positive"
            (Arg.var poolPtr, Arg.var negP, ()) fun r3 =>
          .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
          .jnz (Arg.var b3.1) (.jump Jgen (Arg.imm 1, ())) (.ret (Arg.imm 0, ())))
        (.ret (Arg.imm 0, ()))))

private abbrev jnzZero (v : Val i64) (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var v, Arg.imm 0, ()) } fun b =>
  .jnz (Arg.var b.1) (.ret (Arg.imm 0, ())) cont

private abbrev caSqrtDenestCombineExpr
    (poolPtr ctx resPtr xPtr candP uP vP bP genNeg : BitVec 64) : Expr Val Cont [i64] :=
  .group (sig := [[i64]]) (fun _Jb =>
    Blocks.cons (fun bNeg =>
      .let_ { code := .xor i64, args := (Arg.var bNeg.1, Arg.var genNeg, ()) } fun effN =>
      .group (sig := [[]]) (fun _Jc =>
        Blocks.cons (fun _ =>
          .call (as := [i64, i64, i64]) (bs := [i64]) "ca_certify_sqrt_sign"
            (Arg.var ctx, Arg.var candP, Arg.var xPtr, ()) fun rC => jnzZero rC.1 <|
          .call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
            (Arg.var ctx, Arg.var resPtr, Arg.var candP, ()) fun rCp => .ret (Arg.var rCp.1, ()))
          Blocks.nil)
       fun Jcert =>
       .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var effN.1, Arg.imm 0, ()) } fun bEff =>
       .jnz (Arg.var bEff.1)
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_sub"
            (Arg.var ctx, Arg.var candP, Arg.var uP, Arg.var vP, ()) fun rS =>
          jnzZero rS.1 (.jump Jcert.1 ()))
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
            (Arg.var ctx, Arg.var candP, Arg.var uP, Arg.var vP, ()) fun rA =>
          jnzZero rA.1 (.jump Jcert.1 ()))) Blocks.nil)
   fun Jbneg =>
   .load i64 (Arg.var bP) fun bNum =>
   .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
     (Arg.var poolPtr, Arg.var bNum, ()) fun rNeg =>
   .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var rNeg.1, Arg.imm 0, ()) } fun bNeg =>
   .jnz (Arg.var bNeg.1) (.jump Jbneg.1 (Arg.imm 1, ())) (.jump Jbneg.1 (Arg.imm 0, ()))

private abbrev caSqrtDenestHalfExpr
    (poolPtr xP yP hpP hmP twoP : BitVec 64) (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
    (Arg.var poolPtr, Arg.var hpP, Arg.var xP, Arg.var yP, ()) fun p1 => jnzZero p1.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
    (Arg.var poolPtr, Arg.var hpP, Arg.var hpP, Arg.var twoP, ()) fun p2 => jnzZero p2.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
    (Arg.var poolPtr, Arg.var hmP, Arg.var xP, Arg.var yP, ()) fun p3 => jnzZero p3.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
    (Arg.var poolPtr, Arg.var hmP, Arg.var hmP, Arg.var twoP, ()) fun p4 => jnzZero p4.1 cont

private abbrev caSqrtDenestAllocNegCandExpr (arenaPtr : BitVec 64)
    (K : Val i64 → Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 80, ()) fun negP =>
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 144, ()) fun candP =>
  jnzZero negP.1 <| jnzZero candP.1 <| K negP.1 candP.1

private abbrev caSqrtDenestCase1Expr
    (poolPtr arenaPtr ctx resPtr xPtr ePtr aP bP cP hpP hmP twoP : BitVec 64) :
    Expr Val Cont [i64] :=
  caSqrtDenestAllocNegCandExpr arenaPtr fun negP candP =>
  .group (sig := [[i64]]) (fun _Jg =>
    Blocks.cons (fun gNeg =>
      caSqrtDenestHalfExpr poolPtr cP aP hpP hmP twoP <|
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun uP =>
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun vP =>
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun icP =>
      jnzZero uP.1 <| jnzZero vP.1 <| jnzZero icP.1 <|
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
        (Arg.var ctx, Arg.var uP.1, Arg.var hpP, ()) fun rU => jnzZero rU.1 <|
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
        (Arg.var ctx, Arg.var vP.1, Arg.var hmP, ()) fun rV => jnzZero rV.1 <|
      .call (as := [i64, i64]) (bs := [i64]) "ca_i"
        (Arg.var ctx, Arg.var icP.1, ()) fun rI => jnzZero rI.1 <|
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
        (Arg.var ctx, Arg.var vP.1, Arg.var vP.1, Arg.var icP.1, ()) fun rM => jnzZero rM.1 <|
      caSqrtDenestCombineExpr poolPtr ctx resPtr xPtr candP uP.1 vP.1 bP gNeg.1) Blocks.nil)
   fun Jgen => caSqrtDenestGenSignExpr true poolPtr ePtr negP Jgen.1

private abbrev caSqrtDenestCase2Expr
    (poolPtr arenaPtr ctx resPtr xPtr ePtr aP bP cP hpP hmP twoP : BitVec 64) :
    Expr Val Cont [i64] :=
  caSqrtDenestAllocNegCandExpr arenaPtr fun negP candP =>
  .group (sig := [[i64]]) (fun _Jg =>
    Blocks.cons (fun gNeg =>
      caSqrtDenestHalfExpr poolPtr aP cP hpP hmP twoP <|
      .load i64 (Arg.var hmP) fun hmNum =>
      .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
        (Arg.var poolPtr, Arg.var hmNum, ()) fun rHN =>
      .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var rHN.1, Arg.imm 0, ()) } fun bHN =>
      .jnz (Arg.var bHN.1) (.ret (Arg.imm 0, ())) <|
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun uP =>
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var arenaPtr, Arg.imm 144, ()) fun vP =>
      jnzZero uP.1 <| jnzZero vP.1 <|
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
        (Arg.var ctx, Arg.var uP.1, Arg.var hpP, ()) fun rU => jnzZero rU.1 <|
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt_rat"
        (Arg.var ctx, Arg.var vP.1, Arg.var hmP, ()) fun rV => jnzZero rV.1 <|
      caSqrtDenestCombineExpr poolPtr ctx resPtr xPtr candP uP.1 vP.1 bP gNeg.1) Blocks.nil)
   fun Jgen => caSqrtDenestGenSignExpr false poolPtr ePtr negP Jgen.1

private abbrev caSqrtDenestBrComputeExpr
    (poolPtr arenaPtr ctx resPtr xPtr ePtr dBi aP bP dRP a2P b2P db2P normP cP hpP hmP twoP :
      BitVec 64) : Expr Val Cont [i64] :=
  .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 32, ()) } fun p1 =>
  .load i64 (Arg.var p1.1) fun cPtr0 =>
  .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun p2 =>
  .let_ { code := .add i64, args := (Arg.var cPtr0, Arg.var p2.1, ()) } fun p3 =>
  .load i64 (Arg.var p3.1) fun h0 =>
  .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 40, ()) } fun p4 =>
  .load i64 (Arg.var p4.1) fun den0 =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
    (Arg.var poolPtr, Arg.var aP, Arg.var h0, Arg.var den0, ()) fun r1 => jnzZero r1.1 <|
  .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 32, ()) } fun p5 =>
  .load i64 (Arg.var p5.1) fun cPtr1 =>
  .let_ { code := .mul i64, args := (Arg.imm 1, Arg.imm 8, ()) } fun p6 =>
  .let_ { code := .add i64, args := (Arg.var cPtr1, Arg.var p6.1, ()) } fun p7 =>
  .load i64 (Arg.var p7.1) fun h1 =>
  .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 40, ()) } fun p8 =>
  .load i64 (Arg.var p8.1) fun den1 =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
    (Arg.var poolPtr, Arg.var bP, Arg.var h1, Arg.var den1, ()) fun r2 => jnzZero r2.1 <|
  .let_ { code := .sext 32 64, args := (Arg.imm 2, ()) } fun twoI =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "br_from_i64"
    (Arg.var poolPtr, Arg.var twoP, Arg.var twoI.1, ()) fun r3 => jnzZero r3.1 <|
  .store (t := i64) (Arg.var dBi) (Arg.var dRP) <|
  .let_ { code := .add i64, args := (Arg.var dRP, Arg.imm 8, ()) } fun pd8 =>
  .store (t := i64) (Arg.imm 3) (Arg.var pd8.1) <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
    (Arg.var poolPtr, Arg.var a2P, Arg.var aP, Arg.var aP, ()) fun r4 => jnzZero r4.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
    (Arg.var poolPtr, Arg.var b2P, Arg.var bP, Arg.var bP, ()) fun r5 => jnzZero r5.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
    (Arg.var poolPtr, Arg.var db2P, Arg.var dRP, Arg.var b2P, ()) fun r6 => jnzZero r6.1 <|
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
    (Arg.var poolPtr, Arg.var normP, Arg.var a2P, Arg.var db2P, ()) fun r7 => jnzZero r7.1 <|
  .call (as := [i64, i64, i64]) (bs := [i64]) "ca_br_sqrt_exact"
    (Arg.var ctx, Arg.var cP, Arg.var normP, ()) fun r8 => jnzZero r8.1 <|
  .call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
    (Arg.var poolPtr, Arg.var dBi, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) fun rCmp =>
  .let_ { code := .sext 32 64, args := (Arg.imm 0, ()) } fun z0 =>
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rCmp.1, Arg.var z0.1, ()) } fun bCmp =>
  .jnz (Arg.var bCmp.1)
    (caSqrtDenestCase1Expr poolPtr arenaPtr ctx resPtr xPtr ePtr aP bP cP hpP hmP twoP) <|
  .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
    (Arg.var poolPtr, Arg.var dBi, ()) fun rDN =>
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rDN.1, Arg.imm 0, ()) } fun bDN =>
  .jnz (Arg.var bDN.1)
    (.load i64 (Arg.var aP) fun aNum1 =>
     .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
       (Arg.var poolPtr, Arg.var aNum1, ()) fun rAN =>
     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rAN.1, Arg.imm 0, ()) } fun bAN =>
     .jnz (Arg.var bAN.1)
       (.load i64 (Arg.var aP) fun aNum2 =>
        .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var aNum2, Arg.imm 1, ()) } fun bAZ =>
        .jnz (Arg.var bAZ.1)
          (caSqrtDenestCase2Expr poolPtr arenaPtr ctx resPtr xPtr ePtr aP bP cP hpP hmP twoP)
          (.ret (Arg.imm 0, ())))
       (.ret (Arg.imm 0, ())))
    (.ret (Arg.imm 0, ()))

private theorem caSqrtDenest_bigRat_mono4 {st1 st2 : PoolState} {p1 p2 p3 p4 : BitVec 64}
    {q1 q2 q3 q4 : Rat} {F : Mem 64 → Prop} {m : Mem 64} (hExt : st1.Extends st2)
    (hm : (BigRat.AtRat st1 p1 q1 ⋆ BigRat.AtRat st1 p2 q2 ⋆ BigRat.AtRat st1 p3 q3 ⋆
      BigRat.AtRat st1 p4 q4 ⋆ F) m) :
    (BigRat.AtRat st2 p1 q1 ⋆ BigRat.AtRat st2 p2 q2 ⋆ BigRat.AtRat st2 p3 q3 ⋆
      BigRat.AtRat st2 p4 q4 ⋆ F) m := by
  have mo : ∀ {p : BitVec 64} {q : Rat} {G}, (BigRat.AtRat st1 p q ⋆ G) m →
      (BigRat.AtRat st2 p q ⋆ G) m := fun h => sep_mono (fun _ => BigRat.At.mono hExt) h
  have s1 := mo (by framecalc using hm : (BigRat.AtRat st1 p1 q1 ⋆ _) m)
  have s2 := mo (by framecalc using s1 : (BigRat.AtRat st1 p2 q2 ⋆ _) m)
  have s3 := mo (by framecalc using s2 : (BigRat.AtRat st1 p3 q3 ⋆ _) m)
  have s4 := mo (by framecalc using s3 : (BigRat.AtRat st1 p4 q4 ⋆ _) m)
  framecalc using s4

private theorem caSqrtDenest_alloc_neg_cand (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {qa qb qc : Rat} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {K : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hStep0 : CaStep st st0 ar ar0 cs cs)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
      BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
      CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hK : ∀ (negP candP : BitVec 64) (arN2 : ArenaState) (mN2 : Mem 64),
      arN2.Wf → CaStep st st0 ar arN2 cs cs →
      (CaCtxFullAt L ctx st0 arN2 cs ⋆ AcbSlot negP ⋆ CaFullSlot candP ⋆
       BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆ BigRat.AtRat st0 cP qc ⋆
       BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
       CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) mN2 → wp Γ Q X (K negP candP) mN2) :
    wp Γ Q X (caSqrtDenestAllocNegCandExpr L.arenaPtr K) m0 := by
  dsimp only [caSqrtDenestAllocNegCandExpr, jnzZero]
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc hStep0.2.2.1 rfl 80#64 rfl (by decide)
    (by framecalc using hm0) (fun negP arN1 mN1 harN1 hEN1 hmN1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc harN1 rfl 144#64 rfl (by decide)
    (by framecalc using hmN1) (fun candP arN2 mN2 harN2 hEN2 hmN2 => ?_)
  have hStepN2 := CaStep.trans hStep0
    (CaStep.of_arena hStep0.1 harN2 (ArenaState.Extends.trans hEN1 hEN2))
  have hFailN2 : Q (0#64, ()) mN2 := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using hmN2 : (CaUnaryPre L st0 cs resPtr xPtr x R ⋆ _) mN2)
    exact hFail st0 arN2 cs _ mN2 hStepN2 (by framecalc using s1)
  fbranch hneg0 hnegNz; · exact hFailN2
  fbranch hcand0 hcandNz; · exact hFailN2
  simp only [show negP ≠ 0#64 from hnegNz, show candP ≠ 0#64 from hcandNz, ↓reduceIte] at hmN2
  have s1 := sep_mono (P' := AcbSlot negP) (fun _ h => caTail_region80_to_acbSlot h)
    (by framecalc using hmN2 : (region negP 80 ⋆ _) mN2)
  have s2 := sep_mono (P' := CaFullSlot candP) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using s1 : (region candP 144 ⋆ _) mN2)
  exact hK negP candP arN2 mN2 harN2 hStepN2 (by framecalc using s2)

private theorem caSqrtDenest_br_half (Γ : Env)
    (hBrAdd : Γ.Has "br_add" CaDeps.brAddOomSpec)
    (hBrSub : Γ.Has "br_sub" CaDeps.brSubOomSpec)
    (hBrDiv : Γ.Has "br_div" CaDeps.brDivOomSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candP pX pY bP hpP hmP twoP : BitVec 64}
    {st stG : PoolState} {ar arN2 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {qx qy qb : Rat} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {cont : Expr Val Cont [i64]} {mG : Mem 64}
    (hStepG : CaStep st stG ar arN2 cs cs)
    (hmG : (CaCtxFullAt L ctx stG arN2 cs ⋆ CaFullSlot candP ⋆ BigRat.AtRat stG pX qx ⋆
      BigRat.AtRat stG pY qy ⋆ BigRat.AtRat stG bP qb ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
      BigRat.AtRat stG twoP 2 ⋆ CaUnaryPre L stG cs resPtr xPtr x R ⋆ PExtra) mG)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hCont : ∀ (st4 : PoolState) (m4 : Mem 64), CaPoolStep stG st4 →
      (CaCtxFullAt L ctx st4 arN2 cs ⋆ CaFullSlot candP ⋆
       BigRat.AtRat st4 hpP ((qx + qy) / 2) ⋆ BigRat.AtRat st4 hmP ((qx - qy) / 2) ⋆
       BigRat.AtRat st4 bP qb ⋆ BigRat.AtRat st4 pX qx ⋆ BigRat.AtRat st4 pY qy ⋆
       BigRat.AtRat st4 twoP 2 ⋆ CaUnaryPre L st4 cs resPtr xPtr x R ⋆ PExtra) m4 →
      wp Γ Q X cont m4) :
    wp Γ Q X (caSqrtDenestHalfExpr L.poolPtr pX pY hpP hmP twoP cont) mG := by
  dsimp only [caSqrtDenestHalfExpr, jnzZero]
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hmG : (CaCtxFullAt L ctx stG arN2 cs ⋆ _) mG)
  have hFailP : ∀ (st' : PoolState) (P : Mem 64 → Prop) (m' : Mem 64), CaPoolStep stG st' →
      (BiPool.At L.poolPtr st' ⋆ Fp stG ⋆ P ⋆ CaUnaryPre L stG cs resPtr xPtr x R) m' →
      Q (0#64, ()) m' := fun st' P m' hPS' hm' => by
    have s1 := sep_mono (P' := Fp st') (fun _ h => hMoP stG st' _ hPS'.2 h)
      (by framecalc using hm' : (Fp stG ⋆ _) m')
    have s2 := hReP st' _ m' (by framecalc using s1)
    have s3 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using s2 : (CaUnaryPre L stG cs resPtr xPtr x R ⋆ _) m')
    exact hFail st' arN2 cs _ m' (CaStep.trans hStepG (CaStep.of_pool hPS' hStepG.2.2.1))
      (by framecalc using s3)
  have h2Ne : (2 : Rat) ≠ 0 := by decide
  refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨stG, qx, qy, _, hStepG.1, trivial, caBrBin_disj_pre (by framecalc using hSpP),
    fun rc1 st1 m1 hrc1 hPS1 => ?_⟩
  dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hm1' := sep_mono (P' := BigRat.AtRat st1 twoP 2) (fun _ h => BigRat.At.mono hPS1.2 h)
      (by framecalc using hm1 : (BigRat.AtRat stG twoP 2 ⋆ _) m1)
    refine wp_call_spec hBrDiv ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, qx + qy, 2, _, hPS1.1, h2Ne, caBrBin_same_pre (by framecalc using hm1'),
      fun rc2 st2 m2 hrc2 hPS2 => ?_⟩
    dsimp only; refine ⟨fun h12 hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hPS02 : CaPoolStep stG st2 := ⟨hPS2.1, PoolState.Extends.trans hPS1.2 hPS2.2⟩
      have hm2' : (BiPool.At L.poolPtr st2 ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st2 pX qx ⋆
          BigRat.AtRat st2 pY qy ⋆ BigRat.AtRat st2 hpP ((qx + qy) / 2) ⋆
          BigRat.AtRat st2 twoP 2 ⋆ BigRat.AtRat stG bP qb ⋆ Fp stG ⋆ CaFullSlot candP ⋆
          CaUnaryPre L stG cs resPtr xPtr x R ⋆ PExtra) m2 := by
        have s1 := sep_mono (P' := BigRat.AtRat st2 pX qx) (fun _ h => BigRat.At.mono hPS02.2 h)
          (by framecalc using hm2 : (BigRat.AtRat stG pX qx ⋆ _) m2)
        have s2 := sep_mono (P' := BigRat.AtRat st2 pY qy) (fun _ h => BigRat.At.mono hPS02.2 h)
          (by framecalc using s1 : (BigRat.AtRat stG pY qy ⋆ _) m2)
        have s3 := sep_mono (P' := BigRat.AtRat st2 twoP 2) (fun _ h => BigRat.At.mono hPS2.2 h)
          (by framecalc using s2 : (BigRat.AtRat st1 twoP 2 ⋆ _) m2)
        framecalc using s3
      refine wp_call_spec hBrSub ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, qx, qy, _, hPS2.1, trivial, caBrBin_disj_pre (by framecalc using hm2'),
        fun rc3 st3 m3 hrc3 hPS3 => ?_⟩
      dsimp only; refine ⟨fun h13 hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hPS03 : CaPoolStep stG st3 := ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩
        have hm3' := sep_mono (P' := BigRat.AtRat st3 twoP 2) (fun _ h => BigRat.At.mono hPS3.2 h)
          (by framecalc using hm3 : (BigRat.AtRat st2 twoP 2 ⋆ _) m3)
        refine wp_call_spec hBrDiv ?_; dsimp only [vals, Arg.val]
        refine ⟨st3, qx - qy, 2, _, hPS3.1, h2Ne, caBrBin_same_pre (by framecalc using hm3'),
          fun rc4 st4 m4 hrc4 hPS4 => ?_⟩
        dsimp only; refine ⟨fun h14 hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hPS04 : CaPoolStep stG st4 := ⟨hPS4.1, PoolState.Extends.trans hPS03.2 hPS4.2⟩
          have s1 := sep_mono (P' := Fp st4) (fun _ h => hMoP stG st4 _ hPS04.2 h)
            (by framecalc using hm4 : (Fp stG ⋆ _) m4)
          have s2 := hReP st4 _ m4 (by framecalc using s1)
          have hE34 := PoolState.Extends.trans hPS3.2 hPS4.2
          have s3 := sep_mono (P' := BigRat.AtRat st4 hpP ((qx + qy) / 2))
            (fun _ h => BigRat.At.mono hE34 h)
            (by framecalc using s2 : (BigRat.AtRat st2 hpP _ ⋆ _) m4)
          have s4 := sep_mono (P' := BigRat.AtRat st4 pX qx) (fun _ h => BigRat.At.mono hE34 h)
            (by framecalc using s3 : (BigRat.AtRat st2 pX qx ⋆ _) m4)
          have s5 := sep_mono (P' := BigRat.AtRat st4 pY qy) (fun _ h => BigRat.At.mono hE34 h)
            (by framecalc using s4 : (BigRat.AtRat st2 pY qy ⋆ _) m4)
          have s6 := sep_mono (P' := BigRat.AtRat st4 bP qb) (fun _ h => BigRat.At.mono hPS04.2 h)
            (by framecalc using s5 : (BigRat.AtRat stG bP qb ⋆ _) m4)
          have s7 := sep_mono (P' := CaUnaryPre L st4 cs resPtr xPtr x R)
            (fun _ h => caUnaryPre_mono hPS04.2 (CaCtxState.Extends.refl cs) h)
            (by framecalc using s6 : (CaUnaryPre L stG cs resPtr xPtr x R ⋆ _) m4)
          have s8 := sep_mono (P' := BigRat.AtRat st4 twoP 2) (fun _ h => BigRat.At.mono hPS4.2 h)
            (by framecalc using s7 : (BigRat.AtRat st3 twoP 2 ⋆ _) m4)
          exact hCont st4 m4 hPS04 (by framecalc using s8)
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold; exact hFailP st4 _ m4 ⟨hPS4.1, PoolState.Extends.trans hPS03.2 hPS4.2⟩ (by
              framecalc using hm4)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold; exact hFailP st3 _ m3 ⟨hPS3.1, PoolState.Extends.trans hPS02.2 hPS3.2⟩ (by
            framecalc using hm3)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold; exact hFailP st2 _ m2 ⟨hPS2.1, PoolState.Extends.trans hPS1.2 hPS2.2⟩ (by
          framecalc using hm2)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFailP st1 _ m1 hPS1 (by framecalc using hm1)
    · exact absurd rfl hbad1

private theorem caSqrtDenest_gen_sign_wp (Γ : Env) (isImag : Bool)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr negP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {ei : Nat} {ent : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jgen : Cont [i64]} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hGetE : cs.exts[ei]? = some ent)
    (hKind : ent.kind = .qqbar P zVal) (hCont : ent.enc.contains zVal)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ AcbSlot negP ⋆
      CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hJgen : ∀ (gNeg : BitVec 64) (st' : PoolState) (P' : Mem 64 → Prop) (m' : Mem 64),
      CaPoolStep st0 st' →
      ((gNeg = 0#64 ∧ (if isImag then (0 : CReal) < zVal.2 else (0 : CReal) < zVal.1)) ∨
       (gNeg = 1#64 ∧ (if isImag then zVal.2 < 0 else zVal.1 < 0))) →
      (CaCtxFullAt L ctx st' ar0 cs ⋆ CaUnaryPre L st' cs resPtr xPtr x R ⋆ P' ⋆ PExtra) m' →
      Jgen (gNeg, ()) m') :
    wp Γ Q X (caSqrtDenestGenSignExpr isImag L.poolPtr
      (L.extsPtr + BitVec.ofNat 64 (224 * ei)) negP Jgen) m0 := by
  let ePtr := L.extsPtr + BitVec.ofNat 64 (224 * ei)
  obtain ⟨F, hSp, hMo, hRe⟩ := caCtxFullAt_split_pool_extEnc hGetE hKind
    (by framecalc using hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ _) m0)
  have hFail0 : ∀ (st' : PoolState) (P' : Mem 64 → Prop) (m' : Mem 64), CaPoolStep st0 st' →
      (BiPool.At L.poolPtr st' ⋆ AcbAt st' (ePtr + 136#64) ent.enc ⋆ F st0 ⋆ P' ⋆
        CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m' → Q (0#64, ()) m' :=
    fun st' P' m' hPS' hm' => by
      have s1 := sep_mono (P' := F st') (fun _ h => hMo st0 st' _ hPS'.2 h)
        (by framecalc using hm' : (F st0 ⋆ _) m')
      have s2 := hRe st' _ m' (by framecalc using s1)
      have s3 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
        (by framecalc using s2 : (CaUnaryPre L st0 cs resPtr xPtr x R ⋆ _) m')
      exact hFail st' ar0 cs _ m' (CaStep.trans hStep0 (CaStep.of_pool hPS' hStep0.2.2.1))
        (by framecalc using s3)
  have h176 : ePtr + 136#64 + 40#64 = ePtr + 176#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [caSqrtDenestGenSignExpr]; wp_unfold
  have hSpArb : (BiPool.At L.poolPtr st0 ⋆
      ArbAt st0 (ePtr + 136#64) ent.enc.1 ⋆ ArbAt st0 (ePtr + 176#64) ent.enc.2 ⋆
      F st0 ⋆ AcbSlot negP ⋆ CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0 := by
    have hU := sep_mono (P' := ArbAt st0 (ePtr + 136#64) ent.enc.1 ⋆
        ArbAt st0 (ePtr + 176#64) ent.enc.2)
      (fun _ h => by unfold AcbAt at h; rwa [h176] at h)
      (by framecalc using hSp : (AcbAt st0 (ePtr + 136#64) ent.enc ⋆ _) m0)
    framecalc using hU
  have hArb1 : (BiPool.At L.poolPtr st0 ⋆
      ArbAt st0 (L.extsPtr + BitVec.ofNat 64 (224 * ei) + if isImag then 176#64 else 136#64)
        (if isImag then ent.enc.2 else ent.enc.1) ⋆
      (ArbAt st0 (L.extsPtr + BitVec.ofNat 64 (224 * ei) + if isImag then 136#64 else 176#64)
        (if isImag then ent.enc.1 else ent.enc.2) ⋆ F st0 ⋆ AcbSlot negP ⋆
        CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra)) m0 := by
    cases isImag
    · dsimp only [ePtr] at hSpArb; simp only [Bool.false_eq_true, ↓reduceIte]
      framecalc using hSpArb
    · dsimp only [ePtr] at hSpArb; simp only [↓reduceIte]; framecalc using hSpArb
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, if isImag then ent.enc.2 else ent.enc.1, _, hStep0.1, hArb1,
    fun rc1 hrc1 hPos1 => ?_⟩
  dsimp only; wp_unfold
  fbranch h1Nz h1Z
  · have hrc1Eq : rc1 = 1#64 := hrc1.resolve_left h1Nz
    refine hJgen 0#64 st0 (AcbSlot negP) m0 ⟨hStep0.1, PoolState.Extends.refl st0⟩
      (Or.inl ⟨rfl, ?_⟩) (by framecalc using hm0)
    cases isImag
    · exact hPos1 hrc1Eq zVal.1 hCont.1
    · exact hPos1 hrc1Eq zVal.2 hCont.2
  · refine wp_call_spec hAcbNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, ent.enc, _, hStep0.1, by framecalc using hSp, fun rc2 st1 m1 hrc2 hPS1 => ?_⟩
    dsimp only; refine ⟨fun h12 hm1 => ?_, fun h02 hm1 => ?_⟩
    · subst h12; fbranch _hok2 hbad2; rotate_left; · exact absurd hbad2 (by decide)
      have hm1Arb : (BiPool.At L.poolPtr st1 ⋆
          ArbAt st1 negP (caArbNeg ent.enc.1) ⋆ ArbAt st1 (negP + 40#64) (caArbNeg ent.enc.2) ⋆
          AcbAt st1 (ePtr + 136#64) ent.enc ⋆ F st0 ⋆
          CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m1 := by
        have hU := sep_mono (P' := ArbAt st1 negP (caArbNeg ent.enc.1) ⋆
            ArbAt st1 (negP + 40#64) (caArbNeg ent.enc.2))
          (fun _ h => by unfold AcbAt caAcbNeg at h; exact h)
          (by framecalc using hm1 : (AcbAt st1 negP (caAcbNeg ent.enc) ⋆ _) m1)
        framecalc using hU
      have hStep1Ok : (if isImag then zVal.2 < 0 else zVal.1 < 0) → Jgen (1#64, ()) m1 :=
        fun hNeg => by
          have s1 := sep_mono (P' := F st1) (fun _ h => hMo st0 st1 _ hPS1.2 h)
            (by framecalc using hm1 : (F st0 ⋆ _) m1)
          have s2 := hRe st1 _ m1 (by framecalc using s1)
          have s3 := sep_mono (P' := CaUnaryPre L st1 cs resPtr xPtr x R)
            (fun _ h => caUnaryPre_mono hPS1.2 (CaCtxState.Extends.refl cs) h)
            (by framecalc using s2 : (CaUnaryPre L st0 cs resPtr xPtr x R ⋆ _) m1)
          exact hJgen 1#64 st1 (AcbAt st1 negP (caAcbNeg ent.enc)) m1 hPS1
            (Or.inr ⟨rfl, hNeg⟩) (by framecalc using s3)
      cases isImag
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, caArbNeg ent.enc.1, _, hPS1.1, by framecalc using hm1Arb,
          fun rc3 hrc3 hPos3 => ?_⟩
        dsimp only; wp_unfold; fbranch h3Nz h3Z
        · have hNegPos := hPos3 (hrc3.resolve_left h3Nz) (-zVal.1) (caArbNeg_contains_se hCont.1)
          exact hStep1Ok ⟨by grind, fun h => hNegPos.2 (by grind)⟩
        · exact hFail0 st1 _ m1 hPS1 (by framecalc using hm1)
      · simp only [↓reduceIte]; wp_unfold
        refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, caArbNeg ent.enc.2, _, hPS1.1, by framecalc using hm1Arb,
          fun rc3 hrc3 hPos3 => ?_⟩
        dsimp only; wp_unfold; fbranch h3Nz h3Z
        · have hNegPos := hPos3 (hrc3.resolve_left h3Nz) (-zVal.2) (caArbNeg_contains_se hCont.2)
          exact hStep1Ok ⟨by grind, fun h => hNegPos.2 (by grind)⟩
        · exact hFail0 st1 _ m1 hPS1 (by framecalc using hm1)
    · subst h02; fbranch hbad2 _hok2; · exact absurd rfl hbad2
      wp_unfold; exact hFail0 st1 _ m1 hPS1 (by framecalc using hm1)

private theorem caSqrtDenest_combine_cert_copy (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hCaSub : Γ.Has "ca_sub" caSubFullSpec)
    (hCaAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr candP uP vP bP genNeg : BitVec 64}
    {st stM : PoolState} {ar arM : ArenaState} {cs csM : CaCtxState}
    {x uE vE : CaElemRef} {qb : Rat} {zu zv : CComplex}
    {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mM : Mem 64}
    (hStep0M : CaStep st stM ar arM cs csM) (hcsWf : cs.Wf L)
    (hwfX : CaElemWf cs x) (hwfU : CaElemWf csM uE) (hwfV : CaElemWf csM vE)
    (hscU : caFieldScale csM (caElemFieldIdx uE) = 1)
    (hscV : caFieldScale csM (caElemFieldIdx vE) = 1)
    (hDenU : caDen csM.toRef uE = some zu) (hDenV : caDen csM.toRef vE = some zv)
    (hSq : ∀ bNeg : BitVec 64, ((bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)) →
      ∀ z : CComplex, caDen cs.toRef x = some z →
        let w := if bNeg ^^^ genNeg ≠ 0#64 then CComplex.cSub zu zv else CComplex.cAdd zu zv
        CComplex.cMul w w = z)
    (hmM : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullSlot candP ⋆ CaFullAt stM uP uE ⋆
      CaFullAt stM vP vE ⋆ BigRat.AtRat stM bP qb ⋆
      CaUnaryPre L stM csM resPtr xPtr x R ⋆ PExtra) mM)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef x = some z → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (caSqrtDenestCombineExpr L.poolPtr ctx resPtr xPtr candP uP vP bP genNeg) mM := by
  dsimp only [caSqrtDenestCombineExpr, jnzZero]
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun b => b)
    (fun bNeg m0 => m0 = mM ∧ ((bNeg = 1#64 ∧ qb < 0) ∨ (bNeg = 0#64 ∧ ¬ qb < 0)))
    (fun _ bNeg m0 ⟨hm0, hBNeg⟩ => ?_)
    (fun Jb hJb => ?_)
  rotate_left
  · wp_unfold
    obtain ⟨bNumH, hldBN, hDenBN⟩ :=
      bigRatAtRat_load_num (by framecalc using hmM : (BigRat.AtRat stM bP qb ⋆ _) mM)
    obtain ⟨FpM, hSpPM, _, _⟩ :=
      caCtxFullAt_split_pool (by framecalc using hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)
    refine ⟨bNumH, hldBN, ?_⟩
    refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨stM, qb.num, _, hStep0M.1, hDenBN, by framecalc using hSpPM, ?_⟩
    dsimp only; wp_unfold; fbranch hNegB hPosB
    · have hqbLt : qb < 0 := rat_lt_zero_iff_num.mpr (by
        by_cases h : qb.num < 0
        · exact h
        · simp only [h, ↓reduceIte] at hNegB; exact absurd rfl hNegB)
      exact hJb 1#64 mM ⟨rfl, Or.inl ⟨rfl, hqbLt⟩⟩
    · have hqbGe : ¬ qb < 0 := fun hlt => by
        have hn := rat_lt_zero_iff_num.mp hlt
        simp only [hn, ↓reduceIte] at hPosB; exact absurd hPosB (by decide)
      exact hJb 0#64 mM ⟨rfl, Or.inr ⟨rfl, hqbGe⟩⟩
  subst m0; simp only [Blocks.get]; wp_unfold
  -- Join `Jcert`: `ca_certify_sqrt_sign(ctx, cand, x)` -> `ca_copy_struct(ctx, res, cand)`
  refine wp_join0 (fun mC => ∃ stC arC csC candE wC P',
      CaStep st stC ar arC cs csC ∧ CaElemWf csC candE ∧
      caFieldScale csC (caElemFieldIdx candE) = 1 ∧
      caDen csC.toRef candE = some wC ∧
      (∀ z, caDen cs.toRef x = some z → CComplex.cMul wC wC = z) ∧
      (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candP candE ⋆
       CaUnaryPre L stC csC resPtr xPtr x R ⋆ P') mC)
    (fun _ mC ⟨stC, arC, csC, candE, wC, P', hStepC, hwfC, hscC, hDenC, hSqC, hmC⟩ => by
      simp only [Blocks.get]
      have hCertPre : (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candP candE ⋆
          CaReadPre L stC csC xPtr x (CaUnaryPre L stC csC resPtr xPtr x R ⋆ P')) mC := by
        obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hmC :
          ((CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC candP candE) ⋆
           (CaUnaryPre L stC csC resPtr xPtr x R ⋆ P')) mC)
        obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp hO
        exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
          ⟨CaReadable.mono_mem (by rw [← huU]; exact memSub_union_left hdU)
            (caUnaryPre_to_readable hU), hO⟩⟩
      refine wp_call_spec hCert ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stC, arC, csC, candE, x, _, hStepC.1, hStepC.2.2.1, hwfC,
        caElemWf_mono_ctx hStepC.2.2.2.2.1 hwfX, hCertPre,
        fun rcC stC' arC' csC' candE' mC' hrcC hStepC' => ?_⟩
      have hStepCC' := CaStep.trans hStepC hStepC'
      dsimp only; refine ⟨fun h1C hwfC' hscC' _ hCertSq _ hmC' => ?_, fun h0C hmC' => ?_⟩
      · subst h1C; fbranch hbadC _hokC; · exact absurd hbadC (by decide)
        have hmC'Sl : (CaCtxFullAt L ctx stC' arC' csC' ⋆ CaFullSlot resPtr ⋆
            (CaFullAt stC' candP candE' ⋆ R ⋆ P')) mC' := by
          have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
            (by framecalc using hmC' : (CaUnaryPre L stC csC resPtr xPtr x R ⋆ _) mC')
          framecalc using s1
        have hCpPre : (CaCtxFullAt L ctx stC' arC' csC' ⋆
            CaUnaryPre L stC' csC' resPtr candP candE'
              (CaFullAt stC' candP candE' ⋆ R ⋆ P')) mC' :=
          caFullSlot_readable_to_unaryPre_ctx hmC'Sl
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := R ⋆ P') (by framecalc using hR)))
        refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
        refine Or.inl ⟨L, stC', arC', csC', candE', _, hStepCC'.1, hStepCC'.2.2.1, hwfC', hCpPre,
          fun rcCp arF mF hrcCp harF hExtF => ?_⟩
        have hStepF := CaStep.trans hStepCC' (CaStep.of_arena hStepCC'.1 harF hExtF)
        dsimp only; refine ⟨fun h1Cp hmF => ?_, fun h0Cp hmF => ?_⟩
        · subst h1Cp; wp_unfold
          refine hSucc stC' arF csC' candE' _ mF hStepF hwfC' (hscC' hscC) (fun z hz => ?_)
            (by framecalc using hmF)
          exact hCertSq z wC (caDen_mono_ctx hcsWf hStepC.2.2.2.2.1 hz) hDenC (hSqC z hz)
        · subst h0Cp; wp_unfold; exact hFail stC' arF csC' _ mF hStepF (by framecalc using hmF)
      · subst h0C; fbranch _hokC hbadC
        · wp_unfold
          have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
            (by framecalc using hmC' : (CaUnaryPre L stC csC resPtr xPtr x R ⋆ _) mC')
          exact hFail stC' arC' csC' _ mC' hStepCC' (by framecalc using s1)
        · exact absurd rfl hbadC)
    (fun Jcert hJcert => ?_)
  let RestM := BigRat.AtRat stM bP qb ⋆ CaUnaryPre L stM csM resPtr xPtr x R ⋆ PExtra
  have hBinPre : (CaCtxFullAt L ctx stM arM csM ⋆
      CaBinPre L stM csM candP uP vP uE vE
        (CaFullAt stM uP uE ⋆ CaFullAt stM vP vE ⋆ RestM)) mM :=
    caFullSlot_readable_to_binPre_ctx (by dsimp only [RestM]; framecalc using hmM)
      (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stM vP vE ⋆ RestM)
        (by framecalc using hR)))
      (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stM uP uE ⋆ RestM)
        (by framecalc using hR)))
  fbranch hEffNz hEffZ
  · refine wp_call_spec hCaSub ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM, arM, csM, uE, vE, _, hStep0M.1, hStep0M.2.2.1, hwfU, hwfV, hBinPre,
      fun rcS stS arS csS candE mS hrcS hStepS => ?_⟩
    dsimp only; refine ⟨fun h1S hwfR hscR hDenR _ hmS => ?_, fun h0S hmS => ?_⟩
    · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
      dsimp only [RestM] at hmS
      have s1 := sep_mono (P' := CaUnaryPre L stS csS resPtr xPtr x R)
        (fun _ h => caUnaryPre_mono hStepS.2.1 hStepS.2.2.2.2.1 h)
        (by framecalc using hmS : (CaUnaryPre L stM csM resPtr xPtr x R ⋆ _) mS)
      refine hJcert mS ⟨stS, arS, csS, candE, CComplex.cSub zu zv, _, CaStep.trans hStep0M hStepS,
        hwfR, hscR hscU hscV, hDenR zu zv hDenU hDenV trivial, fun z hz => ?_,
        by framecalc using s1⟩
      have h1 := hSq bNeg hBNeg z hz
      have hne : bNeg ^^^ genNeg ≠ 0#64 := hEffNz
      rwa [ite_eq_left_iff.mpr (fun h => absurd hne h)] at h1
    · subst h0S; fbranch _hokS hbadS
      · wp_unfold; dsimp only [RestM] at hmS
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
          (by framecalc using hmS : (CaUnaryPre L stM csM resPtr xPtr x R ⋆ _) mS)
        exact hFail stS arS csS _ mS (CaStep.trans hStep0M hStepS) (by framecalc using s1)
      · exact absurd rfl hbadS
  · refine wp_call_spec hCaAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM, arM, csM, uE, vE, _, hStep0M.1, hStep0M.2.2.1, hwfU, hwfV, hBinPre,
      fun rcA stA arA csA candE mA hrcA hStepA => ?_⟩
    dsimp only; refine ⟨fun h1A hwfR hscR hDenR _ hmA => ?_, fun h0A hmA => ?_⟩
    · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
      dsimp only [RestM] at hmA
      have s1 := sep_mono (P' := CaUnaryPre L stA csA resPtr xPtr x R)
        (fun _ h => caUnaryPre_mono hStepA.2.1 hStepA.2.2.2.2.1 h)
        (by framecalc using hmA : (CaUnaryPre L stM csM resPtr xPtr x R ⋆ _) mA)
      refine hJcert mA ⟨stA, arA, csA, candE, CComplex.cAdd zu zv, _, CaStep.trans hStep0M hStepA,
        hwfR, hscR hscU hscV, hDenR zu zv hDenU hDenV trivial, fun z hz => ?_,
        by framecalc using s1⟩
      have h1 := hSq bNeg hBNeg z hz
      have heq : ¬ bNeg ^^^ genNeg ≠ 0#64 := fun h => h hEffZ
      rwa [ite_eq_right_iff.mpr (fun h => absurd h heq)] at h1
    · subst h0A; fbranch _hokA hbadA
      · wp_unfold; dsimp only [RestM] at hmA
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
          (by framecalc using hmA : (CaUnaryPre L stM csM resPtr xPtr x R ⋆ _) mA)
        exact hFail stA arA csA _ mA (CaStep.trans hStep0M hStepA) (by framecalc using s1)
      · exact absurd rfl hbadA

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
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {ei : Nat} {ent : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    {qa qb qc : Rat} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L) (hwfX : CaElemWf cs x)
    (hGetE : cs.exts[ei]? = some ent) (hKind : ent.kind = .qqbar P zVal)
    (hCont : ent.enc.contains zVal)
    (hRoot : evalZPolyC [1, 0, 1] zVal = (0, 0))
    (hqcNN : 0 ≤ qc) (hNorm : qc * qc = qa * qa + qb * qb)
    (hDenX : ∀ z, caDen cs.toRef x = some z →
      z = CComplex.cAdd (CReal.ofRat qa, 0) (CComplex.cMul zVal (CReal.ofRat qb, 0)))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
            BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
            CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef x = some z → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (caSqrtDenestCase1Expr L.poolPtr L.arenaPtr ctx resPtr xPtr
      (L.extsPtr + BitVec.ofNat 64 (224 * ei)) aP bP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestCase1Expr]
  refine caSqrtDenest_alloc_neg_cand Γ hAlloc hStep0 hm0 hFail
    (fun negP candP arN2 mN2 harN2 hStepN2 hmN2Sl => ?_)
  dsimp only [jnzZero]
  refine wp_join_state (α := BitVec 64 × PoolState × (Mem 64 → Prop)) (proj := fun s => (s.1, ()))
    (fun ⟨genNeg, stG, PG⟩ mG =>
      CaPoolStep st0 stG ∧
      ((genNeg = 0#64 ∧ zVal = (0, 1)) ∨ (genNeg = 1#64 ∧ zVal = (0, -1))) ∧
      (CaCtxFullAt L ctx stG arN2 cs ⋆ CaFullSlot candP ⋆ BigRat.AtRat stG aP qa ⋆
       BigRat.AtRat stG bP qb ⋆ BigRat.AtRat stG cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
       BigRat.AtRat stG twoP 2 ⋆ CaUnaryPre L stG cs resPtr xPtr x R ⋆ PG ⋆ PExtra) mG)
    (fun _ ⟨genNeg, stG, PG⟩ mG ⟨hPSG, hGenSign, hmG⟩ => ?_)
    (fun Jg hJg => caSqrtDenest_gen_sign_wp (xPtr := xPtr) (x := x)
      (PExtra := CaFullSlot candP ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
        BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
        BigRat.AtRat st0 twoP 2 ⋆ PExtra)
      Γ true hArbPos hAcbNeg hStepN2 hGetE hKind hCont (by framecalc using hmN2Sl) hFail
      (fun gNeg stG P' mG hPSG hSign hmG => by
        have s4 := caSqrtDenest_bigRat_mono4 hPSG.2 (by framecalc using hmG :
          (BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆ BigRat.AtRat st0 cP qc ⋆
           BigRat.AtRat st0 twoP 2 ⋆ _) mG)
        refine hJg (gNeg, stG, P') mG ⟨hPSG, ?_, by framecalc using s4⟩
        have h01 := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
        rw [CReal.ofRat_zero, CReal.ofRat_one] at h01
        rcases caSqrtDenest_root_gauss hRoot with hzI | hzNI <;>
          rcases hSign with ⟨rfl, hPos⟩ | ⟨rfl, hNeg⟩
        · exact Or.inl ⟨rfl, hzI⟩
        · rw [hzI] at hNeg; exact absurd (CReal.le_antisymm h01.1 hNeg.1) h01.2
        · rw [hzNI] at hPos; have : (0 : CReal) ≤ -1 := hPos.1; exact absurd (by grind) h01.2
        · exact Or.inr ⟨rfl, hzNI⟩))
  simp only [Blocks.get]
  have hStepG := CaStep.trans hStepN2 (CaStep.of_pool hPSG harN2)
  refine caSqrtDenest_br_half Γ hBrAdd hBrSub hBrDiv hStepG
    (by framecalc using hmG) hFail (fun st4 m4 hPS04 hm4Ctx => ?_)
  have hStep04 := CaStep.trans hStepG (CaStep.of_pool hPS04 harN2)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc harN2 rfl 144#64 rfl (by decide)
    (by framecalc using hm4Ctx) (fun uP ar1 m5 har1 hExt1 hm5 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm5) (fun vP ar2 m6 har2 hExt2 hm6 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm6) (fun icP ar3 m7 har3 hExt3 hm7 => ?_)
  have hStep07 := CaStep.trans hStep04
    (CaStep.of_arena hStep04.1 har3
      (ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)))
  have hFailA : Q (0#64, ()) m7 := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using hm7 : (CaUnaryPre L st4 cs resPtr xPtr x R ⋆ _) m7)
    exact hFail st4 ar3 cs _ m7 hStep07 (by framecalc using s1)
  fbranch hu0 huNz; · exact hFailA
  fbranch hv0 hvNz; · exact hFailA
  fbranch hic0 hicNz; · exact hFailA
  simp only [show uP ≠ 0#64 from huNz, show vP ≠ 0#64 from hvNz,
    show icP ≠ 0#64 from hicNz, ↓reduceIte] at hm7
  let Tail1 := BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
    PG ⋆ PExtra
  have hm7Sl : (CaCtxFullAt L ctx st4 ar3 cs ⋆ CaFullSlot candP ⋆ CaFullSlot uP ⋆
      CaFullSlot vP ⋆ CaFullSlot icP ⋆ BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆
      BigRat.AtRat st4 hmP ((qc - qa) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
      CaUnaryPre L st4 cs resPtr xPtr x R ⋆ Tail1) m7 := by
    have s1 := sep_mono (P' := CaFullSlot uP) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm7 : (region uP 144 ⋆ _) m7)
    have s2 := sep_mono (P' := CaFullSlot vP) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s1 : (region vP 144 ⋆ _) m7)
    have s3 := sep_mono (P' := CaFullSlot icP) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s2 : (region icP 144 ⋆ _) m7)
    dsimp only [Tail1]; framecalc using s3
  have hPreU : (CaCtxFullAt L ctx st4 ar3 cs ⋆ CaFullSlot uP ⋆
      (fun mR => BigRatReads st4 mR hpP ((qc + qa) / 2) ∧
        (CaFullSlot candP ⋆ CaFullSlot vP ⋆ CaFullSlot icP ⋆
         BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ BigRat.AtRat st4 hmP ((qc - qa) / 2) ⋆
         BigRat.AtRat st4 bP qb ⋆ CaUnaryPre L st4 cs resPtr xPtr x R ⋆ Tail1) mR)) m7 := by
    obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm7Sl :
      ((CaCtxFullAt L ctx st4 ar3 cs ⋆ CaFullSlot uP) ⋆
       (CaFullSlot candP ⋆ CaFullSlot vP ⋆ CaFullSlot icP ⋆
        BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ BigRat.AtRat st4 hmP ((qc - qa) / 2) ⋆
        BigRat.AtRat st4 bP qb ⋆ CaUnaryPre L st4 cs resPtr xPtr x R ⋆ Tail1)) m7)
    exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
  refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st4, ar3, cs, (qc + qa) / 2, _, hStep07.1, har3, hPreU,
    fun rcU stU arU csU uE mU hrcU hStepU => ?_⟩
  dsimp only; refine ⟨fun h1U hwfU hscU hDenU hmU => ?_, fun h0U hmU => ?_⟩
  · subst h1U; fbranch hbadU _hokU; · exact absurd hbadU (by decide)
    have hStep0U := CaStep.trans hStep07 hStepU
    have hcsUWf : csU.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmU : (CaCtxFullAt L ctx stU arU csU ⋆ _) mU)).1
    have hmU' : (CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP ⋆
        (fun mR => BigRatReads stU mR hmP ((qc - qa) / 2) ∧
          (CaFullSlot candP ⋆ CaFullAt stU uP uE ⋆ CaFullSlot icP ⋆
           BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆ BigRat.AtRat stU bP qb ⋆
           CaUnaryPre L stU csU resPtr xPtr x R ⋆
           BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ Tail1) mR)) mU := by
      have s1 := sep_mono (P' := BigRat.AtRat stU hmP ((qc - qa) / 2))
        (fun _ h => BigRat.At.mono hStepU.2.1 h)
        (by framecalc using hmU : (BigRat.AtRat st4 hmP _ ⋆ _) mU)
      have s2 := sep_mono (P' := BigRat.AtRat stU bP qb)
        (fun _ h => BigRat.At.mono hStepU.2.1 h)
        (by framecalc using s1 : (BigRat.AtRat st4 bP qb ⋆ _) mU)
      have s3 := sep_mono (P' := CaUnaryPre L stU csU resPtr xPtr x R)
        (fun _ h => caUnaryPre_mono hStepU.2.1 hStepU.2.2.2.2.1 h)
        (by framecalc using s2 : (CaUnaryPre L st4 cs resPtr xPtr x R ⋆ _) mU)
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by dsimp only [Tail1]; framecalc using s3 :
        ((CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP) ⋆
         (CaFullSlot candP ⋆ CaFullAt stU uP uE ⋆ CaFullSlot icP ⋆
          BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆ BigRat.AtRat stU bP qb ⋆
          CaUnaryPre L stU csU resPtr xPtr x R ⋆
          BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ Tail1)) mU)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
    refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stU, arU, csU, (qc - qa) / 2, _, hStep0U.1, hStep0U.2.2.1, hmU',
      fun rcV stV arV csV vE mV hrcV hStepV => ?_⟩
    dsimp only; refine ⟨fun h1V hwfV hscV hDenV hmV => ?_, fun h0V hmV => ?_⟩
    · subst h1V; fbranch hbadV _hokV; · exact absurd hbadV (by decide)
      have hStep0V := CaStep.trans hStep0U hStepV
      have hcsVWf : csV.Wf L :=
        (caCtxFullAt_unpack (by framecalc using hmV : (CaCtxFullAt L ctx stV arV csV ⋆ _) mV)).1
      refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stV, arV, csV, _, hStep0V.1, hStep0V.2.2.1, by framecalc using hmV,
        fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
      dsimp only; refine ⟨fun h1I hwfI hscI hDenI hmI => ?_, fun h0I hmI => ?_⟩
      · subst h1I; fbranch hbadI _hokI; · exact absurd hbadI (by decide)
        have hStep0I := CaStep.trans hStep0V hStepI
        have hmI1 := sep_mono (P' := CaFullAt stI vP vE) (fun _ h => CaFullAt.mono hStepI.2.1 h)
          (by framecalc using hmI : (CaFullAt stV vP vE ⋆ _) mI)
        let RestI := CaFullSlot candP ⋆ CaFullAt stU uP uE ⋆ BigRat.AtRat stU bP qb ⋆
          CaUnaryPre L stU csU resPtr xPtr x R ⋆ BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆
          BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ Tail1
        have hMulPre : (CaCtxFullAt L ctx stI arI csI ⋆ CaBinPre L stI csI vP vP icP vE icE
            (CaFullAt stI icP icE ⋆ RestI)) mI := by
          obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ :=
            sep_iff.mp (by dsimp only [RestI, Tail1]; framecalc using hmI1 :
            (CaCtxFullAt L ctx stI arI csI ⋆
              (CaFullAt stI vP vE ⋆ CaFullAt stI icP icE ⋆ RestI)) mI)
          exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
            caFullAt_caReads_to_binPre_self (L := L) (st := stI) (cs := csI)
              (by framecalc using hO)
              (fun _ hR => caFullAt_to_caReads (R := RestI) (by framecalc using hR))⟩
        have hscVI : caFieldScale csI (caElemFieldIdx vE) = 1 := by
          rw [caFieldScale_elem_mono hcsVWf hStepI.2.2.2.2.1 hwfV]; exact hscV
        refine wp_call_spec hCaMul ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stI, arI, csI, vE, icE, _, hStep0I.1, hStep0I.2.2.1,
          caElemWf_mono_ctx hStepI.2.2.2.2.1 hwfV, hwfI, hMulPre,
          fun rcM stM arM csM viE mM hrcM hStepM => ?_⟩
        dsimp only; refine ⟨fun h1M hwfVI hscVI' hDenVI _ _ hmM => ?_, fun h0M hmM => ?_⟩
        · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
          dsimp only [RestI] at hmM
          have hStep0M := CaStep.trans hStep0I hStepM
          have hStepUM := CaStep.trans (CaStep.trans hStepV hStepI) hStepM
          have hmM' : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullSlot candP ⋆
              CaFullAt stM uP uE ⋆ CaFullAt stM vP viE ⋆ BigRat.AtRat stM bP qb ⋆
              CaUnaryPre L stM csM resPtr xPtr x R ⋆
              (CaFullAt stI icP icE ⋆ BigRat.AtRat stU hmP ((qc - qa) / 2) ⋆
               BigRat.AtRat st4 hpP ((qc + qa) / 2) ⋆ Tail1)) mM := by
            have s1 := sep_mono (P' := CaFullAt stM uP uE) (fun _ h => CaFullAt.mono hStepUM.2.1 h)
              (by framecalc using hmM : (CaFullAt stU uP uE ⋆ _) mM)
            have s2 := sep_mono (P' := BigRat.AtRat stM bP qb)
              (fun _ h => BigRat.At.mono hStepUM.2.1 h)
              (by framecalc using s1 : (BigRat.AtRat stU bP qb ⋆ _) mM)
            have s3 := sep_mono (P' := CaUnaryPre L stM csM resPtr xPtr x R)
              (fun _ h => caUnaryPre_mono hStepUM.2.1 hStepUM.2.2.2.2.1 h)
              (by framecalc using s2 : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) mM)
            dsimp only [Tail1]; framecalc using s3
          obtain ⟨hPNN, hMNN⟩ := caSqrtDenest_norm_nonneg hqcNN hNorm
          have hDenU' : caDen csM.toRef uE = some (cSqrt (CReal.ofRat ((qc + qa) / 2)), 0) := by
            rw [caDen_mono_ctx hcsUWf hStepUM.2.2.2.2.1 hDenU, caComplexSqrt_real_nonneg hPNN]
          have hDenVI' : caDen csM.toRef viE = some (0, cSqrt (CReal.ofRat ((qc - qa) / 2))) := by
            rw [hDenVI _ _ (caDen_mono_ctx hcsVWf hStepI.2.2.2.2.1 hDenV) hDenI,
              caComplexSqrt_real_nonneg hMNN]
            congr 1; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
          have hscUM : caFieldScale csM (caElemFieldIdx uE) = 1 := by
            rw [caFieldScale_elem_mono hcsUWf hStepUM.2.2.2.2.1 hwfU]; exact hscU
          refine caSqrtDenest_combine_cert_copy Γ hIsNeg hCaSub hCaAdd hCert hCopy
            hStep0M hcsWf hwfX (caElemWf_mono_ctx hStepUM.2.2.2.2.1 hwfU) hwfVI
            hscUM (hscVI' hscVI hscI) hDenU' hDenVI' (fun bNeg hBNeg z hz => ?_)
            hmM' hFail hSucc
          have hGen01 : genNeg = 0#64 ∨ genNeg = 1#64 :=
            hGenSign.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
          have hSq := caSqrtDenest_gauss_cand_sq hqcNN hNorm hGen01 hBNeg
          dsimp only at hSq ⊢; rw [hSq, hDenX z hz]
          rcases hGenSign with ⟨rfl, hzI⟩ | ⟨rfl, hzNI⟩
          · rw [hzI]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
            apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
          · rw [hzNI]; simp only [↓reduceIte, CReal.ofRat_neg]
            apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
        · subst h0M; fbranch _hokM hbadM
          · wp_unfold; dsimp only [RestI] at hmM
            have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ h => caUnaryPre_to_caFullSlot h)
              (by framecalc using hmM : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) mM)
            exact hFail stM arM csM _ mM (CaStep.trans hStep0I hStepM) (by framecalc using s1)
          · exact absurd rfl hbadM
      · subst h0I; fbranch _hokI hbadI
        · wp_unfold
          have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
            (fun _ h => caUnaryPre_to_caFullSlot h)
            (by framecalc using hmI : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) mI)
          exact hFail stI arI csI _ mI (CaStep.trans hStep0V hStepI) (by framecalc using s1)
        · exact absurd rfl hbadI
    · subst h0V; fbranch _hokV hbadV
      · wp_unfold
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
          (by framecalc using hmV : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) mV)
        exact hFail stV arV csV _ mV (CaStep.trans hStep0U hStepV) (by framecalc using s1)
      · exact absurd rfl hbadV
  · subst h0U; fbranch _hokU hbadU
    · wp_unfold
      have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
        (by framecalc using hmU : (CaUnaryPre L st4 cs resPtr xPtr x R ⋆ _) mU)
      exact hFail stU arU csU _ mU (CaStep.trans hStep07 hStepU) (by framecalc using s1)
    · exact absurd rfl hbadU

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
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr aP bP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {x : CaElemRef} {ei : Nat} {ent : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    {qa qb qc : Rat} {d : Int} {R PExtra : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L) (hwfX : CaElemWf cs x)
    (hGetE : cs.exts[ei]? = some ent) (hKind : ent.kind = .qqbar P zVal)
    (hCont : ent.enc.contains zVal)
    (hRoot : evalZPolyC [-d, 0, 1] zVal = (0, 0))
    (hdGe0 : 0 ≤ d) (hqaPos : 0 < qa) (hqcNN : 0 ≤ qc)
    (hNorm : qc * qc = qa * qa - (d : Rat) * (qb * qb))
    (hDenX : ∀ z, caDen cs.toRef x = some z →
      z = CComplex.cAdd (CReal.ofRat qa, 0) (CComplex.cMul zVal (CReal.ofRat qb, 0)))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
            BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st0 twoP 2 ⋆
            CaUnaryPre L st0 cs resPtr xPtr x R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef x = some z → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (caSqrtDenestCase2Expr L.poolPtr L.arenaPtr ctx resPtr xPtr
      (L.extsPtr + BitVec.ofNat 64 (224 * ei)) aP bP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestCase2Expr]
  refine caSqrtDenest_alloc_neg_cand Γ hAlloc hStep0 hm0 hFail
    (fun negP candP arN2 mN2 harN2 hStepN2 hmN2Sl => ?_)
  dsimp only [jnzZero]
  refine wp_join_state (α := BitVec 64 × PoolState × (Mem 64 → Prop)) (proj := fun s => (s.1, ()))
    (fun ⟨genNeg, stG, PG⟩ mG =>
      CaPoolStep st0 stG ∧ 0 < d ∧
      ((genNeg = 0#64 ∧ zVal = (cSqrt (CReal.ofRat (d : Rat)), 0)) ∨
       (genNeg = 1#64 ∧ zVal = (-cSqrt (CReal.ofRat (d : Rat)), 0))) ∧
      (CaCtxFullAt L ctx stG arN2 cs ⋆ CaFullSlot candP ⋆ BigRat.AtRat stG aP qa ⋆
       BigRat.AtRat stG bP qb ⋆ BigRat.AtRat stG cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
       BigRat.AtRat stG twoP 2 ⋆ CaUnaryPre L stG cs resPtr xPtr x R ⋆ PG ⋆ PExtra) mG)
    (fun _ ⟨genNeg, stG, PG⟩ mG ⟨hPSG, hdPos, hGenSign, hmG⟩ => ?_)
    (fun Jg hJg => caSqrtDenest_gen_sign_wp (xPtr := xPtr) (x := x)
      (PExtra := CaFullSlot candP ⋆ BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆
        BigRat.AtRat st0 cP qc ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆
        BigRat.AtRat st0 twoP 2 ⋆ PExtra)
      Γ false hArbPos hAcbNeg hStepN2 hGetE hKind hCont (by framecalc using hmN2Sl) hFail
      (fun gNeg stG P' mG hPSG hSign hmG => by
        have s4 := caSqrtDenest_bigRat_mono4 hPSG.2 (by framecalc using hmG :
          (BigRat.AtRat st0 aP qa ⋆ BigRat.AtRat st0 bP qb ⋆ BigRat.AtRat st0 cP qc ⋆
           BigRat.AtRat st0 twoP 2 ⋆ _) mG)
        have hz1Ne0 : zVal.1 ≠ 0 := by
          rcases hSign with ⟨_, hPos⟩ | ⟨_, hNeg⟩
          · exact hPos.2.symm
          · exact hNeg.2
        have hdPos : 0 < d := by
          by_cases hd0 : d = 0
          · exfalso; subst hd0
            have hsq0 : cSqrt (CReal.ofRat ((0 : Int) : Rat)) = 0 := by
              rw [Rat.intCast_zero, CReal.ofRat_zero]
              exact CReal.eq_of_sq_eq (cSqrt_nonneg _) (CReal.le_refl 0)
                (by rw [cSqrt_mul_self (CReal.le_refl 0), CReal.zero_mul])
            rcases caSqrtDenest_root_quad hdGe0 hRoot with hzP | hzM
            · rw [hzP, hsq0] at hz1Ne0; exact hz1Ne0 rfl
            · rw [hzM, hsq0] at hz1Ne0; exact hz1Ne0 (by dsimp only; grind)
          · omega
        refine hJg (gNeg, stG, P') mG ⟨hPSG, hdPos, ?_, by framecalc using s4⟩
        have hsdNN := cSqrt_nonneg (CReal.ofRat (d : Rat))
        rcases caSqrtDenest_root_quad hdGe0 hRoot with hzP | hzM <;>
          rcases hSign with ⟨rfl, hPos⟩ | ⟨rfl, hNeg⟩
        · exact Or.inl ⟨rfl, hzP⟩
        · rw [hzP] at hNeg; exfalso; exact hNeg.2 (CReal.le_antisymm hNeg.1 hsdNN)
        · rw [hzM] at hPos; exfalso; exact hPos.2 (by
            have : -cSqrt (CReal.ofRat (d : Rat)) ≤ 0 := by grind
            exact CReal.le_antisymm hPos.1 this)
        · exact Or.inr ⟨rfl, hzM⟩))
  simp only [Blocks.get]
  have hStepG := CaStep.trans hStepN2 (CaStep.of_pool hPSG harN2)
  refine caSqrtDenest_br_half Γ hBrAdd hBrSub hBrDiv hStepG
    (by framecalc using hmG) hFail (fun st4 m4 hPS04 hm4Ctx => ?_)
  have hStep04 := CaStep.trans hStepG (CaStep.of_pool hPS04 harN2)
  obtain ⟨hmNumH, hldHMN, hDenHMN⟩ :=
    bigRatAtRat_load_num (by framecalc using hm4Ctx : (BigRat.AtRat st4 hmP _ ⋆ _) m4)
  obtain ⟨Fp4, hSpP4, _, _⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm4Ctx : (CaCtxFullAt L ctx st4 arN2 cs ⋆ _) m4)
  wp_unfold; refine ⟨hmNumH, hldHMN, ?_⟩
  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, ((qa - qc) / 2).num, _, hPS04.1, hDenHMN, by framecalc using hSpP4, ?_⟩
  dsimp only; wp_unfold
  fbranch hNegHM hNNHM
  · have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using hm4Ctx : (CaUnaryPre L st4 cs resPtr xPtr x R ⋆ _) m4)
    exact hFail st4 arN2 cs _ m4 hStep04 (by framecalc using s1)
  have hHMNN : 0 ≤ (qa - qc) / 2 := by
    by_cases hlt : ((qa - qc) / 2) < 0
    · have hn := rat_lt_zero_iff_num.mp hlt
      simp only [hn, ↓reduceIte] at hNNHM; exact absurd hNNHM (by decide)
    · grind
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc harN2 rfl 144#64 rfl (by decide)
    (by framecalc using hm4Ctx) (fun uP ar1 m5 har1 hExt1 hm5 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm5) (fun vP ar2 m6 har2 hExt2 hm6 => ?_)
  have hStep06 := CaStep.trans hStep04
    (CaStep.of_arena hStep04.1 har2 (ArenaState.Extends.trans hExt1 hExt2))
  have hFailA : Q (0#64, ()) m6 := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using hm6 : (CaUnaryPre L st4 cs resPtr xPtr x R ⋆ _) m6)
    exact hFail st4 ar2 cs _ m6 hStep06 (by framecalc using s1)
  fbranch hu0 huNz; · exact hFailA
  fbranch hv0 hvNz; · exact hFailA
  simp only [show uP ≠ 0#64 from huNz, show vP ≠ 0#64 from hvNz, ↓reduceIte] at hm6
  let Tail2 := BigRat.AtRat st4 aP qa ⋆ BigRat.AtRat st4 cP qc ⋆ BigRat.AtRat st4 twoP 2 ⋆
    PG ⋆ PExtra
  have hm6Sl : (CaCtxFullAt L ctx st4 ar2 cs ⋆ CaFullSlot candP ⋆ CaFullSlot uP ⋆
      CaFullSlot vP ⋆ BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆
      BigRat.AtRat st4 hmP ((qa - qc) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
      CaUnaryPre L st4 cs resPtr xPtr x R ⋆ Tail2) m6 := by
    have s1 := sep_mono (P' := CaFullSlot uP) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm6 : (region uP 144 ⋆ _) m6)
    have s2 := sep_mono (P' := CaFullSlot vP) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s1 : (region vP 144 ⋆ _) m6)
    dsimp only [Tail2]; framecalc using s2
  have hPreU : (CaCtxFullAt L ctx st4 ar2 cs ⋆ CaFullSlot uP ⋆
      (fun mR => BigRatReads st4 mR hpP ((qa + qc) / 2) ∧
        (CaFullSlot candP ⋆ CaFullSlot vP ⋆ BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆
         BigRat.AtRat st4 hmP ((qa - qc) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
         CaUnaryPre L st4 cs resPtr xPtr x R ⋆ Tail2) mR)) m6 := by
    obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm6Sl :
      ((CaCtxFullAt L ctx st4 ar2 cs ⋆ CaFullSlot uP) ⋆
       (CaFullSlot candP ⋆ CaFullSlot vP ⋆ BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆
        BigRat.AtRat st4 hmP ((qa - qc) / 2) ⋆ BigRat.AtRat st4 bP qb ⋆
        CaUnaryPre L st4 cs resPtr xPtr x R ⋆ Tail2)) m6)
    exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
  refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st4, ar2, cs, (qa + qc) / 2, _, hStep06.1, har2, hPreU,
    fun rcU stU arU csU uE mU hrcU hStepU => ?_⟩
  dsimp only; refine ⟨fun h1U hwfU hscU hDenU hmU => ?_, fun h0U hmU => ?_⟩
  · subst h1U; fbranch hbadU _hokU; · exact absurd hbadU (by decide)
    have hStep0U := CaStep.trans hStep06 hStepU
    have hcsUWf : csU.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmU : (CaCtxFullAt L ctx stU arU csU ⋆ _) mU)).1
    have hmU' : (CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP ⋆
        (fun mR => BigRatReads stU mR hmP ((qa - qc) / 2) ∧
          (CaFullSlot candP ⋆ CaFullAt stU uP uE ⋆ BigRat.AtRat stU hmP ((qa - qc) / 2) ⋆
           BigRat.AtRat stU bP qb ⋆ CaUnaryPre L stU csU resPtr xPtr x R ⋆
           BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆ Tail2) mR)) mU := by
      have s1 := sep_mono (P' := BigRat.AtRat stU hmP ((qa - qc) / 2))
        (fun _ h => BigRat.At.mono hStepU.2.1 h)
        (by framecalc using hmU : (BigRat.AtRat st4 hmP _ ⋆ _) mU)
      have s2 := sep_mono (P' := BigRat.AtRat stU bP qb)
        (fun _ h => BigRat.At.mono hStepU.2.1 h)
        (by framecalc using s1 : (BigRat.AtRat st4 bP qb ⋆ _) mU)
      have s3 := sep_mono (P' := CaUnaryPre L stU csU resPtr xPtr x R)
        (fun _ h => caUnaryPre_mono hStepU.2.1 hStepU.2.2.2.2.1 h)
        (by framecalc using s2 : (CaUnaryPre L st4 cs resPtr xPtr x R ⋆ _) mU)
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by dsimp only [Tail2]; framecalc using s3 :
        ((CaCtxFullAt L ctx stU arU csU ⋆ CaFullSlot vP) ⋆
         (CaFullSlot candP ⋆ CaFullAt stU uP uE ⋆ BigRat.AtRat stU hmP ((qa - qc) / 2) ⋆
          BigRat.AtRat stU bP qb ⋆ CaUnaryPre L stU csU resPtr xPtr x R ⋆
          BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆ Tail2)) mU)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
    refine wp_call_spec hSqrtRat ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stU, arU, csU, (qa - qc) / 2, _, hStep0U.1, hStep0U.2.2.1, hmU',
      fun rcV stV arV csV vE mV hrcV hStepV => ?_⟩
    dsimp only; refine ⟨fun h1V hwfV hscV hDenV hmV => ?_, fun h0V hmV => ?_⟩
    · subst h1V; fbranch hbadV _hokV; · exact absurd hbadV (by decide)
      have hStep0V := CaStep.trans hStep0U hStepV
      have hmV' : (CaCtxFullAt L ctx stV arV csV ⋆ CaFullSlot candP ⋆ CaFullAt stV uP uE ⋆
          CaFullAt stV vP vE ⋆ BigRat.AtRat stV bP qb ⋆
          CaUnaryPre L stV csV resPtr xPtr x R ⋆
          (BigRat.AtRat stU hmP ((qa - qc) / 2) ⋆
           BigRat.AtRat st4 hpP ((qa + qc) / 2) ⋆ Tail2)) mV := by
        have s1 := sep_mono (P' := CaFullAt stV uP uE) (fun _ h => CaFullAt.mono hStepV.2.1 h)
          (by framecalc using hmV : (CaFullAt stU uP uE ⋆ _) mV)
        have s2 := sep_mono (P' := BigRat.AtRat stV bP qb) (fun _ h => BigRat.At.mono hStepV.2.1 h)
          (by framecalc using s1 : (BigRat.AtRat stU bP qb ⋆ _) mV)
        have s3 := sep_mono (P' := CaUnaryPre L stV csV resPtr xPtr x R)
          (fun _ h => caUnaryPre_mono hStepV.2.1 hStepV.2.2.2.2.1 h)
          (by framecalc using s2 : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) mV)
        dsimp only [Tail2]; framecalc using s3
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
      refine caSqrtDenest_combine_cert_copy Γ hIsNeg hCaSub hCaAdd hCert hCopy
        hStep0V hcsWf hwfX (caElemWf_mono_ctx hStepV.2.2.2.2.1 hwfU) hwfV
        hscUV hscV hDenU' hDenV' (fun bNeg hBNeg z hz => ?_) hmV' hFail hSucc
      have hGen01 : genNeg = 0#64 ∨ genNeg = 1#64 :=
        hGenSign.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hSq := caSqrtDenest_quad_cand_sq hdPos hqaPos hqcNN hHMNN hNorm hGen01 hBNeg
      dsimp only at hSq ⊢; rw [hSq, hDenX z hz]
      rcases hGenSign with ⟨rfl, hzP⟩ | ⟨rfl, hzM⟩
      · rw [hzP]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
        apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
      · rw [hzM]; simp only [↓reduceIte, CReal.ofRat_neg]
        apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
    · subst h0V; fbranch _hokV hbadV
      · wp_unfold
        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
          (by framecalc using hmV : (CaUnaryPre L stU csU resPtr xPtr x R ⋆ _) mV)
        exact hFail stV arV csV _ mV (CaStep.trans hStep0U hStepV) (by framecalc using s1)
      · exact absurd rfl hbadV
  · subst h0U; fbranch _hokU hbadU
    · wp_unfold
      have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
        (by framecalc using hmU : (CaUnaryPre L st4 cs resPtr xPtr x R ⋆ _) mU)
      exact hFail stU arU csU _ mU (CaStep.trans hStep06 hStepU) (by framecalc using s1)
    · exact absurd rfl hbadU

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
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr dBi aP bP dRP a2P b2P db2P normP cP hpP hmP twoP : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs : CaCtxState}
    {fi ei : Nat} {poly : FmpqPoly} {ent : CaExtEntry} {P : FmpzPoly} {zVal : CComplex}
    {qa qb : Rat} {d : Int} {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    (hStep0 : CaStep st st0 ar ar0 cs cs) (hcsWf : cs.Wf L)
    (hwfX : CaElemWf cs (.nf fi poly)) (hDenD : BigInt.Denotes st0 dBi d)
    (hGetE : cs.exts[ei]? = some ent) (hKind : ent.kind = .qqbar P zVal)
    (hCont : ent.enc.contains zVal)
    (hRoot : evalZPolyC [-d, 0, 1] zVal = (0, 0))
    (hDenX : ∀ z, caDen cs.toRef (.nf fi poly) = some z →
      z = CComplex.cAdd (CReal.ofRat qa, 0) (CComplex.cMul zVal (CReal.ofRat qb, 0)))
    (hLoadX : ∀ {st' : PoolState} {m' : Mem 64} {F' : Mem 64 → Prop},
      st0.Extends st' →
        (CaCtxFullAt L ctx st' ar0 cs ⋆ CaUnaryPre L st' cs resPtr xPtr (.nf fi poly) R ⋆ F') m' →
      ∃ (cPtr denH h0 h1 : BitVec 64) (c0 c1 den : Int), 0 < den ∧
        qa = (c0 : Rat) / (den : Rat) ∧ qb = (c1 : Rat) / (den : Rat) ∧
        loadVal m' i64 (xPtr + 32#64) = some cPtr ∧ loadVal m' i64 (xPtr + 40#64) = some denH ∧
        loadVal m' i64 cPtr = some h0 ∧ loadVal m' i64 (cPtr + 8#64) = some h1 ∧
        BigInt.Denotes st' denH den ∧ BigInt.Denotes st' h0 c0 ∧ BigInt.Denotes st' h1 c1)
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ BigRat.Slot aP ⋆ BigRat.Slot bP ⋆ BigRat.Slot dRP ⋆
            BigRat.Slot a2P ⋆ BigRat.Slot b2P ⋆ BigRat.Slot db2P ⋆ BigRat.Slot normP ⋆
            BigRat.Slot cP ⋆ BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.Slot twoP ⋆
            CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ PExtra) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef (.nf fi poly) = some z →
        caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (caSqrtDenestBrComputeExpr L.poolPtr L.arenaPtr ctx resPtr xPtr
        (L.extsPtr + BitVec.ofNat 64 (224 * ei)) dBi aP bP dRP a2P b2P db2P
        normP cP hpP hmP twoP) m0 := by
  dsimp only [caSqrtDenestBrComputeExpr, jnzZero]
  wp_unfold
  obtain
    ⟨cPtr0, denH0, h0, _, c0, _, den0, hden0Pos, hqaEq, _, hldC0, hldD0, hldH0, _, hDenD0, hDenH0,
      _⟩ :=
    hLoadX (PoolState.Extends.refl st0)
      (by framecalc using hm0 :
        (CaCtxFullAt L ctx st0 ar0 cs ⋆ CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ _) m0)
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ :=
    caCtxFullAt_split_pool (by framecalc using hm0 : (CaCtxFullAt L ctx st0 ar0 cs ⋆ _) m0)
  have hFailP : ∀ (st' : PoolState) (P : Mem 64 → Prop) (m' : Mem 64), CaPoolStep st0 st' →
      (BiPool.At L.poolPtr st' ⋆ Fp st0 ⋆ P ⋆ CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R) m' →
      Q (0#64, ()) m' := fun st' P m' hPS' hm' => by
    have s1 := sep_mono (P' := Fp st') (fun _ h => hMoP st0 st' _ hPS'.2 h)
      (by framecalc using hm' : (Fp st0 ⋆ _) m')
    have s2 := hReP st' _ m' (by framecalc using s1)
    have s3 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using s2 : (CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ _) m')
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
      exact sep_mono (P' := CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R)
        (fun _ h => caUnaryPre_mono hExt1 (CaCtxState.Extends.refl cs) h)
        (by framecalc using s2 : (CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ _) m1)
    obtain
      ⟨cPtr1, denH1, _, h1, _, c1, den1, hden1Pos, _, hqbEq, hldC1, hldD1, _, hldH1, hDenD1, _,
        hDenH1⟩ :=
      hLoadX hExt1 (by framecalc using hm1S3 :
        (CaCtxFullAt L ctx st1 ar0 cs ⋆ CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R ⋆ _) m1)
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
            BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ Fp st0 ⋆
            CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ PExtra) ms2 := by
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
            refine ⟨st5, (d : Rat), qb * qb, _, hPS5.1, trivial,
              caBrBin_disj_pre (by framecalc using hm5'), fun rc6 st6 m6 hrc6 hPS6 => ?_⟩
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
                       CaUnaryPre L st7 cs resPtr xPtr (.nf fi poly) R ⋆ PExtra) mR)) m7 := by
                  have hE57 :=
                    PoolState.Extends.trans hPS5.2 (PoolState.Extends.trans hPS6.2 hPS7.2)
                  have hE47 := PoolState.Extends.trans hPS4.2 hE57
                  have s1 := sep_mono (P' := Fp st7) (fun _ h => hMoP st0 st7 _ hPS07.2 h)
                    (by framecalc using hm7 : (Fp st0 ⋆ _) m7)
                  have s2 := hReP st7 _ m7 (by framecalc using s1)
                  have s3 := sep_mono (P' := BigRat.AtRat st7 aP qa)
                    (fun _ h => BigRat.At.mono hE47 h)
                    (by framecalc using s2 : (BigRat.AtRat st3 aP qa ⋆ _) m7)
                  have s4 := sep_mono (P' := BigRat.AtRat st7 bP qb)
                    (fun _ h => BigRat.At.mono hE57 h)
                    (by framecalc using s3 : (BigRat.AtRat st4 bP qb ⋆ _) m7)
                  have s5 := sep_mono (P' := BigRat.AtRat st7 twoP 2)
                    (fun _ h => BigRat.At.mono hE47 h)
                    (by framecalc using s4 : (BigRat.AtRat st3 twoP 2 ⋆ _) m7)
                  have s6 := sep_mono (P' := CaUnaryPre L st7 cs resPtr xPtr (.nf fi poly) R)
                    (fun _ h => caUnaryPre_mono hPS07.2 (CaCtxState.Extends.refl cs) h)
                    (by framecalc using s5 :
                      (CaUnaryPre L st0 cs resPtr xPtr (.nf fi poly) R ⋆ _) m7)
                  obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using s6 :
                    ((CaCtxFullAt L ctx st7 ar0 cs ⋆ BigRat.Slot cP) ⋆
                     (BigRat.AtRat st7 normP (qa * qa - (d : Rat) * (qb * qb)) ⋆
                      BigRat.AtRat st7 aP qa ⋆ BigRat.AtRat st7 bP qb ⋆ BigRat.AtRat st7 twoP 2 ⋆
                      BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.AtRat st5 dRP (d : Rat) ⋆
                      BigRat.AtRat st6 a2P (qa * qa) ⋆ BigRat.AtRat st5 b2P (qb * qb) ⋆
                      BigRat.AtRat st6 db2P ((d : Rat) * (qb * qb)) ⋆
                      CaUnaryPre L st7 cs resPtr xPtr (.nf fi poly) R ⋆ PExtra)) m7)
                  exact sep_iff.mpr
                    ⟨mL, mO, hu, hd, hL, ⟨bigRatAtRat_to_reads (by framecalc using hO), hO⟩⟩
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
                      BigRat.Slot hmP ⋆ BigRat.AtRat st8 twoP 2 ⋆
                      CaUnaryPre L st8 cs resPtr xPtr (.nf fi poly) R ⋆
                      (BigRat.AtRat st7 normP (qa * qa - (d : Rat) * (qb * qb)) ⋆
                       BigRat.AtRat st5 dRP (d : Rat) ⋆ BigRat.AtRat st6 a2P (qa * qa) ⋆
                       BigRat.AtRat st5 b2P (qb * qb) ⋆
                       BigRat.AtRat st6 db2P ((d : Rat) * (qb * qb)) ⋆ PExtra)) m8 := by
                    have s1 :=
                      sep_mono (P' := BigRat.AtRat st8 aP qa) (fun _ h => BigRat.At.mono hPS8.2 h)
                      (by framecalc using hm8 : (BigRat.AtRat st7 aP qa ⋆ _) m8)
                    have s2 :=
                      sep_mono (P' := BigRat.AtRat st8 bP qb) (fun _ h => BigRat.At.mono hPS8.2 h)
                      (by framecalc using s1 : (BigRat.AtRat st7 bP qb ⋆ _) m8)
                    have s3 :=
                      sep_mono (P' := BigRat.AtRat st8 twoP 2) (fun _ h => BigRat.At.mono hPS8.2 h)
                      (by framecalc using s2 : (BigRat.AtRat st7 twoP 2 ⋆ _) m8)
                    have s4 := sep_mono (P' := CaUnaryPre L st8 cs resPtr xPtr (.nf fi poly) R)
                      (fun _ h => caUnaryPre_mono hPS8.2 (CaCtxState.Extends.refl cs) h)
                      (by framecalc using s3 :
                        (CaUnaryPre L st7 cs resPtr xPtr (.nf fi poly) R ⋆ _) m8)
                    framecalc using s4
                  have hFail8 : Q (0#64, ()) m8 := by
                    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                      (fun _ h => caUnaryPre_to_caFullSlot h)
                      (by framecalc using hm8' :
                        (CaUnaryPre L st8 cs resPtr xPtr (.nf fi poly) R ⋆ _) m8)
                    exact hFail st8 ar0 cs _ m8 hStep08 (by framecalc using s1)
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
                    have hRoot1 : evalZPolyC [1, 0, 1] zVal = (0, 0) := by
                      rwa [hdEqM1, show -(-1 : Int) = 1 by decide] at hRoot
                    exact caSqrtDenest_case1 Γ hAlloc hBrAdd hBrSub hBrDiv hSqrtRat hI hCaMul
                      hIsNeg hCaSub hCaAdd hCert hArbPos hAcbNeg hCopy hStep08 hcsWf hwfX
                      hGetE hKind hCont hRoot1 hqcNN hNorm1 hDenX hm8' hFail hSucc
                  · refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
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
                            hCaSub hCaAdd hCert hArbPos hAcbNeg hCopy hStep08 hcsWf hwfX
                            hGetE hKind hCont hRoot hdGe0 hqaPos hqcNN hqcSq hDenX hm8' hFail hSucc
                        · exact hFail8
                      · exact hFail8
                    · exact hFail8
                · subst h08; fbranch _hok8 hbad8
                  · wp_unfold
                    have hPS08 : CaPoolStep st0 st8 :=
                      ⟨hPS8.1, PoolState.Extends.trans hPS07.2 hPS8.2⟩
                    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                      (fun _ h => caUnaryPre_to_caFullSlot h)
                      (by framecalc using hm8 :
                        (CaUnaryPre L st7 cs resPtr xPtr (.nf fi poly) R ⋆ _) m8)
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
    (hCert : Γ.Has "ca_certify_sqrt_sign" caCertifySqrtSignFullSpec)
    (hArbPos : Γ.Has "arb_is_positive" CaDeps.arbIsPositiveSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegExactSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec) :
    ∀ xs m Q X, caSqrtDenestNfFullSpec xs m Q X →
      Func.wp Γ ca_sqrt_denest_nf.body xs m Q X := by
  rintro ⟨ctx, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hwfX, _, hNotSp, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' cs' P m' hSt' hm' => by
    obtain ⟨arF, harF, hExtF, hmF⟩ :=
      caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
    exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
      (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (∀ z, caDen cs.toRef x = some z → caDen cs'.toRef xr = some (caComplexSqrt z)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfR hscR hDenR
        (by framecalc using hmF)
  dsimp only [Func.wp, ca_sqrt_denest_nf, ca_sqrt_denest_nf_body]
  wp_unfold
  have hRdX0 : CaReads st m xPtr x := by
    obtain ⟨mL, mO, rfl, hdO, hL, hO⟩ := sep_iff.mp (by framecalc using hm :
      (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m)
    exact caReadable_to_caReads_full (sep_iff.mpr ⟨mL, mO, rfl, hdO, hL,
      ⟨caUnaryPre_to_readable hO, hO⟩⟩)
  have hStepRefl : CaStep st st ar ar cs cs :=
    ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar,
     CaCtxState.Extends.refl cs, id, id⟩
  have hRet0 : Q (0#64, ()) m := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
      (by framecalc using hm : (CaUnaryPre L st cs resPtr xPtr x R ⋆ _) m)
    exact hFail st ar cs emp m hStepRefl (by framecalc using s1)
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
    refine
      ⟨pcPtr, hldPC, ph0, by
          simpa only [show (0 : BitVec 64) * 8 = 0#64 by decide, BitVec.add_zero] using hldP0, ?_⟩
    refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
    refine
      ⟨st, p0, _, hst, hDenP0, by
          framecalc using hSpP0, fun dBi st1 m1 hst1 hExt1 hNegRes hm1 => ?_⟩
    dsimp only; wp_unfold
    have hPS1 : CaPoolStep st st1 := ⟨hst1, hExt1⟩
    have hm1Ctx : (CaCtxFullAt L ctx st1 ar cs ⋆
        CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R) m1 := by
      have s1 := sep_mono (P' := Fp0 st1) (fun _ h => hMoP0 st st1 _ hExt1 h)
        (by framecalc using hm1 : (Fp0 st ⋆ _) m1)
      have s2 := hReP0 st1 _ m1 (by framecalc using s1)
      have s3 := sep_mono (P' := CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R)
        (fun _ h => caUnaryPre_mono hExt1 (CaCtxState.Extends.refl cs) h)
        (by framecalc using s2 : (CaUnaryPre L st cs resPtr xPtr (.nf fi poly) R ⋆ _) m1)
      framecalc using s3
    fbranch hdb0 hdbNz
    · have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
        (by framecalc using hm1Ctx : (CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R ⋆ _) m1)
      exact hFail st1 ar cs emp m1 (CaStep.of_pool hPS1 har) (by framecalc using s1)
    rcases hNegRes with h0 | hDenD
    · exact absurd h0 hdbNz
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
    have hFailA : Q (0#64, ()) mA11 := by
      have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caUnaryPre_to_caFullSlot h)
        (by framecalc using hmA11 : (CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R ⋆ _) mA11)
      exact hFail st1 ar11 cs _ mA11 hStep11 (by framecalc using s1)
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
        BigRat.Slot hpP ⋆ BigRat.Slot hmP ⋆ BigRat.Slot twoP ⋆
        CaUnaryPre L st1 cs resPtr xPtr (.nf fi poly) R ⋆ emp) mA11 := by
      have r16 : ∀ {p : BitVec 64} {F : Mem 64 → Prop},
          (region p 16 ⋆ F) mA11 → (BigRat.Slot p ⋆ F) mA11 :=
        fun h => sep_mono (fun _ => region16_to_bigRatSlot) h
      have s1 := r16 (by framecalc using hmA11 : (region aP 16 ⋆ _) mA11)
      have s2 := r16 (by framecalc using s1 : (region bP 16 ⋆ _) mA11)
      have s3 := r16 (by framecalc using s2 : (region dRP 16 ⋆ _) mA11)
      have s4 := r16 (by framecalc using s3 : (region a2P 16 ⋆ _) mA11)
      have s5 := r16 (by framecalc using s4 : (region b2P 16 ⋆ _) mA11)
      have s6 := r16 (by framecalc using s5 : (region db2P 16 ⋆ _) mA11)
      have s7 := r16 (by framecalc using s6 : (region normP 16 ⋆ _) mA11)
      have s8 := r16 (by framecalc using s7 : (region cP 16 ⋆ _) mA11)
      have s9 := r16 (by framecalc using s8 : (region hpP 16 ⋆ _) mA11)
      have s10 := r16 (by framecalc using s9 : (region hmP 16 ⋆ _) mA11)
      have s11 := r16 (by framecalc using s10 : (region twoP 16 ⋆ _) mA11)
      framecalc using s11
    have heWf := hcsWf.2.2.2.2.2.1 extIdx hExtLt
    rw [hEEq] at heWf
    have hContE : ent.enc.contains zVal := by
      have h1 := heWf.2.1; rw [hKindE] at h1; exact h1
    have hRootE : evalZPolyC [-(-p0), 0, 1] zVal = (0, 0) := by
      have h1 := heWf.1; rw [hKindE] at h1
      simpa [show -(-p0) = p0 by omega] using h1.2
    have hDenX : ∀ z, caDen cs.toRef (.nf fi poly) = some z →
        z = CComplex.cAdd (CReal.ofRat qa, 0) (CComplex.cMul zVal (CReal.ofRat qb, 0)) := by
      intro z hz
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some,
        CaFieldEntry.toRef, CaFieldRef.env, hGetE, hKindE, hPolyDef, evalQPolyC, CaExtKind.denote,
        List.getElem?_cons_zero] at hz
      have hzEq := Option.some.inj hz
      rw [← hzEq]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
    have hLoadX : ∀ {st' : PoolState} {m' : Mem 64} {F' : Mem 64 → Prop},
        st1.Extends st' →
          (CaCtxFullAt L ctx st' ar11 cs ⋆
            CaUnaryPre L st' cs resPtr xPtr (.nf fi poly) R ⋆ F') m' →
        ∃ (cPtr denH h0 h1 : BitVec 64) (c0' c1' den' : Int), 0 < den' ∧
          qa = (c0' : Rat) / (den' : Rat) ∧ qb = (c1' : Rat) / (den' : Rat) ∧
          loadVal m' i64 (xPtr + 32#64) = some cPtr ∧ loadVal m' i64 (xPtr + 40#64) = some denH ∧
          loadVal m' i64 cPtr = some h0 ∧ loadVal m' i64 (cPtr + 8#64) = some h1 ∧
          BigInt.Denotes st' denH den' ∧ BigInt.Denotes st' h0 c0' ∧ BigInt.Denotes st' h1 c1' := by
      intro st' m' F' _ hm'
      have hRd' : CaReads st' m' xPtr (.nf fi poly) := by
        obtain ⟨mL, mO, rfl, hdO, hL, _⟩ := sep_iff.mp (by framecalc using hm' :
          ((CaCtxFullAt L ctx st' ar11 cs ⋆
            CaUnaryPre L st' cs resPtr xPtr (.nf fi poly) R) ⋆ _) m')
        obtain ⟨mC, mU, rfl, hdCU, hC, hU⟩ := sep_iff.mp hL
        exact CaReads.mono_mem (memSub_union_left hdO)
          (caReadable_to_caReads_full (sep_iff.mpr ⟨mC, mU, rfl, hdCU, hC,
            ⟨caUnaryPre_to_readable hU, hU⟩⟩))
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
      hBrDiv hBrSqrt hSqrtRat hI hCaMul hCaSub hCaAdd hCert hArbPos hAcbNeg hCopy hStep11 hcsWf
      ⟨hfiLt, ⟨extIdx, nfMod, hGetF⟩, hNormPoly⟩ hDenD hGetE hKindE hContE hRootE hDenX hLoadX
      hm11Sl hFail hSucc

#assert_std3 ca_sqrt_denest_nf_wp

end

end LeanQbe.T.Examples.Flint.Proofs
