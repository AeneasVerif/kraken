/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.OpsLemmas

/-!
# Relocation Value-Relation Algebra & `Kraken.Mem 64` Byte Helpers (`RelocValLemmas`)

Proves foundational `Kraken.Mem 64` load/store byte-equivalence lemmas and `ValRel` subtyping
(`ValRel.le_sound`) and join (`ValRel.join_sound`) lemmas used across `RelocMemLemmas`,
`RelocOpLemmas`, and `RelocLockstep`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std
open Std.ExtHashMap
open scoped LeanQbe.T.DetGrind LeanQbe.T.BvHom

@[expose] public section

/-- True iff `RKind` is transitive across intermediate placements `V_mid`
(every kind except the intra-procedural Ext-1 arithmetic intermediate `optPtrOff`). -/
def RKind.isTransitive : RKind → Bool
  | .optPtrOff _ => false
  | _ => true

/-- True iff every declared `FieldRange` in every struct of `cfg` lies strictly in scalar slots. -/
def RelocCfg.fieldRangesScalar (cfg : RelocCfg) : Bool :=
  cfg.regions.all fun rs =>
    match rs.struct? with
    | none => true
    | some sd => sd.fieldRanges.all fun fr => sd.checkScalarSpan fr.off fr.off fr.width

end

public section

/-! ## 1. BitVec, Divisibility, and `Kraken.Mem 64` Helpers -/

theorem bv64_shift_add (b1 b2 off : BitVec 64) :
    b1 + off + (b2 - b1) = b2 + off := by
  bv_omega

theorem bv64_add_delta_sub_delta (x d : BitVec 64) : (x + d) - d = x := by
  bv_omega

private theorem dvd_step_lift {x lo₁ lo₂ s₁ s₂ : Nat}
    (hlo : lo₂ ≤ lo₁) (hx : lo₁ ≤ x) (h1 : s₁ ∣ (x - lo₁))
    (hs : s₂ > 0 ∧ s₁ % s₂ = 0 ∧ (lo₁ - lo₂) % s₂ = 0) :
    s₂ ∣ (x - lo₂) := by
  have hd1 : s₂ ∣ s₁ := Nat.dvd_of_mod_eq_zero hs.2.1
  have hd2 : s₂ ∣ (lo₁ - lo₂) := Nat.dvd_of_mod_eq_zero hs.2.2
  have heq : x - lo₂ = (x - lo₁) + (lo₁ - lo₂) := by omega
  rw [heq]
  exact Nat.dvd_add (Nat.dvd_trans hd1 h1) hd2

private theorem range_le_join_left (lo₁ hi₁ s₁ lo₂ hi₂ s₂ : Nat) :
    (ScalInfo.range lo₁ hi₁ s₁).le (.range (min lo₁ lo₂) (max hi₁ hi₂)
      (Nat.gcd (Nat.gcd s₁ s₂) (if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂))) = true := by
  dsimp only [ScalInfo.le]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩, ?_⟩
  let d := if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂
  let g := Nat.gcd (Nat.gcd s₁ s₂) d
  by_cases hg0 : g = 0
  · have hgd := Nat.gcd_eq_zero_iff.mp hg0
    have hs := Nat.gcd_eq_zero_iff.mp hgd.1
    have hlo : lo₁ = lo₂ := by dsimp only [d] at hgd; split at hgd <;> omega
    exact Or.inl (Or.inr ⟨⟨hg0, by simp [hlo]⟩, Or.inl hs.1⟩)
  · refine Or.inr ⟨⟨Nat.pos_of_ne_zero hg0,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))⟩, ?_⟩
    by_cases hle : lo₁ ≤ lo₂
    · simp [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
      simp only [ite_eq_right hle]
      exact Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)

private theorem range_le_join_right (lo₁ hi₁ s₁ lo₂ hi₂ s₂ : Nat) :
    (ScalInfo.range lo₂ hi₂ s₂).le (.range (min lo₁ lo₂) (max hi₁ hi₂)
      (Nat.gcd (Nat.gcd s₁ s₂) (if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂))) = true := by
  have hcomm : Nat.gcd (Nat.gcd s₁ s₂) (if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂) =
      Nat.gcd (Nat.gcd s₂ s₁) (if lo₂ ≤ lo₁ then lo₁ - lo₂ else lo₂ - lo₁) := by
    rw [Nat.gcd_comm s₁ s₂]
    congr 1; split <;> split <;> omega
  rw [Nat.min_comm, Nat.max_comm, hcomm]
  exact range_le_join_left lo₂ hi₂ s₂ lo₁ hi₁ s₁

private theorem ScalInfo.le_join_left (s₁ s₂ : ScalInfo) : s₁.le (s₁.join s₂) = true := by
  cases s₁ <;> cases s₂ <;> dsimp only [ScalInfo.join]
  case range.range => exact range_le_join_left _ _ _ _ _ _
  case regCap.regCap r₁ lo₁ r₂ lo₂ =>
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [ScalInfo.le]
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact Nat.min_le_left _ _
    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]; rfl
  case totalCap.totalCap lo₁ lo₂ =>
    dsimp only [ScalInfo.le]; simp only [decide_eq_true_eq]; exact Nat.min_le_left _ _
  case baseCap.baseCap r₁ lo₁ r₂ lo₂ =>
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [ScalInfo.le]
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact Nat.min_le_left _ _
    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]; rfl
  case invBaseCap.invBaseCap r₁ r₂ =>
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [ScalInfo.le]; exact beq_self_eq_true r₁
    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

private theorem ScalInfo.le_join_right (s₁ s₂ : ScalInfo) : s₂.le (s₁.join s₂) = true := by
  cases s₁ <;> cases s₂ <;> dsimp only [ScalInfo.join]
  case range.range => exact range_le_join_right _ _ _ _ _ _
  case regCap.regCap r₁ lo₁ r₂ lo₂ =>
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [ScalInfo.le]
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact Nat.min_le_right _ _
    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]; rfl
  case totalCap.totalCap lo₁ lo₂ =>
    dsimp only [ScalInfo.le]; simp only [decide_eq_true_eq]; exact Nat.min_le_right _ _
  case baseCap.baseCap r₁ lo₁ r₂ lo₂ =>
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [ScalInfo.le]
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact Nat.min_le_right _ _
    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]; rfl
  case invBaseCap.invBaseCap r₁ r₂ =>
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [ScalInfo.le]; exact beq_self_eq_true r₁
    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

private theorem PtrBnd.le_join_left (pb₁ pb₂ : PtrBnd) : pb₁.le (pb₁.join pb₂) = true := by
  cases pb₁ <;> cases pb₂ <;> dsimp only [PtrBnd.join]
  case strictInReg.strictInReg => rfl
  case strictInReg.bnd _ sl =>
    by_cases hsl : sl ≤ relocSlack
    · simp only [hsl, ↓reduceIte]
      dsimp only [PtrBnd.le]
      simp only [Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, true_and]; exact hsl
    · simp only [hsl, ↓reduceIte]; rfl
  case bnd.strictInReg _ sl =>
    by_cases hsl : sl ≤ relocSlack
    · simp only [hsl, ↓reduceIte]
      dsimp only [PtrBnd.le]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.zero_le _, Nat.le_refl _⟩, hsl⟩
    · simp only [hsl, ↓reduceIte]; rfl
  case bnd.bnd lo₁ sl₁ lo₂ sl₂ =>
    by_cases hsl : max sl₁ sl₂ ≤ relocSlack
    · simp only [hsl, ↓reduceIte]
      dsimp only [PtrBnd.le]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩, hsl⟩
    · simp only [hsl, ↓reduceIte]; rfl
  all_goals rfl

private theorem PtrBnd.le_join_right (pb₁ pb₂ : PtrBnd) : pb₂.le (pb₁.join pb₂) = true := by
  cases pb₁ <;> cases pb₂ <;> dsimp only [PtrBnd.join]
  case strictInReg.strictInReg => rfl
  case strictInReg.bnd _ sl =>
    by_cases hsl : sl ≤ relocSlack
    · simp only [hsl, ↓reduceIte]
      dsimp only [PtrBnd.le]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.zero_le _, Nat.le_refl _⟩, hsl⟩
    · simp only [hsl, ↓reduceIte]; rfl
  case bnd.strictInReg _ sl =>
    by_cases hsl : sl ≤ relocSlack
    · simp only [hsl, ↓reduceIte]
      dsimp only [PtrBnd.le]
      simp only [Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, true_and]; exact hsl
    · simp only [hsl, ↓reduceIte]; rfl
  case bnd.bnd lo₁ sl₁ lo₂ sl₂ =>
    by_cases hsl : max sl₁ sl₂ ≤ relocSlack
    · simp only [hsl, ↓reduceIte]
      dsimp only [PtrBnd.le]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩, hsl⟩
    · simp only [hsl, ↓reduceIte]; rfl
  all_goals rfl

theorem mapM_id_getElem?_iff {α : Type} :
    ∀ (xs : List (Option α)) (ys : List α),
      xs.mapM id = some ys ↔
        xs.length = ys.length ∧ ∀ i < xs.length, xs[i]? = some (ys[i]?) := by
  -- Note: `xs[i]? : Option (Option α)`, `ys[i]? : Option α`!
  -- Actually `xs[i]? = some (ys[i]?)` matches when `xs[i] = some y` and `ys[i] = y`!
  intro xs
  induction xs with
  | nil =>
    intro ys
    cases ys <;> simp
  | cons ox xs ih =>
    intro ys
    cases ox with
    | none =>
      simp only [List.mapM_cons, id_eq]
      change (none : Option (List α)) = some ys ↔ _
      simp only [reduceCtorEq, false_iff, not_and]
      intro hlen hget
      have h0 := hget 0 (Nat.zero_lt_succ _)
      cases ys with
      | nil => simp at hlen
      | cons y ys' => simp at h0
    | some x =>
      cases ys with
      | nil =>
        simp only [List.mapM_cons, id_eq, List.length_cons, List.length_nil]
        constructor
        · intro h
          cases hm : xs.mapM id with
          | none =>
            change Option.bind (xs.mapM id) _ = some [] at h
            rw [hm] at h; cases h
          | some zs =>
            change Option.bind (xs.mapM id) _ = some [] at h
            rw [hm] at h; cases h
        · intro h; omega
      | cons y ys' =>
        simp only [List.mapM_cons, id_eq, List.length_cons]
        constructor
        · intro h
          change Option.bind (xs.mapM id) (fun tl => some (x :: tl)) = some (y :: ys') at h
          rcases Option.bind_eq_some_iff.mp h with ⟨zs, hm, h⟩
          simp only [Option.some.injEq, List.cons.injEq] at h; rcases h with ⟨rfl, rfl⟩
          obtain ⟨hlen, hget⟩ := (ih zs).mp hm
          refine ⟨by omega, fun i hi => ?_⟩
          cases i with
          | zero => rfl
          | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi)
        · rintro ⟨hlen, hget⟩
          have h0 := hget 0 (Nat.zero_lt_succ _)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
          have htl : xs.mapM id = some ys' :=
            (ih ys').mpr ⟨by omega, fun j hj => hget (j + 1) (Nat.succ_lt_succ hj)⟩
          change Option.bind (xs.mapM id) (fun tl => some (x :: tl)) = some (x :: ys')
          rw [htl]; rfl

theorem loadBytes_eq_some_iff {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8} :
    m.loadBytes a n = some bs ↔
      bs.length = n ∧ ∀ i < n, m.get? (a + BitVec.ofNat 64 i) = bs[i]? := by
  rw [mem_loadBytes_def, mapM_id_getElem?_iff]
  simp only [List.length_map, List.length_range]
  constructor
  · rintro ⟨hlen, hget⟩
    refine ⟨hlen.symm, fun i hi => ?_⟩
    have h := hget i hi
    rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at h
    exact h
  · rintro ⟨hlen, hget⟩
    refine ⟨hlen.symm, fun i hi => ?_⟩
    rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq]
    exact hget i hi

theorem loadBytes_isSome_iff {m : Mem 64} {a : BitVec 64} {n : Nat} :
    (m.loadBytes a n).isSome ↔ ∀ i < n, (m.get? (a + BitVec.ofNat 64 i)).isSome := by
  constructor
  · intro h i hi
    rcases Option.isSome_iff_exists.mp h with ⟨bs, hbs⟩
    obtain ⟨hlen, hget⟩ := loadBytes_eq_some_iff.mp hbs
    rw [hget i hi, List.getElem?_eq_getElem (by omega)]; rfl
  · intro h
    suffices ∃ bs, m.loadBytes a n = some bs by
      rcases this with ⟨bs, hbs⟩; rw [hbs]; rfl
    have haux : ∀ k ≤ n, ∃ bs : List UInt8, bs.length = k ∧
        ∀ i < k, m.get? (a + BitVec.ofNat 64 i) = bs[i]? := by
      intro k hk
      induction k with
      | zero => exact ⟨[], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨bs, hlen, hget⟩ := ih (Nat.le_of_succ_le hk)
        rcases Option.isSome_iff_exists.mp (h k hk) with ⟨b, hb⟩
        refine ⟨bs ++ [b], by simp [hlen], fun i hi => ?_⟩
        by_cases hik : i < k
        · rw [List.getElem?_append_left (by omega)]
          exact hget i hik
        · have heq : i = k := by omega
          subst heq
          rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          exact hb
    obtain ⟨bs, hlen, hget⟩ := haux n (Nat.le_refl n)
    exact ⟨bs, loadBytes_eq_some_iff.mpr ⟨hlen, hget⟩⟩

theorem loadBytes_congr {m₁ m₂ : Mem 64} {a₁ a₂ : BitVec 64} {n : Nat}
    (h : ∀ i < n, m₁.get? (a₁ + BitVec.ofNat 64 i) = m₂.get? (a₂ + BitVec.ofNat 64 i)) :
    m₁.loadBytes a₁ n = m₂.loadBytes a₂ n := by
  rw [mem_loadBytes_def, mem_loadBytes_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem loadVal_congr {m₁ m₂ : Mem 64} {t : Ty} {a₁ a₂ : BitVec 64}
    (h : ∀ i < t.bytes, m₁.get? (a₁ + BitVec.ofNat 64 i) = m₂.get? (a₂ + BitVec.ofNat 64 i)) :
    loadVal m₁ t a₁ = loadVal m₂ t a₂ := by
  unfold loadVal
  rw [mem_loadInt_def, mem_loadInt_def, loadBytes_congr h]

theorem loadVal_some_loadBytes {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : loadVal m t a = some v) :
    ∃ bs, m.loadBytes a t.bytes = some bs := by
  unfold loadVal at h; rw [mem_loadInt_def] at h; peel1 h => bs hbs; exact ⟨bs, rfl⟩

theorem loadVal_i64_of_loadBytes {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (hbs : m.loadBytes a 8 = some bs) :
    loadVal m i64 a = some (BitVec.ofInt 64 (Int.ofBytes bs)) := by
  unfold loadVal
  have hb : i64.bytes = 8 := rfl
  rw [mem_loadInt_def, hb, hbs]; rfl

theorem storeBytes_get? {m : Mem 64} {a p : BitVec 64} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 64) :
    (m.storeBytes a bs).get? p = (bs[(p - a).toNat]?).or (m.get? p) := by
  rw [mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union, get?_At bs a p hlen, ExtHashMap.get?_eq_getElem?]

theorem storeMem_get? {m : Mem 64} {t : Ty} {a p : BitVec 64} {v : Val t}
    (hlen : t.bytes ≤ 2 ^ 64) :
    (storeMem m t a v).get? p =
      ((Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt)[(p - a).toNat]?).or
        (m.get? p) := by
  unfold storeMem
  rw [mem_storeInt_def]
  exact storeBytes_get? (by rw [Int.toBytes_length]; exact hlen)

theorem storeMem_preserves_isSome {m : Mem 64} {t : Ty} {a p : BitVec 64} {v : Val t}
    {i : Int} (hok : m.loadInt a t.bytes = some i) (hlen : t.bytes ≤ 2 ^ 64) :
    ((storeMem m t a v).get? p).isSome ↔ (m.get? p).isSome := by
  rw [storeMem_get? hlen]
  rw [mem_loadInt_def] at hok
  cases hbs : m.loadBytes a t.bytes with
  | none => rw [hbs] at hok; cases hok
  | some bs =>
    obtain ⟨hbs_len, hget⟩ := loadBytes_eq_some_iff.mp hbs
    let wbs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
    have hwlen : wbs.length = t.bytes := Int.toBytes_length _ _
    by_cases hlt : (p - a).toNat < t.bytes
    · have hget_w : wbs[(p - a).toNat]? = some (wbs[(p - a).toNat]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have hp : p = a + BitVec.ofNat 64 (p - a).toNat := by
        have hself : BitVec.ofNat 64 (p - a).toNat = p - a :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
      have hm_some := hget (p - a).toNat hlt
      rw [← hp, List.getElem?_eq_getElem (by omega)] at hm_some
      rw [hget_w, Option.some_or, hm_some]
      simp
    · have hnone : wbs[(p - a).toNat]? = none := List.getElem?_eq_none (by omega)
      rw [hnone, Option.none_or]

theorem loadBytes_storeBytes_self {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (hlen : bs.length < 2 ^ 64) :
    (m.storeBytes a bs).loadBytes a bs.length = some bs := by
  rw [loadBytes_eq_some_iff]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [storeBytes_get? (Nat.le_of_lt hlen)]
  have hsub : ((a + BitVec.ofNat 64 i) - a).toNat = i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hi hlen)]
  rw [hsub, List.getElem?_eq_getElem hi, Option.some_or]

theorem loadVal_storeMem_self_i64 {m : Mem 64} {a v : BitVec 64} :
    loadVal (storeMem m i64 a v) i64 a = some v := by
  unfold storeMem
  rw [mem_storeInt_def]
  have hlen : (Int.toBytes 8 v.toInt).length = 8 := Int.toBytes_length 8 v.toInt
  have hbs : (m.storeBytes a (Int.toBytes 8 v.toInt)).loadBytes a 8 =
      some (Int.toBytes 8 v.toInt) := by
    have h := loadBytes_storeBytes_self (m := m) (a := a) (bs := Int.toBytes 8 v.toInt)
      (by rw [hlen]; decide)
    rw [hlen] at h; exact h
  have hsw : ((toBits i64 v).setWidth (8 * i64.bytes)).toInt = v.toInt := by
    simp [toBits, i64, Ty.bytes, Ty.size]
  have hb8 : i64.bytes = 8 := rfl
  rw [hsw, hb8, loadVal_i64_of_loadBytes hbs, BitVec.ofInt_ofBytes_toBytes 64 8 rfl v]

theorem int_ofBytes_eq_nat (bs : List UInt8) : Int.ofBytes bs = (Nat.ofBytes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [Int.ofBytes_cons, Nat.ofBytes_cons, ih]
    omega

private theorem bv_toInt_emod_pow {w : Nat} (x : BitVec w) :
    x.toInt % (2 : Int) ^ w = (x.toNat : Int) := by
  have htoInt := BitVec.toInt_eq_toNat_cond x
  have hlt : (x.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast x.isLt
  split at htoInt
  · rw [htoInt]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
  · rw [htoInt]
    have hpow : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by
      simp [Int.natCast_pow]
    rw [hpow]
    have h1 : ((x.toNat : Int) - (2 : Int) ^ w) % (2 : Int) ^ w =
        (x.toNat : Int) % (2 : Int) ^ w := by
      rw [Int.sub_eq_add_neg,
        show -((2 : Int) ^ w) = (2 : Int) ^ w * (-1) by omega, Int.add_mul_emod_self_left]
    rw [h1]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt

theorem nat_ofBytes_toBytes_bits {n : Nat} (v : BitVec n) :
    Nat.ofBytes (Int.toBytes (Ty.bits n).bytes
      ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt) = v.toNat := by
  have hle : n ≤ 8 * (Ty.bits n).bytes := by
    dsimp only [Ty.bytes, Ty.size]; omega
  have hpow : 2 ^ n ≤ 2 ^ (8 * (Ty.bits n).bytes) := Nat.pow_le_pow_right (by decide) hle
  have hset : ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toNat = v.toNat := by
    dsimp only [toBits]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt hpow)]
  have hint := ofBytes_toBytes (Ty.bits n).bytes
    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt
  rw [int_ofBytes_eq_nat] at hint
  dsimp only [Int.take] at hint
  rw [bv_toInt_emod_pow, hset] at hint
  exact Int.ofNat.inj hint

/-! ## 2. `ValRel` Subtyping (`le_sound`) and Join (`join_sound`) -/

theorem valRel_bits64_of_nonScal {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k : RKind}
    {t : Ty} {v₁ v₂ : Val t} (hns : k.isScal = false) (h : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    t = i64 := by
  cases k with
  | scal _ => cases hns
  | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · exact hn ▸ rfl
      · delta ValRel ValRel.match_1 ScalRel._sparseCasesOn_1 at h
        dsimp only at h
        simp only [hn, ↓reduceDIte] at h
    | _ => delta ValRel ValRel.match_1 ScalRel._sparseCasesOn_1 at h; cases h

private theorem valRel_region_lt_of_nonScal {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {k : RKind} {v₁ v₂ : Val i64} (h : ValRel cfg ρ₁ ρ₂ k i64 v₁ v₂) :
    match k with
    | .scal _ => True
    | .ptr r pb => r < cfg.numRegions ∧ (∀ lo sl, pb = .bnd lo sl → sl ≤ relocSlack)
    | .hdr r _ _ _ | .optPtr r _ | .optHdr r _ | .optPtrOff r | .wrapLimit r =>
        r < cfg.numRegions := by
  cases k with
  | scal _ => trivial
  | ptr r pb =>
    cases pb with
    | unbnd | strictInReg => exact ⟨h.1, fun _ _ hc => by cases hc⟩
    | bnd _ _ => exact ⟨h.1, fun _ _ hc => by cases hc; exact h.2.1⟩
  | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => exact h.1

theorem ValRel.of_totalCap_of_totalFit {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (ht1 : TotalFit cfg ρ₁) (ht2 : TotalFit cfg ρ₂)
    {lo : Nat} {v : BitVec 64} (hlo : lo ≤ v.toNat) (hhi : v.toNat ≤ totalRegionSize cfg ρ₁) :
    ValRel cfg ρ₁ ρ₂ (.scal (.totalCap lo)) i64 v v := by
  have h1 : 1 < relocSlack := by decide
  refine ⟨rfl, hlo, hhi, fun r hr => by have := ht1 r hr; omega, fun r hr => ?_⟩
  have := ht2 r hr; rw [← totalRegionSize_eq_of_sameSize hsz] at this; omega

theorem ScalRel.le_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {s₁ s₂ : ScalInfo}
    (hle : s₁.le s₂ = true) {t : Ty} {v : Val t} (h : ScalRel cfg ρ₁ ρ₂ s₁ t v) :
    ScalRel cfg ρ₁ ρ₂ s₂ t v := by
  cases s₂ with
  | any => trivial
  | range lo₂ hi₂ st₂ =>
    cases s₁ with
    | range lo₁ hi₁ st₁ =>
      cases t with
      | bits n =>
        dsimp only [ScalInfo.le] at hle
        dsimp only [ScalRel] at h ⊢
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hle
        rcases hle with ⟨⟨hlo, hhi⟩, hst⟩
        rcases h with ⟨hvlo, hvhi, hvdvd⟩
        refine ⟨by omega, by omega, ?_⟩
        rcases hst with (rfl | ⟨⟨rfl, rfl⟩, rfl | rfl⟩) | ⟨⟨hgt, hm1⟩, hm2⟩
        · exact Nat.one_dvd _
        · exact hvdvd
        · rw [show v.toNat = lo₁ by omega, Nat.sub_self]; exact Nat.dvd_refl 0
        · exact dvd_step_lift hlo hvlo hvdvd ⟨hgt, hm1, hm2⟩
      | _ => trivial
    | _ => cases hle
  | regCap r₂ lo₂ =>
    cases s₁ with
    | regCap r₁ lo₁ =>
      dsimp only [ScalInfo.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1 at h ⊢
          dsimp only at h ⊢
          simp only [↓reduceDIte] at h ⊢
          rcases hle with ⟨rfl, hlo⟩
          exact ⟨h.1, by omega, h.2.2⟩
        · delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1 at ⊢
          dsimp only at ⊢; simp only [hn, ↓reduceDIte]
      | _ => trivial
    | _ => cases hle
  | totalCap lo₂ =>
    cases s₁ with
    | totalCap lo₁ =>
      dsimp only [ScalInfo.le] at hle
      simp only [decide_eq_true_eq] at hle
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1 at h ⊢
          dsimp only at h ⊢
          simp only [↓reduceDIte] at h ⊢
          exact ⟨by omega, h.2⟩
        · delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1 at ⊢
          dsimp only at ⊢; simp only [hn, ↓reduceDIte]
      | _ => trivial
    | _ => cases hle
  | invTotalCap =>
    cases s₁ with
    | invTotalCap => exact h
    | _ => cases hle
  | baseCap r₂ lo₂ =>
    cases s₁ with
    | baseCap r₁ lo₁ =>
      dsimp only [ScalInfo.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1 at h ⊢
          dsimp only at h ⊢
          simp only [↓reduceDIte] at h ⊢
          rcases hle with ⟨rfl, hlo⟩
          exact ⟨h.1, by omega, h.2.2⟩
        · delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1 at ⊢
          dsimp only at ⊢; simp only [hn, ↓reduceDIte]
      | _ => trivial
    | _ => cases hle
  | invBaseCap r₂ =>
    cases s₁ with
    | invBaseCap r₁ =>
      dsimp only [ScalInfo.le] at hle
      simp only [beq_iff_eq] at hle; subst hle; exact h
    | _ => cases hle

theorem PtrBndRel.le_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {pb₁ pb₂ : PtrBnd} (hle : pb₁.le pb₂ = true) {v₁ v₂ : BitVec 64}
    (h : PtrBndRel cfg ρ₁ ρ₂ r pb₁ v₁ v₂) :
    PtrBndRel cfg ρ₁ ρ₂ r pb₂ v₁ v₂ := by
  cases pb₂ with
  | unbnd =>
    cases pb₁ with
    | unbnd => exact h
    | bnd _ _ =>
      rcases h with ⟨hr, _, off, _, _, rfl, rfl⟩
      exact ⟨hr, (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm⟩
    | strictInReg =>
      rcases h with ⟨hr, off, _, rfl, rfl⟩
      exact ⟨hr, (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm⟩
  | strictInReg =>
    cases pb₁ with
    | strictInReg => exact h
    | _ => cases hle
  | bnd lo₂ sl₂ =>
    cases pb₁ with
    | strictInReg =>
      dsimp only [PtrBnd.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hsl2⟩; rcases h with ⟨hr, off, hoff, rfl, rfl⟩
      exact ⟨hr, hsl2, off, Nat.zero_le _, by omega, rfl, rfl⟩
    | bnd lo₁ sl₁ =>
      dsimp only [PtrBnd.le] at hle
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
      rcases hle with ⟨⟨hlo, hsl⟩, hsl2⟩; rcases h with ⟨hr, _, off, hoff_lo, hoff_hi, rfl, rfl⟩
      exact ⟨hr, hsl2, off, by omega, by omega, rfl, rfl⟩
    | unbnd => cases hle

theorem ValRel.le_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k₁ k₂ : RKind} {t : Ty}
    (hle : k₁.le cfg t k₂ = true) {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k₁ t v₁ v₂) :
    ValRel cfg ρ₁ ρ₂ k₂ t v₁ v₂ := by
  by_cases hns : k₁.isScal = false
  · obtain rfl := valRel_bits64_of_nonScal hns h
    cases k₁ with
    | scal _ => cases hns
    | ptr r₁ pb₁ =>
      cases k₂ with
      | ptr r₂ pb₂ =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, hb⟩
        exact PtrBndRel.le_sound hb h
      | optPtr r₂ b₂ =>
        cases pb₁ with
        | unbnd =>
          delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
            RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
            RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
            RKind.le._sparseCasesOn_9 at hle
          dsimp only at hle; cases b₂ <;> cases hle
        | bnd lo₁ sl₁ =>
          cases b₂
          · dsimp only [RKind.le] at hle
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
            rcases hle with ⟨rfl, _⟩; rcases h with ⟨hr, _, off, _, hoff, rfl, rfl⟩
            exact ⟨hr, Or.inr ⟨off, by simp; omega, rfl, rfl⟩⟩
          · dsimp only [RKind.le] at hle
            simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, rfl⟩
            rcases h with ⟨hr, _, off, _, hoff, rfl, rfl⟩
            exact ⟨hr, Or.inr ⟨off, by simpa using hoff, rfl, rfl⟩⟩
        | strictInReg =>
          dsimp only [RKind.le] at hle
          simp only [beq_iff_eq] at hle; subst hle; rcases h with ⟨hr, off, hoff, rfl, rfl⟩
          exact ⟨hr, Or.inr ⟨off, by split <;> omega, rfl, rfl⟩⟩
      | optPtrOff r₂ =>
        dsimp only [RKind.le] at hle
        simp only [beq_iff_eq] at hle; subst hle
        have hu := PtrBndRel.le_sound (pb₂ := .unbnd) rfl h; exact ⟨hu.1, Or.inr hu.2⟩
      | _ =>
        delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
          RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
          RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
          RKind.le._sparseCasesOn_9 at hle
        dsimp only at hle; cases hle
    | hdr r₁ lo₁ hi₁ s₁ =>
      cases k₂ with
      | hdr r₂ lo₂ hi₂ s₂ =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
        rcases hle with ⟨⟨⟨rfl, hlo'⟩, hhi'⟩, hst⟩
        rcases h with ⟨hr, off, hlo, hhi, hdvd, hoff_sl, rfl, rfl⟩
        refine ⟨hr, off, by omega, by omega, ?_, hoff_sl, rfl, rfl⟩
        rcases hst with (rfl | ⟨⟨rfl, rfl⟩, rfl | rfl⟩) | ⟨⟨hgt, hm1⟩, hm2⟩
        · exact Nat.one_dvd _
        · exact hdvd
        · rw [show off = lo₁ by omega, Nat.sub_self]; exact Nat.dvd_refl 0
        · exact dvd_step_lift hlo' hlo hdvd ⟨hgt, hm1, hm2⟩
      | ptr r₂ pb₂ =>
        cases pb₂ with
        | unbnd =>
          dsimp only [RKind.le] at hle
          simp only [beq_iff_eq] at hle; subst hle
          rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
          exact ⟨hr, (bv64_shift_add _ _ _).symm⟩
        | bnd lo₂ sl₂ =>
          dsimp only [RKind.le] at hle
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
          rcases hle with ⟨⟨⟨rfl, _⟩, _⟩, hsl2⟩
          rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
          exact ⟨hr, hsl2, off, by omega, by omega, rfl, rfl⟩
        | strictInReg =>
          delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
            RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
            RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
            RKind.le._sparseCasesOn_9 at hle
          dsimp only at hle; cases hle
      | optPtr r₂ b₂ =>
        cases b₂
        · dsimp only [RKind.le] at hle
          simp only [beq_iff_eq] at hle; subst hle
          rcases h with ⟨hr, off, _, _, _, hsl, rfl, rfl⟩
          exact ⟨hr, Or.inr ⟨off, by simpa using hsl, rfl, rfl⟩⟩
        · dsimp only [RKind.le] at hle
          simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, rfl⟩
          rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
          exact ⟨hr, Or.inr ⟨off, by simp; omega, rfl, rfl⟩⟩
      | optHdr r₂ off₂ =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨⟨rfl, rfl⟩, hhi_eq⟩
        rcases h with ⟨hr, off, hlo, hhi, _, hsl, rfl, rfl⟩
        obtain rfl : off = lo₁ := by omega
        exact ⟨hr, Or.inr ⟨hsl, rfl, rfl⟩⟩
      | optPtrOff r₂ =>
        dsimp only [RKind.le] at hle
        simp only [beq_iff_eq] at hle; subst hle
        rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
        exact ⟨hr, Or.inr (bv64_shift_add _ _ _).symm⟩
      | _ =>
        delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
          RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
          RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
          RKind.le._sparseCasesOn_9 at hle
        dsimp only at hle; cases hle
    | optPtr r₁ b₁ =>
      cases k₂ with
      | optPtr r₂ b₂ =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hle
        rcases hle with ⟨rfl, hb⟩; rcases h with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl h0⟩
        · exact ⟨hr, Or.inr ⟨off, by split at hoff <;> split <;> simp_all <;> omega, rfl, rfl⟩⟩
      | optPtrOff r₂ =>
        dsimp only [RKind.le] at hle
        simp only [beq_iff_eq] at hle; subst hle
        rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (bv64_shift_add _ _ _).symm⟩
      | _ =>
        delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
          RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
          RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
          RKind.le._sparseCasesOn_9 at hle
        dsimp only at hle; cases hle
    | optHdr r₁ o₁ =>
      cases k₂ with
      | optHdr r₂ o₂ =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, rfl⟩; exact h
      | optPtr r₂ b₂ =>
        cases b₂
        · dsimp only [RKind.le] at hle
          simp only [beq_iff_eq] at hle; subst hle; rcases h with ⟨hr, h0 | ⟨hoff, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl h0⟩
          · exact ⟨hr, Or.inr ⟨_, by simpa using hoff, rfl, rfl⟩⟩
        · dsimp only [RKind.le] at hle
          simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, rfl⟩
          rcases h with ⟨hr, h0 | ⟨_, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl h0⟩
          · exact ⟨hr, Or.inr ⟨0, by simp, rfl, rfl⟩⟩
      | optPtrOff r₂ =>
        dsimp only [RKind.le] at hle
        simp only [beq_iff_eq] at hle; subst hle; rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (bv64_shift_add _ _ _).symm⟩
      | _ =>
        delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
          RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
          RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
          RKind.le._sparseCasesOn_9 at hle
        dsimp only at hle; cases hle
    | optPtrOff r₁ =>
      cases k₂ with
      | optPtrOff r₂ =>
        dsimp only [RKind.le] at hle
        simp only [beq_iff_eq] at hle; subst hle; exact h
      | _ =>
        delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
          RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
          RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
          RKind.le._sparseCasesOn_9 at hle
        dsimp only at hle; cases hle
    | wrapLimit r₁ =>
      cases k₂ with
      | wrapLimit r₂ =>
        dsimp only [RKind.le] at hle
        simp only [beq_iff_eq] at hle; subst hle; exact h
      | _ =>
        delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
          RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
          RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
          RKind.le._sparseCasesOn_9 at hle
        dsimp only at hle; cases hle
  · cases k₁ with
    | scal s₁ =>
      cases k₂ with
      | scal s₂ => exact ⟨h.1, ScalRel.le_sound hle h.2⟩
      | optPtr r₂ _ | optHdr r₂ _ =>
        cases s₁ with
        | range lo hi _ =>
          cases lo with
          | succ _ =>
            delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
              RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
              RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
              RKind.le._sparseCasesOn_9 at hle
            dsimp only at hle; cases hle
          | zero =>
            cases hi with
            | succ _ =>
              delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
                RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
                RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
                RKind.le._sparseCasesOn_9 at hle
              dsimp only at hle; cases hle
            | zero =>
              dsimp only [RKind.le] at hle
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
              rcases hle with ⟨rfl, hr₂⟩; rcases h with ⟨rfl, _, hhi, _⟩
              have h0 : v₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
              exact ⟨hr₂, Or.inl ⟨h0, h0⟩⟩
        | _ =>
          delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
            RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
            RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
            RKind.le._sparseCasesOn_9 at hle
          dsimp only at hle; cases hle
      | optPtrOff r₂ =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
        rcases hle with ⟨rfl, hr₂⟩; exact ⟨hr₂, Or.inl h.1⟩
      | _ =>
        delta RKind.le RKind.le.match_1 RKind.le._sparseCasesOn_1 RKind.le._sparseCasesOn_2
          RKind.le._sparseCasesOn_3 RKind.le._sparseCasesOn_4 RKind.le._sparseCasesOn_5
          RKind.le._sparseCasesOn_6 RKind.le._sparseCasesOn_7 RKind.le._sparseCasesOn_8
          RKind.le._sparseCasesOn_9 at hle
        dsimp only at hle; cases hle
    | _ => exact absurd rfl hns

theorem ScalRel.join_left {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {s₁ s₂ : ScalInfo}
    {t : Ty} {v : Val t} (h : ScalRel cfg ρ₁ ρ₂ s₁ t v) :
    ScalRel cfg ρ₁ ρ₂ (s₁.join s₂) t v :=
  ScalRel.le_sound (ScalInfo.le_join_left s₁ s₂) h

theorem ScalRel.join_right {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {s₁ s₂ : ScalInfo}
    {t : Ty} {v : Val t} (h : ScalRel cfg ρ₁ ρ₂ s₂ t v) :
    ScalRel cfg ρ₁ ρ₂ (s₁.join s₂) t v :=
  ScalRel.le_sound (ScalInfo.le_join_right s₁ s₂) h

theorem PtrBndRel.join_left {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {pb₁ pb₂ : PtrBnd} {v₁ v₂ : BitVec 64} (h : PtrBndRel cfg ρ₁ ρ₂ r pb₁ v₁ v₂) :
    PtrBndRel cfg ρ₁ ρ₂ r (pb₁.join pb₂) v₁ v₂ :=
  PtrBndRel.le_sound (PtrBnd.le_join_left pb₁ pb₂) h

theorem PtrBndRel.join_right {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {pb₁ pb₂ : PtrBnd} {v₁ v₂ : BitVec 64} (h : PtrBndRel cfg ρ₁ ρ₂ r pb₂ v₁ v₂) :
    PtrBndRel cfg ρ₁ ρ₂ r (pb₁.join pb₂) v₁ v₂ :=
  PtrBndRel.le_sound (PtrBnd.le_join_right pb₁ pb₂) h

private theorem hdr_le_ptr_join (cfg : RelocCfg) (r lo hi st : Nat) (b₂ : PtrBnd) :
    (RKind.hdr r lo hi st).le cfg i64
      (.ptr r ((if hi ≤ relocSlack then PtrBnd.bnd lo hi else .unbnd).join b₂)) = true := by
  by_cases hsl : hi ≤ relocSlack
  · simp only [hsl, ↓reduceIte]
    cases b₂ with
    | unbnd => dsimp only [PtrBnd.join, RKind.le]; exact beq_self_eq_true r
    | strictInReg =>
      dsimp only [PtrBnd.join]; simp only [hsl, ↓reduceIte]
      dsimp only [RKind.le]
      simp only [Bool.and_eq_true, beq_self_eq_true, Nat.zero_le, decide_true,
        Bool.true_and, decide_eq_true_eq]
      exact ⟨Nat.le_refl _, hsl⟩
    | bnd lo₂ sl₂ =>
      dsimp only [PtrBnd.join]
      by_cases hm : max hi sl₂ ≤ relocSlack
      · simp only [hm, ↓reduceIte]; dsimp only [RKind.le]
        simp only [Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, Bool.true_and]
        exact ⟨⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩, hm⟩
      · simp only [hm, ↓reduceIte]; dsimp only [RKind.le]; exact beq_self_eq_true r
  · simp only [hsl, ↓reduceIte]
    cases b₂ <;> dsimp only [PtrBnd.join, RKind.le] <;> exact beq_self_eq_true r

private theorem hdr_le_ptr_join_right (cfg : RelocCfg) (r lo hi st : Nat) (b₁ : PtrBnd) :
    (RKind.hdr r lo hi st).le cfg i64
      (.ptr r (b₁.join (if hi ≤ relocSlack then PtrBnd.bnd lo hi else .unbnd))) = true := by
  by_cases hsl : hi ≤ relocSlack
  · simp only [hsl, ↓reduceIte]
    cases b₁ with
    | unbnd => dsimp only [PtrBnd.join, RKind.le]; exact beq_self_eq_true r
    | strictInReg =>
      dsimp only [PtrBnd.join]; simp only [hsl, ↓reduceIte]
      dsimp only [RKind.le]
      simp only [Bool.and_eq_true, beq_self_eq_true, Nat.zero_le, decide_true,
        Bool.true_and, decide_eq_true_eq]
      exact ⟨Nat.le_refl _, hsl⟩
    | bnd lo₁ sl₁ =>
      dsimp only [PtrBnd.join]
      by_cases hm : max sl₁ hi ≤ relocSlack
      · simp only [hm, ↓reduceIte]; dsimp only [RKind.le]
        simp only [Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, Bool.true_and]
        exact ⟨⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩, hm⟩
      · simp only [hm, ↓reduceIte]; dsimp only [RKind.le]; exact beq_self_eq_true r
  · simp only [hsl, ↓reduceIte]
    cases b₁ <;> dsimp only [PtrBnd.join, RKind.le] <;> exact beq_self_eq_true r

theorem ValRel.join_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k₁ k₂ k : RKind}
    (hjoin : k₁.join k₂ = some k) {t : Ty} {x₁ x₂ y₁ y₂ : Val t}
    (ha : ValRel cfg ρ₁ ρ₂ k₁ t x₁ x₂) (hb : ValRel cfg ρ₁ ρ₂ k₂ t y₁ y₂) :
    ValRel cfg ρ₁ ρ₂ k t x₁ x₂ ∧ ValRel cfg ρ₁ ρ₂ k t y₁ y₂ := by
  by_cases hscal : k₁.isScal = true ∧ k₂.isScal = true
  · cases k₁ <;> cases k₂ <;> (try cases hscal.1) <;> (try cases hscal.2)
    cases hjoin
    exact ⟨⟨ha.1, ScalRel.join_left ha.2⟩, ⟨hb.1, ScalRel.join_right hb.2⟩⟩
  · have ht : t = i64 := by
      cases hs1 : k₁.isScal
      · exact valRel_bits64_of_nonScal hs1 ha
      · cases hs2 : k₂.isScal
        · exact valRel_bits64_of_nonScal hs2 hb
        · exact absurd ⟨hs1, hs2⟩ hscal
    subst ht
    have hra := valRel_region_lt_of_nonScal ha
    have hrb := valRel_region_lt_of_nonScal hb
    suffices hle : k₁.le cfg i64 k = true ∧ k₂.le cfg i64 k = true from
      ⟨ValRel.le_sound hle.1 ha, ValRel.le_sound hle.2 hb⟩
    cases k₁ with
    | scal s₁ =>
      cases k₂ with
      | scal s₂ => exact absurd ⟨rfl, rfl⟩ hscal
      | optPtr r₂ b₂ =>
        cases s₁ with
        | range lo hi _ =>
          cases lo with
          | succ _ =>
            delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
              RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
              RKind.join._sparseCasesOn_4 at hjoin
            dsimp only at hjoin; cases hjoin
          | zero =>
            cases hi with
            | succ _ =>
              delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
                RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
                RKind.join._sparseCasesOn_4 at hjoin
              dsimp only at hjoin; cases hjoin
            | zero =>
              dsimp only [RKind.join] at hjoin; cases hjoin
              dsimp only at hrb
              dsimp only [RKind.le]
              refine ⟨by simp [hrb], ?_⟩
              cases b₂ <;> simp
        | _ =>
          delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
            RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
            RKind.join._sparseCasesOn_4 at hjoin
          dsimp only at hjoin; cases hjoin
      | optHdr r₂ o₂ =>
        cases s₁ with
        | range lo hi _ =>
          cases lo with
          | succ _ =>
            delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
              RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
              RKind.join._sparseCasesOn_4 at hjoin
            dsimp only at hjoin; cases hjoin
          | zero =>
            cases hi with
            | succ _ =>
              delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
                RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
                RKind.join._sparseCasesOn_4 at hjoin
              dsimp only at hjoin; cases hjoin
            | zero =>
              dsimp only [RKind.join] at hjoin; cases hjoin
              dsimp only at hrb
              dsimp only [RKind.le]; simp [hrb]
        | _ =>
          delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
            RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
            RKind.join._sparseCasesOn_4 at hjoin
          dsimp only at hjoin; cases hjoin
      | optPtrOff r₂ =>
        dsimp only [RKind.join] at hjoin; cases hjoin
        dsimp only at hrb
        dsimp only [RKind.le]; simp [hrb]
      | _ =>
        delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
          RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
          RKind.join._sparseCasesOn_4 at hjoin
        dsimp only at hjoin; cases hjoin
    | ptr r₁ b₁ =>
      cases k₂ with
      | ptr r₂ b₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]
        simp [PtrBnd.le_join_left, PtrBnd.le_join_right]
      | hdr r₂ lo₂ hi₂ _ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]
        exact ⟨by simp [PtrBnd.le_join_left], hdr_le_ptr_join_right cfg _ _ _ _ _⟩
      | optPtr r₂ b₂ =>
        cases b₁ with
        | unbnd =>
          delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
            RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
            RKind.join._sparseCasesOn_4 at hjoin
          dsimp only at hjoin; cases hjoin
        | strictInReg =>
          dsimp only [RKind.join] at hjoin
          peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
          dsimp only [RKind.le]
          cases b₂ <;> simp
        | bnd lo₁ sl₁ =>
          dsimp only [RKind.join] at hjoin
          peel1 hjoin => _ hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨rfl, hsl₁⟩; rcases hjoin with ⟨rfl⟩
          dsimp only [RKind.le]
          cases b₂ <;> cases h0 : (sl₁ == 0) <;> simp [hsl₁, h0]
      | optPtrOff r₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | _ =>
        delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
          RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
          RKind.join._sparseCasesOn_4 at hjoin
        dsimp only at hjoin; cases hjoin
    | hdr r₁ lo₁ hi₁ s₁ =>
      cases k₂ with
      | hdr r₂ lo₂ hi₂ s₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        have h1 := range_le_join_left lo₁ hi₁ s₁ lo₂ hi₂ s₂
        have h2 := range_le_join_right lo₁ hi₁ s₁ lo₂ hi₂ s₂
        dsimp only [ScalInfo.le] at h1 h2
        dsimp only [RKind.le]; simp only [beq_self_eq_true, Bool.true_and]; exact ⟨h1, h2⟩
      | ptr r₂ b₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]
        exact ⟨hdr_le_ptr_join cfg _ _ _ _ _, by simp [PtrBnd.le_join_right]⟩
      | optPtr r₂ b₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]
        cases b₂
        · simp
        · by_cases h0 : hi₁ == 0 <;> simp [h0]
      | optHdr r₂ o₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | optPtrOff r₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | _ =>
        delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
          RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
          RKind.join._sparseCasesOn_4 at hjoin
        dsimp only at hjoin; cases hjoin
    | optPtr r₁ b₁ =>
      cases k₂ with
      | scal s₂ =>
        cases s₂ with
        | range lo hi _ =>
          cases lo with
          | succ _ =>
            delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
              RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
              RKind.join._sparseCasesOn_4 at hjoin
            dsimp only at hjoin; cases hjoin
          | zero =>
            cases hi with
            | succ _ =>
              delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
                RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
                RKind.join._sparseCasesOn_4 at hjoin
              dsimp only at hjoin; cases hjoin
            | zero =>
              dsimp only [RKind.join] at hjoin; cases hjoin
              dsimp only at hra
              dsimp only [RKind.le]
              refine ⟨?_, by simp [hra]⟩
              cases b₁ <;> simp
        | _ =>
          delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
            RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
            RKind.join._sparseCasesOn_4 at hjoin
          dsimp only at hjoin; cases hjoin
      | optPtr r₂ b₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]
        cases b₁ <;> cases b₂ <;> simp
      | ptr r₂ pb₂ =>
        cases pb₂ with
        | unbnd =>
          delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
            RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
            RKind.join._sparseCasesOn_4 at hjoin
          dsimp only at hjoin; cases hjoin
        | strictInReg =>
          dsimp only [RKind.join] at hjoin
          peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
          dsimp only [RKind.le]; cases b₁ <;> simp
        | bnd lo₂ sl₂ =>
          dsimp only [RKind.join] at hjoin
          peel1 hjoin => _ hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨rfl, hsl₂⟩; rcases hjoin with ⟨rfl⟩
          dsimp only [RKind.le]; cases b₁ <;> cases h0 : (sl₂ == 0) <;> simp [hsl₂, h0]
      | hdr r₂ lo₂ hi₂ _ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]
        cases b₁
        · simp
        · by_cases h0 : hi₂ == 0 <;> simp [h0]
      | optPtrOff r₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | _ =>
        delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
          RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
          RKind.join._sparseCasesOn_4 at hjoin
        dsimp only at hjoin; cases hjoin
    | optHdr r₁ o₁ =>
      cases k₂ with
      | scal s₂ =>
        cases s₂ with
        | range lo hi _ =>
          cases lo with
          | succ _ =>
            delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
              RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
              RKind.join._sparseCasesOn_4 at hjoin
            dsimp only at hjoin; cases hjoin
          | zero =>
            cases hi with
            | succ _ =>
              delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
                RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
                RKind.join._sparseCasesOn_4 at hjoin
              dsimp only at hjoin; cases hjoin
            | zero =>
              dsimp only [RKind.join] at hjoin; cases hjoin
              dsimp only at hra
              dsimp only [RKind.le]; simp [hra]
        | _ =>
          delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
            RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
            RKind.join._sparseCasesOn_4 at hjoin
          dsimp only at hjoin; cases hjoin
      | optHdr r₂ o₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨rfl, rfl⟩; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | hdr r₂ lo₂ hi₂ _ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | optPtrOff r₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | _ =>
        delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
          RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
          RKind.join._sparseCasesOn_4 at hjoin
        dsimp only at hjoin; cases hjoin
    | optPtrOff r₁ =>
      cases k₂ with
      | scal _ =>
        dsimp only [RKind.join] at hjoin; cases hjoin
        dsimp only at hra
        dsimp only [RKind.le]; simp [hra]
      | optPtr r₂ _ | optHdr r₂ _ | ptr r₂ _ | hdr r₂ _ _ _ | optPtrOff r₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | _ =>
        delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
          RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
          RKind.join._sparseCasesOn_4 at hjoin
        dsimp only at hjoin; cases hjoin
    | wrapLimit r₁ =>
      cases k₂ with
      | wrapLimit r₂ =>
        dsimp only [RKind.join] at hjoin
        peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
        dsimp only [RKind.le]; simp
      | _ =>
        delta RKind.join RKind.join.match_1 RKind.join._sparseCasesOn_1
          RKind.join._sparseCasesOn_2 RKind.join._sparseCasesOn_3
          RKind.join._sparseCasesOn_4 at hjoin
        dsimp only at hjoin; cases hjoin

namespace DetGrind
attribute [scoped grind =]
  VarInfo.ofKind
  bv64_shift_add bv64_add_delta_sub_delta
  int_ofBytes_eq_nat nat_ofBytes_toBytes_bits loadVal_storeMem_self_i64
attribute [scoped grind →]
  ScalRel.le_sound PtrBndRel.le_sound ValRel.le_sound
  valRel_bits64_of_nonScal
end DetGrind

end

end LeanQbe.T
