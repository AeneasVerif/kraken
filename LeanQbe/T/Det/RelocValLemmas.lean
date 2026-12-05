/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck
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
  rw [BitVec.sub_eq_add_neg]
  calc b1 + off + (b2 + -b1) = (b1 + -b1) + (b2 + off) := by ac_rfl
    _ = 0#64 + (b2 + off) := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
    _ = b2 + off := BitVec.zero_add _

theorem bv64_add_delta_sub_delta (x d : BitVec 64) : (x + d) - d = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
    BitVec.sub_self, BitVec.add_zero]

private theorem dvd_step_lift {x lo₁ lo₂ s₁ s₂ : Nat}
    (hlo : lo₂ ≤ lo₁) (hx : lo₁ ≤ x) (h1 : s₁ ∣ (x - lo₁))
    (hs : s₂ > 0 ∧ s₁ % s₂ = 0 ∧ (lo₁ - lo₂) % s₂ = 0) :
    s₂ ∣ (x - lo₂) := by
  have hd1 : s₂ ∣ s₁ := Nat.dvd_of_mod_eq_zero hs.2.1
  have hd2 : s₂ ∣ (lo₁ - lo₂) := Nat.dvd_of_mod_eq_zero hs.2.2
  have heq : x - lo₂ = (x - lo₁) + (lo₁ - lo₂) := by omega
  rw [heq]
  exact Nat.dvd_add (Nat.dvd_trans hd1 h1) hd2

private theorem dvd_join_left {x lo₁ lo₂ s₁ s₂ : Nat}
    (hx : lo₁ ≤ x) (h1 : s₁ ∣ (x - lo₁)) :
    Nat.gcd (Nat.gcd s₁ s₂) (if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂) ∣
      (x - min lo₁ lo₂) := by
  by_cases hle : lo₁ ≤ lo₂
  · simp only [hle, ↓reduceIte, Nat.min_eq_left hle]
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) h1
  · simp only [hle, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_le hle)]
    have heq : x - lo₂ = (x - lo₁) + (lo₁ - lo₂) := by omega
    rw [heq]
    exact Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) h1)
      (Nat.gcd_dvd_right _ _)

private theorem dvd_join_right {x lo₁ lo₂ s₁ s₂ : Nat}
    (hx : lo₂ ≤ x) (h2 : s₂ ∣ (x - lo₂)) :
    Nat.gcd (Nat.gcd s₁ s₂) (if lo₁ ≤ lo₂ then lo₂ - lo₁ else lo₁ - lo₂) ∣
      (x - min lo₁ lo₂) := by
  by_cases hle : lo₁ ≤ lo₂
  · simp only [hle, ↓reduceIte, Nat.min_eq_left hle]
    have heq : x - lo₁ = (x - lo₂) + (lo₂ - lo₁) := by omega
    rw [heq]
    exact Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) h2)
      (Nat.gcd_dvd_right _ _)
  · simp only [hle, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_le hle)]
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) h2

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
          cases hm : xs.mapM id with
          | none => rw [hm] at h; cases h
          | some zs =>
            rw [hm] at h
            simp only [Option.bind_some, Option.some.injEq, List.cons.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hlen, hget⟩ := (ih zs).mp hm
            refine ⟨by omega, fun i hi => ?_⟩
            cases i with
            | zero => rfl
            | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi)
        · rintro ⟨hlen, hget⟩
          have h0 := hget 0 (Nat.zero_lt_succ _)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
          subst h0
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
  unfold loadVal at h
  rw [mem_loadInt_def] at h
  cases hbs : m.loadBytes a t.bytes with
  | none => rw [hbs] at h; simp at h
  | some bs => exact ⟨bs, rfl⟩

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
  | ptr r bnd =>
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rfl
      · exfalso; unfold ValRel at h; split at h <;> simp_all
    | bool | float _ | pair _ _ => exact h.elim
  | hdr r lo hi st =>
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rfl
      · exfalso; unfold ValRel at h; split at h <;> simp_all
    | bool | float _ | pair _ _ => exact h.elim
  | optPtr r bnd =>
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rfl
      · exfalso; unfold ValRel at h; split at h <;> simp_all
    | bool | float _ | pair _ _ => exact h.elim
  | optHdr r off =>
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rfl
      · exfalso; unfold ValRel at h; split at h <;> simp_all
    | bool | float _ | pair _ _ => exact h.elim
  | optPtrOff r =>
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rfl
      · exfalso; unfold ValRel at h; split at h <;> simp_all
    | bool | float _ | pair _ _ => exact h.elim
  | wrapLimit r =>
    cases t with
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rfl
      · exfalso; unfold ValRel at h; split at h <;> simp_all
    | bool | float _ | pair _ _ => exact h.elim

theorem ValRel.of_totalCap_of_totalFit {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (ht1 : TotalFit cfg ρ₁) (ht2 : TotalFit cfg ρ₂)
    {lo : Nat} {v : BitVec 64} (hlo : lo ≤ v.toNat) (hhi : v.toNat ≤ totalRegionSize cfg ρ₁) :
    ValRel cfg ρ₁ ρ₂ (.scal (.totalCap lo)) i64 v v := by
  refine ⟨rfl, hlo, hhi, fun r hr => ?_, fun r hr => ?_⟩
  · have := ht1 r hr; have h1 : 1 < relocSlack := by decide
    omega
  · have := ht2 r hr; rw [← totalRegionSize_eq_of_sameSize hsz] at this
    have h1 : 1 < relocSlack := by decide
    omega

theorem ScalRel.le_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {s₁ s₂ : ScalInfo}
    (hle : s₁.le s₂ = true) {t : Ty} {v : Val t} (h : ScalRel cfg ρ₁ ρ₂ s₁ t v) :
    ScalRel cfg ρ₁ ρ₂ s₂ t v := by
  cases s₁ with
  | any =>
    cases s₂ with
    | any => trivial
    | range _ _ _ | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
      cases hle
  | range lo₁ hi₁ st₁ =>
    cases s₂ with
    | any => trivial
    | range lo₂ hi₂ st₂ =>
      cases t with
      | bits n =>
        dsimp only [ScalInfo.le] at hle
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hle
        rcases hle with ⟨⟨hlo, hhi⟩, hst⟩
        rcases h with ⟨hvlo, hvhi, hvdvd⟩
        refine ⟨by omega, by omega, ?_⟩
        rcases hst with (rfl | ⟨⟨rfl, rfl⟩, rfl | rfl⟩) | ⟨⟨hgt, hm1⟩, hm2⟩
        · exact Nat.one_dvd _
        · exact hvdvd
        · have : v.toNat = lo₁ := by omega
          rw [this, Nat.sub_self]; exact Nat.dvd_refl 0
        · exact dvd_step_lift hlo hvlo hvdvd ⟨hgt, hm1, hm2⟩
      | bool | float _ | pair _ _ => trivial
    | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hle
  | regCap r₁ lo₁ =>
    cases s₂ with
    | any => trivial
    | range _ _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hle
    | regCap r₂ lo₂ =>
      dsimp only [ScalInfo.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hlo⟩
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases h with ⟨hr, hvlo, hvhi⟩
          exact ⟨hr, by omega, hvhi⟩
        · unfold ScalRel; split <;> simp_all
      | bool | float _ | pair _ _ => trivial
  | totalCap lo₁ =>
    cases s₂ with
    | any => trivial
    | range _ _ _ | regCap _ _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hle
    | totalCap lo₂ =>
      dsimp only [ScalInfo.le] at hle
      simp only [decide_eq_true_eq] at hle
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases h with ⟨hvlo, hvhi, hf1, hf2⟩
          exact ⟨by omega, hvhi, hf1, hf2⟩
        · unfold ScalRel; split <;> simp_all
      | bool | float _ | pair _ _ => trivial
  | invTotalCap =>
    cases s₂ with
    | any => trivial
    | invTotalCap => exact h
    | range _ _ _ | regCap _ _ | totalCap _ | baseCap _ _ | invBaseCap _ => cases hle
  | baseCap r₁ lo₁ =>
    cases s₂ with
    | any => trivial
    | range _ _ _ | regCap _ _ | totalCap _ | invTotalCap | invBaseCap _ => cases hle
    | baseCap r₂ lo₂ =>
      dsimp only [ScalInfo.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hlo⟩
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases h with ⟨hr, hvlo, hvhi, hf1, hf2⟩
          exact ⟨hr, by omega, hvhi, hf1, hf2⟩
        · unfold ScalRel; split <;> simp_all
      | bool | float _ | pair _ _ => trivial
  | invBaseCap r₁ =>
    cases s₂ with
    | any => trivial
    | invBaseCap r₂ =>
      dsimp only [ScalInfo.le] at hle; simp only [beq_iff_eq] at hle; subst hle; exact h
    | range _ _ _ | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ => cases hle

theorem PtrBndRel.le_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {pb₁ pb₂ : PtrBnd} (hle : pb₁.le pb₂ = true) {v₁ v₂ : BitVec 64}
    (h : PtrBndRel cfg ρ₁ ρ₂ r pb₁ v₁ v₂) :
    PtrBndRel cfg ρ₁ ρ₂ r pb₂ v₁ v₂ := by
  cases pb₁ with
  | unbnd =>
    cases pb₂ with
    | unbnd => exact h
    | bnd _ _ => cases hle
    | strictInReg => cases hle
  | bnd lo₁ sl₁ =>
    cases pb₂ with
    | unbnd =>
      rcases h with ⟨hr, _, off, _, _, rfl, rfl⟩
      exact ⟨hr, (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm⟩
    | bnd lo₂ sl₂ =>
      dsimp only [PtrBnd.le] at hle
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
      rcases hle with ⟨⟨hlo, hsl⟩, hsl2⟩
      rcases h with ⟨hr, _, off, hoff_lo, hoff_hi, rfl, rfl⟩
      exact ⟨hr, hsl2, off, by omega, by omega, rfl, rfl⟩
    | strictInReg => cases hle
  | strictInReg =>
    cases pb₂ with
    | unbnd =>
      rcases h with ⟨hr, off, _, rfl, rfl⟩
      exact ⟨hr, (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm⟩
    | bnd lo₂ sl₂ =>
      dsimp only [PtrBnd.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hsl2⟩
      rcases h with ⟨hr, off, hoff, rfl, rfl⟩
      exact ⟨hr, hsl2, off, Nat.zero_le _, by omega, rfl, rfl⟩
    | strictInReg => exact h

theorem ValRel.le_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k₁ k₂ : RKind} {t : Ty}
    (hle : k₁.le cfg t k₂ = true) {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k₁ t v₁ v₂) :
    ValRel cfg ρ₁ ρ₂ k₂ t v₁ v₂ := by
  cases k₁ with
  | scal s₁ =>
    cases k₂ with
    | scal s₂ => exact ⟨h.1, ScalRel.le_sound hle h.2⟩
    | optPtr r₂ b₂ =>
      cases s₁ with
      | range lo hi st =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            dsimp only [RKind.le] at hle
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
            rcases hle with ⟨rfl, hr₂⟩
            rcases h with ⟨rfl, _, hhi, _⟩
            have h0 : v₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            exact ⟨hr₂, Or.inl ⟨h0, h0⟩⟩
          | succ _ => cases hle
        | succ _ => cases hle
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hle
    | optHdr r₂ o₂ =>
      cases s₁ with
      | range lo hi st =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            dsimp only [RKind.le] at hle
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
            rcases hle with ⟨rfl, hr₂⟩
            rcases h with ⟨rfl, _, hhi, _⟩
            have h0 : v₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            exact ⟨hr₂, Or.inl ⟨h0, h0⟩⟩
          | succ _ => cases hle
        | succ _ => cases hle
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hle
    | optPtrOff r₂ =>
      dsimp only [RKind.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hr₂⟩
      exact ⟨hr₂, Or.inl h.1⟩
    | ptr _ _ | hdr _ _ _ _ | wrapLimit _ => cases hle
  | ptr r₁ pb₁ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    cases k₂ with
    | ptr r₂ pb₂ =>
      dsimp only [RKind.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨rfl, hb⟩
      exact PtrBndRel.le_sound hb h
    | optPtr r₂ b₂ =>
      cases pb₁ with
      | unbnd => cases b₂ <;> cases hle
      | bnd lo₁ sl₁ =>
        cases b₂ with
        | false =>
          dsimp only [RKind.le] at hle
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
          rcases hle with ⟨rfl, hsl⟩
          rcases h with ⟨hr, _, off, _, hoff, rfl, rfl⟩
          exact ⟨hr, Or.inr ⟨off, by simpa using Nat.le_trans hoff (by omega), rfl, rfl⟩⟩
        | true =>
          dsimp only [RKind.le] at hle
          simp only [Bool.and_eq_true, beq_iff_eq] at hle
          rcases hle with ⟨rfl, rfl⟩
          rcases h with ⟨hr, _, off, _, hoff, rfl, rfl⟩
          exact ⟨hr, Or.inr ⟨off, by simpa using hoff, rfl, rfl⟩⟩
      | strictInReg =>
        dsimp only [RKind.le] at hle
        simp only [beq_iff_eq] at hle; subst hle
        rcases h with ⟨hr, off, hoff, rfl, rfl⟩
        exact ⟨hr, Or.inr ⟨off, by cases b₂ <;> simp <;> omega, rfl, rfl⟩⟩
    | optPtrOff r₂ =>
      dsimp only [RKind.le] at hle
      simp only [beq_iff_eq] at hle; subst hle
      have hu := PtrBndRel.le_sound (pb₂ := .unbnd) rfl h
      exact ⟨hu.1, Or.inr hu.2⟩
    | scal _ | hdr _ _ _ _ | optHdr _ _ | wrapLimit _ => cases hle
  | hdr r₁ lo₁ hi₁ s₁ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, off, hlo, hhi, hdvd, hoff_sl, rfl, rfl⟩
    cases k₂ with
    | hdr r₂ lo₂ hi₂ s₂ =>
      dsimp only [RKind.le] at hle
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨⟨⟨rfl, hlo'⟩, hhi'⟩, hst⟩
      refine ⟨hr, off, by omega, by omega, ?_, hoff_sl, rfl, rfl⟩
      rcases hst with (rfl | ⟨⟨rfl, rfl⟩, rfl | rfl⟩) | ⟨⟨hgt, hm1⟩, hm2⟩
      · exact Nat.one_dvd _
      · exact hdvd
      · have : off = lo₁ := by omega
        rw [this, Nat.sub_self]; exact Nat.dvd_refl 0
      · exact dvd_step_lift hlo' hlo hdvd ⟨hgt, hm1, hm2⟩
    | ptr r₂ pb₂ =>
      cases pb₂ with
      | unbnd =>
        dsimp only [RKind.le] at hle; simp only [beq_iff_eq] at hle; subst hle
        exact ⟨hr, (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm⟩
      | bnd lo₂ sl₂ =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
        rcases hle with ⟨⟨⟨rfl, hlo2⟩, hhi2⟩, hsl2⟩
        exact ⟨hr, hsl2, off, by omega, by omega, rfl, rfl⟩
      | strictInReg => cases hle
    | optPtr r₂ b₂ =>
      cases b₂ with
      | false =>
        dsimp only [RKind.le] at hle; simp only [beq_iff_eq] at hle; subst hle
        exact ⟨hr, Or.inr ⟨off, by simpa using hoff_sl, rfl, rfl⟩⟩
      | true =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, beq_iff_eq] at hle
        rcases hle with ⟨rfl, rfl⟩
        exact ⟨hr, Or.inr ⟨off, by simp; omega, rfl, rfl⟩⟩
    | optHdr r₂ o₂ =>
      dsimp only [RKind.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨⟨rfl, h1⟩, h2⟩
      have hoff_eq : off = o₂ := by omega
      subst hoff_eq
      exact ⟨hr, Or.inr ⟨hoff_sl, rfl, rfl⟩⟩
    | optPtrOff r₂ =>
      dsimp only [RKind.le] at hle; simp only [beq_iff_eq] at hle; subst hle
      exact ⟨hr, Or.inr (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm⟩
    | scal _ | wrapLimit _ => cases hle
  | optPtr r₁ b₁ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    cases k₂ with
    | optPtr r₂ b₂ =>
      dsimp only [RKind.le] at hle
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hle
      rcases hle with ⟨rfl, hb⟩
      rcases h with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl h0⟩
      · refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
        cases b₁ <;> cases b₂ <;> simp at hb hoff ⊢ <;> omega
    | optPtrOff r₂ =>
      dsimp only [RKind.le] at hle; simp only [beq_iff_eq] at hle; subst hle
      rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl rfl⟩
      · exact ⟨hr, Or.inr (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm⟩
    | scal _ | ptr _ _ | hdr _ _ _ _ | optHdr _ _ | wrapLimit _ => cases hle
  | optHdr r₁ o₁ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    cases k₂ with
    | optHdr r₂ o₂ =>
      dsimp only [RKind.le] at hle
      simp only [Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨rfl, rfl⟩
      exact h
    | optPtr r₂ b₂ =>
      cases b₂ with
      | false =>
        dsimp only [RKind.le] at hle; simp only [beq_iff_eq] at hle; subst hle
        rcases h with ⟨hr, h0 | ⟨hoff, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl h0⟩
        · exact ⟨hr, Or.inr ⟨o₁, by simpa using hoff, rfl, rfl⟩⟩
      | true =>
        dsimp only [RKind.le] at hle
        simp only [Bool.and_eq_true, beq_iff_eq] at hle
        rcases hle with ⟨rfl, rfl⟩
        rcases h with ⟨hr, h0 | ⟨_, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl h0⟩
        · exact ⟨hr, Or.inr ⟨0, by simp, rfl, rfl⟩⟩
    | optPtrOff r₂ =>
      dsimp only [RKind.le] at hle; simp only [beq_iff_eq] at hle; subst hle
      rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl rfl⟩
      · exact ⟨hr, Or.inr (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 o₁)).symm⟩
    | scal _ | ptr _ _ | hdr _ _ _ _ | wrapLimit _ => cases hle
  | optPtrOff r₁ =>
    cases k₂ with
    | optPtrOff r₂ =>
      dsimp only [RKind.le] at hle; simp only [beq_iff_eq] at hle; subst hle
      exact h
    | scal _ | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | wrapLimit _ => cases hle
  | wrapLimit r₁ =>
    cases k₂ with
    | wrapLimit r₂ =>
      dsimp only [RKind.le] at hle; simp only [beq_iff_eq] at hle; subst hle
      exact h
    | scal _ | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ => cases hle

theorem ScalRel.join_left {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {s₁ s₂ : ScalInfo}
    {t : Ty} {v : Val t} (h : ScalRel cfg ρ₁ ρ₂ s₁ t v) :
    ScalRel cfg ρ₁ ρ₂ (s₁.join s₂) t v := by
  cases s₁ with
  | any => cases s₂ <;> trivial
  | range lo₁ hi₁ st₁ =>
    cases s₂ with
    | range lo₂ hi₂ st₂ =>
      cases t with
      | bits n =>
        rcases h with ⟨hlo, hhi, hdvd⟩
        exact ⟨Nat.le_trans (Nat.min_le_left _ _) hlo,
          Nat.le_trans hhi (Nat.le_max_left _ _), dvd_join_left hlo hdvd⟩
      | bool | float _ | pair _ _ => trivial
    | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
  | regCap r₁ lo₁ =>
    cases s₂ with
    | regCap r₂ lo₂ =>
      dsimp only [ScalInfo.join]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [beq_self_eq_true, ↓reduceIte]
        cases t with
        | bits n =>
          by_cases hn : n = 64
          · subst hn
            rcases h with ⟨hr1, hlo, hhi⟩
            exact ⟨hr1, Nat.le_trans (Nat.min_le_left _ _) hlo, hhi⟩
          · unfold ScalRel; split <;> simp_all
        | bool | float _ | pair _ _ => trivial
      · simp [hr, ScalRel]
    | any | range _ _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
  | totalCap lo₁ =>
    cases s₂ with
    | totalCap lo₂ =>
      dsimp only [ScalInfo.join]
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases h with ⟨hlo, hhi, hf1, hf2⟩
          exact ⟨Nat.le_trans (Nat.min_le_left _ _) hlo, hhi, hf1, hf2⟩
        · unfold ScalRel; split <;> simp_all
      | bool | float _ | pair _ _ => trivial
    | any | range _ _ _ | regCap _ _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
  | invTotalCap =>
    cases s₂ with
    | invTotalCap => exact h
    | any | range _ _ _ | regCap _ _ | totalCap _ | baseCap _ _ | invBaseCap _ => trivial
  | baseCap r₁ lo₁ =>
    cases s₂ with
    | baseCap r₂ lo₂ =>
      dsimp only [ScalInfo.join]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [beq_self_eq_true, ↓reduceIte]
        cases t with
        | bits n =>
          by_cases hn : n = 64
          · subst hn
            rcases h with ⟨hr1, hlo, hhi, hf1, hf2⟩
            exact ⟨hr1, Nat.le_trans (Nat.min_le_left _ _) hlo, hhi, hf1, hf2⟩
          · unfold ScalRel; split <;> simp_all
        | bool | float _ | pair _ _ => trivial
      · simp [hr, ScalRel]
    | any | range _ _ _ | regCap _ _ | totalCap _ | invTotalCap | invBaseCap _ => trivial
  | invBaseCap r₁ =>
    cases s₂ with
    | invBaseCap r₂ =>
      dsimp only [ScalInfo.join]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [beq_self_eq_true, ↓reduceIte]; exact h
      · simp [hr, ScalRel]
    | any | range _ _ _ | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ => trivial

theorem ScalRel.join_right {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {s₁ s₂ : ScalInfo}
    {t : Ty} {v : Val t} (h : ScalRel cfg ρ₁ ρ₂ s₂ t v) :
    ScalRel cfg ρ₁ ρ₂ (s₁.join s₂) t v := by
  cases s₁ with
  | any => cases s₂ <;> trivial
  | range lo₁ hi₁ st₁ =>
    cases s₂ with
    | range lo₂ hi₂ st₂ =>
      cases t with
      | bits n =>
        rcases h with ⟨hlo, hhi, hdvd⟩
        exact ⟨Nat.le_trans (Nat.min_le_right _ _) hlo,
          Nat.le_trans hhi (Nat.le_max_right _ _), dvd_join_right hlo hdvd⟩
      | bool | float _ | pair _ _ => trivial
    | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
  | regCap r₁ lo₁ =>
    cases s₂ with
    | regCap r₂ lo₂ =>
      dsimp only [ScalInfo.join]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [beq_self_eq_true, ↓reduceIte]
        cases t with
        | bits n =>
          by_cases hn : n = 64
          · subst hn
            rcases h with ⟨hr1, hlo, hhi⟩
            exact ⟨hr1, Nat.le_trans (Nat.min_le_right _ _) hlo, hhi⟩
          · unfold ScalRel; split <;> simp_all
        | bool | float _ | pair _ _ => trivial
      · simp [hr, ScalRel]
    | any | range _ _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
  | totalCap lo₁ =>
    cases s₂ with
    | totalCap lo₂ =>
      dsimp only [ScalInfo.join]
      cases t with
      | bits n =>
        by_cases hn : n = 64
        · subst hn
          rcases h with ⟨hlo, hhi, hf1, hf2⟩
          exact ⟨Nat.le_trans (Nat.min_le_right _ _) hlo, hhi, hf1, hf2⟩
        · unfold ScalRel; split <;> simp_all
      | bool | float _ | pair _ _ => trivial
    | any | range _ _ _ | regCap _ _ | invTotalCap | baseCap _ _ | invBaseCap _ => trivial
  | invTotalCap =>
    cases s₂ with
    | invTotalCap => exact h
    | any | range _ _ _ | regCap _ _ | totalCap _ | baseCap _ _ | invBaseCap _ => trivial
  | baseCap r₁ lo₁ =>
    cases s₂ with
    | baseCap r₂ lo₂ =>
      dsimp only [ScalInfo.join]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [beq_self_eq_true, ↓reduceIte]
        cases t with
        | bits n =>
          by_cases hn : n = 64
          · subst hn
            rcases h with ⟨hr1, hlo, hhi, hf1, hf2⟩
            exact ⟨hr1, Nat.le_trans (Nat.min_le_right _ _) hlo, hhi, hf1, hf2⟩
          · unfold ScalRel; split <;> simp_all
        | bool | float _ | pair _ _ => trivial
      · simp [hr, ScalRel]
    | any | range _ _ _ | regCap _ _ | totalCap _ | invTotalCap | invBaseCap _ => trivial
  | invBaseCap r₁ =>
    cases s₂ with
    | invBaseCap r₂ =>
      dsimp only [ScalInfo.join]
      by_cases hr : r₁ = r₂
      · subst hr; simp only [beq_self_eq_true, ↓reduceIte]; exact h
      · simp [hr, ScalRel]
    | any | range _ _ _ | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ => trivial

theorem PtrBndRel.join_left {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {pb₁ pb₂ : PtrBnd} {v₁ v₂ : BitVec 64} (h : PtrBndRel cfg ρ₁ ρ₂ r pb₁ v₁ v₂) :
    PtrBndRel cfg ρ₁ ρ₂ r (pb₁.join pb₂) v₁ v₂ := by
  cases pb₁ with
  | unbnd => cases pb₂ <;> exact h
  | bnd lo₁ sl₁ =>
    cases pb₂ with
    | unbnd => exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h
    | strictInReg =>
      dsimp only [PtrBnd.join]
      split
      · next hsl =>
        rcases h with ⟨hr, _, off, _, hoff, rfl, rfl⟩
        exact ⟨hr, hsl, off, Nat.zero_le _, hoff, rfl, rfl⟩
      · exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h
    | bnd lo₂ sl₂ =>
      dsimp only [PtrBnd.join]
      split
      · next hsl =>
        rcases h with ⟨hr, _, off, hlo, hoff, rfl, rfl⟩
        exact ⟨hr, hsl, off, Nat.le_trans (Nat.min_le_left _ _) hlo, by omega, rfl, rfl⟩
      · exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h
  | strictInReg =>
    cases pb₂ with
    | unbnd => exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h
    | strictInReg => exact h
    | bnd lo₂ sl₂ =>
      dsimp only [PtrBnd.join]
      split
      · next hsl =>
        rcases h with ⟨hr, off, hoff, rfl, rfl⟩
        exact ⟨hr, hsl, off, Nat.zero_le _, by omega, rfl, rfl⟩
      · exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h

theorem PtrBndRel.join_right {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {pb₁ pb₂ : PtrBnd} {v₁ v₂ : BitVec 64} (h : PtrBndRel cfg ρ₁ ρ₂ r pb₂ v₁ v₂) :
    PtrBndRel cfg ρ₁ ρ₂ r (pb₁.join pb₂) v₁ v₂ := by
  cases pb₁ with
  | unbnd => exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h
  | bnd lo₁ sl₁ =>
    cases pb₂ with
    | unbnd => exact h
    | strictInReg =>
      dsimp only [PtrBnd.join]
      split
      · next hsl =>
        rcases h with ⟨hr, off, hoff, rfl, rfl⟩
        exact ⟨hr, hsl, off, Nat.zero_le _, by omega, rfl, rfl⟩
      · exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h
    | bnd lo₂ sl₂ =>
      dsimp only [PtrBnd.join]
      split
      · next hsl =>
        rcases h with ⟨hr, _, off, hlo, hoff, rfl, rfl⟩
        exact ⟨hr, hsl, off, Nat.le_trans (Nat.min_le_right _ _) hlo, by omega, rfl, rfl⟩
      · exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h
  | strictInReg =>
    cases pb₂ with
    | unbnd => exact h
    | strictInReg => exact h
    | bnd lo₂ sl₂ =>
      dsimp only [PtrBnd.join]
      split
      · next hsl =>
        rcases h with ⟨hr, _, off, _, hoff, rfl, rfl⟩
        exact ⟨hr, hsl, off, Nat.zero_le _, hoff, rfl, rfl⟩
      · exact PtrBndRel.le_sound (pb₂ := .unbnd) rfl h

theorem ValRel.join_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k₁ k₂ k : RKind}
    (hjoin : k₁.join k₂ = some k) {t : Ty} {x₁ x₂ y₁ y₂ : Val t}
    (ha : ValRel cfg ρ₁ ρ₂ k₁ t x₁ x₂) (hb : ValRel cfg ρ₁ ρ₂ k₂ t y₁ y₂) :
    ValRel cfg ρ₁ ρ₂ k t x₁ x₂ ∧ ValRel cfg ρ₁ ρ₂ k t y₁ y₂ := by
  cases k₁ with
  | scal s₁ =>
    cases k₂ with
    | scal s₂ =>
      cases hjoin
      exact ⟨⟨ha.1, ScalRel.join_left ha.2⟩, ⟨hb.1, ScalRel.join_right hb.2⟩⟩
    | optPtr r₂ b₂ =>
      cases s₁ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            cases hjoin
            have ht : t = i64 := valRel_bits64_of_nonScal rfl hb
            subst ht
            rcases ha with ⟨rfl, _, hhi, _⟩
            have h0 : x₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            exact ⟨⟨hb.1, Or.inl ⟨h0, h0⟩⟩, hb⟩
          | succ _ => cases hjoin
        | succ _ => cases hjoin
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hjoin
    | optHdr r₂ o₂ =>
      cases s₁ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            cases hjoin
            have ht : t = i64 := valRel_bits64_of_nonScal rfl hb
            subst ht
            rcases ha with ⟨rfl, _, hhi, _⟩
            have h0 : x₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            exact ⟨⟨hb.1, Or.inl ⟨h0, h0⟩⟩, hb⟩
          | succ _ => cases hjoin
        | succ _ => cases hjoin
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hjoin
    | optPtrOff r₂ =>
      cases hjoin
      have ht : t = i64 := valRel_bits64_of_nonScal rfl hb
      subst ht
      exact ⟨⟨hb.1, Or.inl ha.1⟩, hb⟩
    | ptr _ _ | hdr _ _ _ _ | wrapLimit _ => cases hjoin
  | ptr r₁ pb₁ =>
    have ht : t = i64 := valRel_bits64_of_nonScal rfl ha
    subst ht
    cases k₂ with
    | ptr r₂ pb₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        exact ⟨PtrBndRel.join_left ha, PtrBndRel.join_right hb⟩
      · cases hjoin
    | hdr r₂ lo₂ hi₂ s₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        have hb' : PtrBndRel cfg ρ₁ ρ₂ r₁
            (if hi₂ ≤ relocSlack then .bnd lo₂ hi₂ else .unbnd) y₁ y₂ := by
          rcases hb with ⟨hr, off, hlo, hhi, _, _, rfl, rfl⟩
          split
          · next hsl => exact ⟨hr, hsl, off, hlo, by omega, rfl, rfl⟩
          · exact ⟨hr, (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm⟩
        exact ⟨PtrBndRel.join_left ha, PtrBndRel.join_right hb'⟩
      · cases hjoin
    | optPtr r₂ b₂ =>
      cases pb₁ with
      | unbnd => cases hjoin
      | strictInReg =>
        dsimp only [RKind.join] at hjoin
        split at hjoin
        · next hr =>
          simp only [beq_iff_eq] at hr; subst hr; cases hjoin
          rcases ha with ⟨hr, off, hoff, rfl, rfl⟩
          exact ⟨⟨hr, Or.inr ⟨off, by cases b₂ <;> simp <;> omega, rfl, rfl⟩⟩, hb⟩
        · cases hjoin
      | bnd lo₁ sl₁ =>
        dsimp only [RKind.join] at hjoin
        split at hjoin
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hsl1⟩; cases hjoin
          constructor
          · rcases ha with ⟨hr, _, off, _, hoff, rfl, rfl⟩
            refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
            cases b₂ <;> by_cases hs0 : sl₁ = 0 <;> simp [hs0] <;> omega
          · rcases hb with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
            · exact ⟨hr, Or.inl h0⟩
            · refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
              cases b₂ <;> by_cases hs0 : sl₁ = 0 <;> simp [hs0] at hoff ⊢ <;> omega
        · cases hjoin
    | optPtrOff r₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        have hu := PtrBndRel.le_sound (pb₂ := .unbnd) rfl ha
        exact ⟨⟨hu.1, Or.inr hu.2⟩, hb⟩
      · cases hjoin
    | scal _ | optHdr _ _ | wrapLimit _ => cases hjoin
  | hdr r₁ lo₁ hi₁ s₁ =>
    have ht : t = i64 := valRel_bits64_of_nonScal rfl ha
    subst ht
    cases k₂ with
    | hdr r₂ lo₂ hi₂ s₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        rcases ha with ⟨hr, o₁, hlo1, hhi1, hd1, hsl1, rfl, rfl⟩
        rcases hb with ⟨_, o₂, hlo2, hhi2, hd2, hsl2, rfl, rfl⟩
        refine ⟨⟨hr, o₁, Nat.le_trans (Nat.min_le_left _ _) hlo1,
          Nat.le_trans hhi1 (Nat.le_max_left _ _), dvd_join_left hlo1 hd1, hsl1, rfl, rfl⟩,
          ⟨hr, o₂, Nat.le_trans (Nat.min_le_right _ _) hlo2,
          Nat.le_trans hhi2 (Nat.le_max_right _ _), dvd_join_right hlo2 hd2, hsl2, rfl, rfl⟩⟩
      · cases hjoin
    | ptr r₂ pb₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        have ha' : PtrBndRel cfg ρ₁ ρ₂ r₁
            (if hi₁ ≤ relocSlack then .bnd lo₁ hi₁ else .unbnd) x₁ x₂ := by
          rcases ha with ⟨hr, off, hlo, hhi, _, _, rfl, rfl⟩
          split
          · next hsl => exact ⟨hr, hsl, off, hlo, by omega, rfl, rfl⟩
          · exact ⟨hr, (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm⟩
        exact ⟨PtrBndRel.join_left ha', PtrBndRel.join_right hb⟩
      · cases hjoin
    | optPtr r₂ b₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        constructor
        · rcases ha with ⟨hr, off, _, hhi, _, hsl, rfl, rfl⟩
          refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
          cases b₂ <;> by_cases h0 : hi₁ = 0 <;> simp [h0] <;> omega
        · rcases hb with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl h0⟩
          · refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
            cases b₂ <;> by_cases h0 : hi₁ = 0 <;> simp [h0] at hoff ⊢ <;> omega
      · cases hjoin
    | optHdr r₂ o₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨rfl, h1⟩, h2⟩; cases hjoin
        rcases ha with ⟨hr, off, hlo, hhi, _, hsl, rfl, rfl⟩
        have hoff_eq : off = o₂ := by omega
        subst hoff_eq
        exact ⟨⟨hr, Or.inr ⟨hsl, rfl, rfl⟩⟩, hb⟩
      · cases hjoin
    | optPtrOff r₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        rcases ha with ⟨hr, off, _, _, _, _, rfl, rfl⟩
        have hsh := (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm
        exact ⟨⟨hr, Or.inr hsh⟩, hb⟩
      · cases hjoin
    | scal _ | wrapLimit _ => cases hjoin
  | optPtr r₁ b₁ =>
    have ht : t = i64 := valRel_bits64_of_nonScal rfl ha
    subst ht
    cases k₂ with
    | optPtr r₂ b₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        constructor
        · rcases ha with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl h0⟩
          · refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
            cases b₁ <;> cases b₂ <;> simp at hoff ⊢ <;> omega
        · rcases hb with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl h0⟩
          · refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
            cases b₁ <;> cases b₂ <;> simp at hoff ⊢ <;> omega
      · cases hjoin
    | scal s₂ =>
      cases s₂ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            cases hjoin
            rcases hb with ⟨rfl, _, hhi, _⟩
            have h0 : y₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            exact ⟨ha, ⟨ha.1, Or.inl ⟨h0, h0⟩⟩⟩
          | succ _ => cases hjoin
        | succ _ => cases hjoin
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hjoin
    | ptr r₂ pb₂ =>
      cases pb₂ with
      | unbnd => cases hjoin
      | strictInReg =>
        dsimp only [RKind.join] at hjoin
        split at hjoin
        · next hr =>
          simp only [beq_iff_eq] at hr; subst hr; cases hjoin
          rcases hb with ⟨hr, off, hoff, rfl, rfl⟩
          exact ⟨ha, ⟨hr, Or.inr ⟨off, by cases b₁ <;> simp <;> omega, rfl, rfl⟩⟩⟩
        · cases hjoin
      | bnd lo₂ sl₂ =>
        dsimp only [RKind.join] at hjoin
        split at hjoin
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨rfl, hsl2⟩; cases hjoin
          constructor
          · rcases ha with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
            · exact ⟨hr, Or.inl h0⟩
            · refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
              cases b₁ <;> by_cases hs0 : sl₂ = 0 <;> simp [hs0] at hoff ⊢ <;> omega
          · rcases hb with ⟨hr, _, off, _, hoff, rfl, rfl⟩
            refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
            cases b₁ <;> by_cases hs0 : sl₂ = 0 <;> simp [hs0] <;> omega
        · cases hjoin
    | hdr r₂ _ hi₂ _ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        constructor
        · rcases ha with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
          · exact ⟨hr, Or.inl h0⟩
          · refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
            cases b₁ <;> by_cases h0 : hi₂ = 0 <;> simp [h0] at hoff ⊢ <;> omega
        · rcases hb with ⟨hr, off, _, hhi, _, hsl, rfl, rfl⟩
          refine ⟨hr, Or.inr ⟨off, ?_, rfl, rfl⟩⟩
          cases b₁ <;> by_cases h0 : hi₂ = 0 <;> simp [h0] <;> omega
      · cases hjoin
    | optPtrOff r₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        rcases ha with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
        · exact ⟨⟨hr, Or.inl rfl⟩, hb⟩
        · have hsh := (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm
          exact ⟨⟨hr, Or.inr hsh⟩, hb⟩
      · cases hjoin
    | optHdr _ _ | wrapLimit _ => cases hjoin
  | optHdr r₁ o₁ =>
    have ht : t = i64 := valRel_bits64_of_nonScal rfl ha
    subst ht
    cases k₂ with
    | optHdr r₂ o₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨rfl, rfl⟩; cases hjoin
        exact ⟨ha, hb⟩
      · cases hjoin
    | scal s₂ =>
      cases s₂ with
      | range lo hi _ =>
        cases lo with
        | zero =>
          cases hi with
          | zero =>
            cases hjoin
            rcases hb with ⟨rfl, _, hhi, _⟩
            have h0 : y₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
            exact ⟨ha, ⟨ha.1, Or.inl ⟨h0, h0⟩⟩⟩
          | succ _ => cases hjoin
        | succ _ => cases hjoin
      | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hjoin
    | hdr r₂ lo₂ hi₂ _ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨rfl, h1⟩, h2⟩; cases hjoin
        rcases hb with ⟨hr, off, hlo, hhi, _, hsl, rfl, rfl⟩
        have hoff_eq : off = o₁ := by omega
        subst hoff_eq
        exact ⟨ha, ⟨hr, Or.inr ⟨hsl, rfl, rfl⟩⟩⟩
      · cases hjoin
    | optPtrOff r₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        rcases ha with ⟨hr, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
        · exact ⟨⟨hr, Or.inl rfl⟩, hb⟩
        · have hsh := (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 o₁)).symm
          exact ⟨⟨hr, Or.inr hsh⟩, hb⟩
      · cases hjoin
    | ptr _ _ | optPtr _ _ | wrapLimit _ => cases hjoin
  | optPtrOff r₁ =>
    have ht : t = i64 := valRel_bits64_of_nonScal rfl ha
    subst ht
    cases k₂ with
    | optPtrOff r₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr => simp only [beq_iff_eq] at hr; subst hr; cases hjoin; exact ⟨ha, hb⟩
      · cases hjoin
    | optPtr r₂ _ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        rcases hb with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
        · exact ⟨ha, ⟨hr, Or.inl rfl⟩⟩
        · have hsh := (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm
          exact ⟨ha, ⟨hr, Or.inr hsh⟩⟩
      · cases hjoin
    | optHdr r₂ o₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        rcases hb with ⟨hr, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
        · exact ⟨ha, ⟨hr, Or.inl rfl⟩⟩
        · have hsh := (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 o₂)).symm
          exact ⟨ha, ⟨hr, Or.inr hsh⟩⟩
      · cases hjoin
    | ptr r₂ _ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        have hu := PtrBndRel.le_sound (pb₂ := .unbnd) rfl hb
        exact ⟨ha, ⟨hu.1, Or.inr hu.2⟩⟩
      · cases hjoin
    | hdr r₂ _ _ _ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr =>
        simp only [beq_iff_eq] at hr; subst hr; cases hjoin
        rcases hb with ⟨hr, off, _, _, _, _, rfl, rfl⟩
        have hsh := (bv64_shift_add (ρ₁.base r₁) (ρ₂.base r₁) (BitVec.ofNat 64 off)).symm
        exact ⟨ha, ⟨hr, Or.inr hsh⟩⟩
      · cases hjoin
    | scal _ =>
      cases hjoin
      exact ⟨ha, ⟨ha.1, Or.inl hb.1⟩⟩
    | wrapLimit _ => cases hjoin
  | wrapLimit r₁ =>
    have ht : t = i64 := valRel_bits64_of_nonScal rfl ha
    subst ht
    cases k₂ with
    | wrapLimit r₂ =>
      dsimp only [RKind.join] at hjoin
      split at hjoin
      · next hr => simp only [beq_iff_eq] at hr; subst hr; cases hjoin; exact ⟨ha, hb⟩
      · cases hjoin
    | scal _ | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ => cases hjoin

end

end LeanQbe.T
