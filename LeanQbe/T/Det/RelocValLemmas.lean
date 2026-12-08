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
  unfold ScalInfo.join
  split
  · exact range_le_join_left _ _ _ _ _ _
  all_goals (try split) <;> simp [ScalInfo.le] <;> try omega

private theorem ScalInfo.le_join_right (s₁ s₂ : ScalInfo) : s₂.le (s₁.join s₂) = true := by
  unfold ScalInfo.join
  split
  · exact range_le_join_right _ _ _ _ _ _
  all_goals (try split) <;> simp_all [ScalInfo.le] <;> try omega

private theorem PtrBnd.le_join_left (pb₁ pb₂ : PtrBnd) : pb₁.le (pb₁.join pb₂) = true := by
  unfold PtrBnd.join; split <;> (try dsimp only) <;> (try split) <;> simp_all [PtrBnd.le] <;>
    try omega

private theorem PtrBnd.le_join_right (pb₁ pb₂ : PtrBnd) : pb₂.le (pb₁.join pb₂) = true := by
  unfold PtrBnd.join; split <;> (try dsimp only) <;> (try split) <;> simp_all [PtrBnd.le] <;>
    try omega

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
  cases k <;> try cases hns
  all_goals cases t with
    | bits n => if hn : n = 64 then exact hn ▸ rfl else simp [ValRel, hn] at h
    | _ => simp [ValRel] at h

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
  unfold ScalInfo.le at hle
  split at hle <;> try cases hle
  · trivial
  · next lo₁ hi₁ st₁ lo₂ hi₂ st₂ =>
    cases t with
    | bits n =>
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
  all_goals
    try simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
    unfold ScalRel at h ⊢; split at h <;> simp_all <;> try omega

theorem PtrBndRel.le_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    {pb₁ pb₂ : PtrBnd} (hle : pb₁.le pb₂ = true) {v₁ v₂ : BitVec 64}
    (h : PtrBndRel cfg ρ₁ ρ₂ r pb₁ v₁ v₂) :
    PtrBndRel cfg ρ₁ ρ₂ r pb₂ v₁ v₂ := by
  unfold PtrBnd.le at hle
  split at hle <;> try cases hle
  · cases pb₁ with
    | unbnd => exact h
    | bnd _ _ =>
      rcases h with ⟨hr, _, off, _, _, rfl, rfl⟩
      exact ⟨hr, (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm⟩
    | strictInReg =>
      rcases h with ⟨hr, off, _, rfl, rfl⟩
      exact ⟨hr, (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm⟩
  · exact h
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
    rcases hle with ⟨rfl, hsl2⟩; rcases h with ⟨hr, off, hoff, rfl, rfl⟩
    exact ⟨hr, hsl2, off, Nat.zero_le _, by omega, rfl, rfl⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
    rcases hle with ⟨⟨hlo, hsl⟩, hsl2⟩; rcases h with ⟨hr, _, off, hoff_lo, hoff_hi, rfl, rfl⟩
    exact ⟨hr, hsl2, off, by omega, by omega, rfl, rfl⟩

theorem ValRel.le_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {k₁ k₂ : RKind} {t : Ty}
    (hle : k₁.le cfg t k₂ = true) {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k₁ t v₁ v₂) :
    ValRel cfg ρ₁ ρ₂ k₂ t v₁ v₂ := by
  by_cases hns : k₁.isScal = false
  · obtain rfl := valRel_bits64_of_nonScal hns h
    unfold RKind.le at hle
    split at hle <;> try cases hle
    · cases hns
    · simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, hb⟩
      exact PtrBndRel.le_sound hb h
    · next r₁ lo₁ hi₁ s₁ r₂ lo₂ hi₂ s₂ =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨⟨⟨rfl, hlo'⟩, hhi'⟩, hst⟩
      rcases h with ⟨hr, off, hlo, hhi, hdvd, hoff_sl, rfl, rfl⟩
      refine ⟨hr, off, by omega, by omega, ?_, hoff_sl, rfl, rfl⟩
      rcases hst with (rfl | ⟨⟨rfl, rfl⟩, rfl | rfl⟩) | ⟨⟨hgt, hm1⟩, hm2⟩
      · exact Nat.one_dvd _
      · exact hdvd
      · rw [show off = lo₁ by omega, Nat.sub_self]; exact Nat.dvd_refl 0
      · exact dvd_step_lift hlo' hlo hdvd ⟨hgt, hm1, hm2⟩
    · simp only [beq_iff_eq] at hle; subst hle
      rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
      exact ⟨hr, (bv64_shift_add _ _ _).symm⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨⟨⟨rfl, _⟩, _⟩, hsl2⟩
      rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
      exact ⟨hr, hsl2, off, by omega, by omega, rfl, rfl⟩
    · simp only [beq_iff_eq] at hle; subst hle
      rcases h with ⟨hr, off, _, _, _, hsl, rfl, rfl⟩
      exact ⟨hr, Or.inr ⟨off, by simpa using hsl, rfl, rfl⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, rfl⟩
      rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
      exact ⟨hr, Or.inr ⟨off, by simp; omega, rfl, rfl⟩⟩
    · next r₁ lo₁ hi₁ _ r₂ off₂ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨⟨rfl, rfl⟩, hhi_eq⟩
      rcases h with ⟨hr, off, hlo, hhi, _, hsl, rfl, rfl⟩
      obtain rfl : off = lo₁ := by omega
      exact ⟨hr, Or.inr ⟨hsl, rfl, rfl⟩⟩
    · simp only [beq_iff_eq] at hle; subst hle
      rcases h with ⟨hr, off, _, _, _, _, rfl, rfl⟩
      exact ⟨hr, Or.inr (bv64_shift_add _ _ _).symm⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, _⟩; rcases h with ⟨hr, _, off, _, hoff, rfl, rfl⟩
      exact ⟨hr, Or.inr ⟨off, by simp; omega, rfl, rfl⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, rfl⟩
      rcases h with ⟨hr, _, off, _, hoff, rfl, rfl⟩
      exact ⟨hr, Or.inr ⟨off, by simpa using hoff, rfl, rfl⟩⟩
    · simp only [beq_iff_eq] at hle; subst hle; rcases h with ⟨hr, off, hoff, rfl, rfl⟩
      exact ⟨hr, Or.inr ⟨off, by split <;> omega, rfl, rfl⟩⟩
    · simp only [beq_iff_eq] at hle; subst hle
      have hu := PtrBndRel.le_sound (pb₂ := .unbnd) rfl h; exact ⟨hu.1, Or.inr hu.2⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hle
      rcases hle with ⟨rfl, hb⟩; rcases h with ⟨hr, h0 | ⟨off, hoff, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl h0⟩
      · exact ⟨hr, Or.inr ⟨off, by split at hoff <;> split <;> simp_all <;> omega, rfl, rfl⟩⟩
    · simp only [beq_iff_eq] at hle; subst hle
      rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl rfl⟩
      · exact ⟨hr, Or.inr (bv64_shift_add _ _ _).symm⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, rfl⟩; exact h
    · simp only [beq_iff_eq] at hle; subst hle; rcases h with ⟨hr, h0 | ⟨hoff, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl h0⟩
      · exact ⟨hr, Or.inr ⟨_, by simpa using hoff, rfl, rfl⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hle; rcases hle with ⟨rfl, rfl⟩
      rcases h with ⟨hr, h0 | ⟨_, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl h0⟩
      · exact ⟨hr, Or.inr ⟨0, by simp, rfl, rfl⟩⟩
    · simp only [beq_iff_eq] at hle; subst hle; rcases h with ⟨hr, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
      · exact ⟨hr, Or.inl rfl⟩
      · exact ⟨hr, Or.inr (bv64_shift_add _ _ _).symm⟩
    · simp only [beq_iff_eq] at hle; subst hle; exact h
    · cases hns
    · cases hns
    · cases hns
    · simp only [beq_iff_eq] at hle; subst hle; exact h
  · cases k₁ with
    | scal s₁ =>
      cases k₂ with
      | scal s₂ => exact ⟨h.1, ScalRel.le_sound hle h.2⟩
      | optPtr r₂ _ | optHdr r₂ _ =>
        cases s₁ <;> try cases hle
        next lo hi _ =>
          cases lo <;> try cases hle
          cases hi <;> try cases hle
          simp only [RKind.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
          rcases hle with ⟨rfl, hr₂⟩; rcases h with ⟨rfl, _, hhi, _⟩
          have h0 : v₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
          exact ⟨hr₂, Or.inl ⟨h0, h0⟩⟩
      | optPtrOff r₂ =>
        simp only [RKind.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
        rcases hle with ⟨rfl, hr₂⟩; exact ⟨hr₂, Or.inl h.1⟩
      | _ => cases hle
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
    have h1 := PtrBnd.le_join_left (.bnd lo hi) b₂
    cases hj : (PtrBnd.bnd lo hi).join b₂ <;> simp_all [PtrBnd.le, RKind.le]
  · simp only [hsl, ↓reduceIte]
    have h1 := PtrBnd.le_join_left .unbnd b₂
    cases hj : PtrBnd.unbnd.join b₂ <;> simp_all [PtrBnd.le, RKind.le]

private theorem hdr_le_ptr_join_right (cfg : RelocCfg) (r lo hi st : Nat) (b₁ : PtrBnd) :
    (RKind.hdr r lo hi st).le cfg i64
      (.ptr r (b₁.join (if hi ≤ relocSlack then PtrBnd.bnd lo hi else .unbnd))) = true := by
  by_cases hsl : hi ≤ relocSlack
  · simp only [hsl, ↓reduceIte]
    have h1 := PtrBnd.le_join_right b₁ (.bnd lo hi)
    cases hj : b₁.join (.bnd lo hi) <;> simp_all [PtrBnd.le, RKind.le]
  · simp only [hsl, ↓reduceIte]
    have h1 := PtrBnd.le_join_right b₁ .unbnd
    cases hj : b₁.join .unbnd <;> simp_all [PtrBnd.le, RKind.le]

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
    have hi64 : (i64 == i64) = true := rfl
    have hhdr_opt (r₁ lo hi st r₂) (b : Bool) :
        (RKind.hdr r₁ lo hi st).le cfg i64 (.optPtr r₂ b) = (r₁ == r₂ && (!b || hi == 0)) := by
      cases b <;> simp [RKind.le]
    have hptr_opt (r₁ lo sl r₂) (b : Bool) :
        (RKind.ptr r₁ (.bnd lo sl)).le cfg i64 (.optPtr r₂ b) =
          (r₁ == r₂ && if b then sl == 0 else decide (sl ≤ relocSlack)) := by
      cases b <;> simp [RKind.le]
    suffices hle : k₁.le cfg i64 k = true ∧ k₂.le cfg i64 k = true from
      ⟨ValRel.le_sound hle.1 ha, ValRel.le_sound hle.2 hb⟩
    unfold RKind.join at hjoin
    split at hjoin <;> try cases hjoin
    all_goals (simp at hra hrb; try clear ha hb hscal)
    · exact ⟨ScalInfo.le_join_left _ _, ScalInfo.le_join_right _ _⟩
    · peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
      exact ⟨by simp [RKind.le, PtrBnd.le_join_left], by simp [RKind.le, PtrBnd.le_join_right]⟩
    · next r₁ lo₁ hi₁ s₁ r₂ lo₂ hi₂ s₂ =>
      peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
      have h1 := range_le_join_left lo₁ hi₁ s₁ lo₂ hi₂ s₂
      have h2 := range_le_join_right lo₁ hi₁ s₁ lo₂ hi₂ s₂
      dsimp only [ScalInfo.le] at h1 h2
      dsimp only [RKind.le]; simp only [beq_self_eq_true, Bool.true_and]; exact ⟨h1, h2⟩
    · peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
      exact ⟨hdr_le_ptr_join cfg _ _ _ _ _, by simp [RKind.le, PtrBnd.le_join_right]⟩
    · peel1 hjoin => _ hr; simp only [beq_iff_eq] at hr; subst hr; rcases hjoin with ⟨rfl⟩
      exact ⟨by simp [RKind.le, PtrBnd.le_join_left], hdr_le_ptr_join_right cfg _ _ _ _ _⟩
    all_goals
      try (peel_det hjoin; rcases hjoin with ⟨rfl⟩)
      (try rw [hhdr_opt]); (try rw [hptr_opt]); dsimp only [RKind.le]; grind

namespace DetGrind
attribute [scoped grind =]
  ScalInfo.le PtrBnd.le RKind.le ScalInfo.join PtrBnd.join RKind.join
  RKind.ofCellKind RKind.isScal RKind.isTransitive VarInfo.ofKind
  bv64_shift_add bv64_add_delta_sub_delta
  int_ofBytes_eq_nat nat_ofBytes_toBytes_bits loadVal_storeMem_self_i64
attribute [scoped grind →]
  ScalRel.le_sound PtrBndRel.le_sound ValRel.le_sound
  valRel_bits64_of_nonScal
end DetGrind

end

end LeanQbe.T
