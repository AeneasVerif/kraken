/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Memory Load/Store Relocation Soundness (`SingleFile/UnivNativeBinSlabIndepMem`)

100% architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`) soundness of zero-slack load/store address checks over `Kraken.Mem 64`:
- `zs_loadVal_hdr_isSome` & `zs_loadInt_hdr_isSome`: mapped-address transfer on `.hdr` under
  `ZSValidPair` alone.
- `zs_load_reloc_hdr_sound` & `zs_store_reloc_hdr_sound`: `ZSValidPair` header-only load/store
  soundness (`0` `ZSGoodPair` hypothesis).
- `zs_load_reloc_sound` & `zs_store_reloc_sound`: full `ZSGoodPair` load/store soundness covering
  `.hdr`, `.ptr (.tail h hi)` (no-wrap-back scalar tail), `.ptr`, `.optPtr`, and `.optPtrOff`.
- `zs_applyAddrRef_sound`: post-dereference address refinement on `ZSEnvRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivNativeBinSlabIndepMem leaked arch imports: {arch.toList}"

public section

/-! ## 1. Self-Contained `Kraken.Mem 64` Load / Store Helpers -/

private theorem zs_mapM_id_getElem?_iff {α : Type _} :
    ∀ {xs : List (Option α)} {ys : List α},
      xs.mapM id = some ys ↔ xs.length = ys.length ∧ ∀ i < xs.length, xs[i]? = some (ys[i]?)
  | [], [] => ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
  | [], _ :: _ => by
      constructor
      · intro h; cases h
      · intro h; cases h.1
  | none :: _, ys => by
      constructor
      · intro h; simp [List.mapM_cons] at h
      · intro ⟨hlen, hget⟩
        cases ys with
        | nil => simp at hlen
        | cons _ _ => have h0 := hget 0 (Nat.zero_lt_succ _); cases h0
  | some x :: xs, [] => by
      constructor
      · intro h
        simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some] at h
        cases htl : xs.mapM id with
        | none => rw [htl] at h; cases h
        | some tl => rw [htl] at h; cases h
      · intro ⟨h, _⟩; cases h
  | some x :: xs, y :: ys => by
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some, List.length_cons]
      constructor
      · intro h
        cases htl : xs.mapM id with
        | none => rw [htl] at h; cases h
        | some tl =>
          rw [htl] at h; simp only [Option.pure_def, Option.bind_some, Option.some.injEq,
            List.cons.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hlen, hget⟩ := (zs_mapM_id_getElem?_iff (xs := xs) (ys := tl)).mp htl
          refine ⟨by omega, fun i hi => ?_⟩
          cases i with
          | zero => rfl
          | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hlen, hget⟩
        have h0 := hget 0 (Nat.zero_lt_succ _)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
        have htl : xs.mapM id = some ys :=
          (zs_mapM_id_getElem?_iff (xs := xs) (ys := ys)).mpr
            ⟨by omega, fun j hj => hget (j + 1) (Nat.succ_lt_succ hj)⟩
        rw [htl]; rfl

theorem zs_loadBytes_eq_some_iff {m : Mem 64} {a : BitVec 64} {n : Nat} {bs : List UInt8} :
    m.loadBytes a n = some bs ↔
      bs.length = n ∧ ∀ i < n, m.get? (a + BitVec.ofNat 64 i) = bs[i]? := by
  rw [mem_loadBytes_def, zs_mapM_id_getElem?_iff]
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

theorem zs_loadBytes_isSome_iff {m : Mem 64} {a : BitVec 64} {n : Nat} :
    (m.loadBytes a n).isSome ↔ ∀ i < n, (m.get? (a + BitVec.ofNat 64 i)).isSome := by
  constructor
  · intro h i hi
    rcases Option.isSome_iff_exists.mp h with ⟨bs, hbs⟩
    obtain ⟨hlen, hget⟩ := zs_loadBytes_eq_some_iff.mp hbs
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
        · rw [List.getElem?_append_left (by omega)]; exact hget i hik
        · have heq : i = k := by omega
          subst heq; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; exact hb
    obtain ⟨bs, hlen, hget⟩ := haux n (Nat.le_refl n)
    exact ⟨bs, zs_loadBytes_eq_some_iff.mpr ⟨hlen, hget⟩⟩

theorem zs_loadBytes_congr {m₁ m₂ : Mem 64} {a₁ a₂ : BitVec 64} {n : Nat}
    (h : ∀ i < n, m₁.get? (a₁ + BitVec.ofNat 64 i) = m₂.get? (a₂ + BitVec.ofNat 64 i)) :
    m₁.loadBytes a₁ n = m₂.loadBytes a₂ n := by
  rw [mem_loadBytes_def, mem_loadBytes_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem zs_loadVal_congr {m₁ m₂ : Mem 64} {t : Ty} {a₁ a₂ : BitVec 64}
    (h : ∀ i < t.bytes, m₁.get? (a₁ + BitVec.ofNat 64 i) = m₂.get? (a₂ + BitVec.ofNat 64 i)) :
    loadVal m₁ t a₁ = loadVal m₂ t a₂ := by
  unfold loadVal
  rw [mem_loadInt_def, mem_loadInt_def, zs_loadBytes_congr h]

theorem zs_loadVal_some_loadBytes {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : loadVal m t a = some v) :
    ∃ bs, m.loadBytes a t.bytes = some bs := by
  unfold loadVal at h; rw [mem_loadInt_def] at h; peel1 h => bs hbs; exact ⟨bs, rfl⟩

theorem zs_loadVal_i64_of_loadBytes {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (hbs : m.loadBytes a 8 = some bs) :
    loadVal m i64 a = some (BitVec.ofInt 64 (Int.ofBytes bs)) := by
  unfold loadVal
  have hb : i64.bytes = 8 := rfl
  rw [mem_loadInt_def, hb, hbs]; rfl

theorem zs_storeBytes_get? {m : Mem 64} {a p : BitVec 64} {bs : List UInt8}
    (hlen : bs.length ≤ 2 ^ 64) :
    (m.storeBytes a bs).get? p = (bs[(p - a).toNat]?).or (m.get? p) := by
  rw [mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union, get?_At bs a p hlen, ExtHashMap.get?_eq_getElem?]

theorem zs_storeMem_get? {m : Mem 64} {t : Ty} {a p : BitVec 64} {v : Val t}
    (hlen : t.bytes ≤ 2 ^ 64) :
    (storeMem m t a v).get? p =
      ((Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt)[(p - a).toNat]?).or
        (m.get? p) := by
  unfold storeMem
  rw [mem_storeInt_def]
  exact zs_storeBytes_get? (by rw [Int.toBytes_length]; exact hlen)

theorem zs_storeMem_preserves_isSome {m : Mem 64} {t : Ty} {a p : BitVec 64} {v : Val t}
    {i : Int} (hok : m.loadInt a t.bytes = some i) (hlen : t.bytes ≤ 2 ^ 64) :
    ((storeMem m t a v).get? p).isSome ↔ (m.get? p).isSome := by
  rw [zs_storeMem_get? hlen]
  rw [mem_loadInt_def] at hok
  cases hbs : m.loadBytes a t.bytes with
  | none => rw [hbs] at hok; cases hok
  | some bs =>
    obtain ⟨hbs_len, hget⟩ := zs_loadBytes_eq_some_iff.mp hbs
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
      rw [hget_w, Option.some_or, hm_some]; simp
    · have hnone : wbs[(p - a).toNat]? = none := List.getElem?_eq_none (by omega)
      rw [hnone, Option.none_or]

theorem zs_loadBytes_storeBytes_self {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (hlen : bs.length < 2 ^ 64) :
    (m.storeBytes a bs).loadBytes a bs.length = some bs := by
  rw [zs_loadBytes_eq_some_iff]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [zs_storeBytes_get? (Nat.le_of_lt hlen)]
  have hsub : ((a + BitVec.ofNat 64 i) - a).toNat = i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hi hlen)]
  rw [hsub, List.getElem?_eq_getElem hi, Option.some_or]

theorem zs_loadVal_storeMem_self_i64 {m : Mem 64} {a v : BitVec 64} :
    loadVal (storeMem m i64 a v) i64 a = some v := by
  unfold storeMem; rw [mem_storeInt_def]
  have hlen : (Int.toBytes 8 v.toInt).length = 8 := Int.toBytes_length 8 v.toInt
  have hbs : (m.storeBytes a (Int.toBytes 8 v.toInt)).loadBytes a 8 =
      some (Int.toBytes 8 v.toInt) := by
    have h := zs_loadBytes_storeBytes_self (m := m) (a := a) (bs := Int.toBytes 8 v.toInt)
      (by rw [hlen]; decide)
    rw [hlen] at h; exact h
  have hsw : ((toBits i64 v).setWidth (8 * i64.bytes)).toInt = v.toInt := by
    simp [toBits, i64, Ty.bytes, Ty.size]
  have hb8 : i64.bytes = 8 := rfl
  rw [hsw, hb8, zs_loadVal_i64_of_loadBytes hbs, BitVec.ofInt_ofBytes_toBytes 64 8 rfl v]

theorem zs_int_ofBytes_eq_nat (bs : List UInt8) :
    Int.ofBytes bs = (Nat.ofBytes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [Int.ofBytes_cons, Nat.ofBytes_cons, ih]; omega

private theorem zs_bv_toInt_emod_pow {w : Nat} (x : BitVec w) :
    x.toInt % (2 : Int) ^ w = (x.toNat : Int) := by
  have htoInt := BitVec.toInt_eq_toNat_cond x
  have hlt : (x.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast x.isLt
  split at htoInt
  · rw [htoInt]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
  · rw [htoInt]
    have hpow : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp [Int.natCast_pow]
    rw [hpow]
    have h1 : ((x.toNat : Int) - (2 : Int) ^ w) % (2 : Int) ^ w =
        (x.toNat : Int) % (2 : Int) ^ w := by
      rw [Int.sub_eq_add_neg,
        show -((2 : Int) ^ w) = (2 : Int) ^ w * (-1) by omega, Int.add_mul_emod_self_left]
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt

theorem zs_nat_ofBytes_toBytes_bits {n : Nat} (v : BitVec n) :
    Nat.ofBytes (Int.toBytes (Ty.bits n).bytes
      ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt) = v.toNat := by
  have hle : n ≤ 8 * (Ty.bits n).bytes := by dsimp only [Ty.bytes, Ty.size]; omega
  have hpow : 2 ^ n ≤ 2 ^ (8 * (Ty.bits n).bytes) := Nat.pow_le_pow_right (by decide) hle
  have hset : ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toNat = v.toNat := by
    dsimp only [toBits]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt hpow)]
  have hint := ofBytes_toBytes (Ty.bits n).bytes
    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt
  rw [zs_int_ofBytes_eq_nat] at hint; dsimp only [Int.take] at hint
  rw [zs_bv_toInt_emod_pow, hset] at hint
  exact Int.ofNat.inj hint

private theorem zs_loadBytes_mapped_isSome {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {off width : Nat}
    (hbd : off + width ≤ ρ₁.size r) {bs₁ : List UInt8}
    (hbs₁ : m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 off) width = some bs₁) :
    ∃ bs₂, m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 off) width = some bs₂ := by
  have hm1 := zs_loadBytes_isSome_iff.mp (by rw [hbs₁]; rfl)
  have hm2 : (m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 off) width).isSome := by
    refine zs_loadBytes_isSome_iff.mpr fun i hi => ?_
    have h1 := hm1 i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1 ⊢
    exact (hm.mappedEq r hr (off + i) (by omega)).mp h1
  exact Option.isSome_iff_exists.mp hm2

private theorem zs_slotKind_ne_scal_bounds {sd : ZSStructDesc} {q : Nat}
    (hne : sd.slotKind q ≠ .scal) : 8 * q + 8 ≤ sd.size := by
  by_cases h : 8 * q + 8 ≤ sd.size
  · exact h
  · exfalso; apply hne; unfold ZSStructDesc.slotKind; simp [h]

private theorem zs_bv64_shift_add (b₁ b₂ x : BitVec 64) :
    b₁ + x + (b₂ - b₁) = b₂ + x := by wnf_omega

private theorem zs_bv64_add_sub_add (x a d : BitVec 64) :
    (x + d) - (a + d) = x - a := by wnf_omega

private theorem zs_bv64_base_sub_base (b₁ b₂ x y : BitVec 64) :
    (b₂ + x) - (b₂ + y) = (b₁ + x) - (b₁ + y) := by wnf_omega

/-! ## 2. Span Checkers & `ZSValidPair` Header-Only Load/Store Soundness -/

theorem zsCheckScalarSpan_sound {sd : ZSStructDesc} {lo hi width : Nat}
    (h : zsCheckScalarSpan sd lo hi width = true) :
    lo ≤ hi ∧ 0 < width ∧ hi + width ≤ sd.size ∧
      ∀ off, lo ≤ off → off < hi + width →
        sd.slotKind (off / 8) = .scal ∧ sd.isScalarByte off = true := by
  unfold zsCheckScalarSpan at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨h1, h2⟩, h3⟩
    have hloop : ∀ count q, zsAllScalarSlotsAux sd count q = true →
        ∀ k < count, sd.slotKind (q + k) = .scal := by
      intro count
      induction count with
      | zero => intro _ _ _ hk; cases hk
      | succ c ihc =>
        intro q ha k hk
        dsimp only [zsAllScalarSlotsAux] at ha
        simp only [Bool.and_eq_true, beq_iff_eq] at ha
        cases k with
        | zero => simpa using ha.1
        | succ k' =>
          have := ihc (q + 1) ha.2 k' (by omega)
          rwa [show q + 1 + k' = q + (k' + 1) by omega] at this
    refine ⟨h1, h2, h3, fun off ho1 ho2 => ?_⟩
    have hq_lo : lo / 8 ≤ off / 8 := Nat.div_le_div_right ho1
    have hq_hi : off / 8 ≤ (hi + width - 1) / 8 := Nat.div_le_div_right (by omega)
    have hs := hloop ((hi + width - 1) / 8 - lo / 8 + 1) (lo / 8) h
      (off / 8 - lo / 8) (by omega)
    rw [Nat.add_sub_cancel' hq_lo] at hs
    refine ⟨hs, ?_⟩
    unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
    simp only [show off < sd.size by omega, ↓reduceIte, hs]
  · cases h

theorem zsCheckHomogPtrSpan_sound {sd : ZSStructDesc} {lo hi step : Nat} {ck : ZSCellKind}
    (h : zsCheckHomogPtrSpan sd lo hi step = some ck) :
    ck ≠ .scal ∧ lo ≤ hi ∧ lo % 8 = 0 ∧ hi + 8 ≤ sd.size ∧
      ∀ off, lo ≤ off → off ≤ hi → step ∣ (off - lo) →
        off % 8 = 0 ∧ sd.slotKind (off / 8) = ck := by
  unfold zsCheckHomogPtrSpan at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨hlo_hi, hlo8⟩, hhi_sz⟩
    dsimp only at h
    cases hck0 : sd.slotKind (lo / 8) with
    | scal => rw [hck0] at h; cases h
    | ptr _ _ | optPtr _ | optPtrOff _ | shiftedBase _ _ | shiftedCap _ _
    | tailPtr _ _ _ | hdrPtr _ _ =>
      rw [hck0] at h; dsimp only at h
      split at h
      · next heq =>
        simp only [beq_iff_eq] at heq; cases h
        refine ⟨(by intro h'; cases h'), hlo_hi, hlo8, hhi_sz, fun off h1 h2 _ => ?_⟩
        have : off = lo := by omega
        subst this; exact ⟨hlo8, hck0⟩
      · split at h
        · next hst =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
          rcases hst with ⟨hst_pos, hst8⟩
          split at h
          · next hall =>
            cases h
            have hloop : ∀ count q,
                zsAllSameSlotAux sd (sd.slotKind (lo / 8)) (step / 8) count q = true →
                ∀ k < count, sd.slotKind (q + k * (step / 8)) = sd.slotKind (lo / 8) := by
              intro count
              induction count with
              | zero => intro _ _ _ hk; cases hk
              | succ c ihc =>
                intro q ha k hk
                dsimp only [zsAllSameSlotAux] at ha
                simp only [Bool.and_eq_true, beq_iff_eq] at ha
                cases k with
                | zero => simpa using ha.1
                | succ k' =>
                  have := ihc (q + step / 8) ha.2 k' (by omega)
                  have heq : q + step / 8 + k' * (step / 8) = q + (k' + 1) * (step / 8) := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  rw [heq] at this; exact this
            refine ⟨(by intro h'; cases h'), hlo_hi, hlo8, hhi_sz,
              fun off h1 h2 hdvd => ?_⟩
            rcases hdvd with ⟨k, hk⟩
            have hoff_eq : off = lo + k * step := by rw [Nat.mul_comm]; omega
            have hks : k * step = 8 * (k * (step / 8)) := by
              have hst_eq : step = 8 * (step / 8) := by omega
              calc k * step = k * (8 * (step / 8)) := congrArg (k * ·) hst_eq
                _ = 8 * (k * (step / 8)) := by ac_rfl
            have hoff8 : off % 8 = 0 := by omega
            have hq_eq : off / 8 = lo / 8 + k * (step / 8) := by omega
            have hk_lt : k < (hi - lo) / step + 1 := by
              have hkdiv : k ≤ (hi - lo) / step :=
                (Nat.le_div_iff_mul_le hst_pos).mpr (by omega)
              omega
            have hslot := hloop ((hi - lo) / step + 1) (lo / 8) (by rw [hck0]; exact hall) k hk_lt
            rw [hck0] at hslot
            exact ⟨hoff8, by rw [hq_eq]; exact hslot⟩
          · cases h
        · cases h
  · cases h

private theorem zs_loadScalInfo_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} (t : Ty) (v : Val t) :
    ZSScalRel cfg ρ₁ ρ₂ (zsLoadScalInfo t) t v := by
  unfold zsLoadScalInfo; split
  · exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
  · exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
  · exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
  · cases t <;> trivial

/-- Any mapped `.hdr` load in run 1 is guaranteed mapped in run 2 under `ZSValidPair`. -/
theorem zs_loadVal_hdr_isSome {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {ak resK : ZSRKind} (hchk : zsCheckLoadAddrHdr cfg t ak = some resK)
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {v₁ : Val t} (hl₁ : loadVal m₁ t a₁ = some v₁) :
    ∃ v₂, loadVal m₂ t a₂ = some v₂ := by
  unfold zsCheckLoadAddrHdr at hchk; split at hchk <;> try cases hchk
  next r lo hi step =>
  peel1 hchk => _ hr; peel1 hchk => sd hst
  rcases ha with ⟨_, off, _, _, _, _, rfl, rfl⟩
  have hsd_le := hvp.valid₁.structSize r hr sd hst
  split at hchk
  · next hspan =>
    obtain ⟨_, _, _, hsc_all⟩ := zsCheckScalarSpan_sound hspan
    have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
        loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
      apply zs_loadVal_congr; intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm.scalarBytes r hr (off + i) (by omega)
        (by unfold ZSCfg.isScalarByte; rw [hst]
            exact (hsc_all (off + i) (by omega) (by omega)).2)
    exact ⟨v₁, heq_lv.symm.trans hl₁⟩
  · peel1 hchk => _ hti64; simp only [beq_iff_eq] at hti64; subst hti64
    peel1 hchk => ck hhom
    obtain ⟨_, _, _, _, _⟩ := zsCheckHomogPtrSpan_sound hhom
    obtain ⟨bs₁, hbs₁⟩ := zs_loadVal_some_loadBytes hl₁
    obtain ⟨bs₂, hbs₂⟩ := zs_loadBytes_mapped_isSome hm hr
      (by simp [Ty.bytes, Ty.size]; omega) hbs₁
    exact ⟨BitVec.ofInt 64 (Int.ofBytes bs₂), zs_loadVal_i64_of_loadBytes hbs₂⟩

/-- Any mapped `.hdr` store-probe in run 1 is guaranteed mapped in run 2 under `ZSValidPair`. -/
theorem zs_loadInt_hdr_isSome {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {vk ak : ZSRKind} (hchk : zsCheckStoreAddrHdr cfg t vk ak = true)
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {i₁ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁) :
    ∃ i₂, m₂.loadInt a₂ t.bytes = some i₂ := by
  rw [mem_loadInt_def] at hs₁; peel1 hs₁ => bs₁ hbs₁
  unfold zsCheckStoreAddrHdr at hchk; split at hchk <;> try cases hchk
  next r lo hi step =>
  peel1 hchk => _ hr; peel1 hchk => sd hst
  rcases ha with ⟨_, off, _, _, _, _, rfl, rfl⟩
  have hsd_le := hvp.valid₁.structSize r hr sd hst
  have hbd : off + t.bytes ≤ ρ₁.size r := by
    split at hchk
    · next hspan => have := (zsCheckScalarSpan_sound hspan).2.2.1; omega
    · peel1 hchk => _ hti64; simp only [beq_iff_eq] at hti64; subst hti64
      peel1 hchk => ck hhom; have := (zsCheckHomogPtrSpan_sound hhom).2.2.2.1
      simp [Ty.bytes, Ty.size]; omega
  obtain ⟨bs₂, hbs₂⟩ := zs_loadBytes_mapped_isSome hm hr hbd hbs₁
  exact ⟨Int.ofBytes bs₂, by rw [mem_loadInt_def, hbs₂]; rfl⟩

/-- Soundness of `zsCheckLoadAddrHdr` under `ZSValidPair` alone (no `ZSGoodPair` needed!). -/
theorem zs_load_reloc_hdr_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {ak resK : ZSRKind} (hchk : zsCheckLoadAddrHdr cfg t ak = some resK)
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {v₁ v₂ : Val t} (hl₁ : loadVal m₁ t a₁ = some v₁) (hl₂ : loadVal m₂ t a₂ = some v₂) :
    ZSValRel cfg ρ₁ ρ₂ resK t v₁ v₂ := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [zsCheckLoadAddrHdr] at hchk
    split at hchk
    · next hr =>
      rcases ha with ⟨_, off, hlo, hhi, hdvd, _, rfl, rfl⟩
      cases hst : cfg.struct? r with
      | none => rw [hst] at hchk; cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        have hsd_le := hvp.valid₁.structSize r hr sd hst
        split at hchk
        · next hspan =>
          cases hchk
          obtain ⟨_, htb, hhi_sz, hsc_all⟩ := zsCheckScalarSpan_sound hspan
          have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
              loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
            apply zs_loadVal_congr; intro i hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hm.scalarBytes r hr (off + i) (by omega)
              (by unfold ZSCfg.isScalarByte; rw [hst]
                  exact (hsc_all (off + i) (by omega) (by omega)).2)
          rw [hl₁, hl₂, Option.some.injEq] at heq_lv; subst heq_lv
          refine ⟨rfl, ?_⟩
          cases t with
          | bits n =>
            dsimp only
            split
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨rfl, hn8⟩
              have hoff_eq : off = lo := by omega
              subst hoff_eq
              cases hfr : zsFindFieldRange sd off (Ty.bits n).bytes with
              | none => exact zs_loadScalInfo_sound (.bits n) v₁
              | some fr =>
                dsimp only
                unfold zsFindFieldRange at hfr
                have hmem := List.mem_of_find?_eq_some hfr
                have hpred := List.find?_some hfr
                simp only [Bool.and_eq_true, beq_iff_eq] at hpred
                rcases hpred with ⟨hfo, hfw⟩
                obtain ⟨bs, hbs⟩ := zs_loadVal_some_loadBytes hl₁
                have hfr_ok := hm.fieldRanges₁ r hr sd hst fr hmem (by omega) bs
                  (by rw [hfo, hfw]; exact hbs)
                have hv_eq : v₁ = BitVec.ofInt n (Int.ofBytes bs) := by
                  unfold loadVal at hl₁; rw [mem_loadInt_def, hbs] at hl₁
                  simp only [Option.map_some, Option.bind_some, ofBits,
                    Option.some.injEq] at hl₁
                  exact hl₁.symm
                have hv_nat : v₁.toNat = Nat.ofBytes bs := by
                  rw [hv_eq, zs_int_ofBytes_eq_nat]
                  have hbs_len : bs.length = (Ty.bits n).bytes :=
                    (zs_loadBytes_eq_some_iff.mp hbs).1
                  have hlt_bs : Nat.ofBytes bs < 2 ^ n := by
                    have hlt_i := Int.ofBytes_lt bs
                    rw [zs_int_ofBytes_eq_nat, hbs_len] at hlt_i
                    have hpow_nat : 256 ^ (Ty.bits n).bytes = 2 ^ n := by
                      calc 256 ^ (Ty.bits n).bytes
                          = (2 ^ 8) ^ (Ty.bits n).bytes := rfl
                        _ = 2 ^ (8 * (Ty.bits n).bytes) := (Nat.pow_mul 2 8 _).symm
                        _ = 2 ^ n := by rw [hn8]
                    have hpow : (256 : Int) ^ (Ty.bits n).bytes = ((2 ^ n : Nat) : Int) := by
                      rw [← hpow_nat]; simp [Int.natCast_pow]
                    rw [hpow] at hlt_i; exact Int.ofNat_lt.mp hlt_i
                  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bs]
                dsimp only [ZSScalRel]; rw [hv_nat]
                exact ⟨hfr_ok.1, hfr_ok.2, Nat.one_dvd _⟩
            · exact zs_loadScalInfo_sound (.bits n) v₁
          | bool | float _ | pair _ _ => exact zs_loadScalInfo_sound _ v₁
        · split at hchk
          · next hti64 =>
            simp only [beq_iff_eq] at hti64; subst hti64
            cases hhom : zsCheckHomogPtrSpan sd lo hi step with
            | none => rw [hhom] at hchk; cases hchk
            | some ck =>
              rw [hhom] at hchk; cases hchk
              obtain ⟨hck_ne, _, _, _, hslot_all⟩ := zsCheckHomogPtrSpan_sound hhom
              obtain ⟨hoff8, hslot_eq⟩ := hslot_all off hlo hhi hdvd
              have hq_mul : 8 * (off / 8) = off := by omega
              have hslot_ne : sd.slotKind (off / 8) ≠ .scal := by rw [hslot_eq]; exact hck_ne
              have hrel := hm.ptrSlots r hr sd hst (off / 8) hslot_ne v₁ v₂
                (by rw [hq_mul]; exact hl₁) (by rw [hq_mul]; exact hl₂)
              rwa [hslot_eq] at hrel
          · cases hchk
    · cases hchk
  | _ => cases hchk

/-! ## 3. `ZSGoodPair` Disambiguation & Full `zs_load_reloc_sound` -/

private theorem zs_goodPair_access_inRegion {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hg : ZSGoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {a₁ a₂ : BitVec 64}
    (hrel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r)
    {n : Nat} (hn : 0 < n)
    (hl1 : (m₁.loadBytes a₁ n).isSome) (hl2 : (m₂.loadBytes a₂ n).isSome) :
    a₂ = a₁ + ρ₁.delta ρ₂ r ∧
      (∀ i < n, ∃ off < ρ₁.size r,
        a₁ + BitVec.ofNat 64 i = ρ₁.base r + BitVec.ofNat 64 off ∧
        a₂ + BitVec.ofNat 64 i = ρ₂.base r + BitVec.ofNat 64 off) := by
  have hm1_i := zs_loadBytes_isSome_iff.mp hl1
  have hm2_i := zs_loadBytes_isSome_iff.mp hl2
  have hshift : a₂ = a₁ + ρ₁.delta ρ₂ r := by
    rcases hrel with rfl | hsh
    · by_cases hd : ρ₁.delta ρ₂ r = 0#64
      · rw [hd, BitVec.add_zero]
      · exfalso
        exact hg.null_disj r hr hd _ (hm.dom₁ _ (hm1_i 0 hn)) (hm.dom₂ _ (hm2_i 0 hn))
    · exact hsh
  refine ⟨hshift, fun i hi => ?_⟩
  obtain ⟨r₁, hr₁, hin₁⟩ := hm.dom₁ (a₁ + BitVec.ofNat 64 i) (hm1_i i hi)
  obtain ⟨r₂, hr₂, hin₂⟩ := hm.dom₂ (a₂ + BitVec.ofNat 64 i) (hm2_i i hi)
  have hsh_i : a₂ + BitVec.ofNat 64 i = (a₁ + BitVec.ofNat 64 i) + ρ₁.delta ρ₂ r := by
    rw [hshift]; ac_rfl
  obtain ⟨hrr1, hrr2⟩ := hg.shift_coh₁ r hr r₁ hr₁ r₂ hr₂ (a₁ + BitVec.ofNat 64 i) hin₁
    (hsh_i ▸ hin₂)
  subst r₁; subst r₂
  rcases hin₁ with ⟨off, hoff, ha1⟩
  refine ⟨off, hoff, ha1, ?_⟩
  rw [hsh_i, ha1]; exact zs_bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)

private theorem zs_tail_offset_ge {cfg : ZSCfg} {ρ₁ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {r : RegionId} (hr : r < cfg.numRegions)
    {h hi off i off' : Nat} (hhi : hi ≤ zsMaxTailHi) (h1 : h ≤ off) (h2 : off ≤ hi)
    (hi_lt : i < 64) (ho' : off' < ρ₁.size r)
    (heq : ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
      ρ₁.base r + BitVec.ofNat 64 off') : h ≤ off' := by
  have hsz := hV₁.size_le_max hr
  have hsub : BitVec.ofNat 64 (off + i) = BitVec.ofNat 64 off' := by
    have hadd : ρ₁.base r + BitVec.ofNat 64 (off + i) = ρ₁.base r + BitVec.ofNat 64 off' := by
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc]
    have hc := congrArg (· - ρ₁.base r) hadd
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using hc
  have htn := congrArg BitVec.toNat hsub
  have hmaxT : zsMaxTailHi = 2 ^ 62 := rfl
  have hmaxQ : qbe3MaxBytes = 2 ^ 36 := rfl
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at htn
  omega

private theorem zs_rel_of_ptrLike {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {r : RegionId}
    (hV₁ : ZSValidPlacement cfg ρ₁) {ak : ZSRKind} {a₁ a₂ : BitVec 64}
    (h : ZSValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    (hk : (∃ b, ak = .ptr r b) ∨ ak = .optPtr r ∨ ak = .optPtrOff r) :
    a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r := by
  rcases hk with ⟨b, rfl⟩ | rfl | rfl
  · exact Or.inr (ZSPtrBnd.le_sound hV₁ (b₂ := .unbnd) rfl h).2
  · rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (zs_bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
  · exact h.2

/-- Soundness of full `zsCheckLoadAddr` under `ZSGoodPair`. -/
theorem zs_load_reloc_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hg : ZSGoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {ak resK : ZSRKind} {refK? : Option ZSRKind}
    (hchk : zsCheckLoadAddr cfg t ak = some (resK, refK?))
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {v₁ v₂ : Val t} (hl₁ : loadVal m₁ t a₁ = some v₁) (hl₂ : loadVal m₂ t a₂ = some v₂) :
    ZSValRel cfg ρ₁ ρ₂ resK t v₁ v₂ ∧
      ∀ rk, refK? = some rk → ZSValRel cfg ρ₁ ρ₂ rk i64 a₁ a₂ := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [zsCheckLoadAddr] at hchk
    split at hchk
    · next hr =>
      cases hst : cfg.struct? r with
      | none =>
        rcases ha with ⟨_, off, _, _, _, _, rfl, rfl⟩
        rw [hst] at hchk; dsimp only at hchk
        split at hchk
        · next htb =>
          cases hchk
          obtain ⟨bs₁, hbs₁⟩ := zs_loadVal_some_loadBytes hl₁
          obtain ⟨bs₂, hbs₂⟩ := zs_loadVal_some_loadBytes hl₂
          have hsh_base : ρ₂.base r + BitVec.ofNat 64 off =
              (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
            (zs_bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
          obtain ⟨_, hin⟩ := zs_goodPair_access_inRegion hg hm hr (Or.inr hsh_base) htb
            (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
          have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
              loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
            apply zs_loadVal_congr; intro i hi
            obtain ⟨off', hoff', ha1, ha2⟩ := hin i hi
            rw [ha1, ha2]
            exact hm.scalarBytes r hr off' hoff' (by unfold ZSCfg.isScalarByte; rw [hst])
          rw [hl₁, hl₂, Option.some.injEq] at heq_lv; subst heq_lv
          exact ⟨⟨rfl, zs_loadScalInfo_sound t v₁⟩, fun _ h => by cases h⟩
        · cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        have hlh : zsCheckLoadAddrHdr cfg t (.hdr r lo hi step) = some resK ∧ refK? = none := by
          unfold zsCheckLoadAddrHdr; simp only [hr, ↓reduceIte, hst]
          split at hchk
          · next hsp => simp only [hsp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hchk ⊢
                        exact ⟨hchk.1, hchk.2.symm⟩
          · next hsp =>
            simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
            split at hchk
            · next h64 =>
              simp only [h64, ↓reduceIte] at hchk ⊢
              cases hhom : zsCheckHomogPtrSpan sd lo hi step with
              | none => rw [hhom] at hchk; cases hchk
              | some ck =>
                rw [hhom] at hchk
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hchk ⊢
                exact ⟨hchk.1, hchk.2.symm⟩
            · cases hchk
        exact ⟨zs_load_reloc_hdr_sound hg.toValidPair hm hlh.1 ha hl₁ hl₂,
          fun _ h => by rw [hlh.2] at h; cases h⟩
    · cases hchk
  | ptr r bnd =>
    cases bnd with
    | tail hh hi =>
      dsimp only [zsCheckLoadAddr] at hchk
      split at hchk
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hr, hhi⟩, htb_pos⟩, htb_le⟩
        rcases ha with ⟨_, _, off, ho1, ho2, rfl, rfl⟩
        obtain ⟨bs₁, hbs₁⟩ := zs_loadVal_some_loadBytes hl₁
        obtain ⟨bs₂, hbs₂⟩ := zs_loadVal_some_loadBytes hl₂
        have hsh : ρ₂.base r + BitVec.ofNat 64 off =
            (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
          (zs_bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
        obtain ⟨_, hin⟩ := zs_goodPair_access_inRegion hg hm hr (Or.inr hsh) htb_pos
          (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
        cases hst : cfg.struct? r with
        | none =>
          rw [hst] at hchk; cases hchk
          have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
              loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
            apply zs_loadVal_congr; intro i hi'
            obtain ⟨off', hoff', ha1, ha2⟩ := hin i hi'
            rw [ha1, ha2]
            exact hm.scalarBytes r hr off' hoff' (by unfold ZSCfg.isScalarByte; rw [hst])
          rw [hl₁, hl₂, Option.some.injEq] at heq_lv; subst heq_lv
          exact ⟨⟨rfl, zs_loadScalInfo_sound t v₁⟩, fun _ h => by cases h⟩
        | some sd =>
          rw [hst] at hchk; dsimp only at hchk
          split at hchk
          · next hsdh =>
            cases hchk
            have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
                loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
              apply zs_loadVal_congr; intro i hi'
              obtain ⟨off', hoff', ha1, ha2⟩ := hin i hi'
              have hge : hh ≤ off' := zs_tail_offset_ge hg.valid₁ hr hhi ho1 ho2
                (by omega) hoff' ha1
              rw [ha1, ha2]
              refine hm.scalarBytes r hr off' hoff' ?_
              unfold ZSCfg.isScalarByte; rw [hst]; unfold ZSStructDesc.isScalarByte
              simp [show ¬ off' < sd.size by omega]
            rw [hl₁, hl₂, Option.some.injEq] at heq_lv; subst heq_lv
            exact ⟨⟨rfl, zs_loadScalInfo_sound t v₁⟩, fun _ h => by cases h⟩
          · cases hchk
      · cases hchk
    | unbnd | bnd _ | strictInReg | room _ =>
      dsimp only [zsCheckLoadAddr] at hchk
      split at hchk
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hr, hsc_reg⟩, htb⟩
        cases hchk
        obtain ⟨bs₁, hbs₁⟩ := zs_loadVal_some_loadBytes hl₁
        obtain ⟨bs₂, hbs₂⟩ := zs_loadVal_some_loadBytes hl₂
        have hptr_rel := zs_rel_of_ptrLike hg.valid₁ ha (Or.inl ⟨_, rfl⟩)
        obtain ⟨_, hin⟩ := zs_goodPair_access_inRegion hg hm hr hptr_rel htb
          (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
        have hst_none : cfg.struct? r = none := by
          unfold ZSCfg.isScalarRegion at hsc_reg
          cases hst : cfg.struct? r with
          | none => rfl
          | some _ => rw [hst] at hsc_reg; cases hsc_reg
        have heq_lv : loadVal m₁ t a₁ = loadVal m₂ t a₂ := by
          apply zs_loadVal_congr; intro i hi'
          obtain ⟨off', hoff', ha1, ha2⟩ := hin i hi'
          rw [ha1, ha2]
          exact hm.scalarBytes r hr off' hoff' (by unfold ZSCfg.isScalarByte; rw [hst_none])
        rw [hl₁, hl₂, Option.some.injEq] at heq_lv; subst heq_lv
        exact ⟨⟨rfl, zs_loadScalInfo_sound t v₁⟩, fun _ h => by cases h⟩
      · cases hchk
  | optPtr r | optPtrOff r =>
    dsimp only [zsCheckLoadAddr] at hchk
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hr, hsc_reg⟩, htb⟩
      cases hchk
      obtain ⟨bs₁, hbs₁⟩ := zs_loadVal_some_loadBytes hl₁
      obtain ⟨bs₂, hbs₂⟩ := zs_loadVal_some_loadBytes hl₂
      have hptr_rel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r :=
        zs_rel_of_ptrLike hg.valid₁ ha (by first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr
          rfl))
      obtain ⟨hsh, hin⟩ := zs_goodPair_access_inRegion hg hm hr hptr_rel htb
        (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
      have hst_none : cfg.struct? r = none := by
        unfold ZSCfg.isScalarRegion at hsc_reg
        cases hst : cfg.struct? r with
        | none => rfl
        | some _ => rw [hst] at hsc_reg; cases hsc_reg
      have heq_lv : loadVal m₁ t a₁ = loadVal m₂ t a₂ := by
        apply zs_loadVal_congr; intro i hi'
        obtain ⟨off', hoff', ha1, ha2⟩ := hin i hi'
        rw [ha1, ha2]
        exact hm.scalarBytes r hr off' hoff' (by unfold ZSCfg.isScalarByte; rw [hst_none])
      rw [hl₁, hl₂, Option.some.injEq] at heq_lv; subst heq_lv
      exact ⟨⟨rfl, zs_loadScalInfo_sound t v₁⟩, fun rk hrk => by cases hrk; exact ⟨hr, hsh⟩⟩
    · cases hchk
  | scal _ | optHdr _ _ | shiftedBase _ _ | wrapLimit _ => cases hchk

/-! ## 4. Store Soundness (`zs_store_reloc_hdr_sound` & `zs_store_reloc_sound`) -/

private theorem zs_store_fieldRanges_other_region {cfg : ZSCfg} {ρ : Placement}
    (hV : ZSValidPlacement cfg ρ) {r r' : RegionId} (hr : r < cfg.numRegions)
    (hr' : r' < cfg.numRegions) (hne : r' ≠ r) {sd : ZSStructDesc}
    (hsd : cfg.struct? r' = some sd) {t : Ty} (htb : t.bytes ≤ 2 ^ 64)
    {m : Mem 64} {a : BitVec 64} {v : Val t}
    (hbytes : ∀ i < t.bytes, inRegion ρ r (a + BitVec.ofNat 64 i))
    (hfr_old : ZSFieldRangeOk ρ r' sd m) :
    ZSFieldRangeOk ρ r' sd (storeMem m t a v) := by
  intro fr hfr hbd bs hbs
  have hsd_le := hV.structSize r' hr' sd hsd
  have hbs_old : m.loadBytes (ρ.base r' + BitVec.ofNat 64 fr.off) fr.width = some bs := by
    rw [← hbs]; apply zs_loadBytes_congr; intro i hi
    rw [zs_storeMem_get? htb]
    have hnot : ¬ ((ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a).toNat <
        t.bytes) := by
      intro hlt
      obtain ⟨o, ho, ha_eq⟩ := hbytes _ hlt
      have hself : BitVec.ofNat 64
          (ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a).toNat =
          ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a :=
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha_eq
      exact hV.disjoint r' hr' r hr hne _
        ⟨fr.off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩ ⟨o, ho, ha_eq⟩
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
  exact hfr_old fr hfr hbd bs hbs_old

private theorem zs_store_fieldRange_same_disjoint {cfg : ZSCfg} {ρ : Placement}
    (hV : ZSValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {sd : ZSStructDesc} (hsd : cfg.struct? r = some sd) {t : Ty} (htb : t.bytes ≤ 2 ^ 64)
    {lo hi off : Nat} (hlo : lo ≤ off) (hhi : off ≤ hi) (hsz : hi + t.bytes ≤ sd.size)
    {fr : ZSFieldRange} (hfr : fr ∈ sd.fieldRanges) (hbd : fr.off + fr.width ≤ sd.size)
    (hnov : zsFieldRangeOverlaps fr lo hi t.bytes = false)
    {m : Mem 64} {v : Val t} (hfr_old : ZSFieldRangeOk ρ r sd m)
    {bs : List UInt8}
    (hbs : (storeMem m t (ρ.base r + BitVec.ofNat 64 off) v).loadBytes
      (ρ.base r + BitVec.ofNat 64 fr.off) fr.width = some bs) :
    fr.lo ≤ Nat.ofBytes bs ∧ Nat.ofBytes bs ≤ fr.hi := by
  have hsd_le := hV.structSize r hr sd hsd
  have hbs_old : m.loadBytes (ρ.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
    rw [← hbs]; apply zs_loadBytes_congr; intro i hi_i
    rw [zs_storeMem_get? htb]
    have hnot : ¬ ((ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
        (ρ.base r + BitVec.ofNat 64 off)).toNat < t.bytes) := by
      intro hlt
      let k := (ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
        (ρ.base r + BitVec.ofNat 64 off)).toNat
      have hk : k < t.bytes := hlt
      have hself : BitVec.ofNat 64 k =
          ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
            (ρ.base r + BitVec.ofNat 64 off) :=
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
      have heq : ρ.base r + BitVec.ofNat 64 (off + k) =
          ρ.base r + BitVec.ofNat 64 (fr.off + i) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hself, BitVec.add_comm (ρ.base r + _),
          BitVec.sub_add_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hidx := hV.add_ofNat_inj hr (by omega) (by omega) heq
      unfold zsFieldRangeOverlaps at hnov
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnov
      omega
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
  exact hfr_old fr hfr hbd bs hbs_old

private theorem zs_store_fieldRanges_same_scal {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {sd : ZSStructDesc} (hsd : cfg.struct? r = some sd) {t : Ty} (htb : t.bytes < 2 ^ 64)
    {lo hi off : Nat} (hlo : lo ≤ off) (hhi : off ≤ hi) (hsz : hi + t.bytes ≤ sd.size)
    {vk : ZSRKind} (hchk : zsCheckFieldRangesOnStore sd t lo hi vk = true)
    {v₁ v₂ : Val t} (hv : ZSValRel cfg ρ₁ ρ₂ vk t v₁ v₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂) :
    ZSFieldRangeOk ρ₁ r sd (storeMem m₁ t (ρ₁.base r + BitVec.ofNat 64 off) v₁) ∧
    ZSFieldRangeOk ρ₂ r sd (storeMem m₂ t (ρ₂.base r + BitVec.ofNat 64 off) v₂) := by
  have h1 : ∀ (ρ : Placement) (hV : ZSValidPlacement cfg ρ) (m : Mem 64) (v : Val t),
      ZSFieldRangeOk ρ r sd m →
      (∀ n (h : t = .bits n) vlo vhi st, vk = .scal (.range vlo vhi st) →
        vlo ≤ (h ▸ v).toNat ∧ (h ▸ v).toNat ≤ vhi) →
      ZSFieldRangeOk ρ r sd (storeMem m t (ρ.base r + BitVec.ofNat 64 off) v) := by
    intro ρ hV m v hfr_old hv_rng fr hfr hbd bs hbs
    have hcs := List.all_eq_true.mp hchk fr hfr
    unfold zsFieldRangeCheckStore at hcs
    by_cases hov : zsFieldRangeOverlaps fr lo hi t.bytes = true
    · simp only [hov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcs
      split at hcs
      · next heq_span =>
        simp only [Bool.and_eq_true, beq_iff_eq] at heq_span
        rcases heq_span with ⟨⟨hlo_eq, hhi_eq⟩, hbw⟩
        have hoff_eq : off = fr.off := by omega
        subst hoff_eq
        cases t with
        | bits n =>
          cases vk with
          | scal s =>
            cases s with
            | range vlo vhi st =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
              have ⟨hvlo, hvhi⟩ := hv_rng n rfl vlo vhi st rfl
              dsimp only at hvlo hvhi
              have hbs_self :
                  (storeMem m (.bits n) (ρ.base r + BitVec.ofNat 64 fr.off) v).loadBytes
                    (ρ.base r + BitVec.ofNat 64 fr.off) fr.width =
                  some (Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt) := by
                unfold storeMem; rw [mem_storeInt_def, ← hbw]
                have hlen : (Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt).length =
                    (Ty.bits n).bytes := Int.toBytes_length _ _
                have h := zs_loadBytes_storeBytes_self (m := m)
                  (a := ρ.base r + BitVec.ofNat 64 fr.off)
                  (bs := Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt)
                  (by rw [hlen]; exact htb)
                rw [hlen] at h; exact h
              rw [hbs_self, Option.some.injEq] at hbs; subst hbs
              rw [zs_nat_ofBytes_toBytes_bits]; omega
            | _ => cases hcs
          | _ => cases hcs
        | _ => cases hcs
      · cases hcs
    · have hnov : zsFieldRangeOverlaps fr lo hi t.bytes = false := Bool.eq_false_iff.mpr hov
      exact zs_store_fieldRange_same_disjoint hV hr hsd (Nat.le_of_lt htb) hlo hhi hsz
        hfr hbd hnov hfr_old hbs
  refine ⟨h1 ρ₁ hvp.valid₁ m₁ v₁ (hm.fieldRanges₁ r hr sd hsd) ?_,
    h1 ρ₂ hvp.valid₂ m₂ v₂ (hm.fieldRanges₂ r hr sd hsd) ?_⟩
  · intro n ht vlo vhi st hvk; subst ht; subst hvk; exact ⟨hv.2.1, hv.2.2.1⟩
  · intro n ht vlo vhi st hvk; subst ht; subst hvk; rw [← hv.1]; exact ⟨hv.2.1, hv.2.2.1⟩

private theorem zs_store_scal_core {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} (htb_le64 : t.bytes ≤ 2 ^ 64) {v₁ v₂ : Val t} {a₁ a₂ : BitVec 64}
    {i₁ i₂ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁)
    (hs₂ : m₂.loadInt a₂ t.bytes = some i₂)
    {r : RegionId} (hr : r < cfg.numRegions)
    (hv_eq : v₁ = v₂) (hshift : a₂ = a₁ + ρ₁.delta ρ₂ r)
    (hbytes : ∀ i < t.bytes, ∃ off < ρ₁.size r,
      a₁ + BitVec.ofNat 64 i = ρ₁.base r + BitVec.ofNat 64 off ∧
      a₂ + BitVec.ofNat 64 i = ρ₂.base r + BitVec.ofNat 64 off ∧
      cfg.isScalarByte r off = true)
    (hno_shcap : ∀ sd, cfg.struct? r = some sd → ∀ q, sd.slotKind q ≠ .scal →
      ∀ i < 8, ¬ ((ρ₁.base r + BitVec.ofNat 64 (8 * q + i) - a₁).toNat < t.bytes))
    (hfr_r : ∀ sd, cfg.struct? r = some sd →
      ZSFieldRangeOk ρ₁ r sd (storeMem m₁ t a₁ v₁) ∧
      ZSFieldRangeOk ρ₂ r sd (storeMem m₂ t a₂ v₂)) :
    ZSMemRel cfg ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) := by
  subst hv_eq
  let wbs := Int.toBytes t.bytes ((toBits t v₁).setWidth (8 * t.bytes)).toInt
  have htouch : ∀ (r' : RegionId) (hr' : r' < cfg.numRegions) (off : Nat) (hoff : off < ρ₁.size r'),
      (storeMem m₁ t a₁ v₁).get? (ρ₁.base r' + BitVec.ofNat 64 off) =
        (if r' = r then
          (wbs[(ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat]?).or
            (m₁.get? (ρ₁.base r' + BitVec.ofNat 64 off))
         else m₁.get? (ρ₁.base r' + BitVec.ofNat 64 off)) ∧
      (storeMem m₂ t a₂ v₁).get? (ρ₂.base r' + BitVec.ofNat 64 off) =
        (if r' = r then
          (wbs[(ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat]?).or
            (m₂.get? (ρ₂.base r' + BitVec.ofNat 64 off))
         else m₂.get? (ρ₂.base r' + BitVec.ofNat 64 off)) := by
    intro r' hr' off hoff
    rw [zs_storeMem_get? htb_le64, zs_storeMem_get? htb_le64]
    by_cases hrr : r' = r
    · subst r'; simp only [↓reduceIte]
      have hdiff : ρ₂.base r + BitVec.ofNat 64 off - a₂ =
          ρ₁.base r + BitVec.ofNat 64 off - a₁ := by
        rw [hshift, ← zs_bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
        exact zs_bv64_add_sub_add _ _ _
      rw [hdiff]; exact ⟨rfl, rfl⟩
    · simp only [hrr, ↓reduceIte]
      have hnot1 : ¬ ((ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat < t.bytes) := by
        intro hlt; obtain ⟨o, ho, ha1_eq, _, _⟩ := hbytes _ hlt
        have hself : BitVec.ofNat 64 (ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat =
            ρ₁.base r' + BitVec.ofNat 64 off - a₁ :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha1_eq
        exact hvp.valid₁.disjoint r' hr' r hr hrr _ ⟨off, hoff, rfl⟩ ⟨o, ho, ha1_eq⟩
      have hnot2 : ¬ ((ρ₂.base r' + BitVec.ofNat 64 off - a₂).toNat < t.bytes) := by
        intro hlt; obtain ⟨o, ho, _, ha2_eq, _⟩ := hbytes _ hlt
        have hself : BitVec.ofNat 64 (ρ₂.base r' + BitVec.ofNat 64 off - a₂).toNat =
            ρ₂.base r' + BitVec.ofNat 64 off - a₂ :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha2_eq
        exact hvp.valid₂.disjoint r' hr' r hr hrr _
          ⟨off, (hvp.sameSize r' hr') ▸ hoff, rfl⟩ ⟨o, (hvp.sameSize r hr) ▸ ho, ha2_eq⟩
      have hlen_w : (Int.toBytes t.bytes ((toBits t v₁).setWidth (8 * t.bytes)).toInt).length =
          t.bytes := Int.toBytes_length _ _
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega),
        Option.none_or, Option.none_or]
      exact ⟨rfl, rfl⟩
  refine {
    dom₁ := fun p hp => hm.dom₁ p ((zs_storeMem_preserves_isSome hs₁ htb_le64).mp hp)
    dom₂ := fun p hp => hm.dom₂ p ((zs_storeMem_preserves_isSome hs₂ htb_le64).mp hp)
    mappedEq := fun r' hr' off hoff =>
      (zs_storeMem_preserves_isSome hs₁ htb_le64).trans <|
        (hm.mappedEq r' hr' off hoff).trans
          (zs_storeMem_preserves_isSome hs₂ htb_le64).symm
    scalarBytes := fun r' hr' off hoff hsc => by
      have ⟨h1, h2⟩ := htouch r' hr' off hoff
      rw [h1, h2, hm.scalarBytes r' hr' off hoff hsc]
    ptrSlots := fun r' hr' sd hsd q hq pv₁ pv₂ hpl₁ hpl₂ => by
      have hi64 : i64.bytes = 8 := rfl
      have hq_bd := zs_slotKind_ne_scal_bounds hq
      have hsd_le := hvp.valid₁.structSize r' hr' sd hsd
      have hu1 : loadVal (storeMem m₁ t a₁ v₁) i64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q)) =
          loadVal m₁ i64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q)) := by
        apply zs_loadVal_congr; intro i hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, (htouch r' hr' (8 * q + i) (by omega)).1]
        split
        · next hrr =>
          subst hrr
          have hnot := hno_shcap sd hsd q hq i (by omega)
          rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
        · rfl
      have hu2 : loadVal (storeMem m₂ t a₂ v₁) i64 (ρ₂.base r' + BitVec.ofNat 64 (8 * q)) =
          loadVal m₂ i64 (ρ₂.base r' + BitVec.ofNat 64 (8 * q)) := by
        apply zs_loadVal_congr; intro i hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, (htouch r' hr' (8 * q + i) (by omega)).2]
        split
        · next hrr =>
          subst hrr
          have hnot := hno_shcap sd hsd q hq i (by omega)
          rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
        · rfl
      rw [hu1] at hpl₁; rw [hu2] at hpl₂
      exact hm.ptrSlots r' hr' sd hsd q hq pv₁ pv₂ hpl₁ hpl₂
    fieldRanges₁ := fun r' hr' sd hsd => by
      by_cases hrr : r' = r
      · subst hrr; exact (hfr_r sd hsd).1
      · exact zs_store_fieldRanges_other_region hvp.valid₁ hr hr' hrr hsd htb_le64
          (fun i hi => let ⟨o, ho, ha1, _, _⟩ := hbytes i hi; ⟨o, ho, ha1⟩)
          (hm.fieldRanges₁ r' hr' sd hsd)
    fieldRanges₂ := fun r' hr' sd hsd => by
      by_cases hrr : r' = r
      · subst hrr; exact (hfr_r sd hsd).2
      · exact zs_store_fieldRanges_other_region hvp.valid₂ hr hr' hrr hsd htb_le64
          (fun i hi =>
            let ⟨o, ho, _, ha2, _⟩ := hbytes i hi; ⟨o, (hvp.sameSize r hr) ▸ ho, ha2⟩)
          (hm.fieldRanges₂ r' hr' sd hsd)
  }

private theorem zs_store_hdr_ptr_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {sd : ZSStructDesc} (hsd : cfg.struct? r = some sd)
    {lo hi step off : Nat} {ck : ZSCellKind} {vk : ZSRKind}
    (hhom : zsCheckHomogPtrSpan sd lo hi step = some ck)
    (hlo : lo ≤ off) (hhi : off ≤ hi) (hdvd : step ∣ (off - lo))
    (hle : vk.le cfg i64 (.ofCellKind ck) = true)
    (hfr_nov : sd.fieldRanges.all (fun fr => !zsFieldRangeOverlaps fr lo hi 8) = true)
    {v₁ v₂ : BitVec 64} (hv : ZSValRel cfg ρ₁ ρ₂ vk i64 v₁ v₂)
    {i₁ i₂ : Int}
    (hs₁ : m₁.loadInt (ρ₁.base r + BitVec.ofNat 64 off) i64.bytes = some i₁)
    (hs₂ : m₂.loadInt (ρ₂.base r + BitVec.ofNat 64 off) i64.bytes = some i₂) :
    ZSMemRel cfg ρ₁ ρ₂
      (storeMem m₁ i64 (ρ₁.base r + BitVec.ofNat 64 off) v₁)
      (storeMem m₂ i64 (ρ₂.base r + BitVec.ofNat 64 off) v₂) := by
  have hsd_le := hvp.valid₁.structSize r hr sd hsd
  obtain ⟨hck_ne, _, _, hhi_sz, hslot_all⟩ := zsCheckHomogPtrSpan_sound hhom
  obtain ⟨hoff8, hslot_eq⟩ := hslot_all off hlo hhi hdvd
  have hi64 : i64.bytes = 8 := rfl
  have h8le : i64.bytes ≤ 2 ^ 64 := by decide
  have hnot_other : ∀ (ρ : Placement) (hV : ZSValidPlacement cfg ρ)
      (hsz_r : sd.size ≤ ρ.size r)
      (r' : RegionId) (hr' : r' < cfg.numRegions) (off' : Nat) (hoff' : off' < ρ.size r')
      (hdiff : r' ≠ r ∨ off' / 8 ≠ off / 8 ∨ sd.size ≤ off'),
      ¬ ((ρ.base r' + BitVec.ofNat 64 off' - (ρ.base r + BitVec.ofNat 64 off)).toNat <
          i64.bytes) := by
    intro ρ hV hsz_r r' hr' off' hoff' hdiff hlt
    let k := (ρ.base r' + BitVec.ofNat 64 off' - (ρ.base r + BitVec.ofNat 64 off)).toNat
    have hk : k < 8 := by omega
    have hself : BitVec.ofNat 64 k =
        ρ.base r' + BitVec.ofNat 64 off' - (ρ.base r + BitVec.ofNat 64 off) :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
    have heq : ρ.base r + BitVec.ofNat 64 (off + k) = ρ.base r' + BitVec.ofNat 64 off' := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hself, BitVec.add_comm (ρ.base r + _),
        BitVec.sub_add_cancel]
    by_cases hrr : r' = r
    · subst r'
      have hidx := hV.add_ofNat_inj hr (by omega) (by omega) heq
      rcases hdiff with hne | hqne | hge
      · exact hne rfl
      · omega
      · omega
    · exact hV.disjoint r' hr' r hr hrr _ ⟨off', hoff', rfl⟩ ⟨off + k, by omega, heq.symm⟩
  have hbytes : ∀ (ρ : Placement), sd.size ≤ ρ.size r → ∀ i < i64.bytes,
      inRegion ρ r (ρ.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := fun ρ hsz_r i hi =>
    ⟨off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  have hslot_unmod : ∀ (ρ : Placement) (hV : ZSValidPlacement cfg ρ) (hsz_r : sd.size ≤ ρ.size r)
      (m : Mem 64) (v : BitVec 64) (r' : RegionId) (hr' : r' < cfg.numRegions) (sd' : ZSStructDesc)
      (hsd' : cfg.struct? r' = some sd') (q : Nat) (hq : sd'.slotKind q ≠ .scal)
      (hsame : ¬ (r' = r ∧ q = off / 8)),
      loadVal (storeMem m i64 (ρ.base r + BitVec.ofNat 64 off) v) i64
        (ρ.base r' + BitVec.ofNat 64 (8 * q)) =
      loadVal m i64 (ρ.base r' + BitVec.ofNat 64 (8 * q)) := by
    intro ρ hV hsz_r m v r' hr' sd' hsd' q hq hsame
    have hq_bd := zs_slotKind_ne_scal_bounds hq
    have hsd'_le := hV.structSize r' hr' sd' hsd'
    apply zs_loadVal_congr; intro i hi
    have hdiff : r' ≠ r ∨ (8 * q + i) / 8 ≠ off / 8 ∨ sd.size ≤ 8 * q + i := by
      by_cases hrr : r' = r
      · subst hrr; have : q ≠ off / 8 := fun h => hsame ⟨rfl, h⟩; exact Or.inr (Or.inl (by omega))
      · exact Or.inl hrr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, zs_storeMem_get? h8le]
    have hnot := hnot_other ρ hV hsz_r r' hr' (8 * q + i) (by omega) hdiff
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot),
      Option.none_or]
  have hfr_step : ∀ (ρ : Placement) (hV : ZSValidPlacement cfg ρ) (hsz_r : sd.size ≤ ρ.size r)
      (m : Mem 64) (v : BitVec 64)
      (hfr_old : ∀ r' < cfg.numRegions, ∀ sd', cfg.struct? r' = some sd' →
        ZSFieldRangeOk ρ r' sd' m)
      (r' : RegionId) (hr' : r' < cfg.numRegions) (sd' : ZSStructDesc)
      (hsd' : cfg.struct? r' = some sd'),
      ZSFieldRangeOk ρ r' sd' (storeMem m i64 (ρ.base r + BitVec.ofNat 64 off) v) := by
    intro ρ hV hsz_r m v hfr_old r' hr' sd' hsd'
    by_cases hrr : r' = r
    · subst r'; rw [hsd] at hsd'; cases hsd'
      intro fr hfr hbd bs hbs
      have hnov : zsFieldRangeOverlaps fr lo hi 8 = false := by
        simpa [Bool.not_eq_true'] using List.all_eq_true.mp hfr_nov fr hfr
      exact zs_store_fieldRange_same_disjoint hV hr hsd h8le hlo hhi hhi_sz
        hfr hbd hnov (hfr_old r hr sd hsd) hbs
    · exact zs_store_fieldRanges_other_region hV hr hr' hrr hsd' h8le (hbytes ρ hsz_r)
        (hfr_old r' hr' sd' hsd')
  refine {
    dom₁ := fun p hp => hm.dom₁ p ((zs_storeMem_preserves_isSome hs₁ h8le).mp hp)
    dom₂ := fun p hp => hm.dom₂ p ((zs_storeMem_preserves_isSome hs₂ h8le).mp hp)
    mappedEq := fun r' hr' off' hoff' =>
      (zs_storeMem_preserves_isSome hs₁ h8le).trans <|
        (hm.mappedEq r' hr' off' hoff').trans
          (zs_storeMem_preserves_isSome hs₂ h8le).symm
    scalarBytes := fun r' hr' off' hoff' hsc => by
      by_cases hsame : r' = r ∧ off' / 8 = off / 8 ∧ off' < sd.size
      · rcases hsame with ⟨hrr, hqeq, hlt⟩
        subst hrr
        unfold ZSCfg.isScalarByte at hsc; rw [hsd] at hsc
        unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot at hsc
        simp only [hlt, ↓reduceIte, hqeq, hslot_eq] at hsc
        cases hck_c : ck with
        | scal => exact absurd hck_c hck_ne
        | shiftedCap r'' hh'' =>
          have hvle := ZSValRel.le_sound hvp hle hv
          rw [hck_c] at hvle
          have hveq : v₁ = v₂ := hvle.1
          subst hveq
          rw [zs_storeMem_get? h8le, zs_storeMem_get? h8le]
          have hdiff : ρ₂.base r' + BitVec.ofNat 64 off' - (ρ₂.base r' + BitVec.ofNat 64 off) =
              ρ₁.base r' + BitVec.ofNat 64 off' - (ρ₁.base r' + BitVec.ofNat 64 off) :=
            zs_bv64_base_sub_base (ρ₁.base r') (ρ₂.base r') _ _
          rw [hdiff, hm.scalarBytes r' hr' off' hoff' (by
            unfold ZSCfg.isScalarByte; rw [hsd]; unfold ZSStructDesc.isScalarByte
            simp only [hlt, ↓reduceIte, hqeq]; unfold ZSStructDesc.isPureScalarSlot
            rw [hslot_eq, hck_c])]
        | ptr _ _ | optPtr _ | optPtrOff _ | shiftedBase _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
          rw [hck_c] at hsc; cases hsc
      · have hdiff : r' ≠ r ∨ off' / 8 ≠ off / 8 ∨ sd.size ≤ off' := by
          by_cases h1 : r' = r
          · by_cases h2 : off' / 8 = off / 8
            · exact Or.inr (Or.inr (by omega))
            · exact Or.inr (Or.inl h2)
          · exact Or.inl h1
        have hnot1 := hnot_other ρ₁ hvp.valid₁ hsd_le r' hr' off' hoff' hdiff
        have hnot2 := hnot_other ρ₂ hvp.valid₂ ((hvp.sameSize r hr) ▸ hsd_le) r' hr' off'
          ((hvp.sameSize r' hr') ▸ hoff') hdiff
        rw [zs_storeMem_get? h8le, zs_storeMem_get? h8le,
          List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot1),
          List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot2),
          Option.none_or, Option.none_or]
        exact hm.scalarBytes r' hr' off' hoff' hsc
    ptrSlots := fun r' hr' sd' hsd' q hq pv₁ pv₂ hpl₁ hpl₂ => by
      by_cases hsame : r' = r ∧ q = off / 8
      · rcases hsame with ⟨rfl, rfl⟩
        rw [hsd] at hsd'; cases hsd'
        have hq_mul : 8 * (off / 8) = off := by omega
        rw [hq_mul, zs_loadVal_storeMem_self_i64, Option.some.injEq] at hpl₁ hpl₂
        subst hpl₁; subst hpl₂; rw [hslot_eq]
        exact ZSValRel.le_sound hvp hle hv
      · rw [hslot_unmod ρ₁ hvp.valid₁ hsd_le m₁ v₁ r' hr' sd' hsd' q hq hsame] at hpl₁
        rw [hslot_unmod ρ₂ hvp.valid₂ ((hvp.sameSize r hr) ▸ hsd_le) m₂ v₂
          r' hr' sd' hsd' q hq hsame] at hpl₂
        exact hm.ptrSlots r' hr' sd' hsd' q hq pv₁ pv₂ hpl₁ hpl₂
    fieldRanges₁ := hfr_step ρ₁ hvp.valid₁ hsd_le m₁ v₁ hm.fieldRanges₁
    fieldRanges₂ := hfr_step ρ₂ hvp.valid₂ ((hvp.sameSize r hr) ▸ hsd_le) m₂ v₂ hm.fieldRanges₂
  }

private theorem zs_store_tyBytes_lt64 {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {a₁ : BitVec 64} {bs₁ : List UInt8}
    (hbs₁ : m₁.loadBytes a₁ t.bytes = some bs₁) : t.bytes < 2 ^ 64 := by
  by_cases hlt : t.bytes < 2 ^ 64
  · exact hlt
  · exfalso
    have hge : 2 ^ 64 ≤ t.bytes := Nat.le_of_not_lt hlt
    let k := (0#64 - a₁).toNat
    have hk : k < t.bytes := Nat.lt_of_lt_of_le (BitVec.isLt _) hge
    obtain ⟨hbs1_len, hget⟩ := zs_loadBytes_eq_some_iff.mp hbs₁
    have hzero_addr : a₁ + BitVec.ofNat 64 k = 0#64 := by
      have hself : BitVec.ofNat 64 k = 0#64 - a₁ :=
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
    have hmap0 : (m₁.get? 0#64).isSome := by
      rw [← hzero_addr, hget k hk, List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨r0, hr0, o0, ho0, h0eq⟩ := hm.dom₁ 0#64 hmap0
    exact hV₁.add_ofNat_ne_zero hr0 (by omega) h0eq.symm

private theorem zs_store_scalar_slot_no_shcap_disjoint {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {sd : ZSStructDesc} (hsd : cfg.struct? r = some sd)
    {t : Ty} {a₁ a₂ : BitVec 64}
    (hbytes : ∀ i < t.bytes, ∃ off < ρ₁.size r,
      a₁ + BitVec.ofNat 64 i = ρ₁.base r + BitVec.ofNat 64 off ∧
      a₂ + BitVec.ofNat 64 i = ρ₂.base r + BitVec.ofNat 64 off ∧
      sd.size ≤ off) :
    ∀ q, sd.slotKind q ≠ .scal →
      ∀ i < 8, ¬ ((ρ₁.base r + BitVec.ofNat 64 (8 * q + i) - a₁).toNat < t.bytes) := by
  intro q hq i hi hlt
  have hq_bd := zs_slotKind_ne_scal_bounds hq
  have hsd_le := hvp.valid₁.structSize r hr sd hsd
  obtain ⟨o, ho, ha1_eq, _, hge⟩ := hbytes _ hlt
  have hself : BitVec.ofNat 64 (ρ₁.base r + BitVec.ofNat 64 (8 * q + i) - a₁).toNat =
      ρ₁.base r + BitVec.ofNat 64 (8 * q + i) - a₁ :=
    BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
  rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha1_eq
  have hoeq := hvp.valid₁.add_ofNat_inj hr (by omega) (by omega) ha1_eq
  omega

/-- Soundness of `zsCheckStoreAddrHdr` under `ZSValidPair` alone (no `ZSGoodPair` needed!). -/
theorem zs_store_reloc_hdr_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {vk ak : ZSRKind}
    (hchk : zsCheckStoreAddrHdr cfg t vk ak = true)
    {v₁ v₂ : Val t} (hv : ZSValRel cfg ρ₁ ρ₂ vk t v₁ v₂)
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {i₁ i₂ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁)
    (hs₂ : m₂.loadInt a₂ t.bytes = some i₂) :
    ZSMemRel cfg ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) := by
  have hbs₁ : ∃ bs, m₁.loadBytes a₁ t.bytes = some bs := by
    rw [mem_loadInt_def] at hs₁; peel1 hs₁ => bs hbs; exact ⟨bs, rfl⟩
  obtain ⟨bs₁, hbs₁⟩ := hbs₁
  have htb_lt64 := zs_store_tyBytes_lt64 hvp.valid₁ hm hbs₁
  have htb_le64 : t.bytes ≤ 2 ^ 64 := Nat.le_of_lt htb_lt64
  have hv_eq_of_scal : vk.isScal = true → v₁ = v₂ := by
    intro hsc; cases vk <;> simp [ZSRKind.isScal] at hsc; exact hv.1
  cases ak with
  | hdr r lo hi step =>
    dsimp only [zsCheckStoreAddrHdr] at hchk
    split at hchk
    · next hr =>
      rcases ha with ⟨_, off, hlo, hhi, hdvd, _, rfl, rfl⟩
      cases hst : cfg.struct? r with
      | none => rw [hst] at hchk; cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        have hsd_le := hvp.valid₁.structSize r hr sd hst
        split at hchk
        · next hspan =>
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨_, _, hhi_sz, hsc_all⟩ := zsCheckScalarSpan_sound hspan
          have hsh : ρ₂.base r + BitVec.ofNat 64 off =
              (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
            (zs_bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
          refine zs_store_scal_core hvp hm htb_le64 hs₁ hs₂ hr (hv_eq_of_scal hchk.1) hsh
            ?_ ?_ ?_
          · intro i hi'
            refine ⟨off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
              by rw [BitVec.add_assoc, ← BitVec.ofNat_add], ?_⟩
            unfold ZSCfg.isScalarByte; rw [hst]
            exact (hsc_all (off + i) (by omega) (by omega)).2
          · intro sd' hsd' q hq i hi8 hlt
            rw [hst] at hsd'; cases hsd'
            have hq_bd := zs_slotKind_ne_scal_bounds hq
            let k := (ρ₁.base r + BitVec.ofNat 64 (8 * q + i) -
              (ρ₁.base r + BitVec.ofNat 64 off)).toNat
            have hk : k < t.bytes := hlt
            have hself : BitVec.ofNat 64 k =
                ρ₁.base r + BitVec.ofNat 64 (8 * q + i) - (ρ₁.base r + BitVec.ofNat 64 off) :=
              BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
            have heq : ρ₁.base r + BitVec.ofNat 64 (off + k) =
                ρ₁.base r + BitVec.ofNat 64 (8 * q + i) := by
              rw [BitVec.ofNat_add, ← BitVec.add_assoc, hself, BitVec.add_comm (ρ₁.base r + _),
                BitVec.sub_add_cancel]
            have hidx := hvp.valid₁.add_ofNat_inj hr (by omega) (by omega) heq
            have hsc_q := (hsc_all (off + k) (by omega) (by omega)).1
            rw [show (off + k) / 8 = q by omega] at hsc_q
            exact hq hsc_q
          · intro sd' hsd'; rw [hst] at hsd'; cases hsd'
            exact zs_store_fieldRanges_same_scal hvp hr hst htb_lt64 hlo hhi hhi_sz hchk.2 hv hm
        · split at hchk
          · next hti64 =>
            simp only [beq_iff_eq] at hti64; subst hti64
            cases hhom : zsCheckHomogPtrSpan sd lo hi step with
            | none => rw [hhom] at hchk; cases hchk
            | some ck =>
              rw [hhom] at hchk; simp only [Bool.and_eq_true] at hchk
              exact zs_store_hdr_ptr_sound hvp hm hr hst hhom hlo hhi hdvd hchk.1 hchk.2 hv
                hs₁ hs₂
          · cases hchk
    · cases hchk
  | _ => cases hchk

/-- Soundness of full `zsCheckStoreAddr` under `ZSGoodPair`. -/
theorem zs_store_reloc_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hg : ZSGoodPair cfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {vk ak : ZSRKind} {refK? : Option ZSRKind}
    (hchk : zsCheckStoreAddr cfg t vk ak = some refK?)
    {v₁ v₂ : Val t} (hv : ZSValRel cfg ρ₁ ρ₂ vk t v₁ v₂)
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {i₁ i₂ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁)
    (hs₂ : m₂.loadInt a₂ t.bytes = some i₂) :
    ZSMemRel cfg ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) ∧
      ∀ rk, refK? = some rk → ZSValRel cfg ρ₁ ρ₂ rk i64 a₁ a₂ := by
  have hbs_of_li : ∀ {m : Mem 64} {a : BitVec 64} {i : Int},
      m.loadInt a t.bytes = some i → ∃ bs, m.loadBytes a t.bytes = some bs := by
    intro m a i h; rw [mem_loadInt_def] at h; peel1 h => bs hbs; exact ⟨bs, rfl⟩
  obtain ⟨bs₁, hbs₁⟩ := hbs_of_li hs₁
  obtain ⟨bs₂, hbs₂⟩ := hbs_of_li hs₂
  have htb_lt64 := zs_store_tyBytes_lt64 hg.valid₁ hm hbs₁
  have htb_le64 : t.bytes ≤ 2 ^ 64 := Nat.le_of_lt htb_lt64
  have hv_eq_of_scal : vk.isScal = true → v₁ = v₂ := by
    intro hsc; cases vk <;> simp [ZSRKind.isScal] at hsc; exact hv.1
  cases ak with
  | hdr r lo hi step =>
    dsimp only [zsCheckStoreAddr] at hchk
    split at hchk
    · next hr =>
      cases hst : cfg.struct? r with
      | none =>
        rcases ha with ⟨_, off, _, _, _, _, rfl, rfl⟩
        rw [hst] at hchk; dsimp only at hchk
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases hchk
          have hsh : ρ₂.base r + BitVec.ofNat 64 off =
              (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
            (zs_bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
          obtain ⟨_, hin⟩ := zs_goodPair_access_inRegion hg hm hr (Or.inr hsh) hcond.1
            (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
          refine ⟨zs_store_scal_core hg.toValidPair hm htb_le64 hs₁ hs₂ hr
            (hv_eq_of_scal hcond.2) hsh ?_ ?_ ?_, fun _ h => by cases h⟩
          · intro i hi'
            obtain ⟨o, ho, h1, h2⟩ := hin i hi'
            exact ⟨o, ho, h1, h2, by unfold ZSCfg.isScalarByte; rw [hst]⟩
          · intro sd hsd; rw [hst] at hsd; cases hsd
          · intro sd hsd; rw [hst] at hsd; cases hsd
        · cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        have hsh : zsCheckStoreAddrHdr cfg t vk (.hdr r lo hi step) = true ∧ refK? = none := by
          unfold zsCheckStoreAddrHdr; simp only [hr, ↓reduceIte, hst]
          split at hchk
          · next hsp =>
            simp only [hsp, ↓reduceIte] at hchk ⊢
            split at hchk
            · next hc => cases hchk; exact ⟨hc, rfl⟩
            · cases hchk
          · next hsp =>
            simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
            split at hchk
            · next h64 =>
              simp only [h64, ↓reduceIte] at hchk ⊢
              cases hhom : zsCheckHomogPtrSpan sd lo hi step with
              | none => rw [hhom] at hchk; cases hchk
              | some ck =>
                rw [hhom] at hchk; dsimp only at hchk ⊢
                split at hchk
                · next hle => cases hchk; exact ⟨hle, rfl⟩
                · cases hchk
            · cases hchk
        exact ⟨zs_store_reloc_hdr_sound hg.toValidPair hm hsh.1 hv ha hs₁ hs₂,
          fun _ h => by rw [hsh.2] at h; cases h⟩
    · cases hchk
  | ptr r bnd =>
    cases bnd with
    | tail hh hi =>
      dsimp only [zsCheckStoreAddr] at hchk
      split at hchk
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hr, hhi⟩, htb_pos⟩, htb_le⟩, hvsc⟩
        rcases ha with ⟨_, _, off, ho1, ho2, rfl, rfl⟩
        have hsh : ρ₂.base r + BitVec.ofNat 64 off =
            (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
          (zs_bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
        obtain ⟨_, hin⟩ := zs_goodPair_access_inRegion hg hm hr (Or.inr hsh) htb_pos
          (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
        cases hst : cfg.struct? r with
        | none =>
          rw [hst] at hchk; cases hchk
          refine ⟨zs_store_scal_core hg.toValidPair hm htb_le64 hs₁ hs₂ hr
            (hv_eq_of_scal hvsc) hsh ?_ ?_ ?_, fun _ h => by cases h⟩
          · intro i hi'; obtain ⟨o, ho, h1, h2⟩ := hin i hi'
            exact ⟨o, ho, h1, h2, by unfold ZSCfg.isScalarByte; rw [hst]⟩
          · intro sd hsd; rw [hst] at hsd; cases hsd
          · intro sd hsd; rw [hst] at hsd; cases hsd
        | some sd =>
          rw [hst] at hchk; dsimp only at hchk
          split at hchk
          · next hsdh =>
            cases hchk
            have hbytes_ge : ∀ i < t.bytes, ∃ o < ρ₁.size r,
                ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                  ρ₁.base r + BitVec.ofNat 64 o ∧
                ρ₂.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                  ρ₂.base r + BitVec.ofNat 64 o ∧ sd.size ≤ o := fun i hi' => by
              obtain ⟨o, ho, h1, h2⟩ := hin i hi'
              have hge := zs_tail_offset_ge hg.valid₁ hr hhi ho1 ho2
                (by omega) ho h1
              exact ⟨o, ho, h1, h2, by omega⟩
            refine ⟨zs_store_scal_core hg.toValidPair hm htb_le64 hs₁ hs₂ hr
              (hv_eq_of_scal hvsc) hsh ?_ ?_ ?_, fun _ h => by cases h⟩
            · intro i hi'; obtain ⟨o, ho, h1, h2, hge⟩ := hbytes_ge i hi'
              refine ⟨o, ho, h1, h2, ?_⟩
              unfold ZSCfg.isScalarByte; rw [hst]; unfold ZSStructDesc.isScalarByte
              simp [show ¬ o < sd.size by omega]
            · intro sd' hsd'; rw [hst] at hsd'; cases hsd'
              exact zs_store_scalar_slot_no_shcap_disjoint hg.toValidPair hr hst hbytes_ge
            · intro sd' hsd'; rw [hst] at hsd'; cases hsd'
              have hfr_aux : ∀ (ρ : Placement) (hV : ZSValidPlacement cfg ρ)
                  (hsz_eq : ρ.size r = ρ₁.size r) (m : Mem 64) (v : Val t),
                  ZSFieldRangeOk ρ r sd m →
                  (∀ i < t.bytes, ∃ o < ρ₁.size r,
                    ρ.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                      ρ.base r + BitVec.ofNat 64 o ∧ sd.size ≤ o) →
                  ZSFieldRangeOk ρ r sd
                    (storeMem m t (ρ.base r + BitVec.ofNat 64 off) v) := by
                intro ρ hV hsz_eq m v hfold hby fr hfr hbd bs hbs
                have hsd_le := hV.structSize r hr sd hst
                have hbs_old : m.loadBytes (ρ.base r + BitVec.ofNat 64 fr.off) fr.width =
                    some bs := by
                  rw [← hbs]; apply zs_loadBytes_congr; intro i hi_i
                  rw [zs_storeMem_get? htb_le64]
                  have hnot : ¬ ((ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
                      (ρ.base r + BitVec.ofNat 64 off)).toNat < t.bytes) := by
                    intro hlt
                    obtain ⟨o, ho, ha_eq, hge⟩ := hby _ hlt
                    have hself : BitVec.ofNat 64
                        (ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
                          (ρ.base r + BitVec.ofNat 64 off)).toNat =
                        ρ.base r + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i -
                          (ρ.base r + BitVec.ofNat 64 off) :=
                      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
                    rw [hself, BitVec.add_comm, BitVec.sub_add_cancel, BitVec.add_assoc,
                      ← BitVec.ofNat_add] at ha_eq
                    have hidx := hV.add_ofNat_inj hr (by omega) (by omega) ha_eq
                    omega
                  rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
                exact hfold fr hfr hbd bs hbs_old
              exact ⟨hfr_aux ρ₁ hg.valid₁ rfl m₁ v₁ (hm.fieldRanges₁ r hr sd hst)
                  (fun i hi' => let ⟨o, ho, h1, _, hg'⟩ := hbytes_ge i hi'; ⟨o, ho, h1, hg'⟩),
                hfr_aux ρ₂ hg.valid₂ (hg.sameSize r hr).symm m₂ v₂ (hm.fieldRanges₂ r hr sd hst)
                  (fun i hi' => let ⟨o, ho, _, h2, hg'⟩ := hbytes_ge i hi'; ⟨o, ho, h2, hg'⟩)⟩
          · cases hchk
      · cases hchk
    | unbnd | bnd _ | strictInReg | room _ =>
      dsimp only [zsCheckStoreAddr] at hchk
      split at hchk
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hr, hsc_reg⟩, htb⟩, hvsc⟩
        cases hchk
        have hptr_rel := zs_rel_of_ptrLike hg.valid₁ ha (Or.inl ⟨_, rfl⟩)
        obtain ⟨hsh, hin⟩ := zs_goodPair_access_inRegion hg hm hr hptr_rel htb
          (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
        have hst_none : cfg.struct? r = none := by
          unfold ZSCfg.isScalarRegion at hsc_reg
          cases hst : cfg.struct? r with
          | none => rfl
          | some _ => rw [hst] at hsc_reg; cases hsc_reg
        refine ⟨zs_store_scal_core hg.toValidPair hm htb_le64 hs₁ hs₂ hr
          (hv_eq_of_scal hvsc) hsh ?_ ?_ ?_, fun _ h => by cases h⟩
        · intro i hi'; obtain ⟨o, ho, h1, h2⟩ := hin i hi'
          exact ⟨o, ho, h1, h2, by unfold ZSCfg.isScalarByte; rw [hst_none]⟩
        · intro sd hsd; rw [hst_none] at hsd; cases hsd
        · intro sd hsd; rw [hst_none] at hsd; cases hsd
      · cases hchk
  | optPtr r | optPtrOff r =>
    dsimp only [zsCheckStoreAddr] at hchk
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hr, hsc_reg⟩, htb⟩, hvsc⟩
      cases hchk
      have hptr_rel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r :=
        zs_rel_of_ptrLike hg.valid₁ ha (by first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr
          rfl))
      obtain ⟨hsh, hin⟩ := zs_goodPair_access_inRegion hg hm hr hptr_rel htb
        (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
      have hst_none : cfg.struct? r = none := by
        unfold ZSCfg.isScalarRegion at hsc_reg
        cases hst : cfg.struct? r with
        | none => rfl
        | some _ => rw [hst] at hsc_reg; cases hsc_reg
      refine ⟨zs_store_scal_core hg.toValidPair hm htb_le64 hs₁ hs₂ hr
        (hv_eq_of_scal hvsc) hsh ?_ ?_ ?_, fun rk hrk => by cases hrk; exact ⟨hr, hsh⟩⟩
      · intro i hi'; obtain ⟨o, ho, h1, h2⟩ := hin i hi'
        exact ⟨o, ho, h1, h2, by unfold ZSCfg.isScalarByte; rw [hst_none]⟩
      · intro sd hsd; rw [hst_none] at hsd; cases hsd
      · intro sd hsd; rw [hst_none] at hsd; cases hsd
    · cases hchk
  | scal _ | optHdr _ _ | shiftedBase _ _ | wrapLimit _ => cases hchk

/-! ## 5. Post-Dereference Address Refinement (`zs_applyAddrRef_sound`) -/

theorem zs_applyAddrRef_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {a : Arg K i64} {a₁ a₂ : BitVec 64}
    (ha₁ : evalArg vs₁ a = some a₁) (ha₂ : evalArg vs₂ a = some a₂)
    {refK? : Option ZSRKind}
    (href : ∀ rk, refK? = some rk → ZSValRel cfg ρ₁ ρ₂ rk i64 a₁ a₂) :
    ZSEnvRel cfg ρ₁ ρ₂ nv (zsApplyAddrRef env (zsArgLevel? nv a) refK?) vs₁ vs₂ := by
  cases a with
  | imm _ => exact henv
  | var idx =>
    dsimp only [zsArgLevel?]
    split
    · next hlt =>
      cases refK? with
      | none => exact henv
      | some rk =>
        dsimp only [zsApplyAddrRef]
        refine ⟨henv.len₁, henv.len₂, fun l vi hl hfd => ?_⟩
        by_cases heq : l = nv - 1 - idx
        · subst heq
          rw [Trie.find?_insert_self] at hfd; cases hfd
          have hsub : nv - 1 - (nv - 1 - idx) = idx := by
            have hj : ∀ (a b : Nat), a < b → b - 1 - (b - 1 - a) = a := fun _ _ _ => by omega
            exact hj idx nv hlt
          rw [hsub]
          dsimp only [evalArg, lookupV] at ha₁ ha₂
          cases hg1 : listGet? vs₁ idx with
          | none => rw [hg1] at ha₁; cases ha₁
          | some p1 =>
            rw [hg1] at ha₁; rcases p1 with ⟨t1, v1⟩
            cases t1 with
            | bool | float _ | pair _ _ => cases ha₁
            | bits n1 =>
              dsimp only [castTy] at ha₁
              split at ha₁
              · next hn1 =>
                subst hn1; simp only [Option.some.injEq] at ha₁; subst ha₁
                cases hg2 : listGet? vs₂ idx with
                | none => rw [hg2] at ha₂; cases ha₂
                | some p2 =>
                  rw [hg2] at ha₂; rcases p2 with ⟨t2, v2⟩
                  cases t2 with
                  | bool | float _ | pair _ _ => cases ha₂
                  | bits n2 =>
                    dsimp only [castTy] at ha₂
                    split at ha₂
                    · next hn2 =>
                      subst hn2; simp only [Option.some.injEq] at ha₂; subst ha₂
                      exact ⟨i64, v1, v2, rfl, rfl, .ofKind (href rk rfl)⟩
                    · cases ha₂
              · cases ha₁
        · rw [Trie.find?_insert_ne env _ heq] at hfd
          exact henv.entries l vi hl hfd
    · exact henv

end

#assert_std3 zs_loadBytes_eq_some_iff
#assert_std3 zs_loadBytes_isSome_iff
#assert_std3 zs_loadBytes_congr
#assert_std3 zs_loadVal_congr
#assert_std3 zs_loadVal_some_loadBytes
#assert_std3 zs_loadVal_i64_of_loadBytes
#assert_std3 zs_storeBytes_get?
#assert_std3 zs_storeMem_get?
#assert_std3 zs_storeMem_preserves_isSome
#assert_std3 zs_loadBytes_storeBytes_self
#assert_std3 zs_loadVal_storeMem_self_i64
#assert_std3 zs_int_ofBytes_eq_nat
#assert_std3 zs_nat_ofBytes_toBytes_bits
#assert_std3 zsCheckScalarSpan_sound
#assert_std3 zsCheckHomogPtrSpan_sound
#assert_std3 zs_loadVal_hdr_isSome
#assert_std3 zs_loadInt_hdr_isSome
#assert_std3 zs_load_reloc_hdr_sound
#assert_std3 zs_load_reloc_sound
#assert_std3 zs_store_reloc_hdr_sound
#assert_std3 zs_store_reloc_sound
#assert_std3 zs_applyAddrRef_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
