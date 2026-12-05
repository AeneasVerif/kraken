/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocMemBase
import LeanQbe.T.OpsLemmas

/-!
# Memory Load/Store Relocation Soundness (`RelocMemLemmas`)

Proves `Kraken.Mem 64` soundness of `checkLoadAddrHdr` / `checkStoreAddrHdr` (needing only
`ValidPair`, ZERO `GoodPair`) and full `checkLoadAddr` (`load_reloc_sound`) /
`checkStoreAddr` (`store_reloc_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std
open Std.ExtHashMap

public section

/-! ## 1. Span Helpers & `ValidPair` Header-Only Load/Store Soundness -/

theorem checkHomogPtrSpan_sound {sd : StructDesc} {lo hi step : Nat} {ck : CellKind}
    (h : sd.checkHomogPtrSpan lo hi step = some ck) :
    ck ≠ .scal ∧ lo ≤ hi ∧ lo % 8 = 0 ∧ hi + 8 ≤ sd.size ∧
      ∀ off, lo ≤ off → off ≤ hi → step ∣ (off - lo) →
        off % 8 = 0 ∧ sd.slotKind (off / 8) = ck := by
  unfold StructDesc.checkHomogPtrSpan at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨hlo_hi, hlo8⟩, hhi_sz⟩
    dsimp only at h
    cases hck0 : sd.slotKind (lo / 8) with
    | scal => rw [hck0] at h; cases h
    | ptr _ _ | ptrSlack _ _ | optPtr _ _ =>
      rw [hck0] at h; dsimp only at h
      split at h
      · next heq =>
        simp only [beq_iff_eq] at heq; cases h
        refine ⟨(by intro h'; cases h'), hlo_hi, hlo8, hhi_sz, fun off h1 h2 _ => ?_⟩
        have : off = lo := by omega
        subst this
        exact ⟨hlo8, hck0⟩
      · split at h
        · next hst =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
          rcases hst with ⟨hst_pos, hst8⟩
          split at h
          · next hall =>
            cases h
            have hloop : ∀ count q,
                sd.allSameSlotAux (sd.slotKind (lo / 8)) (step / 8) count q = true →
                ∀ k < count, sd.slotKind (q + k * (step / 8)) = sd.slotKind (lo / 8) := by
              intro count
              induction count with
              | zero => intro _ _ _ hk; cases hk
              | succ c ihc =>
                intro q ha k hk
                dsimp only [StructDesc.allSameSlotAux] at ha
                simp only [Bool.and_eq_true, beq_iff_eq] at ha
                cases k with
                | zero => simpa using ha.1
                | succ k' =>
                  have := ihc (q + step / 8) ha.2 k' (by omega)
                  have heq : q + step / 8 + k' * (step / 8) = q + (k' + 1) * (step / 8) := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  rw [heq] at this; exact this
            refine ⟨(by intro h'; cases h'), hlo_hi, hlo8, hhi_sz, fun off h1 h2 hdvd => ?_⟩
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

private theorem loadScalInfo_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} (t : Ty) (v : Val t) :
    ScalRel cfg ρ₁ ρ₂ (loadScalInfo t) t v := by
  cases t with
  | bits n =>
    match n with
    | 8 => exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
    | 16 => exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
    | 32 => exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
    | n' =>
      by_cases h8 : n' = 8
      · subst h8; exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
      · by_cases h16 : n' = 16
        · subst h16; exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
        · by_cases h32 : n' = 32
          · subst h32; exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v.isLt, Nat.one_dvd _⟩
          · unfold loadScalInfo
            split
            · next heq => cases heq; exact absurd rfl h8
            · next heq => cases heq; exact absurd rfl h16
            · next heq => cases heq; exact absurd rfl h32
            · trivial
  | bool | float _ | pair _ _ => trivial

private theorem loadBytes_hdr_isSome {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {off n : Nat} (hbd : off + n ≤ ρ₁.size r)
    {bs₁ : List UInt8} (hbs₁ : m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 off) n = some bs₁) :
    ∃ bs₂, m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 off) n = some bs₂ := by
  obtain ⟨hlen, hget⟩ := loadBytes_eq_some_iff.mp hbs₁
  have his : (m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 off) n).isSome := by
    rw [loadBytes_isSome_iff]
    intro i hi
    have h1i : (m₁.get? (ρ₁.base r + BitVec.ofNat 64 (off + i))).isSome := by
      have heq : ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
          ρ₁.base r + BitVec.ofNat 64 (off + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [← heq, hget i hi, List.getElem?_eq_getElem (by omega)]; rfl
    have heq2 : ρ₂.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
        ρ₂.base r + BitVec.ofNat 64 (off + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [heq2]
    exact (hm.mappedEq r hr (off + i) (by omega)).mp h1i
  exact Option.isSome_iff_exists.mp his

/-- Any mapped `.hdr` load in run 1 is guaranteed mapped in run 2 under `ValidPair` + `MemRel`. -/
theorem loadVal_hdr_isSome {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {ak resK : RKind} (hchk : checkLoadAddrHdr cfg t ak = some resK)
    {a₁ a₂ : BitVec 64} (ha : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {v₁ : Val t} (hl₁ : loadVal m₁ t a₁ = some v₁) :
    ∃ v₂, loadVal m₂ t a₂ = some v₂ := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkLoadAddrHdr] at hchk
    split at hchk
    · next hr =>
      rcases ha with ⟨_, off, hlo, hhi, _, _, rfl, rfl⟩
      cases hst : cfg.struct? r with
      | none => rw [hst] at hchk; cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        have hsd_le := hvp.valid₁.structSize r hr sd hst
        split at hchk
        · next hspan =>
          obtain ⟨_, _, hhi_sz, hsc_all⟩ := checkScalarSpan_sound hspan
          have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
              loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
            apply loadVal_congr
            intro i hi
            have h1 : ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                ρ₁.base r + BitVec.ofNat 64 (off + i) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have h2 : ρ₂.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                ρ₂.base r + BitVec.ofNat 64 (off + i) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [h1, h2]
            have hsb : cfg.isScalarByte r (off + i) = true := by
              unfold RelocCfg.isScalarByte; rw [hst]
              exact hsc_all (off + i) (by omega) (by omega)
            exact hm.scalarBytes r hr (off + i) (by omega) hsb
          exact ⟨v₁, heq_lv.symm.trans hl₁⟩
        · split at hchk
          · next hti64 =>
            simp only [beq_iff_eq] at hti64; subst hti64
            cases hhom : sd.checkHomogPtrSpan lo hi step with
            | none => rw [hhom] at hchk; cases hchk
            | some ck =>
              obtain ⟨_, _, _, hhi_sz, _⟩ := checkHomogPtrSpan_sound hhom
              obtain ⟨bs₁, hbs₁⟩ := loadVal_some_loadBytes hl₁
              have hi64 : i64.bytes = 8 := rfl
              rw [hi64] at hbs₁
              obtain ⟨bs₂, hbs₂⟩ := loadBytes_hdr_isSome hm hr (by omega) hbs₁
              exact ⟨BitVec.ofInt 64 (Int.ofBytes bs₂), loadVal_i64_of_loadBytes hbs₂⟩
          · cases hchk
    · cases hchk
  | scal _ | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases hchk

/-- Any mapped `.hdr` store-probe in run 1 is guaranteed mapped in run 2 under `ValidPair`. -/
theorem loadInt_hdr_isSome {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {vk ak : RKind} (hchk : checkStoreAddrHdr cfg t vk ak = true)
    {a₁ a₂ : BitVec 64} (ha : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {i₁ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁) :
    ∃ i₂, m₂.loadInt a₂ t.bytes = some i₂ := by
  have hbs_of_li : ∀ {m : Mem 64} {a : BitVec 64} {i : Int},
      m.loadInt a t.bytes = some i → ∃ bs, m.loadBytes a t.bytes = some bs := by
    intro m a i h
    rw [mem_loadInt_def] at h
    cases hbs : m.loadBytes a t.bytes with
    | none => rw [hbs] at h; cases h
    | some bs => exact ⟨bs, rfl⟩
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkStoreAddrHdr] at hchk
    split at hchk
    · next hr =>
      rcases ha with ⟨_, off, hlo, hhi, _, _, rfl, rfl⟩
      cases hst : cfg.struct? r with
      | none => rw [hst] at hchk; cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        have hsd_le := hvp.valid₁.structSize r hr sd hst
        obtain ⟨bs₁, hbs₁⟩ := hbs_of_li hs₁
        have hbd : off + t.bytes ≤ ρ₁.size r := by
          split at hchk
          · next hspan =>
            obtain ⟨_, _, hhi_sz, _⟩ := checkScalarSpan_sound hspan
            omega
          · split at hchk
            · next hti64 =>
              simp only [beq_iff_eq] at hti64; subst hti64
              cases hhom : sd.checkHomogPtrSpan lo hi step with
              | none => rw [hhom] at hchk; cases hchk
              | some ck =>
                obtain ⟨_, _, _, hhi_sz, _⟩ := checkHomogPtrSpan_sound hhom
                have hi64 : i64.bytes = 8 := rfl
                omega
            · cases hchk
        obtain ⟨bs₂, hbs₂⟩ := loadBytes_hdr_isSome hm hr hbd hbs₁
        exact ⟨Int.ofBytes bs₂, by rw [mem_loadInt_def, hbs₂]; rfl⟩
    · cases hchk
  | scal _ | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases hchk

/-- Soundness of `checkLoadAddrHdr`: preserves `ValRel` on `.hdr` struct loads using ONLY
`ValidPair` (no `GoodPair` required!). -/
theorem load_reloc_hdr_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {ak resK : RKind} (hchk : checkLoadAddrHdr cfg t ak = some resK)
    {a₁ a₂ : BitVec 64} (ha : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {v₁ v₂ : Val t} (hl₁ : loadVal m₁ t a₁ = some v₁) (hl₂ : loadVal m₂ t a₂ = some v₂) :
    ValRel cfg ρ₁ ρ₂ resK t v₁ v₂ := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkLoadAddrHdr] at hchk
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
          obtain ⟨_, htb, hhi_sz, hsc_all⟩ := checkScalarSpan_sound hspan
          have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
              loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
            apply loadVal_congr
            intro i hi
            have h1 : ρ₁.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                ρ₁.base r + BitVec.ofNat 64 (off + i) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have h2 : ρ₂.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
                ρ₂.base r + BitVec.ofNat 64 (off + i) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [h1, h2]
            have hsb : cfg.isScalarByte r (off + i) = true := by
              unfold RelocCfg.isScalarByte; rw [hst]
              exact hsc_all (off + i) (by omega) (by omega)
            exact hm.scalarBytes r hr (off + i) (by omega) hsb
          rw [hl₁, hl₂, Option.some.injEq] at heq_lv
          subst heq_lv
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
              cases hfr : sd.findFieldRange off (Ty.bits n).bytes with
              | none => exact loadScalInfo_sound (.bits n) v₁
              | some fr =>
                dsimp only
                unfold StructDesc.findFieldRange at hfr
                have hmem := List.mem_of_find?_eq_some hfr
                have hpred := List.find?_some hfr
                simp only [Bool.and_eq_true, beq_iff_eq] at hpred
                rcases hpred with ⟨hfo, hfw⟩
                obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl₁
                have hfr_ok := hm.fieldRanges₁ r hr sd hst fr hmem (by omega) bs
                  (by rw [hfo, hfw]; exact hbs)
                have hv_eq : v₁ = BitVec.ofInt n (Int.ofBytes bs) := by
                  unfold loadVal at hl₁
                  rw [mem_loadInt_def, hbs] at hl₁
                  simp only [Option.map_some, Option.bind_some, ofBits,
                    Option.some.injEq] at hl₁
                  exact hl₁.symm
                have hv_nat : v₁.toNat = Nat.ofBytes bs := by
                  rw [hv_eq, int_ofBytes_eq_nat]
                  have hbs_len : bs.length = (Ty.bits n).bytes := (loadBytes_eq_some_iff.mp hbs).1
                  have hlt_bs : Nat.ofBytes bs < 2 ^ n := by
                    have hlt_i := Int.ofBytes_lt bs
                    rw [int_ofBytes_eq_nat, hbs_len] at hlt_i
                    have hpow_nat : 256 ^ (Ty.bits n).bytes = 2 ^ n := by
                      calc 256 ^ (Ty.bits n).bytes
                          = (2 ^ 8) ^ (Ty.bits n).bytes := rfl
                        _ = 2 ^ (8 * (Ty.bits n).bytes) := (Nat.pow_mul 2 8 _).symm
                        _ = 2 ^ n := by rw [← hn8]
                    have hpow : (256 : Int) ^ (Ty.bits n).bytes = ((2 ^ n : Nat) : Int) := by
                      rw [← hpow_nat]; simp [Int.natCast_pow]
                    rw [hpow] at hlt_i
                    exact Int.ofNat_lt.mp hlt_i
                  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bs]
                dsimp only [ScalRel]
                rw [hv_nat]
                exact ⟨hfr_ok.1, hfr_ok.2, Nat.one_dvd _⟩
            · exact loadScalInfo_sound (.bits n) v₁
          | bool | float _ | pair _ _ => exact loadScalInfo_sound _ v₁
        · split at hchk
          · next hti64 =>
            simp only [beq_iff_eq] at hti64; subst hti64
            cases hhom : sd.checkHomogPtrSpan lo hi step with
            | none => rw [hhom] at hchk; cases hchk
            | some ck =>
              rw [hhom] at hchk; cases hchk
              obtain ⟨_, _, _, _, hslot_all⟩ := checkHomogPtrSpan_sound hhom
              obtain ⟨hoff8, hslot_eq⟩ := hslot_all off hlo hhi hdvd
              have hq_mul : 8 * (off / 8) = off := by omega
              have hslot_ne : sd.slotKind (off / 8) ≠ .scal := by
                rw [hslot_eq]; exact (checkHomogPtrSpan_sound hhom).1
              have hrel := hm.ptrSlots r hr sd hst (off / 8) hslot_ne v₁ v₂
                (by rw [hq_mul]; exact hl₁) (by rw [hq_mul]; exact hl₂)
              rw [hslot_eq] at hrel
              exact hrel
          · cases hchk
    · cases hchk
  | scal _ | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases hchk

/-! ## 2. `GoodPair` Disambiguation & Full `load_reloc_sound` -/

/-- Key `GoodPair` disambiguation helper for a two-sided mapped access through `ptr`/`optPtr`/
`optPtrOff` into a scalar region `r`: both addresses lie at the exact same offset `< size r`. -/
theorem goodPair_access_inRegion {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {a₁ a₂ : BitVec 64}
    (hrel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r)
    {n : Nat} (hn : 0 < n)
    (hl1 : (m₁.loadBytes a₁ n).isSome) (hl2 : (m₂.loadBytes a₂ n).isSome) :
    a₂ = a₁ + ρ₁.delta ρ₂ r ∧
      (∀ i < n, ∃ off < ρ₁.size r,
        a₁ + BitVec.ofNat 64 i = ρ₁.base r + BitVec.ofNat 64 off ∧
        a₂ + BitVec.ofNat 64 i = ρ₂.base r + BitVec.ofNat 64 off) := by
  have hm1_i : ∀ i < n, (m₁.get? (a₁ + BitVec.ofNat 64 i)).isSome :=
    loadBytes_isSome_iff.mp hl1
  have hm2_i : ∀ i < n, (m₂.get? (a₂ + BitVec.ofNat 64 i)).isSome :=
    loadBytes_isSome_iff.mp hl2
  have hshift : a₂ = a₁ + ρ₁.delta ρ₂ r := by
    rcases hrel with rfl | hsh
    · by_cases hd : ρ₁.delta ρ₂ r = 0#64
      · rw [hd, BitVec.add_zero]
      · exfalso
        have hdom1 := hm.dom₁ (a₁ + BitVec.ofNat 64 0) (hm1_i 0 hn)
        have hdom2 := hm.dom₂ (a₁ + BitVec.ofNat 64 0) (hm2_i 0 hn)
        exact hg.null_disj r hr hd _ hdom1 hdom2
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
  rw [hsh_i, ha1]
  exact bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)

private theorem rel_of_ptrLike {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {r : RegionId} {ak : RKind}
    {a₁ a₂ : BitVec 64} (h : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    (hk : (∃ b, ak = .ptr r b) ∨ (∃ b, ak = .optPtr r b) ∨ ak = .optPtrOff r) :
    a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r := by
  rcases hk with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl
  · exact Or.inr (PtrBndRel.le_sound (pb₂ := .unbnd) rfl h).2
  · rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
  · exact h.2

/-- Soundness of `checkLoadAddr`: preserves `ValRel` on the loaded value and any post-dereference
address refinement (`strictInReg`). -/
theorem load_reloc_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {ak resK : RKind} {refK? : Option RKind}
    (hchk : checkLoadAddr cfg t ak = some (resK, refK?))
    {a₁ a₂ : BitVec 64} (ha : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {v₁ v₂ : Val t} (hl₁ : loadVal m₁ t a₁ = some v₁) (hl₂ : loadVal m₂ t a₂ = some v₂) :
    ValRel cfg ρ₁ ρ₂ resK t v₁ v₂ ∧
      ∀ rk, refK? = some rk → ValRel cfg ρ₁ ρ₂ rk i64 a₁ a₂ := by
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkLoadAddr] at hchk
    split at hchk
    · next hr =>
      cases hst : cfg.struct? r with
      | none =>
        rcases ha with ⟨_, off, _, _, _, _, rfl, rfl⟩
        rw [hst] at hchk; dsimp only at hchk
        split at hchk
        · next htb =>
          cases hchk
          obtain ⟨bs₁, hbs₁⟩ := loadVal_some_loadBytes hl₁
          obtain ⟨bs₂, hbs₂⟩ := loadVal_some_loadBytes hl₂
          have heq_lv : loadVal m₁ t (ρ₁.base r + BitVec.ofNat 64 off) =
              loadVal m₂ t (ρ₂.base r + BitVec.ofNat 64 off) := by
            apply loadVal_congr
            intro i hi
            have hsh_base : ρ₂.base r + BitVec.ofNat 64 off =
                (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
              (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
            obtain ⟨_, hin⟩ := goodPair_access_inRegion hg hm hr (Or.inr hsh_base) htb
              (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
            obtain ⟨off', hoff', ha1, ha2⟩ := hin i hi
            rw [ha1, ha2]
            exact hm.scalarBytes r hr off' hoff' (by unfold RelocCfg.isScalarByte; rw [hst])
          rw [hl₁, hl₂, Option.some.injEq] at heq_lv
          subst heq_lv
          exact ⟨⟨rfl, loadScalInfo_sound t v₁⟩, fun _ h => by cases h⟩
        · cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        cases hlh : checkLoadAddrHdr cfg t (.hdr r lo hi step) with
        | none => rw [hlh] at hchk; cases hchk
        | some rk =>
          rw [hlh] at hchk
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hchk
          rcases hchk with ⟨rfl, rfl⟩
          exact ⟨load_reloc_hdr_sound hg.toValidPair hm hlh ha hl₁ hl₂, fun _ h => by cases h⟩
    · cases hchk
  | ptr r b | optPtr r b | optPtrOff r =>
    dsimp only [checkLoadAddr] at hchk
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hr, hsc_reg⟩, htb⟩
      cases hchk
      obtain ⟨bs₁, hbs₁⟩ := loadVal_some_loadBytes hl₁
      obtain ⟨bs₂, hbs₂⟩ := loadVal_some_loadBytes hl₂
      have hptr_rel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r :=
        rel_of_ptrLike ha (by
          first
          | exact Or.inl ⟨_, rfl⟩
          | exact Or.inr (Or.inl ⟨_, rfl⟩)
          | exact Or.inr (Or.inr rfl))
      obtain ⟨_, hin⟩ := goodPair_access_inRegion hg hm hr hptr_rel htb
        (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
      have heq_lv : loadVal m₁ t a₁ = loadVal m₂ t a₂ := by
        apply loadVal_congr
        intro i hi
        obtain ⟨off, hoff, ha1, ha2⟩ := hin i hi
        rw [ha1, ha2]
        have hsb : cfg.isScalarByte r off = true := by
          unfold RelocCfg.isScalarByte
          unfold RelocCfg.isScalarRegion at hsc_reg
          cases hst : cfg.struct? r with
          | none => rfl
          | some _ => rw [hst] at hsc_reg; cases hsc_reg
        exact hm.scalarBytes r hr off hoff hsb
      rw [hl₁, hl₂, Option.some.injEq] at heq_lv
      subst heq_lv
      refine ⟨⟨rfl, loadScalInfo_sound t v₁⟩, fun rk hrk => ?_⟩
      cases hrk
      obtain ⟨off, hoff, ha1, ha2⟩ := hin 0 htb
      simp only [BitVec.add_zero] at ha1 ha2
      exact ⟨hr, off, hoff, ha1, ha2⟩
    · cases hchk
  | scal _ | optHdr _ _ | wrapLimit _ => cases hchk

/-! ## 3. Store Soundness (`store_reloc_hdr_sound` & `store_reloc_sound`) -/

private theorem store_fieldRanges_other_region {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r r' : RegionId} (hr : r < cfg.numRegions)
    (hr' : r' < cfg.numRegions) (hne : r' ≠ r) {sd : StructDesc}
    (hsd : cfg.struct? r' = some sd) {t : Ty} (htb : t.bytes ≤ 2 ^ 64)
    {m : Mem 64} {a : BitVec 64} {v : Val t}
    (hbytes : ∀ i < t.bytes, inRegion ρ r (a + BitVec.ofNat 64 i))
    (hfr_old : FieldRangeOk ρ r' sd m) :
    FieldRangeOk ρ r' sd (storeMem m t a v) := by
  intro fr hfr hbd bs hbs
  have hsd_le := hV.structSize r' hr' sd hsd
  have hbs_old : m.loadBytes (ρ.base r' + BitVec.ofNat 64 fr.off) fr.width = some bs := by
    rw [← hbs]
    apply loadBytes_congr
    intro i hi
    rw [storeMem_get? htb]
    have hnot : ¬ ((ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a).toNat <
        t.bytes) := by
      intro hlt
      obtain ⟨o, ho, ha_eq⟩ := hbytes _ hlt
      have hself : BitVec.ofNat 64
          (ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a).toNat =
          ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i - a :=
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha_eq
      have hin1 : inRegion ρ r' (ρ.base r' + BitVec.ofNat 64 fr.off + BitVec.ofNat 64 i) :=
        ⟨fr.off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      exact hV.disjoint r' hr' r hr hne _ hin1 ⟨o, ho, ha_eq⟩
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
  exact hfr_old fr hfr hbd bs hbs_old

private theorem store_fieldRange_same_disjoint {cfg : RelocCfg} {ρ : Placement}
    (hV : ValidPlacement cfg ρ) {r : RegionId} (hr : r < cfg.numRegions)
    {sd : StructDesc} (hsd : cfg.struct? r = some sd) {t : Ty} (htb : t.bytes ≤ 2 ^ 64)
    {lo hi off : Nat} (hlo : lo ≤ off) (hhi : off ≤ hi) (hsz : hi + t.bytes ≤ sd.size)
    {fr : FieldRange} (hfr : fr ∈ sd.fieldRanges) (hbd : fr.off + fr.width ≤ sd.size)
    (hnov : fr.overlaps lo hi t.bytes = false)
    {m : Mem 64} {v : Val t} (hfr_old : FieldRangeOk ρ r sd m)
    {bs : List UInt8}
    (hbs : (storeMem m t (ρ.base r + BitVec.ofNat 64 off) v).loadBytes
      (ρ.base r + BitVec.ofNat 64 fr.off) fr.width = some bs) :
    fr.lo ≤ Nat.ofBytes bs ∧ Nat.ofBytes bs ≤ fr.hi := by
  have hsd_le := hV.structSize r hr sd hsd
  have hbs_old : m.loadBytes (ρ.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
    rw [← hbs]
    apply loadBytes_congr
    intro i hi_i
    rw [storeMem_get? htb]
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
      unfold FieldRange.overlaps at hnov
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnov
      omega
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
  exact hfr_old fr hfr hbd bs hbs_old

private theorem store_fieldRanges_same_scal {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {sd : StructDesc} (hsd : cfg.struct? r = some sd) {t : Ty} (htb : t.bytes < 2 ^ 64)
    {lo hi off : Nat} (hlo : lo ≤ off) (hhi : off ≤ hi) (hsz : hi + t.bytes ≤ sd.size)
    {vk : RKind} (hchk : sd.checkFieldRangesOnStore t lo hi vk = true)
    {v₁ v₂ : Val t} (hv : ValRel cfg ρ₁ ρ₂ vk t v₁ v₂)
    {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂) :
    FieldRangeOk ρ₁ r sd (storeMem m₁ t (ρ₁.base r + BitVec.ofNat 64 off) v₁) ∧
    FieldRangeOk ρ₂ r sd (storeMem m₂ t (ρ₂.base r + BitVec.ofNat 64 off) v₂) := by
  have h1 : ∀ (ρ : Placement) (hV : ValidPlacement cfg ρ) (m : Mem 64) (v : Val t),
      FieldRangeOk ρ r sd m →
      (∀ n (h : t = .bits n) vlo vhi st, vk = .scal (.range vlo vhi st) →
        vlo ≤ (h ▸ v).toNat ∧ (h ▸ v).toNat ≤ vhi) →
      FieldRangeOk ρ r sd (storeMem m t (ρ.base r + BitVec.ofNat 64 off) v) := by
    intro ρ hV m v hfr_old hv_rng fr hfr hbd bs hbs
    have hcs := List.all_eq_true.mp hchk fr hfr
    unfold FieldRange.checkStore at hcs
    by_cases hov : fr.overlaps lo hi t.bytes = true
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
              have hbs_self : (storeMem m (.bits n) (ρ.base r + BitVec.ofNat 64 fr.off) v).loadBytes
                  (ρ.base r + BitVec.ofNat 64 fr.off) fr.width =
                  some (Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt) := by
                unfold storeMem
                rw [mem_storeInt_def, ← hbw]
                have hlen : (Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt).length =
                    (Ty.bits n).bytes := Int.toBytes_length _ _
                have h := loadBytes_storeBytes_self (m := m)
                  (a := ρ.base r + BitVec.ofNat 64 fr.off)
                  (bs := Int.toBytes (Ty.bits n).bytes
                    ((toBits (.bits n) v).setWidth (8 * (Ty.bits n).bytes)).toInt)
                  (by rw [hlen]; exact htb)
                rw [hlen] at h; exact h
              rw [hbs_self, Option.some.injEq] at hbs
              subst hbs
              rw [nat_ofBytes_toBytes_bits]
              omega
            | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hcs
          | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases hcs
        | bool | float _ | pair _ _ => cases hcs
      · cases hcs
    · have hnov : fr.overlaps lo hi t.bytes = false := Bool.eq_false_iff.mpr hov
      exact store_fieldRange_same_disjoint hV hr hsd (Nat.le_of_lt htb) hlo hhi hsz
        hfr hbd hnov hfr_old hbs
  refine ⟨h1 ρ₁ hvp.valid₁ m₁ v₁ (hm.fieldRanges₁ r hr sd hsd) ?_,
    h1 ρ₂ hvp.valid₂ m₂ v₂ (hm.fieldRanges₂ r hr sd hsd) ?_⟩
  · intro n ht vlo vhi st hvk; subst ht; subst hvk; exact ⟨hv.2.1, hv.2.2.1⟩
  · intro n ht vlo vhi st hvk; subst ht; subst hvk
    rw [← hv.1]; exact ⟨hv.2.1, hv.2.2.1⟩

private theorem store_scal_core {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} (htb_le64 : t.bytes ≤ 2 ^ 64) {v₁ v₂ : Val t} {a₁ a₂ : BitVec 64}
    {i₁ i₂ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁)
    (hs₂ : m₂.loadInt a₂ t.bytes = some i₂)
    {r : RegionId} (hr : r < cfg.numRegions)
    (hv_eq : v₁ = v₂) (hshift : a₂ = a₁ + ρ₁.delta ρ₂ r)
    (hbytes : ∀ i < t.bytes, ∃ off < ρ₁.size r,
      a₁ + BitVec.ofNat 64 i = ρ₁.base r + BitVec.ofNat 64 off ∧
      a₂ + BitVec.ofNat 64 i = ρ₂.base r + BitVec.ofNat 64 off ∧
      cfg.isScalarByte r off = true)
    (hfr_r : ∀ sd, cfg.struct? r = some sd →
      FieldRangeOk ρ₁ r sd (storeMem m₁ t a₁ v₁) ∧
      FieldRangeOk ρ₂ r sd (storeMem m₂ t a₂ v₂)) :
    MemRel cfg ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) := by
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
    rw [storeMem_get? htb_le64, storeMem_get? htb_le64]
    by_cases hrr : r' = r
    · subst r'
      simp only [↓reduceIte]
      have hdiff : ρ₂.base r + BitVec.ofNat 64 off - a₂ =
          ρ₁.base r + BitVec.ofNat 64 off - a₁ := by
        rw [hshift, ← bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)]
        let d := ρ₁.delta ρ₂ r
        let x := ρ₁.base r + BitVec.ofNat 64 off
        change (x + d) - (a₁ + d) = x - a₁
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
        calc x + d + (-a₁ + -d) = (d + -d) + (x + -a₁) := by ac_rfl
          _ = 0#64 + (x + -a₁) := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
          _ = x + -a₁ := BitVec.zero_add _
      rw [hdiff]; exact ⟨rfl, rfl⟩
    · simp only [hrr, ↓reduceIte]
      have hnot1 : ¬ ((ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat < t.bytes) := by
        intro hlt
        obtain ⟨o, ho, ha1_eq, _, _⟩ := hbytes _ hlt
        have hself : BitVec.ofNat 64 (ρ₁.base r' + BitVec.ofNat 64 off - a₁).toNat =
            ρ₁.base r' + BitVec.ofNat 64 off - a₁ :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha1_eq
        exact hvp.valid₁.disjoint r' hr' r hr hrr _ ⟨off, hoff, rfl⟩ ⟨o, ho, ha1_eq⟩
      have hnot2 : ¬ ((ρ₂.base r' + BitVec.ofNat 64 off - a₂).toNat < t.bytes) := by
        intro hlt
        obtain ⟨o, ho, _, ha2_eq, _⟩ := hbytes _ hlt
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
  have hslot_unmod : ∀ (r' : RegionId) (hr' : r' < cfg.numRegions) (sd : StructDesc)
      (_ : cfg.struct? r' = some sd) (q : Nat) (_ : sd.slotKind q ≠ .scal)
      (i : Nat) (_ : i < 8), r' = r →
      ¬ ((ρ₁.base r' + BitVec.ofNat 64 (8 * q + i) - a₁).toNat < t.bytes) := by
    intro r' hr' sd hsd q hq i hi hrr hlt
    subst hrr
    have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
    have hsd_le := hvp.valid₁.structSize r' hr' sd hsd
    obtain ⟨o, ho, ha1_eq, _, hsc_o⟩ := hbytes _ hlt
    have hself : BitVec.ofNat 64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q + i) - a₁).toNat =
        ρ₁.base r' + BitVec.ofNat 64 (8 * q + i) - a₁ :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
    rw [hself, BitVec.add_comm, BitVec.sub_add_cancel] at ha1_eq
    have hoeq := hvp.valid₁.add_ofNat_inj hr' (by omega) (by omega) ha1_eq
    subst hoeq
    unfold RelocCfg.isScalarByte at hsc_o
    rw [hsd] at hsc_o
    unfold StructDesc.isScalarByte StructDesc.isScalarSlot at hsc_o
    have hlt_s : 8 * q + i < sd.size := by omega
    have hdiv : (8 * q + i) / 8 = q := by omega
    simp only [hlt_s, ↓reduceIte, hdiv, beq_iff_eq] at hsc_o
    exact hq hsc_o
  refine {
    dom₁ := fun p hp => hm.dom₁ p ((storeMem_preserves_isSome hs₁ htb_le64).mp hp)
    dom₂ := fun p hp => hm.dom₂ p ((storeMem_preserves_isSome hs₂ htb_le64).mp hp)
    mappedEq := fun r' hr' off hoff =>
      (storeMem_preserves_isSome hs₁ htb_le64).trans <|
        (hm.mappedEq r' hr' off hoff).trans
          (storeMem_preserves_isSome hs₂ htb_le64).symm
    scalarBytes := fun r' hr' off hoff hsc => by
      have ⟨h1, h2⟩ := htouch r' hr' off hoff
      rw [h1, h2, hm.scalarBytes r' hr' off hoff hsc]
    ptrSlots := fun r' hr' sd hsd q hq pv₁ pv₂ hpl₁ hpl₂ => by
      have hi64 : i64.bytes = 8 := rfl
      have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
      have hsd_le := hvp.valid₁.structSize r' hr' sd hsd
      have hu1 : loadVal (storeMem m₁ t a₁ v₁) i64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q)) =
          loadVal m₁ i64 (ρ₁.base r' + BitVec.ofNat 64 (8 * q)) := by
        apply loadVal_congr; intro i hi
        have heq : ρ₁.base r' + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
            ρ₁.base r' + BitVec.ofNat 64 (8 * q + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [heq, (htouch r' hr' (8 * q + i) (by omega)).1]
        split
        · next hrr =>
          have hnot := hslot_unmod r' hr' sd hsd q hq i hi hrr
          rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
        · rfl
      have hu2 : loadVal (storeMem m₂ t a₂ v₁) i64 (ρ₂.base r' + BitVec.ofNat 64 (8 * q)) =
          loadVal m₂ i64 (ρ₂.base r' + BitVec.ofNat 64 (8 * q)) := by
        apply loadVal_congr; intro i hi
        have heq : ρ₂.base r' + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
            ρ₂.base r' + BitVec.ofNat 64 (8 * q + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [heq, (htouch r' hr' (8 * q + i) (by omega)).2]
        split
        · next hrr =>
          have hnot := hslot_unmod r' hr' sd hsd q hq i hi hrr
          rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or]
        · rfl
      rw [hu1] at hpl₁; rw [hu2] at hpl₂
      exact hm.ptrSlots r' hr' sd hsd q hq pv₁ pv₂ hpl₁ hpl₂
    fieldRanges₁ := fun r' hr' sd hsd => by
      by_cases hrr : r' = r
      · subst hrr; exact (hfr_r sd hsd).1
      · exact store_fieldRanges_other_region hvp.valid₁ hr hr' hrr hsd htb_le64
          (fun i hi => let ⟨o, ho, ha1, _, _⟩ := hbytes i hi; ⟨o, ho, ha1⟩)
          (hm.fieldRanges₁ r' hr' sd hsd)
    fieldRanges₂ := fun r' hr' sd hsd => by
      by_cases hrr : r' = r
      · subst hrr; exact (hfr_r sd hsd).2
      · exact store_fieldRanges_other_region hvp.valid₂ hr hr' hrr hsd htb_le64
          (fun i hi =>
            let ⟨o, ho, _, ha2, _⟩ := hbytes i hi; ⟨o, (hvp.sameSize r hr) ▸ ho, ha2⟩)
          (hm.fieldRanges₂ r' hr' sd hsd)
  }

private theorem store_hdr_ptr_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) {sd : StructDesc} (hsd : cfg.struct? r = some sd)
    {lo hi step off : Nat} {ck : CellKind} {vk : RKind}
    (hhom : sd.checkHomogPtrSpan lo hi step = some ck)
    (hlo : lo ≤ off) (hhi : off ≤ hi) (hdvd : step ∣ (off - lo))
    (hle : vk.le cfg i64 (RKind.ofCellKind ck) = true)
    (hfr_nov : sd.fieldRanges.all (fun fr => !fr.overlaps lo hi 8) = true)
    {v₁ v₂ : BitVec 64} (hv : ValRel cfg ρ₁ ρ₂ vk i64 v₁ v₂)
    {i₁ i₂ : Int}
    (hs₁ : m₁.loadInt (ρ₁.base r + BitVec.ofNat 64 off) i64.bytes = some i₁)
    (hs₂ : m₂.loadInt (ρ₂.base r + BitVec.ofNat 64 off) i64.bytes = some i₂) :
    MemRel cfg ρ₁ ρ₂
      (storeMem m₁ i64 (ρ₁.base r + BitVec.ofNat 64 off) v₁)
      (storeMem m₂ i64 (ρ₂.base r + BitVec.ofNat 64 off) v₂) := by
  have hsd_le := hvp.valid₁.structSize r hr sd hsd
  obtain ⟨hck_ne, _, _, hhi_sz, hslot_all⟩ := checkHomogPtrSpan_sound hhom
  obtain ⟨hoff8, hslot_eq⟩ := hslot_all off hlo hhi hdvd
  have hi64 : i64.bytes = 8 := rfl
  have h8le : i64.bytes ≤ 2 ^ 64 := by decide
  have hnot_other : ∀ (ρ : Placement) (hV : ValidPlacement cfg ρ)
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
  have hslot_unmod : ∀ (ρ : Placement) (hV : ValidPlacement cfg ρ) (hsz_r : sd.size ≤ ρ.size r)
      (m : Mem 64) (v : BitVec 64) (r' : RegionId) (hr' : r' < cfg.numRegions) (sd' : StructDesc)
      (hsd' : cfg.struct? r' = some sd') (q : Nat) (hq : sd'.slotKind q ≠ .scal)
      (hsame : ¬ (r' = r ∧ q = off / 8)),
      loadVal (storeMem m i64 (ρ.base r + BitVec.ofNat 64 off) v) i64
        (ρ.base r' + BitVec.ofNat 64 (8 * q)) =
      loadVal m i64 (ρ.base r' + BitVec.ofNat 64 (8 * q)) := by
    intro ρ hV hsz_r m v r' hr' sd' hsd' q hq hsame
    have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
    have hsd'_le := hV.structSize r' hr' sd' hsd'
    apply loadVal_congr; intro i hi
    have hdiff : r' ≠ r ∨ (8 * q + i) / 8 ≠ off / 8 ∨ sd.size ≤ 8 * q + i := by
      by_cases hrr : r' = r
      · subst hrr; have : q ≠ off / 8 := fun h => hsame ⟨rfl, h⟩; exact Or.inr (Or.inl (by omega))
      · exact Or.inl hrr
    have heq : ρ.base r' + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 i =
        ρ.base r' + BitVec.ofNat 64 (8 * q + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [heq, storeMem_get? h8le]
    have hnot := hnot_other ρ hV hsz_r r' hr' (8 * q + i) (by omega) hdiff
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot),
      Option.none_or]
  have hfr_step : ∀ (ρ : Placement) (hV : ValidPlacement cfg ρ) (hsz_r : sd.size ≤ ρ.size r)
      (m : Mem 64) (v : BitVec 64)
      (hfr_old : ∀ r' < cfg.numRegions, ∀ sd', cfg.struct? r' = some sd' → FieldRangeOk ρ r' sd' m)
      (r' : RegionId) (hr' : r' < cfg.numRegions) (sd' : StructDesc)
      (hsd' : cfg.struct? r' = some sd'),
      FieldRangeOk ρ r' sd' (storeMem m i64 (ρ.base r + BitVec.ofNat 64 off) v) := by
    intro ρ hV hsz_r m v hfr_old r' hr' sd' hsd'
    by_cases hrr : r' = r
    · subst r'; rw [hsd] at hsd'; cases hsd'
      intro fr hfr hbd bs hbs
      have hnov : fr.overlaps lo hi 8 = false := by
        simpa [Bool.not_eq_true'] using List.all_eq_true.mp hfr_nov fr hfr
      exact store_fieldRange_same_disjoint hV hr hsd h8le hlo hhi hhi_sz
        hfr hbd hnov (hfr_old r hr sd hsd) hbs
    · exact store_fieldRanges_other_region hV hr hr' hrr hsd' h8le (hbytes ρ hsz_r)
        (hfr_old r' hr' sd' hsd')
  refine {
    dom₁ := fun p hp => hm.dom₁ p ((storeMem_preserves_isSome hs₁ h8le).mp hp)
    dom₂ := fun p hp => hm.dom₂ p ((storeMem_preserves_isSome hs₂ h8le).mp hp)
    mappedEq := fun r' hr' off' hoff' =>
      (storeMem_preserves_isSome hs₁ h8le).trans <|
        (hm.mappedEq r' hr' off' hoff').trans
          (storeMem_preserves_isSome hs₂ h8le).symm
    scalarBytes := fun r' hr' off' hoff' hsc => by
      have hdiff : r' ≠ r ∨ off' / 8 ≠ off / 8 ∨ sd.size ≤ off' := by
        by_cases hrr : r' = r
        · subst r'
          by_cases hlt : off' < sd.size
          · refine Or.inr (Or.inl fun hdiv => ?_)
            unfold RelocCfg.isScalarByte at hsc; rw [hsd] at hsc
            unfold StructDesc.isScalarByte StructDesc.isScalarSlot at hsc
            simp only [hlt, ↓reduceIte, hdiv, hslot_eq, beq_iff_eq] at hsc
            exact hck_ne hsc
          · exact Or.inr (Or.inr (Nat.le_of_not_lt hlt))
        · exact Or.inl hrr
      have hnot1 := hnot_other ρ₁ hvp.valid₁ hsd_le r' hr' off' hoff' hdiff
      have hnot2 := hnot_other ρ₂ hvp.valid₂ ((hvp.sameSize r hr) ▸ hsd_le) r' hr' off'
        ((hvp.sameSize r' hr') ▸ hoff') hdiff
      rw [storeMem_get? h8le, storeMem_get? h8le,
        List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot1),
        List.getElem?_eq_none (by rw [Int.toBytes_length]; exact Nat.le_of_not_lt hnot2),
        Option.none_or, Option.none_or]
      exact hm.scalarBytes r' hr' off' hoff' hsc
    ptrSlots := fun r' hr' sd' hsd' q hq pv₁ pv₂ hpl₁ hpl₂ => by
      by_cases hsame : r' = r ∧ q = off / 8
      · rcases hsame with ⟨rfl, rfl⟩
        rw [hsd] at hsd'; cases hsd'
        have hq_mul : 8 * (off / 8) = off := by omega
        rw [hq_mul, loadVal_storeMem_self_i64, Option.some.injEq] at hpl₁ hpl₂
        subst hpl₁; subst hpl₂; rw [hslot_eq]
        exact ValRel.le_sound hle hv
      · rw [hslot_unmod ρ₁ hvp.valid₁ hsd_le m₁ v₁ r' hr' sd' hsd' q hq hsame] at hpl₁
        rw [hslot_unmod ρ₂ hvp.valid₂ ((hvp.sameSize r hr) ▸ hsd_le) m₂ v₂
          r' hr' sd' hsd' q hq hsame] at hpl₂
        exact hm.ptrSlots r' hr' sd' hsd' q hq pv₁ pv₂ hpl₁ hpl₂
    fieldRanges₁ := hfr_step ρ₁ hvp.valid₁ hsd_le m₁ v₁ hm.fieldRanges₁
    fieldRanges₂ := hfr_step ρ₂ hvp.valid₂ ((hvp.sameSize r hr) ▸ hsd_le) m₂ v₂ hm.fieldRanges₂
  }

private theorem store_tyBytes_lt64 {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement cfg ρ₁) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {a₁ : BitVec 64} {bs₁ : List UInt8}
    (hbs₁ : m₁.loadBytes a₁ t.bytes = some bs₁) : t.bytes < 2 ^ 64 := by
  by_cases hlt : t.bytes < 2 ^ 64
  · exact hlt
  · exfalso
    have hge : 2 ^ 64 ≤ t.bytes := Nat.le_of_not_lt hlt
    let k := (0#64 - a₁).toNat
    have hk : k < t.bytes := Nat.lt_of_lt_of_le (BitVec.isLt _) hge
    obtain ⟨hbs1_len, hget⟩ := loadBytes_eq_some_iff.mp hbs₁
    have hzero_addr : a₁ + BitVec.ofNat 64 k = 0#64 := by
      have hself : BitVec.ofNat 64 k = 0#64 - a₁ :=
        BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
      rw [hself, BitVec.add_comm, BitVec.sub_add_cancel]
    have hmap0 : (m₁.get? 0#64).isSome := by
      rw [← hzero_addr, hget k hk, List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨r0, hr0, o0, ho0, h0eq⟩ := hm.dom₁ 0#64 hmap0
    exact hV₁.add_ofNat_ne_zero hr0 (by omega) h0eq.symm

/-- Soundness of `checkStoreAddrHdr`: preserves `MemRel` across `.hdr` struct stores using ONLY
`ValidPair` (no `GoodPair` required!). -/
theorem store_reloc_hdr_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {vk ak : RKind} (hchk : checkStoreAddrHdr cfg t vk ak = true)
    {v₁ v₂ : Val t} (hv : ValRel cfg ρ₁ ρ₂ vk t v₁ v₂)
    {a₁ a₂ : BitVec 64} (ha : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {i₁ i₂ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁)
    (hs₂ : m₂.loadInt a₂ t.bytes = some i₂) :
    MemRel cfg ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) := by
  have hbs₁ : ∃ bs, m₁.loadBytes a₁ t.bytes = some bs := by
    rw [mem_loadInt_def] at hs₁
    cases hbs : m₁.loadBytes a₁ t.bytes with
    | none => rw [hbs] at hs₁; cases hs₁
    | some bs => exact ⟨bs, rfl⟩
  obtain ⟨bs₁, hbs₁⟩ := hbs₁
  have htb_lt64 := store_tyBytes_lt64 hvp.valid₁ hm hbs₁
  have htb_le64 : t.bytes ≤ 2 ^ 64 := Nat.le_of_lt htb_lt64
  have hv_eq_of_scal : vk.isScal = true → v₁ = v₂ := by
    intro hsc; cases vk <;> simp [RKind.isScal] at hsc; exact hv.1
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkStoreAddrHdr] at hchk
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
          obtain ⟨_, _, hhi_sz, hsc_all⟩ := checkScalarSpan_sound hspan
          have hsh : ρ₂.base r + BitVec.ofNat 64 off =
              (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r :=
            (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
          refine store_scal_core hvp hm htb_le64 hs₁ hs₂ hr (hv_eq_of_scal hchk.1) hsh ?_ ?_
          · intro i hi
            refine ⟨off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
              by rw [BitVec.add_assoc, ← BitVec.ofNat_add], ?_⟩
            unfold RelocCfg.isScalarByte; rw [hst]
            exact hsc_all (off + i) (by omega) (by omega)
          · intro sd' hsd'; rw [hst] at hsd'; cases hsd'
            exact store_fieldRanges_same_scal hvp hr hst htb_lt64 hlo hhi hhi_sz hchk.2 hv hm
        · split at hchk
          · next hti64 =>
            simp only [beq_iff_eq] at hti64; subst hti64
            cases hhom : sd.checkHomogPtrSpan lo hi step with
            | none => rw [hhom] at hchk; cases hchk
            | some ck =>
              rw [hhom] at hchk; simp only [Bool.and_eq_true] at hchk
              exact store_hdr_ptr_sound hvp hm hr hst hhom hlo hhi hdvd hchk.1 hchk.2 hv hs₁ hs₂
          · cases hchk
    · cases hchk
  | scal _ | ptr _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ => cases hchk

/-- Soundness of `checkStoreAddr`: preserves `MemRel` across `storeMem` in both runs and proves
any post-dereference address refinement (`strictInReg`). -/
theorem store_reloc_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂)
    {t : Ty} {vk ak : RKind} {refK? : Option RKind}
    (hchk : checkStoreAddr cfg t vk ak = some refK?)
    {v₁ v₂ : Val t} (hv : ValRel cfg ρ₁ ρ₂ vk t v₁ v₂)
    {a₁ a₂ : BitVec 64} (ha : ValRel cfg ρ₁ ρ₂ ak i64 a₁ a₂)
    {i₁ i₂ : Int} (hs₁ : m₁.loadInt a₁ t.bytes = some i₁)
    (hs₂ : m₂.loadInt a₂ t.bytes = some i₂) :
    MemRel cfg ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) ∧
      ∀ rk, refK? = some rk → ValRel cfg ρ₁ ρ₂ rk i64 a₁ a₂ := by
  have hbs_of_li : ∀ {m : Mem 64} {a : BitVec 64} {i : Int},
      m.loadInt a t.bytes = some i → ∃ bs, m.loadBytes a t.bytes = some bs := by
    intro m a i h
    rw [mem_loadInt_def] at h
    cases hbs : m.loadBytes a t.bytes with
    | none => rw [hbs] at h; cases h
    | some bs => exact ⟨bs, rfl⟩
  obtain ⟨bs₁, hbs₁⟩ := hbs_of_li hs₁
  obtain ⟨bs₂, hbs₂⟩ := hbs_of_li hs₂
  have htb_lt64 := store_tyBytes_lt64 hg.valid₁ hm hbs₁
  have htb_le64 : t.bytes ≤ 2 ^ 64 := Nat.le_of_lt htb_lt64
  have hv_eq_of_scal : vk.isScal = true → v₁ = v₂ := by
    intro hsc; cases vk <;> simp [RKind.isScal] at hsc; exact hv.1
  cases ak with
  | hdr r lo hi step =>
    dsimp only [checkStoreAddr] at hchk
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
            (bv64_shift_add (ρ₁.base r) (ρ₂.base r) (BitVec.ofNat 64 off)).symm
          obtain ⟨_, hin⟩ := goodPair_access_inRegion hg hm hr (Or.inr hsh) hcond.1
            (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
          refine ⟨store_scal_core hg.toValidPair hm htb_le64 hs₁ hs₂ hr
            (hv_eq_of_scal hcond.2) hsh ?_ ?_, fun _ h => by cases h⟩
          · intro i hi
            obtain ⟨o, ho, h1, h2⟩ := hin i hi
            exact ⟨o, ho, h1, h2, by unfold RelocCfg.isScalarByte; rw [hst]⟩
          · intro sd hsd; rw [hst] at hsd; cases hsd
        · cases hchk
      | some sd =>
        rw [hst] at hchk; dsimp only at hchk
        split at hchk
        · next hsh =>
          cases hchk
          exact ⟨store_reloc_hdr_sound hg.toValidPair hm hsh hv ha hs₁ hs₂,
            fun _ h => by cases h⟩
        · cases hchk
    · cases hchk
  | ptr r b | optPtr r b | optPtrOff r =>
    dsimp only [checkStoreAddr] at hchk
    split at hchk
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hr, hsc_reg⟩, htb⟩, hvsc⟩
      cases hchk
      have hptr_rel : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r :=
        rel_of_ptrLike ha (by
          first
          | exact Or.inl ⟨_, rfl⟩
          | exact Or.inr (Or.inl ⟨_, rfl⟩)
          | exact Or.inr (Or.inr rfl))
      obtain ⟨hsh, hin⟩ := goodPair_access_inRegion hg hm hr hptr_rel htb
        (by rw [hbs₁]; rfl) (by rw [hbs₂]; rfl)
      have hst_none : cfg.struct? r = none := by
        unfold RelocCfg.isScalarRegion at hsc_reg
        cases hst : cfg.struct? r with
        | none => rfl
        | some _ => rw [hst] at hsc_reg; cases hsc_reg
      refine ⟨store_scal_core hg.toValidPair hm htb_le64 hs₁ hs₂ hr
        (hv_eq_of_scal hvsc) hsh ?_ ?_, fun rk hrk => ?_⟩
      · intro i hi
        obtain ⟨o, ho, h1, h2⟩ := hin i hi
        exact ⟨o, ho, h1, h2, by unfold RelocCfg.isScalarByte; rw [hst_none]⟩
      · intro sd hsd; rw [hst_none] at hsd; cases hsd
      · cases hrk
        obtain ⟨off, hoff, ha1, ha2⟩ := hin 0 htb
        simp only [BitVec.add_zero] at ha1 ha2
        exact ⟨hr, off, hoff, ha1, ha2⟩
    · cases hchk
  | scal _ | optHdr _ _ | wrapLimit _ => cases hchk

end

end LeanQbe.T
