/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Argument, Pointer Arithmetic, Masking, & Comparison Soundness
(`SingleFile/UnivNativeBinSlabIndepCmp`)

100% architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`) soundness of:
- `zsArgInfo_sound`, `zsCheckArgSubtypes_sound`, `zsCheckAllScalArgs_sound`,
  `zsInsertVarInfos_sound`, `zs_argLevel_get?`
- `zsCheckAddPtrScal_sound` (including `.shiftedBase`, `.room`, `.tail`, `.hdr`, `.regCap`)
- `zsCheckAndPtrMask_sound` (8-byte alignment low-bit extract `& 7` and high-bit mask `& ~7`)
- `zsCheckCmpBits_sound` (scalar bounds, `diffOf?` → `ptrRoom`, `shiftedCap` → `scalLeShiftedCap`,
  `knownBool`, zero-slack wrap guards, nullable `optPtr`/`optHdr`, bounded pointer orderings with
  `ptrStrictInReg`, `ptrGeLo`, `ptrLePeer`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivNativeBinSlabIndepCmp leaked arch imports: {arch.toList}"

public section

/-! ## 1. Argument, Tuple, & Environment Push Helpers -/

private theorem zs_castTy_eq_some {t₁ t₂ : Ty} {v₁ : Val t₁} {v₂ : Val t₂}
    (h : castTy t₁ t₂ v₁ = some v₂) : ∃ heq : t₁ = t₂, heq ▸ v₁ = v₂ := by
  cases t₁ <;> cases t₂ <;> simp only [castTy] at h <;> try cases h
  · exact ⟨rfl, rfl⟩
  · next n₁ n₂ =>
    split at h
    · next hn => subst hn; simp only [Option.some.injEq] at h; exact ⟨rfl, h⟩
    · cases h
  · next f₁ f₂ =>
    split at h
    · next hf => subst hf; simp only [Option.some.injEq] at h; exact ⟨rfl, h⟩
    · cases h
  · next a₁ b₁ a₂ b₂ =>
    cases h1 : tyDecEq a₁ a₂ with
    | isFalse _ => rw [h1] at h; cases h
    | isTrue ha =>
      subst ha; rw [h1] at h
      cases h2 : tyDecEq b₁ b₂ with
      | isFalse _ => rw [h2] at h; cases h
      | isTrue hb =>
        subst hb; rw [h2] at h; simp only [Option.some.injEq] at h; exact ⟨rfl, h⟩

theorem zs_argLevel_get? {nv : Nat} {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {l : Nat} {v : Val t}
    (hl : zsArgLevel? nv a = some l) (he : evalArg vs a = some v) :
    l < nv ∧ listGet? vs (nv - 1 - l) = some ⟨t, v⟩ := by
  cases a with
  | imm _ => cases hl
  | var idx =>
    dsimp only [zsArgLevel?] at hl
    split at hl
    · next hlt =>
      simp only [Option.some.injEq] at hl; subst hl
      have hsub : nv - 1 - (nv - 1 - idx) = idx := by
        have hj : ∀ (a b : Nat), a < b → b - 1 - (b - 1 - a) = a := fun _ _ _ => by omega
        exact hj idx nv hlt
      have hl_lt : nv - 1 - idx < nv := by
        have hj : ∀ (a b : Nat), a < b → b - 1 - a < b := fun _ _ _ => by omega
        exact hj idx nv hlt
      refine ⟨hl_lt, ?_⟩
      rw [hsub]
      dsimp only [evalArg, lookupV] at he
      cases hg : listGet? vs idx with
      | none => rw [hg] at he; cases he
      | some p =>
        rw [hg] at he; rcases p with ⟨t', v'⟩
        obtain ⟨rfl, rfl⟩ := zs_castTy_eq_some he
        rfl
    · cases hl

theorem zsArgInfo_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {t : Ty} {a : Arg K t} {vi : ZSVarInfo}
    (hai : zsArgInfo nv env t a = some vi)
    {v₁ v₂ : Val t} (he₁ : evalArg vs₁ a = some v₁) (he₂ : evalArg vs₂ a = some v₂) :
    ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vi v₁ v₂ := by
  cases a with
  | imm c =>
    dsimp only [evalArg] at he₁ he₂
    simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
    cases t with
    | bits n =>
      dsimp only [zsArgInfo] at hai; cases hai
      exact .ofKind ⟨rfl, Nat.le_refl _, Nat.le_refl _, by rw [Nat.sub_self]; exact Nat.dvd_refl 0⟩
    | bool =>
      dsimp only [zsArgInfo] at hai; cases hai
      refine ⟨⟨rfl, trivial⟩, fun _ => ⟨?_, ?_, ?_⟩, fun h => by cases h⟩
      · intro _ _ hx; cases hx
      · intro _ _ hx; cases hx
      · intro b hb; cases hb; rfl
    | float _ | pair _ _ =>
      dsimp only [zsArgInfo] at hai; cases hai
      exact .ofKind ⟨rfl, trivial⟩
  | var idx =>
    dsimp only [zsArgInfo] at hai
    split at hai
    · next hlt =>
      have hl_lt : nv - 1 - idx < nv := by
        have hj : ∀ (a b : Nat), a < b → b - 1 - a < b := fun _ _ _ => by omega
        exact hj idx nv hlt
      obtain ⟨t', a₁, a₂, hg1, hg2, ha⟩ := henv.entries (nv - 1 - idx) vi hl_lt hai
      have hsub : nv - 1 - (nv - 1 - idx) = idx := by
        have hj : ∀ (a b : Nat), a < b → b - 1 - (b - 1 - a) = a := fun _ _ _ => by omega
        exact hj idx nv hlt
      rw [hsub] at hg1 hg2
      dsimp only [evalArg, lookupV] at he₁ he₂
      rw [hg1] at he₁; rw [hg2] at he₂
      obtain ⟨rfl, rfl⟩ := zs_castTy_eq_some he₁
      obtain ⟨_, rfl⟩ := zs_castTy_eq_some he₂
      exact ha
    · cases hai

theorem zsCheckArgSubtypes_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie ZSVarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {ks : List ZSRKind},
      zsCheckArgSubtypes cfg nv env args ks = true →
      ∀ {xs₁ xs₂ : Tup Val ts},
        evalArgs vs₁ args = some xs₁ → evalArgs vs₂ args = some xs₂ →
        ZSTupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂
  | [], (), [], _, (), (), _, _ => trivial
  | t :: _, (a, as), k :: ks, hchk, xs₁, xs₂, he₁, he₂ => by
      dsimp only [zsCheckArgSubtypes] at hchk
      cases hai : zsArgInfo nv env t a with
      | none => rw [hai] at hchk; cases hchk
      | some vi =>
        rw [hai] at hchk; simp only [Bool.and_eq_true] at hchk
        dsimp only [evalArgs] at he₁ he₂
        peel1 he₁ => v₁ hv₁; peel1 he₁ => rest₁ hr₁
        peel1 he₂ => v₂ hv₂; peel1 he₂ => rest₂ hr₂
        simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
        have hvi := zsArgInfo_sound henv hai hv₁ hv₂
        exact ⟨ZSValRel.le_sound hvp hchk.1 hvi.1,
          zsCheckArgSubtypes_sound hvp henv hchk.2 hr₁ hr₂⟩
  | [], (), _ :: _, hchk, _, _, _, _ | _ :: _, (_, _), [], hchk, _, _, _, _ => by cases hchk

theorem zsCheckAllScalArgs_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts},
      zsCheckAllScalArgs nv env args = true →
      ∀ {xs₁ xs₂ : Tup Val ts},
        evalArgs vs₁ args = some xs₁ → evalArgs vs₂ args = some xs₂ → xs₁ = xs₂
  | [], (), _, (), (), _, _ => rfl
  | t :: _, (a, as), hchk, xs₁, xs₂, he₁, he₂ => by
      dsimp only [zsCheckAllScalArgs] at hchk
      cases hai : zsArgInfo nv env t a with
      | none => rw [hai] at hchk; cases hchk
      | some vi =>
        rw [hai] at hchk; simp only [Bool.and_eq_true] at hchk
        dsimp only [evalArgs] at he₁ he₂
        peel1 he₁ => v₁ hv₁; peel1 he₁ => rest₁ hr₁
        peel1 he₂ => v₂ hv₂; peel1 he₂ => rest₂ hr₂
        simp only [Option.some.injEq] at he₁ he₂; subst he₁; subst he₂
        have hv := (zsArgInfo_sound henv hai hv₁ hv₂).1
        have hveq : v₁ = v₂ := by
          cases hk : vi.kind <;> rw [hk] at hv
          · exact hv.1
          all_goals have hsc := hchk.1; rw [hk] at hsc; cases hsc
        rw [hveq, zsCheckAllScalArgs_sound henv hchk.2 hr₁ hr₂]

theorem ZSEnvRel.pushVarInfos_ofKind {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} :
    ∀ {ts : List Ty} {xs : Tup Val ts} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)},
      ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSEnvRel cfg ρ₁ ρ₂ (nv + ts.length)
        (zsInsertVarInfos env nv (ts.map fun _ => .ofKind (.scal .any)))
        (pushTup xs vs₁) (pushTup xs vs₂)
  | [], (), _, _, _, _, henv => henv
  | t :: ts, (v, xs), nv, env, vs₁, vs₂, henv => by
      have hpush := henv.push_ofKind (k := .scal .any) (t := t) (v₁ := v) (v₂ := v) ⟨rfl, trivial⟩
      have ih := ZSEnvRel.pushVarInfos_ofKind (xs := xs) hpush
      simpa only [pushTup, List.map_cons, zsInsertVarInfos, List.length_cons, Nat.add_assoc,
        Nat.add_comm 1] using ih

/-! ## 2. Pointer Addition (`zsCheckAddPtrScal_sound`) & 8B Alignment Masking -/

private theorem zs_bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem zs_bv64_add_neg (x : BitVec 64) : x + -x = 0#64 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]

private theorem zs_bv64_add_delta_comm (a b δ : BitVec 64) : a + δ + b = a + b + δ := by
  ac_rfl

private theorem zs_bv64_base_off_delta (b₁ b₂ o s : BitVec 64) :
    b₂ + o + s = b₁ + o + s + (b₂ - b₁) := by
  rw [BitVec.sub_eq_add_neg]
  calc b₂ + o + s = 0#64 + (b₂ + o + s) := (BitVec.zero_add _).symm
    _ = (b₁ + -b₁) + (b₂ + o + s) := by rw [zs_bv64_add_neg]
    _ = b₁ + o + s + (b₂ + -b₁) := by ac_rfl

private theorem zs_bv64_sub_add_eq (b h s : BitVec 64) :
    b - h + s = b + (s - h) := by
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem zs_bv64_sub_add_delta (b₁ b₂ h s : BitVec 64) :
    b₂ - h + s = b₁ - h + s + (b₂ - b₁) := by
  simp only [BitVec.sub_eq_add_neg]
  calc b₂ + -h + s = 0#64 + (b₂ + -h + s) := (BitVec.zero_add _).symm
    _ = (b₁ + -b₁) + (b₂ + -h + s) := by rw [zs_bv64_add_neg]
    _ = b₁ + -h + s + (b₂ + -b₁) := by ac_rfl

theorem zsCheckAddPtrScal_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {ka kb kres : ZSRKind}
    (hchk : zsCheckAddPtrScal cfg ka kb = some kres)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ZSValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ZSValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂) :
    ZSValRel cfg ρ₁ ρ₂ kres i64 (a₁ + b₁) (a₂ + b₂) := by
  cases kb with
  | scal si =>
    rcases hb with ⟨rfl, hsi⟩
    cases ka with
    | scal _ | wrapLimit _ => cases si <;> cases hchk
    | optPtr r =>
      have h1 : zsCheckAddPtrScal cfg (.optPtr r) (.scal si) =
          if r < cfg.numRegions then some (.optPtrOff r) else none := by cases si <;> rfl
      rw [h1] at hchk; split at hchk <;> try cases hchk
      next hr =>
        rcases ha with ⟨_, ⟨rfl, rfl⟩ | ⟨off, _, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (zs_bv64_base_off_delta (ρ₁.base r) (ρ₂.base r) _ b₁)⟩
    | optHdr r off =>
      have h1 : zsCheckAddPtrScal cfg (.optHdr r off) (.scal si) =
          if r < cfg.numRegions then some (.optPtrOff r) else none := by cases si <;> rfl
      rw [h1] at hchk; split at hchk <;> try cases hchk
      next hr =>
        rcases ha with ⟨_, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (zs_bv64_base_off_delta (ρ₁.base r) (ρ₂.base r) _ b₁)⟩
    | optPtrOff r =>
      have h1 : zsCheckAddPtrScal cfg (.optPtrOff r) (.scal si) =
          if r < cfg.numRegions then some (.optPtrOff r) else none := by cases si <;> rfl
      rw [h1] at hchk; split at hchk <;> try cases hchk
      next hr =>
        rcases ha with ⟨_, rfl | rfl⟩
        · exact ⟨hr, Or.inl rfl⟩
        · exact ⟨hr, Or.inr (zs_bv64_add_delta_comm a₁ b₁ (ρ₁.delta ρ₂ r))⟩
    | shiftedBase r hh =>
      cases si with
      | range a b _ =>
        simp only [zsCheckAddPtrScal] at hchk
        split at hchk <;> try cases hchk
        next hr =>
          rcases ha with ⟨_, h1, h2, rfl, rfl⟩
          rcases hsi with ⟨hlo, hhi, _⟩
          split at hchk
          · next heq =>
            simp only [Bool.and_eq_true, beq_iff_eq] at heq
            rcases heq with ⟨ha_eq, hb_eq⟩; cases hchk
            have hb_eq' : b₁ = BitVec.ofNat 64 hh :=
              BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := b₁.isLt; omega)]; omega)
            rw [hb_eq']
            have hz0 : BitVec.ofNat 64 0 = 0#64 := rfl
            refine ⟨hr, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl 0, Nat.zero_le _, ?_, ?_⟩
            · rw [BitVec.sub_add_cancel, hz0, BitVec.add_zero]
            · rw [BitVec.sub_add_cancel, hz0, BitVec.add_zero]
          · cases hchk
            exact ⟨hr, zs_bv64_sub_add_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
      | shiftedCap r' hh' lo =>
        simp only [zsCheckAddPtrScal] at hchk
        split at hchk <;> try cases hchk
        next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨⟨hr, rfl⟩, rfl⟩
          rcases ha with ⟨_, h1, h2, rfl, rfl⟩
          rcases hsi with ⟨_, hlo, hhi⟩
          split at hchk
          · next hle =>
            cases hchk
            have hsub_bv : b₁ - BitVec.ofNat 64 hh = BitVec.ofNat 64 (b₁.toNat - hh) := by
              have hhh_lt : hh < 2 ^ 64 := by have := (ρ₁.base r).isLt; omega
              have hle_bv : BitVec.ofNat 64 hh ≤ b₁ :=
                BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhh_lt]; omega)
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hhh_lt, Nat.mod_eq_of_lt (by have := b₁.isLt; omega)]
            refine ⟨hr, b₁.toNat - hh, by omega, by omega, ?_, ?_⟩
            · rw [zs_bv64_sub_add_eq, hsub_bv]
            · rw [zs_bv64_sub_add_eq, hsub_bv]
          · cases hchk
            exact ⟨hr, zs_bv64_sub_add_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
      | any | regCap _ _ | baseCap _ _ | invBaseCap _ =>
        simp only [zsCheckAddPtrScal] at hchk
        split at hchk <;> try cases hchk
        next hr =>
          rcases ha with ⟨_, _, _, rfl, rfl⟩
          exact ⟨hr, zs_bv64_sub_add_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
    | ptr r bnd =>
      have hfb : zsCheckAddPtrScal cfg (.ptr r bnd) (.scal si) =
          (if r < cfg.numRegions then some (.ptr r .unbnd) else none) →
          ZSValRel cfg ρ₁ ρ₂ kres i64 (a₁ + b₁) (a₂ + b₁) := by
        intro heq; rw [heq] at hchk
        split at hchk <;> try cases hchk
        next hr =>
          have hau := ZSPtrBnd.le_sound hvp.valid₁ (b₂ := .unbnd) rfl ha
          rw [hau.2]; exact ⟨hr, zs_bv64_add_delta_comm a₁ b₁ (ρ₁.delta ρ₂ r)⟩
      cases bnd with
      | unbnd => exact hfb (by cases si <;> rfl)
      | strictInReg =>
        cases si with
        | range lo hi _ =>
          simp only [zsCheckAddPtrScal] at hchk
          split at hchk <;> try cases hchk
          next hr =>
            rcases ha with ⟨_, off, hoff, rfl, rfl⟩; rcases hsi with ⟨hlo, hhi, _⟩
            split at hchk
            · next hle1 =>
              cases hchk
              refine ⟨hr, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
            · cases hchk; exact ⟨hr, zs_bv64_base_off_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
        | _ => exact hfb rfl
      | room k =>
        cases si with
        | range lo hi _ =>
          simp only [zsCheckAddPtrScal] at hchk
          split at hchk <;> try cases hchk
          next hr =>
            rcases ha with ⟨_, off, hoff, rfl, rfl⟩; rcases hsi with ⟨hlo, hhi, _⟩
            split at hchk
            · next hlek =>
              cases hchk
              refine ⟨hr, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
            · cases hchk; exact ⟨hr, zs_bv64_base_off_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
        | _ => exact hfb rfl
      | tail hh hi =>
        cases si with
        | range a b _ =>
          simp only [zsCheckAddPtrScal] at hchk
          split at hchk <;> try cases hchk
          next hr =>
            rcases ha with ⟨_, hhi, off, ho1, ho2, rfl, rfl⟩; rcases hsi with ⟨hlo, hhi', _⟩
            split at hchk
            · next hle =>
              cases hchk
              refine ⟨hr, hle, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
            · cases hchk; exact ⟨hr, zs_bv64_base_off_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
        | _ => exact hfb rfl
      | bnd lo =>
        cases si with
        | range a b _ =>
          simp only [zsCheckAddPtrScal] at hchk
          split at hchk <;> try cases hchk
          next hr =>
            rcases ha with ⟨_, off, hlo, hhi, rfl, rfl⟩; rcases hsi with ⟨ha_le, hb_le, _⟩
            split at hchk
            · next hb0 =>
              have hb0' := beq_iff_eq.mp hb0; cases hchk
              refine ⟨hr, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
            · split at hchk
              · next hle =>
                cases hchk; have hsz := hvp.valid₁.size_le_max hr
                refine ⟨hr, hle, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
                · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
                · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
              · cases hchk; exact ⟨hr, zs_bv64_base_off_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
        | _ => exact hfb rfl
    | hdr r lo hi step =>
      have hfb : zsCheckAddPtrScal cfg (.hdr r lo hi step) (.scal si) =
          (if r < cfg.numRegions then some (.ptr r .unbnd) else none) →
          ZSValRel cfg ρ₁ ρ₂ kres i64 (a₁ + b₁) (a₂ + b₁) := by
        intro heq; rw [heq] at hchk
        split at hchk <;> try cases hchk
        next hr =>
          rcases ha with ⟨_, off, _, _, _, _, rfl, rfl⟩
          exact ⟨hr, zs_bv64_base_off_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
      cases si with
      | range a b s =>
        simp only [zsCheckAddPtrScal] at hchk
        split at hchk <;> try cases hchk
        next hr =>
          rcases ha with ⟨_, off, hlo, hhi, hdvd, hsz, rfl, rfl⟩
          rcases hsi with ⟨ha_le, hb_le, hbdvd⟩
          split at hchk
          · next hmax =>
            cases hchk
            have hmax_le : zsMaxHdrOff cfg r ≤ ρ₁.size r := by
              unfold zsMaxHdrOff
              cases hst : cfg.struct? r with
              | none => exact Nat.zero_le _
              | some sd => exact hvp.valid₁.structSize r hr sd hst
            have hdvd_g : Nat.gcd step s ∣ (off + b₁.toNat - (lo + a)) := by
              rw [show off + b₁.toNat - (lo + a) = (off - lo) + (b₁.toNat - a) by omega]
              exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left step s) hdvd)
                (Nat.dvd_trans (Nat.gcd_dvd_right step s) hbdvd)
            refine ⟨hr, off + b₁.toNat, by omega, by omega, hdvd_g, by omega, ?_, ?_⟩
            · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
            · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
          · split at hchk
            · next htail =>
              cases hchk
              refine ⟨hr, htail, off + b₁.toNat, by omega, by omega, ?_, ?_⟩
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
              · rw [BitVec.ofNat_add, zs_bv64_ofNat_toNat, BitVec.add_assoc]
            · cases hchk; exact ⟨hr, zs_bv64_base_off_delta (ρ₁.base r) (ρ₂.base r) _ b₁⟩
      | regCap r' lo_c =>
        cases lo with
        | succ _ => exact hfb rfl
        | zero =>
          cases hi with
          | succ _ => exact hfb rfl
          | zero =>
            cases step with
            | succ _ => exact hfb rfl
            | zero =>
              simp only [zsCheckAddPtrScal] at hchk
              split at hchk <;> try cases hchk
              next hc =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
                rcases hc with ⟨hr, rfl⟩
                rcases ha with ⟨_, off, _, hoff0, _, _, rfl, rfl⟩
                rcases hsi with ⟨_, hlo_c, hhi_c⟩
                have hoff0' : off = 0 := by omega
                subst hoff0'
                refine ⟨hr, b₁.toNat, hlo_c, hhi_c, ?_, ?_⟩
                · simp only [BitVec.add_zero, zs_bv64_ofNat_toNat]
                · simp only [BitVec.add_zero, zs_bv64_ofNat_toNat]
      | any | shiftedCap _ _ _ | baseCap _ _ | invBaseCap _ =>
        exact hfb (by cases lo <;> cases hi <;> cases step <;> rfl)
  | _ =>
    cases ka with
    | ptr _ b => cases b <;> cases hchk
    | _ => cases hchk

private theorem zs_bv64_and7_toNat (x : BitVec 64) : (x &&& 7#64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl,
    show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem zs_bv64_and7_add_aligned (b : BitVec 64) (hb : b.toNat % 8 = 0) (off : Nat) :
    ((b + BitVec.ofNat 64 off) &&& 7#64).toNat = off % 8 := by
  rw [zs_bv64_and7_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hmod : ∀ a c : Nat, a % 8 = 0 → ((a + c % 2 ^ 64) % 2 ^ 64) % 8 = c % 8 := by
    intro a c ha; omega
  exact hmod b.toNat off hb

private theorem zs_bv64_add_sub_assoc (b x y : BitVec 64) : b + x - y = b + (x - y) := by
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem zs_bv64_sub_delta_comm (p₁ d r : BitVec 64) :
    p₁ + d - r = (p₁ - r) + d := by
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

private theorem zs_bv64_base_delta (b₁ b₂ o : BitVec 64) :
    b₂ + o = b₁ + o + (b₂ - b₁) := by
  rw [BitVec.sub_eq_add_neg]
  calc b₂ + o = 0#64 + (b₂ + o) := (BitVec.zero_add _).symm
    _ = (b₁ + -b₁) + (b₂ + o) := by rw [zs_bv64_add_neg]
    _ = b₁ + o + (b₂ + -b₁) := by ac_rfl

private theorem zs_bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 (zsU64MaxNat - 7)).toNat = x.toNat - x.toNat % 8 := by
  have hmask : BitVec.ofNat 64 (zsU64MaxNat - 7) = 0xFFFFFFFFFFFFFFF8#64 := by decide
  have heq : x &&& 0xFFFFFFFFFFFFFFF8#64 = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    simp only [hi, decide_true, Bool.true_and]
    have hbit : (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).getLsbD i = decide (3 ≤ i) := by
      have h64 : ∀ j < 64, (0xFFFFFFFFFFFFFFF8#64 : BitVec 64).getLsbD j = decide (3 ≤ j) := by
        decide
      exact h64 i hi
    rw [hbit]
    by_cases h3 : i < 3
    · simp only [h3, decide_true, Bool.not_true, Bool.false_and,
        show ¬ (3 ≤ i) by omega, decide_false, Bool.and_false]
    · simp only [h3, decide_false, Bool.not_false, Bool.true_and,
        show 3 ≤ i by omega, decide_true, Bool.and_true,
        show 3 + (i - 3) = i by omega]
  rw [hmask, heq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := x.isLt
  have hlt : x.toNat / 2 ^ 3 * 2 ^ 3 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private theorem zs_bv64_and_not7_eq (x : BitVec 64) :
    x &&& BitVec.ofNat 64 (zsU64MaxNat - 7) = x - BitVec.ofNat 64 (x.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [zs_bv64_and_not7_toNat]
  have hmod_lt : x.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have hle : BitVec.ofNat 64 (x.toNat % 8) ≤ x :=
    BitVec.le_def.mpr
      (by rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hmod_lt (by decide))]; exact Nat.mod_le _ _)
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hmod_lt (by decide))]

private theorem zs_bv64_and_not7_add_aligned (b : BitVec 64) (hb : b.toNat % 8 = 0) (off : Nat) :
    (b + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 (zsU64MaxNat - 7) =
      b + BitVec.ofNat 64 (off - off % 8) := by
  rw [zs_bv64_and_not7_eq]
  have hmod : (b + BitVec.ofNat 64 off).toNat % 8 = off % 8 := by
    rw [← zs_bv64_and7_toNat, zs_bv64_and7_add_aligned b hb off]
  rw [hmod]
  have hsub : BitVec.ofNat 64 off - BitVec.ofNat 64 (off % 8) =
      BitVec.ofNat 64 (off - off % 8) := by
    have hadd : BitVec.ofNat 64 (off - off % 8) + BitVec.ofNat 64 (off % 8) =
        BitVec.ofNat 64 off := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.mod_le _ _)]
    have hc := congrArg (· - BitVec.ofNat 64 (off % 8)) hadd
    simpa [BitVec.add_sub_cancel] using hc.symm
  rw [← hsub]; exact zs_bv64_add_sub_assoc _ _ _

private theorem zs_bv64_and7_delta (p₁ b₁ b₂ : BitVec 64)
    (h1 : b₁.toNat % 8 = 0) (h2 : b₂.toNat % 8 = 0) :
    ((p₁ + (b₂ - b₁)) &&& 7#64) = (p₁ &&& 7#64) ∧
    ((p₁ + (b₂ - b₁)) &&& BitVec.ofNat 64 (zsU64MaxNat - 7)) =
      (p₁ &&& BitVec.ofNat 64 (zsU64MaxNat - 7)) + (b₂ - b₁) := by
  have hd8 : (b₂ - b₁).toNat % 8 = 0 := by rw [BitVec.toNat_sub]; omega
  have hp : (p₁ + (b₂ - b₁)).toNat % 8 = p₁.toNat % 8 := by rw [BitVec.toNat_add]; omega
  refine ⟨BitVec.eq_of_toNat_eq (by rw [zs_bv64_and7_toNat, zs_bv64_and7_toNat, hp]), ?_⟩
  rw [zs_bv64_and_not7_eq, zs_bv64_and_not7_eq, hp]
  exact zs_bv64_sub_delta_comm _ _ _

theorem zsCheckAndPtrMask_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {kp kres : ZSRKind} {m : Nat}
    (hchk : zsCheckAndPtrMask cfg kp m = some kres)
    {p₁ p₂ mv : BitVec 64}
    (hp : ZSValRel cfg ρ₁ ρ₂ kp i64 p₁ p₂) (hmv : mv.toNat = m) :
    ZSValRel cfg ρ₁ ρ₂ kres i64 (p₁ &&& mv) (p₂ &&& mv) := by
  have hmv_eq : mv = BitVec.ofNat 64 m := by rw [← hmv, zs_bv64_ofNat_toNat]
  subst hmv_eq
  cases kp with
  | hdr r lo hi step =>
    simp only [zsCheckAndPtrMask] at hchk
    split at hchk <;> try cases hchk
    next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨hr, hal⟩
      have hb1 := hvp.valid₁.aligned r hr hal
      have hb2 := hvp.valid₂.aligned r hr hal
      rcases hp with ⟨_, off, hlo, hhi, _, hsz, rfl, rfl⟩
      split at hchk
      · next hm7 =>
        have hm7' := beq_iff_eq.mp hm7; subst hm7'
        have h7 : BitVec.ofNat 64 7 = 7#64 := rfl
        have h1 := zs_bv64_and7_add_aligned (ρ₁.base r) hb1 off
        have h2 := zs_bv64_and7_add_aligned (ρ₂.base r) hb2 off
        have heq : (ρ₁.base r + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 7 =
            (ρ₂.base r + BitVec.ofNat 64 off) &&& BitVec.ofNat 64 7 :=
          BitVec.eq_of_toNat_eq (by rw [h7, h1, h2])
        split at hchk
        · next hc0 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc0
          rcases hc0 with ⟨hlo_hi, hlo8⟩; cases hchk
          have hoff8 : off % 8 = 0 := by omega
          refine ⟨heq, ?_, ?_, ?_⟩
          · rw [h7, h1, hoff8]; exact Nat.le_refl _
          · rw [h7, h1, hoff8]; exact Nat.le_refl _
          · rw [h7, h1, hoff8]; exact Nat.dvd_refl 0
        · cases hchk
          refine ⟨heq, ?_, ?_, ?_⟩
          · rw [h7, h1]; exact Nat.zero_le _
          · rw [h7, h1]; omega
          · rw [h7, h1]; exact Nat.one_dvd _
      · split at hchk
        · next hmn7 =>
          have hmn7' := beq_iff_eq.mp hmn7; subst hmn7'
          rw [zs_bv64_and_not7_add_aligned (ρ₁.base r) hb1 off,
            zs_bv64_and_not7_add_aligned (ρ₂.base r) hb2 off]
          split at hchk
          · next heq =>
            have heq' := beq_iff_eq.mp heq; cases hchk
            have hoff_eq : off = lo := by omega
            rw [hoff_eq]
            exact ⟨hr, lo - lo % 8, Nat.le_refl _, Nat.le_refl _,
              by rw [Nat.sub_self]; exact Nat.dvd_refl 0, by omega, rfl, rfl⟩
          · cases hchk
            exact ⟨hr, off - off % 8, by omega, by omega, Nat.one_dvd _, by omega, rfl, rfl⟩
        · cases hchk
  | ptr r bnd =>
    simp only [zsCheckAndPtrMask] at hchk
    split at hchk <;> try cases hchk
    next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨hr, hal⟩
      have hb1 := hvp.valid₁.aligned r hr hal
      have hb2 := hvp.valid₂.aligned r hr hal
      have hau := ZSPtrBnd.le_sound hvp.valid₁ (b₂ := .unbnd) rfl hp
      split at hchk
      · next hm7 =>
        have hm7' := beq_iff_eq.mp hm7; subst hm7'; cases hchk
        rw [hau.2]
        have h7 := (zs_bv64_and7_delta p₁ (ρ₁.base r) (ρ₂.base r) hb1 hb2).1
        refine ⟨h7.symm, Nat.zero_le _, ?_, Nat.one_dvd _⟩
        rw [zs_bv64_and7_toNat]; omega
      · split at hchk
        · next hmn7 =>
          have hmn7' := beq_iff_eq.mp hmn7; subst hmn7'
          cases bnd with
          | unbnd =>
            cases hchk; rw [hau.2]
            exact ⟨hr, (zs_bv64_and7_delta p₁ (ρ₁.base r) (ρ₂.base r) hb1 hb2).2⟩
          | strictInReg =>
            cases hchk; rcases hp with ⟨_, off, hoff, rfl, rfl⟩
            rw [zs_bv64_and_not7_add_aligned (ρ₁.base r) hb1 off,
              zs_bv64_and_not7_add_aligned (ρ₂.base r) hb2 off]
            exact ⟨hr, off - off % 8, by omega, rfl, rfl⟩
          | room k =>
            cases hchk; rcases hp with ⟨_, off, hoff, rfl, rfl⟩
            rw [zs_bv64_and_not7_add_aligned (ρ₁.base r) hb1 off,
              zs_bv64_and_not7_add_aligned (ρ₂.base r) hb2 off]
            exact ⟨hr, off - off % 8, by omega, rfl, rfl⟩
          | bnd lo =>
            cases hchk; rcases hp with ⟨_, off, hlo, hhi, rfl, rfl⟩
            rw [zs_bv64_and_not7_add_aligned (ρ₁.base r) hb1 off,
              zs_bv64_and_not7_add_aligned (ρ₂.base r) hb2 off]
            exact ⟨hr, off - off % 8, by omega, by omega, rfl, rfl⟩
          | tail hh hi =>
            cases hchk; rcases hp with ⟨_, hhi, off, h1, h2, rfl, rfl⟩
            rw [zs_bv64_and_not7_add_aligned (ρ₁.base r) hb1 off,
              zs_bv64_and_not7_add_aligned (ρ₂.base r) hb2 off]
            exact ⟨hr, hhi, off - off % 8, by omega, by omega, rfl, rfl⟩
        · cases hchk
  | _ => cases hchk

/-! ## 3. Comparison & Branch Refinement Soundness (`zsCheckCmpBits_sound`) -/

private theorem zs_cmp_swap_evalBits {n : Nat} (o : CmpOp) (a b : BitVec n) :
    (zsSwapCmpOp o).evalBits b a = o.evalBits a b := by
  cases o <;> simp only [zsSwapCmpOp, CmpOp.evalBits]
  · exact decide_eq_decide.mpr Eq.comm
  · exact decide_eq_decide.mpr ne_comm
  all_goals rfl

private theorem zs_scalCmpRefs_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {n : Nat} {a : Arg K (.bits n)} {a₁ a₂ : BitVec n}
    (he₁ : evalArg vs₁ a = some a₁) (he₂ : evalArg vs₂ a = some a₂) (heq : a₁ = a₂)
    {lvl lo hi : Nat} (hl : zsArgLevel? nv a = some lvl) {b : BitVec n}
    (hblo : lo ≤ b.toNat) (hbhi : b.toNat ≤ hi) (o : CmpOp) :
    (o.evalBits a₁ b = true →
      ∀ ref ∈ (zsScalCmpRefs o lvl lo hi).1, ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (o.evalBits a₁ b = false →
      ∀ ref ∈ (zsScalCmpRefs o lvl lo hi).2, ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  subst heq
  obtain ⟨hl_lt, hg1⟩ := zs_argLevel_get? hl he₁
  have hle_mk : ∀ {hi : Nat}, a₁.toNat ≤ hi →
      ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (.scalLe lvl hi) := fun h => by
    refine ⟨hl_lt, fun h1 _ => ?_⟩
    rw [hg1, Option.some.injEq] at h1; cases h1; exact h
  have hge_mk : ∀ {lo : Nat}, lo ≤ a₁.toNat →
      ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (.scalGe lvl lo) := fun h => by
    refine ⟨hl_lt, fun h1 _ => ?_⟩
    rw [hg1, Option.some.injEq] at h1; cases h1; exact h
  cases o with
  | ult =>
    constructor <;> intro hcmp ref href
    · simp only [CmpOp.evalBits, BitVec.ult, decide_eq_true_eq] at hcmp
      dsimp only [zsScalCmpRefs] at href
      split at href
      · simp only [List.mem_singleton] at href; subst href; exact hle_mk (by omega)
      · cases href
    · simp only [CmpOp.evalBits, BitVec.ult, decide_eq_false_iff_not] at hcmp
      simp only [zsScalCmpRefs, List.mem_singleton] at href; subst href; exact hge_mk (by omega)
  | ule =>
    constructor <;> intro hcmp ref href
    · simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] at hcmp
      simp only [zsScalCmpRefs, List.mem_singleton] at href; subst href; exact hle_mk (by omega)
    · simp only [CmpOp.evalBits, BitVec.ule, decide_eq_false_iff_not] at hcmp
      simp only [zsScalCmpRefs, List.mem_singleton] at href; subst href; exact hge_mk (by omega)
  | ugt =>
    constructor <;> intro hcmp ref href
    · simp only [CmpOp.evalBits, BitVec.ult, decide_eq_true_eq] at hcmp
      simp only [zsScalCmpRefs, List.mem_singleton] at href; subst href; exact hge_mk (by omega)
    · simp only [CmpOp.evalBits, BitVec.ult, decide_eq_false_iff_not] at hcmp
      simp only [zsScalCmpRefs, List.mem_singleton] at href; subst href; exact hle_mk (by omega)
  | uge =>
    constructor <;> intro hcmp ref href
    · simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] at hcmp
      simp only [zsScalCmpRefs, List.mem_singleton] at href; subst href; exact hge_mk (by omega)
    · simp only [CmpOp.evalBits, BitVec.ule, decide_eq_false_iff_not] at hcmp
      dsimp only [zsScalCmpRefs] at href
      split at href
      · simp only [List.mem_singleton] at href; subst href; exact hle_mk (by omega)
      · cases href
  | eq =>
    constructor <;> intro hcmp ref href
    · simp only [CmpOp.evalBits, decide_eq_true_eq] at hcmp
      simp only [zsScalCmpRefs, List.mem_cons, List.not_mem_nil, or_false] at href
      rcases href with rfl | rfl
      · exact hle_mk (by rw [hcmp]; exact hbhi)
      · exact hge_mk (by rw [hcmp]; exact hblo)
    · cases href
  | ne | slt | sle | sgt | sge =>
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
      fun _ _ h => False.elim (List.not_mem_nil h)⟩

private theorem zs_diffCmpRefs_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {va : ZSVarInfo} {a₁ a₂ b₁ : BitVec 64}
    (hva : ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ va (t := i64) a₁ a₂)
    {sb : ZSScalInfo} (hsb : ZSScalRel cfg ρ₁ ρ₂ sb i64 b₁) (o : CmpOp) :
    (o.evalBits a₁ b₁ = true →
      ∀ ref ∈ (zsDiffCmpRefs o va.diffOf? sb).1, ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (o.evalBits a₁ b₁ = false →
      ∀ ref ∈ (zsDiffCmpRefs o va.diffOf? sb).2, ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  unfold zsDiffCmpRefs
  cases hd : va.diffOf? with
  | none =>
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
      fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | some p =>
    rcases p with ⟨r, lp⟩
    cases sb with
    | range lo hi _ =>
      dsimp only; split
      · next hlo_hi =>
        have hlo_hi' := beq_iff_eq.mp hlo_hi
        have hb_eq : b₁.toNat = lo := by rcases hsb with ⟨h1, h2, _⟩; omega
        obtain ⟨hlp, hdiff⟩ := (hva.2.2 rfl).2 r lp hd
        have hmk : ∀ k, k ≤ a₁.toNat → ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (.ptrRoom lp r k) := by
          intro k hkle; refine ⟨hlp, fun h1 h2 => ?_⟩
          obtain ⟨off, hrm, hp1, hp2⟩ := hdiff _ _ h1 h2
          simp only [cast_eq] at hrm
          exact ⟨off, by omega, hp1, hp2⟩
        cases o with
        | ult =>
          exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun hf ref href => by
            simp only [CmpOp.evalBits, BitVec.ult, decide_eq_false_iff_not] at hf
            simp only [List.mem_singleton] at href; subst href; exact hmk _ (by omega)⟩
        | uge =>
          exact ⟨fun ht ref href => by
            simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] at ht
            simp only [List.mem_singleton] at href; subst href; exact hmk _ (by omega),
            fun _ _ h => False.elim (List.not_mem_nil h)⟩
        | ule =>
          exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun hf ref href => by
            simp only [CmpOp.evalBits, BitVec.ule, decide_eq_false_iff_not] at hf
            simp only [List.mem_singleton] at href; subst href; exact hmk _ (by omega)⟩
        | ugt =>
          exact ⟨fun ht ref href => by
            simp only [CmpOp.evalBits, BitVec.ult, decide_eq_true_eq] at ht
            simp only [List.mem_singleton] at href; subst href; exact hmk _ (by omega),
            fun _ _ h => False.elim (List.not_mem_nil h)⟩
        | _ =>
          exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
            fun _ _ h => False.elim (List.not_mem_nil h)⟩
      · exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
          fun _ _ h => False.elim (List.not_mem_nil h)⟩
    | _ =>
      exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
        fun _ _ h => False.elim (List.not_mem_nil h)⟩

private theorem zs_shiftedCapCmpRefs_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {a : Arg K i64} {a₁ a₂ b₁ : BitVec 64}
    (he₁ : evalArg vs₁ a = some a₁) (_he₂ : evalArg vs₂ a = some a₂) (heq : a₁ = a₂)
    {sb : ZSScalInfo} (hsb : ZSScalRel cfg ρ₁ ρ₂ sb i64 b₁) (o : CmpOp) :
    (o.evalBits a₁ b₁ = true →
      ∀ ref ∈ (zsShiftedCapCmpRefs o (zsArgLevel? nv a) sb).1,
        ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (o.evalBits a₁ b₁ = false →
      ∀ ref ∈ (zsShiftedCapCmpRefs o (zsArgLevel? nv a) sb).2,
        ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  subst heq; unfold zsShiftedCapCmpRefs
  cases hl : zsArgLevel? nv a with
  | none =>
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
      fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | some l =>
    cases sb with
    | shiftedCap r hh _ =>
      obtain ⟨hl_lt, hg1⟩ := zs_argLevel_get? hl he₁
      dsimp only [ZSScalRel] at hsb
      rcases hsb with ⟨hr, _, hhi⟩
      have hmk : a₁.toNat ≤ hh + ρ₁.size r →
          ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (.scalLeShiftedCap l r hh) := fun h => by
        refine ⟨hl_lt, fun h1 _ => ?_⟩
        rw [hg1, Option.some.injEq] at h1; cases h1; exact ⟨hr, h⟩
      cases o with
      | ugt =>
        exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun hf ref href => by
          simp only [CmpOp.evalBits, BitVec.ult, decide_eq_false_iff_not] at hf
          simp only [List.mem_singleton] at href; subst href; exact hmk (by omega)⟩
      | ule =>
        exact ⟨fun ht ref href => by
          simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] at ht
          simp only [List.mem_singleton] at href; subst href; exact hmk (by omega),
          fun _ _ h => False.elim (List.not_mem_nil h)⟩
      | ult =>
        exact ⟨fun ht ref href => by
          simp only [CmpOp.evalBits, BitVec.ult, decide_eq_true_eq] at ht
          simp only [List.mem_singleton] at href; subst href; exact hmk (by omega),
          fun _ _ h => False.elim (List.not_mem_nil h)⟩
      | _ =>
        exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
          fun _ _ h => False.elim (List.not_mem_nil h)⟩
    | _ =>
      exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),
        fun _ _ h => False.elim (List.not_mem_nil h)⟩

private theorem zs_scalCmpKnownBool_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement} {n : Nat}
    {sa sb : ZSScalInfo} {a₁ b₁ : BitVec n}
    (hsa : ZSScalRel cfg ρ₁ ρ₂ sa (.bits n) a₁) (hsb : ZSScalRel cfg ρ₁ ρ₂ sb (.bits n) b₁)
    (o : CmpOp) {kb : Bool} (hkb : zsScalCmpKnownBool o sa sb = some kb) :
    o.evalBits a₁ b₁ = kb := by
  cases sa <;> cases sb <;> try cases hkb
  next lo₁ hi₁ _ lo₂ hi₂ _ =>
    rcases hsa with ⟨ha1, ha2, _⟩; rcases hsb with ⟨hb1, hb2, _⟩
    cases o <;> simp only [zsScalCmpKnownBool, CmpOp.evalBits, BitVec.ult, BitVec.ule] at hkb ⊢
    all_goals try cases hkb
    · split at hkb
      · next hc =>
        cases hkb; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        exact decide_eq_false (fun h => by have := congrArg BitVec.toNat h; omega)
      · split at hkb
        · next hc =>
          cases hkb; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact decide_eq_true (BitVec.eq_of_toNat_eq (by omega))
        · cases hkb
    · split at hkb
      · next hc =>
        cases hkb; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        exact decide_eq_true (fun h => by have := congrArg BitVec.toNat h; omega)
      · split at hkb
        · next hc =>
          cases hkb; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact decide_eq_false (fun h => h (BitVec.eq_of_toNat_eq (by omega)))
        · cases hkb
    · split at hkb
      · next hc => cases hkb; exact decide_eq_true (by omega)
      · split at hkb
        · next hc => cases hkb; exact decide_eq_false (by omega)
        · cases hkb
    · split at hkb
      · next hc => cases hkb; exact decide_eq_true (by omega)
      · split at hkb
        · next hc => cases hkb; exact decide_eq_false (by omega)
        · cases hkb
    · split at hkb
      · next hc => cases hkb; exact decide_eq_true (by omega)
      · split at hkb
        · next hc => cases hkb; exact decide_eq_false (by omega)
        · cases hkb
    · split at hkb
      · next hc => cases hkb; exact decide_eq_true (by omega)
      · split at hkb
        · next hc => cases hkb; exact decide_eq_false (by omega)
        · cases hkb

private def zsWrapPairAux (cfg : ZSCfg) (kl ks : ZSRKind) : Bool :=
  match kl, ks with
  | .wrapLimit r, .scal (.regCap r' _) => r < cfg.numRegions && r == r'
  | .wrapLimit r, .scal (.baseCap r' _) => r < cfg.numRegions && r == r'
  | .scal (.invBaseCap r'), .hdr r 0 0 0 => r < cfg.numRegions && r == r'
  | _, _ => false

private theorem zs_wrapPair_ge {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {kl ks : ZSRKind} {l₁ l₂ s₁ s₂ : BitVec 64}
    (hl : ZSValRel cfg ρ₁ ρ₂ kl i64 l₁ l₂) (hs : ZSValRel cfg ρ₁ ρ₂ ks i64 s₁ s₂)
    (hp : zsWrapPairAux cfg kl ks = true) :
    s₁.toNat ≤ l₁.toNat ∧ s₂.toNat ≤ l₂.toNat := by
  unfold zsWrapPairAux at hp
  have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
  cases kl with
  | wrapLimit r =>
    cases ks with
    | scal si =>
      cases si with
      | regCap r' _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        rcases hp with ⟨hr, rfl⟩; rcases hl with ⟨_, rfl, rfl⟩; rcases hs with ⟨rfl, _, _, hhi⟩
        have hf1 := hvp.valid₁.fits r hr; have hf2 := hvp.valid₂.fits r hr
        have hsz := hvp.sameSize r hr
        have h1 : (BitVec.allOnes 64 - ρ₁.base r).toNat = 2 ^ 64 - 1 - (ρ₁.base r).toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by have := (ρ₁.base r).isLt; omega)), hall]
        have h2 : (BitVec.allOnes 64 - ρ₂.base r).toNat = 2 ^ 64 - 1 - (ρ₂.base r).toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by have := (ρ₂.base r).isLt; omega)), hall]
        rw [h1, h2]; omega
      | baseCap r' _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        rcases hp with ⟨hr, rfl⟩; rcases hl with ⟨_, rfl, rfl⟩
        rcases hs with ⟨rfl, _, _, hf1, hf2⟩
        have h1 : (BitVec.allOnes 64 - ρ₁.base r).toNat = 2 ^ 64 - 1 - (ρ₁.base r).toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by have := (ρ₁.base r).isLt; omega)), hall]
        have h2 : (BitVec.allOnes 64 - ρ₂.base r).toNat = 2 ^ 64 - 1 - (ρ₂.base r).toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by have := (ρ₂.base r).isLt; omega)), hall]
        rw [h1, h2]; omega
      | _ => cases hp
    | _ => cases hp
  | scal si =>
    cases si with
    | invBaseCap r' =>
      cases ks with
      | hdr r lo hi step =>
        cases lo <;> try cases hp
        cases hi <;> try cases hp
        cases step <;> try cases hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        rcases hp with ⟨hr, rfl⟩
        rcases hs with ⟨_, off, _, hoff0, _, _, rfl, rfl⟩
        have hoff0' : off = 0 := by omega
        subst hoff0'; simp only [BitVec.add_zero]
        rcases hl with ⟨rfl, _, x, hvx, hf1, hf2⟩
        omega
      | _ => cases hp
    | _ => cases hp
  | _ => cases hp

private theorem zsWrapCmpBool_eq (cfg : ZSCfg) (o : CmpOp) (ka kb : ZSRKind) :
    zsWrapCmpBool cfg o ka kb =
      if zsWrapPairAux cfg ka kb then
        match o with | .ult => some false | .uge => some true | _ => none
      else if zsWrapPairAux cfg kb ka then
        match o with | .ugt => some false | .ule => some true | _ => none
      else none := rfl

private theorem zsWrapCmpBool_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {o : CmpOp} {ka kb : ZSRKind} {b : Bool}
    (hchk : zsWrapCmpBool cfg o ka kb = some b)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : ZSValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ZSValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂) :
    o.evalBits a₁ b₁ = b ∧ o.evalBits a₂ b₂ = b := by
  rw [zsWrapCmpBool_eq] at hchk
  cases hc1 : zsWrapPairAux cfg ka kb with
  | true =>
    rw [hc1] at hchk; simp only [↓reduceIte] at hchk
    have ⟨h1, h2⟩ := zs_wrapPair_ge hvp ha hb hc1
    cases o <;> try cases hchk
    · simp only [CmpOp.evalBits, BitVec.ult]
      exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
    · simp only [CmpOp.evalBits, BitVec.ule]
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  | false =>
    rw [hc1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases hc2 : zsWrapPairAux cfg kb ka with
    | true =>
      rw [hc2] at hchk; simp only [↓reduceIte] at hchk
      have ⟨h1, h2⟩ := zs_wrapPair_ge hvp hb ha hc2
      cases o <;> try cases hchk
      · simp only [CmpOp.evalBits, BitVec.ule]
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      · simp only [CmpOp.evalBits, BitVec.ult]
        exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
    | false => rw [hc2] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk

private theorem zs_bounded_ptr_decomp {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {k : ZSRKind} {r : RegionId} (hb : zsBoundedPtrRegion? k = some r)
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ k i64 a₁ a₂) :
    r < cfg.numRegions ∧ ∃ off ≤ ρ₁.size r,
      a₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ a₂ = ρ₂.base r + BitVec.ofNat 64 off := by
  cases k with
  | ptr r' bnd =>
    cases bnd with
    | bnd _ =>
      simp only [zsBoundedPtrRegion?, Option.some.injEq] at hb; subst hb
      rcases ha with ⟨hr, off, _, hhi, rfl, rfl⟩; exact ⟨hr, off, hhi, rfl, rfl⟩
    | strictInReg =>
      simp only [zsBoundedPtrRegion?, Option.some.injEq] at hb; subst hb
      rcases ha with ⟨hr, off, hlt, rfl, rfl⟩; exact ⟨hr, off, Nat.le_of_lt hlt, rfl, rfl⟩
    | room _ =>
      simp only [zsBoundedPtrRegion?, Option.some.injEq] at hb; subst hb
      rcases ha with ⟨hr, off, hle, rfl, rfl⟩; exact ⟨hr, off, by omega, rfl, rfl⟩
    | _ => cases hb
  | hdr r' _ _ _ =>
    simp only [zsBoundedPtrRegion?, Option.some.injEq] at hb; subst hb
    rcases ha with ⟨hr, off, _, _, _, hhi, rfl, rfl⟩; exact ⟨hr, off, hhi, rfl, rfl⟩
  | _ => cases hb

private theorem zs_ptrRegion_decomp {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hV₁ : ZSValidPlacement cfg ρ₁) {k : ZSRKind} {r : RegionId} (hp : zsPtrRegion? k = some r)
    {a₁ a₂ : BitVec 64} (ha : ZSValRel cfg ρ₁ ρ₂ k i64 a₁ a₂) :
    r < cfg.numRegions ∧ a₂ = a₁ + ρ₁.delta ρ₂ r := by
  cases k with
  | ptr r' bnd =>
    simp only [zsPtrRegion?, Option.some.injEq] at hp; subst hp
    exact ZSPtrBnd.le_sound hV₁ (b₂ := .unbnd) rfl ha
  | hdr r' _ _ _ =>
    simp only [zsPtrRegion?, Option.some.injEq] at hp; subst hp
    rcases ha with ⟨hr, off, _, _, _, _, rfl, rfl⟩
    exact ⟨hr, zs_bv64_base_delta (ρ₁.base r') (ρ₂.base r') _⟩
  | _ => cases hp

private theorem zs_eqNe_of_iff {o : CmpOp} (ho : o = .eq ∨ o = .ne)
    {a₁ b₁ a₂ b₂ : BitVec 64} (hiff : a₁ = b₁ ↔ a₂ = b₂) :
    o.evalBits a₁ b₁ = o.evalBits a₂ b₂ := by
  rcases ho with rfl | rfl
  · simp only [CmpOp.evalBits]; exact decide_eq_decide.mpr hiff
  · simp only [CmpOp.evalBits]; exact decide_eq_decide.mpr (not_congr hiff)

private theorem zs_eqNe_of_ne {o : CmpOp} (ho : o = .eq ∨ o = .ne)
    {a₁ b₁ a₂ b₂ : BitVec 64} (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) :
    o.evalBits a₁ b₁ = (o == .ne) ∧ o.evalBits a₂ b₂ = (o == .ne) := by
  rcases ho with rfl | rfl
  · exact ⟨by simp only [CmpOp.evalBits]; exact decide_eq_false h1,
           by simp only [CmpOp.evalBits]; exact decide_eq_false h2⟩
  · exact ⟨by simp only [CmpOp.evalBits]; exact decide_eq_true h1,
           by simp only [CmpOp.evalBits]; exact decide_eq_true h2⟩

private theorem zs_opt_eq_iff {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {r : RegionId} (hr : r < cfg.numRegions)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (ha : (a₁ = 0#64 ∧ a₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r,
      a₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ a₂ = ρ₂.base r + BitVec.ofNat 64 off)
    (hb : (b₁ = 0#64 ∧ b₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r,
      b₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ b₂ = ρ₂.base r + BitVec.ofNat 64 off) :
    a₁ = b₁ ↔ a₂ = b₂ := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨oa, hoa, rfl, rfl⟩ <;>
    rcases hb with ⟨rfl, rfl⟩ | ⟨ob, hob, rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h => absurd h.symm (hvp.valid₁.add_ofNat_ne_zero hr hob),
           fun h => absurd h.symm (hvp.valid₂.add_ofNat_ne_zero hr ((hvp.sameSize r hr) ▸ hob))⟩
  · exact ⟨fun h => absurd h (hvp.valid₁.add_ofNat_ne_zero hr hoa),
           fun h => absurd h (hvp.valid₂.add_ofNat_ne_zero hr ((hvp.sameSize r hr) ▸ hoa))⟩
  · constructor
    · intro h; rw [hvp.valid₁.add_ofNat_inj hr hoa hob h]
    · intro h
      rw [hvp.valid₂.add_ofNat_inj hr ((hvp.sameSize r hr) ▸ hoa) ((hvp.sameSize r hr) ▸ hob) h]

private theorem zs_opt_zero_vi_holds {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {r : RegionId} (hr : r < cfg.numRegions)
    {a : Arg K i64} {a₁ a₂ b₁ b₂ : BitVec 64}
    (he₁ : evalArg vs₁ a = some a₁) (he₂ : evalArg vs₂ a = some a₂)
    (hb0 : b₁ = 0#64 ∧ b₂ = 0#64)
    (ha : (a₁ = 0#64 ∧ a₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r,
      a₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ a₂ = ρ₂.base r + BitVec.ofNat 64 off)
    (mkRef : Nat → ZSBranchRef)
    (hmk : ∀ l, l < nv → listGet? vs₁ (nv - 1 - l) = some ⟨i64, a₁⟩ →
      listGet? vs₂ (nv - 1 - l) = some ⟨i64, a₂⟩ → a₁ ≠ 0#64 →
      ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (mkRef l)) :
    let refs := match zsArgLevel? nv a with | some l => [mkRef l] | none => []
    let vi : ZSVarInfo :=
      if o == .eq then ⟨.scal .any, [], refs, none, [], none⟩
      else ⟨.scal .any, refs, [], none, [], none⟩
    ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vi (t := .bool) (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) := by
  rcases hb0 with ⟨rfl, rfl⟩
  have hiff := zs_opt_eq_iff hvp hr ha (Or.inl ⟨rfl, rfl⟩)
  have heq : o.evalBits a₁ 0#64 = o.evalBits a₂ 0#64 := zs_eqNe_of_iff ho hiff
  have hrefs : a₁ ≠ 0#64 →
      ∀ ref ∈ (match zsArgLevel? nv a with | some l => [mkRef l] | none => []),
        ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro hnz ref href
    cases hl : zsArgLevel? nv a with
    | none => rw [hl] at href; cases href
    | some l =>
      rw [hl] at href; simp only [List.mem_singleton] at href; subst href
      obtain ⟨hl_lt, hg1⟩ := zs_argLevel_get? hl he₁
      obtain ⟨_, hg2⟩ := zs_argLevel_get? hl he₂
      exact hmk l hl_lt hg1 hg2 hnz
  rcases ho with rfl | rfl
  · refine ⟨⟨heq, trivial⟩, fun _ => ⟨fun _ _ h => False.elim (List.not_mem_nil h),
      fun hf ref href => ?_, (fun _ h => by cases h)⟩, (fun h => by cases h)⟩
    have hnz : a₁ ≠ 0#64 := by
      simp only [cast_eq, CmpOp.evalBits, decide_eq_false_iff_not] at hf; exact hf
    exact hrefs hnz ref href
  · refine ⟨⟨heq, trivial⟩, fun _ => ⟨fun ht ref href => ?_,
      fun _ _ h => False.elim (List.not_mem_nil h), (fun _ h => by cases h)⟩,
      (fun h => by cases h)⟩
    have hnz : a₁ ≠ 0#64 := by
      simp only [cast_eq, CmpOp.evalBits, decide_eq_true_eq] at ht; exact ht
    exact hrefs hnz ref href

private theorem zs_shiftedBase_ne_zero {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {r hh : Nat} {a₁ a₂ : BitVec 64}
    (ha : ZSValRel cfg ρ₁ ρ₂ (.shiftedBase r hh) i64 a₁ a₂) :
    a₁ ≠ 0#64 ∧ a₂ ≠ 0#64 := by
  rcases ha with ⟨_, h1, h2, rfl, rfl⟩
  have hne : ∀ (b : BitVec 64), hh < b.toNat → b - BitVec.ofNat 64 hh ≠ 0#64 := by
    intro b hb h0
    have hle : BitVec.ofNat 64 hh ≤ b :=
      BitVec.le_def.mpr
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := b.isLt; omega)]; omega)
    have htn := congrArg BitVec.toNat h0
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := b.isLt; omega)] at htn
    simp at htn; omega
  exact ⟨hne _ h1, hne _ h2⟩

private theorem zsCheckCmpBitsEqNe_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {o : CmpOp} (ho : o = .eq ∨ o = .ne) {a b : Arg K i64} {ka kb : ZSRKind} {vi : ZSVarInfo}
    (hchk : zsCheckCmpBitsEqNe cfg o (zsArgLevel? nv a) (zsArgLevel? nv b) ka kb = some vi)
    {a₁ a₂ b₁ b₂ : BitVec 64}
    (he₁ : evalArg vs₁ a = some a₁) (he₂ : evalArg vs₂ a = some a₂)
    (hf₁ : evalArg vs₁ b = some b₁) (hf₂ : evalArg vs₂ b = some b₂)
    (ha : ZSValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ZSValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂) :
    ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vi (t := .bool) (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) := by
  have hmk_nn : ∀ {r' : RegionId} {x₁ x₂ : BitVec 64} (l : Nat),
      l < nv → listGet? vs₁ (nv - 1 - l) = some ⟨i64, x₁⟩ →
      listGet? vs₂ (nv - 1 - l) = some ⟨i64, x₂⟩ → x₁ ≠ 0#64 →
      ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (.ptrNonNull l r') := by
    intro r' x₁ _ l hl hg1 _ hnz
    refine ⟨hl, fun h1 _ => ?_⟩
    rw [hg1] at h1; cases h1; exact hnz
  have hmk_hnn : ∀ {r' off' : Nat} {x₁ x₂ : BitVec 64} (l : Nat),
      l < nv → listGet? vs₁ (nv - 1 - l) = some ⟨i64, x₁⟩ →
      listGet? vs₂ (nv - 1 - l) = some ⟨i64, x₂⟩ → x₁ ≠ 0#64 →
      ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (.hdrNonNull l r' off') := by
    intro r' off' x₁ _ l hl hg1 _ hnz
    refine ⟨hl, fun h1 _ => ?_⟩
    rw [hg1] at h1; cases h1; exact hnz
  have hfb : zsCheckCmpBitsEqNe cfg o (zsArgLevel? nv a) (zsArgLevel? nv b) ka kb =
      (match zsPtrRegion? ka, zsPtrRegion? kb with
       | some r₁, some r₂ =>
           if r₁ < cfg.numRegions && r₁ == r₂ then some (.ofKind (.scal .any)) else none
       | _, _ => none) →
      ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vi (t := .bool) (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) :=
        by
    intro heq; rw [heq] at hchk
    peel1 hchk => r₁ hpa; peel1 hchk => r₂ hpb; peel1 hchk => _ hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨hr, rfl⟩; cases hchk
    have ha' := (zs_ptrRegion_decomp hvp.valid₁ hpa ha).2
    have hb' := (zs_ptrRegion_decomp hvp.valid₁ hpb hb).2
    refine .ofKind ⟨?_, trivial⟩
    rw [ha', hb']
    exact zs_eqNe_of_iff ho ⟨fun h => by rw [h], fun h => by
      have hc := congrArg (· - ρ₁.delta ρ₂ r₁) h; simpa [BitVec.add_sub_cancel] using hc⟩
  have hzero_of_scal : ∀ {s : Nat} {v₁ v₂ : BitVec 64},
      ZSValRel cfg ρ₁ ρ₂ (.scal (.range 0 0 s)) i64 v₁ v₂ → v₁ = 0#64 ∧ v₂ = 0#64 := by
    intro s v₁ v₂ h
    rcases h with ⟨heq, _, h0, _⟩
    have hv : v₁ = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
    exact ⟨hv, heq.symm.trans hv⟩
  have hcomm_eval : o.evalBits a₁ b₁ = o.evalBits b₁ a₁ ∧ o.evalBits a₂ b₂ = o.evalBits b₂ a₂ := by
    rcases ho with rfl | rfl <;> simp only [CmpOp.evalBits]
    · exact ⟨decide_eq_decide.mpr Eq.comm, decide_eq_decide.mpr Eq.comm⟩
    · exact ⟨decide_eq_decide.mpr ne_comm, decide_eq_decide.mpr ne_comm⟩
  have hkb_ne : ∀ (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂),
      ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ⟨.scal .any, [], [], some (o == .ne), [], none⟩
        (t := .bool) (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) := fun h1 h2 => by
    obtain ⟨e1, e2⟩ := zs_eqNe_of_ne ho h1 h2
    refine ⟨⟨e1.trans e2.symm, trivial⟩, fun _ => ⟨fun _ _ h => False.elim (List.not_mem_nil h),
      fun _ _ h => False.elim (List.not_mem_nil h),
      fun kb hkb => by cases hkb; simpa using e1⟩, fun h => by cases h⟩
  cases ka with
  | optPtr r =>
    cases kb with
    | scal sb =>
      cases sb with
      | range lo hi _ =>
        cases lo <;> try (simp only [zsCheckCmpBitsEqNe] at hchk; cases hchk)
        cases hi <;> try (simp only [zsCheckCmpBitsEqNe] at hchk; cases hchk)
        simp only [zsCheckCmpBitsEqNe] at hchk
        split at hchk
        · next hr =>
          cases hchk
          exact zs_opt_zero_vi_holds hvp ho hr he₁ he₂ (hzero_of_scal hb) ha.2
            (fun l => .ptrNonNull l r) (fun l hl hg1 hg2 hnz => hmk_nn l hl hg1 hg2 hnz)
        · cases hchk
      | _ => simp only [zsCheckCmpBitsEqNe] at hchk; cases hchk
    | optPtr r' =>
      simp only [zsCheckCmpBitsEqNe] at hchk
      split at hchk
      · next hc =>
        cases hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; rcases hc with ⟨hr, rfl⟩
        exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr ha.2 hb.2), trivial⟩
      · cases hchk
    | optHdr r' o' =>
      simp only [zsCheckCmpBitsEqNe] at hchk
      split at hchk
      · next hc =>
        cases hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; rcases hc with ⟨hr, rfl⟩
        have hb' : (b₁ = 0#64 ∧ b₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r,
            b₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ b₂ = ρ₂.base r + BitVec.ofNat 64 off := by
          rcases hb.2 with h | ⟨hle, h1, h2⟩; exact Or.inl h; exact Or.inr ⟨o', hle, h1, h2⟩
        exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr ha.2 hb'), trivial⟩
      · cases hchk
    | ptr r' bnd' =>
      simp only [zsCheckCmpBitsEqNe] at hchk
      cases hbr : zsBoundedPtrRegion? (.ptr r' bnd') with
      | none => rw [hbr] at hchk; cases hchk
      | some r'' =>
        rw [hbr] at hchk; dsimp only at hchk
        split at hchk
        · next hc =>
          cases hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨hr, rfl⟩
          obtain ⟨_, off, hle, h1, h2⟩ := zs_bounded_ptr_decomp hbr hb
          exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr ha.2 (Or.inr ⟨off, hle, h1, h2⟩)),
            trivial⟩
        · cases hchk
    | hdr r' _ _ _ =>
      simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at hchk
      split at hchk
      · next hc =>
        cases hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hr, rfl⟩
        rcases hb with ⟨_, off, _, _, _, hle, h1, h2⟩
        exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr ha.2 (Or.inr ⟨off, hle, h1, h2⟩)),
          trivial⟩
      · cases hchk
    | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
      simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at hchk; cases hchk
  | optHdr r o1 =>
    have ha' : (a₁ = 0#64 ∧ a₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r,
        a₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ a₂ = ρ₂.base r + BitVec.ofNat 64 off := by
      rcases ha.2 with h | ⟨hle, h1, h2⟩; exact Or.inl h; exact Or.inr ⟨o1, hle, h1, h2⟩
    cases kb with
    | scal sb =>
      cases sb with
      | range lo hi _ =>
        cases lo <;> try (simp only [zsCheckCmpBitsEqNe] at hchk; cases hchk)
        cases hi <;> try (simp only [zsCheckCmpBitsEqNe] at hchk; cases hchk)
        simp only [zsCheckCmpBitsEqNe] at hchk
        split at hchk
        · next hr =>
          cases hchk
          exact zs_opt_zero_vi_holds hvp ho hr he₁ he₂ (hzero_of_scal hb) ha'
            (fun l => .hdrNonNull l r o1) (fun l hl hg1 hg2 hnz => hmk_hnn l hl hg1 hg2 hnz)
        · cases hchk
      | _ => simp only [zsCheckCmpBitsEqNe] at hchk; cases hchk
    | optPtr r' =>
      simp only [zsCheckCmpBitsEqNe] at hchk
      split at hchk
      · next hc =>
        cases hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; rcases hc with ⟨hr, rfl⟩
        exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr ha' hb.2), trivial⟩
      · cases hchk
    | optHdr r' o' =>
      simp only [zsCheckCmpBitsEqNe] at hchk
      split at hchk
      · next hc =>
        cases hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; rcases hc with ⟨hr, rfl⟩
        have hb' : (b₁ = 0#64 ∧ b₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r,
            b₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ b₂ = ρ₂.base r + BitVec.ofNat 64 off := by
          rcases hb.2 with h | ⟨hle, h1, h2⟩; exact Or.inl h; exact Or.inr ⟨o', hle, h1, h2⟩
        exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr ha' hb'), trivial⟩
      · cases hchk
    | ptr r' bnd' =>
      simp only [zsCheckCmpBitsEqNe] at hchk
      cases hbr : zsBoundedPtrRegion? (.ptr r' bnd') with
      | none => rw [hbr] at hchk; cases hchk
      | some r'' =>
        rw [hbr] at hchk; dsimp only at hchk
        split at hchk
        · next hc =>
          cases hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨hr, rfl⟩
          obtain ⟨_, off, hle, h1, h2⟩ := zs_bounded_ptr_decomp hbr hb
          exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr ha' (Or.inr ⟨off, hle, h1, h2⟩)),
            trivial⟩
        · cases hchk
    | hdr r' _ _ _ =>
      simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at hchk
      split at hchk
      · next hc =>
        cases hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨hr, rfl⟩
        rcases hb with ⟨_, off, _, _, _, hle, h1, h2⟩
        exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr ha' (Or.inr ⟨off, hle, h1, h2⟩)),
          trivial⟩
      · cases hchk
    | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
      simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at hchk; cases hchk
  | scal sa =>
    have hscal_bad : ∀ {sa' : ZSScalInfo},
        (∀ s, sa' ≠ .range 0 0 s) →
        zsCheckCmpBitsEqNe cfg o (zsArgLevel? nv a) (zsArgLevel? nv b) (.scal sa') kb = some vi →
        False := by
      intro sa' hne hc
      cases sa' with
      | range lo' hi' s' =>
        cases lo' with
        | succ _ =>
          cases kb with
          | scal sb =>
            cases sb with
            | range l2 h2 _ =>
              cases l2 <;> try (cases hc)
              cases h2 <;> cases hc
            | _ => cases hc
          | _ => simp [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at hc
        | zero =>
          cases hi' with
          | zero => exact hne s' rfl
          | succ _ =>
            cases kb with
            | scal sb =>
              cases sb with
              | range l2 h2 _ =>
                cases l2 <;> try (cases hc)
                cases h2 <;> cases hc
              | _ => cases hc
            | _ => simp [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at hc
      | _ =>
        cases kb with
        | scal sb =>
          cases sb with
          | range l2 h2 _ =>
            cases l2 <;> try (cases hc)
            cases h2 <;> cases hc
          | _ => cases hc
        | _ => simp [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at hc
    cases sa with
    | range lo hi s0 =>
      cases lo with
      | succ _ => exact False.elim (hscal_bad (fun _ h => by cases h) hchk)
      | zero =>
        cases hi with
        | succ _ => exact False.elim (hscal_bad (fun _ h => by cases h) hchk)
        | zero =>
          have ⟨ha1_0, ha2_0⟩ := hzero_of_scal ha
          cases kb with
          | optPtr r =>
            simp only [zsCheckCmpBitsEqNe] at hchk
            split at hchk
            · next hr =>
              cases hchk
              rw [hcomm_eval.1, hcomm_eval.2]
              exact zs_opt_zero_vi_holds hvp ho hr hf₁ hf₂ ⟨ha1_0, ha2_0⟩ hb.2
                (fun l => .ptrNonNull l r) (fun l hl hg1 hg2 hnz => hmk_nn l hl hg1 hg2 hnz)
            · cases hchk
          | optHdr r o2 =>
            simp only [zsCheckCmpBitsEqNe] at hchk
            split at hchk
            · next hr =>
              cases hchk
              have hb' : (b₁ = 0#64 ∧ b₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r,
                  b₁ = ρ₁.base r + BitVec.ofNat 64 off ∧
                    b₂ = ρ₂.base r + BitVec.ofNat 64 off := by
                rcases hb.2 with h | ⟨hle, h1, h2⟩; exact Or.inl h; exact Or.inr ⟨o2, hle, h1, h2⟩
              rw [hcomm_eval.1, hcomm_eval.2]
              exact zs_opt_zero_vi_holds hvp ho hr hf₁ hf₂ ⟨ha1_0, ha2_0⟩ hb'
                (fun l => .hdrNonNull l r o2) (fun l hl hg1 hg2 hnz => hmk_hnn l hl hg1 hg2 hnz)
            · cases hchk
          | shiftedBase r hh =>
            simp only [zsCheckCmpBitsEqNe] at hchk
            split at hchk
            · cases hchk
              have ⟨h1, h2⟩ := zs_shiftedBase_ne_zero hb
              subst ha1_0; subst ha2_0; exact hkb_ne h1.symm h2.symm
            · cases hchk
          | ptr r bnd =>
            simp only [zsCheckCmpBitsEqNe] at hchk
            cases hbr : zsBoundedPtrRegion? (.ptr r bnd) with
            | none => rw [hbr] at hchk; cases hchk
            | some r'' =>
              rw [hbr] at hchk; dsimp only at hchk
              split at hchk
              · next hr =>
                cases hchk
                obtain ⟨_, off, hle, rfl, rfl⟩ := zs_bounded_ptr_decomp hbr hb
                subst ha1_0; subst ha2_0
                exact hkb_ne (hvp.valid₁.add_ofNat_ne_zero hr hle).symm
                  (hvp.valid₂.add_ofNat_ne_zero hr ((hvp.sameSize r'' hr) ▸ hle)).symm
              · cases hchk
          | hdr r _ _ _ =>
            simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at hchk
            split at hchk
            · next hr =>
              cases hchk
              rcases hb with ⟨_, off, _, _, _, hle, rfl, rfl⟩
              subst ha1_0; subst ha2_0
              exact hkb_ne (hvp.valid₁.add_ofNat_ne_zero hr hle).symm
                (hvp.valid₂.add_ofNat_ne_zero hr ((hvp.sameSize r hr) ▸ hle)).symm
            · cases hchk
          | scal sb =>
            cases sb with
            | range l2 h2 _ =>
              cases l2 <;> try (cases hchk)
              cases h2 <;> cases hchk
            | _ => cases hchk
          | optPtrOff _ | wrapLimit _ => cases hchk
    | _ => exact False.elim (hscal_bad (fun _ h => by cases h) hchk)
  | shiftedBase r hh =>
    cases kb with
    | scal sb =>
      cases sb with
      | range lo hi _ =>
        cases lo <;> try (simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk)
        cases hi <;> try (simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk)
        simp only [zsCheckCmpBitsEqNe] at hchk
        split at hchk
        · cases hchk
          have ⟨h1, h2⟩ := zs_shiftedBase_ne_zero ha
          have ⟨hb1_0, hb2_0⟩ := hzero_of_scal hb
          subst hb1_0; subst hb2_0; exact hkb_ne h1 h2
        · cases hchk
      | _ => simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk
    | _ => simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at hchk; cases hchk
  | ptr r bnd =>
    cases kb with
    | optPtr r' =>
      simp only [zsCheckCmpBitsEqNe] at hchk
      cases hbr : zsBoundedPtrRegion? (.ptr r bnd) with
      | none => rw [hbr] at hchk; cases hchk
      | some r'' =>
        rw [hbr] at hchk; dsimp only at hchk
        split at hchk
        · next hc =>
          cases hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨hr, rfl⟩
          obtain ⟨_, off, hle, h1, h2⟩ := zs_bounded_ptr_decomp hbr ha
          exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr (Or.inr ⟨off, hle, h1, h2⟩) hb.2),
            trivial⟩
        · cases hchk
    | optHdr r' o' =>
      simp only [zsCheckCmpBitsEqNe] at hchk
      cases hbr : zsBoundedPtrRegion? (.ptr r bnd) with
      | none => rw [hbr] at hchk; cases hchk
      | some r'' =>
        rw [hbr] at hchk; dsimp only at hchk
        split at hchk
        · next hc =>
          cases hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨hr, rfl⟩
          obtain ⟨_, off, hle, h1, h2⟩ := zs_bounded_ptr_decomp hbr ha
          have hb' : (b₁ = 0#64 ∧ b₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r'',
              b₁ = ρ₁.base r'' + BitVec.ofNat 64 off ∧ b₂ = ρ₂.base r'' + BitVec.ofNat 64 off := by
            rcases hb.2 with h | ⟨hle', h1', h2'⟩; exact Or.inl h; exact Or.inr ⟨o', hle', h1', h2'⟩
          exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr (Or.inr ⟨off, hle, h1, h2⟩) hb'),
            trivial⟩
        · cases hchk
    | scal sb =>
      cases sb with
      | range lo hi _ =>
        cases lo <;> try (simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk)
        cases hi <;> try (simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk)
        simp only [zsCheckCmpBitsEqNe] at hchk
        cases hbr : zsBoundedPtrRegion? (.ptr r bnd) with
        | none => rw [hbr] at hchk; cases hchk
        | some r'' =>
          rw [hbr] at hchk; dsimp only at hchk
          split at hchk
          · next hr =>
            cases hchk
            obtain ⟨_, off, hle, rfl, rfl⟩ := zs_bounded_ptr_decomp hbr ha
            have ⟨hb1_0, hb2_0⟩ := hzero_of_scal hb
            subst hb1_0; subst hb2_0
            exact hkb_ne (hvp.valid₁.add_ofNat_ne_zero hr hle)
              (hvp.valid₂.add_ofNat_ne_zero hr ((hvp.sameSize r'' hr) ▸ hle))
          · cases hchk
      | _ => simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk
    | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ => exact hfb rfl
  | hdr r lo hi step =>
    cases kb with
    | optPtr r' =>
      simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at hchk
      split at hchk
      · next hc =>
        cases hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; rcases hc with ⟨hr, rfl⟩
        rcases ha with ⟨_, off, _, _, _, hle, h1, h2⟩
        exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr (Or.inr ⟨off, hle, h1, h2⟩) hb.2),
          trivial⟩
      · cases hchk
    | optHdr r' o' =>
      simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at hchk
      split at hchk
      · next hc =>
        cases hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; rcases hc with ⟨hr, rfl⟩
        rcases ha with ⟨_, off, _, _, _, hle, h1, h2⟩
        have hb' : (b₁ = 0#64 ∧ b₂ = 0#64) ∨ ∃ off ≤ ρ₁.size r,
            b₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ b₂ = ρ₂.base r + BitVec.ofNat 64 off := by
          rcases hb.2 with h | ⟨hle', h1', h2'⟩; exact Or.inl h; exact Or.inr ⟨o', hle', h1', h2'⟩
        exact .ofKind ⟨zs_eqNe_of_iff ho (zs_opt_eq_iff hvp hr (Or.inr ⟨off, hle, h1, h2⟩) hb'),
          trivial⟩
      · cases hchk
    | scal sb =>
      cases sb with
      | range lo' hi' _ =>
        cases lo' <;> try (simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk)
        cases hi' <;> try (simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk)
        simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at hchk
        split at hchk
        · next hr =>
          cases hchk
          rcases ha with ⟨_, off, _, _, _, hle, rfl, rfl⟩
          have ⟨hb1_0, hb2_0⟩ := hzero_of_scal hb
          subst hb1_0; subst hb2_0
          exact hkb_ne (hvp.valid₁.add_ofNat_ne_zero hr hle)
            (hvp.valid₂.add_ofNat_ne_zero hr ((hvp.sameSize r hr) ▸ hle))
        · cases hchk
      | _ => simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk
    | ptr _ _ | hdr _ _ _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ => exact hfb rfl
  | optPtrOff _ | wrapLimit _ =>
    cases kb with
    | scal sb =>
      cases sb with
      | range lo hi _ =>
        cases lo <;> try (simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?,
          zsPtrRegion?] at hchk; cases hchk)
        cases hi <;> simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?,
          zsPtrRegion?] at hchk <;> cases hchk
      | _ => simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at hchk; cases hchk
    | _ => simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at hchk; cases hchk

private theorem zs_ptrLoOff?_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {r lo : Nat} {k : ZSRKind} (hlo : zsPtrLoOff? r k = some lo)
    {x₁ x₂ : BitVec 64} (hx : ZSValRel cfg ρ₁ ρ₂ k i64 x₁ x₂) :
    ∃ off, lo ≤ off ∧ off ≤ ρ₁.size r ∧
      x₁ = ρ₁.base r + BitVec.ofNat 64 off ∧ x₂ = ρ₂.base r + BitVec.ofNat 64 off := by
  cases k with
  | ptr r' bnd =>
    cases bnd with
    | bnd lo' =>
      simp only [zsPtrLoOff?] at hlo; split at hlo <;> try cases hlo
      next heq =>
        obtain rfl := beq_iff_eq.mp heq
        rcases hx with ⟨_, off, h1, h2, rfl, rfl⟩; exact ⟨off, h1, h2, rfl, rfl⟩
    | _ => cases hlo
  | hdr r' lo' _ _ =>
    simp only [zsPtrLoOff?] at hlo; split at hlo <;> try cases hlo
    next heq =>
      obtain rfl := beq_iff_eq.mp heq
      rcases hx with ⟨_, off, h1, _, _, h2, rfl, rfl⟩; exact ⟨off, h1, h2, rfl, rfl⟩
  | _ => cases hlo

private theorem zs_ordCmpRefs_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {r : RegionId} (hr : r < cfg.numRegions) {o : CmpOp}
    (ho : o = .ult ∨ o = .ule ∨ o = .ugt ∨ o = .uge)
    {a b : Arg K i64} {ka kb : ZSRKind} {a₁ a₂ b₁ b₂ : BitVec 64}
    (he₁ : evalArg vs₁ a = some a₁) (he₂ : evalArg vs₂ a = some a₂)
    (hf₁ : evalArg vs₁ b = some b₁) (hf₂ : evalArg vs₂ b = some b₂)
    (ha : ZSValRel cfg ρ₁ ρ₂ ka i64 a₁ a₂) (hb : ZSValRel cfg ρ₁ ρ₂ kb i64 b₁ b₂)
    (hba : zsBoundedPtrRegion? ka = some r) (hbb : zsBoundedPtrRegion? kb = some r) :
    o.evalBits a₁ b₁ = o.evalBits a₂ b₂ ∧
    (o.evalBits a₁ b₁ = true →
      ∀ ref ∈ (zsOrdCmpRefs o r (zsArgLevel? nv a) (zsArgLevel? nv b) ka kb).1,
        ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
    (o.evalBits a₁ b₁ = false →
      ∀ ref ∈ (zsOrdCmpRefs o r (zsArgLevel? nv a) (zsArgLevel? nv b) ka kb).2,
        ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) := by
  obtain ⟨_, oa, hoa, ha1, ha2⟩ := zs_bounded_ptr_decomp hba ha
  obtain ⟨_, ob, hob, hb1, hb2⟩ := zs_bounded_ptr_decomp hbb hb
  have hna1 : a₁.toNat = (ρ₁.base r).toNat + oa := by
    rw [ha1]; exact hvp.valid₁.add_ofNat_toNat hr hoa
  have hna2 : a₂.toNat = (ρ₂.base r).toNat + oa := by
    rw [ha2]; exact hvp.valid₂.add_ofNat_toNat hr ((hvp.sameSize r hr) ▸ hoa)
  have hnb1 : b₁.toNat = (ρ₁.base r).toNat + ob := by
    rw [hb1]; exact hvp.valid₁.add_ofNat_toNat hr hob
  have hnb2 : b₂.toNat = (ρ₂.base r).toNat + ob := by
    rw [hb2]; exact hvp.valid₂.add_ofNat_toNat hr ((hvp.sameSize r hr) ▸ hob)
  have hpeer : ∀ {x y : Arg K i64} {x₁ x₂ y₁ y₂ : BitVec 64},
      evalArg vs₁ x = some x₁ → evalArg vs₂ x = some x₂ →
      evalArg vs₁ y = some y₁ → evalArg vs₂ y = some y₂ →
      x₁.toNat ≤ y₁.toNat →
      ∀ ref ∈ (match zsArgLevel? nv x, zsArgLevel? nv y with
        | some lx, some ly => [ZSBranchRef.ptrLePeer lx ly] | _, _ => []),
        ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro x y x₁ x₂ y₁ y₂ hx1 hx2 hy1 hy2 hle ref href
    cases hlx : zsArgLevel? nv x with
    | none => rw [hlx] at href; cases href
    | some lx =>
      cases hly : zsArgLevel? nv y with
      | none => rw [hlx, hly] at href; cases href
      | some ly =>
        rw [hlx, hly] at href; simp only [List.mem_singleton] at href; subst href
        obtain ⟨hlx_lt, hgx1⟩ := zs_argLevel_get? hlx hx1
        obtain ⟨hly_lt, hgy1⟩ := zs_argLevel_get? hly hy1
        refine ⟨hlx_lt, hly_lt, fun h1 _ hp1 _ => ?_⟩
        rw [hgx1] at h1; rw [hgy1] at hp1; cases h1; cases hp1; exact hle
  have hstrict : ∀ {x : Arg K i64} {x₁ x₂ : BitVec 64} {ox : Nat},
      evalArg vs₁ x = some x₁ → evalArg vs₂ x = some x₂ →
      x₁ = ρ₁.base r + BitVec.ofNat 64 ox → x₂ = ρ₂.base r + BitVec.ofNat 64 ox →
      ox < ρ₁.size r →
      ∀ ref ∈ (match zsArgLevel? nv x with
          | some l => [ZSBranchRef.ptrStrictInReg l r] | none => []),
        ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref := by
    intro x x₁ x₂ ox hx1 hx2 h1x h2x hlt ref href
    cases hlx : zsArgLevel? nv x with
    | none => rw [hlx] at href; cases href
    | some l =>
      rw [hlx] at href; simp only [List.mem_singleton] at href; subst href
      obtain ⟨hl_lt, hgx1⟩ := zs_argLevel_get? hlx hx1
      obtain ⟨_, hgx2⟩ := zs_argLevel_get? hlx hx2
      refine ⟨hl_lt, fun h1 h2 => ?_⟩
      rw [hgx1] at h1; rw [hgx2] at h2; cases h1; cases h2
      exact ⟨ox, hlt, h1x, h2x⟩
  have hgelo : ∀ {x : Arg K i64} {x₁ x₂ : BitVec 64} {ox lo l : Nat}
      {ky : ZSRKind} {y₁ y₂ : BitVec 64},
      evalArg vs₁ x = some x₁ → evalArg vs₂ x = some x₂ →
      x₁ = ρ₁.base r + BitVec.ofNat 64 ox → x₂ = ρ₂.base r + BitVec.ofNat 64 ox →
      ox ≤ ρ₁.size r → y₁.toNat ≤ x₁.toNat → ZSValRel cfg ρ₁ ρ₂ ky i64 y₁ y₂ →
      zsPtrLoOff? r ky = some lo → zsArgLevel? nv x = some l →
      ZSBranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ (.ptrGeLo l r lo) := by
    intro x x₁ x₂ ox lo l ky y₁ y₂ hx1 hx2 h1x h2x hox hle hy hplo hlx
    obtain ⟨hl_lt, hgx1⟩ := zs_argLevel_get? hlx hx1
    obtain ⟨_, hgx2⟩ := zs_argLevel_get? hlx hx2
    obtain ⟨oy, hlo_y, hoy_sz, hy1, _⟩ := zs_ptrLoOff?_sound hplo hy
    have hnx : x₁.toNat = (ρ₁.base r).toNat + ox := by
      rw [h1x]; exact hvp.valid₁.add_ofNat_toNat hr hox
    have hny : y₁.toNat = (ρ₁.base r).toNat + oy := by
      rw [hy1]; exact hvp.valid₁.add_ofNat_toNat hr hoy_sz
    refine ⟨hl_lt, fun h1 h2 => ?_⟩
    rw [hgx1] at h1; rw [hgx2] at h2; cases h1; cases h2
    exact ⟨ox, by omega, hox, h1x, h2x⟩
  rcases ho with rfl | rfl | rfl | rfl
  · refine ⟨by simp only [CmpOp.evalBits, BitVec.ult, hna1, hna2, hnb1, hnb2]
               exact decide_eq_decide.mpr (by omega),
      fun ht ref href => ?_, fun hf ref href => ?_⟩
    · simp only [CmpOp.evalBits, BitVec.ult, decide_eq_true_eq, hna1, hnb1] at ht
      unfold zsOrdCmpRefs at href; dsimp only at href; simp only [List.mem_append] at href
      rcases href with h1 | h2
      · split at h1
        · exact hstrict he₁ he₂ ha1 ha2 (by omega) ref h1
        · cases h1
      · exact hpeer he₁ he₂ hf₁ hf₂ (by omega) ref h2
    · simp only [CmpOp.evalBits, BitVec.ult, decide_eq_false_iff_not, hna1, hnb1] at hf
      unfold zsOrdCmpRefs at href; dsimp only at href; simp only [List.mem_append] at href
      rcases href with h1 | h2
      · cases hla : zsArgLevel? nv a with
        | none => rw [hla] at h1; cases h1
        | some l =>
          cases hplo : zsPtrLoOff? r kb with
          | none => rw [hla, hplo] at h1; cases h1
          | some lo =>
            rw [hla, hplo] at h1; simp only [List.mem_singleton] at h1; subst h1
            exact hgelo he₁ he₂ ha1 ha2 hoa (by omega) hb hplo hla
      · exact hpeer hf₁ hf₂ he₁ he₂ (by omega) ref h2
  · refine ⟨by simp only [CmpOp.evalBits, BitVec.ule, hna1, hna2, hnb1, hnb2]
               exact decide_eq_decide.mpr (by omega),
      fun ht ref href => ?_, fun hf ref href => ?_⟩
    · simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq, hna1, hnb1] at ht
      unfold zsOrdCmpRefs at href; dsimp only at href; simp only [List.mem_append] at href
      rcases href with h1 | h2
      · cases hlb : zsArgLevel? nv b with
        | none => rw [hlb] at h1; cases h1
        | some l =>
          cases hplo : zsPtrLoOff? r ka with
          | none => rw [hlb, hplo] at h1; cases h1
          | some lo =>
            rw [hlb, hplo] at h1; simp only [List.mem_singleton] at h1; subst h1
            exact hgelo hf₁ hf₂ hb1 hb2 hob (by omega) ha hplo hlb
      · exact hpeer he₁ he₂ hf₁ hf₂ (by omega) ref h2
    · simp only [CmpOp.evalBits, BitVec.ule, decide_eq_false_iff_not, hna1, hnb1] at hf
      unfold zsOrdCmpRefs at href; dsimp only at href; simp only [List.mem_append] at href
      rcases href with h1 | h2
      · split at h1
        · exact hstrict hf₁ hf₂ hb1 hb2 (by omega) ref h1
        · cases h1
      · exact hpeer hf₁ hf₂ he₁ he₂ (by omega) ref h2
  · refine ⟨by simp only [CmpOp.evalBits, BitVec.ult, hna1, hna2, hnb1, hnb2]
               exact decide_eq_decide.mpr (by omega),
      fun ht ref href => ?_, fun hf ref href => ?_⟩
    · simp only [CmpOp.evalBits, BitVec.ult, decide_eq_true_eq, hna1, hnb1] at ht
      unfold zsOrdCmpRefs at href; dsimp only at href; simp only [List.mem_append] at href
      rcases href with h1 | h2
      · split at h1
        · exact hstrict hf₁ hf₂ hb1 hb2 (by omega) ref h1
        · cases h1
      · exact hpeer hf₁ hf₂ he₁ he₂ (by omega) ref h2
    · simp only [CmpOp.evalBits, BitVec.ult, decide_eq_false_iff_not, hna1, hnb1] at hf
      unfold zsOrdCmpRefs at href; dsimp only at href; simp only [List.mem_append] at href
      rcases href with h1 | h2
      · cases hlb : zsArgLevel? nv b with
        | none => rw [hlb] at h1; cases h1
        | some l =>
          cases hplo : zsPtrLoOff? r ka with
          | none => rw [hlb, hplo] at h1; cases h1
          | some lo =>
            rw [hlb, hplo] at h1; simp only [List.mem_singleton] at h1; subst h1
            exact hgelo hf₁ hf₂ hb1 hb2 hob (by omega) ha hplo hlb
      · exact hpeer he₁ he₂ hf₁ hf₂ (by omega) ref h2
  · refine ⟨by simp only [CmpOp.evalBits, BitVec.ule, hna1, hna2, hnb1, hnb2]
               exact decide_eq_decide.mpr (by omega),
      fun ht ref href => ?_, fun hf ref href => ?_⟩
    · simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq, hna1, hnb1] at ht
      unfold zsOrdCmpRefs at href; dsimp only at href; simp only [List.mem_append] at href
      rcases href with h1 | h2
      · cases hla : zsArgLevel? nv a with
        | none => rw [hla] at h1; cases h1
        | some l =>
          cases hplo : zsPtrLoOff? r kb with
          | none => rw [hla, hplo] at h1; cases h1
          | some lo =>
            rw [hla, hplo] at h1; simp only [List.mem_singleton] at h1; subst h1
            exact hgelo he₁ he₂ ha1 ha2 hoa (by omega) hb hplo hla
      · exact hpeer hf₁ hf₂ he₁ he₂ (by omega) ref h2
    · simp only [CmpOp.evalBits, BitVec.ule, decide_eq_false_iff_not, hna1, hnb1] at hf
      unfold zsOrdCmpRefs at href; dsimp only at href; simp only [List.mem_append] at href
      rcases href with h1 | h2
      · split at h1
        · exact hstrict he₁ he₂ ha1 ha2 (by omega) ref h1
        · cases h1
      · exact hpeer he₁ he₂ hf₁ hf₂ (by omega) ref h2

/-- Complete soundness of `zsCheckCmpBits` across all scalar and pointer comparisons. -/
theorem zsCheckCmpBits_sound {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair cfg ρ₁ ρ₂) {nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {n : Nat} {o : CmpOp} {a b : Arg K (.bits n)} {va vb vi : ZSVarInfo}
    (hchk : zsCheckCmpBits cfg n o (zsArgLevel? nv a) (zsArgLevel? nv b) va vb = some vi)
    {a₁ a₂ b₁ b₂ : BitVec n}
    (he₁ : evalArg vs₁ a = some a₁) (he₂ : evalArg vs₂ a = some a₂)
    (hf₁ : evalArg vs₁ b = some b₁) (hf₂ : evalArg vs₂ b = some b₂)
    (hva : ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ va (t := .bits n) a₁ a₂)
    (hvb : ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vb (t := .bits n) b₁ b₂) :
    ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ vi (t := .bool) (o.evalBits a₁ b₁) (o.evalBits a₂ b₂) := by
  unfold zsCheckCmpBits at hchk
  cases hka : va.kind with
  | scal sa =>
    cases hkb : vb.kind with
    | scal sb =>
      rw [hka, hkb] at hchk; cases hchk
      have hva1 := hva.1; rw [hka] at hva1; rcases hva1 with ⟨rfl, hsa⟩
      have hvb1 := hvb.1; rw [hkb] at hvb1; rcases hvb1 with ⟨rfl, hsb⟩
      refine ⟨⟨rfl, trivial⟩, fun _ => ⟨fun ht ref href => ?_, fun hf ref href => ?_,
        fun kb hkb_eq => ?_⟩, fun h => by cases h⟩
      · simp only [cast_eq] at ht
        simp only [List.mem_append] at href
        rcases href with ((((h1 | h2) | h3) | h4) | h5) | h6
        · cases hla : zsArgLevel? nv a with
          | none => rw [hla] at h1; cases h1
          | some lvl =>
            rw [hla] at h1
            cases sb with
            | range lo hi _ =>
              rcases hsb with ⟨hblo, hbhi, _⟩
              exact (zs_scalCmpRefs_sound he₁ he₂ rfl hla hblo hbhi o).1 ht ref h1
            | _ => cases h1
        · cases hlb : zsArgLevel? nv b with
          | none => rw [hlb] at h2; cases h2
          | some lvl =>
            rw [hlb] at h2
            cases sa with
            | range lo hi _ =>
              rcases hsa with ⟨halo, hahi, _⟩
              exact (zs_scalCmpRefs_sound hf₁ hf₂ rfl hlb halo hahi (zsSwapCmpOp o)).1
                (by rw [zs_cmp_swap_evalBits]; exact ht) ref h2
            | _ => cases h2
        · by_cases hn : n = 64
          · subst hn; exact (zs_diffCmpRefs_sound hva hsb o).1 ht ref h3
          · have hf64 : (n == 64) = false := beq_false_of_ne hn; rw [hf64] at h3; cases h3
        · by_cases hn : n = 64
          · subst hn
            exact (zs_diffCmpRefs_sound hvb hsa (zsSwapCmpOp o)).1
              (by rw [zs_cmp_swap_evalBits]; exact ht) ref h4
          · have hf64 : (n == 64) = false := beq_false_of_ne hn; rw [hf64] at h4; cases h4
        · by_cases hn : n = 64
          · subst hn; exact (zs_shiftedCapCmpRefs_sound he₁ he₂ rfl hsb o).1 ht ref h5
          · have hf64 : (n == 64) = false := beq_false_of_ne hn; rw [hf64] at h5; cases h5
        · by_cases hn : n = 64
          · subst hn
            exact (zs_shiftedCapCmpRefs_sound hf₁ hf₂ rfl hsa (zsSwapCmpOp o)).1
              (by rw [zs_cmp_swap_evalBits]; exact ht) ref h6
          · have hf64 : (n == 64) = false := beq_false_of_ne hn; rw [hf64] at h6; cases h6
      · simp only [cast_eq] at hf
        simp only [List.mem_append] at href
        rcases href with ((((h1 | h2) | h3) | h4) | h5) | h6
        · cases hla : zsArgLevel? nv a with
          | none => rw [hla] at h1; cases h1
          | some lvl =>
            rw [hla] at h1
            cases sb with
            | range lo hi _ =>
              rcases hsb with ⟨hblo, hbhi, _⟩
              exact (zs_scalCmpRefs_sound he₁ he₂ rfl hla hblo hbhi o).2 hf ref h1
            | _ => cases h1
        · cases hlb : zsArgLevel? nv b with
          | none => rw [hlb] at h2; cases h2
          | some lvl =>
            rw [hlb] at h2
            cases sa with
            | range lo hi _ =>
              rcases hsa with ⟨halo, hahi, _⟩
              exact (zs_scalCmpRefs_sound hf₁ hf₂ rfl hlb halo hahi (zsSwapCmpOp o)).2
                (by rw [zs_cmp_swap_evalBits]; exact hf) ref h2
            | _ => cases h2
        · by_cases hn : n = 64
          · subst hn; exact (zs_diffCmpRefs_sound hva hsb o).2 hf ref h3
          · have hf64 : (n == 64) = false := beq_false_of_ne hn; rw [hf64] at h3; cases h3
        · by_cases hn : n = 64
          · subst hn
            exact (zs_diffCmpRefs_sound hvb hsa (zsSwapCmpOp o)).2
              (by rw [zs_cmp_swap_evalBits]; exact hf) ref h4
          · have hf64 : (n == 64) = false := beq_false_of_ne hn; rw [hf64] at h4; cases h4
        · by_cases hn : n = 64
          · subst hn; exact (zs_shiftedCapCmpRefs_sound he₁ he₂ rfl hsb o).2 hf ref h5
          · have hf64 : (n == 64) = false := beq_false_of_ne hn; rw [hf64] at h5; cases h5
        · by_cases hn : n = 64
          · subst hn
            exact (zs_shiftedCapCmpRefs_sound hf₁ hf₂ rfl hsa (zsSwapCmpOp o)).2
              (by rw [zs_cmp_swap_evalBits]; exact hf) ref h6
          · have hf64 : (n == 64) = false := beq_false_of_ne hn; rw [hf64] at h6; cases h6
      · simpa using zs_scalCmpKnownBool_sound hsa hsb o hkb_eq
    | ptr _ _ | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
      rw [hka, hkb] at hchk; dsimp only at hchk
      split at hchk
      · cases hchk
      · next hne =>
        have hn64 : n = 64 := by
          have : (n != 64) = false := Bool.eq_false_iff.mpr hne
          exact of_decide_eq_true (by simpa [bne] using this)
        subst hn64
        have hva1 := hva.1; rw [hka] at hva1
        have hvb1 := hvb.1; rw [hkb] at hvb1
        cases hwr : zsWrapCmpBool cfg o (.scal sa) vb.kind with
        | some b0 =>
          rw [hkb] at hwr; rw [hwr] at hchk; cases hchk
          obtain ⟨e1, e2⟩ := zsWrapCmpBool_sound hvp hwr hva1 hvb1
          refine ⟨⟨e1.trans e2.symm, trivial⟩,
              fun _ => ⟨fun _ _ h => False.elim (List.not_mem_nil h),
            fun _ _ h => False.elim (List.not_mem_nil h),
            fun kb hkb_eq => by cases hkb_eq; simpa using e1⟩, fun h => by cases h⟩
        | none =>
          rw [hkb] at hwr; rw [hwr] at hchk
          cases o with
          | eq => exact zsCheckCmpBitsEqNe_sound hvp (Or.inl rfl) hchk he₁ he₂ hf₁ hf₂ hva1 hvb1
          | ne => exact zsCheckCmpBitsEqNe_sound hvp (Or.inr rfl) hchk he₁ he₂ hf₁ hf₂ hva1 hvb1
          | _ => simp [zsBoundedPtrRegion?] at hchk
  | ptr _ _ | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
    rw [hka] at hchk; dsimp only at hchk
    split at hchk
    · cases hchk
    · next hne =>
      have hn64 : n = 64 := by
        have : (n != 64) = false := Bool.eq_false_iff.mpr hne
        exact of_decide_eq_true (by simpa [bne] using this)
      subst hn64
      have hva1 := hva.1; rw [hka] at hva1
      have hvb1 := hvb.1
      cases hwr : zsWrapCmpBool cfg o va.kind vb.kind with
      | some b0 =>
        rw [hka] at hwr; rw [hwr] at hchk; cases hchk
        obtain ⟨e1, e2⟩ := zsWrapCmpBool_sound hvp hwr hva1 hvb1
        refine ⟨⟨e1.trans e2.symm, trivial⟩, fun _ => ⟨fun _ _ h => False.elim (List.not_mem_nil h),
          fun _ _ h => False.elim (List.not_mem_nil h),
          fun kb hkb_eq => by cases hkb_eq; simpa using e1⟩, fun h => by cases h⟩
      | none =>
        rw [hka] at hwr; rw [hwr] at hchk
        cases o with
        | eq => exact zsCheckCmpBitsEqNe_sound hvp (Or.inl rfl) hchk he₁ he₂ hf₁ hf₂ hva1 hvb1
        | ne => exact zsCheckCmpBitsEqNe_sound hvp (Or.inr rfl) hchk he₁ he₂ hf₁ hf₂ hva1 hvb1
        | ult | ule | ugt | uge =>
          dsimp only at hchk
          cases hba : zsBoundedPtrRegion? va.kind with
          | none => rw [hka] at hba; rw [hba] at hchk; cases hchk
          | some r₁ =>
            cases hbb : zsBoundedPtrRegion? vb.kind with
            | none => rw [hka] at hba; rw [hba, hbb] at hchk; cases hchk
            | some r₂ =>
              rw [hka] at hba; rw [hba, hbb] at hchk; dsimp only at hchk
              split at hchk <;> try cases hchk
              next hc =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
                rcases hc with ⟨hr, rfl⟩
                have hord_go : ∀ (o' : CmpOp),
                    (o' = .ult ∨ o' = .ule ∨ o' = .ugt ∨ o' = .uge) →
                    ZSVarInfoHolds cfg ρ₁ ρ₂ nv vs₁ vs₂
                      ⟨.scal .any, (zsOrdCmpRefs o' r₁ (zsArgLevel? nv a) (zsArgLevel? nv b)
                        va.kind vb.kind).1,
                        (zsOrdCmpRefs o' r₁ (zsArgLevel? nv a) (zsArgLevel? nv b)
                        va.kind vb.kind).2, none, [], none⟩
                      (t := .bool) (o'.evalBits a₁ b₁) (o'.evalBits a₂ b₂) := by
                  intro o' ho'
                  obtain ⟨heq, ht, hf⟩ :=
                    zs_ordCmpRefs_sound (nv := nv) hvp hr ho' he₁ he₂ hf₁ hf₂ hva1 hvb1 hba hbb
                  rw [hka]
                  exact ⟨⟨heq, trivial⟩, fun _ => ⟨fun h => ht (by simpa using h),
                    fun h => hf (by simpa using h), fun _ hc => by cases hc⟩, fun h => by cases h⟩
                rw [← hka]
                first
                | exact hord_go .ult (.inl rfl)
                | exact hord_go .ule (.inr (.inl rfl))
                | exact hord_go .ugt (.inr (.inr (.inl rfl)))
                | exact hord_go .uge (.inr (.inr (.inr rfl)))
        | slt | sle | sgt | sge => cases hchk

end

private theorem univNativeBinSlabIndepCmp_std3_bundle : True := by
  let _ := @zsArgInfo_sound
  let _ := @zsCheckArgSubtypes_sound
  let _ := @zsCheckAllScalArgs_sound
  let _ := @zsCheckAddPtrScal_sound
  let _ := @zsCheckAndPtrMask_sound
  let _ := @zsCheckCmpBits_sound
  trivial

#assert_std3 univNativeBinSlabIndepCmp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
