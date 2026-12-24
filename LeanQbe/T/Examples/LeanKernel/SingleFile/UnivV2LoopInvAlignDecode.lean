/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Gap B Symbolic No-`.mdata` Domain Witnesses
(`SingleFile/UnivV2LoopInvAlignDecode`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves `sfLksfNoTag13 (kwEncLksfStream ...)` and `sfLkmvNoTag13 (kwEncLkmvBlob ...)` symbolically
over `SfExprEnc` / `KwExprEnc` (**NEVER unfolding `kissatUnsatProgNat`!**), discharging:
- `sfLkmvNoTag13_mv_kissat : sfLkmvNoTag13 mv_kissat = true`,
- `sfLksfNoTag13_bs_kissat : sfLksfNoTag13 bs_kissat = true`,
- `sfLksfNoTag13_bs_kissat_prelude`, `sfLksfNoTag13_bs_kissat_cic`,
  `sfLksfNoTag13_bs_kissat_bad_hdr`,
- `lkSfV2SingleFileStd3NoMDataDom_bs_kissat :
   lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) (8 * 1024 * 1024) #[bs_kissat] = true`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignDecode

open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapObj lkMaxMpzLimbs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopInvAlignDecode leaked arch imports: {arch.toList}"


/-! ## 1. Symbolic `sfLksfNoTag13` / `sfLkmvNoTag13` Proofs (ZERO big-`Nat` reduction!) -/

private theorem dec_u8_pu8 (b : Nat) (hb : b < 256) (rem : List UInt8) :
    univDecU8 (sfPu8 b ++ rem) = some (b, rem) := by
  simp only [sfPu8, List.singleton_append, univDecU8]
  congr 1; apply Prod.ext
  · change (b % 256) % 256 = b; omega
  · rfl

private theorem dec_u32_pu32 (n : Nat) (hn : n < 2 ^ 32) (rem : List UInt8) :
    univDecU32 (sfPu32 n ++ rem) = some (n, rem) := by
  simp only [sfPu32, List.cons_append, List.nil_append, univDecU32]
  congr 1; apply Prod.ext
  · change (n % 256) % 256 + 256 * ((n / 256 % 256) % 256 +
      256 * ((n / 65536 % 256) % 256 + 256 * ((n / 16777216 % 256) % 256))) = n
    omega
  · rfl

private theorem dec_u64_pu64 (n : Nat) (hn : n < 2 ^ 64) (rem : List UInt8) :
    univDecU64 (sfPu64 n ++ rem) = some (n, rem) := by
  simp only [sfPu64, sfPu32, List.cons_append, List.nil_append, univDecU64]
  congr 1; apply Prod.ext
  · change ((n % 4294967296 % 256) % 256 + 256 * ((n % 4294967296 / 256 % 256) % 256 +
      256 * ((n % 4294967296 / 65536 % 256) % 256 +
      256 * ((n % 4294967296 / 16777216 % 256) % 256)))) +
      4294967296 * ((n / 4294967296 % 256) % 256 + 256 * ((n / 4294967296 / 256 % 256) % 256 +
      256 * ((n / 4294967296 / 65536 % 256) % 256 +
      256 * ((n / 4294967296 / 16777216 % 256) % 256)))) = n
    omega
  · rfl

private theorem skipBytes_append :
    ∀ (xs rem : List UInt8), sfSkipBytes xs.length (xs ++ rem) = some rem
  | [], _ => rfl
  | _ :: xs, rem => by
    simp only [List.length_cons, List.cons_append, sfSkipBytes]
    exact skipBytes_append xs rem

private theorem skipBytes_pu64 (n : Nat) (rem : List UInt8) :
    sfSkipBytes 8 (sfPu64 n ++ rem) = some rem := by simp [sfPu64, sfPu32, sfSkipBytes]

private theorem skipStr_pstr (s : String) (hs : s.toUTF8.data.toList.length ≤ 65536)
    (rem : List UInt8) : sfSkipStr (sfPstr s ++ rem) = some rem := by
  unfold sfSkipStr sfPstr
  rw [List.append_assoc, dec_u32_pu32 _ (by omega)]
  simp only [show ¬ (s.toUTF8.data.toList.length > 65536) by omega, ↓reduceIte]
  exact skipBytes_append _ _

private theorem skipIdxListAux_flatMap (bound : Nat) :
    ∀ (xs : List Nat) (rem : List UInt8),
      ∀ r, sfSkipIdxListAux bound xs.length (xs.flatMap sfPu32 ++ rem) = some r → r = rem
  | [], _, _, h => by simp [sfSkipIdxListAux] at h; exact h.symm
  | x :: xs, rem, r, h => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfSkipIdxListAux] at h
    cases hu : univDecU32 (sfPu32 x ++ (xs.flatMap sfPu32 ++ rem)) with
    | none => rw [hu] at h; cases h
    | some p =>
      rw [hu] at h
      have hp2 : p.2 = xs.flatMap sfPu32 ++ rem := by
        simp only [sfPu32, List.cons_append, List.nil_append, univDecU32, Option.some.injEq] at hu
        exact (congrArg Prod.snd hu).symm
      dsimp only at h; rw [hp2] at h; split at h
      · exact skipIdxListAux_flatMap bound xs rem r h
      · cases h

private theorem skipIdxList_pidxList (bound : Nat) (xs : List Nat) (hxs : xs.length ≤ 256)
    (rem : List UInt8) :
    ∀ r, sfSkipIdxList bound (sfPidxList xs ++ rem) = some r → r = rem := by
  intro r h; unfold sfSkipIdxList sfPidxList at h
  rw [List.append_assoc, dec_u32_pu32 _ (by omega)] at h
  simp only [show ¬ (xs.length > 256) by omega, ↓reduceIte] at h
  exact skipIdxListAux_flatMap bound xs rem r h

private theorem skipBytes_flatMap_pu64 :
    ∀ (ls : List Nat) (rem : List UInt8),
      sfSkipBytes (ls.length * 8) (ls.flatMap sfPu64 ++ rem) = some rem
  | [], _ => rfl
  | w :: ls, rem => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, Nat.add_mul, Nat.one_mul]
    have hsplit : ∀ a b (xs : List UInt8),
        sfSkipBytes (b + a) xs = (sfSkipBytes a xs).bind (sfSkipBytes b) := by
      intro a; induction a with
      | zero => intro b xs; simp [sfSkipBytes]
      | succ k ih =>
        intro b xs; cases xs with
        | nil => simp [sfSkipBytes]
        | cons x tl => simp [sfSkipBytes]; exact ih b tl
    rw [hsplit 8 (ls.length * 8), skipBytes_pu64, Option.bind_some]
    exact skipBytes_flatMap_pu64 ls rem

private theorem sfNatLimbsAux_length_le :
    ∀ (fuel n : Nat), (sfNatLimbsAux fuel n).length ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, n => by
    unfold sfNatLimbsAux
    by_cases h0 : n == 0
    · simp [h0]
    · simp [h0]; have := sfNatLimbsAux_length_le fuel (n / 2 ^ 64); omega

public section

@[expose] def decNameOk : SfNameEnc → Bool
  | .str _ s => decide (s.toUTF8.data.toList.length ≤ 65536)
  | _ => true

@[expose] def decExprOk : KwExprEnc → Bool
  | .base (.const _ lvs) => decide (lvs.length ≤ 256)
  | .litStr s => decide (s.toUTF8.data.toList.length ≤ 500)
  | _ => true

end

private theorem skipNames_enc_some :
    ∀ (ns : List SfNameEnc) (cur : Nat) (rem : List UInt8),
      ns.all decNameOk = true →
      ∀ r, sfSkipNames ns.length cur (ns.flatMap sfEncName ++ rem) = some r → r = rem
  | [], _, _, _, _, h => by simp [sfSkipNames] at h; exact h.symm
  | x :: ns, cur, rem, hok, r, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have htl := skipNames_enc_some ns (cur + 1) rem hok.2
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfSkipNames] at h
    cases x with
    | anon =>
      simp only [sfEncName, dec_u8_pu8 0 (by decide), beq_self_eq_true, ↓reduceIte] at h
      exact htl r h
    | str pre s =>
      simp only [decNameOk, decide_eq_true_eq] at hok
      simp only [sfEncName, List.append_assoc, dec_u8_pu8 1 (by decide),
        show (1 == 0) = false by decide, show (1 == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte] at h
      cases hu : univDecU32 (sfPu32 pre ++ (sfPstr s ++ (ns.flatMap sfEncName ++ rem))) with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only at h
        have hp2 : p.2 = sfPstr s ++ (ns.flatMap sfEncName ++ rem) := by
          simp only [sfPu32, List.cons_append, List.nil_append, univDecU32, Option.some.injEq] at hu
          exact (congrArg Prod.snd hu).symm
        rw [hp2] at h; split at h
        · rw [skipStr_pstr s hok.1] at h; exact htl r h
        · cases h
    | num pre n =>
      simp only [sfEncName, List.append_assoc, dec_u8_pu8 2 (by decide),
        show (2 == 0) = false by decide, show (2 == 1) = false by decide,
        show (2 == 2) = true by decide, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : univDecU32 (sfPu32 pre ++ (sfPu64 n ++ (ns.flatMap sfEncName ++ rem))) with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only at h
        have hp2 : p.2 = sfPu64 n ++ (ns.flatMap sfEncName ++ rem) := by
          simp only [sfPu32, List.cons_append, List.nil_append, univDecU32, Option.some.injEq] at hu
          exact (congrArg Prod.snd hu).symm
        rw [hp2, skipBytes_pu64] at h; dsimp only at h; split at h
        · exact htl r h
        · cases h

private theorem skipLevels_enc_some (nn : Nat) :
    ∀ (ls : List SfLevelEnc) (ds : Array Nat) (rem : List UInt8),
      ∀ r, sfSkipLevels nn ls.length ds (ls.flatMap sfEncLevel ++ rem) = some r → r = rem
  | [], _, _, _, h => by simp [sfSkipLevels] at h; exact h.symm
  | x :: ls, ds, rem, r, h => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfSkipLevels] at h
    cases x with
    | zero =>
      simp only [sfEncLevel, dec_u8_pu8 0 (by decide), beq_self_eq_true, ↓reduceIte] at h
      exact skipLevels_enc_some nn ls (ds.push 0) rem r h
    | succ u =>
      simp only [sfEncLevel, List.append_assoc, dec_u8_pu8 1 (by decide),
        show (1 == 0) = false by decide, show (1 == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte] at h
      cases hu : univDecU32 (sfPu32 u ++ (ls.flatMap sfEncLevel ++ rem)) with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only at h
        have hp2 : p.2 = ls.flatMap sfEncLevel ++ rem := by
          simp only [sfPu32, List.cons_append, List.nil_append, univDecU32, Option.some.injEq] at hu
          exact (congrArg Prod.snd hu).symm
        rw [hp2] at h
        cases hdu : ds[p.1]? with
        | none => rw [hdu] at h; cases h
        | some du =>
          rw [hdu] at h; dsimp only at h; split at h
          · cases h
          · exact skipLevels_enc_some nn ls (ds.push (du + 1)) rem r h
    | param ni =>
      simp only [sfEncLevel, List.append_assoc, dec_u8_pu8 4 (by decide),
        show (4 == 0) = false by decide, show (4 == 1) = false by decide,
        show (4 == 2 || 4 == 3) = false by decide, show (4 == 4) = true by decide,
        Bool.false_eq_true, ↓reduceIte] at h
      cases hu : univDecU32 (sfPu32 ni ++ (ls.flatMap sfEncLevel ++ rem)) with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only at h
        have hp2 : p.2 = ls.flatMap sfEncLevel ++ rem := by
          simp only [sfPu32, List.cons_append, List.nil_append, univDecU32, Option.some.injEq] at hu
          exact (congrArg Prod.snd hu).symm
        rw [hp2] at h; split at h
        · exact skipLevels_enc_some nn ls (ds.push 0) rem r h
        · cases h

private theorem skipExprOneNo13_kwEnc_some (nn nl cur : Nat) (e : KwExprEnc) (rem : List UInt8)
    (hok : decExprOk e = true) :
    (∀ tag bs1, univDecU8 (kwEncExpr e ++ rem) = some (tag, bs1) → tag ≠ 13) ∧
    ∀ r, sfSkipExprOneNo13 nn nl cur (kwEncExpr e ++ rem) = some r → r = rem := by
  have hU32Snd : ∀ n (tl : List UInt8) {p}, univDecU32 (sfPu32 n ++ tl) = some p → p.2 = tl := by
    intro n tl p hu
    simp only [sfPu32, List.cons_append, List.nil_append, univDecU32, Option.some.injEq] at hu
    exact (congrArg Prod.snd hu).symm
  have hU64Snd : ∀ n (tl : List UInt8) {p}, univDecU64 (sfPu64 n ++ tl) = some p → p.2 = tl := by
    intro n tl p hu
    simp only [sfPu64, sfPu32, List.cons_append, List.nil_append, univDecU64,
      Option.some.injEq] at hu
    exact (congrArg Prod.snd hu).symm
  cases e with
  | litStr s =>
    simp only [decExprOk, decide_eq_true_eq] at hok
    simp only [kwEncExpr, List.append_assoc]
    refine ⟨fun tag _ hu => by rw [dec_u8_pu8 10 (by decide)] at hu; cases hu; decide,
      fun r h => ?_⟩
    unfold sfSkipExprOneNo13 at h
    simp only [dec_u8_pu8 10 (by decide), show (10 == 0) = false by decide,
      show (10 == 3) = false by decide, show (10 == 4) = false by decide,
      show (10 == 5) = false by decide, show (10 == 6 || 10 == 7) = false by decide,
      show (10 == 8) = false by decide, show (10 == 9) = false by decide,
      show (10 == 10) = true by decide, Bool.false_eq_true, ↓reduceIte] at h
    rw [skipStr_pstr s (by omega)] at h; cases h; rfl
  | base e0 =>
    cases e0 with
    | bvar i =>
      simp only [kwEncExpr, sfEncExpr, List.append_assoc]
      refine ⟨fun tag _ hu => by rw [dec_u8_pu8 0 (by decide)] at hu; cases hu; decide,
        fun r h => ?_⟩
      unfold sfSkipExprOneNo13 at h
      simp only [dec_u8_pu8 0 (by decide), beq_self_eq_true, ↓reduceIte] at h
      cases hu : univDecU64 (sfPu64 i ++ rem) with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only at h; split at h
        · cases h; exact hU64Snd i rem hu
        · cases h
    | sort li =>
      simp only [kwEncExpr, sfEncExpr, List.append_assoc]
      refine ⟨fun tag _ hu => by rw [dec_u8_pu8 3 (by decide)] at hu; cases hu; decide,
        fun r h => ?_⟩
      unfold sfSkipExprOneNo13 at h
      simp only [dec_u8_pu8 3 (by decide), show (3 == 0) = false by decide,
        show (3 == 3) = true by decide, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : univDecU32 (sfPu32 li ++ rem) with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only at h; split at h
        · cases h; exact hU32Snd li rem hu
        · cases h
    | const ni lvs =>
      simp only [decExprOk, decide_eq_true_eq] at hok
      simp only [kwEncExpr, sfEncExpr, List.append_assoc]
      refine ⟨fun tag _ hu => by rw [dec_u8_pu8 4 (by decide)] at hu; cases hu; decide,
        fun r h => ?_⟩
      unfold sfSkipExprOneNo13 at h
      simp only [dec_u8_pu8 4 (by decide), show (4 == 0) = false by decide,
        show (4 == 3) = false by decide, show (4 == 4) = true by decide,
        Bool.false_eq_true, ↓reduceIte] at h
      cases hu : univDecU32 (sfPu32 ni ++ (sfPidxList lvs ++ rem)) with
      | none => rw [hu] at h; cases h
      | some p =>
        rw [hu] at h; dsimp only at h; rw [hU32Snd ni _ hu] at h; split at h
        · exact skipIdxList_pidxList nl lvs hok rem r h
        · cases h
    | app fi ai =>
      simp only [kwEncExpr, sfEncExpr, List.append_assoc]
      refine ⟨fun tag _ hu => by rw [dec_u8_pu8 5 (by decide)] at hu; cases hu; decide,
        fun r h => ?_⟩
      unfold sfSkipExprOneNo13 at h
      simp only [dec_u8_pu8 5 (by decide), show (5 == 0) = false by decide,
        show (5 == 3) = false by decide, show (5 == 4) = false by decide,
        show (5 == 5) = true by decide, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : univDecU32 (sfPu32 fi ++ (sfPu32 ai ++ rem)) with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1] at h; dsimp only at h; rw [hU32Snd fi _ h1] at h
        cases h2 : univDecU32 (sfPu32 ai ++ rem) with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rw [h2] at h; dsimp only at h; rw [hU32Snd ai _ h2] at h; split at h
          · cases h; rfl
          · cases h
    | lam ni ti bi binfo =>
      simp only [kwEncExpr, sfEncExpr, List.append_assoc]
      refine ⟨fun tag _ hu => by rw [dec_u8_pu8 6 (by decide)] at hu; cases hu; decide,
        fun r h => ?_⟩
      unfold sfSkipExprOneNo13 at h
      simp only [dec_u8_pu8 6 (by decide), show (6 == 0) = false by decide,
        show (6 == 3) = false by decide, show (6 == 4) = false by decide,
        show (6 == 5) = false by decide, show (6 == 6 || 6 == 7) = true by decide,
        Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : univDecU32 (sfPu32 ni ++ (sfPu32 ti ++ (sfPu32 bi ++ (sfPu8 binfo ++ rem)))) with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1] at h; dsimp only at h; rw [hU32Snd ni _ h1] at h
        cases h2 : univDecU32 (sfPu32 ti ++ (sfPu32 bi ++ (sfPu8 binfo ++ rem))) with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rw [h2] at h; dsimp only at h; rw [hU32Snd ti _ h2] at h
          cases h3 : univDecU32 (sfPu32 bi ++ (sfPu8 binfo ++ rem)) with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rw [h3] at h; dsimp only at h; rw [hU32Snd bi _ h3] at h
            simp only [sfPu8, List.singleton_append, sfSkipBytes] at h
            split at h
            · cases h; rfl
            · cases h
    | forallE ni ti bi binfo =>
      simp only [kwEncExpr, sfEncExpr, List.append_assoc]
      refine ⟨fun tag _ hu => by rw [dec_u8_pu8 7 (by decide)] at hu; cases hu; decide,
        fun r h => ?_⟩
      unfold sfSkipExprOneNo13 at h
      simp only [dec_u8_pu8 7 (by decide), show (7 == 0) = false by decide,
        show (7 == 3) = false by decide, show (7 == 4) = false by decide,
        show (7 == 5) = false by decide, show (7 == 6 || 7 == 7) = true by decide,
        Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : univDecU32 (sfPu32 ni ++ (sfPu32 ti ++ (sfPu32 bi ++ (sfPu8 binfo ++ rem)))) with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1] at h; dsimp only at h; rw [hU32Snd ni _ h1] at h
        cases h2 : univDecU32 (sfPu32 ti ++ (sfPu32 bi ++ (sfPu8 binfo ++ rem))) with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rw [h2] at h; dsimp only at h; rw [hU32Snd ti _ h2] at h
          cases h3 : univDecU32 (sfPu32 bi ++ (sfPu8 binfo ++ rem)) with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rw [h3] at h; dsimp only at h; rw [hU32Snd bi _ h3] at h
            simp only [sfPu8, List.singleton_append, sfSkipBytes] at h
            split at h
            · cases h; rfl
            · cases h
    | litNat n =>
      simp only [kwEncExpr, sfEncExpr, List.append_assoc]
      refine ⟨fun tag _ hu => by rw [dec_u8_pu8 9 (by decide)] at hu; cases hu; decide,
        fun r h => ?_⟩
      unfold sfSkipExprOneNo13 at h
      simp only [dec_u8_pu8 9 (by decide), show (9 == 0) = false by decide,
        show (9 == 3) = false by decide, show (9 == 4) = false by decide,
        show (9 == 5) = false by decide, show (9 == 6 || 9 == 7) = false by decide,
        show (9 == 8) = false by decide, show (9 == 9) = true by decide,
        Bool.false_eq_true, ↓reduceIte] at h
      rw [skipBytes_pu64] at h; cases h; rfl
    | litNatBig n =>
      simp only [kwEncExpr, sfEncExpr, List.append_assoc]
      refine ⟨fun tag _ hu => by rw [dec_u8_pu8 12 (by decide)] at hu; cases hu; decide,
        fun r h => ?_⟩
      unfold sfSkipExprOneNo13 at h
      simp only [dec_u8_pu8 12 (by decide), show (12 == 0) = false by decide,
        show (12 == 3) = false by decide, show (12 == 4) = false by decide,
        show (12 == 5) = false by decide, show (12 == 6 || 12 == 7) = false by decide,
        show (12 == 8) = false by decide, show (12 == 9) = false by decide,
        show (12 == 10) = false by decide, show (12 == 11) = false by decide,
        show (12 == 12) = true by decide, Bool.false_eq_true, ↓reduceIte] at h
      have hlen : (sfNatLimbsAux 64 n).length ≤ 64 := sfNatLimbsAux_length_le 64 n
      rw [dec_u32_pu32 _ (by omega)] at h
      simp only [show ¬ ((sfNatLimbsAux 64 n).length > 4096) by omega, ↓reduceIte] at h
      rw [skipBytes_flatMap_pu64] at h; cases h; rfl

private theorem exprsNoTag13Aux_kwEnc (nn nl : Nat) :
    ∀ (es : List KwExprEnc) (cur : Nat) (rem : List UInt8),
      es.all decExprOk = true →
      sfExprsNoTag13Aux nn nl es.length cur (es.flatMap kwEncExpr ++ rem) = true
  | [], _, _, _ => rfl
  | e :: es, cur, rem, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfExprsNoTag13Aux]
    obtain ⟨hne13, hsome⟩ := skipExprOneNo13_kwEnc_some nn nl cur e
      (es.flatMap kwEncExpr ++ rem) hok.1
    cases hu : univDecU8 (kwEncExpr e ++ (es.flatMap kwEncExpr ++ rem)) with
    | none => rfl
    | some p =>
      dsimp only
      have hne : (p.1 == 13) = false := beq_false_of_ne (hne13 p.1 p.2 hu)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hsk : sfSkipExprOneNo13 nn nl cur (kwEncExpr e ++ (es.flatMap kwEncExpr ++ rem)) with
      | none => rfl
      | some bs1 =>
        rw [hsome bs1 hsk]
        exact exprsNoTag13Aux_kwEnc nn nl es (cur + 1) rem hok.2

private theorem dec_kwEncExpr_len_le (e : KwExprEnc) (hok : decExprOk e = true) :
    (kwEncExpr e).length ≤ 1033 := by
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hSum32 : ∀ xs : List Nat, (xs.flatMap sfPu32).length = xs.length * 4 := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih => simp [h32, ih]; omega
  have hSum64 : ∀ xs : List Nat, (xs.flatMap sfPu64).length = xs.length * 8 := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ tl ih => simp [h64, ih]; omega
  cases e with
  | litStr s =>
    simp only [decExprOk, decide_eq_true_eq] at hok
    simp only [kwEncExpr, sfPstr, List.length_append, h8, h32]; omega
  | base e0 =>
    cases e0 with
    | bvar _ => simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h64]; decide
    | sort _ => simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h32]; decide
    | const _ lvs =>
      simp only [decExprOk, decide_eq_true_eq] at hok
      simp only [kwEncExpr, sfEncExpr, sfPidxList, List.length_append, h8, h32, hSum32]; omega
    | app _ _ => simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h32]; decide
    | lam _ _ _ _ => simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h32]; decide
    | forallE _ _ _ _ => simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h32]; decide
    | litNat _ => simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h64]; decide
    | litNatBig n =>
      simp only [kwEncExpr, sfEncExpr, List.length_append, h8, h32, hSum64]
      have := sfNatLimbsAux_length_le 64 n; omega

private theorem dec_flatMap_kwEncExpr_len_le :
    ∀ (es : List KwExprEnc), es.all decExprOk = true →
      (es.flatMap kwEncExpr).length ≤ 1033 * es.length
  | [], _ => by simp
  | e :: es, hok => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := dec_kwEncExpr_len_le e hok.1
    have h2 := dec_flatMap_kwEncExpr_len_le es hok.2
    omega

private theorem dec_kwBaseExprs_all_ok (s : String) (p f w r1 r2 : Nat)
    (hs : s.utf8ByteSize ≤ 500) :
    (kwBaseExprs s p f w r1 r2).all decExprOk = true := by
  simp only [kwBaseExprs, List.all_cons, List.all_nil, decExprOk, List.length_cons,
    List.length_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  simp [hs]

public section

/-- Symbolic `sfLksfNoTag13` theorem for ANY `kwEncLksfStream` (NEVER reduces `litNatBig`!). -/
theorem sfLksfNoTag13_kwEnc (ns : List SfNameEnc) (ls : List SfLevelEnc)
    (es : List KwExprEnc) (ds : List SfDeclEnc)
    (hNs : ns.length ≤ 65536) (hLs : ls.length ≤ 65536)
    (hEs : es.length ≤ 65536) (hDs : ds.length ≤ 65536)
    (hNmOk : ns.all decNameOk = true) (hExOk : es.all decExprOk = true) :
    sfLksfNoTag13 (kwEncLksfStream ns ls es ds) = true := by
  unfold sfLksfNoTag13 kwEncLksfStream
  have hge20 : ¬ (sfPu32 lkSfMagic ++ sfPu32 ns.length ++ sfPu32 ls.length ++
      sfPu32 es.length ++ sfPu32 ds.length ++ ns.flatMap sfEncName ++ ls.flatMap sfEncLevel ++
      es.flatMap kwEncExpr ++ ds.flatMap sfEncDecl).length < 20 := by
    simp only [sfPu32, List.length_append, List.length_cons, List.length_nil]; omega
  rw [ite_eq_right hge20]
  simp only [List.append_assoc]
  rw [dec_u32_pu32 lkSfMagic (by decide)]; dsimp only
  simp only [show (lkSfMagic != univMagicLksf) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [dec_u32_pu32 ns.length (by omega)]; dsimp only
  rw [dec_u32_pu32 ls.length (by omega)]; dsimp only
  rw [dec_u32_pu32 es.length (by omega)]; dsimp only
  rw [dec_u32_pu32 ds.length (by omega)]; dsimp only
  have hBnd : (ns.length > 65536 || ls.length > 65536 || es.length > 65536 ||
      ds.length > 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, Nat.not_lt]
    exact ⟨⟨⟨hNs, hLs⟩, hEs⟩, hDs⟩
  simp only [hBnd, Bool.false_eq_true, ↓reduceIte]
  cases hsn : sfSkipNames ns.length 0
      (ns.flatMap sfEncName ++ (ls.flatMap sfEncLevel ++ (es.flatMap kwEncExpr ++
        ds.flatMap sfEncDecl))) with
  | none => rfl
  | some r1 =>
    dsimp only; rw [skipNames_enc_some ns 0 _ hNmOk r1 hsn]
    cases hsl : sfSkipLevels ns.length ls.length #[]
        (ls.flatMap sfEncLevel ++ (es.flatMap kwEncExpr ++ ds.flatMap sfEncDecl)) with
    | none => rfl
    | some r2 =>
      dsimp only; rw [skipLevels_enc_some ns.length ls #[] _ r2 hsl]
      exact exprsNoTag13Aux_kwEnc ns.length ls.length es 0 _ hExOk

/-- Symbolic `sfLkmvNoTag13` theorem for ANY `kwEncLkmvBlob` (NEVER reduces `litNatBig`!). -/
theorem sfLkmvNoTag13_kwEnc (ns : List SfNameEnc) (ls : List SfLevelEnc)
    (es : List KwExprEnc) (mv : SfModeVEnc)
    (hNs : ns.length ≤ 65536) (hLs : ls.length ≤ 65536) (hEs : es.length ≤ 65536)
    (hP1 : 1 ≤ mv.pins.length) (hP2 : mv.pins.length ≤ 256)
    (hLen : (kwEncLkmvBlob ns ls es mv).length < 2 ^ 64)
    (hNmOk : ns.all decNameOk = true) (hExOk : es.all decExprOk = true) :
    sfLkmvNoTag13 (kwEncLkmvBlob ns ls es mv) = true := by
  unfold sfLkmvNoTag13 kwEncLkmvBlob
  have hge32 : ¬ (kwEncLkmvBlob ns ls es mv).length < 32 := by
    unfold kwEncLkmvBlob
    simp only [sfPu64, sfPu32, List.length_append, List.length_cons, List.length_nil]; omega
  unfold kwEncLkmvBlob at hge32 hLen
  rw [ite_eq_right hge32]
  have hlt64 : (sfPu32 lkMvMagic ++ sfPu32 ns.length ++ sfPu32 ls.length ++ sfPu32 es.length ++
      sfPu32 mv.pins.length ++ sfPu32 0 ++ ns.flatMap sfEncName ++ ls.flatMap sfEncLevel ++
      es.flatMap kwEncExpr ++ sfPu32 mv.rslWpName ++ sfPu32 mv.evalWpName ++
      sfPu32 mv.resOkHead ++ sfPu32 mv.prodMkHead ++ sfPu32 mv.csWithinHead ++
      sfPu32 mv.csHead ++ mv.pins.flatMap sfEncPin).length + 8 < 2 ^ 64 := by
    simp only [sfPu64, sfPu32, List.length_append, List.length_cons, List.length_nil] at hLen ⊢
    omega
  rw [dec_u64_pu64 _ hlt64]; dsimp only
  split
  · rfl
  · rw [Nat.add_sub_cancel, List.take_length]
    simp only [List.append_assoc]
    rw [dec_u32_pu32 lkMvMagic (by decide)]; dsimp only
    simp only [show (lkMvMagic != univMagicLkmv) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [dec_u32_pu32 ns.length (by omega)]; dsimp only
    rw [dec_u32_pu32 ls.length (by omega)]; dsimp only
    rw [dec_u32_pu32 es.length (by omega)]; dsimp only
    rw [dec_u32_pu32 mv.pins.length (by omega)]; dsimp only
    rw [dec_u32_pu32 0 (by decide)]; dsimp only
    have hBnd : (ns.length > 65536 || ls.length > 65536 || es.length > 65536 ||
        mv.pins.length == 0 || mv.pins.length > 256) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, gt_iff_lt,
        Nat.not_lt]
      exact ⟨⟨⟨⟨hNs, hLs⟩, hEs⟩, by omega⟩, hP2⟩
    simp only [hBnd, Bool.false_eq_true, ↓reduceIte]
    cases hsn : sfSkipNames ns.length 0
        (ns.flatMap sfEncName ++ (ls.flatMap sfEncLevel ++ (es.flatMap kwEncExpr ++
          (sfPu32 mv.rslWpName ++ (sfPu32 mv.evalWpName ++ (sfPu32 mv.resOkHead ++
            (sfPu32 mv.prodMkHead ++ (sfPu32 mv.csWithinHead ++ (sfPu32 mv.csHead ++
              mv.pins.flatMap sfEncPin))))))))) with
    | none => rfl
    | some r1 =>
      dsimp only; rw [skipNames_enc_some ns 0 _ hNmOk r1 hsn]
      cases hsl : sfSkipLevels ns.length ls.length #[]
          (ls.flatMap sfEncLevel ++ (es.flatMap kwEncExpr ++
            (sfPu32 mv.rslWpName ++ (sfPu32 mv.evalWpName ++ (sfPu32 mv.resOkHead ++
              (sfPu32 mv.prodMkHead ++ (sfPu32 mv.csWithinHead ++ (sfPu32 mv.csHead ++
                mv.pins.flatMap sfEncPin)))))))) with
      | none => rfl
      | some r2 =>
        dsimp only; rw [skipLevels_enc_some ns.length ls #[] _ r2 hsl]
        exact exprsNoTag13Aux_kwEnc ns.length ls.length es 0 _ hExOk

theorem sfLkmvNoTag13_mv_kissat : sfLkmvNoTag13 mv_kissat = true := by
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hNames : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").flatMap sfEncName).length ≤
      1024 := by
    simp only [kwBaseNames, sfEncName, sfPstr, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hLvls : (kwBaseLevels.flatMap sfEncLevel).length ≤ 64 := by
    simp only [kwBaseLevels, sfEncLevel, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hPinsL : (mvKissatPins.flatMap sfEncPin).length ≤ 2048 := by
    simp only [mvKissatPins, sfEncPin, sfEncCval, sfPidxList, List.length_flatMap,
      List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      h8, h32, h64]; decide
  have hExOk := dec_kwBaseExprs_all_ok "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
    kissatWorkCap 20 20 (by decide)
  have hExprL := dec_flatMap_kwEncExpr_len_le _ hExOk
  have hExLen : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).length = 84 := by simp [kwBaseExprs]
  have hLen : mv_kissat.length < 2 ^ 64 := by
    unfold mv_kissat kwEncLkmvBlob; simp only [List.length_append, h64, h32]; omega
  unfold mv_kissat
  exact sfLkmvNoTag13_kwEnc _ _ _ _ (by decide) (by decide) (by omega) (by decide) (by decide)
    hLen (by decide) hExOk

theorem sfLksfNoTag13_bs_kissat : sfLksfNoTag13 bs_kissat = true := by
  have hExOk := dec_kwBaseExprs_all_ok "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
    kissatWorkCap 20 20 (by decide)
  have hExLen : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).length = 84 := by simp [kwBaseExprs]
  unfold bs_kissat mkNativeBinLksfStream
  exact sfLksfNoTag13_kwEnc _ _ _ _ (by decide) (by decide) (by omega) (by decide)
    (by decide) hExOk

theorem sfLksfNoTag13_bs_kissat_prelude : sfLksfNoTag13 bs_kissat_prelude = true := by
  have hExOk := dec_kwBaseExprs_all_ok "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
    kissatWorkCap 20 20 (by decide)
  have hExLen : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).length = 84 := by simp [kwBaseExprs]
  unfold bs_kissat_prelude
  exact sfLksfNoTag13_kwEnc _ _ _ _ (by decide) (by decide) (by omega) (by decide)
    (by decide) hExOk

theorem sfLksfNoTag13_bs_kissat_cic : sfLksfNoTag13 bs_kissat_cic = true :=
  sfLksfNoTag13_bs_kissat

theorem sfLksfNoTag13_bs_kissat_bad_hdr : sfLksfNoTag13 bs_kissat_bad_hdr = true := by
  unfold sfLksfNoTag13 bs_kissat_bad_hdr
  by_cases hlt : ([0xEF, 0xBE, 0xAD, 0xDE] ++ bs_kissat.drop 4).length < 20
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]; simp only [List.cons_append, univDecU32]
    rw [ite_eq_left (by decide)]

theorem lkSfV2SingleFileStd3NoMDataDom_bs_kissat :
    lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) (8 * 1024 * 1024) #[bs_kissat] = true := by
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  have hNames : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").flatMap sfEncName).length ≤
      1024 := by
    simp only [kwBaseNames, sfEncName, sfPstr, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hLvls : (kwBaseLevels.flatMap sfEncLevel).length ≤ 64 := by
    simp only [kwBaseLevels, sfEncLevel, List.length_flatMap, List.length_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
  have hDecls : ((kwBasePreludeDecls ++ [SfDeclEnc.thmDecl 16 [] 80 83]).flatMap sfEncDecl).length ≤
      2048 := by
    rw [List.flatMap_append, List.length_append]
    have hP : (kwBasePreludeDecls.flatMap sfEncDecl).length ≤ 1024 := by
      simp only [kwBasePreludeDecls, sfEncDecl, sfEncCval, sfPidxList, List.length_flatMap,
        List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        h8, h32, h64]; decide
    have hT : (([SfDeclEnc.thmDecl 16 [] 80 83]).flatMap sfEncDecl).length ≤ 64 := by
      simp only [sfEncDecl, sfEncCval, sfPidxList, List.length_flatMap, List.length_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
    omega
  have hExOk := dec_kwBaseExprs_all_ok "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
    kissatWorkCap 20 20 (by decide)
  have hExprL := dec_flatMap_kwEncExpr_len_le _ hExOk
  have hExLen : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 20).length = 84 := by simp [kwBaseExprs]
  have hLen : bs_kissat.length ≤ 100000 := by
    unfold bs_kissat mkNativeBinLksfStream kwEncLksfStream
    simp only [List.length_append, h32]; omega
  exact lkSfV2SingleFileStd3NoMDataDom_of_len (by decide)
    (Nat.le_trans (Nat.add_le_add_right hLen _) (by decide)) sfLksfNoTag13_bs_kissat

/-- Good object predicate for every heap object in a `.mdata`-free decoded heap:
no `.ctor` has tag `10#8` (`.mdata`), and every `.mpz` satisfies `LkHeapMpzWf` +
`limbs.length < lkMaxMpzLimbs`. -/
@[expose] def V2DecodedObjOk (o : LkHeapObj) : Prop :=
  (∀ os sc, o.pay = .ctor os sc → o.hdr.tag ≠ 10#8) ∧
  (∀ mpA mpS mpD limbs lcap, o.pay = .mpz mpA mpS mpD limbs lcap →
    mpD ≠ 0#64 ∧ mpS.toNat = limbs.length ∧ 0 < limbs.length ∧
    limbs[limbs.length - 1]! ≠ 0#64 ∧ limbs.length < lkMaxMpzLimbs)

end

#assert_std3 decNameOk
#assert_std3 decExprOk
#assert_std3 sfLksfNoTag13_kwEnc
#assert_std3 sfLkmvNoTag13_kwEnc
#assert_std3 sfLkmvNoTag13_mv_kissat
#assert_std3 sfLksfNoTag13_bs_kissat
#assert_std3 sfLksfNoTag13_bs_kissat_prelude
#assert_std3 sfLksfNoTag13_bs_kissat_cic
#assert_std3 sfLksfNoTag13_bs_kissat_bad_hdr
#assert_std3 lkSfV2SingleFileStd3NoMDataDom_bs_kissat
#assert_std3 V2DecodedObjOk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignDecode
