/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Master Universal `∀ bs : List UInt8` `lk_sf_decode_file` Soundness WP
(`SingleFile/UnivDecodeHelpersWp6`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) master universal binary decoder
verification for `SingleFile/Decode.lean`:

- **`lk_sf_decode_file_null_wp`:** fail-closed null-pointer guard (`rt`/`in_ptr` = `0#64` returns
  `13#32` without touching `rt->mh`).
- **`lk_sf_decode_file_univ_wp`:** FOR EVERY `bs : List UInt8` (`bs.length < 2^64`),
  `lk_sf_decode_file(rt, in_ptr, bs.length, out_decls, out_n)` either:
  1. returns `rc ≠ 0#32` (any short header, bad magic, table-size overflow, OOM on `st_raw` or
     any table/object, malformed tag/index, or trailing bytes) with `*out_decls = 0`, `*out_n = 0`,
     leaving `M.inv rt st' _` and `bytes in_ptr bs` intact, OR
  2. returns `rc = 0#32`, proving `univDecodeFilePure bs = some declsM`, `*out_decls = declsPtr`,
     `*out_n = declsM.length`, `optRawArray64 M st' declsPtr dPtrs tokD`, and
     **`∀ i < declsM.length, M.denDecl st' dPtrs[i] declsM[i]`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp5
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeHelpersWp6 leaked arch imports: {arch.toList}"

public section

/-! ## 1. `optRawArray64` & 80-Byte `LkSfCursor + LkSfDecTables` Spatial Helpers -/

theorem optRawArray64_nil (M : DecodeModel) (st : M.St) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : R m) : (optRawArray64 M st 0#64 [] none ⋆ R) m := by
  unfold optRawArray64; simp only [List.length_nil, ite_true]
  exact sep_mono (P := emp) (fun _ (h : emp _) => ⟨trivial, h⟩) (by rw [emp_sep]; exact hm)

theorem optRawArray64_to_array64 {M : DecodeModel} {st : M.St} {ptr : BitVec 64}
    {xs : List (BitVec 64)} {tok : Option M.RawTok} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (optRawArray64 M st ptr xs tok ⋆ R) m) :
    ∃ (P : Mem 64 → Prop),
      (array64 ptr xs ⋆ P ⋆ R) m ∧
      ∀ (st' : M.St) (xs' : List (BitVec 64)) (R2 : Mem 64 → Prop) (m' : Mem 64),
        xs'.length = xs.length →
        (∀ t, M.rawLive st ptr (xs.length * 8) t → M.rawLive st' ptr (xs.length * 8) t) →
        (array64 ptr xs' ⋆ P ⋆ R2) m' →
        (optRawArray64 M st' ptr xs' tok ⋆ R2) m' := by
  cases xs with
  | nil =>
    unfold optRawArray64 at hm; simp only [List.length_nil, ite_true] at hm
    have hptr : ptr = 0#64 := by
      rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨hp, _⟩, _⟩; exact hp
    have hR : R m := by
      have h1 : (emp ⋆ R) m := sep_mono (fun _ h => h.2) hm
      rwa [emp_sep] at h1
    refine ⟨emp, by simp only [array64, emp_sep]; exact hR,
      fun st' xs' R2 m' hlen _ hm' => ?_⟩
    cases xs' with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [array64, emp_sep] at hm'
      unfold optRawArray64; simp only [List.length_nil, ite_true]
      exact sep_mono (P := emp) (fun _ h => ⟨hptr, h⟩) (by rw [emp_sep]; exact hm')
  | cons y ys =>
    obtain ⟨t, htok, hptrNe, hlive, hmArr⟩ := optRawArray64_unpack_pos (by simp) hm
    subst htok
    refine ⟨M.rawSlack ptr ((y :: ys).length * 8) t, hmArr,
      fun st' xs' R2 m' hlen hraw hm' => ?_⟩
    have hpos' : 0 < xs'.length := by simp [hlen]
    have hlive' : M.rawLive st' ptr (xs'.length * 8) t := by rw [hlen]; exact hraw t hlive
    rw [← hlen] at hm'
    exact optRawArray64_pack_pos hpos' hptrNe hlive' hm'

theorem rawLive_of_free_opt {M : DecodeModel} {st st' : M.St} {rest : Bag}
    {arr q : BitVec 64} {sz : Nat} {tk : M.RawTok}
    (hp : M.PreservesRootsExcept st st' rest arr) (hz : arr = 0#64 → st' = st)
    (hne : arr ≠ 0#64 → q ≠ arr) (hl : M.rawLive st q sz tk) :
    M.rawLive st' q sz tk := by
  by_cases ha : arr = 0#64
  · rw [hz ha]; exact hl
  · exact hp.2 q sz tk (hne ha) hl

theorem optRawArray64_preserve_free_opt {M : DecodeModel} {st st' : M.St} {rest : Bag}
    {arr ptr : BitVec 64} {xs : List (BitVec 64)} {tok : Option M.RawTok}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp : M.PreservesRootsExcept st st' rest arr) (hz : arr = 0#64 → st' = st)
    (hne : ptr ≠ 0#64 → arr ≠ 0#64 → ptr ≠ arr)
    (hm : (optRawArray64 M st ptr xs tok ⋆ R) m) :
    (optRawArray64 M st' ptr xs tok ⋆ R) m := by
  refine sep_mono (fun m1 h1 => ?_) hm
  unfold optRawArray64 at h1 ⊢
  by_cases h0 : xs.length = 0
  · rw [ite_eq_left h0] at h1 ⊢; exact h1
  · rw [ite_eq_right h0] at h1 ⊢
    cases tok with
    | none => exact h1
    | some t => exact ⟨h1.1, rawLive_of_free_opt hp hz (hne h1.1) h1.2.1, h1.2.2⟩

theorem region80_to_cursor_tables {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 80 ⋆ R) m) :
    ∃ (c0 c1 c2 : BitVec 64) (c3 c4 : BitVec 32) (t0 t1 t2 t3 t4 t5 : BitVec 64),
      (sfCursorMem p c0 c1 c2 c3 c4 ⋆ lkSfDecTablesMem (p + 32#64) t0 t1 t2 t3 t4 t5 ⋆ R) m := by
  have h1 := region_merge_eq (a := p) (n1 := 24) (n2 := 56) (n := 80) (by decide) (by decide)
  have h2 := region_merge_eq (a := p + 24#64) (n1 := 4) (n2 := 52) (n := 56) (by decide) (by decide)
  have h3 := region_merge_eq (a := p + 28#64) (n1 := 4) (n2 := 48) (n := 52) (by decide) (by decide)
  have ha1 : p + 24#64 + 4#64 = p + 28#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + 28#64 + 4#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [← h1, ← h2, ha1, ← h3, ha2] at hm
  obtain ⟨cs, hcLen, hmC⟩ := univ_region_to_array64 (base := p) (n := 3) (by decide)
    (R := region (p + 24#64) 4 ⋆ region (p + 28#64) 4 ⋆ region (p + 32#64) 48 ⋆ R)
    (m := m) (by framecalc using hm)
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩ <;> try (simp at hcLen)
  obtain ⟨c3, hmC3⟩ := sep_ex_l.mp (sep_mono (P := region (p + 24#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h)
    (show (region (p + 24#64) 4 ⋆ (array64 p [c0, c1, c2] ⋆ region (p + 28#64) 4 ⋆
      region (p + 32#64) 48 ⋆ R)) m by framecalc using hmC))
  obtain ⟨c4, hmC4⟩ := sep_ex_l.mp (sep_mono (P := region (p + 28#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h)
    (show (region (p + 28#64) 4 ⋆ (cell (t := i32) (p + 24#64) c3 ⋆ array64 p [c0, c1, c2] ⋆
      region (p + 32#64) 48 ⋆ R)) m by framecalc using hmC3))
  obtain ⟨ts, htLen, hmT⟩ := univ_region_to_array64 (base := p + 32#64) (n := 6) (by decide)
    (R := cell (t := i32) (p + 28#64) c4 ⋆ cell (t := i32) (p + 24#64) c3 ⋆
      array64 p [c0, c1, c2] ⋆ R) (m := m) (by framecalc using hmC4)
  rcases ts with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at htLen)
  refine ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5, ?_⟩
  unfold sfCursorMem lkSfDecTablesMem
  simp only [array64, BitVec.add_assoc, sep_emp] at hmT ⊢; framecalc using hmT

private theorem cell32_to_region4 {a : BitVec 64} {v : BitVec 32} {m : Mem 64}
    (h : cell (t := i32) a v m) : region a 4 m :=
  ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 v.toInt, h.symm⟩

theorem cursor_tables_to_region80 {p c0 c1 c2 : BitVec 64} {c3 c4 : BitVec 32}
    {t0 t1 t2 t3 t4 t5 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (sfCursorMem p c0 c1 c2 c3 c4 ⋆ lkSfDecTablesMem (p + 32#64) t0 t1 t2 t3 t4 t5 ⋆ R) m) :
    (region p 80 ⋆ R) m := by
  unfold sfCursorMem lkSfDecTablesMem at hm
  have hArr1 : (array64 p [c0, c1, c2] ⋆
      (cell (t := i32) (p + 24#64) c3 ⋆ cell (t := i32) (p + 28#64) c4 ⋆
       array64 (p + 32#64) [t0, t1, t2, t3, t4, t5] ⋆ R)) m := by
    simp only [array64, BitVec.add_assoc, sep_emp]; framecalc using hm
  have hR1 := univ_array64_to_region (base := p) (xs := [c0, c1, c2]) (by simp) hArr1
  have hR2 := univ_array64_to_region (base := p + 32#64) (xs := [t0, t1, t2, t3, t4, t5])
    (by simp) (m := m) (R := region p 24 ⋆ cell (t := i32) (p + 24#64) c3 ⋆
      cell (t := i32) (p + 28#64) c4 ⋆ R) (by framecalc using hR1)
  have hR3 : (region (p + 24#64) 4 ⋆ (region p 24 ⋆ cell (t := i32) (p + 28#64) c4 ⋆
      region (p + 32#64) 48 ⋆ R)) m :=
    sep_mono (P := cell (t := i32) (p + 24#64) c3) (fun _ h => cell32_to_region4 h)
      (by framecalc using hR2)
  have hR4 : (region (p + 28#64) 4 ⋆ (region p 24 ⋆ region (p + 24#64) 4 ⋆
      region (p + 32#64) 48 ⋆ R)) m :=
    sep_mono (P := cell (t := i32) (p + 28#64) c4) (fun _ h => cell32_to_region4 h)
      (by framecalc using hR3)
  have h1 := region_merge_eq (a := p) (n1 := 24) (n2 := 56) (n := 80) (by decide) (by decide)
  have h2 := region_merge_eq (a := p + 24#64) (n1 := 4) (n2 := 52) (n := 56) (by decide) (by decide)
  have h3 := region_merge_eq (a := p + 28#64) (n1 := 4) (n2 := 48) (n := 52) (by decide) (by decide)
  have ha1 : p + 24#64 + 4#64 = p + 28#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : p + 28#64 + 4#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [← h1, ← h2, ha1, ← h3, ha2]; framecalc using hR4

private theorem univDecDeclsAux_concat (names : Array LkName) (exprs : Array LkExpr) :
    ∀ (k1 k2 : Nat) (bs0 bs1 bs2 : List UInt8) (d1 d2 : List LkDecl),
      univDecDeclsAux names exprs k1 bs0 = some (d1, bs1) →
      univDecDeclsAux names exprs k2 bs1 = some (d2, bs2) →
      univDecDeclsAux names exprs (k1 + k2) bs0 = some (d1 ++ d2, bs2)
  | 0, k2, bs0, bs1, bs2, d1, d2, h1, h2 => by
    simp only [univDecDeclsAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | k1 + 1, k2, bs0, bs1, bs2, d1, d2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    dsimp only [univDecDeclsAux, bind, Option.bind] at h1 ⊢
    cases hd : univDecDeclOne names exprs bs0 with
    | none => rw [hd] at h1; cases h1
    | some p1 =>
      rw [hd] at h1; dsimp only at h1 ⊢
      cases hr : univDecDeclsAux names exprs k1 p1.2 with
      | none => rw [hr] at h1; cases h1
      | some p2 =>
        rw [hr] at h1; dsimp only at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [univDecDeclsAux_concat names exprs k1 k2 p1.2 p2.2 bs2 p2.1 d2 hr h2]; rfl

/-! ## 2. Master `∀ bs : List UInt8` `lk_sf_decode_file` Spec & Null-Pointer Guard WP -/

@[expose] def univDecodeFileSpec (M : DecodeModel) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, inPtr, inLen, outDecls, outN, ()) m Q _ =>
    rt ≠ 0#64 ∧ inPtr ≠ 0#64 ∧ outDecls ≠ 0#64 ∧ outN ≠ 0#64 ∧
    ∃ (bs : List UInt8) (st : M.St) (roots : Bag) (oldD oldN : BitVec 64) (R : Mem 64 → Prop),
      bs.length < 2 ^ 64 ∧ inLen = BitVec.ofNat 64 bs.length ∧
      (M.inv rt st roots ⋆ bytes inPtr bs ⋆ cell64 outDecls oldD ⋆ cell64 outN oldN ⋆ R) m ∧
      (∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        rc ≠ 0#32 → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆ bytes inPtr bs ⋆
          cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' →
        Q (rc, ()) m') ∧
      (∀ (st' : M.St) (extra : Bag) (declsPtr : BitVec 64) (dPtrs : List (BitVec 64))
        (tokD : Option M.RawTok) (declsM : List LkDecl) (m' : Mem 64),
        M.PreservesRoots st st' roots →
        univDecodeFilePure bs = some declsM →
        (hdLen : dPtrs.length = declsM.length) → declsM.length ≤ 65536 →
        (∀ (i : Nat) (hi : i < declsM.length),
          M.denDecl st' (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi)) →
        (M.inv rt st' (bagAdd extra (bagAdd (bagOfNzList dPtrs) roots)) ⋆
          optRawArray64 M st' declsPtr dPtrs tokD ⋆ bytes inPtr bs ⋆
          cell64 outDecls declsPtr ⋆ cell64 outN (BitVec.ofNat 64 declsM.length) ⋆ R) m' →
        Q (0#32, ()) m')

theorem univDecodeFileSpec_mono (M : DecodeModel) : SfSpecMono (univDecodeFileSpec M) := by
  rintro ⟨rt, ip, il, od, on, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨h1, h2, h3, h4, bs, st, roots, oldD, oldN, R, hf, hl, hm, herr, hok⟩ imp
  exact ⟨h1, h2, h3, h4, bs, st, roots, oldD, oldN, R, hf, hl, hm,
    fun rc st' ex m' a b c => imp _ _ (herr rc st' ex m' a b c),
    fun st' ex dp dptrs tokD dm m' a b c d e f =>
      imp _ _ (hok st' ex dp dptrs tokD dm m' a b c d e f)⟩

theorem lk_sf_decode_file_null_wp (Γ : Env) :
    ∀ (rt inPtr inLen outD outN oldD oldN : BitVec 64) (R : Mem 64 → Prop) m Q X,
      outD ≠ 0#64 → outN ≠ 0#64 → (rt = 0#64 ∨ inPtr = 0#64) →
      (cell64 outD oldD ⋆ cell64 outN oldN ⋆ R) m →
      (∀ m', (cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' → Q (13#32, ()) m') →
      Func.wp Γ lk_sf_decode_file.body (rt, inPtr, inLen, outD, outN, ()) m Q X := by
  dsimp [lk_sf_decode_file]
  intro rt inPtr inLen outD outN oldD oldN R m Q X hoD hoN hnull hm hk
  unfold Func.wp lk_sf_decode_file_body
  rcases hnull with rfl | rfl
  · sym => fsteps; ftactic => framecalc
  · by_cases hrt : rt = 0#64
    · subst hrt; sym => fsteps; ftactic => framecalc
    · sym => fsteps; ftactic => framecalc

end

/-! ## 3. Compact State & Cleanup Helpers for `lk_sf_decode_file_univ_wp` -/

private theorem univDecodeFilePure_of_parts {bs : List UInt8}
    {nNames nLevels nExprs nDecls pos5 pos6 pos7 pos8 pos9 : Nat}
    {names : Array LkName} {levels : Array LkLevel} {exprs : Array LkExpr} {decls : List LkDecl}
    (hlenGe : 20 ≤ bs.length)
    (hm : univDecU32 (bs.drop 0) = some (univMagicLksf, bs.drop 4))
    (hnn : univDecU32 (bs.drop 4) = some (nNames, bs.drop 8))
    (hnl : univDecU32 (bs.drop 8) = some (nLevels, bs.drop 12))
    (hne : univDecU32 (bs.drop 12) = some (nExprs, bs.drop 16))
    (hnd : univDecU32 (bs.drop 16) = some (nDecls, bs.drop pos5))
    (hbn : nNames ≤ 65536) (hbl : nLevels ≤ 65536) (hbe : nExprs ≤ 65536) (hbd : nDecls ≤ 65536)
    (hdN : univDecNamesAux nNames #[] (bs.drop pos5) = some (names, bs.drop pos6))
    (hdL : univDecLevelsAux names nLevels #[] (bs.drop pos6) = some (levels, bs.drop pos7))
    (hdE : univDecExprsAux names levels nExprs #[] (bs.drop pos7) = some (exprs, bs.drop pos8))
    (hdD : univDecDeclsAux names exprs nDecls (bs.drop pos8) = some (decls, bs.drop pos9))
    (hEnd : pos9 = bs.length) :
    univDecodeFilePure bs = some decls := by
  dsimp only [univDecodeFilePure, bind, Option.bind]
  rw [ite_eq_right (by omega : ¬ bs.length < 20)]
  rw [List.drop_zero] at hm; rw [hm]; dsimp only
  rw [hnn]; dsimp only; rw [hnl]; dsimp only; rw [hne]; dsimp only; rw [hnd]; dsimp only
  have hok : (univMagicLksf != univMagicLksf || nNames > 65536 || nLevels > 65536 ||
      nExprs > 65536 || nDecls > 65536) = false := by
    simp; omega
  rw [ite_eq_right (by rw [hok]; decide)]
  rw [hdN]; dsimp only; rw [hdL]; dsimp only; rw [hdE]; dsimp only; rw [hdD]; dsimp only
  subst hEnd; rw [List.drop_eq_nil_of_le (Nat.le_refl _)]; rfl

/-- Compact spatial state with all 4 decoded arrays unpacked (`array64` + slack predicates). -/
private def decFileArrMem (M : DecodeModel)
    (rt inPtr outD outN stRaw np nn lp nl ep ne dp : BitVec 64)
    (bs : List UInt8) (tokSt : M.RawTok) (PN PL PE PD R : Mem 64 → Prop)
    (st : M.St) (roots : Bag) (pos : Nat) (err : BitVec 32)
    (nps lps eps dps : List (BitVec 64)) : Mem 64 → Prop :=
  M.inv rt st roots ⋆
  sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err 0#32 ⋆
  bytes inPtr bs ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
  M.rawSlack stRaw 80 tokSt ⋆ array64 np nps ⋆ PN ⋆ array64 lp lps ⋆ PL ⋆
  array64 ep eps ⋆ PE ⋆ array64 dp dps ⋆ PD ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R

/-- Compact spatial state with 3 tables (`names`, `levels`, `exprs`) in `optRawArray64` form
(used for OOM rollbacks during table allocation and final cleanup!). -/
private theorem decode_file_free3_and_st_cps {M : DecodeModel}
    {rt inPtr stRaw np nn lp nl ep ne : BitVec 64} {bs : List UInt8}
    {pos : Nat} {err : BitVec 32} {st0 stF : M.St} {roots exF : Bag}
    {tokSt : M.RawTok} {tokN tokL tokE : Option M.RawTok}
    {nps lps eps : List (BitVec 64)} {R : Mem 64 → Prop} {mF : Mem 64} {K : Post []}
    (hrt : rt ≠ 0#64) (hbn : nn.toNat ≤ 65536) (hbl : nl.toNat ≤ 65536) (hbe : ne.toNat ≤ 65536)
    (hnL : nps.length = nn.toNat) (hlL : lps.length = nl.toNat) (heL : eps.length = ne.toNat)
    (hpF : M.PreservesRoots st0 stF roots) (hliveStF : M.rawLive stF stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ stRaw)
    (hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ np)
    (hneL : lp ≠ 0#64 → ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ lp)
    (hneE : ep ≠ 0#64 → ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ ep)
    (hneStN : np ≠ 0#64 → stRaw ≠ np) (hneStL : lp ≠ 0#64 → stRaw ≠ lp)
    (hneStE : ep ≠ 0#64 → stRaw ≠ ep) (hneNL : np ≠ 0#64 → lp ≠ 0#64 → np ≠ lp)
    (hneNE : np ≠ 0#64 → ep ≠ 0#64 → np ≠ ep) (hneLE : lp ≠ 0#64 → ep ≠ 0#64 → lp ≠ ep)
    (hmF : (M.inv rt stF (bagAdd exF (bagAdd (bagOfNzList eps)
        (bagAdd (bagOfNzList lps) (bagAdd (bagOfNzList nps) roots)))) ⋆
      sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
      optRawArray64 M stF np nps tokN ⋆ optRawArray64 M stF lp lps tokL ⋆
      optRawArray64 M stF ep eps tokE ⋆ R) mF)
    (hK : ∀ (st4 : M.St) (ex4 : Bag) (m4 : Mem 64),
      M.PreservesRoots st0 st4 roots →
      (∀ q v, 0 < exF q → M.den stF q v → M.den st4 q v) →
      (∀ q sz tk, (np ≠ 0#64 → q ≠ np) → (lp ≠ 0#64 → q ≠ lp) → (ep ≠ 0#64 → q ≠ ep) →
        q ≠ stRaw → M.rawLive stF q sz tk → M.rawLive st4 q sz tk) →
      (M.inv rt st4 (bagAdd ex4 (bagAdd exF roots)) ⋆ R) m4 → K () m4) :
    sfCps (univFreeObjArraySpec M) (rt, ep, ne, ()) (fun () m1 =>
      (∃ Rl, (cell64 (stRaw + 48#64) lp ⋆ Rl) m1) ∧
    sfCps (univFreeObjArraySpec M) (rt, lp, nl, ()) (fun () m2 =>
      (∃ Rn, (cell64 (stRaw + 32#64) np ⋆ Rn) m2) ∧
    sfCps (univFreeObjArraySpec M) (rt, np, nn, ()) (fun () m3 =>
    sfCps (mheapFreeObjSpec M) (rt, stRaw, ()) K m3) m2) m1) mF := by
  have hbag1 : bagAdd exF (bagAdd (bagOfNzList eps) (bagAdd (bagOfNzList lps)
      (bagAdd (bagOfNzList nps) roots))) =
      bagAdd (bagOfNzList eps) (bagAdd exF (bagAdd (bagOfNzList lps)
        (bagAdd (bagOfNzList nps) roots))) := by funext q; dsimp only [bagAdd]; omega
  rw [hbag1] at hmF
  refine ⟨hrt, by omega, stF, eps, tokE, _, _, heL, by framecalc using hmF,
    fun st1 ex1 m1 hp1 hz1 hm1 => ?_⟩
  have hbag2 : bagAdd ex1 (bagAdd exF (bagAdd (bagOfNzList lps) (bagAdd (bagOfNzList nps) roots))) =
      bagAdd (bagOfNzList lps) (bagAdd (bagAdd ex1 exF) (bagAdd (bagOfNzList nps) roots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbag2] at hm1
  have hm1a := optRawArray64_preserve_free_opt hp1 hz1 hneLE (m := m1)
    (R := M.inv rt st1 _ ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length)
      (BitVec.ofNat 64 pos) err 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stF np nps tokN ⋆ R) (by framecalc using hm1)
  have hm1b := optRawArray64_preserve_free_opt hp1 hz1 hneNE (m := m1)
    (R := M.inv rt st1 _ ⋆ optRawArray64 M st1 lp lps tokL ⋆ sfCursorMem stRaw inPtr
      (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆ R)
    (by framecalc using hm1a)
  refine ⟨⟨_, by unfold lkSfDecTablesMem at hm1b; framecalc using hm1b⟩,
    hrt, by omega, st1, lps, tokL, _, _, hlL, by framecalc using hm1b,
    fun st2 ex2 m2 hp2 hz2 hm2 => ?_⟩
  have hbag3 : bagAdd ex2 (bagAdd (bagAdd ex1 exF) (bagAdd (bagOfNzList nps) roots)) =
      bagAdd (bagOfNzList nps) (bagAdd (bagAdd ex2 (bagAdd ex1 exF)) roots) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbag3] at hm2
  have hm2a := optRawArray64_preserve_free_opt hp2 hz2 hneNL (m := m2)
    (R := M.inv rt st2 _ ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length)
      (BitVec.ofNat 64 pos) err 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ R) (by framecalc using hm2)
  refine ⟨⟨_, by unfold lkSfDecTablesMem at hm2a; framecalc using hm2a⟩,
    hrt, by omega, st2, nps, tokN, _, _, hnL, by framecalc using hm2a,
    fun st3 ex3 m3 hp3 hz3 hm3 => ?_⟩
  have hliveSt3 : M.rawLive st3 stRaw 80 tokSt :=
    rawLive_of_free_opt hp3 hz3 hneStN
      (rawLive_of_free_opt hp2 hz2 hneStL (rawLive_of_free_opt hp1 hz1 hneStE hliveStF))
  have hreg80 := cursor_tables_to_region80 (p := stRaw) (m := m3)
    (R := M.inv rt st3 (bagAdd ex3 (bagAdd (bagAdd ex2 (bagAdd ex1 exF)) roots)) ⋆
      M.rawSlack stRaw 80 tokSt ⋆ R) (by framecalc using hm3)
  refine ⟨st3, _, 80, tokSt, R, hliveSt3, by framecalc using hreg80, fun st4 m4 hp4 hm4 => ?_⟩
  have hbag4 : bagAdd ex3 (bagAdd (bagAdd ex2 (bagAdd ex1 exF)) roots) =
      bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd exF roots) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbag4] at hm4
  refine hK st4 (bagAdd ex3 (bagAdd ex2 ex1)) m4
    ⟨fun q v hq hd =>
      hp4.1 q v (bagAdd_pos_right (bagAdd_pos_right hq))
        (hp3.1 q v (bagAdd_pos_right hq)
          (hp2.1 q v (bagAdd_pos_right (bagAdd_pos_right hq))
            (hp1.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
              (hpF.1 q v hq hd)))),
     fun q sz tk hl =>
      hp4.2 q sz tk (hneSt q sz tk hl)
        (rawLive_of_free_opt hp3 hz3 (fun h => hneN h q sz tk hl)
          (rawLive_of_free_opt hp2 hz2 (fun h => hneL h q sz tk hl)
            (rawLive_of_free_opt hp1 hz1 (fun h => hneE h q sz tk hl) (hpF.2 q sz tk hl))))⟩
    (fun q v hq hd =>
      hp4.1 q v (bagAdd_pos_right (bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right hq))))
        (hp3.1 q v (bagAdd_pos_left (bagAdd_pos_right (bagAdd_pos_right hq)))
          (hp2.1 q v (bagAdd_pos_left (bagAdd_pos_right hq))
            (hp1.1 q v (bagAdd_pos_left hq) hd))))
    (fun q sz tk hqn hql hqe hqst hl =>
      hp4.2 q sz tk hqst
        (rawLive_of_free_opt hp3 hz3 hqn
          (rawLive_of_free_opt hp2 hz2 hql (rawLive_of_free_opt hp1 hz1 hqe hl)))) hm4

/-- Helper for freeing 0, 1, 2, or 3 zero-filled tables + `stRaw` on OOM during allocation. -/
private theorem decode_file_oom_free_st_cps {M : DecodeModel}
    {rt inPtr outD outN stRaw np nn lp nl ep ne : BitVec 64} {bs : List UInt8} {pos : Nat}
    {st0 stF : M.St} {roots : Bag} {tokSt : M.RawTok} {R : Mem 64 → Prop} {mF : Mem 64}
    {Q : Post [i32]} (hpF : M.PreservesRoots st0 stF roots)
    (hliveStF : M.rawLive stF stRaw 80 tokSt) (hneSt : ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ stRaw)
    (hmF : (M.inv rt stF roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length)
        (BitVec.ofNat 64 pos) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) mF)
    (herr : ∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → M.PreservesRoots st0 st' roots →
      (M.inv rt st' (bagAdd extra roots) ⋆ bytes inPtr bs ⋆
        cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' → Q (rc, ()) m') :
    sfCps (mheapFreeObjSpec M) (rt, stRaw, ()) (fun () m' => Q (15#32, ()) m') mF := by
  have hreg := cursor_tables_to_region80 (p := stRaw) (m := mF)
    (R := M.inv rt stF roots ⋆ M.rawSlack stRaw 80 tokSt ⋆ bytes inPtr bs ⋆
      cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) (by framecalc using hmF)
  refine ⟨stF, roots, 80, tokSt, bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R,
    hliveStF, by framecalc using hreg, fun st' m' hp' hm' => ?_⟩
  exact herr 15#32 st' bagEmpty m' (by decide)
    ⟨fun q v hq hd => hp'.1 q v hq (hpF.1 q v hq hd),
     fun q sz tk hl => hp'.2 q sz tk (hneSt q sz tk hl) (hpF.2 q sz tk hl)⟩
    (by rw [bagAdd_empty_left]; framecalc using hm')

private def decFileDeclLoopInv (M : DecodeModel) (rt inPtr outD outN stRaw np nn lp nl ep ne dp nd :
    BitVec 64) (bs : List UInt8) (pos8 : Nat) (tokSt : M.RawTok) (PN PL PE PD R : Mem 64 → Prop)
    (stD : M.St) (roots : Bag) (nps6 lps7 eps8 : List (BitVec 64))
    (nvs : Array LkName) (evs : Array LkExpr) (di : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (stD' : M.St) (posD : Nat) (dpsD : List (BitVec 64)) (dvsD : Array LkDecl),
    di.toNat ≤ nd.toNat ∧ posD ≤ bs.length ∧ dpsD.length = nd.toNat ∧ dvsD.size = di.toNat ∧
    M.PreservesRoots stD stD' roots ∧ TableDen M stD' nps6 nvs LkDecVal.name ∧
    TableDen M stD' eps8 evs LkDecVal.expr ∧ TableDen M stD' dpsD dvsD LkDecVal.decl ∧
    univDecDeclsAux nvs evs di.toNat (bs.drop pos8) = some (dvsD.toList, bs.drop posD) ∧
    decFileArrMem M rt inPtr outD outN stRaw np nn lp nl ep ne dp bs tokSt PN PL PE PD R stD'
      (bagAdd (bagOfNzList dpsD) (bagAdd (bagOfNzList eps8) (bagAdd (bagOfNzList lps7)
        (bagAdd (bagOfNzList nps6) roots)))) posD 0#32 nps6 lps7 eps8 dpsD ml

private theorem decFileDeclLoopInv_step {M : DecodeModel}
    {rt inPtr outD outN stRaw np nn lp nl ep ne dp nd di d : BitVec 64}
    {bs : List UInt8} {pos8 posD posD1 : Nat} {tokSt : M.RawTok} {PN PL PE PD R : Mem 64 → Prop}
    {stD stD' stD1 : M.St} {roots : Bag} {nps6 lps7 eps8 dpsD : List (BitVec 64)}
    {nvs : Array LkName} {evs : Array LkExpr} {dvsD : Array LkDecl} {dM : LkDecl} {mD2 : Mem 64}
    (hdilt : di.toNat < nd.toNat) (hlenD' : dpsD.length = nd.toNat) (hszD' : dvsD.size = di.toNat)
    (hpD' : M.PreservesRoots stD stD' roots)
    (htdND : TableDen M stD' nps6 nvs LkDecVal.name)
    (htdED : TableDen M stD' eps8 evs LkDecVal.expr)
    (htdDD : TableDen M stD' dpsD dvsD LkDecVal.decl)
    (hdecD : univDecDeclsAux nvs evs di.toNat (bs.drop pos8) = some (dvsD.toList, bs.drop posD))
    (hd0 : d ≠ 0#64) (hposD1 : posD1 ≤ bs.length)
    (hpD1 : M.PreservesRoots stD' stD1 (bagAdd (bagOfNzList dpsD) (bagAdd (bagOfNzList eps8)
      (bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6) roots)))))
    (hdenD : M.denDecl stD1 d dM)
    (hdDec : univDecDeclOne nvs evs (bs.drop posD) = some (dM, bs.drop posD1))
    (hsetD : (array64 dp (dpsD.set di.toNat d) ⋆
      (M.inv rt stD1 (bagAdd (bagSingle d) (bagAdd (bagOfNzList dpsD) (bagAdd (bagOfNzList eps8)
          (bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6) roots))))) ⋆
        sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posD1) 0#32 0#32 ⋆
        bytes inPtr bs ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
        M.rawSlack stRaw 80 tokSt ⋆ array64 np nps6 ⋆ PN ⋆ array64 lp lps7 ⋆ PL ⋆
        array64 ep eps8 ⋆ PE ⋆ PD ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R)) mD2) :
    decFileDeclLoopInv M rt inPtr outD outN stRaw np nn lp nl ep ne dp nd bs pos8 tokSt
      PN PL PE PD R
      stD roots nps6 lps7 eps8 nvs evs (di + 1#64) mD2 := by
  have hdi1 : (di + 1#64).toNat = di.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hdiLt : di.toNat < dpsD.length := by omega
  have hbagEq := bagOfNzList_set_zero hdiLt (htdDD.2.2 di.toNat hdiLt (by omega)) hd0
  have hdec1 : univDecDeclsAux nvs evs 1 (bs.drop posD) = some ([dM], bs.drop posD1) := by
    dsimp only [univDecDeclsAux, bind, Option.bind]; rw [hdDec]
  have hdecN := univDecDeclsAux_concat nvs evs di.toNat 1 (bs.drop pos8) (bs.drop posD)
    (bs.drop posD1) dvsD.toList [dM] hdecD hdec1
  rw [← Array.toList_push] at hdecN
  have htdNext : TableDen M stD1 (dpsD.set di.toNat d) (dvsD.push dM) LkDecVal.decl := by
    rw [← hszD']
    exact (htdDD.preserve (fun _ h => bagAdd_pos_left h) hpD1.1).push (by omega) hdenD
  refine ⟨stD1, posD1, dpsD.set di.toNat d, dvsD.push dM, by rw [hdi1]; omega, hposD1,
    by simp [hlenD'], by simp [hszD', hdi1],
    hpD'.trans (DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right
      (DecodeModel.PreservesRoots.of_add_right (DecodeModel.PreservesRoots.of_add_right hpD1)))),
    htdND.preserve (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
      (bagAdd_pos_left h)))) hpD1.1,
    htdED.preserve (fun _ h => bagAdd_pos_right (bagAdd_pos_left h)) hpD1.1,
    htdNext,
    by rw [hdi1]; exact hdecN, ?_⟩
  unfold decFileArrMem; rw [hbagEq, bagAdd_assoc]; framecalc using hsetD

private theorem decode_file_opt_ne_of_fresh {M : DecodeModel} {st : M.St} {p q : BitVec 64}
    {n : Nat} {tok : Option M.RawTok} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (optRawArray64 M st p (List.replicate n 0#64) tok ⋆ R) m)
    (hne : ∀ ptr sz tk, M.rawLive st ptr sz tk → ptr ≠ q)
    (hpNe : p ≠ 0#64) : p ≠ q := by
  by_cases hn0 : n = 0
  · subst hn0; unfold optRawArray64 at hm; simp only [List.length_replicate, ite_true] at hm
    rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨h0, _⟩, _⟩; exact absurd h0 hpNe
  · obtain ⟨t, _, _, hl, _⟩ := optRawArray64_unpack_pos (xs := List.replicate n 0#64)
      (by simp; omega) (R := R) hm
    exact hne p _ t hl

private theorem decode_file_unpack4 {M : DecodeModel} {st : M.St}
    {np lp ep dp : BitVec 64} {nn nl ne nd : Nat} {tokN tokL tokE tokD : Option M.RawTok}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (optRawArray64 M st np (List.replicate nn 0#64) tokN ⋆
      optRawArray64 M st lp (List.replicate nl 0#64) tokL ⋆
      optRawArray64 M st ep (List.replicate ne 0#64) tokE ⋆
      optRawArray64 M st dp (List.replicate nd 0#64) tokD ⋆ R) m) :
    ∃ (PN PL PE PD : Mem 64 → Prop),
      (array64 np (List.replicate nn 0#64) ⋆ PN ⋆ array64 lp (List.replicate nl 0#64) ⋆ PL ⋆
       array64 ep (List.replicate ne 0#64) ⋆ PE ⋆ array64 dp (List.replicate nd 0#64) ⋆ PD ⋆ R) m ∧
      (∀ st' xs' F m', xs'.length = nn →
        (∀ t, M.rawLive st np (nn * 8) t → M.rawLive st' np (nn * 8) t) →
        (array64 np xs' ⋆ PN ⋆ F) m' → (optRawArray64 M st' np xs' tokN ⋆ F) m') ∧
      (∀ st' xs' F m', xs'.length = nl →
        (∀ t, M.rawLive st lp (nl * 8) t → M.rawLive st' lp (nl * 8) t) →
        (array64 lp xs' ⋆ PL ⋆ F) m' → (optRawArray64 M st' lp xs' tokL ⋆ F) m') ∧
      (∀ st' xs' F m', xs'.length = ne →
        (∀ t, M.rawLive st ep (ne * 8) t → M.rawLive st' ep (ne * 8) t) →
        (array64 ep xs' ⋆ PE ⋆ F) m' → (optRawArray64 M st' ep xs' tokE ⋆ F) m') ∧
      (∀ st' xs' F m', xs'.length = nd →
        (∀ t, M.rawLive st dp (nd * 8) t → M.rawLive st' dp (nd * 8) t) →
        (array64 dp xs' ⋆ PD ⋆ F) m' → (optRawArray64 M st' dp xs' tokD ⋆ F) m') := by
  obtain ⟨PN, h1, hpN⟩ := optRawArray64_to_array64 (m := m)
    (R := optRawArray64 M st lp (List.replicate nl 0#64) tokL ⋆
      optRawArray64 M st ep (List.replicate ne 0#64) tokE ⋆
      optRawArray64 M st dp (List.replicate nd 0#64) tokD ⋆ R) (by framecalc using hm)
  obtain ⟨PL, h2, hpL⟩ := optRawArray64_to_array64 (m := m)
    (R := array64 np (List.replicate nn 0#64) ⋆ PN ⋆
      optRawArray64 M st ep (List.replicate ne 0#64) tokE ⋆
      optRawArray64 M st dp (List.replicate nd 0#64) tokD ⋆ R) (by framecalc using h1)
  obtain ⟨PE, h3, hpE⟩ := optRawArray64_to_array64 (m := m)
    (R := array64 np (List.replicate nn 0#64) ⋆ PN ⋆
      array64 lp (List.replicate nl 0#64) ⋆ PL ⋆
      optRawArray64 M st dp (List.replicate nd 0#64) tokD ⋆ R) (by framecalc using h2)
  obtain ⟨PD, h4, hpD⟩ := optRawArray64_to_array64 (m := m)
    (R := array64 np (List.replicate nn 0#64) ⋆ PN ⋆
      array64 lp (List.replicate nl 0#64) ⋆ PL ⋆
      array64 ep (List.replicate ne 0#64) ⋆ PE ⋆ R) (by framecalc using h3)
  refine ⟨PN, PL, PE, PD, by framecalc using h4,
    fun s x F mx hx hl h => hpN s x F mx (by rw [List.length_replicate]; exact hx)
      (by rw [List.length_replicate]; exact hl) h,
    fun s x F mx hx hl h => hpL s x F mx (by rw [List.length_replicate]; exact hx)
      (by rw [List.length_replicate]; exact hl) h,
    fun s x F mx hx hl h => hpE s x F mx (by rw [List.length_replicate]; exact hx)
      (by rw [List.length_replicate]; exact hl) h,
    fun s x F mx hx hl h => hpD s x F mx (by rw [List.length_replicate]; exact hx)
      (by rw [List.length_replicate]; exact hl) h⟩

private theorem decode_file_run_clean_cps {M : DecodeModel}
    {rt inPtr outD outN stRaw np nn lp nl ep ne dp nd : BitVec 64}
    {bs : List UInt8} {pos5 pos6 pos7 pos8 pos9 : Nat} {okZ errZ : BitVec 32}
    {st stD st9 : M.St} {roots ex9 : Bag} {tokSt : M.RawTok}
    {tokN tokL tokE tokD : Option M.RawTok} {PN PL PE PD R : Mem 64 → Prop}
    {nps6 lps7 eps8 dps9 : List (BitVec 64)} {mZ : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hlenGe : 20 ≤ bs.length)
    (hu1Eq : univDecU32 (bs.drop 0) = some ((0x46534B4C#32 : BitVec 32).toNat, bs.drop 4))
    (hu2Eq : univDecU32 (bs.drop 4) = some (nn.toNat, bs.drop 8))
    (hu3Eq : univDecU32 (bs.drop 8) = some (nl.toNat, bs.drop 12))
    (hu4Eq : univDecU32 (bs.drop 12) = some (ne.toNat, bs.drop 16))
    (hu5Eq : univDecU32 (bs.drop 16) = some (nd.toNat, bs.drop pos5))
    (hbn : nn.toNat ≤ 65536) (hbl : nl.toNat ≤ 65536)
    (hbe : ne.toNat ≤ 65536) (hbd : nd.toNat ≤ 65536)
    (hlenN6 : nps6.length = nn.toNat) (hlenL7 : lps7.length = nl.toNat)
    (hlenE8 : eps8.length = ne.toNat) (hlenD9 : dps9.length = nd.toNat)
    (hpD : M.PreservesRoots st stD roots) (hp9 : M.PreservesRoots stD st9 roots)
    (hliveStD : M.rawLive stD stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st q sz tk → q ≠ stRaw)
    (hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ np)
    (hneL : lp ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ lp)
    (hneE : ep ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ ep)
    (hneD : dp ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ dp)
    (hneStN : np ≠ 0#64 → stRaw ≠ np) (hneStL : lp ≠ 0#64 → stRaw ≠ lp)
    (hneStE : ep ≠ 0#64 → stRaw ≠ ep) (hneNL : np ≠ 0#64 → lp ≠ 0#64 → np ≠ lp)
    (hneNE : np ≠ 0#64 → ep ≠ 0#64 → np ≠ ep) (hneLE : lp ≠ 0#64 → ep ≠ 0#64 → lp ≠ ep)
    (hneDN : dp ≠ 0#64 → np ≠ 0#64 → dp ≠ np) (hneDL : dp ≠ 0#64 → lp ≠ 0#64 → dp ≠ lp)
    (hneDE : dp ≠ 0#64 → ep ≠ 0#64 → dp ≠ ep) (hneDSt : dp ≠ 0#64 → dp ≠ stRaw)
    (hPackN : ∀ st' xs' F m', xs'.length = nn.toNat →
      (∀ t, M.rawLive stD np (nn.toNat * 8) t → M.rawLive st' np (nn.toNat * 8) t) →
      (array64 np xs' ⋆ PN ⋆ F) m' → (optRawArray64 M st' np xs' tokN ⋆ F) m')
    (hPackL : ∀ st' xs' F m', xs'.length = nl.toNat →
      (∀ t, M.rawLive stD lp (nl.toNat * 8) t → M.rawLive st' lp (nl.toNat * 8) t) →
      (array64 lp xs' ⋆ PL ⋆ F) m' → (optRawArray64 M st' lp xs' tokL ⋆ F) m')
    (hPackE : ∀ st' xs' F m', xs'.length = ne.toNat →
      (∀ t, M.rawLive stD ep (ne.toNat * 8) t → M.rawLive st' ep (ne.toNat * 8) t) →
      (array64 ep xs' ⋆ PE ⋆ F) m' → (optRawArray64 M st' ep xs' tokE ⋆ F) m')
    (hPackD : ∀ st' xs' F m', xs'.length = nd.toNat →
      (∀ t, M.rawLive stD dp (nd.toNat * 8) t → M.rawLive st' dp (nd.toNat * 8) t) →
      (array64 dp xs' ⋆ PD ⋆ F) m' → (optRawArray64 M st' dp xs' tokD ⋆ F) m')
    (hmZ : decFileArrMem M rt inPtr outD outN stRaw np nn lp nl ep ne dp bs tokSt PN PL PE PD R
      st9 (bagAdd ex9 (bagAdd (bagOfNzList dps9) (bagAdd (bagOfNzList eps8)
        (bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6) roots)))))
      pos9 errZ nps6 lps7 eps8 dps9 mZ)
    (hOkAll : okZ ≠ 0#32 → pos9 = bs.length ∧ ∃ nvs lvs evs declsM,
      univDecNamesAux nn.toNat #[] (bs.drop pos5) = some (nvs, bs.drop pos6) ∧
      univDecLevelsAux nvs nl.toNat #[] (bs.drop pos6) = some (lvs, bs.drop pos7) ∧
      univDecExprsAux nvs lvs ne.toNat #[] (bs.drop pos7) = some (evs, bs.drop pos8) ∧
      univDecDeclsAux nvs evs nd.toNat (bs.drop pos8) = some (declsM, bs.drop pos9) ∧
      declsM.length = nd.toNat ∧
      ∀ (i : Nat) (hi : i < declsM.length) (hip : i < dps9.length),
        M.denDecl st9 (dps9[i]'hip) (declsM[i]'hi))
    (herr : ∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → M.PreservesRoots st st' roots →
      (M.inv rt st' (bagAdd extra roots) ⋆ bytes inPtr bs ⋆
        cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' →
      Q (rc, ()) m')
    (hok : ∀ (st' : M.St) (extra : Bag) (declsPtr : BitVec 64) (dPtrs : List (BitVec 64))
      (tokD : Option M.RawTok) (declsM : List LkDecl) (m' : Mem 64),
      M.PreservesRoots st st' roots → univDecodeFilePure bs = some declsM →
      (hdLen : dPtrs.length = declsM.length) → declsM.length ≤ 65536 →
      (∀ (i : Nat) (hi : i < declsM.length), M.denDecl st' (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi)) →
      (M.inv rt st' (bagAdd extra (bagAdd (bagOfNzList dPtrs) roots)) ⋆
        optRawArray64 M st' declsPtr dPtrs tokD ⋆ bytes inPtr bs ⋆
        cell64 outD declsPtr ⋆ cell64 outN (BitVec.ofNat 64 declsM.length) ⋆ R) m' →
      Q (0#32, ()) m') :
    sfCps (univFreeObjArraySpec M) (rt, ep, ne, ())
      (fun () m1 => (∃ Rl, (cell64 (stRaw + 48#64) lp ⋆ Rl) m1) ∧
        sfCps (univFreeObjArraySpec M) (rt, lp, nl, ())
          (fun () m2 => (∃ Rn, (cell64 (stRaw + 32#64) np ⋆ Rn) m2) ∧
            sfCps (univFreeObjArraySpec M) (rt, np, nn, ())
              (fun () m3 => sfCps (mheapFreeObjSpec M) (rt, stRaw, ())
                (fun () m4 =>
                  if okZ = 0#32 then
                    sfCps (univFreeObjArraySpec M) (rt, dp, nd, ())
                      (fun () m5 => Q ((if errZ = 2#32 then 15#32 else 13#32), ()) m5) m4
                  else ∃ o1 o2 Ro, (cell64 outD o1 ⋆ cell64 outN o2 ⋆ Ro) m4 ∧
                    ∀ m5, (cell64 outD dp ⋆ cell64 outN nd ⋆ Ro) m5 →
                      Q (0#32, ()) m5) m3) m2) m1) mZ := by
  dsimp only [decFileArrMem] at hmZ
  have hmP1 := hPackN st9 nps6 _ mZ hlenN6 (fun t hl => hp9.2 np _ t hl) (by framecalc using hmZ)
  have hmP2 := hPackL st9 lps7 _ mZ hlenL7 (fun t hl => hp9.2 lp _ t hl) (by framecalc using hmP1)
  have hmP3 := hPackE st9 eps8 _ mZ hlenE8 (fun t hl => hp9.2 ep _ t hl) (by framecalc using hmP2)
  have hmP4 := hPackD st9 dps9 _ mZ hlenD9 (fun t hl => hp9.2 dp _ t hl) (by framecalc using hmP3)
  have hbagS : bagAdd ex9 (bagAdd (bagOfNzList dps9) (bagAdd (bagOfNzList eps8)
      (bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6) roots)))) =
      bagAdd (bagAdd ex9 (bagOfNzList dps9)) (bagAdd (bagOfNzList eps8)
        (bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6) roots))) := by
    funext q; dsimp only [bagAdd]; omega
  refine decode_file_free3_and_st_cps (M := M) (rt := rt) (inPtr := inPtr)
    (stRaw := stRaw) (np := np) (nn := nn) (lp := lp) (nl := nl) (ep := ep)
    (ne := ne) (bs := bs) (pos := pos9) (err := errZ) (st0 := st) (stF := st9) (roots := roots)
    (exF := bagAdd ex9 (bagOfNzList dps9)) (tokSt := tokSt) (tokN := tokN) (tokL := tokL)
    (tokE := tokE) (nps := nps6) (lps := lps7) (eps := eps8)
    (R := optRawArray64 M st9 dp dps9 tokD ⋆ bytes inPtr bs ⋆ cell64 outD 0#64 ⋆
      cell64 outN 0#64 ⋆ R) (mF := mZ) hrt hbn hbl hbe hlenN6 hlenL7 hlenE8 (hpD.trans hp9)
    (hp9.2 stRaw _ tokSt hliveStD) hneSt hneN hneL hneE hneStN hneStL hneStE hneNL hneNE hneLE
    (by rw [← hbagS]; framecalc using hmP4) fun st4 ex4 m4 hp04 hden4 hraw4 hm4 => ?_
  have hm4p : (M.inv rt st4 (bagAdd ex4 (bagAdd (bagAdd ex9 (bagOfNzList dps9)) roots)) ⋆
      optRawArray64 M st4 dp dps9 tokD ⋆ bytes inPtr bs ⋆
        cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m4 := by
    have hpD4 : (optRawArray64 M st4 dp dps9 tokD ⋆
        (M.inv rt st4 (bagAdd ex4 (bagAdd (bagAdd ex9 (bagOfNzList dps9)) roots)) ⋆
          bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R)) m4 := by
      refine sep_mono (fun my hy => ?_) (show (optRawArray64 M st9 dp dps9 tokD ⋆ _) m4 by
        framecalc using hm4)
      unfold optRawArray64 at hy ⊢
      by_cases h0 : dps9.length = 0
      · rw [ite_eq_left h0] at hy ⊢; exact hy
      · rw [ite_eq_right h0] at hy ⊢; cases tokD with
        | none => exact hy
        | some t => exact ⟨hy.1, hraw4 dp _ t (hneDN hy.1) (hneDL hy.1) (hneDE hy.1)
            (hneDSt hy.1) hy.2.1, hy.2.2⟩
    framecalc using hpD4
  by_cases hz : okZ = 0#32
  · rw [ite_eq_left hz]
    have hbagE : bagAdd ex4 (bagAdd (bagAdd ex9 (bagOfNzList dps9)) roots) =
        bagAdd (bagOfNzList dps9) (bagAdd (bagAdd ex4 ex9) roots) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hbagE] at hm4p
    refine ⟨hrt, by omega, st4, dps9, tokD, bagAdd (bagAdd ex4 ex9) roots,
      bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R, hlenD9, by framecalc using hm4p,
      fun st5 ex5 m5 hp5 hz5 hm5 => ?_⟩
    rw [← bagAdd_assoc] at hm5
    have hrcNe : (if errZ = 2#32 then (15#32 : BitVec 32) else 13#32) ≠ 0#32 := by split <;> decide
    exact herr _ st5 _ m5 hrcNe
      ⟨fun q v hq hd => hp5.1 q v (bagAdd_pos_right hq) (hp04.1 q v hq hd),
       fun q sz tk hl =>
         rawLive_of_free_opt hp5 hz5 (fun h => hneD h q sz tk hl) (hp04.2 q sz tk hl)⟩
      (by framecalc using hm5)
  · rw [ite_eq_right hz]
    obtain ⟨hEnd, nvs, lvs, evs, declsM, h1, h2, h3, h4, hdmLen, hdenF⟩ := hOkAll hz
    have hpure := univDecodeFilePure_of_parts hlenGe hu1Eq hu2Eq hu3Eq hu4Eq hu5Eq
      hbn hbl hbe hbd h1 h2 h3 h4 hEnd
    have hbagOk : bagAdd ex4 (bagAdd (bagAdd ex9 (bagOfNzList dps9)) roots) =
        bagAdd (bagAdd ex4 ex9) (bagAdd (bagOfNzList dps9) roots) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hbagOk] at hm4p
    refine ⟨0#64, 0#64, _, by framecalc using hm4p, fun m5 hm5 => ?_⟩
    have hndEq : nd = BitVec.ofNat 64 declsM.length := by
      apply BitVec.eq_of_toNat_eq; rw [hdmLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hndEq] at hm5
    exact hok st4 (bagAdd ex4 ex9) dp dps9 tokD declsM m5 hp04 hpure (by omega) (by omega)
      (fun i hi => hden4 _ _ (bagAdd_pos_right (bagOfNzList_pos_of_getElem (by omega)
        (M.den_ne_zero st9 _ _ (hdenF i hi (by omega))))) (hdenF i hi (by omega)))
      (by framecalc using hm5)

private theorem decode_file_oom_decls_cps {M : DecodeModel}
    {rt inPtr outD outN stRaw np nn lp nl ep ne : BitVec 64} {bs : List UInt8} {pos5 : Nat}
    {st stE stO : M.St} {roots : Bag} {tokSt : M.RawTok} {tokN tokL tokE : Option M.RawTok}
    {R : Mem 64 → Prop} {mO : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hbn : nn.toNat ≤ 65536) (hbl : nl.toNat ≤ 65536) (hbe : ne.toNat ≤ 65536)
    (hpE : M.PreservesRoots st stE roots) (hpO : M.PreservesRoots stE stO roots)
    (hliveStE : M.rawLive stE stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st q sz tk → q ≠ stRaw)
    (hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ np)
    (hneL : lp ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ lp)
    (hneE : ep ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ ep)
    (hneStN : np ≠ 0#64 → stRaw ≠ np) (hneStL : lp ≠ 0#64 → stRaw ≠ lp)
    (hneStE : ep ≠ 0#64 → stRaw ≠ ep) (hneNL : np ≠ 0#64 → lp ≠ 0#64 → np ≠ lp)
    (hneNE : np ≠ 0#64 → ep ≠ 0#64 → np ≠ ep) (hneLE : lp ≠ 0#64 → ep ≠ 0#64 → lp ≠ ep)
    (hmO : (M.inv rt stO roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stE np (List.replicate nn.toNat 0#64) tokN ⋆
      optRawArray64 M stE lp (List.replicate nl.toNat 0#64) tokL ⋆
      optRawArray64 M stE ep (List.replicate ne.toNat 0#64) tokE ⋆
      bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) mO)
    (herr : ∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → M.PreservesRoots st st' roots →
      (M.inv rt st' (bagAdd extra roots) ⋆ bytes inPtr bs ⋆
        cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' →
      Q (rc, ()) m') :
    sfCps (univFreeObjArraySpec M) (rt, ep, ne, ())
      (fun () m1 => (∃ Rl, (cell64 (stRaw + 48#64) lp ⋆ Rl) m1) ∧
        sfCps (univFreeObjArraySpec M) (rt, lp, nl, ())
          (fun () m2 => (∃ Rn, (cell64 (stRaw + 32#64) np ⋆ Rn) m2) ∧
            sfCps (univFreeObjArraySpec M) (rt, np, nn, ())
              (fun () m3 => sfCps (mheapFreeObjSpec M) (rt, stRaw, ())
                (fun () m4 => Q (15#32, ()) m4) m3) m2) m1) mO :=
  decode_file_free3_and_st_cps (M := M) (rt := rt) (inPtr := inPtr)
    (stRaw := stRaw) (np := np) (nn := nn) (lp := lp) (nl := nl) (ep := ep) (ne := ne) (bs := bs)
    (pos := pos5) (err := 0#32) (st0 := st) (stF := stO) (roots := roots) (exF := bagEmpty)
    (tokSt := tokSt) (tokN := tokN) (tokL := tokL) (tokE := tokE)
    (nps := List.replicate nn.toNat 0#64) (lps := List.replicate nl.toNat 0#64)
    (eps := List.replicate ne.toNat 0#64)
    (R := bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) (mF := mO)
    hrt hbn hbl hbe List.length_replicate List.length_replicate List.length_replicate
    (hpE.trans hpO) (hpO.2 stRaw _ tokSt hliveStE) hneSt hneN hneL hneE hneStN hneStL hneStE
    hneNL hneNE hneLE
    (by
      simp only [bagOfNzList_replicate_zero, bagAdd_empty_left]
      have h1 := optRawArray64_preserve (st' := stO) (fun t hl => hpO.2 np _ t hl) (m := mO)
        (R := _) (by framecalc using hmO)
      have h2 := optRawArray64_preserve (st' := stO) (fun t hl => hpO.2 lp _ t hl) (m := mO)
        (R := _) (by framecalc using h1)
      have h3 := optRawArray64_preserve (st' := stO) (fun t hl => hpO.2 ep _ t hl) (m := mO)
        (R := _) (by framecalc using h2)
      framecalc using h3)
    fun st4 ex4 m4 hp04 _ _ hm4 => by
      rw [bagAdd_empty_left] at hm4
      exact herr 15#32 st4 ex4 m4 (by decide) hp04 (by framecalc using hm4)

private theorem decode_file_oom_exprs_cps {M : DecodeModel}
    {rt inPtr outD outN stRaw np nn lp nl ne : BitVec 64} {bs : List UInt8} {pos5 : Nat}
    {st stL stO : M.St} {roots : Bag} {tokSt : M.RawTok} {tokN tokL : Option M.RawTok}
    {R : Mem 64 → Prop} {mO : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hbn : nn.toNat ≤ 65536) (hbl : nl.toNat ≤ 65536)
    (hpL : M.PreservesRoots st stL roots) (hpO : M.PreservesRoots stL stO roots)
    (hliveStL : M.rawLive stL stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st q sz tk → q ≠ stRaw)
    (hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ np)
    (hneL : lp ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ lp)
    (hneStN : np ≠ 0#64 → stRaw ≠ np) (hneStL : lp ≠ 0#64 → stRaw ≠ lp)
    (hneNL : np ≠ 0#64 → lp ≠ 0#64 → np ≠ lp)
    (hmO : (M.inv rt stO roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stL np (List.replicate nn.toNat 0#64) tokN ⋆
      optRawArray64 M stL lp (List.replicate nl.toNat 0#64) tokL ⋆
      bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) mO)
    (herr : ∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → M.PreservesRoots st st' roots →
      (M.inv rt st' (bagAdd extra roots) ⋆ bytes inPtr bs ⋆
        cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' →
      Q (rc, ()) m') :
    sfCps (univFreeObjArraySpec M) (rt, lp, nl, ())
      (fun () m2 => (∃ Rn, (cell64 (stRaw + 32#64) np ⋆ Rn) m2) ∧
        sfCps (univFreeObjArraySpec M) (rt, np, nn, ())
          (fun () m3 => sfCps (mheapFreeObjSpec M) (rt, stRaw, ())
            (fun () m4 => Q (15#32, ()) m4) m3) m2) mO := by
  have h1 := optRawArray64_preserve (st' := stO) (fun t hl => hpO.2 np _ t hl) (m := mO)
    (R := _) (by framecalc using hmO)
  have h2 := optRawArray64_preserve (st' := stO) (fun t hl => hpO.2 lp _ t hl) (m := mO)
    (R := _) (by framecalc using h1)
  refine ⟨hrt, by omega, stO, List.replicate nl.toNat 0#64, tokL, roots,
    sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆
    lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
    optRawArray64 M stO np (List.replicate nn.toNat 0#64) tokN ⋆
    bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R, List.length_replicate,
    by rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; framecalc using h2,
    fun st2 ex2 m2 hp2 hz2 hm2 => ?_⟩
  have h2n := optRawArray64_preserve_free_opt hp2 hz2 hneNL (m := m2)
    (R := M.inv rt st2 (bagAdd ex2 roots) ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length)
      (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R)
    (by framecalc using hm2)
  refine ⟨⟨_, by unfold lkSfDecTablesMem at h2n; framecalc using h2n⟩,
    hrt, by omega, st2, List.replicate nn.toNat 0#64, tokN, bagAdd ex2 roots,
    sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆
    lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
    bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R, List.length_replicate,
    by rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; framecalc using h2n,
    fun st3 ex3 m3 hp3 hz3 hm3 => ?_⟩
  have hreg := cursor_tables_to_region80 (p := stRaw) (m := m3)
    (R := M.inv rt st3 (bagAdd ex3 (bagAdd ex2 roots)) ⋆ M.rawSlack stRaw 80 tokSt ⋆
      bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) (by framecalc using hm3)
  refine ⟨st3, bagAdd ex3 (bagAdd ex2 roots), 80, tokSt,
    bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R,
    rawLive_of_free_opt hp3 hz3 hneStN
      (rawLive_of_free_opt hp2 hz2 hneStL (hpO.2 stRaw _ tokSt hliveStL)),
    by framecalc using hreg, fun st4 m4 hp4 hm4 => ?_⟩
  rw [← bagAdd_assoc] at hm4
  exact herr 15#32 st4 (bagAdd ex3 ex2) m4 (by decide)
    ⟨fun q v hq hd => hp4.1 q v (bagAdd_pos_right (bagAdd_pos_right hq))
      (hp3.1 q v (bagAdd_pos_right hq) (hp2.1 q v hq ((hpL.trans hpO).1 q v hq hd))),
     fun q sz tk hl => hp4.2 q sz tk (hneSt q sz tk hl)
      (rawLive_of_free_opt hp3 hz3 (fun h => hneN h q sz tk hl)
        (rawLive_of_free_opt hp2 hz2 (fun h => hneL h q sz tk hl)
          ((hpL.trans hpO).2 q sz tk hl)))⟩
    (by framecalc using hm4)

private theorem decode_file_oom_levels_cps {M : DecodeModel}
    {rt inPtr outD outN stRaw np nn nl ne : BitVec 64} {bs : List UInt8} {pos5 : Nat}
    {st stN stO : M.St} {roots : Bag} {tokSt : M.RawTok} {tokN : Option M.RawTok}
    {R : Mem 64 → Prop} {mO : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hbn : nn.toNat ≤ 65536)
    (hpN : M.PreservesRoots st stN roots) (hpO : M.PreservesRoots stN stO roots)
    (hliveStN : M.rawLive stN stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st q sz tk → q ≠ stRaw)
    (hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ np)
    (hneStN : np ≠ 0#64 → stRaw ≠ np)
    (hmO : (M.inv rt stO roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn 0#64 nl 0#64 ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stN np (List.replicate nn.toNat 0#64) tokN ⋆
      bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) mO)
    (herr : ∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → M.PreservesRoots st st' roots →
      (M.inv rt st' (bagAdd extra roots) ⋆ bytes inPtr bs ⋆
        cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' →
      Q (rc, ()) m') :
    sfCps (univFreeObjArraySpec M) (rt, np, nn, ())
      (fun () m2 => sfCps (mheapFreeObjSpec M) (rt, stRaw, ())
        (fun () m3 => Q (15#32, ()) m3) m2) mO := by
  have h1 := optRawArray64_preserve (st' := stO) (fun t hl => hpO.2 np _ t hl) (m := mO)
    (R := _) (by framecalc using hmO)
  refine ⟨hrt, by omega, stO, List.replicate nn.toNat 0#64, tokN, roots,
    sfCursorMem stRaw inPtr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆
    lkSfDecTablesMem (stRaw + 32#64) np nn 0#64 nl 0#64 ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
    bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R, List.length_replicate,
    by rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; framecalc using h1,
    fun st2 ex2 m2 hp2 hz2 hm2 => ?_⟩
  have hreg := cursor_tables_to_region80 (p := stRaw) (m := m2)
    (R := M.inv rt st2 (bagAdd ex2 roots) ⋆ M.rawSlack stRaw 80 tokSt ⋆ bytes inPtr bs ⋆
      cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) (by framecalc using hm2)
  refine ⟨st2, bagAdd ex2 roots, 80, tokSt,
    bytes inPtr bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R,
    rawLive_of_free_opt hp2 hz2 hneStN (hpO.2 stRaw _ tokSt hliveStN), by framecalc using hreg,
    fun st3 m3 hp3 hm3 => ?_⟩
  exact herr 15#32 st3 ex2 m3 (by decide)
    ⟨fun q v hq hd => hp3.1 q v (bagAdd_pos_right hq) (hp2.1 q v hq ((hpN.trans hpO).1 q v hq hd)),
     fun q sz tk hl => hp3.2 q sz tk (hneSt q sz tk hl)
       (rawLive_of_free_opt hp2 hz2 (fun h => hneN h q sz tk hl) ((hpN.trans hpO).2 q sz tk hl))⟩
    (by framecalc using hm3)

private structure DecFileCtx (M : DecodeModel) (rt inPtr outD outN : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) where
  hrt : rt ≠ 0#64
  hip : inPtr ≠ 0#64
  hoD : outD ≠ 0#64
  hoN : outN ≠ 0#64
  bs : List UInt8
  st : M.St
  roots : Bag
  oldD : BitVec 64
  oldN : BitVec 64
  R : Mem 64 → Prop
  hfit : bs.length < 2 ^ 64
  hm : (M.inv rt st roots ⋆ bytes inPtr bs ⋆ cell64 outD oldD ⋆ cell64 outN oldN ⋆ R) m
  herr : ∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
    rc ≠ 0#32 → M.PreservesRoots st st' roots →
    (M.inv rt st' (bagAdd extra roots) ⋆ bytes inPtr bs ⋆
      cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' → Q (rc, ()) m'
  hok : ∀ (st' : M.St) (extra : Bag) (declsPtr : BitVec 64) (dPtrs : List (BitVec 64))
    (tokD : Option M.RawTok) (declsM : List LkDecl) (m' : Mem 64),
    M.PreservesRoots st st' roots → univDecodeFilePure bs = some declsM →
    (hdLen : dPtrs.length = declsM.length) → declsM.length ≤ 65536 →
    (∀ (i : Nat) (hi : i < declsM.length), M.denDecl st' (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi)) →
    (M.inv rt st' (bagAdd extra (bagAdd (bagOfNzList dPtrs) roots)) ⋆
      optRawArray64 M st' declsPtr dPtrs tokD ⋆ bytes inPtr bs ⋆
      cell64 outD declsPtr ⋆ cell64 outN (BitVec.ofNat 64 declsM.length) ⋆ R) m' → Q (0#32, ()) m'

private def fileHasValidHeader (bs : List UInt8) : Prop :=
  20 ≤ bs.length ∧
  ∃ nn nl ne nd r1 r2 r3 r4 r5,
    univDecU32 bs = some (univMagicLksf, r1) ∧ univDecU32 r1 = some (nn, r2) ∧
    univDecU32 r2 = some (nl, r3) ∧ univDecU32 r3 = some (ne, r4) ∧
    univDecU32 r4 = some (nd, r5) ∧ nn ≤ 65536 ∧ nl ≤ 65536 ∧ ne ≤ 65536 ∧ nd ≤ 65536

private def DecFileOk2 (M : DecodeModel) (bs : List UInt8) (pos5 pos6 pos7 : Nat)
    (nn nl : BitVec 64) (st7 : M.St) (nps6 lps7 : List (BitVec 64)) (err7 : BitVec 32)
    (ex7 : Bag) : Prop :=
  err7 = 0#32 ∧ ex7 = bagEmpty ∧
  ∃ nvs lvs, nvs.size = nn.toNat ∧ lvs.size = nl.toNat ∧
    TableDen M st7 nps6 nvs LkDecVal.name ∧ TableDen M st7 lps7 lvs LkDecVal.level ∧
    univDecNamesAux nn.toNat #[] (bs.drop pos5) = some (nvs, bs.drop pos6) ∧
    univDecLevelsAux nvs nl.toNat #[] (bs.drop pos6) = some (lvs, bs.drop pos7)

private def DecFileOk3 (M : DecodeModel) (bs : List UInt8) (pos5 pos6 pos7 pos8 : Nat)
    (nn nl ne : BitVec 64) (st8 : M.St) (nps6 lps7 eps8 : List (BitVec 64)) (err8 : BitVec 32)
    (ex8 : Bag) : Prop :=
  err8 = 0#32 ∧ ex8 = bagEmpty ∧
  ∃ nvs lvs evs, nvs.size = nn.toNat ∧ lvs.size = nl.toNat ∧ evs.size = ne.toNat ∧
    TableDen M st8 nps6 nvs LkDecVal.name ∧ TableDen M st8 lps7 lvs LkDecVal.level ∧
    TableDen M st8 eps8 evs LkDecVal.expr ∧
    univDecNamesAux nn.toNat #[] (bs.drop pos5) = some (nvs, bs.drop pos6) ∧
    univDecLevelsAux nvs nl.toNat #[] (bs.drop pos6) = some (lvs, bs.drop pos7) ∧
    univDecExprsAux nvs lvs ne.toNat #[] (bs.drop pos7) = some (evs, bs.drop pos8)

private def DecFileOk9 (M : DecodeModel) (bs : List UInt8) (pos5 pos6 pos7 pos8 pos9 : Nat)
    (nn nl ne nd : BitVec 64) (st9 : M.St) (dps9 : List (BitVec 64)) : Prop :=
  ∃ nvs lvs evs declsM,
    univDecNamesAux nn.toNat #[] (bs.drop pos5) = some (nvs, bs.drop pos6) ∧
    univDecLevelsAux nvs nl.toNat #[] (bs.drop pos6) = some (lvs, bs.drop pos7) ∧
    univDecExprsAux nvs lvs ne.toNat #[] (bs.drop pos7) = some (evs, bs.drop pos8) ∧
    univDecDeclsAux nvs evs nd.toNat (bs.drop pos8) = some (declsM, bs.drop pos9) ∧
    declsM.length = nd.toNat ∧
    ∀ (i : Nat) (hi : i < declsM.length) (hip : i < dps9.length),
      M.denDecl st9 (dps9[i]'hip) (declsM[i]'hi)

private theorem dec_file_bad_hdr_wp {M : DecodeModel} {Γ : Env}
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec) (hB : DecodeBaseSpecs M Γ)
    {rt inPtr outD outN : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : DecFileCtx M rt inPtr outD outN m Q) (hnot : ¬ fileHasValidHeader E.bs) :
    Func.wp Γ lk_sf_decode_file.body
      (rt, inPtr, BitVec.ofNat 64 E.bs.length, outD, outN, ()) m Q X := by
  dsimp [lk_sf_decode_file]
  have hrt := E.hrt; have hip := E.hip; have hoD := E.hoD; have hoN := E.hoN
  by_cases hshort : E.bs.length < 20
  · have hlt20 : (BitVec.ofNat 64 E.bs.length).ult 20#64 = true := by
      unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt E.hfit,
        show (20#64 : BitVec 64).toNat = 20 from rfl, decide_eq_true_eq]; exact hshort
    have hm0 := E.hm
    exact lk_sf_decode_file_short_wp Γ rt inPtr (BitVec.ofNat 64 E.bs.length) outD outN
      E.oldD E.oldN (M.inv rt E.st E.roots ⋆ bytes inPtr E.bs ⋆ E.R) m Q X hoD hoN (Or.inr hlt20)
      (by framecalc using hm0) fun m' hm' =>
        E.herr 13#32 E.st bagEmpty m' (by decide) (DecodeModel.PreservesRoots.refl _ _)
          (by rw [bagAdd_empty_left]; framecalc using hm')
  · have hlenGe : 20 ≤ E.bs.length := by omega
    have hlt20F : (BitVec.ofNat 64 E.bs.length).ult 20#64 = false := by
      unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt E.hfit,
        show (20#64 : BitVec 64).toNat = 20 from rfl, decide_eq_false_iff_not]; omega
    have hmInit := E.hm
    unfold Func.wp lk_sf_decode_file_body
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hB.hMal (mheapMallocObjSpec_mono M) ?_ (fun _ _ h => h)
      refine ⟨by decide, E.st, E.roots,
        bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R, by framecalc,
        fun stO mO hpO hmO => by
          sym => fsteps; ftactic =>
            exact E.herr 15#32 stO bagEmpty mO (by decide) hpO
              (by rw [bagAdd_empty_left]; framecalc using hmO),
        fun stRaw st1 tokSt m1 hstNe hp1 hliveSt hneSt hm1 => ?_⟩
      clear hmInit
      obtain ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5, hmC⟩ :=
        region80_to_cursor_tables (p := stRaw)
          (R := M.inv rt st1 E.roots ⋆ M.rawSlack stRaw 80 tokSt ⋆
            bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
          (m := m1) (by framecalc using hm1)
      clear hm1; unfold sfCursorMem lkSfDecTablesMem at hmC
      sym => fsteps_nogrp; ftactic =>
        rename_i m2 hm2
        let Fst := M.inv rt st1 E.roots ⋆ lkSfDecTablesMem (stRaw + 32#64)
          0#64 0#64 0#64 0#64 0#64 0#64 ⋆ M.rawSlack stRaw 80 tokSt ⋆
          cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨inPtr, E.bs, 0, 0#32, 0#32, Fst, Nat.zero_le _, E.hfit,
          by dsimp only [Fst]; unfold sfCursorMem lkSfDecTablesMem; framecalc using hm2,
          fun magic pos1 err1 m3 hpos1 hm3 herr1 hu1 => ?_⟩
        clear hmC hm2
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨inPtr, E.bs, pos1, err1, 0#32, Fst, hpos1, E.hfit, hm3,
          fun nn32 pos2 err2 m4 hpos2 hm4 herr2 hu2 => ?_⟩
        clear hm3; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨inPtr, E.bs, pos2, err2, 0#32, Fst, hpos2, E.hfit, hm4,
          fun nl32 pos3 err3 m5 hpos3 hm5 herr3 hu3 => ?_⟩
        clear hm4; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨inPtr, E.bs, pos3, err3, 0#32, Fst, hpos3, E.hfit, hm5,
          fun ne32 pos4 err4 m6 hpos4 hm6 herr4 hu4 => ?_⟩
        clear hm5; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
        refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
        refine ⟨inPtr, E.bs, pos4, err4, 0#32, Fst, hpos4, E.hfit, hm6,
          fun nd32 pos5 err5 m7 hpos5 hm7 herr5 hu5 => ?_⟩
        clear hm6; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
        have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
        obtain ⟨hpos1Eq, hu1Eq⟩ := hu1 rfl; subst hpos1Eq
        have he2 : err2 = 0#32 := herr2.mpr ⟨rfl, by omega⟩; subst he2
        obtain ⟨hpos2Eq, hu2Eq⟩ := hu2 rfl; subst hpos2Eq
        have he3 : err3 = 0#32 := herr3.mpr ⟨rfl, by omega⟩; subst he3
        obtain ⟨hpos3Eq, hu3Eq⟩ := hu3 rfl; subst hpos3Eq
        have he4 : err4 = 0#32 := herr4.mpr ⟨rfl, by omega⟩; subst he4
        obtain ⟨hpos4Eq, hu4Eq⟩ := hu4 rfl; subst hpos4Eq
        have he5 : err5 = 0#32 := herr5.mpr ⟨rfl, by omega⟩; subst he5
        obtain ⟨_, hu5Eq⟩ := hu5 rfl
        let nn : BitVec 64 := nn32.setWidth 64; let nl : BitVec 64 := nl32.setWidth 64
        let ne : BitVec 64 := ne32.setWidth 64; let nd : BitVec 64 := nd32.setWidth 64
        have hnnN : nn.toNat = nn32.toNat := bv64_setWidth32_toNat nn32
        have hnlN : nl.toNat = nl32.toNat := bv64_setWidth32_toNat nl32
        have hneN : ne.toNat = ne32.toNat := bv64_setWidth32_toNat ne32
        have hndN : nd.toNat = nd32.toNat := bv64_setWidth32_toNat nd32
        have hbadH : magic ≠ 0x46534B4C#32 ∨ (65536#64 : BitVec 64).ult nn = true ∨
            (65536#64 : BitVec 64).ult nl = true ∨ (65536#64 : BitVec 64).ult ne = true ∨
            (65536#64 : BitVec 64).ult nd = true :=
          Classical.byContradiction fun hok => by
            have ⟨hmgN, hr1⟩ := not_or.mp hok; have ⟨h1n, hr2⟩ := not_or.mp hr1
            have ⟨h2n, hr3⟩ := not_or.mp hr2; have ⟨h3n, h4n⟩ := not_or.mp hr3
            have hmgEq : magic = 0x46534B4C#32 := Classical.not_not.mp hmgN; subst hmgEq
            have h1f := Bool.eq_false_iff.mpr h1n; have h2f := Bool.eq_false_iff.mpr h2n
            have h3f := Bool.eq_false_iff.mpr h3n; have h4f := Bool.eq_false_iff.mpr h4n
            have hbn : ¬ 65536 < nn.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using h1f
            have hbl : ¬ 65536 < nl.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using h2f
            have hbe : ¬ 65536 < ne.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using h3f
            have hbd : ¬ 65536 < nd.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using h4f
            rw [List.drop_zero] at hu1Eq
            exact hnot ⟨hlenGe, nn32.toNat, nl32.toNat, ne32.toNat, nd32.toNat, _, _, _, _, _,
              hu1Eq, hu2Eq, hu3Eq, hu4Eq, hu5Eq, by omega, by omega, by omega, by omega⟩
        dsimp only [Fst] at hm7; unfold sfCursorMem lkSfDecTablesMem at hm7
        obtain ⟨Rerr, hm7Err⟩ : ∃ Rerr, (cell (t := i32) (stRaw + 24#64) 0#32 ⋆ Rerr) m7 :=
          ⟨_, by framecalc using hm7⟩
        have hKeep7 : ∃ _ : Unit, _ := ⟨(), hm7⟩
        have hKeepErr : ∃ _ : Unit, _ := ⟨(), hm7Err⟩; clear hm7 hm7Err
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jerr, ⟨⟩⟩ ⟨hJerr, _⟩; dsimp only [Blocks.get] at hJerr
          have hFail : _Jerr () m7 := by
            rcases hKeep7 with ⟨_, hm7⟩; clear hKeepErr; apply hJerr
            have hreg := cursor_tables_to_region80 (p := stRaw) (m := m7)
              (R := M.inv rt st1 E.roots ⋆ M.rawSlack stRaw 80 tokSt ⋆ bytes inPtr E.bs ⋆
                cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
              (by unfold sfCursorMem lkSfDecTablesMem; framecalc using hm7)
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨st1, E.roots, 80, tokSt,
                bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R,
                hliveSt, by framecalc using hreg, fun stF mF hpF hmF => ?_⟩
              sym => fsteps; ftactic =>
                exact E.herr 13#32 stF bagEmpty mF (by decide)
                  ⟨fun q v hq hd => hpF.1 q v hq (hp1.1 q v hq hd),
                   fun q sz tk hl => hpF.2 q sz tk (hneSt q sz tk hl) (hp1.2 q sz tk hl)⟩
                  (by rw [bagAdd_empty_left]; framecalc using hmF)
          clear hJerr hKeep7; rcases hKeepErr with ⟨_, hm7Err⟩
          by_cases hmg : magic ≠ 0x46534B4C#32; · sym => fsteps
          have hmgEq : magic = 0x46534B4C#32 := Classical.not_not.mp hmg; subst hmgEq
          by_cases h1 : (65536#64 : BitVec 64).ult nn = true; · sym => fsteps
          have h1f := Bool.eq_false_iff.mpr h1
          by_cases h2 : (65536#64 : BitVec 64).ult nl = true; · sym => fsteps
          have h2f := Bool.eq_false_iff.mpr h2
          by_cases h3 : (65536#64 : BitVec 64).ult ne = true; · sym => fsteps
          have h3f := Bool.eq_false_iff.mpr h3
          have h4 : (65536#64 : BitVec 64).ult nd = true := by
            rcases hbadH with h | h | h | h | h <;> first | exact h | contradiction
          sym => fsteps

private theorem dec_file_decl_loop_init {M : DecodeModel}
    {rt inPtr outD outN stRaw np nn lp nl ep ne dp nd : BitVec 64} {bs : List UInt8}
    {pos8 : Nat} {tokSt : M.RawTok} {PN PL PE PD R : Mem 64 → Prop} {stD st8 : M.St}
    {roots : Bag} {nps6 lps7 eps8 : List (BitVec 64)} {nvs : Array LkName} {evs : Array LkExpr}
    {m8 : Mem 64} (hpos8 : pos8 ≤ bs.length) (hp8 : M.PreservesRoots stD st8 roots)
    (htdN8 : TableDen M st8 nps6 nvs LkDecVal.name)
    (htdE8 : TableDen M st8 eps8 evs LkDecVal.expr)
    (hm8 : decFileArrMem M rt inPtr outD outN stRaw np nn lp nl ep ne dp bs tokSt PN PL PE PD R
      st8 (bagAdd (bagOfNzList eps8) (bagAdd (bagOfNzList lps7)
        (bagAdd (bagOfNzList nps6) roots))) pos8 0#32 nps6 lps7 eps8
      (List.replicate nd.toNat 0#64) m8) :
    decFileDeclLoopInv M rt inPtr outD outN stRaw np nn lp nl ep ne dp nd bs pos8 tokSt
      PN PL PE PD R stD roots nps6 lps7 eps8 nvs evs 0#64 m8 :=
  ⟨st8, pos8, List.replicate nd.toNat 0#64, #[], Nat.zero_le _, hpos8, List.length_replicate, rfl,
    hp8, htdN8, htdE8, TableDen.init M st8 nd.toNat LkDecVal.decl, rfl, by
      rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; exact hm8⟩

private structure DecFileNInv {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} (E : DecFileCtx M rt inPtr outD outN m Q)
    (stRaw nn nl ne : BitVec 64) (pos5 : Nat) (tokSt : M.RawTok)
    (np : BitVec 64) (tokN : Option M.RawTok) (stN : M.St) (mN : Mem 64) : Prop where
  hp : M.PreservesRoots E.st stN E.roots
  hliveSt : M.rawLive stN stRaw 80 tokSt
  hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ np
  hneStN : np ≠ 0#64 → stRaw ≠ np
  hm : (M.inv rt stN E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
      (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn 0#64 nl 0#64 ne ⋆
    M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stN np (List.replicate nn.toNat 0#64) tokN ⋆
    bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R) mN

private structure DecFileLInv {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} (E : DecFileCtx M rt inPtr outD outN m Q)
    (stRaw np nn nl ne : BitVec 64) (pos5 : Nat) (tokSt : M.RawTok) (tokN : Option M.RawTok)
    (lp : BitVec 64) (tokL : Option M.RawTok) (stL : M.St) (mL : Mem 64) : Prop where
  hp : M.PreservesRoots E.st stL E.roots
  hliveSt : M.rawLive stL stRaw 80 tokSt
  hneL : lp ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ lp
  hneStL : lp ≠ 0#64 → stRaw ≠ lp
  hneNL : np ≠ 0#64 → lp ≠ 0#64 → np ≠ lp
  hm : (M.inv rt stL E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
      (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆
    M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stL np (List.replicate nn.toNat 0#64) tokN ⋆
    optRawArray64 M stL lp (List.replicate nl.toNat 0#64) tokL ⋆
    bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R) mL

private structure DecFileEInv {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} (E : DecFileCtx M rt inPtr outD outN m Q)
    (stRaw np nn lp nl ne : BitVec 64) (pos5 : Nat) (tokSt : M.RawTok)
    (tokN tokL : Option M.RawTok) (ep : BitVec 64) (tokE : Option M.RawTok)
    (stE : M.St) (mE : Mem 64) : Prop where
  hp : M.PreservesRoots E.st stE E.roots
  hliveSt : M.rawLive stE stRaw 80 tokSt
  hneE : ep ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ ep
  hneStE : ep ≠ 0#64 → stRaw ≠ ep
  hneNE : np ≠ 0#64 → ep ≠ 0#64 → np ≠ ep
  hneLE : lp ≠ 0#64 → ep ≠ 0#64 → lp ≠ ep
  hm : (M.inv rt stE E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
      (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
    M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stE np (List.replicate nn.toNat 0#64) tokN ⋆
    optRawArray64 M stE lp (List.replicate nl.toNat 0#64) tokL ⋆
    optRawArray64 M stE ep (List.replicate ne.toNat 0#64) tokE ⋆
    bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R) mE

private structure DecFileDInv {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} (E : DecFileCtx M rt inPtr outD outN m Q)
    (stRaw np nn lp nl ep ne nd : BitVec 64) (pos5 : Nat) (tokSt : M.RawTok)
    (tokN tokL tokE : Option M.RawTok) (dp : BitVec 64) (tokD : Option M.RawTok)
    (stD : M.St) (mD : Mem 64) : Prop where
  hp : M.PreservesRoots E.st stD E.roots
  hliveSt : M.rawLive stD stRaw 80 tokSt
  hneD : dp ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ dp
  hneDN : dp ≠ 0#64 → np ≠ 0#64 → dp ≠ np
  hneDL : dp ≠ 0#64 → lp ≠ 0#64 → dp ≠ lp
  hneDE : dp ≠ 0#64 → ep ≠ 0#64 → dp ≠ ep
  hneDSt : dp ≠ 0#64 → dp ≠ stRaw
  hm : (M.inv rt stD E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
      (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
    M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stD np (List.replicate nn.toNat 0#64) tokN ⋆
    optRawArray64 M stD lp (List.replicate nl.toNat 0#64) tokL ⋆
    optRawArray64 M stD ep (List.replicate ne.toNat 0#64) tokE ⋆
    optRawArray64 M stD dp (List.replicate nd.toNat 0#64) tokD ⋆
    bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R) mD

private theorem dec_file_alloc_d_ok {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} {E : DecFileCtx M rt inPtr outD outN m Q}
    {stRaw np nn lp nl ep ne dp nd : BitVec 64} {pos5 : Nat} {tokSt : M.RawTok}
    {tokN tokL tokE : Option M.RawTok} {tokD : M.RawTok} {stE stD : M.St} {mE mD : Mem 64}
    (SE : DecFileEInv E stRaw np nn lp nl ne pos5 tokSt tokN tokL ep tokE stE mE)
    (hpD : M.PreservesRoots stE stD E.roots)
    (hneD : ∀ q sz tk, M.rawLive stE q sz tk → q ≠ dp)
    (hmD : (M.inv rt stD E.roots ⋆ optRawArray64 M stD dp (List.replicate nd.toNat 0#64) (some tokD)
      ⋆ (sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length) (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆
        lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
        optRawArray64 M stE np (List.replicate nn.toNat 0#64) tokN ⋆
        optRawArray64 M stE lp (List.replicate nl.toNat 0#64) tokL ⋆
        optRawArray64 M stE ep (List.replicate ne.toNat 0#64) tokE ⋆
        bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)) mD) :
    DecFileDInv E stRaw np nn lp nl ep ne nd pos5 tokSt tokN tokL tokE dp (some tokD) stD mD := by
  have hmE := SE.hm
  have h1 := optRawArray64_preserve (st' := stD) (fun t hl => hpD.2 np _ t hl) (m := mD) (R := _)
    (by framecalc using hmD)
  have h2 := optRawArray64_preserve (st' := stD) (fun t hl => hpD.2 lp _ t hl) (m := mD) (R := _)
    (by framecalc using h1)
  have h3 := optRawArray64_preserve (st' := stD) (fun t hl => hpD.2 ep _ t hl) (m := mD) (R := _)
    (by framecalc using h2)
  exact ⟨SE.hp.trans hpD, hpD.2 stRaw _ tokSt SE.hliveSt,
    fun _ q sz tk hl => hneD q sz tk (SE.hp.2 q sz tk hl),
    fun _ h => (decode_file_opt_ne_of_fresh (p := np) (n := nn.toNat) (tok := tokN) (m := mE)
      (R := M.inv rt stE E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
        M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stE lp (List.replicate nl.toNat 0#64) tokL ⋆
        optRawArray64 M stE ep (List.replicate ne.toNat 0#64) tokE ⋆
        bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
      (by framecalc using hmE) hneD h).symm,
    fun _ h => (decode_file_opt_ne_of_fresh (p := lp) (n := nl.toNat) (tok := tokL) (m := mE)
      (R := M.inv rt stE E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
        M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stE np (List.replicate nn.toNat 0#64) tokN ⋆
        optRawArray64 M stE ep (List.replicate ne.toNat 0#64) tokE ⋆
        bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
      (by framecalc using hmE) hneD h).symm,
    fun _ h => (decode_file_opt_ne_of_fresh (p := ep) (n := ne.toNat) (tok := tokE) (m := mE)
      (R := M.inv rt stE E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
        M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stE np (List.replicate nn.toNat 0#64) tokN ⋆
        optRawArray64 M stE lp (List.replicate nl.toNat 0#64) tokL ⋆
        bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
      (by framecalc using hmE) hneD h).symm,
    fun _ => (hneD stRaw 80 tokSt SE.hliveSt).symm, by framecalc using h3⟩

private theorem dec_file_alloc_d_zero {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} {E : DecFileCtx M rt inPtr outD outN m Q}
    {stRaw np nn lp nl ep ne nd : BitVec 64} {pos5 : Nat} {tokSt : M.RawTok}
    {tokN tokL tokE : Option M.RawTok} {stE : M.St} {mE : Mem 64}
    (SE : DecFileEInv E stRaw np nn lp nl ne pos5 tokSt tokN tokL ep tokE stE mE)
    (hnd0 : nd = 0#64) :
    DecFileDInv E stRaw np nn lp nl ep ne nd pos5 tokSt tokN tokL tokE 0#64 none stE mE := by
  have hmD0 := optRawArray64_nil M stE (m := mE) SE.hm
  exact ⟨SE.hp, SE.hliveSt, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h,
    fun h => absurd rfl h, fun h => absurd rfl h,
    by simp only [hnd0, BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero]
       framecalc using hmD0⟩

private theorem dec_file_alloc_e_ok {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} {E : DecFileCtx M rt inPtr outD outN m Q}
    {stRaw np nn lp nl ep ne : BitVec 64} {pos5 : Nat} {tokSt : M.RawTok}
    {tokN tokL : Option M.RawTok} {tokE : M.RawTok} {stL stE : M.St} {mL mE2 : Mem 64}
    (SL : DecFileLInv E stRaw np nn nl ne pos5 tokSt tokN lp tokL stL mL)
    (hpE : M.PreservesRoots stL stE E.roots)
    (hneE : ∀ q sz tk, M.rawLive stL q sz tk → q ≠ ep)
    (hmE2 : (M.inv rt stE E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stE np (List.replicate nn.toNat 0#64) tokN ⋆
      optRawArray64 M stE lp (List.replicate nl.toNat 0#64) tokL ⋆
      optRawArray64 M stE ep (List.replicate ne.toNat 0#64) (some tokE) ⋆
      bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R) mE2) :
    DecFileEInv E stRaw np nn lp nl ne pos5 tokSt tokN tokL ep (some tokE) stE mE2 := by
  have hmL := SL.hm
  exact ⟨SL.hp.trans hpE, hpE.2 stRaw _ tokSt SL.hliveSt,
    fun _ q sz tk hl => hneE q sz tk (SL.hp.2 q sz tk hl),
    fun _ => hneE stRaw 80 tokSt SL.hliveSt,
    fun h _ => decode_file_opt_ne_of_fresh (p := np) (n := nn.toNat) (tok := tokN) (m := mL)
      (R := M.inv rt stL E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆
        M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stL lp (List.replicate nl.toNat 0#64) tokL ⋆
        bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
      (by framecalc using hmL) hneE h,
    fun h _ => decode_file_opt_ne_of_fresh (p := lp) (n := nl.toNat) (tok := tokL) (m := mL)
      (R := M.inv rt stL E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆
        M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stL np (List.replicate nn.toNat 0#64) tokN ⋆
        bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
      (by framecalc using hmL) hneE h, hmE2⟩

private theorem dec_file_alloc_e_zero {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} {E : DecFileCtx M rt inPtr outD outN m Q}
    {stRaw np nn lp nl ne : BitVec 64} {pos5 : Nat} {tokSt : M.RawTok}
    {tokN tokL : Option M.RawTok} {stL : M.St} {mL : Mem 64}
    (SL : DecFileLInv E stRaw np nn nl ne pos5 tokSt tokN lp tokL stL mL)
    (hne0 : ne = 0#64) :
    DecFileEInv E stRaw np nn lp nl ne pos5 tokSt tokN tokL 0#64 none stL mL := by
  have hmE0 := optRawArray64_nil M stL (m := mL) SL.hm
  exact ⟨SL.hp, SL.hliveSt, fun h => absurd rfl h, fun h => absurd rfl h, fun _ h => absurd rfl h,
    fun _ h => absurd rfl h,
    by simp only [hne0, BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero]
       framecalc using hmE0⟩

private theorem dec_file_alloc_l_ok {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} {E : DecFileCtx M rt inPtr outD outN m Q}
    {stRaw np nn lp nl ne : BitVec 64} {pos5 : Nat} {tokSt : M.RawTok}
    {tokN : Option M.RawTok} {tokL : M.RawTok} {stN stL : M.St} {mN mL2 : Mem 64}
    (SN : DecFileNInv E stRaw nn nl ne pos5 tokSt np tokN stN mN)
    (hpL : M.PreservesRoots stN stL E.roots)
    (hneL : ∀ q sz tk, M.rawLive stN q sz tk → q ≠ lp)
    (hmL2 : (M.inv rt stL E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆
      M.rawSlack stRaw 80 tokSt ⋆ optRawArray64 M stL np (List.replicate nn.toNat 0#64) tokN ⋆
      optRawArray64 M stL lp (List.replicate nl.toNat 0#64) (some tokL) ⋆
      bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R) mL2) :
    DecFileLInv E stRaw np nn nl ne pos5 tokSt tokN lp (some tokL) stL mL2 := by
  have hmN := SN.hm
  exact ⟨SN.hp.trans hpL, hpL.2 stRaw _ tokSt SN.hliveSt,
    fun _ q sz tk hl => hneL q sz tk (SN.hp.2 q sz tk hl),
    fun _ => hneL stRaw 80 tokSt SN.hliveSt,
    fun h _ => decode_file_opt_ne_of_fresh (p := np) (n := nn.toNat) (tok := tokN) (m := mN)
      (R := M.inv rt stN E.roots ⋆ sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
        (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆ lkSfDecTablesMem (stRaw + 32#64) np nn 0#64 nl 0#64 ne ⋆
        M.rawSlack stRaw 80 tokSt ⋆ bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
      (by framecalc using hmN) hneL h, hmL2⟩

private theorem dec_file_alloc_l_zero {M : DecodeModel} {rt inPtr outD outN : BitVec 64}
    {m : Mem 64} {Q : Post [i32]} {E : DecFileCtx M rt inPtr outD outN m Q}
    {stRaw np nn nl ne : BitVec 64} {pos5 : Nat} {tokSt : M.RawTok}
    {tokN : Option M.RawTok} {stN : M.St} {mN : Mem 64}
    (SN : DecFileNInv E stRaw nn nl ne pos5 tokSt np tokN stN mN) (hnl0 : nl = 0#64) :
    DecFileLInv E stRaw np nn nl ne pos5 tokSt tokN 0#64 none stN mN := by
  have hmL0 := optRawArray64_nil M stN (m := mN) SN.hm
  exact ⟨SN.hp, SN.hliveSt, fun h => absurd rfl h, fun h => absurd rfl h, fun _ h => absurd rfl h,
    by simp only [hnl0, BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero]
       framecalc using hmL0⟩

private theorem dec_file_ok2_of {M : DecodeModel} {bs : List UInt8} {pos5 pos6 pos7 : Nat}
    {nn nl : BitVec 64} {st6 st7 : M.St} {nps6 lps7 : List (BitVec 64)} {nvs : Array LkName}
    {roots ex7 : Bag} {err7 : BitVec 32} (hszN6 : nvs.size = nn.toNat)
    (htdN6 : TableDen M st6 nps6 nvs LkDecVal.name)
    (hdN : univDecNamesAux nn.toNat #[] (bs.drop pos5) = some (nvs, bs.drop pos6))
    (hp7 : M.PreservesRoots st6 st7 (bagAdd (bagOfNzList nps6) roots))
    (hok2 : err7 = 0#32 ∧ ex7 = bagEmpty ∧ ∃ lvs, lvs.size = nl.toNat ∧
      TableDen M st7 lps7 lvs LkDecVal.level ∧
      univDecLevelsAux nvs nl.toNat #[] (bs.drop pos6) = some (lvs, bs.drop pos7)) :
    DecFileOk2 M bs pos5 pos6 pos7 nn nl st7 nps6 lps7 err7 ex7 := by
  obtain ⟨he70, hex7, lvs, hszL7, htdL7, hdL⟩ := hok2
  exact ⟨he70, hex7, nvs, lvs, hszN6, hszL7,
    htdN6.preserve (fun _ h => bagAdd_pos_left h) hp7.1, htdL7, hdN, hdL⟩

private theorem dec_file_ok3_of {M : DecodeModel} {bs : List UInt8} {pos5 pos6 pos7 pos8 : Nat}
    {nn nl ne : BitVec 64} {st7 st8 : M.St} {nps6 lps7 eps8 : List (BitVec 64)}
    {nvs : Array LkName} {lvs : Array LkLevel} {roots ex8 : Bag} {err8 : BitVec 32}
    (hszN7 : nvs.size = nn.toNat) (hszL7 : lvs.size = nl.toNat)
    (htdN7 : TableDen M st7 nps6 nvs LkDecVal.name)
    (htdL7 : TableDen M st7 lps7 lvs LkDecVal.level)
    (hdN : univDecNamesAux nn.toNat #[] (bs.drop pos5) = some (nvs, bs.drop pos6))
    (hdL : univDecLevelsAux nvs nl.toNat #[] (bs.drop pos6) = some (lvs, bs.drop pos7))
    (hp8 : M.PreservesRoots st7 st8 (bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6) roots)))
    (hok3 : err8 = 0#32 ∧ ex8 = bagEmpty ∧ ∃ evs, evs.size = ne.toNat ∧
      TableDen M st8 eps8 evs LkDecVal.expr ∧
      univDecExprsAux nvs lvs ne.toNat #[] (bs.drop pos7) = some (evs, bs.drop pos8)) :
    DecFileOk3 M bs pos5 pos6 pos7 pos8 nn nl ne st8 nps6 lps7 eps8 err8 ex8 := by
  obtain ⟨he80, hex8, evs, hszE8, htdE8, hdE⟩ := hok3
  exact ⟨he80, hex8, nvs, lvs, evs, hszN7, hszL7, hszE8,
    htdN7.preserve (fun _ h => bagAdd_pos_right (bagAdd_pos_left h)) hp8.1,
    htdL7.preserve (fun _ h => bagAdd_pos_left h) hp8.1, htdE8, hdN, hdL, hdE⟩

private abbrev decFilePostAllocExpr (rt outD outN stRaw nn nl ne nd declsPtr : BitVec 64) :
    Expr Val Cont [i32] :=
  Expr.load i64 (Arg.var (stRaw + 32#64)) fun ld =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_sf_dec_names"
      (Arg.var rt, Arg.var stRaw, Arg.var ld, Arg.var nn, ())
      fun (p43, ()) =>
      Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (p44, ()) =>
        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (p45, ()) =>
          Expr.group (sig := [[i32, i64]]) (fun _ => Blocks.cons (fun (p46, _, ()) =>
            Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun (p47, ()) =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var stRaw, Arg.imm 24, ()) } fun (p48, ()) =>
                Expr.load i32 (Arg.var p48) fun ld =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var (stRaw + 32#64), Arg.imm 32, ()) } fun (p49, ()) =>
                    Expr.load i64 (Arg.var p49) fun ld1 =>
                      Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                        (Arg.var rt, Arg.var ld1, Arg.var ne, ())
                        fun _ =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (stRaw + 32#64), Arg.imm 16, ()) }
                          fun (p51, ()) =>
                          Expr.load i64 (Arg.var p51) fun ld2 =>
                            Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                              (Arg.var rt, Arg.var ld2, Arg.var nl, ()) fun _ =>
                              Expr.load i64 (Arg.var (stRaw + 32#64)) fun ld3 =>
                                Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                                  (Arg.var rt, Arg.var ld3, Arg.var nn, ()) fun _ =>
                                  Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                    (Arg.var rt, Arg.var stRaw, ()) fun _ =>
                                    Expr.let_ { sig := [i32, i32],
                                                code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                                args := (Arg.var p47, Arg.imm 0, ()) }
                                      fun (p55, ()) =>
                                      Expr.jnz (Arg.var p55)
                                        (Expr.call (as := [i64, i64, i64]) (bs := [])
                                          "lk_sf_free_obj_array"
                                          (Arg.var rt, Arg.var declsPtr, Arg.var nd, ()) fun _ =>
                                          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons
                                            (fun (p, ()) => Expr.ret (Arg.var p, ())) Blocks.nil)
                                            fun (j, ()) =>
                                            Expr.let_ { sig := [i32, i32],
                                                        code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                                          (by decide),
                                                        args := (Arg.var ld, Arg.imm 2, ()) }
                                              fun (p, ()) =>
                                              Expr.jnz (Arg.var p)
                                                (Expr.jump j (Arg.imm (t := i32) 15, ()))
                                                (Expr.jump j (Arg.imm (t := i32) 13, ())))
                                        (Expr.store (t := i64) (Arg.var declsPtr) (Arg.var outD)
                                          (Expr.store (t := i64) (Arg.var nd) (Arg.var outN)
                                            (Expr.ret (Arg.imm (t := i32) 0, ())))))
              Blocks.nil) fun (j, ()) =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                          args := (Arg.var p46, Arg.imm 0, ()) } fun (p, ()) =>
                Expr.jnz (Arg.var p)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var stRaw, Arg.imm 16, ()) } fun (p, ()) =>
                    Expr.load i64 (Arg.var p) fun ld =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var stRaw, Arg.imm 8, ()) } fun (p, ()) =>
                        Expr.load i64 (Arg.var p) fun ld1 =>
                          Expr.let_ { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                                      args := (Arg.var ld, Arg.var ld1, ()) } fun (p, ()) =>
                            Expr.jnz (Arg.var p)
                              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var stRaw, Arg.imm 24, ()) } fun (p, ()) =>
                                Expr.store (t := i32) (Arg.imm 1) (Arg.var p)
                                  (Expr.jump j (Arg.imm (t := i32) 0, ())))
                              (Expr.jump j (Arg.var p46, ())))
                  (Expr.jump j (Arg.var p46, ())))
            Blocks.nil) fun (j, ()) =>
            Expr.group (sig := [[i64]]) (fun (j1, ()) => Blocks.cons (fun (p46, ()) =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                          args := (Arg.var p45, Arg.imm 0, ()) } fun (p47, ()) =>
                Expr.jnz (Arg.var p47)
                  (Expr.let_ { sig := [i64, i64],
                               code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                               args := (Arg.var p46, Arg.var nd, ()) } fun (p48, ()) =>
                    Expr.jnz (Arg.var p48)
                      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lk_sf_dec_decl_one"
                        (Arg.var rt, Arg.var stRaw, Arg.var (stRaw + 32#64), ()) fun (p, ()) =>
                        Expr.let_ { sig := [i64, i64],
                                    code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                    args := (Arg.var p, Arg.imm 0, ()) } fun (p49, ()) =>
                          Expr.jnz (Arg.var p49)
                            (Expr.jump j (Arg.imm (t := i32) 0, Arg.var p46, ()))
                            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var p46, Arg.imm 8, ()) } fun (p50, ()) =>
                              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var declsPtr, Arg.var p50, ()) }
                                fun (p51, ()) =>
                                Expr.store (t := i64) (Arg.var p) (Arg.var p51)
                                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (Arg.var p46, Arg.imm 1, ()) }
                                    fun (p, ()) => Expr.jump j1 (Arg.var p, ()))))
                      (Expr.jump j (Arg.var p45, Arg.var p46, ())))
                  (Expr.jump j (Arg.var p45, Arg.var p46, ())))
              Blocks.nil) fun (j1, ()) => Expr.jump j1 (Arg.imm (t := i64) 0, ()))
          Blocks.nil) fun (j, ()) =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                      args := (Arg.var p44, Arg.imm 0, ()) } fun (p45, ()) =>
            Expr.jnz (Arg.var p45)
              (Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_sf_dec_exprs"
                (Arg.var rt, Arg.var stRaw, Arg.var (stRaw + 32#64), ()) fun (p, ()) =>
                Expr.jump j (Arg.var p, ()))
              (Expr.jump j (Arg.var p44, ())))
        Blocks.nil) fun (j, ()) =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                    args := (Arg.var p43, Arg.imm 0, ()) } fun (p44, ()) =>
          Expr.jnz (Arg.var p44)
            (Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_sf_dec_levels"
              (Arg.var rt, Arg.var stRaw, Arg.var (stRaw + 32#64), ()) fun (p, ()) =>
              Expr.jump j (Arg.var p, ()))
            (Expr.jump j (Arg.var p43, ()))

private theorem dec_file_post_alloc_wp {M : DecodeModel} {Γ : Env}
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M))
    (hDecNames : Γ.Has "lk_sf_dec_names" (univDecNamesSpec M))
    (hDecLevels : Γ.Has "lk_sf_dec_levels" (univDecLevelsSpec M))
    (hDecExprs : Γ.Has "lk_sf_dec_exprs" (univDecExprsSpec M))
    (hDecDeclOne : Γ.Has "lk_sf_dec_decl_one" (univDecDeclOneSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt inPtr outD outN stRaw namesPtr nn levelsPtr nl exprsPtr ne declsPtr nd : BitVec 64}
    {nn32 nl32 ne32 nd32 : BitVec 32} {pos5 : Nat}
    {tokSt : M.RawTok} {tokN tokL tokE tokD : Option M.RawTok}
    {stN stL stE stD : M.St} {m mN mL mE mD : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : DecFileCtx M rt inPtr outD outN m Q)
    (hlenGe : 20 ≤ E.bs.length)
    (hu1Eq : univDecU32 E.bs = some ((0x46534B4C#32 : BitVec 32).toNat, E.bs.drop 4))
    (hu2Eq : univDecU32 (E.bs.drop 4) = some (nn32.toNat, E.bs.drop 8))
    (hu3Eq : univDecU32 (E.bs.drop 8) = some (nl32.toNat, E.bs.drop 12))
    (hu4Eq : univDecU32 (E.bs.drop 12) = some (ne32.toNat, E.bs.drop 16))
    (hu5Eq : univDecU32 (E.bs.drop 16) = some (nd32.toNat, E.bs.drop pos5))
    (hnnNat : nn.toNat = nn32.toNat) (hnlNat : nl.toNat = nl32.toNat)
    (hneNat : ne.toNat = ne32.toNat) (hndNat : nd.toNat = nd32.toNat)
    (hbn : nn.toNat ≤ 65536) (hbl : nl.toNat ≤ 65536)
    (hbe : ne.toNat ≤ 65536) (hbd : nd.toNat ≤ 65536)
    (hpos5 : pos5 ≤ E.bs.length)
    (hneSt : ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ stRaw)
    (SN : DecFileNInv E stRaw nn nl ne pos5 tokSt namesPtr tokN stN mN)
    (SL : DecFileLInv E stRaw namesPtr nn nl ne pos5 tokSt tokN levelsPtr tokL stL mL)
    (SE : DecFileEInv E stRaw namesPtr nn levelsPtr nl ne pos5 tokSt tokN tokL exprsPtr tokE stE mE)
    (SD : DecFileDInv E stRaw namesPtr nn levelsPtr nl exprsPtr ne nd pos5 tokSt tokN tokL tokE
      declsPtr tokD stD mD) :
    wp Γ Q X (decFilePostAllocExpr rt outD outN stRaw nn nl ne nd declsPtr) mD := by
  have hrt := E.hrt
  have hmD := SD.hm
  obtain ⟨PN, PL, PE, PD, hmD', hPackN, hPackL, hPackE, hPackD⟩ :=
    decode_file_unpack4 (m := mD) (by framecalc using hmD)
  clear hmD
  let AM := decFileArrMem M rt inPtr outD outN stRaw namesPtr nn
    levelsPtr nl exprsPtr ne declsPtr E.bs tokSt PN PL PE PD E.R
  obtain ⟨Rnp, hmNp⟩ : ∃ Rnp, (cell64 (stRaw + 32#64) namesPtr ⋆ Rnp) mD := by
    unfold lkSfDecTablesMem at hmD'; exact ⟨_, by framecalc using hmD'⟩
  sym => fsteps_nogrp; ftactic =>
    clear hmNp
    refine sf_wp_call_m hDecNames (univDecNamesSpec_mono M) ?_ (fun _ _ h => h)
    refine ⟨inPtr, E.bs, pos5, 0#32, stD, E.roots, _, hpos5, E.hfit,
      by dsimp only [Arg.val, Prod.fst]; change nn.toNat * 8 < 2 ^ 64; omega,
      by framecalc using hmD',
      fun ok1 pos6 err6 st6 nps6 ex6 m6 hpos6 hlenN6 hp6 hm6 hok1 => ?_⟩
    clear hmD'; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jok1, ⟨⟩⟩ ⟨hJok1, _⟩; dsimp only [Blocks.get] at hJok1
      have hAfterLvls (ok2 : BitVec 32) (pos7 : Nat) (err7 : BitVec 32)
          (st7 : M.St) (lps7 : List (BitVec 64)) (ex7 : Bag) (m7 : Mem 64)
          (hpos7 : pos7 ≤ E.bs.length) (hlenL7 : lps7.length = nl.toNat)
          (hp7 : M.PreservesRoots stD st7 E.roots)
          (hm7 : AM st7 (bagAdd ex7 (bagAdd (bagOfNzList lps7)
              (bagAdd (bagOfNzList nps6) E.roots))) pos7 err7 nps6 lps7
            (List.replicate ne.toNat 0#64) (List.replicate nd.toNat 0#64) m7)
          (hOk2 : ok2 ≠ 0#32 → DecFileOk2 M E.bs pos5 pos6 pos7 nn nl st7
            nps6 lps7 err7 ex7) : _Jok1 (ok2, ()) m7 := by
        apply hJok1; clear hJok1; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jok2, ⟨⟩⟩ ⟨hJok2, _⟩; dsimp only [Blocks.get] at hJok2
          have hAfterExprs (ok3 : BitVec 32) (pos8 : Nat) (err8 : BitVec 32)
              (st8 : M.St) (eps8 : List (BitVec 64)) (ex8 : Bag) (m8 : Mem 64)
              (hpos8 : pos8 ≤ E.bs.length) (hlenE8 : eps8.length = ne.toNat)
              (hp8 : M.PreservesRoots stD st8 E.roots)
              (hm8 : AM st8 (bagAdd ex8 (bagAdd (bagOfNzList eps8)
                  (bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6)
                    E.roots)))) pos8 err8 nps6 lps7 eps8
                (List.replicate nd.toNat 0#64) m8)
              (hOk3 : ok3 ≠ 0#32 → DecFileOk3 M E.bs pos5 pos6 pos7 pos8
                nn nl ne st8 nps6 lps7 eps8 err8 ex8) :
              _Jok2 (ok3, ()) m8 := by
            apply hJok2; clear hJok2; sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jloop, ⟨⟩⟩ ⟨hJloop, _⟩; dsimp only [Blocks.get] at hJloop
              have hExitLoop (okF : BitVec 32) (diF : BitVec 64) (pos9 : Nat)
                  (err9 : BitVec 32) (st9 : M.St) (dps9 : List (BitVec 64))
                  (ex9 : Bag) (m9 : Mem 64) (hpos9 : pos9 ≤ E.bs.length)
                  (hlenD9 : dps9.length = nd.toNat)
                  (hp9 : M.PreservesRoots stD st9 E.roots)
                  (hm9 : AM st9 (bagAdd ex9 (bagAdd (bagOfNzList dps9)
                      (bagAdd (bagOfNzList eps8) (bagAdd (bagOfNzList lps7)
                        (bagAdd (bagOfNzList nps6) E.roots))))) pos9 err9
                    nps6 lps7 eps8 dps9 m9)
                  (hOk9 : okF ≠ 0#32 → DecFileOk9 M E.bs pos5 pos6 pos7 pos8
                    pos9 nn nl ne nd st9 dps9) :
                  _Jloop (okF, diF, ()) m9 := by
                apply hJloop; clear hJloop; sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jpos, ⟨⟩⟩ ⟨hJpos, _⟩
                  dsimp only [Blocks.get] at hJpos
                  have hRunClean (okZ errZ : BitVec 32) (mZ : Mem 64)
                      (hmZ : AM st9 (bagAdd ex9 (bagAdd (bagOfNzList dps9)
                          (bagAdd (bagOfNzList eps8) (bagAdd
                            (bagOfNzList lps7) (bagAdd (bagOfNzList nps6)
                              E.roots))))) pos9 errZ nps6 lps7 eps8 dps9 mZ)
                      (hOkZ : okZ ≠ 0#32 → okF ≠ 0#32 ∧ pos9 = E.bs.length) :
                      _Jpos (okZ, ()) mZ := by
                    apply hJpos; clear hJpos
                    have hcSpec := decode_file_run_clean_cps hrt hlenGe
                      (by rw [List.drop_zero]; exact hu1Eq)
                      (by rw [← hnnNat] at hu2Eq; exact hu2Eq)
                      (by rw [← hnlNat] at hu3Eq; exact hu3Eq)
                      (by rw [← hneNat] at hu4Eq; exact hu4Eq)
                      (by rw [← hndNat] at hu5Eq; exact hu5Eq)
                      hbn hbl hbe hbd hlenN6 hlenL7 hlenE8 hlenD9 SD.hp hp9
                      SD.hliveSt hneSt SN.hneN SL.hneL SE.hneE SD.hneD
                      SN.hneStN SL.hneStL SE.hneStE SL.hneNL SE.hneNE
                      SE.hneLE SD.hneDN SD.hneDL SD.hneDE SD.hneDSt hPackN
                      hPackL hPackE hPackD hmZ
                      (fun h => let ⟨a, b⟩ := hOkZ h; ⟨b, hOk9 a⟩)
                      E.herr E.hok
                    obtain ⟨Rlk, hmLk⟩ : ∃ Rlk,
                        (cell (t := i32) (stRaw + 24#64) errZ ⋆
                         cell64 (stRaw + 64#64) exprsPtr ⋆ Rlk) mZ := by
                      dsimp only [AM, decFileArrMem] at hmZ
                      unfold sfCursorMem lkSfDecTablesMem at hmZ
                      exact ⟨_, by framecalc using hmZ⟩
                    sym => fsteps_nogrp; ftactic =>
                      clear hmLk hmZ
                      refine sf_wp_call_m hFreeArr
                        (univFreeObjArraySpec_mono M) hcSpec
                        fun () _ ⟨⟨_, hLp⟩, hA⟩ => ?_
                      sym => fsteps_nogrp; ftactic =>
                        clear hLp
                        refine sf_wp_call_m hFreeArr
                          (univFreeObjArraySpec_mono M) hA
                          fun () _ ⟨⟨_, hNp⟩, hB'⟩ => ?_
                        sym => fsteps_nogrp; ftactic =>
                          clear hNp
                          refine sf_wp_call_m hFreeArr
                            (univFreeObjArraySpec_mono M) hB' fun () _ hC => ?_
                          sym => fsteps_nogrp; ftactic =>
                            refine sf_wp_call_m hB.hFree
                              (mheapFreeObjSpec_mono M) hC fun () _ hD' => ?_
                            by_cases hz : okZ = 0#32
                            · rw [ite_eq_left hz] at hD'; subst hz
                              sym => fsteps_nogrp; ftactic =>
                                refine sf_wp_call_m hFreeArr
                                  (univFreeObjArraySpec_mono M) hD'
                                  fun () _ hE' => ?_
                                by_cases he2 : errZ = 2#32
                                · rw [ite_eq_left he2] at hE'; subst he2
                                  sym => fsteps
                                · rw [ite_eq_right he2] at hE'; sym => fsteps
                            · rw [ite_eq_right hz] at hD'
                              rcases hD' with ⟨o1, o2, Ro, hmD'', hkD⟩
                              sym => fsteps_nogrp; ftactic => framecalc
                  clear hJpos
                  by_cases hokF0 : okF = 0#32
                  · subst hokF0
                    have hgo := hRunClean 0#32 err9 m9 hm9
                      (fun h => absurd rfl h)
                    clear hRunClean; sym => fsteps
                  · by_cases hposEq : pos9 = E.bs.length
                    · subst hposEq
                      have hgo := hRunClean okF err9 m9 hm9
                        (fun _ => ⟨hokF0, rfl⟩)
                      clear hRunClean; dsimp only [AM, decFileArrMem] at hm9
                      unfold sfCursorMem at hm9; sym => fsteps
                    · have hbvNe : BitVec.ofNat 64 pos9 ≠
                          BitVec.ofNat 64 E.bs.length := fun heq =>
                        hposEq (by
                          have := congrArg BitVec.toNat heq
                          have hfit := E.hfit
                          simp only [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : pos9 < 2 ^ 64),
                            Nat.mod_eq_of_lt hfit] at this; exact this)
                      dsimp only [AM, decFileArrMem] at hm9
                      unfold sfCursorMem at hm9; sym => fsteps; ftactic =>
                        rename_i m9b hm9b
                        have hgo := hRunClean 0#32 1#32 m9b
                          (by dsimp only [AM, decFileArrMem]
                              unfold sfCursorMem; framecalc using hm9b)
                          (fun h => absurd rfl h)
                        clear hRunClean; sym => fsteps
              clear hJloop
              by_cases hok30 : ok3 = 0#32
              · subst hok30
                have hgo := hExitLoop 0#32 0#64 pos8 err8 st8
                  (List.replicate nd.toNat 0#64) ex8 m8 hpos8
                  List.length_replicate hp8
                  (by dsimp only [AM, decFileArrMem] at hm8 ⊢
                      rw [bagOfNzList_replicate_zero, bagAdd_empty_left]
                      exact hm8) (fun h => absurd rfl h)
                clear hExitLoop; sym => fsteps_nogrp; ftactic =>
                  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                    (fun d => (d, ())) (fun _ => 0)
                    (fun d ml => d = 0#64 ∧ ml = m8)
                    (fun _L hL => hL 0#64 m8 ⟨rfl, rfl⟩)
                    fun _L d ml ⟨hd0, hml⟩ ih => by
                      subst hd0; subst hml; clear ih; sym => fsteps
              · obtain ⟨he80, hex8, nvs, lvs, evs, hszN8, hszL8, hszE8,
                  htdN8, htdL8, htdE8, hdN, hdL, hdE⟩ := hOk3 hok30
                subst he80; subst hex8; rw [bagAdd_empty_left] at hm8
                refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                  (fun di => (di, ())) (fun di => nd.toNat - di.toNat)
                  (decFileDeclLoopInv M rt inPtr outD outN stRaw namesPtr nn
                    levelsPtr nl exprsPtr ne declsPtr nd E.bs pos8 tokSt
                    PN PL PE PD E.R stD E.roots nps6 lps7 eps8 nvs evs)
                  (fun _L hL => hL 0#64 m8
                    (dec_file_decl_loop_init hpos8 hp8 htdN8 htdE8 hm8))
                  fun _L di ml ⟨stD', posD, dpsD, dvsD, hdiLe, hposD, hlenD',
                      hszD', hpD', htdND, htdED, htdDD, hdecD, hml⟩ ih => ?_
                dsimp only [Blocks.get] at hml ⊢
                by_cases hdilt : di.toNat < nd.toNat
                · have hultD : di.ult nd = true := by simp [BitVec.ult, hdilt]
                  have hdi1 : (di + 1#64).toNat = di.toNat + 1 := by
                    rw [BitVec.toNat_add,
                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hm8d : di * 8#64 = BitVec.ofNat 64 (di.toNat * 8) :=
                    sfBv64MulEq di 8 (by decide) (by omega)
                  sym => fsteps_nogrp; ftactic =>
                    refine sf_wp_call_m hDecDeclOne (univDecDeclOneSpec_mono M)
                      ?_ (fun _ _ h => h)
                    refine ⟨hrt, inPtr, E.bs, posD, 0#32, stD', namesPtr, nn,
                      levelsPtr, nl, exprsPtr, ne, nps6, eps8, nvs, evs,
                      bagAdd (bagOfNzList dpsD) (bagAdd (bagOfNzList eps8)
                        (bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6)
                          E.roots))),
                      M.rawSlack stRaw 80 tokSt ⋆ PN ⋆ array64 levelsPtr lps7 ⋆
                      PL ⋆ PE ⋆ array64 declsPtr dpsD ⋆ PD ⋆
                      cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R,
                      hposD, E.hfit, by omega, by omega, hlenN6, hszN8,
                      hlenE8, hszE8, htdND, htdED,
                      fun _ h => bagAdd_pos_right (bagAdd_pos_right
                        (bagAdd_pos_right (bagAdd_pos_left h))),
                      fun _ h => bagAdd_pos_right (bagAdd_pos_left h),
                      by dsimp only [decFileArrMem] at hml
                         framecalc using hml,
                      fun d posD1 errD1 stD1 exD1 mD1 hposD1 hpD1 hmD1
                          hdOk => ?_⟩
                    by_cases hd0 : d = 0#64
                    · subst hd0; clear ih hml
                      have hgo := hExitLoop 0#32 di posD1 errD1 stD1 dpsD exD1
                        mD1 hposD1 hlenD' (hpD'.trans
                          (DecodeModel.PreservesRoots.of_add_right
                            (DecodeModel.PreservesRoots.of_add_right
                              (DecodeModel.PreservesRoots.of_add_right
                                (DecodeModel.PreservesRoots.of_add_right
                                  hpD1)))))
                        (by dsimp only [AM, decFileArrMem]
                            framecalc using hmD1) (fun h => absurd rfl h)
                      clear hExitLoop; sym => fsteps
                    · obtain ⟨heD10, hexD1, dM, hdDec, hdenD⟩ := hdOk hd0
                      subst heD10; subst hexD1
                      have hdiLt : di.toNat < dpsD.length := by omega
                      have hcellD := univ_array64_cell_at hdiLt (by omega)
                        (m := mD1) (R := M.inv rt stD1 _ ⋆ sfCursorMem stRaw
                          inPtr (BitVec.ofNat 64 E.bs.length)
                          (BitVec.ofNat 64 posD1) 0#32 0#32 ⋆ bytes inPtr E.bs
                          ⋆ lkSfDecTablesMem (stRaw + 32#64) namesPtr nn
                            levelsPtr nl exprsPtr ne ⋆ M.rawSlack stRaw 80
                            tokSt ⋆ array64 namesPtr nps6 ⋆ PN ⋆ array64
                            levelsPtr lps7 ⋆ PL ⋆ array64 exprsPtr eps8 ⋆ PE ⋆
                          PD ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
                        (by framecalc using hmD1)
                      rw [← hm8d] at hcellD
                      have hNext : ∃ _ : Unit, ∀ y my,
                          nd.toNat - y.toNat < nd.toNat - di.toNat →
                          decFileDeclLoopInv M rt inPtr outD outN stRaw
                            namesPtr nn levelsPtr nl exprsPtr ne declsPtr nd
                            E.bs pos8 tokSt PN PL PE PD E.R stD E.roots nps6
                            lps7 eps8 nvs evs y my → _L (y, ()) my := ⟨(), ih⟩
                      clear ih hml hmD1 hExitLoop
                      sym => fsteps_nogrp; ftactic =>
                        rename_i mD2 hmD2; rcases hNext with ⟨_, ih⟩
                        have hsetD := univ_array64_set_at hdiLt (v := d)
                          (by omega) (m := mD2) (R := M.inv rt stD1 _ ⋆
                            sfCursorMem stRaw inPtr
                              (BitVec.ofNat 64 E.bs.length)
                              (BitVec.ofNat 64 posD1) 0#32 0#32 ⋆
                            bytes inPtr E.bs ⋆ lkSfDecTablesMem (stRaw + 32#64)
                              namesPtr nn levelsPtr nl exprsPtr ne ⋆
                            M.rawSlack stRaw 80 tokSt ⋆ array64 namesPtr nps6
                            ⋆ PN ⋆ array64 levelsPtr lps7 ⋆ PL ⋆
                            array64 exprsPtr eps8 ⋆ PE ⋆ PD ⋆
                            cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
                          (by rw [← hm8d]; framecalc using hmD2)
                        exact ih (di + 1#64) mD2 (by rw [hdi1]; omega)
                          (decFileDeclLoopInv_step hdilt hlenD' hszD' hpD'
                            htdND htdED htdDD hdecD hd0 hposD1 hpD1 hdenD
                            hdDec hsetD)
                · have hultD : di.ult nd = false := by simp [BitVec.ult, hdilt]
                  have hdiEq : di.toNat = nd.toNat := by omega
                  rw [hdiEq] at hszD' hdecD; clear ih
                  have hgo := hExitLoop ok3 di posD 0#32 stD' dpsD bagEmpty ml
                    hposD hlenD' hpD'
                    (by dsimp only [AM, decFileArrMem] at hml ⊢
                        rw [bagAdd_empty_left]; exact hml)
                    fun _ => ⟨nvs, lvs, evs, dvsD.toList, hdN, hdL, hdE, hdecD,
                      by simp [hszD'], fun i hi hip => by
                        simpa using htdDD.2.1 i (by simp at hi; exact hi) hip⟩
                  clear hExitLoop
                  apply FC.Head.head_wp_cmp_ne rfl rfl
                  refine ⟨fun _ => ?_,
                    fun _ => FC.Head.head_wp_jump rfl rfl hgo⟩
                  apply FC.Head.head_wp_cmp_ult rfl rfl
                  exact ⟨fun ht => absurd (ht.symm.trans hultD) (by decide),
                    fun _ => FC.Head.head_wp_jump rfl rfl hgo⟩
          clear hJok2
          by_cases hok20 : ok2 = 0#32
          · subst hok20
            have hgo := hAfterExprs 0#32 pos7 err7 st7
              (List.replicate ne.toNat 0#64) ex7 m7 hpos7
              List.length_replicate hp7
              (by dsimp only [AM, decFileArrMem] at hm7 ⊢
                  rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; exact hm7)
              (fun h => absurd rfl h)
            clear hAfterExprs; sym => fsteps
          · obtain ⟨he70, hex7, nvs, lvs, hszN7, hszL7, htdN7, htdL7, hdN,
              hdL⟩ := hOk2 hok20
            subst he70; subst hex7; rw [bagAdd_empty_left] at hm7
            sym => fsteps_nogrp; ftactic =>
              refine sf_wp_call_m hDecExprs (univDecExprsSpec_mono M) ?_
                (fun _ _ h => h)
              refine ⟨inPtr, E.bs, pos7, 0#32, st7, namesPtr, nn, levelsPtr,
                nl, exprsPtr, ne, nps6, lps7, nvs, lvs,
                bagAdd (bagOfNzList lps7) (bagAdd (bagOfNzList nps6) E.roots),
                _, hpos7, E.hfit, by omega, by omega, by omega, hlenN6, hszN7,
                hlenL7, hszL7, htdN7, htdL7,
                fun _ h => bagAdd_pos_right (bagAdd_pos_left h),
                fun _ h => bagAdd_pos_left h,
                by dsimp only [AM, decFileArrMem] at hm7; framecalc using hm7,
                fun ok3 pos8 err8 st8 eps8 ex8 m8 hpos8 hlenE8 hp8 hm8
                    hok3 => ?_⟩
              have hgo := hAfterExprs ok3 pos8 err8 st8 eps8 ex8 m8 hpos8
                hlenE8 (hp7.trans (DecodeModel.PreservesRoots.of_add_right
                  (DecodeModel.PreservesRoots.of_add_right hp8)))
                (by dsimp only [AM, decFileArrMem]; framecalc using hm8)
                fun hne => dec_file_ok3_of hszN7 hszL7 htdN7 htdL7 hdN hdL hp8
                  (hok3 hne)
              clear hAfterExprs; sym => fsteps
      clear hJok1
      by_cases hok10 : ok1 = 0#32
      · subst hok10
        have hgo := hAfterLvls 0#32 pos6 err6 st6
          (List.replicate nl.toNat 0#64) ex6 m6 hpos6 List.length_replicate
          hp6 (by dsimp only [AM, decFileArrMem] at hm6 ⊢
                  rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; framecalc using hm6)
          (fun h => absurd rfl h)
        clear hAfterLvls; sym => fsteps
      · obtain ⟨he60, hex6, nvs, hszN6, htdN6, hdN⟩ := hok1 hok10
        subst he60; subst hex6; rw [bagAdd_empty_left] at hm6
        sym => fsteps_nogrp; ftactic =>
          refine sf_wp_call_m hDecLevels (univDecLevelsSpec_mono M) ?_
            (fun _ _ h => h)
          refine ⟨inPtr, E.bs, pos6, 0#32, st6, namesPtr, nn, levelsPtr, nl,
            exprsPtr, ne, nps6, nvs, bagAdd (bagOfNzList nps6) E.roots, _,
            hpos6, E.hfit, by omega, by omega, hlenN6, hszN6, htdN6,
            fun _ h => bagAdd_pos_left h, by framecalc using hm6,
            fun ok2 pos7 err7 st7 lps7 ex7 m7 hpos7 hlenL7 hp7 hm7 hok2 => ?_⟩
          have hgo := hAfterLvls ok2 pos7 err7 st7 lps7 ex7 m7 hpos7 hlenL7
            (hp6.trans (DecodeModel.PreservesRoots.of_add_right hp7))
            (by dsimp only [AM, decFileArrMem]; framecalc using hm7)
            fun hne => dec_file_ok2_of hszN6 htdN6 hdN hp7 (hok2 hne)
          clear hAfterLvls; sym => fsteps

private theorem dec_file_valid_hdr_wp {M : DecodeModel} {Γ : Env}
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hAllocZ : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M))
    (hDecNames : Γ.Has "lk_sf_dec_names" (univDecNamesSpec M))
    (hDecLevels : Γ.Has "lk_sf_dec_levels" (univDecLevelsSpec M))
    (hDecExprs : Γ.Has "lk_sf_dec_exprs" (univDecExprsSpec M))
    (hDecDeclOne : Γ.Has "lk_sf_dec_decl_one" (univDecDeclOneSpec M))
    (hB : DecodeBaseSpecs M Γ)
    {rt inPtr outD outN : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : DecFileCtx M rt inPtr outD outN m Q) (hval : fileHasValidHeader E.bs) :
    Func.wp Γ lk_sf_decode_file.body
      (rt, inPtr, BitVec.ofNat 64 E.bs.length, outD, outN, ()) m Q X := by
  dsimp [lk_sf_decode_file]
  have hrt := E.hrt; have hip := E.hip; have hoD := E.hoD; have hoN := E.hoN
  rcases hval with ⟨hlenGe, nnM, nlM, neM, ndM, r1, r2, r3, r4, r5,
    hd1, hd2, hd3, hd4, hd5, hnnM, hnlM, hneM, hndM⟩
  have hlt20F : (BitVec.ofNat 64 E.bs.length).ult 20#64 = false := by
    unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt E.hfit,
      show (20#64 : BitVec 64).toNat = 20 from rfl, decide_eq_false_iff_not]; omega
  have hmInit := E.hm
  unfold Func.wp lk_sf_decode_file_body
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hB.hMal (mheapMallocObjSpec_mono M) ?_ (fun _ _ h => h)
    refine ⟨by decide, E.st, E.roots,
      bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R, by framecalc,
      fun stO mO hpO hmO => by
        sym => fsteps; ftactic =>
          exact E.herr 15#32 stO bagEmpty mO (by decide) hpO
            (by rw [bagAdd_empty_left]; framecalc using hmO),
      fun stRaw st1 tokSt m1 hstNe hp1 hliveSt hneSt hm1 => ?_⟩
    clear hmInit
    obtain ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5, hmC⟩ :=
      region80_to_cursor_tables (p := stRaw)
        (R := M.inv rt st1 E.roots ⋆ M.rawSlack stRaw 80 tokSt ⋆
          bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R)
        (m := m1) (by framecalc using hm1)
    clear hm1; unfold sfCursorMem lkSfDecTablesMem at hmC
    sym => fsteps_nogrp; ftactic =>
      rename_i m2 hm2
      let Fst := M.inv rt st1 E.roots ⋆ lkSfDecTablesMem (stRaw + 32#64)
        0#64 0#64 0#64 0#64 0#64 0#64 ⋆ M.rawSlack stRaw 80 tokSt ⋆
        cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨inPtr, E.bs, 0, 0#32, 0#32, Fst, Nat.zero_le _, E.hfit,
        by dsimp only [Fst]; unfold sfCursorMem lkSfDecTablesMem; framecalc using hm2,
        fun magic pos1 err1 m3 hpos1 hm3 herr1 hu1 => ?_⟩
      clear hmC hm2
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨inPtr, E.bs, pos1, err1, 0#32, Fst, hpos1, E.hfit, hm3,
        fun nn32 pos2 err2 m4 hpos2 hm4 herr2 hu2 => ?_⟩
      clear hm3; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨inPtr, E.bs, pos2, err2, 0#32, Fst, hpos2, E.hfit, hm4,
        fun nl32 pos3 err3 m5 hpos3 hm5 herr3 hu3 => ?_⟩
      clear hm4; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨inPtr, E.bs, pos3, err3, 0#32, Fst, hpos3, E.hfit, hm5,
        fun ne32 pos4 err4 m6 hpos4 hm6 herr4 hu4 => ?_⟩
      clear hm5; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
      refine sf_wp_call_m hU32 univCurU32Spec_mono ?_ (fun _ _ h => h)
      refine ⟨inPtr, E.bs, pos4, err4, 0#32, Fst, hpos4, E.hfit, hm6,
        fun nd32 pos5 err5 m7 hpos5 hm7 herr5 hu5 => ?_⟩
      clear hm6; apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
      have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by omega⟩; subst he1
      obtain ⟨hpos1Eq, hu1Eq⟩ := hu1 rfl; subst hpos1Eq
      have he2 : err2 = 0#32 := herr2.mpr ⟨rfl, by omega⟩; subst he2
      obtain ⟨hpos2Eq, hu2Eq⟩ := hu2 rfl; subst hpos2Eq
      have he3 : err3 = 0#32 := herr3.mpr ⟨rfl, by omega⟩; subst he3
      obtain ⟨hpos3Eq, hu3Eq⟩ := hu3 rfl; subst hpos3Eq
      have he4 : err4 = 0#32 := herr4.mpr ⟨rfl, by omega⟩; subst he4
      obtain ⟨hpos4Eq, hu4Eq⟩ := hu4 rfl; subst hpos4Eq
      have he5 : err5 = 0#32 := herr5.mpr ⟨rfl, by omega⟩; subst he5
      obtain ⟨_, hu5Eq⟩ := hu5 rfl
      rw [List.drop_zero] at hu1Eq; rw [hu1Eq] at hd1
      rcases Prod.mk.inj (Option.some.inj hd1) with ⟨hmgNat, hr1Eq⟩
      rw [← hr1Eq, hu2Eq] at hd2; rcases Prod.mk.inj (Option.some.inj hd2) with ⟨hnnEq, hr2Eq⟩
      rw [← hr2Eq, hu3Eq] at hd3; rcases Prod.mk.inj (Option.some.inj hd3) with ⟨hnlEq, hr3Eq⟩
      rw [← hr3Eq, hu4Eq] at hd4; rcases Prod.mk.inj (Option.some.inj hd4) with ⟨hneEq, hr4Eq⟩
      rw [← hr4Eq, hu5Eq] at hd5; rcases Prod.mk.inj (Option.some.inj hd5) with ⟨hndEq, _⟩
      have hmgEq : magic = 0x46534B4C#32 := BitVec.eq_of_toNat_eq hmgNat; subst hmgEq
      let nn : BitVec 64 := nn32.setWidth 64; let nl : BitVec 64 := nl32.setWidth 64
      let ne : BitVec 64 := ne32.setWidth 64; let nd : BitVec 64 := nd32.setWidth 64
      have hnnNat : nn.toNat = nn32.toNat := bv64_setWidth32_toNat nn32
      have hnlNat : nl.toNat = nl32.toNat := bv64_setWidth32_toNat nl32
      have hneNat : ne.toNat = ne32.toNat := bv64_setWidth32_toNat ne32
      have hndNat : nd.toNat = nd32.toNat := bv64_setWidth32_toNat nd32
      have hbn : nn.toNat ≤ 65536 := by omega
      have hbl : nl.toNat ≤ 65536 := by omega
      have hbe : ne.toNat ≤ 65536 := by omega
      have hbd : nd.toNat ≤ 65536 := by omega
      have h65 : (65536#64 : BitVec 64).toNat = 65536 := rfl
      have h1f : (65536#64 : BitVec 64).ult nn = false := by
        unfold BitVec.ult; exact decide_eq_false (by omega)
      have h2f : (65536#64 : BitVec 64).ult nl = false := by
        unfold BitVec.ult; exact decide_eq_false (by omega)
      have h3f : (65536#64 : BitVec 64).ult ne = false := by
        unfold BitVec.ult; exact decide_eq_false (by omega)
      have h4f : (65536#64 : BitVec 64).ult nd = false := by
        unfold BitVec.ult; exact decide_eq_false (by omega)
      dsimp only [Fst] at hm7; unfold sfCursorMem lkSfDecTablesMem at hm7
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jerr, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps_nogrp; ftactic =>
          rename_i m8 hm8
          rintro ⟨_Jn, ⟨⟩⟩ ⟨hJn, _⟩; dsimp only [Blocks.get] at hJn
          have hAfterN (namesPtr : BitVec 64) (tokN : Option M.RawTok) (stN : M.St) (mN : Mem 64)
              (SN : DecFileNInv E stRaw nn nl ne pos5 tokSt namesPtr tokN stN mN) : _Jn () mN := by
            apply hJn; clear hJn; sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jl, ⟨⟩⟩ ⟨hJl, _⟩; dsimp only [Blocks.get] at hJl
              have hAfterL (levelsPtr : BitVec 64) (tokL : Option M.RawTok) (stL : M.St)
                  (mL : Mem 64) (SL : DecFileLInv E stRaw namesPtr nn nl ne pos5 tokSt tokN
                    levelsPtr tokL stL mL) : _Jl () mL := by
                apply hJl; clear hJl; sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; dsimp only [Blocks.get] at hJe
                  have hAfterE (exprsPtr : BitVec 64) (tokE : Option M.RawTok) (stE : M.St)
                      (mE : Mem 64) (SE : DecFileEInv E stRaw namesPtr nn levelsPtr nl ne pos5
                        tokSt tokN tokL exprsPtr tokE stE mE) : _Je () mE := by
                    apply hJe; clear hJe; sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Jd, ⟨⟩⟩ ⟨hJd, _⟩; dsimp only [Blocks.get] at hJd
                      have hAfterD (declsPtr : BitVec 64) (tokD : Option M.RawTok) (stD : M.St)
                          (mD : Mem 64) (SD : DecFileDInv E stRaw namesPtr nn levelsPtr nl
                            exprsPtr ne nd pos5 tokSt tokN tokL tokE declsPtr tokD stD mD) :
                          _Jd (declsPtr, ()) mD := by
                        apply hJd; clear hJd
                        exact dec_file_post_alloc_wp hFreeArr hDecNames hDecLevels hDecExprs
                          hDecDeclOne hB E hlenGe hu1Eq hu2Eq hu3Eq hu4Eq hu5Eq hnnNat hnlNat
                          hneNat hndNat hbn hbl hbe hbd hpos5 hneSt SN SL SE SD
                      clear hJd
                      by_cases hndPos : 0 < nd.toNat
                      · have hgt : (0#64 : BitVec 64).ult nd = true := by
                          unfold BitVec.ult; exact decide_eq_true hndPos
                        sym => fsteps_nogrp; ftactic =>
                          refine sf_wp_call_m hAllocZ (univAllocZeroU64sSpec_mono M) ?_
                            (fun _ _ h => h)
                          refine ⟨by dsimp only [Arg.val, Prod.fst]
                                     change nd.toNat * 8 < 2 ^ 64; omega,
                            stE, E.roots, sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
                              (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆
                              lkSfDecTablesMem (stRaw + 32#64) namesPtr nn levelsPtr nl exprsPtr ne
                              ⋆ M.rawSlack stRaw 80 tokSt ⋆
                              optRawArray64 M stE namesPtr (List.replicate nn.toNat 0#64) tokN ⋆
                              optRawArray64 M stE levelsPtr (List.replicate nl.toNat 0#64) tokL ⋆
                              optRawArray64 M stE exprsPtr (List.replicate ne.toNat 0#64) tokE ⋆
                              bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R,
                            by have hmE := SE.hm; framecalc using hmE,
                            fun stO mO hpO hmO => by
                              clear hAfterD; unfold lkSfDecTablesMem at hmO
                              sym => fsteps_nogrp; ftactic =>
                                have hOom := decode_file_oom_decls_cps (mO := mO) hrt hbn hbl hbe
                                  SE.hp hpO
                                  SE.hliveSt hneSt SN.hneN SL.hneL SE.hneE SN.hneStN SL.hneStL
                                  SE.hneStE SL.hneNL SE.hneNE SE.hneLE
                                  (by unfold lkSfDecTablesMem; framecalc using hmO) E.herr
                                clear hmO
                                refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) hOom
                                  fun () _ ⟨⟨_, hLp⟩, h1⟩ => ?_
                                sym => fsteps_nogrp; ftactic =>
                                  clear hLp
                                  refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) h1
                                    fun () _ ⟨⟨_, hNp⟩, h2⟩ => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                    clear hNp
                                    refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) h2
                                      fun () _ h3 =>
                                        sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M) h3
                                          fun () _ hq => FC.Head.head_wp_ret rfl hq,
                            fun dp stD tokD mD _ _ hpD _ hneD hmD => ?_⟩
                          dsimp only [Arg.val, Prod.fst] at hmD
                          have hgo := hAfterD dp (some tokD) stD mD
                            (dec_file_alloc_d_ok SE hpD hneD (by framecalc using hmD))
                          clear hAfterD; sym => fsteps
                      · have hnd0 : nd = 0#64 :=
                          BitVec.eq_of_toNat_eq (by change nd.toNat = 0; omega)
                        have hgt : (0#64 : BitVec 64).ult nd = false := by rw [hnd0]; rfl
                        have hgo := hAfterD 0#64 none stE mE (dec_file_alloc_d_zero SE hnd0)
                        clear hAfterD
                        apply FC.Head.head_wp_cmp_ugt rfl rfl
                        exact ⟨fun ht => absurd (ht.symm.trans hgt) (by decide),
                          fun _ => FC.Head.head_wp_jump rfl rfl hgo⟩
                  clear hJe
                  by_cases hnePos : 0 < ne.toNat
                  · have hgt : (0#64 : BitVec 64).ult ne = true := by
                      unfold BitVec.ult; exact decide_eq_true hnePos
                    sym => fsteps_nogrp; ftactic =>
                      refine sf_wp_call_m hAllocZ (univAllocZeroU64sSpec_mono M) ?_ (fun _ _ h => h)
                      refine ⟨by dsimp only [Arg.val, Prod.fst]
                                 change ne.toNat * 8 < 2 ^ 64; omega,
                        stL, E.roots, sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
                          (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆
                          lkSfDecTablesMem (stRaw + 32#64) namesPtr nn levelsPtr nl 0#64 ne ⋆
                          M.rawSlack stRaw 80 tokSt ⋆
                          optRawArray64 M stL namesPtr (List.replicate nn.toNat 0#64) tokN ⋆
                          optRawArray64 M stL levelsPtr (List.replicate nl.toNat 0#64) tokL ⋆
                          bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R,
                        by have hmL := SL.hm; framecalc using hmL,
                        fun stO mO hpO hmO => by
                          clear hAfterE; unfold lkSfDecTablesMem at hmO
                          sym => fsteps_nogrp; ftactic =>
                            rename_i mO1 hmO1
                            have hOom := decode_file_oom_exprs_cps (mO := mO1) hrt hbn hbl
                              SL.hp hpO SL.hliveSt
                              hneSt SN.hneN SL.hneL SN.hneStN SL.hneStL SL.hneNL
                              (by unfold lkSfDecTablesMem; framecalc using hmO1) E.herr
                            clear hmO hmO1
                            refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) hOom
                              fun () _ ⟨⟨_, hNp⟩, h2⟩ => ?_
                            sym => fsteps_nogrp; ftactic =>
                              clear hNp
                              refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) h2
                                fun () _ h3 =>
                                  sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M) h3
                                    fun () _ hq => FC.Head.head_wp_ret rfl hq,
                        fun ep stE tokE mE _ _ hpE _ hneE hmE => ?_⟩
                      dsimp only [Arg.val, Prod.fst] at hmE
                      have h1 := optRawArray64_preserve (st' := stE)
                        (fun t hl => hpE.2 namesPtr _ t hl) (m := mE) (R := _)
                        (by framecalc using hmE)
                      have h2 := optRawArray64_preserve (st' := stE)
                        (fun t hl => hpE.2 levelsPtr _ t hl) (m := mE) (R := _)
                        (by framecalc using h1)
                      unfold lkSfDecTablesMem at h2; sym => fsteps_nogrp; ftactic =>
                        rename_i mE2 hmE2
                        have hgo := hAfterE ep (some tokE) stE mE2
                          (dec_file_alloc_e_ok SL hpE hneE
                            (by unfold lkSfDecTablesMem; framecalc using hmE2))
                        clear hAfterE; sym => fsteps
                  · have hne0 : ne = 0#64 := BitVec.eq_of_toNat_eq (by change ne.toNat = 0; omega)
                    have hgt : (0#64 : BitVec 64).ult ne = false := by rw [hne0]; rfl
                    have hgo := hAfterE 0#64 none stL mL (dec_file_alloc_e_zero SL hne0)
                    clear hAfterE
                    apply FC.Head.head_wp_cmp_ugt rfl rfl
                    exact ⟨fun ht => absurd (ht.symm.trans hgt) (by decide),
                      fun _ => FC.Head.head_wp_jump rfl rfl hgo⟩
              clear hJl
              by_cases hnlPos : 0 < nl.toNat
              · have hgt : (0#64 : BitVec 64).ult nl = true := by
                  unfold BitVec.ult; exact decide_eq_true hnlPos
                sym => fsteps_nogrp; ftactic =>
                  refine sf_wp_call_m hAllocZ (univAllocZeroU64sSpec_mono M) ?_ (fun _ _ h => h)
                  refine ⟨by dsimp only [Arg.val, Prod.fst]
                             change nl.toNat * 8 < 2 ^ 64; omega,
                    stN, E.roots, sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
                      (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆
                      lkSfDecTablesMem (stRaw + 32#64) namesPtr nn 0#64 nl 0#64 ne ⋆
                      M.rawSlack stRaw 80 tokSt ⋆
                      optRawArray64 M stN namesPtr (List.replicate nn.toNat 0#64) tokN ⋆
                      bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R,
                    by have hmN := SN.hm; framecalc using hmN,
                    fun stO mO hpO hmO => by
                      clear hAfterL; unfold lkSfDecTablesMem at hmO
                      sym => fsteps_nogrp; ftactic =>
                        rename_i mO1 hmO1
                        have hOom := decode_file_oom_levels_cps (mO := mO1) hrt hbn SN.hp hpO
                          SN.hliveSt hneSt
                          SN.hneN SN.hneStN
                          (by unfold lkSfDecTablesMem; framecalc using hmO1) E.herr
                        clear hmO hmO1
                        refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) hOom
                          fun () _ h2 =>
                            sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M) h2
                              fun () _ hq => FC.Head.head_wp_ret rfl hq,
                    fun lp stL tokL mL _ _ hpL _ hneL hmL => ?_⟩
                  dsimp only [Arg.val, Prod.fst] at hmL
                  have h1 := optRawArray64_preserve (st' := stL) (fun t hl => hpL.2 namesPtr _ t hl)
                    (m := mL) (R := _) (by framecalc using hmL)
                  unfold lkSfDecTablesMem at h1; sym => fsteps_nogrp; ftactic =>
                    rename_i mL2 hmL2
                    have hgo := hAfterL lp (some tokL) stL mL2
                      (dec_file_alloc_l_ok SN hpL hneL
                        (by unfold lkSfDecTablesMem; framecalc using hmL2))
                    clear hAfterL; sym => fsteps
              · have hnl0 : nl = 0#64 := BitVec.eq_of_toNat_eq (by change nl.toNat = 0; omega)
                have hgt : (0#64 : BitVec 64).ult nl = false := by rw [hnl0]; rfl
                have hgo := hAfterL 0#64 none stN mN (dec_file_alloc_l_zero SN hnl0)
                clear hAfterL
                apply FC.Head.head_wp_cmp_ugt rfl rfl
                exact ⟨fun ht => absurd (ht.symm.trans hgt) (by decide),
                  fun _ => FC.Head.head_wp_jump rfl rfl hgo⟩
          clear hJn
          by_cases hnnPos : 0 < nn.toNat
          · have hgt : (0#64 : BitVec 64).ult nn = true := by
              unfold BitVec.ult; exact decide_eq_true hnnPos
            sym => fsteps_nogrp; ftactic =>
              refine sf_wp_call_m hAllocZ (univAllocZeroU64sSpec_mono M) ?_ (fun _ _ h => h)
              refine ⟨by dsimp only [Arg.val, Prod.fst]
                         change nn.toNat * 8 < 2 ^ 64; omega,
                st1, E.roots, sfCursorMem stRaw inPtr (BitVec.ofNat 64 E.bs.length)
                  (BitVec.ofNat 64 pos5) 0#32 0#32 ⋆
                  lkSfDecTablesMem (stRaw + 32#64) 0#64 nn 0#64 nl 0#64 ne ⋆
                  M.rawSlack stRaw 80 tokSt ⋆
                  bytes inPtr E.bs ⋆ cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ E.R,
                by unfold sfCursorMem lkSfDecTablesMem; framecalc using hm8,
                fun stO mO hpO hmO => by
                  clear hAfterN; unfold lkSfDecTablesMem at hmO
                  sym => fsteps_nogrp; ftactic =>
                    rename_i mO1 hmO1
                    have hOom := decode_file_oom_free_st_cps (M := M) (st0 := E.st) (stF := stO)
                      (mF := mO1)
                      (roots := E.roots) (tokSt := tokSt) (hpF := hp1.trans hpO)
                      (hliveStF := hpO.2 stRaw _ tokSt hliveSt) hneSt
                      (by unfold lkSfDecTablesMem; framecalc using hmO1) E.herr
                    clear hmO hmO1
                    exact sf_wp_call_m hB.hFree (mheapFreeObjSpec_mono M) hOom
                      fun () _ hq => FC.Head.head_wp_ret rfl hq,
                fun np stN tokN mN _ _ hpN _ hneN hmN => ?_⟩
              dsimp only [Arg.val, Prod.fst] at hmN
              unfold lkSfDecTablesMem at hmN; sym => fsteps_nogrp; ftactic =>
                rename_i mN2 hmN2
                have hgo := hAfterN np (some tokN) stN mN2
                  ⟨hp1.trans hpN, hpN.2 stRaw _ tokSt hliveSt,
                   fun _ q sz tk hl => hneN q sz tk (hp1.2 q sz tk hl),
                   fun _ => hneN stRaw 80 tokSt hliveSt,
                   by unfold lkSfDecTablesMem; framecalc using hmN2⟩
                clear hAfterN; sym => fsteps
          · have hnn0 : nn = 0#64 := BitVec.eq_of_toNat_eq (by change nn.toNat = 0; omega)
            have hgt : (0#64 : BitVec 64).ult nn = false := by rw [hnn0]; rfl
            have hmN0 := optRawArray64_nil M st1 (m := m8) hm8
            have hgo := hAfterN 0#64 none st1 m8
              ⟨hp1, hliveSt, fun h => absurd rfl h, fun h => absurd rfl h,
               by simp only [hnn0, BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero]
                  unfold sfCursorMem lkSfDecTablesMem; framecalc using hmN0⟩
            clear hAfterN
            apply FC.Head.head_wp_cmp_ugt rfl rfl
            exact ⟨fun ht => absurd (ht.symm.trans hgt) (by decide),
              fun _ => FC.Head.head_wp_jump rfl rfl hgo⟩

public section

/-- MASTER Universal `∀ bs : List UInt8` FrameCalc WP for `lk_sf_decode_file`! -/
theorem lk_sf_decode_file_univ_wp (M : DecodeModel) (Γ : Env)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hAllocZ : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec M))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec M))
    (hDecNames : Γ.Has "lk_sf_dec_names" (univDecNamesSpec M))
    (hDecLevels : Γ.Has "lk_sf_dec_levels" (univDecLevelsSpec M))
    (hDecExprs : Γ.Has "lk_sf_dec_exprs" (univDecExprsSpec M))
    (hDecDeclOne : Γ.Has "lk_sf_dec_decl_one" (univDecDeclOneSpec M))
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecodeFileSpec M xs m Q X →
      Func.wp Γ lk_sf_decode_file.body xs m Q X := by
  rintro ⟨rt, inPtr, inLen, outD, outN, ⟨⟩⟩ m Q X
    ⟨hrt, hip, hoD, hoN, bs, st, roots, oldD, oldN, R, hfit, hlenEq, hm, herr, hok⟩
  subst hlenEq
  let E : DecFileCtx M rt inPtr outD outN m Q :=
    ⟨hrt, hip, hoD, hoN, bs, st, roots, oldD, oldN, R, hfit, hm, herr, hok⟩
  by_cases hval : fileHasValidHeader bs
  · exact dec_file_valid_hdr_wp hU32 hAllocZ hFreeArr hDecNames hDecLevels hDecExprs
      hDecDeclOne hB E hval
  · exact dec_file_bad_hdr_wp hU32 hB E hval

end

#assert_std3 optRawArray64_nil
#assert_std3 optRawArray64_to_array64
#assert_std3 rawLive_of_free_opt
#assert_std3 optRawArray64_preserve_free_opt
#assert_std3 region80_to_cursor_tables
#assert_std3 cursor_tables_to_region80
#assert_std3 univDecodeFileSpec
#assert_std3 univDecodeFileSpec_mono
#assert_std3 lk_sf_decode_file_null_wp
#assert_std3 lk_sf_decode_file_univ_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
