/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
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
# Universal `∀ bs : List UInt8` SingleFile Binary Decoder WPs — Part 2
(`SingleFile/UnivDecodeHelpersWp2`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) universal `∀ bs : List UInt8` WPs for:
1. `lk_sf_free_obj_array_univ_wp`, `lk_sf_alloc_zero_u64s_univ_wp`, `lk_sf_opt_table_get_univ_wp`
2. `lk_sf_dec_string_univ_wp`, `lk_sf_dec_idx_list_univ_wp`
3. `lk_sf_dec_names_univ_wp` (ALL tags `0, 1, 2, else` + bounds + OOM)
4. `lk_sf_dec_levels_univ_wp` (ALL tags `0, 1, 2, 3, 4, else` + bounds + OOM)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeHelpersWp2 leaked arch imports: {arch.toList}"

public section

/-! ## 5. Table Utils (`lk_sf_free_obj_array`, `lk_sf_alloc_zero_u64s`, `lk_sf_opt_table_get`) -/

/-- Universal soundness contract for `lk_sf_free_obj_array(rt, arr, len)`:
works uniformly for BOTH empty (`arr = 0#64, xs = []`) and non-empty (`xs.length = len`) arrays
containing any mix of `0#64` and rooted objects, preserving all remaining `rest` roots! -/
@[expose] def univFreeObjArraySpec (M : DecodeModel) : Spec [i64, i64, i64] [] :=
  fun (rt, arr, len, ()) m Q _ =>
    rt ≠ 0#64 ∧ len.toNat * 8 < 2 ^ 64 ∧
    ∃ (st : M.St) (xs : List (BitVec 64)) (tok : Option M.RawTok) (rest : Bag) (R : Mem 64 → Prop),
      xs.length = len.toNat ∧
      (M.inv rt st (bagAdd (bagOfNzList xs) rest) ⋆ optRawArray64 M st arr xs tok ⋆ R) m ∧
      ∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRootsExcept st st' rest arr → (arr = 0#64 → st' = st) →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q () m'

theorem univFreeObjArraySpec_mono (M : DecodeModel) : SfSpecMono (univFreeObjArraySpec M) := by
  rintro ⟨rt, arr, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hrt, hfit, st, xs, tok, rest, R, hlen, hm, hk⟩ imp
  exact ⟨hrt, hfit, st, xs, tok, rest, R, hlen, hm,
    fun st' ex m' hp hz hm' => imp _ _ (hk st' ex m' hp hz hm')⟩

private theorem freeObjArrayLoop_of_array64 {M : DecodeModel} {rt arr : BitVec 64}
    {full : List (BitVec 64)} (hfit : full.length * 8 < 2 ^ 64) :
    ∀ (idx : Nat) (xs : List (BitVec 64)) (st : M.St) (rest : Bag) (R : Mem 64 → Prop) (m : Mem 64)
      (K : Mem 64 → Prop),
      xs = full.drop idx → idx ≤ full.length →
      (M.inv rt st (bagAdd (bagOfNzList xs) rest) ⋆ array64 arr full ⋆ R) m →
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ array64 arr full ⋆ R) m' → K m') →
      lkSfFreeObjArrayLoopSpec (lkDecObjSpec M) rt arr idx xs m K
  | _, [], st, rest, R, m, K, _, _, hm, hk => by
    dsimp only [bagOfNzList] at hm; rw [bagAdd_empty_left] at hm
    exact hk st bagEmpty m (DecodeModel.PreservesRoots.refl st rest)
      (by rw [bagAdd_empty_left]; exact hm)
  | idx, x :: xs, st, rest, R, m, K, hdrop, hle, hm, hk => by
    have hlt : idx < full.length := by
      cases Nat.lt_or_ge idx full.length with
      | inl h => exact h
      | inr hge => rw [List.drop_eq_nil_of_le hge] at hdrop; cases hdrop
    have hcons := List.drop_eq_getElem_cons hlt
    rw [hcons] at hdrop
    have hxEq : x = full[idx]'hlt := (List.cons.inj hdrop).1
    have hxsEq : xs = full.drop (idx + 1) := (List.cons.inj hdrop).2
    have hcell := univ_array64_cell_at hlt (by omega) (m := m)
      (R := M.inv rt st (bagAdd (bagOfNzList (x :: xs)) rest) ⋆ R) (by framecalc using hm)
    rw [← hxEq] at hcell
    refine ⟨⟨_, hcell⟩, ?_⟩
    by_cases hx0 : x = 0#64
    · rw [ite_eq_left hx0]
      dsimp only [bagOfNzList] at hm; rw [ite_eq_left hx0] at hm
      exact freeObjArrayLoop_of_array64 hfit (idx + 1) xs st rest R m K hxsEq (by omega) hm hk
    · rw [ite_eq_right hx0]
      dsimp only [bagOfNzList] at hm; rw [ite_eq_right hx0, bagAdd_assoc] at hm
      refine ⟨st, bagAdd (bagOfNzList xs) rest, array64 arr full ⋆ R, by framecalc using hm,
        fun _ st1 ex1 m1 hp1 hm1 => ?_⟩
      have hm1' : (M.inv rt st1 (bagAdd (bagOfNzList xs) (bagAdd ex1 rest)) ⋆
          array64 arr full ⋆ R) m1 := by
        have hbag : bagAdd ex1 (bagAdd (bagOfNzList xs) rest) =
            bagAdd (bagOfNzList xs) (bagAdd ex1 rest) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hbag] at hm1; framecalc using hm1
      exact freeObjArrayLoop_of_array64 hfit (idx + 1) xs st1 (bagAdd ex1 rest) R m1 K hxsEq
        (by omega) hm1' fun st2 ex2 m2 hp2 hm2 => by
          have hp12 : M.PreservesRoots st st2 rest :=
            (DecodeModel.PreservesRoots.of_add_right hp1).trans
              (DecodeModel.PreservesRoots.of_add_right hp2)
          have hbag2 : bagAdd ex2 (bagAdd ex1 rest) = bagAdd (bagAdd ex2 ex1) rest :=
            (bagAdd_assoc ex2 ex1 rest).symm
          rw [hbag2] at hm2
          exact hk st2 (bagAdd ex2 ex1) m2 hp12 hm2

theorem lk_sf_free_obj_array_univ_wp (M : DecodeModel) (Γ : Env)
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec M))
    (hFree : Γ.Has "c0_mheap_free" (mheapFreeObjSpec M)) :
    ∀ xs m Q X, univFreeObjArraySpec M xs m Q X →
      Func.wp Γ lk_sf_free_obj_array.body xs m Q X := by
  rintro ⟨rt, arr, len, ⟨⟩⟩ m Q X ⟨hrt, hfit, st, xs, tok, rest, R, hlen, hm, hk⟩
  refine lk_sf_free_obj_array_wp Γ (lkDecObjSpec_mono M) (mheapFreeObjSpec_mono M) hDec hFree
    (rt, arr, len, ()) m Q X ?_
  dsimp only [lkSfFreeObjArraySpec]
  cases xs with
  | nil =>
    unfold optRawArray64 at hm
    simp only [List.length_nil, ite_true] at hm
    rcases sep_iff.mp hm with ⟨m12, mR, hu, hd, h12, hR⟩
    rcases sep_iff.mp h12 with ⟨m1, m2, hu2, hd2, h1, ⟨harr0, hemp⟩⟩
    rw [ite_eq_left (Or.inr harr0)]
    have hmEq : (M.inv rt st (bagAdd bagEmpty rest) ⋆ R) m := by
      have h1' : M.inv rt st (bagAdd bagEmpty rest) m12 :=
        (congrFun (sep_emp (p := M.inv rt st (bagAdd bagEmpty rest))) m12).mp
          (sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, hemp⟩)
      exact sep_iff.mpr ⟨m12, mR, hu, hd, h1', hR⟩
    rw [bagAdd_empty_left] at hmEq
    refine hk st bagEmpty m ⟨fun _ _ _ h => h, fun _ _ _ _ h => h⟩ (fun _ => rfl) ?_
    rw [bagAdd_empty_left]; exact hmEq
  | cons y ys =>
    have hpos : 0 < (y :: ys).length := by simp
    unfold optRawArray64 at hm
    rw [ite_eq_right (by omega : ¬ (y :: ys).length = 0)] at hm
    cases tok with
    | none =>
      rcases sep_iff.mp hm with ⟨_, _, _, _, h12, _⟩
      rcases sep_iff.mp h12 with ⟨_, _, _, _, _, hf⟩
      exact False.elim hf
    | some t =>
      rcases sep_iff.mp hm with ⟨m12, mR, hu, hd, h12, hR⟩
      rcases sep_iff.mp h12 with ⟨m1, m2, hu2, hd2, h1, ⟨harrNe, hlive, hraw⟩⟩
      have hmFull : (M.inv rt st (bagAdd (bagOfNzList (y :: ys)) rest) ⋆
          array64 arr (y :: ys) ⋆ M.rawSlack arr ((y :: ys).length * 8) t ⋆ R) m := by
        have hcomb : ((M.inv rt st (bagAdd (bagOfNzList (y :: ys)) rest) ⋆
            (array64 arr (y :: ys) ⋆ M.rawSlack arr ((y :: ys).length * 8) t)) ⋆ R) m :=
          sep_iff.mpr ⟨m12, mR, hu, hd, sep_iff.mpr ⟨m1, m2, hu2, hd2, h1, hraw⟩, hR⟩
        framecalc using hcomb
      rw [ite_eq_right (by rintro (h | h); exact hrt h; exact harrNe h)]
      refine ⟨y :: ys, hlen, hfit, ?_⟩
      refine freeObjArrayLoop_of_array64 (M := M) (rt := rt) (arr := arr) (full := y :: ys)
        (by omega) 0 (y :: ys) st rest (M.rawSlack arr ((y :: ys).length * 8) t ⋆ R) m _
        (by simp) (Nat.zero_le _) (by framecalc using hmFull) fun st1 ex1 m1 hp1 hm1 => ?_
      have hreg := univ_array64_to_region (base := arr) (xs := y :: ys) (by omega)
        (R := M.inv rt st1 (bagAdd ex1 rest) ⋆ M.rawSlack arr ((y :: ys).length * 8) t ⋆ R)
        (m := m1) (by framecalc using hm1)
      refine ⟨st1, bagAdd ex1 rest, (y :: ys).length * 8, t, R, hp1.2 arr _ t hlive,
        by framecalc using hreg, fun st2 m2 hp2 hm2 => ?_⟩
      exact hk st2 ex1 m2
        ⟨fun q v hq hd => hp2.1 q v (bagAdd_pos_right hq) (hp1.1 q v hq hd),
         fun p sz tk hne hl => hp2.2 p sz tk hne (hp1.2 p sz tk hl)⟩
        (fun h0 => absurd h0 harrNe) hm2

/-- Universal soundness contract for `lk_sf_alloc_zero_u64s(rt, count)`:
handles `count = 0`, OOM (`ret = 0#64`), and zero-initialized `optRawArray64`! -/
@[expose] def univAllocZeroU64sSpec (M : DecodeModel) : Spec [i64, i64] [i64] :=
  fun (rt, count, ()) m Q _ =>
    count.toNat * 8 < 2 ^ 64 ∧
    ∃ (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      (M.inv rt st roots ⋆ R) m ∧
      (∀ (st' : M.St) (m' : Mem 64),
        M.PreservesRoots st st' roots → (M.inv rt st' roots ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (p : BitVec 64) (st' : M.St) (tok : M.RawTok) (m' : Mem 64),
        count ≠ 0#64 → p ≠ 0#64 → M.PreservesRoots st st' roots →
        M.rawLive st' p (count.toNat * 8) tok →
        (∀ q szq tokq, M.rawLive st q szq tokq → q ≠ p) →
        (M.inv rt st' roots ⋆
          optRawArray64 M st' p (List.replicate count.toNat 0#64) (some tok) ⋆ R) m' →
        Q (p, ()) m')

theorem univAllocZeroU64sSpec_mono (M : DecodeModel) : SfSpecMono (univAllocZeroU64sSpec M) := by
  rintro ⟨rt, count, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hfit, st, roots, R, hm, hoom, hok⟩ imp
  exact ⟨hfit, st, roots, R, hm,
    fun st' m' hp hm' => imp _ _ (hoom st' m' hp hm'),
    fun p st' tok m' hc hp hpr hl hne hm' => imp _ _ (hok p st' tok m' hc hp hpr hl hne hm')⟩

theorem lk_sf_alloc_zero_u64s_univ_wp (M : DecodeModel) (Γ : Env)
    (hMal : Γ.Has "c0_mheap_malloc" (mheapMallocObjSpec M)) :
    ∀ xs m Q X, univAllocZeroU64sSpec M xs m Q X →
      Func.wp Γ lk_sf_alloc_zero_u64s.body xs m Q X := by
  rintro ⟨rt, count, ⟨⟩⟩ m Q X ⟨hfit, st, roots, R, hm, hoom, hok⟩
  refine lk_sf_alloc_zero_u64s_wp Γ (mheapMallocObjSpec_mono M) hMal (rt, count, ()) m Q X ?_
  dsimp only [lkSfAllocZeroU64sSpec]
  by_cases hc : count = 0#64
  · rw [ite_eq_left hc]; exact hoom st m (DecodeModel.PreservesRoots.refl st roots) hm
  · rw [ite_eq_right hc]
    have hcPos : 0 < count.toNat :=
      Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq h0)
    have hsh : (count <<< 3#64).toNat = count.toNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (3#64 : BitVec 64).toNat = 3 from rfl,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by rw [hsh]; omega, st, roots, R, hm,
      fun st' m' hp hm' => by dsimp only; rw [ite_eq_left rfl]; exact hoom st' m' hp hm',
      fun p st' tok m' hp hpr hl hne hm' => ?_⟩
    dsimp only; rw [ite_eq_right hp]
    rw [hsh] at hl hm'
    obtain ⟨olds, hlen, hArr⟩ := univ_region_to_array64 (base := p) (n := count.toNat) (by omega)
      (R := M.inv rt st' roots ⋆ M.rawSlack p (count.toNat * 8) tok ⋆ R) (m := m')
      (by framecalc using hm')
    refine ⟨olds, M.inv rt st' roots ⋆ M.rawSlack p (count.toNat * 8) tok ⋆ R,
      hlen, hfit, by framecalc using hArr, fun m2 hm2 => ?_⟩
    refine hok p st' tok m2 hc hp hpr hl hne ?_
    have hopt : (optRawArray64 M st' p (List.replicate count.toNat 0#64) (some tok) ⋆
        (M.inv rt st' roots ⋆ R)) m2 := by
      unfold optRawArray64
      rw [List.length_replicate, ite_eq_right (by omega)]
      have hsep : ((array64 p (List.replicate count.toNat 0#64) ⋆
          M.rawSlack p (count.toNat * 8) tok) ⋆ (M.inv rt st' roots ⋆ R)) m2 := by
        framecalc using hm2
      exact sep_mono (fun _ h => ⟨hp, hl, h⟩) hsep
    framecalc using hopt

/-- Universal soundness contract for `lk_sf_opt_table_get(table, len, idx, err_out)`:
returns `0#64` on `NO_IDX` (`0xFFFFFFFF`), sets `*err_out = 1#32` and returns `0#64` on
`idx ≥ len`, and calls `lk_inc(table[idx])` and returns `table[idx]` when `idx < len`! -/
@[expose] def univOptTableGetSpec (M : DecodeModel) : Spec [i64, i64, i32, i64] [i64] :=
  fun (table, len, idx, errOut, ()) m Q _ =>
    ∃ (α : Type) (toVal : α → LkDecVal) (rt : BitVec 64) (st : M.St)
      (ptrs : List (BitVec 64)) (vals : Array α) (roots : Bag) (err : BitVec 32)
      (R : Mem 64 → Prop),
      ptrs.length = len.toNat ∧ vals.size = ptrs.length ∧ len.toNat * 8 < 2 ^ 64 ∧
      TableDen M st ptrs vals toVal ∧
      (∀ q, 0 < bagOfNzList ptrs q → 0 < roots q) ∧
      (M.inv rt st roots ⋆ array64 table ptrs ⋆ cell (t := i32) errOut err ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : M.St) (err' : BitVec 32) (addBag : Bag) (m' : Mem 64),
        M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd addBag roots) ⋆ array64 table ptrs ⋆
          cell (t := i32) errOut err' ⋆ R) m' →
        (if res = 0#64 then addBag = bagEmpty else addBag = bagSingle res) →
        (err' = 0#32 → err = 0#32 ∧
          ∃ optV, univOptTableGet vals idx.toNat = some optV ∧
            match optV with
            | none => res = 0#64
            | some v => res ≠ 0#64 ∧ M.den st' res (toVal v)) →
        Q (res, ()) m'

theorem univOptTableGetSpec_mono (M : DecodeModel) : SfSpecMono (univOptTableGetSpec M) := by
  rintro ⟨tbl, len, idx, errOut, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨α, toVal, rt, st, ptrs, vals, roots, err, R, h1, h2, h3, h4, h5, hm, hk⟩ imp
  exact ⟨α, toVal, rt, st, ptrs, vals, roots, err, R, h1, h2, h3, h4, h5, hm,
    fun res st' err' ab m' hp hm' hab hok => imp _ _ (hk res st' err' ab m' hp hm' hab hok)⟩

theorem lk_sf_opt_table_get_univ_wp (M : DecodeModel) (Γ : Env)
    (hInc : Γ.Has "lk_inc" (lkIncObjSpec M)) :
    ∀ xs m Q X, univOptTableGetSpec M xs m Q X →
      Func.wp Γ lk_sf_opt_table_get.body xs m Q X := by
  dsimp [lk_sf_opt_table_get]
  rintro ⟨tbl, len, idx, errOut, ⟨⟩⟩ m Q X
    ⟨α, toVal, rt, st, ptrs, vals, roots, err, R, hlen, hsz, hfit, htd, hsub, hm, hk⟩
  unfold Func.wp lk_sf_opt_table_get_body
  by_cases hno : idx = 0xFFFFFFFF#32
  · subst hno
    sym => fsteps; ftactic =>
      refine hk 0#64 st err bagEmpty m (DecodeModel.PreservesRoots.refl st roots)
        (by rw [bagAdd_empty_left]; exact hm) (by simp) fun he => ⟨he, none, ?_, rfl⟩
      simp [univOptTableGet, univNoIdx]
  · have hidx64 : (idx.setWidth 64).toNat = idx.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
    by_cases hge : len.ule (idx.setWidth 64) = true
    · sym => fsteps; ftactic =>
        refine hk 0#64 st 1#32 bagEmpty _ (DecodeModel.PreservesRoots.refl st roots)
          (by rw [bagAdd_empty_left]; framecalc) (by simp) (fun h => absurd h (by decide))
    · have hltNat : idx.toNat < ptrs.length := by
        have h1 : ¬ len.toNat ≤ (idx.setWidth 64).toNat := by
          simpa [BitVec.ule, decide_eq_true_eq] using hge
        omega
      have hgeF : len.ule (idx.setWidth 64) = false := Bool.eq_false_iff.mpr hge
      have hm8 : idx.setWidth 64 * 8#64 = BitVec.ofNat 64 (idx.toNat * 8) := by
        rw [sfBv64MulEq (idx.setWidth 64) 8 (by decide) (by rw [hidx64]; omega), hidx64]
      have hcell := univ_array64_cell_at hltNat (by omega)
        (R := M.inv rt st roots ⋆ cell (t := i32) errOut err ⋆ R) (m := m) (by framecalc using hm)
      rw [← hm8] at hcell
      have hden := htd.2.1 idx.toNat (by omega) hltNat
      have hne := M.den_ne_zero st _ _ hden
      have hpos := hsub _ (bagOfNzList_pos_of_getElem hltNat hne)
      sym => fsteps; ftactic =>
        refine univ_wp_load_cell64 rfl hcell ?_
        refine sf_wp_call_m hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨rt, st, roots, array64 tbl ptrs ⋆ cell (t := i32) errOut err ⋆ R, hpos,
          by framecalc using hm, fun st' m' hp hm' => ?_⟩
        sym => fsteps; ftactic =>
          refine hk ptrs[idx.toNat] st' err (bagSingle ptrs[idx.toNat]) m' hp
            (by framecalc using hm') (by simp [hne]) fun he =>
              ⟨he, some (vals[idx.toNat]'(by omega)), ?_, hne, hp.1 _ _ hpos hden⟩
          have hneNo : idx.toNat ≠ univNoIdx := fun h => hno (BitVec.eq_of_toNat_eq h)
          simp [univOptTableGet, hneNo, show idx.toNat < vals.size by omega]

/-! ## 6. String & Index-List Decoders (`lk_sf_dec_string`, `lk_sf_dec_idx_list`) -/

/-- Universal `∀ bs : List UInt8` soundness contract for `lk_sf_dec_string(rt, c)`. -/
@[expose] def univDecStringSpec (M : DecodeModel) : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (err pad : BitVec 32)
      (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err pad ⋆
        bytes buf bs ⋆ R) m ∧
      ∀ (s : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ R) m' →
        (s ≠ 0#64 → err = 0#32 ∧ err' = 0#32 ∧ extra = bagSingle s ∧
          ∃ strBs, univDecString (bs.drop pos) = some (strBs, bs.drop pos') ∧
            M.denStr st' s strBs) →
        Q (s, ()) m'

theorem univDecStringSpec_mono (M : DecodeModel) : SfSpecMono (univDecStringSpec M) := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, bs, pos, err, pad, st, roots, R, hp, hf, hm, hk⟩ imp
  exact ⟨buf, bs, pos, err, pad, st, roots, R, hp, hf, hm,
    fun s pos' err' st' ex m' h1 h2 h3 h4 => imp _ _ (hk s pos' err' st' ex m' h1 h2 h3 h4)⟩

theorem lk_sf_dec_string_univ_wp (M : DecodeModel) (Γ : Env)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hAlloc : Γ.Has "lk_alloc_string" (lkAllocStringObjSpec M)) :
    ∀ xs m Q X, univDecStringSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_string.body xs m Q X := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q X ⟨buf, bs, pos, err, pad, st, roots, R, hpos, hfit, hm, hk⟩
  refine lk_sf_dec_string_wp Γ univCurU32Spec_mono (lkAllocStringObjSpec_mono M) hU32 hAlloc
    (rt, c, ()) m Q X ?_
  dsimp only [lkSfDecStringSpec]
  refine ⟨buf, bs, pos, err, pad, M.inv rt st roots ⋆ R, hpos, hfit, by framecalc using hm,
    fun slen32 pos1 err1 m1 hpos1 hm1 herr1 hu32 => ?_⟩
  let slen : BitVec 64 := slen32.setWidth 64
  have hslenNat : slen.toNat = slen32.toNat := by
    dsimp only [slen]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans slen32.isLt (by decide))]
  refine ⟨buf, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 pos1, err1, pad,
    M.inv rt st roots ⋆ bytes buf bs ⋆ R, by framecalc using hm1, ?_⟩
  have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos1 =
      BitVec.ofNat 64 (bs.length - pos1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  by_cases hbad : err1 ≠ 0#32 ∨ (65536#64 : BitVec 64).ult slen = true ∨
      (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos1).ult slen = true
  · rw [ite_eq_left hbad]
    intro m2 hm2
    exact hk 0#64 pos1 1#32 st bagEmpty m2 hpos1 (DecodeModel.PreservesRoots.refl st roots)
      (by rw [bagAdd_empty_left]; framecalc using hm2) (fun h => absurd rfl h)
  · rw [ite_eq_right hbad]
    have ⟨he1, hrest⟩ := not_or.mp hbad
    have ⟨hmax, hrem⟩ := not_or.mp hrest
    have he10 : err1 = 0#32 := Classical.not_not.mp he1
    have ⟨he0, _⟩ := herr1.mp he10
    have ⟨hpos1Eq, hu32Eq⟩ := hu32 he10
    have hmaxLe : slen.toNat ≤ 65536 := by
      have : ¬ 65536 < slen.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hmax
      omega
    have hremGe : pos1 + slen.toNat ≤ bs.length := by
      rw [hsub] at hrem
      have : ¬ bs.length - pos1 < slen.toNat := by
        simpa [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length - pos1 < 2 ^ 64),
          decide_eq_true_eq] using hrem
      omega
    let strBs := (bs.drop pos1).take slen.toNat
    have hstrLen : strBs.length = slen.toNat := by
      dsimp only [strBs]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
    have hslice := univ_bytes_slice_of_bytes (pos := pos1) (n := slen.toNat) hremGe (by omega)
      (R := M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) err1 pad ⋆ R)
      (m := m1) (by framecalc using hm1)
    refine ⟨strBs, _, hstrLen, hslice, ?_⟩
    have hszEq : slen + 1#64 = BitVec.ofNat 64 (strBs.length + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hstrLen,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hutfEq : sfUtf8Len strBs = univUtf8Len strBs := by
      induction strBs with
      | nil => rfl
      | cons _ _ ihu => simp only [sfUtf8Len, univUtf8Len, ihu]
    refine ⟨strBs, st, roots,
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) err1 pad ⋆
      bytes buf bs ⋆ R, hszEq, hszEq, by rw [hutfEq], by omega, by framecalc using hm1,
      fun st' ex m2 hp hm2 => ?_, fun s P m2 hs hreg hfin => ?_⟩
    · dsimp only; rw [ite_eq_left rfl]
      unfold sfCursorMem at hm2
      refine ⟨err1, _, by framecalc using hm2, fun m3 hm3 => ?_⟩
      exact hk 0#64 pos1 2#32 st' ex m3 hpos1 hp
        (by unfold sfCursorMem; framecalc using hm3) (fun h => absurd rfl h)
    · dsimp only; rw [ite_eq_right hs]
      have hslice2 := univ_bytes_slice_of_bytes (pos := pos1) (n := slen.toNat) hremGe (by omega)
        (R := region (s + 32#64) (strBs.length + 1) ⋆ P ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) err1 pad ⋆ R)
        (m := m2) (by framecalc using hreg)
      refine ⟨P ⋆ bytes buf (bs.take pos1) ⋆
          bytes (buf + BitVec.ofNat 64 (pos1 + slen.toNat)) (bs.drop (pos1 + slen.toNat)) ⋆ R,
        by framecalc using hslice2, fun m3 hm3 => ?_⟩
      have hrecomb : (bytes (s + 32#64) (strBs ++ [0]) ⋆ P ⋆
          (sfCursorMem c buf (BitVec.ofNat 64 bs.length)
            (BitVec.ofNat 64 (pos1 + slen.toNat)) err1 pad ⋆ bytes buf bs ⋆ R)) m3 := by
        have hposAdd : BitVec.ofNat 64 pos1 + slen = BitVec.ofNat 64 (pos1 + slen.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hposAdd] at hm3
        have hsp1 := univ_bytes_split_at buf bs pos1 (by omega) (by omega)
        have hsp2 := univ_bytes_split_at (buf + BitVec.ofNat 64 pos1) (bs.drop pos1) slen.toNat
          (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
        rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add] at hsp2
        rw [hsp1, hsp2]
        framecalc using hm3
      obtain ⟨st', hp', hdenS, hm3'⟩ := hfin _ m3 hrecomb
      refine hk s (pos1 + slen.toNat) err1 st' (bagSingle s) m3 (by omega) hp'
        (by framecalc using hm3') fun _ => ⟨he0, he10, rfl, strBs, ?_, hdenS⟩
      dsimp only [univDecString, bind, Option.bind]
      rw [hu32Eq]; dsimp only
      rw [ite_eq_right (by omega : ¬ slen32.toNat > 65536)]
      rw [← hslenNat, univDecBytesExact_of_drop slen.toNat bs pos1 hremGe]

/-! ## 7. Universal `∀ bs` Index-List Decoder (`lk_sf_dec_idx_list`) -/

/-- Polymorphic universal `∀ bs : List UInt8` contract for `lk_sf_dec_idx_list`:
works for BOTH `names` (`LkName`) and `levels` (`LkLevel`) tables! -/
@[expose] def univDecIdxListSpec (M : DecodeModel) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, c, table, tableLen, ()) m Q _ =>
    ∃ (α : Type) (toElem : α → LkDecVal) (toList : List α → LkDecVal)
      (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (err pad : BitVec 32)
      (st : M.St) (ptrs : List (BitVec 64)) (vals : Array α) (roots : Bag)
      (R : Mem 64 → Prop),
      LkDecScalarVal 1#64 (toList []) ∧
      (∀ x xs, LkDecListConsStep (toElem x) (toList xs) (toList (x :: xs))) ∧
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      ptrs.length = tableLen.toNat ∧ vals.size = ptrs.length ∧ tableLen.toNat * 8 < 2 ^ 64 ∧
      TableDen M st ptrs vals toElem ∧
      (∀ q, 0 < bagOfNzList ptrs q → 0 < roots q) ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err pad ⋆
        bytes buf bs ⋆ array64 table ptrs ⋆ R) m ∧
      ∀ (res : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ array64 table ptrs ⋆ R) m' →
        (res ≠ 0#64 → err = 0#32 ∧ err' = 0#32 ∧ extra = bagSingle res ∧
          ∃ xs : List α, univDecIdxList vals (bs.drop pos) = some (xs, bs.drop pos') ∧
            M.den st' res (toList xs)) →
        Q (res, ()) m'

theorem univDecIdxListSpec_mono (M : DecodeModel) : SfSpecMono (univDecIdxListSpec M) := by
  rintro ⟨rt, c, tbl, tlen, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨α, tE, tL, buf, bs, pos, err, pad, st, ptrs, vals, roots, R,
     hNil, hCons, hp, hf, hl, hs, hfit, htd, hsub, hm, hk⟩ imp
  exact ⟨α, tE, tL, buf, bs, pos, err, pad, st, ptrs, vals, roots, R,
    hNil, hCons, hp, hf, hl, hs, hfit, htd, hsub, hm,
    fun res pos' err' st' ex m' h1 h2 h3 h4 => imp _ _ (hk res pos' err' st' ex m' h1 h2 h3 h4)⟩

theorem lk_sf_dec_idx_list_univ_wp (M : DecodeModel) (Γ : Env)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hNil : Γ.Has "lk_list_nil" (lkConstScalarSpec 1#64))
    (hInc : Γ.Has "lk_inc" (lkIncObjSpec M))
    (hDec : Γ.Has "lk_dec" (lkDecObjSpec M))
    (hCons : Γ.Has "lk_list_cons" (lkCtor2ObjSpec M LkDecListConsStep)) :
    ∀ xs m Q X, univDecIdxListSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_idx_list.body xs m Q X := by
  dsimp [lk_sf_dec_idx_list]
  rintro ⟨rt, c, tbl, tlen, ⟨⟩⟩ m Q X
    ⟨α, tE, tL, buf, bs, pos, err, pad, st, ptrs, tVals, roots, R,
     hNilSc, hConsStep, hpos, hfit, hlen, hsz, hfit8, htd, hsub, hm, hk⟩
  unfold Func.wp lk_sf_dec_idx_list_body
  refine sf_wp_call_m hU32 univCurU32Spec_mono
    ⟨buf, bs, pos, err, pad, M.inv rt st roots ⋆ array64 tbl ptrs ⋆ R,
      hpos, hfit, by framecalc using hm, fun cnt32 pos1 err1 m1 hpos1 hm1 herr1 hu32 => ?_⟩
    (fun _ _ h => h)
  dsimp only
  let cnt : BitVec 64 := cnt32.setWidth 64
  have hcntNat : cnt.toNat = cnt32.toNat := by
    dsimp only [cnt]
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans cnt32.isLt (by decide))]
  have hsubPos : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos1 =
      BitVec.ofNat 64 (bs.length - pos1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  unfold sfCursorMem at hm1
  by_cases hbad : err1 ≠ 0#32 ∨ (256#64 : BitVec 64).ult cnt = true ∨
      (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos1).ult (cnt <<< 2#64) = true
  · sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      have hFail : _J () m1 := by
        apply hJ; sym => fsteps; ftactic =>
          exact hk 0#64 pos1 1#32 st bagEmpty _ hpos1 (DecodeModel.PreservesRoots.refl st roots)
            (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
      clear hJ
      rcases hbad with he | h1 | h2
      · sym => fsteps
      · by_cases he : err1 ≠ 0#32; · sym => fsteps
        have he0 : err1 = 0#32 := Classical.not_not.mp he; subst he0; sym => fsteps
      · by_cases he : err1 ≠ 0#32; · sym => fsteps
        have he0 : err1 = 0#32 := Classical.not_not.mp he; subst he0
        by_cases h1 : (256#64 : BitVec 64).ult cnt = true; · sym => fsteps
        have h1f : (256#64 : BitVec 64).ult cnt = false := Bool.eq_false_iff.mpr h1
        sym => fsteps
  · have ⟨he1, hrest⟩ := not_or.mp hbad
    have ⟨hmax, hrem⟩ := not_or.mp hrest
    have he10 : err1 = 0#32 := Classical.not_not.mp he1; subst he10
    have ⟨he0, _⟩ := herr1.mp rfl
    have ⟨_, hu32Eq⟩ := hu32 rfl
    have hmaxF : (256#64 : BitVec 64).ult cnt = false := Bool.eq_false_iff.mpr hmax
    have hremF : (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos1).ult (cnt <<< 2#64) = false :=
      Bool.eq_false_iff.mpr hrem
    have hcntLe : cnt.toNat ≤ 256 := by
      have : ¬ 256 < cnt.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hmaxF
      omega
    have hsh2 : cnt <<< 2#64 = BitVec.ofNat 64 (cnt.toNat * 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hremGe : pos1 + cnt.toNat * 4 ≤ bs.length := by
      rw [hsubPos, hsh2] at hremF
      have : ¬ bs.length - pos1 < cnt.toNat * 4 := by
        simpa [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length - pos1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cnt.toNat * 4 < 2 ^ 64), decide_eq_true_eq] using hremF
      omega
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
      sym => fsteps; ftactic =>
        refine sf_wp_call_scalar hNil ?_
        obtain ⟨st0, hp0, hden0, hm0⟩ := M.scalar_intro rt st roots 1#64 (tL [])
          (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
           bytes buf bs ⋆ array64 tbl ptrs ⋆ R) m1 hNilSc
          (by unfold sfCursorMem; framecalc using hm1)
        clear hm1
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun p => (p.2, p.1, ())) (fun p => p.1.toNat)
            (fun p ml => ∃ (stL : M.St) (xsL : List α),
              p.1.toNat ≤ cnt.toNat ∧ p.2 ≠ 0#64 ∧ M.PreservesRoots st stL roots ∧
              M.den stL p.2 (tL xsL) ∧
              univDecIdxListAux tVals (cnt.toNat - p.1.toNat) (bs.drop (pos1 + p.1.toNat * 4)) =
                some (xsL, bs.drop (pos1 + cnt.toNat * 4)) ∧
              (M.inv rt stL (bagAdd (bagSingle p.2) roots) ⋆
                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                bytes buf bs ⋆ array64 tbl ptrs ⋆ R) ml)
            (fun _L hL => by
              dsimp only [wp, vals, Arg.val]
              exact hL (cnt, 1#64) m1 ⟨st0, [], Nat.le_refl _,
                show (1#64 : BitVec 64) ≠ 0#64 by decide,
                hp0, hden0, by simp [univDecIdxListAux], by framecalc using hm0⟩)
            fun _L ⟨k, acc⟩ ml ⟨stL, xsL, hkle, haccNe, hpL, hdenL, hdecL, hml⟩ ih => ?_
          dsimp only [Blocks.get, Prod.fst, Prod.snd] at hkle haccNe hpL hdenL hdecL hml ⊢
          by_cases hkPos : 0 < k.toNat
          · have hgt : (0#64 : BitVec 64).ult k = true := by
              unfold BitVec.ult; change decide (0 < k.toNat) = true; exact decide_eq_true hkPos
            let k1 : BitVec 64 := k - 1#64
            have hk1Nat : k1.toNat = k.toNat - 1 := by
              dsimp only [k1]
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)]
              rfl
            have hk1Lt : k1.toNat < cnt.toNat := by omega
            have hshk1 : k1 <<< 2#64 = BitVec.ofNat 64 (k1.toNat * 4) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.shiftLeft_eq,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hposK : BitVec.ofNat 64 pos1 + (k1 <<< 2#64) =
                BitVec.ofNat 64 (pos1 + k1.toNat * 4) := by
              rw [hshk1, ← BitVec.ofNat_add]
            have hposK4 : pos1 + k1.toNat * 4 + 4 ≤ bs.length := by omega
            obtain ⟨Rb, hcells4⟩ := univ_bytes_cells4_at hposK4 hfit (m := ml)
              (R := M.inv rt stL (bagAdd (bagSingle acc) roots) ⋆
                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                array64 tbl ptrs ⋆ R) (by framecalc using hml)
            rw [← hposK] at hcells4
            let idx32 : BitVec 32 :=
              (bs[pos1 + k1.toNat * 4]'(by omega)).toBitVec.setWidth 32 |||
              ((bs[pos1 + k1.toNat * 4 + 1]'(by omega)).toBitVec.setWidth 32 <<< 8#32) |||
              ((bs[pos1 + k1.toNat * 4 + 2]'(by omega)).toBitVec.setWidth 32 <<< 16#32) |||
              ((bs[pos1 + k1.toNat * 4 + 3]'(by omega)).toBitVec.setWidth 32 <<< 24#32)
            let idx64 : BitVec 64 := idx32.setWidth 64
            have hidxNat : idx64.toNat = idx32.toNat := by
              dsimp only [idx64]
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans idx32.isLt (by decide))]
            by_cases hge : tlen.ule idx64 = true
            · clear ih
              have hKeepMl : ∃ _ : Unit, (M.inv rt stL (bagAdd (bagSingle acc) roots) ⋆
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                  bytes buf bs ⋆ array64 tbl ptrs ⋆ R) ml := ⟨(), hml⟩
              clear hml
              sym => fsteps; ftactic =>
                rcases hKeepMl with ⟨_, hml⟩; clear hcells4
                refine sf_wp_call_m hDec (lkDecObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨stL, roots,
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                  bytes buf bs ⋆ array64 tbl ptrs ⋆ R, by framecalc using hml,
                  fun _ stE exE mE hpE hmE => ?_⟩
                unfold sfCursorMem at hmE
                sym => fsteps; ftactic =>
                  exact hk 0#64 pos1 1#32 stE exE _ hpos1 (hpL.trans hpE)
                    (by unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
            · have hgeF : tlen.ule idx64 = false := Bool.eq_false_iff.mpr hge
              have hidxLt : idx32.toNat < ptrs.length := by
                have : ¬ tlen.toNat ≤ idx64.toNat := by
                  simpa [BitVec.ule, decide_eq_true_eq] using hgeF
                omega
              have hm8 : idx64 * 8#64 = BitVec.ofNat 64 (idx32.toNat * 8) := by
                rw [sfBv64MulEq idx64 8 (by decide) (by omega), hidxNat]
              have hitemCell := univ_array64_cell_at hidxLt (by omega)
                (R := M.inv rt stL (bagAdd (bagSingle acc) roots) ⋆
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                  bytes buf bs ⋆ R) (m := ml) (by framecalc using hml)
              rw [← hm8] at hitemCell
              have hdenItem0 := htd.2.1 idx32.toNat (by omega) hidxLt
              have hitemNe := M.den_ne_zero st _ _ hdenItem0
              have hitemRoot := hsub _ (bagOfNzList_pos_of_getElem hidxLt hitemNe)
              have hdenItemL := hpL.1 _ _ hitemRoot hdenItem0
              have hitemPosL : 0 < bagAdd (bagSingle acc) roots (ptrs[idx32.toNat]'hidxLt) :=
                bagAdd_pos_right hitemRoot
              have hKeepMl : ∃ _ : Unit, (M.inv rt stL (bagAdd (bagSingle acc) roots) ⋆
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                  bytes buf bs ⋆ array64 tbl ptrs ⋆ R) ml := ⟨(), hml⟩
              have hKeepItem : ∃ _ : Unit, ∃ Ri, (cell64 (tbl + idx64 * 8#64)
                  (ptrs[idx32.toNat]'hidxLt) ⋆ Ri) ml := ⟨(), _, hitemCell⟩
              clear hml hitemCell
              sym => fsteps; ftactic =>
                rcases hKeepMl with ⟨_, hml⟩
                rcases hKeepItem with ⟨_, Ri, hitemCell⟩; clear hcells4
                refine univ_wp_load_cell64 rfl hitemCell ?_
                refine sf_wp_call_m hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨rt, stL, bagAdd (bagSingle acc) roots,
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                  bytes buf bs ⋆ array64 tbl ptrs ⋆ R, hitemPosL, by framecalc using hml,
                  fun stI mI hpI hmI => ?_⟩
                have hdenItemI := hpI.1 _ _ hitemPosL hdenItemL
                have hdenAccI := hpI.1 _ _ (bagAdd_pos_left (bagSingle_pos acc)) hdenL
                have hpI_r : M.PreservesRoots stL stI roots :=
                  DecodeModel.PreservesRoots.of_add_right hpI
                sym => fsteps; ftactic =>
                  refine sf_wp_call_m hCons (lkCtor2ObjSpec_mono M LkDecListConsStep) ?_
                    (fun _ _ h => h)
                  refine ⟨stI, roots, tE (tVals[idx32.toNat]'(by omega)), tL xsL,
                    tL ((tVals[idx32.toNat]'(by omega)) :: xsL),
                    sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                    bytes buf bs ⋆ array64 tbl ptrs ⋆ R,
                    hConsStep _ _, hdenItemI, hdenAccI, by framecalc using hmI,
                    fun stO exO mO hpO hmO => ?_, fun acc' st' m' hacc' hp' hden' hm' => ?_⟩
                  · clear ih
                    unfold sfCursorMem at hmO
                    sym => fsteps; ftactic =>
                      exact hk 0#64 pos1 2#32 stO exO _ hpos1 ((hpL.trans hpI_r).trans hpO)
                        (by unfold sfCursorMem; framecalc) (fun h => absurd rfl h)
                  · have huStep : univDecU32 (bs.drop (pos1 + k1.toNat * 4)) =
                        some (idx32.toNat, bs.drop (pos1 + (k1.toNat + 1) * 4)) := by
                      have h1 := univDecU32_of_drop hposK4
                      rw [show pos1 + k1.toNat * 4 + 4 = pos1 + (k1.toNat + 1) * 4 by omega] at h1
                      exact h1
                    have hdecNext : univDecIdxListAux tVals (cnt.toNat - k1.toNat)
                        (bs.drop (pos1 + k1.toNat * 4)) =
                        some ((tVals[idx32.toNat]'(by omega)) :: xsL,
                          bs.drop (pos1 + cnt.toNat * 4)) := by
                      refine univDecIdxListAux_step_back hk1Lt huStep
                        (by simp [show idx32.toNat < tVals.size by omega]) ?_
                      rw [show k1.toNat + 1 = k.toNat by omega]; exact hdecL
                    have hnext := ih (k1, acc') m' (by dsimp only; rw [hk1Nat]; omega)
                      ⟨st', (tVals[idx32.toNat]'(by omega)) :: xsL,
                        by dsimp only; rw [hk1Nat]; omega,
                        hacc', (hpL.trans hpI_r).trans hp', hden', hdecNext,
                        by framecalc using hm'⟩
                    clear ih; sym => fsteps
          · have hk0 : k = 0#64 := BitVec.eq_of_toNat_eq
              (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
            subst hk0; clear ih
            unfold sfCursorMem at hml
            sym => fsteps; ftactic =>
              have hposEnd : BitVec.ofNat 64 pos1 + (cnt <<< 2#64) =
                  BitVec.ofNat 64 (pos1 + cnt.toNat * 4) := by
                rw [hsh2, ← BitVec.ofNat_add]
              refine hk acc (pos1 + cnt.toNat * 4) 0#32 stL (bagSingle acc) _ hremGe hpL
                (by unfold sfCursorMem; rw [← hposEnd]; framecalc) fun _ =>
                  ⟨he0, rfl, rfl, xsL, ?_, hdenL⟩
              dsimp only [univDecIdxList, bind, Option.bind]
              rw [hu32Eq]; dsimp only
              rw [ite_eq_right (by omega : ¬ cnt32.toNat > 256)]
              rw [← hcntNat]
              simpa using hdecL

/-! ## 8. Universal `∀ bs` Name-Table Decoder (`lk_sf_dec_names`) -/

/-- Universal `∀ bs : List UInt8` soundness contract for `lk_sf_dec_names(rt, c, names, num_names)`.
Handles ALL tags (`0` anon, `1` str, `2` num, invalid), bounds checks (`pre >= i`), cursor errors,
and OOM (`s == 0`, `nv == 0`, `nm == 0`), preserving `TableDen` on BOTH success & partial error! -/
@[expose] def univDecNamesSpec (M : DecodeModel) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, c, namesPtr, numNames, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (rest : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧ numNames.toNat * 8 < 2 ^ 64 ∧
      (M.inv rt st rest ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ array64 namesPtr (List.replicate numNames.toNat 0#64) ⋆ R) m ∧
      ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
        (ptrs' : List (BitVec 64)) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → ptrs'.length = numNames.toNat →
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra (bagAdd (bagOfNzList ptrs') rest)) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ array64 namesPtr ptrs' ⋆ R) m' →
        (ok ≠ 0#32 → err' = 0#32 ∧ extra = bagEmpty ∧
          ∃ (vals : Array LkName), vals.size = numNames.toNat ∧
            TableDen M st' ptrs' vals LkDecVal.name ∧
            univDecNamesAux numNames.toNat #[] (bs.drop pos) = some (vals, bs.drop pos')) →
        Q (ok, ()) m'

theorem univDecNamesSpec_mono (M : DecodeModel) : SfSpecMono (univDecNamesSpec M) := by
  rintro ⟨rt, c, np, nn, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, bs, pos, pad, st, rest, R, h1, h2, h3, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, rest, R, h1, h2, h3, hm,
    fun ok pos' err' st' ptrs' ex m' a b c d e =>
      imp _ _ (hk ok pos' err' st' ptrs' ex m' a b c d e)⟩

private theorem univDecNamesAux_concat :
    ∀ (k1 k2 : Nat) (acc : Array LkName) (bs0 bs1 bs2 : List UInt8) (a1 a2 : Array LkName),
      univDecNamesAux k1 acc bs0 = some (a1, bs1) →
      univDecNamesAux k2 a1 bs1 = some (a2, bs2) →
      univDecNamesAux (k1 + k2) acc bs0 = some (a2, bs2)
  | 0, k2, acc, bs0, bs1, bs2, a1, a2, h1, h2 => by
    simp only [univDecNamesAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | k1 + 1, k2, acc, bs0, bs1, bs2, a1, a2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    dsimp only [univDecNamesAux, bind, Option.bind] at h1 ⊢
    cases hu8 : univDecU8 bs0 with
    | none => rw [hu8] at h1; cases h1
    | some p1 =>
      rw [hu8] at h1; dsimp only at h1 ⊢
      rcases p1 with ⟨tag, r1⟩
      by_cases ht0 : (tag == 0) = true
      · rw [ite_eq_left ht0] at h1 ⊢
        exact univDecNamesAux_concat k1 k2 _ r1 bs1 bs2 a1 a2 h1 h2
      · rw [ite_eq_right ht0] at h1 ⊢
        by_cases ht1 : (tag == 1) = true
        · rw [ite_eq_left ht1] at h1 ⊢
          cases hu32 : univDecU32 r1 with
          | none => rw [hu32] at h1; cases h1
          | some p2 =>
            rw [hu32] at h1; dsimp only at h1 ⊢
            cases hget : acc[p2.1]? with
            | none => rw [hget] at h1; cases h1
            | some pnm =>
              rw [hget] at h1; dsimp only at h1 ⊢
              cases hstr : univDecString p2.2 with
              | none => rw [hstr] at h1; cases h1
              | some p3 =>
                rw [hstr] at h1; dsimp only at h1 ⊢
                exact univDecNamesAux_concat k1 k2 _ p3.2 bs1 bs2 a1 a2 h1 h2
        · rw [ite_eq_right ht1] at h1 ⊢
          by_cases ht2 : (tag == 2) = true
          · rw [ite_eq_left ht2] at h1 ⊢
            cases hu32 : univDecU32 r1 with
            | none => rw [hu32] at h1; cases h1
            | some p2 =>
              rw [hu32] at h1; dsimp only at h1 ⊢
              cases hu64 : univDecU64 p2.2 with
              | none => rw [hu64] at h1; cases h1
              | some p3 =>
                rw [hu64] at h1; dsimp only at h1 ⊢
                cases hget : acc[p2.1]? with
                | none => rw [hget] at h1; cases h1
                | some pnm =>
                  rw [hget] at h1; dsimp only at h1 ⊢
                  exact univDecNamesAux_concat k1 k2 _ p3.2 bs1 bs2 a1 a2 h1 h2
          · rw [ite_eq_right ht2] at h1; cases h1

theorem lk_sf_dec_names_univ_wp (M : DecodeModel) (Γ : Env)
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hDecStr : Γ.Has "lk_sf_dec_string" (univDecStringSpec M))
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecNamesSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_names.body xs m Q X := by
  dsimp [lk_sf_dec_names]
  rintro ⟨rt, c, namesPtr, numNames, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, rest, R, hpos, hfit, hfit8, hm, hk⟩
  unfold Func.wp lk_sf_dec_names_body
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numNames.toNat - i.toNat)
    (fun i ml => ∃ (stL : M.St) (posL : Nat) (ptrsL : List (BitVec 64)) (valsL : Array LkName),
      i.toNat ≤ numNames.toNat ∧ posL ≤ bs.length ∧
      ptrsL.length = numNames.toNat ∧ valsL.size = i.toNat ∧
      M.PreservesRoots st stL rest ∧ TableDen M stL ptrsL valsL LkDecVal.name ∧
      univDecNamesAux i.toNat #[] (bs.drop pos) = some (valsL, bs.drop posL) ∧
      (M.inv rt stL (bagAdd (bagOfNzList ptrsL) rest) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posL) 0#32 pad ⋆
        bytes buf bs ⋆ array64 namesPtr ptrsL ⋆ R) ml)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      refine hL 0#64 m ⟨st, pos, List.replicate numNames.toNat 0#64, #[], Nat.zero_le _, hpos,
        List.length_replicate, rfl, DecodeModel.PreservesRoots.refl st rest,
        TableDen.init M st numNames.toNat LkDecVal.name, rfl, ?_⟩
      rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; exact hm)
    fun _L i ml ⟨stL, posL, ptrsL, valsL, hile, hposL, hlenL, hszL, hpL, htdL, hdecL, hml⟩ ih => ?_
  dsimp only [Blocks.get] at hile hposL hlenL hszL hpL htdL hdecL hml ⊢
  by_cases hilt : i.toNat < numNames.toNat
  · have hult : i.ult numNames = true := by simp [BitVec.ult, hilt]
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := sfBv64MulEq i 8 (by decide) (by omega)
    let curRoots := bagAdd (bagOfNzList ptrsL) rest
    have hErrRet (posE : Nat) (errE : BitVec 32) (stE : M.St) (exE : Bag) (mE : Mem 64)
        (hposE : posE ≤ bs.length) (hpE : M.PreservesRoots stL stE curRoots)
        (hmE : (M.inv rt stE (bagAdd exE curRoots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posE) errE pad ⋆
          bytes buf bs ⋆ array64 namesPtr ptrsL ⋆ R) mE) : Q (0#32, ()) mE :=
      hk 0#32 posE errE stE ptrsL exE mE hposE hlenL
        (hpL.trans (DecodeModel.PreservesRoots.of_add_right hpE)) hmE (fun h => absurd rfl h)
    have hStep (st' : M.St) (pos' : Nat) (nmPtr : BitVec 64) (nmVal : LkName) (m' : Mem 64)
        (hpos' : pos' ≤ bs.length) (hpr' : M.PreservesRoots stL st' curRoots)
        (hden' : M.den st' nmPtr (.name nmVal))
        (hstepDec : univDecNamesAux 1 valsL (bs.drop posL) = some (valsL.push nmVal, bs.drop pos'))
        (hm' : (M.inv rt st' (bagAdd (bagSingle nmPtr) curRoots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') 0#32 pad ⋆
          bytes buf bs ⋆ array64 namesPtr (ptrsL.set i.toNat nmPtr) ⋆ R) m') :
        _L (i + 1#64, ()) m' := by
      have hiLt : i.toNat < ptrsL.length := by omega
      have hbagEq : bagOfNzList (ptrsL.set i.toNat nmPtr) =
          bagAdd (bagSingle nmPtr) (bagOfNzList ptrsL) :=
        bagOfNzList_set_zero hiLt (htdL.2.2 i.toNat hiLt (by omega))
          (M.den_ne_zero st' nmPtr _ hden')
      have htdNext : TableDen M st' (ptrsL.set i.toNat nmPtr) (valsL.push nmVal) LkDecVal.name := by
        rw [← hszL]
        exact (htdL.preserve (fun _ hq => bagAdd_pos_left hq) hpr'.1).push (by omega) hden'
      refine ih (i + 1#64) m' (by rw [hi1]; omega)
        ⟨st', pos', ptrsL.set i.toNat nmPtr, valsL.push nmVal, by rw [hi1]; omega, hpos',
          by simp [hlenL], by simp [hszL, hi1],
          hpL.trans (DecodeModel.PreservesRoots.of_add_right hpr'), htdNext,
          by rw [hi1]; exact univDecNamesAux_concat i.toNat 1 #[] (bs.drop pos)
              (bs.drop posL) (bs.drop pos') valsL (valsL.push nmVal) hdecL hstepDec,
          by rw [hbagEq, bagAdd_assoc]; exact hm'⟩
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU8 univCurU8Spec_mono
        ⟨buf, bs, posL, 0#32, pad, M.inv rt stL curRoots ⋆ array64 namesPtr ptrsL ⋆ R,
          hposL, hfit, by framecalc using hml, fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
        (fun _ _ h => h)
      unfold sfCursorMem at hm1
      by_cases he1 : err1 ≠ 0#32
      · clear ih hStep
        sym => fsteps; ftactic =>
          exact hErrRet pos1 err1 stL bagEmpty m1 hpos1 (DecodeModel.PreservesRoots.refl _ _)
            (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc using hm1)
      · have he10 : err1 = 0#32 := Classical.not_not.mp he1; subst he10
        have ⟨_, hu8Eq⟩ := hu8 rfl
        by_cases ht0 : tag = 0#32
        · subst ht0
          sym => fsteps; ftactic =>
            refine sf_wp_call_scalar hB.hNameAnon ?_
            obtain ⟨st2, hp2, hden2, hm2⟩ := M.scalar_intro rt stL curRoots 1#64 (.name .anonymous)
              (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
               bytes buf bs ⋆ array64 namesPtr ptrsL ⋆ R) m1
              LkDecScalarVal.nameAnon (by unfold sfCursorMem; framecalc using hm1)
            have hiLt : i.toNat < ptrsL.length := by omega
            have hcell := univ_array64_cell_at hiLt (by omega)
              (R := M.inv rt st2 (bagAdd (bagSingle 1#64) curRoots) ⋆
                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                bytes buf bs ⋆ R) (m := m1) (by framecalc using hm2)
            rw [← hm8] at hcell; clear ih hm1 hm2 hErrRet
            have hNext : ∃ _ : Unit, ∀ st' pos' nmPtr nmVal m', pos' ≤ bs.length →
                M.PreservesRoots stL st' curRoots → M.den st' nmPtr (.name nmVal) →
                univDecNamesAux 1 valsL (bs.drop posL) = some (valsL.push nmVal, bs.drop pos') →
                (M.inv rt st' (bagAdd (bagSingle nmPtr) curRoots) ⋆
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') 0#32 pad ⋆
                  bytes buf bs ⋆ array64 namesPtr (ptrsL.set i.toNat nmPtr) ⋆ R) m' →
                _L (i + 1#64, ()) m' := ⟨(), hStep⟩
            clear hStep
            sym => fsteps_nogrp; ftactic =>
              rename_i m3 hm3
              rcases hNext with ⟨_, hStep⟩
              have hset := univ_array64_set_at hiLt (v := 1#64) (by omega)
                (R := M.inv rt st2 (bagAdd (bagSingle 1#64) curRoots) ⋆
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
                  bytes buf bs ⋆ R) (m := m3) (by rw [← hm8]; framecalc using hm3)
              have hdec1 : univDecNamesAux 1 valsL (bs.drop posL) =
                  some (valsL.push .anonymous, bs.drop pos1) := by
                dsimp only [univDecNamesAux, bind, Option.bind]; rw [hu8Eq]; rfl
              exact hStep st2 pos1 1#64 .anonymous m3 hpos1 hp2 hden2 hdec1
                (by framecalc using hset)
        · by_cases ht1 : tag = 1#32
          · subst ht1
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hU32 univCurU32Spec_mono
                ⟨buf, bs, pos1, 0#32, pad, M.inv rt stL curRoots ⋆ array64 namesPtr ptrsL ⋆ R,
                  hpos1, hfit, by unfold sfCursorMem; framecalc using hm1,
                  fun pre32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩ (fun _ _ h => h)
              let pre : BitVec 64 := pre32.setWidth 64
              have hpreNat : pre.toNat = pre32.toNat := by
                dsimp only [pre]; rw [BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (Nat.lt_trans pre32.isLt (by decide))]
              unfold sfCursorMem at hm2
              by_cases hbad1 : err2 ≠ 0#32 ∨ i.ule pre = true
              · clear ih hStep
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                  have hFail : _J () m2 := by
                    apply hJ; sym => fsteps; ftactic =>
                      exact hErrRet pos2 1#32 stL bagEmpty _ hpos2
                        (DecodeModel.PreservesRoots.refl _ _)
                        (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc)
                  clear hJ
                  rcases hbad1 with he2 | hge
                  · sym => fsteps
                  · by_cases he2 : err2 ≠ 0#32; · sym => fsteps
                    have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20; sym => fsteps
              · have ⟨he2n, hgen⟩ := not_or.mp hbad1
                have he20 : err2 = 0#32 := Classical.not_not.mp he2n; subst he20
                have hgeF : i.ule pre = false := Bool.eq_false_iff.mpr hgen
                have hpreLt : pre32.toNat < i.toNat := by
                  have : ¬ i.toNat ≤ pre.toNat := by
                    simpa [BitVec.ule, decide_eq_true_eq] using hgeF
                  omega
                have ⟨_, hu32Eq⟩ := hu32 rfl
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
                  sym => fsteps; ftactic =>
                    refine sf_wp_call_m hDecStr (univDecStringSpec_mono M) ?_ (fun _ _ h => h)
                    refine ⟨buf, bs, pos2, 0#32, pad, stL, curRoots, array64 namesPtr ptrsL ⋆ R,
                      hpos2, hfit, by unfold sfCursorMem; framecalc using hm2,
                      fun s pos3 err3 st3 ex3 m3 hpos3 hp3 hm3 hsOk => ?_⟩
                    by_cases hs0 : s = 0#64
                    · subst hs0; clear ih hStep
                      sym => fsteps; ftactic =>
                        exact hErrRet pos3 err3 st3 ex3 m3 hpos3 hp3 (by framecalc using hm3)
                    · obtain ⟨_, he30, hex3, strBs, hstrDec, hdenStr⟩ := hsOk hs0
                      subst he30; subst hex3
                      have hpreLtL : pre32.toNat < ptrsL.length := by omega
                      have hm8p : pre * 8#64 = BitVec.ofNat 64 (pre32.toNat * 8) := by
                        rw [sfBv64MulEq pre 8 (by decide) (by omega), hpreNat]
                      have hpreCell := univ_array64_cell_at hpreLtL (by omega)
                        (R := M.inv rt st3 (bagAdd (bagSingle s) curRoots) ⋆
                          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                            0#32 pad ⋆ bytes buf bs ⋆ R) (m := m3) (by framecalc using hm3)
                      rw [← hm8p] at hpreCell
                      have hdenPre0 := htdL.2.1 pre32.toNat (by omega) hpreLtL
                      have hprePosC : 0 < curRoots (ptrsL[pre32.toNat]'hpreLtL) :=
                        bagAdd_pos_left (bagOfNzList_pos_of_getElem hpreLtL
                          (M.den_ne_zero stL _ _ hdenPre0))
                      have hdenPre3 := hp3.1 _ _ hprePosC hdenPre0
                      have hprePos3 : 0 < bagAdd (bagSingle s) curRoots
                          (ptrsL[pre32.toNat]'hpreLtL) := bagAdd_pos_right hprePosC
                      sym => fsteps; ftactic =>
                        refine univ_wp_load_cell64 rfl hpreCell ?_
                        refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                        refine ⟨rt, st3, bagAdd (bagSingle s) curRoots,
                          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                            0#32 pad ⋆ bytes buf bs ⋆ array64 namesPtr ptrsL ⋆ R,
                          hprePos3, by framecalc using hm3, fun st4 m4 hp4 hm4 => ?_⟩
                        have hpreCell4 := univ_array64_cell_at hpreLtL (by omega)
                          (R := M.inv rt st4 (bagAdd (bagSingle (ptrsL[pre32.toNat]'hpreLtL))
                              (bagAdd (bagSingle s) curRoots)) ⋆
                            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                              0#32 pad ⋆ bytes buf bs ⋆ R) (m := m4) (by framecalc using hm4)
                        rw [← hm8p] at hpreCell4
                        have hp34 : M.PreservesRoots stL st4 curRoots :=
                          hp3.trans (DecodeModel.PreservesRoots.of_add_right hp4)
                        sym => fsteps; ftactic =>
                          refine univ_wp_load_cell64 rfl hpreCell4 ?_
                          refine sf_wp_call_m hB.hNameStr (lkCtor2ObjSpec_mono M _) ?_
                            (fun _ _ h => h)
                          refine ⟨st4, curRoots, .name (valsL[pre32.toNat]'(by omega)), .str strBs,
                            .name (.str (valsL[pre32.toNat]'(by omega)) strBs),
                            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                              0#32 pad ⋆ bytes buf bs ⋆ array64 namesPtr ptrsL ⋆ R,
                            ⟨_, _, rfl, rfl, rfl⟩, hp4.1 _ _ hprePos3 hdenPre3,
                            hp4.1 _ _ (bagAdd_pos_left (bagSingle_pos s)) hdenStr,
                            by framecalc using hm4,
                            fun stO exO mO hpO hmO => ?_, fun nm st5 m5 hnmNe hp5 hdenNm hm5 => ?_⟩
                          · clear ih hStep; unfold sfCursorMem at hmO
                            sym => fsteps; ftactic =>
                              exact hErrRet pos3 2#32 stO exO _ hpos3 (hp34.trans hpO)
                                (by unfold sfCursorMem; framecalc)
                          · have hiLt : i.toNat < ptrsL.length := by omega
                            have hcell5 := univ_array64_cell_at hiLt (by omega)
                              (R := M.inv rt st5 (bagAdd (bagSingle nm) curRoots) ⋆
                                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                                  0#32 pad ⋆ bytes buf bs ⋆ R) (m := m5) (by framecalc using hm5)
                            rw [← hm8] at hcell5; clear ih hm1 hm2 hm3 hm4 hm5 hErrRet
                            have hNext : ∃ _ : Unit, ∀ st' pos' nmPtr nmVal m', pos' ≤ bs.length →
                                M.PreservesRoots stL st' curRoots → M.den st' nmPtr (.name nmVal) →
                                univDecNamesAux 1 valsL (bs.drop posL) =
                                  some (valsL.push nmVal, bs.drop pos') →
                                (M.inv rt st' (bagAdd (bagSingle nmPtr) curRoots) ⋆
                                  sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                    (BitVec.ofNat 64 pos') 0#32 pad ⋆ bytes buf bs ⋆
                                  array64 namesPtr (ptrsL.set i.toNat nmPtr) ⋆ R) m' →
                                _L (i + 1#64, ()) m' := ⟨(), hStep⟩
                            clear hStep
                            sym => fsteps_nogrp; ftactic =>
                              rename_i m6 hm6; rcases hNext with ⟨_, hStep⟩
                              have hset := univ_array64_set_at hiLt (v := nm) (by omega)
                                (R := M.inv rt st5 (bagAdd (bagSingle nm) curRoots) ⋆
                                  sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                    (BitVec.ofNat 64 pos3) 0#32 pad ⋆ bytes buf bs ⋆ R)
                                (m := m6) (by rw [← hm8]; framecalc using hm6)
                              have hdec1 : univDecNamesAux 1 valsL (bs.drop posL) =
                                  some (valsL.push (.str (valsL[pre32.toNat]'(by omega)) strBs),
                                    bs.drop pos3) := by
                                dsimp only [univDecNamesAux, bind, Option.bind]
                                rw [hu8Eq]; dsimp only; rw [hu32Eq]; dsimp only
                                rw [Array.getElem?_eq_getElem (by omega)]; dsimp only
                                rw [hstrDec]; rfl
                              exact hStep st5 pos3 nm
                                (.str (valsL[pre32.toNat]'(by omega)) strBs) m6 hpos3
                                (hp34.trans hp5) hdenNm hdec1 (by framecalc using hset)
          · by_cases ht2 : tag = 2#32
            · subst ht2
              sym => fsteps; ftactic =>
                refine sf_wp_call_m hU32 univCurU32Spec_mono
                  ⟨buf, bs, pos1, 0#32, pad, M.inv rt stL curRoots ⋆ array64 namesPtr ptrsL ⋆ R,
                    hpos1, hfit, by unfold sfCursorMem; framecalc using hm1,
                    fun pre32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩ (fun _ _ h => h)
                sym => fsteps; ftactic =>
                  refine sf_wp_call_m hU64 univCurU64Spec_mono
                    ⟨buf, bs, pos2, err2, pad, M.inv rt stL curRoots ⋆ array64 namesPtr ptrsL ⋆ R,
                      hpos2, hfit, hm2, fun numV pos3 err3 m3 hpos3 hm3 herr3 hu64 => ?_⟩
                    (fun _ _ h => h)
                  let pre : BitVec 64 := pre32.setWidth 64
                  have hpreNat : pre.toNat = pre32.toNat := by
                    dsimp only [pre]; rw [BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (Nat.lt_trans pre32.isLt (by decide))]
                  unfold sfCursorMem at hm3
                  by_cases hbad2 : err3 ≠ 0#32 ∨ i.ule pre = true
                  · clear ih hStep
                    sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                      have hFail : _J () m3 := by
                        apply hJ; sym => fsteps; ftactic =>
                          exact hErrRet pos3 1#32 stL bagEmpty _ hpos3
                            (DecodeModel.PreservesRoots.refl _ _)
                            (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc)
                      clear hJ
                      rcases hbad2 with he3 | hge
                      · sym => fsteps
                      · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
                        have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30
                        sym => fsteps
                  · have ⟨he3n, hgen⟩ := not_or.mp hbad2
                    have he30 : err3 = 0#32 := Classical.not_not.mp he3n; subst he30
                    have ⟨he20, _⟩ := herr3.mp rfl
                    have ⟨_, hu32Eq⟩ := hu32 he20
                    have ⟨_, hu64Eq⟩ := hu64 rfl
                    have hgeF : i.ule pre = false := Bool.eq_false_iff.mpr hgen
                    have hpreLt : pre32.toNat < i.toNat := by
                      have : ¬ i.toNat ≤ pre.toNat := by
                        simpa [BitVec.ule, decide_eq_true_eq] using hgeF
                      omega
                    sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩
                      sym => fsteps; ftactic =>
                        refine sf_wp_call_m hB.hNatU64 (lkNatFromU64ObjSpec_mono M)
                          ⟨stL, curRoots,
                            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                              0#32 pad ⋆ bytes buf bs ⋆ array64 namesPtr ptrsL ⋆ R,
                            by unfold sfCursorMem; framecalc using hm3,
                            fun stO exO mO hpO hmO => ?_, fun nv st4 m4 hnvNe hp4 hdenNv hm4 => ?_⟩
                          (fun _ _ h => h)
                        · clear ih hStep; unfold sfCursorMem at hmO
                          sym => fsteps; ftactic =>
                            exact hErrRet pos3 2#32 stO exO _ hpos3 hpO
                              (by unfold sfCursorMem; framecalc)
                        · have hpreLtL : pre32.toNat < ptrsL.length := by omega
                          have hm8p : pre * 8#64 = BitVec.ofNat 64 (pre32.toNat * 8) := by
                            rw [sfBv64MulEq pre 8 (by decide) (by omega), hpreNat]
                          have hpreCell := univ_array64_cell_at hpreLtL (by omega)
                            (R := M.inv rt st4 (bagAdd (bagSingle nv) curRoots) ⋆
                              sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos3)
                                0#32 pad ⋆ bytes buf bs ⋆ R) (m := m4) (by framecalc using hm4)
                          rw [← hm8p] at hpreCell
                          have hdenPre0 := htdL.2.1 pre32.toNat (by omega) hpreLtL
                          have hprePosC : 0 < curRoots (ptrsL[pre32.toNat]'hpreLtL) :=
                            bagAdd_pos_left (bagOfNzList_pos_of_getElem hpreLtL
                              (M.den_ne_zero stL _ _ hdenPre0))
                          have hdenPre4 := hp4.1 _ _ hprePosC hdenPre0
                          have hprePos4 : 0 < bagAdd (bagSingle nv) curRoots
                              (ptrsL[pre32.toNat]'hpreLtL) := bagAdd_pos_right hprePosC
                          sym => fsteps; ftactic =>
                            refine univ_wp_load_cell64 rfl hpreCell ?_
                            refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                            refine ⟨rt, st4, bagAdd (bagSingle nv) curRoots,
                              sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                (BitVec.ofNat 64 pos3) 0#32 pad ⋆ bytes buf bs ⋆
                              array64 namesPtr ptrsL ⋆ R,
                              hprePos4, by framecalc using hm4, fun st5 m5 hp5 hm5 => ?_⟩
                            have hpreCell5 := univ_array64_cell_at hpreLtL (by omega)
                              (R := M.inv rt st5 (bagAdd (bagSingle (ptrsL[pre32.toNat]'hpreLtL))
                                  (bagAdd (bagSingle nv) curRoots)) ⋆
                                sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                  (BitVec.ofNat 64 pos3) 0#32 pad ⋆ bytes buf bs ⋆ R)
                              (m := m5) (by framecalc using hm5)
                            rw [← hm8p] at hpreCell5
                            have hp45 : M.PreservesRoots stL st5 curRoots :=
                              hp4.trans (DecodeModel.PreservesRoots.of_add_right hp5)
                            sym => fsteps; ftactic =>
                              refine univ_wp_load_cell64 rfl hpreCell5 ?_
                              refine sf_wp_call_m hB.hNameNum (lkCtor2ObjSpec_mono M _) ?_
                                (fun _ _ h => h)
                              refine ⟨st5, curRoots, .name (valsL[pre32.toNat]'(by omega)),
                                .nat numV.toNat,
                                .name (.num (valsL[pre32.toNat]'(by omega)) numV.toNat),
                                sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                  (BitVec.ofNat 64 pos3) 0#32 pad ⋆ bytes buf bs ⋆
                                array64 namesPtr ptrsL ⋆ R,
                                ⟨_, _, rfl, rfl, rfl⟩, hp5.1 _ _ hprePos4 hdenPre4,
                                hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos nv)) hdenNv,
                                by framecalc using hm5,
                                fun stO exO mO hpO hmO => ?_,
                                fun nm st6 m6 hnmNe hp6 hdenNm hm6 => ?_⟩
                              · clear ih hStep; unfold sfCursorMem at hmO
                                sym => fsteps; ftactic =>
                                  exact hErrRet pos3 2#32 stO exO _ hpos3 (hp45.trans hpO)
                                    (by unfold sfCursorMem; framecalc)
                              · have hiLt : i.toNat < ptrsL.length := by omega
                                have hcell6 := univ_array64_cell_at hiLt (by omega)
                                  (R := M.inv rt st6 (bagAdd (bagSingle nm) curRoots) ⋆
                                    sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                      (BitVec.ofNat 64 pos3) 0#32 pad ⋆ bytes buf bs ⋆ R)
                                  (m := m6) (by framecalc using hm6)
                                rw [← hm8] at hcell6; clear ih hm1 hm2 hm3 hm4 hm5 hm6 hErrRet
                                have hNext : ∃ _ : Unit, ∀ st' pos' nmPtr nmVal m',
                                    pos' ≤ bs.length → M.PreservesRoots stL st' curRoots →
                                    M.den st' nmPtr (.name nmVal) →
                                    univDecNamesAux 1 valsL (bs.drop posL) =
                                      some (valsL.push nmVal, bs.drop pos') →
                                    (M.inv rt st' (bagAdd (bagSingle nmPtr) curRoots) ⋆
                                      sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                        (BitVec.ofNat 64 pos') 0#32 pad ⋆ bytes buf bs ⋆
                                      array64 namesPtr (ptrsL.set i.toNat nmPtr) ⋆ R) m' →
                                    _L (i + 1#64, ()) m' := ⟨(), hStep⟩
                                clear hStep
                                sym => fsteps_nogrp; ftactic =>
                                  rename_i m7 hm7; rcases hNext with ⟨_, hStep⟩
                                  have hset := univ_array64_set_at hiLt (v := nm) (by omega)
                                    (R := M.inv rt st6 (bagAdd (bagSingle nm) curRoots) ⋆
                                      sfCursorMem c buf (BitVec.ofNat 64 bs.length)
                                        (BitVec.ofNat 64 pos3) 0#32 pad ⋆ bytes buf bs ⋆ R)
                                    (m := m7) (by rw [← hm8]; framecalc using hm7)
                                  have hdec1 : univDecNamesAux 1 valsL (bs.drop posL) =
                                      some (valsL.push (.num (valsL[pre32.toNat]'(by omega))
                                        numV.toNat), bs.drop pos3) := by
                                    dsimp only [univDecNamesAux, bind, Option.bind]
                                    rw [hu8Eq]; dsimp only; rw [hu32Eq]; dsimp only
                                    rw [hu64Eq]; dsimp only
                                    rw [Array.getElem?_eq_getElem (by omega)]; rfl
                                  exact hStep st6 pos3 nm
                                    (.num (valsL[pre32.toNat]'(by omega)) numV.toNat) m7 hpos3
                                    (hp45.trans hp6) hdenNm hdec1 (by framecalc using hset)
            · clear ih hStep
              sym => fsteps; ftactic =>
                exact hErrRet pos1 1#32 stL bagEmpty _ hpos1 (DecodeModel.PreservesRoots.refl _ _)
                  (by rw [bagAdd_empty_left]; unfold sfCursorMem; framecalc)
  · have hult : i.ult numNames = false := by simp [BitVec.ult, hilt]
    have hiEq : i.toNat = numNames.toNat := by omega
    rw [hiEq] at hszL hdecL; clear ih
    sym => fsteps; ftactic =>
      exact hk 1#32 posL 0#32 stL ptrsL bagEmpty ml hposL hlenL hpL
        (by rw [bagAdd_empty_left]; exact hml) fun _ => ⟨rfl, rfl, valsL, hszL, htdL, hdecL⟩

/-! ## 9. Universal `∀ bs` Level-Table Decoder (`lk_sf_dec_levels`) -/

/-- Universal `∀ bs : List UInt8` soundness contract for `lk_sf_dec_levels(rt, c, tbl)`.
Handles ALL tags (`0` zero, `1` succ, `2` max, `3` imax, `4` param, invalid), bounds checks
(`u >= i`, `v >= i`, `ni >= num_names`), cursor errors, and OOM (`lv == 0`)! -/
@[expose] def univDecLevelsSpec (M : DecodeModel) : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (namesPtr numNames levelsPtr numLevels exprsPtr numExprs : BitVec 64)
      (namePtrs : List (BitVec 64)) (nameVals : Array LkName)
      (rest : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      numNames.toNat * 8 < 2 ^ 64 ∧ numLevels.toNat * 8 < 2 ^ 64 ∧
      namePtrs.length = numNames.toNat ∧ nameVals.size = numNames.toNat ∧
      TableDen M st namePtrs nameVals LkDecVal.name ∧
      (∀ q, 0 < bagOfNzList namePtrs q → 0 < rest q) ∧
      (M.inv rt st rest ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆
        lkSfDecTablesMem tbl namesPtr numNames levelsPtr numLevels exprsPtr numExprs ⋆
        array64 namesPtr namePtrs ⋆
        array64 levelsPtr (List.replicate numLevels.toNat 0#64) ⋆ R) m ∧
      ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
        (lvlPtrs' : List (BitVec 64)) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → lvlPtrs'.length = numLevels.toNat →
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra (bagAdd (bagOfNzList lvlPtrs') rest)) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆
          lkSfDecTablesMem tbl namesPtr numNames levelsPtr numLevels exprsPtr numExprs ⋆
          array64 namesPtr namePtrs ⋆ array64 levelsPtr lvlPtrs' ⋆ R) m' →
        (ok ≠ 0#32 → err' = 0#32 ∧ extra = bagEmpty ∧
          ∃ (vals : Array LkLevel), vals.size = numLevels.toNat ∧
            TableDen M st' lvlPtrs' vals LkDecVal.level ∧
            univDecLevelsAux nameVals numLevels.toNat #[] (bs.drop pos) =
              some (vals, bs.drop pos')) →
        Q (ok, ()) m'

theorem univDecLevelsSpec_mono (M : DecodeModel) : SfSpecMono (univDecLevelsSpec M) := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, nvs, rest, R,
     h1, h2, h3, h4, h5, h6, h7, h8, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, nvs, rest, R,
    h1, h2, h3, h4, h5, h6, h7, h8, hm,
    fun ok pos' err' st' lps' ex m' a b c d e => imp _ _ (hk ok pos' err' st' lps' ex m' a b c d e)⟩

private theorem univDecLevelsAux_concat (names : Array LkName) :
    ∀ (k1 k2 : Nat) (acc : Array LkLevel) (bs0 bs1 bs2 : List UInt8) (a1 a2 : Array LkLevel),
      univDecLevelsAux names k1 acc bs0 = some (a1, bs1) →
      univDecLevelsAux names k2 a1 bs1 = some (a2, bs2) →
      univDecLevelsAux names (k1 + k2) acc bs0 = some (a2, bs2)
  | 0, k2, acc, bs0, bs1, bs2, a1, a2, h1, h2 => by
    simp only [univDecLevelsAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | k1 + 1, k2, acc, bs0, bs1, bs2, a1, a2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    dsimp only [univDecLevelsAux, bind, Option.bind] at h1 ⊢
    cases hu8 : univDecU8 bs0 with
    | none => rw [hu8] at h1; cases h1
    | some p1 =>
      rw [hu8] at h1; dsimp only at h1 ⊢
      rcases p1 with ⟨tag, r1⟩
      by_cases ht0 : (tag == 0) = true
      · rw [ite_eq_left ht0] at h1 ⊢
        exact univDecLevelsAux_concat names k1 k2 _ r1 bs1 bs2 a1 a2 h1 h2
      · rw [ite_eq_right ht0] at h1 ⊢
        by_cases ht1 : (tag == 1) = true
        · rw [ite_eq_left ht1] at h1 ⊢
          cases hu32 : univDecU32 r1 with
          | none => rw [hu32] at h1; cases h1
          | some p2 =>
            rw [hu32] at h1; dsimp only at h1 ⊢
            cases hg : acc[p2.1]? with
            | none => rw [hg] at h1; cases h1
            | some lu =>
              rw [hg] at h1; dsimp only at h1 ⊢
              by_cases hd : lu.structDepth + 1 > lkLevelMaxDepth
              · rw [ite_eq_left hd] at h1; cases h1
              · rw [ite_eq_right hd] at h1 ⊢
                exact univDecLevelsAux_concat names k1 k2 _ p2.2 bs1 bs2 a1 a2 h1 h2
        · rw [ite_eq_right ht1] at h1 ⊢
          by_cases ht23 : ((tag == 2) || (tag == 3)) = true
          · rw [ite_eq_left ht23] at h1 ⊢
            cases hu1 : univDecU32 r1 with
            | none => rw [hu1] at h1; cases h1
            | some p2 =>
              rw [hu1] at h1; dsimp only at h1 ⊢
              cases hu2 : univDecU32 p2.2 with
              | none => rw [hu2] at h1; cases h1
              | some p3 =>
                rw [hu2] at h1; dsimp only at h1 ⊢
                cases hg1 : acc[p2.1]? with
                | none => rw [hg1] at h1; cases h1
                | some lu =>
                  rw [hg1] at h1; dsimp only at h1 ⊢
                  cases hg2 : acc[p3.1]? with
                  | none => rw [hg2] at h1; cases h1
                  | some lv =>
                    rw [hg2] at h1; dsimp only at h1 ⊢
                    by_cases hd : Nat.max lu.structDepth lv.structDepth + 1 > lkLevelMaxDepth
                    · rw [ite_eq_left hd] at h1; cases h1
                    · rw [ite_eq_right hd] at h1 ⊢
                      exact univDecLevelsAux_concat names k1 k2 _ p3.2 bs1 bs2 a1 a2 h1 h2
          · rw [ite_eq_right ht23] at h1 ⊢
            by_cases ht4 : (tag == 4) = true
            · rw [ite_eq_left ht4] at h1 ⊢
              cases hu32 : univDecU32 r1 with
              | none => rw [hu32] at h1; cases h1
              | some p2 =>
                rw [hu32] at h1; dsimp only at h1 ⊢
                cases hg : names[p2.1]? with
                | none => rw [hg] at h1; cases h1
                | some nm =>
                  rw [hg] at h1; dsimp only at h1 ⊢
                  exact univDecLevelsAux_concat names k1 k2 _ p2.2 bs1 bs2 a1 a2 h1 h2
            · rw [ite_eq_right ht4] at h1; cases h1

theorem tbl_lvl_cell_at {tbl np nn lp nl ep ne u : BitVec 64} {lps : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hu : u.toNat < lps.length) (hfit : lps.length * 8 < 2 ^ 64)
    (hm : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 lp lps ⋆ R) m) :
    ∃ R', (cell64 (tbl + 16#64) lp ⋆ cell64 (lp + u * 8#64) (lps[u.toNat]'hu) ⋆ R') m := by
  have hc := univ_array64_cell_at hu (by omega)
    (R := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ R) (m := m) (by framecalc using hm)
  rw [← sfBv64MulEq u 8 (by decide) (by omega)] at hc
  unfold lkSfDecTablesMem at hc; exact ⟨_, by framecalc using hc⟩

theorem tbl_name_cell_at {tbl np nn lp nl ep ne u : BitVec 64} {nps : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hu : u.toNat < nps.length) (hfit : nps.length * 8 < 2 ^ 64)
    (hm : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ R) m) :
    ∃ R', (cell64 tbl np ⋆ cell64 (np + u * 8#64) (nps[u.toNat]'hu) ⋆ R') m := by
  have hc := univ_array64_cell_at hu (by omega)
    (R := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ R) (m := m) (by framecalc using hm)
  rw [← sfBv64MulEq u 8 (by decide) (by omega)] at hc
  unfold lkSfDecTablesMem at hc; exact ⟨_, by framecalc using hc⟩

theorem tbl_expr_cell_at {tbl np nn lp nl ep ne u : BitVec 64} {eps : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hu : u.toNat < eps.length) (hfit : eps.length * 8 < 2 ^ 64)
    (hm : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 ep eps ⋆ R) m) :
    ∃ R', (cell64 (tbl + 32#64) ep ⋆ cell64 (ep + u * 8#64) (eps[u.toNat]'hu) ⋆ R') m := by
  have hc := univ_array64_cell_at hu (by omega)
    (R := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ R) (m := m) (by framecalc using hm)
  rw [← sfBv64MulEq u 8 (by decide) (by omega)] at hc
  unfold lkSfDecTablesMem at hc; exact ⟨_, by framecalc using hc⟩

private def decLevelsLoopInv (M : DecodeModel) (rt c _tbl buf lp nl : BitVec 64)
    (bs : List UInt8) (pos : Nat) (pad : BitVec 32) (st : M.St) (nvs : Array LkName)
    (rest : Bag) (Ftbl : Mem 64 → Prop) (i : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (stL : M.St) (posL : Nat) (ptrsL : List (BitVec 64)) (valsL : Array LkLevel),
    i.toNat ≤ nl.toNat ∧ posL ≤ bs.length ∧
    ptrsL.length = nl.toNat ∧ valsL.size = i.toNat ∧
    M.PreservesRoots st stL rest ∧ TableDen M stL ptrsL valsL LkDecVal.level ∧
    univDecLevelsAux nvs i.toNat #[] (bs.drop pos) = some (valsL, bs.drop posL) ∧
    (M.inv rt stL (bagAdd (bagOfNzList ptrsL) rest) ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posL) 0#32 pad ⋆
      bytes buf bs ⋆ array64 lp ptrsL ⋆ Ftbl) ml

private theorem decLevelsLoopInv_step {M : DecodeModel} {rt c tbl buf lp nl i lv : BitVec 64}
    {bs : List UInt8} {pos posL posF : Nat} {pad : BitVec 32} {st stL stF : M.St}
    {nvs : Array LkName} {rest : Bag} {Ftbl : Mem 64 → Prop}
    {ptrsL : List (BitVec 64)} {valsL : Array LkLevel} {lvM : LkLevel} {mG : Mem 64}
    (hilt : i.toNat < nl.toNat) (hlenL : ptrsL.length = nl.toNat) (hszL : valsL.size = i.toNat)
    (hpL : M.PreservesRoots st stL rest) (htdL : TableDen M stL ptrsL valsL LkDecVal.level)
    (hdecL : univDecLevelsAux nvs i.toNat #[] (bs.drop pos) = some (valsL, bs.drop posL))
    (hlvNe : lv ≠ 0#64) (hposF : posF ≤ bs.length)
    (hpF : M.PreservesRoots stL stF (bagAdd (bagOfNzList ptrsL) rest))
    (hdenF : M.den stF lv (.level lvM))
    (hdec1 : univDecLevelsAux nvs 1 valsL (bs.drop posL) = some (valsL.push lvM, bs.drop posF))
    (hset : (array64 lp (ptrsL.set i.toNat lv) ⋆
      (M.inv rt stF (bagAdd (bagSingle lv) (bagAdd (bagOfNzList ptrsL) rest)) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posF) 0#32 pad ⋆
        bytes buf bs ⋆ Ftbl)) mG) :
    decLevelsLoopInv M rt c tbl buf lp nl bs pos pad st nvs rest Ftbl (i + 1#64) mG := by
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hiLt : i.toNat < ptrsL.length := by omega
  have hbagEq := bagOfNzList_set_zero hiLt (htdL.2.2 i.toNat hiLt (by omega)) hlvNe
  have htdNext : TableDen M stF (ptrsL.set i.toNat lv) (valsL.push lvM) LkDecVal.level := by
    rw [← hszL]; exact (htdL.preserve (fun _ hq => bagAdd_pos_left hq) hpF.1).push (by omega) hdenF
  exact ⟨stF, posF, ptrsL.set i.toNat lv, valsL.push lvM, by rw [hi1]; omega, hposF,
    by simp [hlenL], by simp [hszL, hi1],
    hpL.trans (DecodeModel.PreservesRoots.of_add_right hpF), htdNext,
    by rw [hi1]; exact univDecLevelsAux_concat nvs i.toNat 1 #[] (bs.drop pos)
        (bs.drop posL) (bs.drop posF) valsL (valsL.push lvM) hdecL hdec1,
    by rw [hbagEq, bagAdd_assoc]; framecalc using hset⟩

theorem bv64_setWidth32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

theorem bv64_lt_of_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  have : ¬ a.toNat ≤ b.toNat := by simpa [BitVec.ule, decide_eq_true_eq] using h
  omega

private theorem decLevels_dec1_tag0 (nvs : Array LkName) (valsL : Array LkLevel)
    (bs : List UInt8) (posL pos1 : Nat)
    (hu8 : univDecU8 (bs.drop posL) = some (0, bs.drop pos1)) :
    univDecLevelsAux nvs 1 valsL (bs.drop posL) = some (valsL.push .zero, bs.drop pos1) := by
  dsimp only [univDecLevelsAux, bind, Option.bind]; rw [hu8]; rfl

private theorem decLevels_dec1_tag1 (nvs : Array LkName) (valsL : Array LkLevel)
    (bs : List UInt8) (posL pos1 pos2 : Nat) (u32 : BitVec 32) (huSz : u32.toNat < valsL.size)
    (hd : (valsL[u32.toNat]'huSz).structDepth + 1 ≤ lkLevelMaxDepth)
    (hu8 : univDecU8 (bs.drop posL) = some (1, bs.drop pos1))
    (hu32 : univDecU32 (bs.drop pos1) = some (u32.toNat, bs.drop pos2)) :
    univDecLevelsAux nvs 1 valsL (bs.drop posL) =
      some (valsL.push (.succ (valsL[u32.toNat]'huSz)), bs.drop pos2) := by
  dsimp only [univDecLevelsAux, bind, Option.bind]
  rw [hu8]; dsimp only; rw [hu32]; dsimp only
  rw [Array.getElem?_eq_getElem huSz]; dsimp only
  rw [ite_eq_right (by omega : ¬ (valsL[u32.toNat]'huSz).structDepth + 1 > lkLevelMaxDepth)]; rfl

private theorem decLevels_dec1_tag23 (nvs : Array LkName) (valsL : Array LkLevel)
    (bs : List UInt8) (posL pos1 pos2 pos3 : Nat) (tag u32 v32 : BitVec 32)
    (ht23 : tag = 2#32 ∨ tag = 3#32)
    (huSz : u32.toNat < valsL.size) (hvSz : v32.toNat < valsL.size)
    (hd : Nat.max (valsL[u32.toNat]'huSz).structDepth
      (valsL[v32.toNat]'hvSz).structDepth + 1 ≤ lkLevelMaxDepth)
    (hu8 : univDecU8 (bs.drop posL) = some (tag.toNat, bs.drop pos1))
    (hu32 : univDecU32 (bs.drop pos1) = some (u32.toNat, bs.drop pos2))
    (hv32 : univDecU32 (bs.drop pos2) = some (v32.toNat, bs.drop pos3)) :
    univDecLevelsAux nvs 1 valsL (bs.drop posL) =
      some (valsL.push (if tag == 2#32 then .max (valsL[u32.toNat]'huSz) (valsL[v32.toNat]'hvSz)
        else .imax (valsL[u32.toNat]'huSz) (valsL[v32.toNat]'hvSz)), bs.drop pos3) := by
  dsimp only [univDecLevelsAux, bind, Option.bind]; rw [hu8]; dsimp only
  have h23 : (tag.toNat == 2 || tag.toNat == 3) = true := by rcases ht23 with rfl | rfl <;> rfl
  have hne01 : ¬ (tag.toNat == 0) = true ∧ ¬ (tag.toNat == 1) = true := by
    rcases ht23 with rfl | rfl <;> decide
  rw [ite_eq_right hne01.1, ite_eq_right hne01.2, ite_eq_left h23, hu32]; dsimp only
  rw [hv32]; dsimp only; rw [Array.getElem?_eq_getElem huSz]; dsimp only
  rw [Array.getElem?_eq_getElem hvSz]; dsimp only
  rw [ite_eq_right (by omega :
    ¬ Nat.max (valsL[u32.toNat]'huSz).structDepth
        (valsL[v32.toNat]'hvSz).structDepth + 1 > lkLevelMaxDepth)]
  rcases ht23 with rfl | rfl <;> rfl

private theorem decLevels_dec1_tag4 (nvs : Array LkName) (valsL : Array LkLevel)
    (bs : List UInt8) (posL pos1 pos2 : Nat) (ni32 : BitVec 32) (hniSz : ni32.toNat < nvs.size)
    (hu8 : univDecU8 (bs.drop posL) = some (4, bs.drop pos1))
    (hu32 : univDecU32 (bs.drop pos1) = some (ni32.toNat, bs.drop pos2)) :
    univDecLevelsAux nvs 1 valsL (bs.drop posL) =
      some (valsL.push (.param (nvs[ni32.toNat]'hniSz)), bs.drop pos2) := by
  dsimp only [univDecLevelsAux, bind, Option.bind]
  rw [hu8]; dsimp only; rw [hu32]; dsimp only; rw [Array.getElem?_eq_getElem hniSz]; rfl

theorem lk_sf_dec_levels_univ_wp (M : DecodeModel) (Γ : Env)
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hB : DecodeBaseSpecs M Γ) :
    ∀ xs m Q X, univDecLevelsSpec M xs m Q X →
      Func.wp Γ lk_sf_dec_levels.body xs m Q X := by
  dsimp [lk_sf_dec_levels]
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, nvs, rest, R,
     hpos, hfit, hfitN, hfitL, hlenN, hszN, htdN, hsubN, hm, hk⟩
  unfold Func.wp lk_sf_dec_levels_body
  let Ftbl := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ R
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => nl.toNat - i.toNat)
    (decLevelsLoopInv M rt c tbl buf lp nl bs pos pad st nvs rest Ftbl)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      refine hL 0#64 m ⟨st, pos, List.replicate nl.toNat 0#64, #[], Nat.zero_le _, hpos,
        List.length_replicate, rfl, DecodeModel.PreservesRoots.refl st rest,
        TableDen.init M st nl.toNat LkDecVal.level, rfl, ?_⟩
      rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; dsimp only [Ftbl]; framecalc using hm)
    fun _L i ml ⟨stL, posL, ptrsL, valsL, hile, hposL, hlenL, hszL, hpL, htdL, hdecL, hml⟩ ih => ?_
  dsimp only [Blocks.get] at hile hposL hlenL hszL hpL htdL hdecL hml ⊢
  obtain ⟨Rnl, hmlNl⟩ : ∃ Rnl, (cell64 (tbl + 24#64) nl ⋆ Rnl) ml := by
    dsimp only [Ftbl] at hml; unfold lkSfDecTablesMem at hml; exact ⟨_, by framecalc using hml⟩
  by_cases hilt : i.toNat < nl.toNat
  · have hult : i.ult nl = true := by simp [BitVec.ult, hilt]
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := sfBv64MulEq i 8 (by decide) (by omega)
    let curRoots := bagAdd (bagOfNzList ptrsL) rest
    let sfCur (p : Nat) (e : BitVec 32) :=
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 p) e pad ⋆
        bytes buf bs ⋆ array64 lp ptrsL ⋆ Ftbl
    have hErrRet (posE : Nat) (errE : BitVec 32) (stE : M.St) (exE : Bag) (mE : Mem 64)
        (hposE : posE ≤ bs.length) (hpE : M.PreservesRoots stL stE curRoots)
        (hmE : (M.inv rt stE (bagAdd exE curRoots) ⋆ sfCur posE errE) mE) : Q (0#32, ()) mE :=
      hk 0#32 posE errE stE ptrsL exE mE hposE hlenL
        (hpL.trans (DecodeModel.PreservesRoots.of_add_right hpE))
        (by dsimp only [sfCur, Ftbl] at hmE; framecalc using hmE) (fun h => absurd rfl h)
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU8 univCurU8Spec_mono
        ⟨buf, bs, posL, 0#32, pad, M.inv rt stL curRoots ⋆ array64 lp ptrsL ⋆ Ftbl,
          hposL, hfit, by framecalc using hml, fun tag pos1 err1 m1 hpos1 hm1 herr1 hu8 => ?_⟩
        (fun _ _ h => h)
      clear hml hmlNl; unfold sfCursorMem at hm1
      by_cases he1 : err1 ≠ 0#32
      · clear ih; sym => fsteps; ftactic =>
          exact hErrRet pos1 err1 stL bagEmpty m1 hpos1 (DecodeModel.PreservesRoots.refl _ _)
            (by rw [bagAdd_empty_left]; dsimp only [sfCur]; unfold sfCursorMem; framecalc using hm1)
      · have he10 : err1 = 0#32 := Classical.not_not.mp he1; subst he10
        have ⟨_, hu8Eq⟩ := hu8 rfl
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jlv, ⟨⟩⟩ ⟨hJlv, _⟩; dsimp only [Blocks.get] at hJlv
          have hJoinFail (stF : M.St) (posF : Nat) (exF : Bag) (mF : Mem 64)
              (hposF : posF ≤ bs.length) (hpF : M.PreservesRoots stL stF curRoots)
              (hmF : (M.inv rt stF (bagAdd exF curRoots) ⋆ sfCur posF 0#32) mF) :
              _Jlv (0#64, ()) mF := by
            apply hJlv; dsimp only [sfCur] at hmF; unfold sfCursorMem at hmF
            sym => fsteps; ftactic =>
              exact hErrRet posF 2#32 stF exF _ hposF hpF
                (by dsimp only [sfCur]; unfold sfCursorMem; framecalc)
          have hJoinOk (lv : BitVec 64) (lvM : LkLevel) (stF : M.St) (posF : Nat) (mF : Mem 64)
              (hlvNe : lv ≠ 0#64) (hposF : posF ≤ bs.length)
              (hpF : M.PreservesRoots stL stF curRoots) (hdenF : M.den stF lv (.level lvM))
              (hdec1 : univDecLevelsAux nvs 1 valsL (bs.drop posL) =
                some (valsL.push lvM, bs.drop posF))
              (hmF : (M.inv rt stF (bagAdd (bagSingle lv) curRoots) ⋆ sfCur posF 0#32) mF) :
              _Jlv (lv, ()) mF := by
            apply hJlv; dsimp only [sfCur] at hmF
            have hiLt : i.toNat < ptrsL.length := by omega
            have hcell := univ_array64_cell_at hiLt (by omega)
              (R := M.inv rt stF (bagAdd (bagSingle lv) curRoots) ⋆
                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posF) 0#32 pad ⋆
                bytes buf bs ⋆ Ftbl) (m := mF) (by framecalc using hmF)
            rw [← hm8] at hcell; dsimp only [Ftbl] at hcell; unfold lkSfDecTablesMem at hcell
            have hNext : ∃ _ : Unit, ∀ y my, nl.toNat - y.toNat < nl.toNat - i.toNat →
                decLevelsLoopInv M rt c tbl buf lp nl bs pos pad st nvs rest Ftbl y my →
                _L (y, ()) my := ⟨(), ih⟩
            clear ih hJlv hErrRet hJoinFail hmF hm1
            sym => fsteps_nogrp; ftactic =>
              rename_i mG hmG; rcases hNext with ⟨_, ih⟩
              have hset := univ_array64_set_at hiLt (v := lv) (by omega)
                (R := M.inv rt stF (bagAdd (bagSingle lv) curRoots) ⋆
                  sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posF) 0#32 pad ⋆
                  bytes buf bs ⋆ Ftbl) (m := mG)
                (by dsimp only [Ftbl]; unfold lkSfDecTablesMem; rw [← hm8]; framecalc using hmG)
              exact ih (i + 1#64) mG (by rw [hi1]; omega)
                (decLevelsLoopInv_step hilt hlenL hszL hpL htdL hdecL hlvNe hposF hpF hdenF hdec1
                  hset)
          clear hJlv ih
          by_cases ht0 : tag = 0#32
          · subst ht0; clear hErrRet
            sym => fsteps; ftactic =>
              refine sf_wp_call_scalar hB.hLvlZero ?_
              obtain ⟨st2, hp2, hden2, hm2⟩ := M.scalar_intro rt stL curRoots 1#64 (.level .zero)
                (sfCur pos1 0#32) m1 LkDecScalarVal.levelZero
                (by dsimp only [sfCur]; unfold sfCursorMem; framecalc using hm1)
              have hgo := hJoinOk 1#64 .zero st2 pos1 m1 (by decide) hpos1 hp2 hden2
                (decLevels_dec1_tag0 nvs valsL bs posL pos1 hu8Eq) hm2
              clear hJoinOk hJoinFail; sym => fsteps
          · by_cases ht1 : tag = 1#32
            · subst ht1
              sym => fsteps; ftactic =>
                refine sf_wp_call_m hU32 univCurU32Spec_mono
                  ⟨buf, bs, pos1, 0#32, pad, M.inv rt stL curRoots ⋆ array64 lp ptrsL ⋆ Ftbl,
                    hpos1, hfit, by unfold sfCursorMem; framecalc using hm1,
                    fun u32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩ (fun _ _ h => h)
                clear hm1; let u : BitVec 64 := u32.setWidth 64
                have huNat : u.toNat = u32.toNat := bv64_setWidth32_toNat u32
                unfold sfCursorMem at hm2
                by_cases hbad1 : err2 ≠ 0#32 ∨ i.ule u = true
                · clear hJoinOk hJoinFail
                  sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                    have hFail : _J () m2 := by
                      apply hJ; sym => fsteps; ftactic =>
                        exact hErrRet pos2 1#32 stL bagEmpty _ hpos2
                          (DecodeModel.PreservesRoots.refl _ _)
                          (by rw [bagAdd_empty_left]; dsimp only [sfCur]; unfold sfCursorMem
                              framecalc)
                    clear hJ; rcases hbad1 with he2 | hge
                    · sym => fsteps
                    · by_cases he2 : err2 ≠ 0#32; · sym => fsteps
                      have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20; sym => fsteps
                · have ⟨he2n, hgen⟩ := not_or.mp hbad1
                  have he20 : err2 = 0#32 := Classical.not_not.mp he2n; subst he20
                  have hgeF : i.ule u = false := Bool.eq_false_iff.mpr hgen
                  have huLtI : u.toNat < i.toNat := bv64_lt_of_ule_false hgeF
                  have huLt : u.toNat < ptrsL.length := by omega
                  have ⟨_, hu32Eq⟩ := hu32 rfl
                  obtain ⟨Ru, hmu⟩ := tbl_lvl_cell_at huLt (by omega) (m := m2)
                    (by dsimp only [Ftbl] at hm2; framecalc using hm2)
                  have hdenU0 := htdL.2.1 u.toNat (by omega) huLt
                  have huPos : 0 < curRoots (ptrsL[u.toNat]'huLt) :=
                    bagAdd_pos_left (bagOfNzList_pos_of_getElem huLt (M.den_ne_zero stL _ _ hdenU0))
                  obtain ⟨Rc24, hmc24⟩ : ∃ Rc, (cell (t := i32) (c + 24#64) 0#32 ⋆ Rc) m2 :=
                    ⟨_, by framecalc using hm2⟩
                  have hKeep2 : ∃ _ : Unit, (M.inv rt stL curRoots ⋆ sfCur pos2 0#32) m2 :=
                    ⟨(), by dsimp only [sfCur]; unfold sfCursorMem; framecalc using hm2⟩
                  sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; clear hm2
                    sym => fsteps; ftactic =>
                      rcases hKeep2 with ⟨_, hm2⟩; clear hmc24
                      refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                      refine ⟨rt, stL, curRoots, _, huPos, hm2, fun st3 m3 hp3 hm3 => ?_⟩
                      clear hm2 hmu
                      obtain ⟨Ru3, hmu3⟩ := tbl_lvl_cell_at huLt (by omega) (m := m3)
                        (by dsimp only [sfCur, Ftbl] at hm3; framecalc using hm3)
                      have hKeep3 : ∃ _ : Unit, (M.inv rt st3 (bagAdd (bagSingle
                          (ptrsL[u.toNat]'huLt)) curRoots) ⋆ sfCur pos2 0#32) m3 := ⟨(), hm3⟩
                      clear hm3; sym => fsteps; ftactic =>
                        rcases hKeep3 with ⟨_, hm3⟩; clear hmu3
                        refine sf_wp_call_m hB.hLvlSucc (lkCtor1ObjSpec_mono M _) ?_
                          (fun _ _ h => h)
                        refine ⟨st3, curRoots, .level (valsL[u.toNat]'(by omega)),
                          .level (.succ (valsL[u.toNat]'(by omega))), _, ⟨_, rfl, rfl⟩,
                          hp3.1 _ _ huPos hdenU0, hm3,
                          fun stO exO mO hpO hmO => by
                            have hgo := hJoinFail stO pos2 exO mO hpos2 (hp3.trans hpO) hmO
                            clear hJoinOk hJoinFail hErrRet; sym => fsteps,
                          fun lv st4 m4 hlvNe hp4 hdenLv hm4 => by
                            have hdec1 := decLevels_dec1_tag1 nvs valsL bs posL pos1 pos2 u32
                              (by omega) (by have h := M.den_level_depth _ _ _ hdenLv
                                             simpa [huNat, LkLevel.DepthBounded,
                                               LkLevel.structDepth] using h) hu8Eq hu32Eq
                            have hgo := hJoinOk lv (.succ (valsL[u.toNat]'(by omega))) st4 pos2 m4
                              hlvNe hpos2 (hp3.trans hp4) hdenLv (by simpa [huNat] using hdec1) hm4
                            clear hJoinOk hJoinFail hErrRet; sym => fsteps⟩
            · sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jtr1, ⟨⟩⟩ ⟨hJtr1, _⟩; dsimp only [Blocks.get] at hJtr1
                sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jtr, ⟨⟩⟩ ⟨hJtr, _⟩; dsimp only [Blocks.get] at hJtr
                have hTrFail (stF : M.St) (posF : Nat) (exF : Bag) (mF : Mem 64)
                    (hposF : posF ≤ bs.length) (hpF : M.PreservesRoots stL stF curRoots)
                    (hmF : (M.inv rt stF (bagAdd exF curRoots) ⋆ sfCur posF 0#32) mF) :
                    _Jtr (0#64, ()) mF := by
                  apply hJtr; have h1 : _Jtr1 (0#64, ()) mF := by
                    apply hJtr1; have h := hJoinFail stF posF exF mF hposF hpF hmF
                    clear hJtr hJtr1 hJoinFail hJoinOk; sym => fsteps
                  clear hJtr hJtr1 hJoinFail hJoinOk; sym => fsteps
                have hTrOk (lv : BitVec 64) (lvM : LkLevel) (stF : M.St) (posF : Nat) (mF : Mem 64)
                    (hlvNe : lv ≠ 0#64) (hposF : posF ≤ bs.length)
                    (hpF : M.PreservesRoots stL stF curRoots) (hdenF : M.den stF lv (.level lvM))
                    (hdec1 : univDecLevelsAux nvs 1 valsL (bs.drop posL) =
                      some (valsL.push lvM, bs.drop posF))
                    (hmF : (M.inv rt stF (bagAdd (bagSingle lv) curRoots) ⋆ sfCur posF 0#32) mF) :
                    _Jtr (lv, ()) mF := by
                  apply hJtr; have h1 : _Jtr1 (lv, ()) mF := by
                    apply hJtr1
                    have h := hJoinOk lv lvM stF posF mF hlvNe hposF hpF hdenF hdec1 hmF
                    clear hJtr hJtr1 hJoinFail hJoinOk; sym => fsteps
                  clear hJtr hJtr1 hJoinFail hJoinOk; sym => fsteps
                clear hJtr hJtr1 hJoinFail hJoinOk
                sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J23, ⟨⟩⟩ ⟨hJ23, _⟩; dsimp only [Blocks.get] at hJ23
                by_cases ht23 : tag = 2#32 ∨ tag = 3#32
                · have hDo23 : _J23 () m1 := by
                    apply hJ23; clear hJ23; sym => fsteps; ftactic =>
                      refine sf_wp_call_m hU32 univCurU32Spec_mono
                        ⟨buf, bs, pos1, 0#32, pad, M.inv rt stL curRoots ⋆ array64 lp ptrsL ⋆ Ftbl,
                          hpos1, hfit, by unfold sfCursorMem; framecalc using hm1,
                          fun u32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩ (fun _ _ h => h)
                      clear hm1; sym => fsteps; ftactic =>
                        refine sf_wp_call_m hU32 univCurU32Spec_mono
                          ⟨buf, bs, pos2, err2, pad,
                            M.inv rt stL curRoots ⋆ array64 lp ptrsL ⋆ Ftbl,
                            hpos2, hfit, hm2, fun v32 pos3 err3 m3 hpos3 hm3 herr3 hv32 => ?_⟩
                          (fun _ _ h => h)
                        clear hm2
                        let u : BitVec 64 := u32.setWidth 64; let v : BitVec 64 := v32.setWidth 64
                        have huNat : u.toNat = u32.toNat := bv64_setWidth32_toNat u32
                        have hvNat : v.toNat = v32.toNat := bv64_setWidth32_toNat v32
                        unfold sfCursorMem at hm3
                        by_cases hbad23 : err3 ≠ 0#32 ∨ i.ule u = true ∨ i.ule v = true
                        · clear hTrOk hTrFail; sym => fsteps_nogrp; ftactic =>
                            rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                            have hFail : _J () m3 := by
                              apply hJ; sym => fsteps; ftactic =>
                                exact hErrRet pos3 1#32 stL bagEmpty _ hpos3
                                  (DecodeModel.PreservesRoots.refl _ _)
                                  (by rw [bagAdd_empty_left]; dsimp only [sfCur]
                                      unfold sfCursorMem; framecalc)
                            clear hJ; rcases hbad23 with he3 | hgu | hgv
                            · sym => fsteps
                            · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
                              have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30
                              sym => fsteps
                            · by_cases he3 : err3 ≠ 0#32; · sym => fsteps
                              have he30 : err3 = 0#32 := Classical.not_not.mp he3; subst he30
                              by_cases hgu : i.ule u = true; · sym => fsteps
                              have hguF : i.ule u = false := Bool.eq_false_iff.mpr hgu
                              sym => fsteps
                        · have ⟨he3n, hrest⟩ := not_or.mp hbad23
                          have ⟨hgun, hgvn⟩ := not_or.mp hrest
                          have he30 : err3 = 0#32 := Classical.not_not.mp he3n; subst he30
                          have hguF : i.ule u = false := Bool.eq_false_iff.mpr hgun
                          have hgvF : i.ule v = false := Bool.eq_false_iff.mpr hgvn
                          have ⟨he20, _⟩ := herr3.mp rfl
                          have ⟨_, hu32Eq⟩ := hu32 he20; have ⟨_, hv32Eq⟩ := hv32 rfl
                          have huLtI : u.toNat < i.toNat := bv64_lt_of_ule_false hguF
                          have hvLtI : v.toNat < i.toNat := bv64_lt_of_ule_false hgvF
                          have huLt : u.toNat < ptrsL.length := by omega
                          have hvLt : v.toNat < ptrsL.length := by omega
                          have hdenU0 := htdL.2.1 u.toNat (by omega) huLt
                          have hdenV0 := htdL.2.1 v.toNat (by omega) hvLt
                          have huPos : 0 < curRoots (ptrsL[u.toNat]'huLt) :=
                            bagAdd_pos_left (bagOfNzList_pos_of_getElem huLt
                              (M.den_ne_zero stL _ _ hdenU0))
                          have hvPos : 0 < curRoots (ptrsL[v.toNat]'hvLt) :=
                            bagAdd_pos_left (bagOfNzList_pos_of_getElem hvLt
                              (M.den_ne_zero stL _ _ hdenV0))
                          obtain ⟨Ru3, hmu3⟩ := tbl_lvl_cell_at huLt (by omega) (m := m3)
                            (by dsimp only [Ftbl] at hm3; framecalc using hm3)
                          obtain ⟨Rc24, hmc24⟩ : ∃ Rc, (cell (t := i32) (c + 24#64) 0#32 ⋆ Rc) m3 :=
                            ⟨_, by framecalc using hm3⟩
                          have hKeep3 : ∃ _ : Unit, (M.inv rt stL curRoots ⋆ sfCur pos3 0#32) m3 :=
                            ⟨(), by dsimp only [sfCur]; unfold sfCursorMem; framecalc using hm3⟩
                          sym => fsteps_nogrp; ftactic =>
                            rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; clear hm3; sym => fsteps; ftactic =>
                              rcases hKeep3 with ⟨_, hm3⟩; clear hmc24
                              refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                              refine ⟨rt, stL, curRoots, _, huPos, hm3, fun st4 m4 hp4 hm4 => ?_⟩
                              clear hm3 hmu3
                              obtain ⟨Rv4, hmv4⟩ := tbl_lvl_cell_at hvLt (by omega) (m := m4)
                                (by dsimp only [sfCur, Ftbl] at hm4; framecalc using hm4)
                              have hvPos4 : 0 < bagAdd (bagSingle (ptrsL[u.toNat]'huLt))
                                  curRoots (ptrsL[v.toNat]'hvLt) := bagAdd_pos_right hvPos
                              have hKeep4 : ∃ _ : Unit, (M.inv rt st4 (bagAdd (bagSingle
                                  (ptrsL[u.toNat]'huLt)) curRoots) ⋆ sfCur pos3 0#32) m4 :=
                                  ⟨(), hm4⟩
                              clear hm4; sym => fsteps; ftactic =>
                                rcases hKeep4 with ⟨_, hm4⟩; clear hmv4
                                refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_
                                  (fun _ _ h => h)
                                refine ⟨rt, st4, bagAdd (bagSingle (ptrsL[u.toNat]'huLt)) curRoots,
                                  _, hvPos4, hm4, fun st5 m5 hp5 hm5 => ?_⟩
                                clear hm4
                                have hp45 : M.PreservesRoots stL st5 curRoots :=
                                  hp4.trans (DecodeModel.PreservesRoots.of_add_right hp5)
                                have hdenU5 := hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _))
                                  (hp4.1 _ _ huPos hdenU0)
                                have hdenV5 := hp5.1 _ _ hvPos4 (hp4.1 _ _ hvPos hdenV0)
                                have hbagSwap : bagAdd (bagSingle (ptrsL[v.toNat]'hvLt))
                                    (bagAdd (bagSingle (ptrsL[u.toNat]'huLt)) curRoots) =
                                    bagAdd (bagSingle (ptrsL[u.toNat]'huLt))
                                      (bagAdd (bagSingle (ptrsL[v.toNat]'hvLt)) curRoots) := by
                                  funext q; dsimp only [bagAdd]; omega
                                dsimp only [Arg.val] at hm5; rw [hbagSwap] at hm5
                                obtain ⟨Ru5, hmu5⟩ := tbl_lvl_cell_at huLt (by omega) (m := m5)
                                  (by dsimp only [sfCur, Ftbl] at hm5; framecalc using hm5)
                                obtain ⟨Rv5, hmv5⟩ := tbl_lvl_cell_at hvLt (by omega) (m := m5)
                                  (by dsimp only [sfCur, Ftbl] at hm5; framecalc using hm5)
                                have hKeepV5 : ∃ _ : Unit, (cell64 (tbl + 16#64) lp ⋆
                                    cell64 (lp + v * 8#64) (ptrsL[v.toNat]'hvLt) ⋆ Rv5) m5 :=
                                  ⟨(), hmv5⟩
                                have hKeep5 : ∃ _ : Unit, (M.inv rt st5 (bagAdd (bagSingle
                                    (ptrsL[u.toNat]'huLt)) (bagAdd (bagSingle
                                      (ptrsL[v.toNat]'hvLt)) curRoots)) ⋆ sfCur pos3 0#32) m5 :=
                                  ⟨(), hm5⟩
                                clear hm5 hmv5
                                have hFinBin : ∀ (lv : BitVec 64) (lvM : LkLevel) (st6 : M.St)
                                    (m6 : Mem 64), lv ≠ 0#64 → M.PreservesRoots st5 st6 curRoots →
                                    M.den st6 lv (.level lvM) →
                                    lvM = (if tag == 2#32 then .max (valsL[u.toNat]'(by omega))
                                      (valsL[v.toNat]'(by omega))
                                      else .imax (valsL[u.toNat]'(by omega))
                                        (valsL[v.toNat]'(by omega))) →
                                    (M.inv rt st6 (bagAdd (bagSingle lv) curRoots) ⋆
                                      sfCur pos3 0#32) m6 → _Jtr (lv, ()) m6 := by
                                  intro lv lvM st6 m6 hlvNe hp6 hdenLv hlvEq hm6
                                  have hdec1 := decLevels_dec1_tag23 nvs valsL bs posL pos1 pos2
                                    pos3 tag u32 v32 ht23 (by omega) (by omega)
                                    (by have h := M.den_level_depth _ _ _ hdenLv; rw [hlvEq] at h
                                        rcases ht23 with rfl | rfl <;> simpa [huNat, hvNat,
                                          LkLevel.DepthBounded, LkLevel.structDepth] using h)
                                    hu8Eq hu32Eq hv32Eq
                                  exact hTrOk lv lvM st6 pos3 m6 hlvNe hpos3 (hp45.trans hp6)
                                    hdenLv (by rw [hlvEq]; simpa [huNat, hvNat] using hdec1) hm6
                                rcases ht23 with rfl | rfl
                                · sym => fsteps; ftactic =>
                                    clear hmu5; rcases hKeepV5 with ⟨_, hmv5⟩
                                    sym => fsteps; ftactic =>
                                      rcases hKeep5 with ⟨_, hm5⟩; clear hmv5
                                      refine sf_wp_call_m hB.hLvlMax (lkCtor2ObjSpec_mono M _) ?_
                                        (fun _ _ h => h)
                                      refine ⟨st5, curRoots, .level (valsL[u.toNat]'(by omega)),
                                        .level (valsL[v.toNat]'(by omega)),
                                        .level (.max (valsL[u.toNat]'(by omega))
                                          (valsL[v.toNat]'(by omega))), _, ⟨_, _, rfl, rfl, rfl⟩,
                                        hdenU5, hdenV5, hm5,
                                        fun stO exO mO hpO hmO => by
                                          have hgo := hTrFail stO pos3 exO mO hpos3 (hp45.trans hpO)
                                            hmO
                                          clear hTrOk hTrFail hErrRet hFinBin; sym => fsteps,
                                        fun lv st6 m6 hlvNe hp6 hdenLv hm6 => by
                                          have hgo := hFinBin lv _ st6 m6 hlvNe hp6 hdenLv rfl hm6
                                          clear hTrOk hTrFail hErrRet hFinBin; sym => fsteps⟩
                                · sym => fsteps; ftactic =>
                                    clear hmu5; rcases hKeepV5 with ⟨_, hmv5⟩
                                    sym => fsteps; ftactic =>
                                      rcases hKeep5 with ⟨_, hm5⟩; clear hmv5
                                      refine sf_wp_call_m hB.hLvlImax (lkCtor2ObjSpec_mono M _) ?_
                                        (fun _ _ h => h)
                                      refine ⟨st5, curRoots, .level (valsL[u.toNat]'(by omega)),
                                        .level (valsL[v.toNat]'(by omega)),
                                        .level (.imax (valsL[u.toNat]'(by omega))
                                          (valsL[v.toNat]'(by omega))), _, ⟨_, _, rfl, rfl, rfl⟩,
                                        hdenU5, hdenV5, hm5,
                                        fun stO exO mO hpO hmO => by
                                          have hgo := hTrFail stO pos3 exO mO hpos3 (hp45.trans hpO)
                                            hmO
                                          clear hTrOk hTrFail hErrRet hFinBin; sym => fsteps,
                                        fun lv st6 m6 hlvNe hp6 hdenLv hm6 => by
                                          have hgo := hFinBin lv _ st6 m6 hlvNe hp6 hdenLv rfl hm6
                                          clear hTrOk hTrFail hErrRet hFinBin; sym => fsteps⟩
                  clear hJ23 hTrOk hTrFail hErrRet
                  rcases ht23 with rfl | rfl <;> (sym => fsteps)
                · clear hJ23
                  by_cases ht4 : tag = 4#32
                  · subst ht4
                    have hne2 : (4#32 : BitVec 32) ≠ 2#32 := by decide
                    have hne3 : (4#32 : BitVec 32) ≠ 3#32 := by decide
                    sym => fsteps; ftactic =>
                      refine sf_wp_call_m hU32 univCurU32Spec_mono
                        ⟨buf, bs, pos1, 0#32, pad, M.inv rt stL curRoots ⋆ array64 lp ptrsL ⋆ Ftbl,
                          hpos1, hfit, by unfold sfCursorMem; framecalc using hm1,
                          fun ni32 pos2 err2 m2 hpos2 hm2 herr2 hu32 => ?_⟩ (fun _ _ h => h)
                      clear hm1; let ni : BitVec 64 := ni32.setWidth 64
                      have hniNat : ni.toNat = ni32.toNat := bv64_setWidth32_toNat ni32
                      unfold sfCursorMem at hm2
                      obtain ⟨Rnn, hm2Nn⟩ : ∃ Rnn, (cell64 (tbl + 8#64) nn ⋆ Rnn) m2 := by
                        dsimp only [Ftbl] at hm2; unfold lkSfDecTablesMem at hm2
                        exact ⟨_, by framecalc using hm2⟩
                      by_cases hbad4 : err2 ≠ 0#32 ∨ nn.ule ni = true
                      · clear hTrOk hTrFail; sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                          have hFail : _J () m2 := by
                            apply hJ; sym => fsteps; ftactic =>
                              exact hErrRet pos2 1#32 stL bagEmpty _ hpos2
                                (DecodeModel.PreservesRoots.refl _ _)
                                (by rw [bagAdd_empty_left]; dsimp only [sfCur]
                                    unfold sfCursorMem; framecalc)
                          clear hJ; rcases hbad4 with he2 | hge
                          · sym => fsteps
                          · by_cases he2 : err2 ≠ 0#32; · sym => fsteps
                            have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20
                            sym => fsteps
                      · have ⟨he2n, hgen⟩ := not_or.mp hbad4
                        have he20 : err2 = 0#32 := Classical.not_not.mp he2n; subst he20
                        have hgeF : nn.ule ni = false := Bool.eq_false_iff.mpr hgen
                        have hniLt : ni.toNat < nps.length := by
                          have := bv64_lt_of_ule_false hgeF; omega
                        have ⟨_, hu32Eq⟩ := hu32 rfl
                        obtain ⟨Rnm, hm2Nm⟩ := tbl_name_cell_at hniLt (by omega) (m := m2)
                          (by dsimp only [Ftbl] at hm2; framecalc using hm2)
                        have hdenN0 := htdN.2.1 ni.toNat (by omega) hniLt
                        have hnmPosR : 0 < rest (nps[ni.toNat]'hniLt) :=
                          hsubN _ (bagOfNzList_pos_of_getElem hniLt (M.den_ne_zero st _ _ hdenN0))
                        have hnmPosC : 0 < curRoots (nps[ni.toNat]'hniLt) :=
                          bagAdd_pos_right hnmPosR
                        obtain ⟨Rc24, hmc24⟩ : ∃ Rc, (cell (t := i32) (c + 24#64) 0#32 ⋆ Rc) m2 :=
                          ⟨_, by framecalc using hm2⟩
                        have hKeep2 : ∃ _ : Unit, (M.inv rt stL curRoots ⋆ sfCur pos2 0#32) m2 :=
                          ⟨(), by dsimp only [sfCur]; unfold sfCursorMem; framecalc using hm2⟩
                        sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_J0, ⟨⟩⟩ ⟨_, _⟩; clear hm2; sym => fsteps; ftactic =>
                            rcases hKeep2 with ⟨_, hm2⟩; clear hmc24 hm2Nn
                            refine sf_wp_call_m hB.hInc (lkIncObjSpec_mono M) ?_ (fun _ _ h => h)
                            refine ⟨rt, stL, curRoots, _, hnmPosC, hm2, fun st3 m3 hp3 hm3 => ?_⟩
                            clear hm2 hm2Nm
                            obtain ⟨Rnm3, hm3Nm⟩ := tbl_name_cell_at hniLt (by omega) (m := m3)
                              (by dsimp only [sfCur, Ftbl] at hm3; framecalc using hm3)
                            have hKeep3 : ∃ _ : Unit, (M.inv rt st3 (bagAdd (bagSingle
                                (nps[ni.toNat]'hniLt)) curRoots) ⋆ sfCur pos2 0#32) m3 := ⟨(), hm3⟩
                            clear hm3; sym => fsteps; ftactic =>
                              rcases hKeep3 with ⟨_, hm3⟩; clear hm3Nm
                              refine sf_wp_call_m hB.hLvlParam (lkCtor1ObjSpec_mono M _) ?_
                                (fun _ _ h => h)
                              refine ⟨st3, curRoots, .name (nvs[ni.toNat]'(by omega)),
                                .level (.param (nvs[ni.toNat]'(by omega))), _, ⟨_, rfl, rfl⟩,
                                hp3.1 _ _ hnmPosC (hpL.1 _ _ hnmPosR hdenN0), hm3,
                                fun stO exO mO hpO hmO => by
                                  have hgo := hTrFail stO pos2 exO mO hpos2 (hp3.trans hpO) hmO
                                  clear hTrOk hTrFail hErrRet; sym => fsteps,
                                fun lv st4 m4 hlvNe hp4 hdenLv hm4 => by
                                  have hdec1 := decLevels_dec1_tag4 nvs valsL bs posL pos1 pos2
                                    ni32 (by omega) hu8Eq hu32Eq
                                  have hgo := hTrOk lv (.param (nvs[ni.toNat]'(by omega))) st4 pos2
                                    m4 hlvNe hpos2 (hp3.trans hp4) hdenLv
                                    (by simpa [hniNat] using hdec1) hm4
                                  clear hTrOk hTrFail hErrRet; sym => fsteps⟩
                  · have ⟨ht2n, ht3n⟩ := not_or.mp ht23; clear hTrOk hTrFail
                    sym => fsteps; ftactic =>
                      exact hErrRet pos1 1#32 stL bagEmpty _ hpos1
                        (DecodeModel.PreservesRoots.refl _ _)
                        (by rw [bagAdd_empty_left]; dsimp only [sfCur]; unfold sfCursorMem
                            framecalc)
  · have hult : i.ult nl = false := by simp [BitVec.ult, hilt]
    have hiEq : i.toNat = nl.toNat := by omega
    rw [hiEq] at hszL hdecL; clear ih
    sym => fsteps; ftactic =>
      exact hk 1#32 posL 0#32 stL ptrsL bagEmpty ml hposL hlenL hpL
        (by rw [bagAdd_empty_left]; dsimp only [Ftbl] at hml; framecalc using hml)
        fun _ => ⟨rfl, rfl, valsL, hszL, htdL, hdecL⟩

end

#assert_std3 univFreeObjArraySpec
#assert_std3 univFreeObjArraySpec_mono
#assert_std3 lk_sf_free_obj_array_univ_wp
#assert_std3 univAllocZeroU64sSpec
#assert_std3 univAllocZeroU64sSpec_mono
#assert_std3 lk_sf_alloc_zero_u64s_univ_wp
#assert_std3 univOptTableGetSpec
#assert_std3 univOptTableGetSpec_mono
#assert_std3 lk_sf_opt_table_get_univ_wp
#assert_std3 univDecStringSpec
#assert_std3 univDecStringSpec_mono
#assert_std3 lk_sf_dec_string_univ_wp
#assert_std3 univDecIdxListSpec
#assert_std3 univDecIdxListSpec_mono
#assert_std3 lk_sf_dec_idx_list_univ_wp
#assert_std3 univDecNamesSpec
#assert_std3 univDecNamesSpec_mono
#assert_std3 lk_sf_dec_names_univ_wp
#assert_std3 univDecLevelsSpec
#assert_std3 univDecLevelsSpec_mono
#assert_std3 tbl_lvl_cell_at
#assert_std3 tbl_name_cell_at
#assert_std3 tbl_expr_cell_at
#assert_std3 bv64_setWidth32_toNat
#assert_std3 bv64_lt_of_ule_false
#assert_std3 lk_sf_dec_levels_univ_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
