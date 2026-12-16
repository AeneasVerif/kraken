/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Positive Witness #1 Phase B Decode (`sfStreamDefP0` -> `SfDefP0Objs`)
(`SingleFile/FullWpDefP0Decode`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` / `0` `Env.Cert` imports, `<= std3`, `0`
`sorry`,
`0` `maxHeartbeats`): instantiates `sfDecodeFileOkDefnSpec` on `sfStreamDefP0` (`def P0 : Sort 1 :=
Sort 0`, `71` B) returning `0#32`, `decls` (`[o.decl]`), all 8 objects `o : SfDefP0Objs` at `rc =
1`,
`rm.liveObjs = 8`, `rm.delCap = 0`, and `SfHeapBudget1 ... 48`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Decode

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Helpers
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpDefP0Decode leaked arch imports: {arch.toList}"

public section

private theorem sf_cell64_to_two_i32_dec {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) :
    ∃ v0 v1 : BitVec 32, (cell (t := i32) a v0 ⋆ cell (t := i32) (a + 4#64) v1 ⋆ R) m := by
  have hr8 : (region a 8 ⋆ R) m := sep_mono (P := cell64 a v) (fun _ h => cell64_to_region8 h) hm
  have hsp := sf_region_split (a := a) (n₁ := 4) (n₂ := 4) (by decide) (m := m) hr8
  rcases sep_iff.mp (show (region a 4 ⋆ (region (a + 4#64) 4 ⋆ R)) m by framecalc using hsp) with
    ⟨m1, m2, hu, hd, hr1, hm2⟩
  obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 4) hr1
  have h1 : (region (a + 4#64) 4 ⋆ (cell (t := i32) a v0 ⋆ R)) m := by
    have : (cell (t := i32) a v0 ⋆ (region (a + 4#64) 4 ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hm2⟩
    framecalc using this
  rcases sep_iff.mp h1 with ⟨m3, m4, hu2, hd2, hr2, hm4⟩
  obtain ⟨v1, hv1⟩ := region_to_cell_bits (b := 4) hr2
  have h2 : (cell (t := i32) (a + 4#64) v1 ⋆ (cell (t := i32) a v0 ⋆ R)) m :=
    sep_iff.mpr ⟨m3, m4, hu2, hd2, hv1, hm4⟩
  exact ⟨v0, v1, by framecalc using h2⟩

theorem sf_cur_u8_lit {c buf : BitVec 64} {bs : List UInt8} {pos : Nat} {v : BitVec 32}
    {pad : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hlt : pos < bs.length) (hfit : bs.length < 2 ^ 64)
    (hv : (bs[pos]'hlt).toBitVec.setWidth 32 = v)
    (hm : (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
           bytes buf bs ⋆ R) m)
    (hK : ∀ m',
      (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (pos + 1)) 0#32 pad ⋆
           bytes buf bs ⋆ R) m' → Q (v, ()) m') :
    sfCps sfCurU8Spec (c, ()) Q m :=
  sf_cur_u8_of_bytes hlt hfit hm fun m' hm' => by rw [hv]; exact hK m' hm'

theorem sf_cur_u32_lit {c buf : BitVec 64} {bs : List UInt8} {pos : Nat} {v : BitVec 32}
    {pad : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hb : pos + 4 ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hv : (bs[pos]'(by omega)).toBitVec.setWidth 32 |||
          ((bs[pos + 1]'(by omega)).toBitVec.setWidth 32 <<< 8#32) |||
          ((bs[pos + 2]'(by omega)).toBitVec.setWidth 32 <<< 16#32) |||
          ((bs[pos + 3]'(by omega)).toBitVec.setWidth 32 <<< 24#32) = v)
    (hm : (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
           bytes buf bs ⋆ R) m)
    (hK : ∀ m',
      (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (pos + 4)) 0#32 pad ⋆
           bytes buf bs ⋆ R) m' → Q (v, ()) m') :
    sfCps sfCurU32Spec (c, ()) Q m :=
  sf_cur_u32_of_bytes hb hfit hm fun m' hm' => by rw [hv]; exact hK m' hm'

theorem sf_region32_to_cursor {c : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region c 32 ⋆ R) m) :
    ∃ buf len pos err pad, (sfCursorMem c buf len pos err pad ⋆ R) m := by
  obtain ⟨vs, hvLen, hvs⟩ := sf_region_split_u64s (base := c) (n := 4) (m := m) (R := R)
    (by decide) hm
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try (simp at hvLen)
  simp only [array64, BitVec.add_assoc] at hvs
  obtain ⟨err, pad, h2⟩ := sf_cell64_to_two_i32_dec (a := c + 24#64) (v := v3) (m := m)
    (by framecalc using hvs)
  refine ⟨v0, v1, v2, err, pad, ?_⟩
  unfold sfCursorMem; simp only [BitVec.add_assoc] at h2 ⊢; framecalc using h2

theorem sf_cursor_to_region32 {c buf len pos : BitVec 64} {err pad : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (sfCursorMem c buf len pos err pad ⋆ R) m) :
    (region c 32 ⋆ R) m := by
  unfold sfCursorMem at hm
  have h1 : (array64 c [buf, len, pos] ⋆
      (cell (t := i32) (c + 24#64) err ⋆ cell (t := i32) (c + 28#64) pad ⋆ R)) m := by
    simp only [array64, BitVec.add_assoc]; framecalc using hm
  have r0 := sf_array64_to_region (base := c) (vs := [buf, len, pos]) (by simp) (m := m) h1
  have r1 := two_cell32_to_region8 (p := c + 24#64) (e0 := err) (e1 := pad) (m := m)
    (by rw [show c + 24#64 + 4#64 = c + 28#64 by rw [BitVec.add_assoc]; rfl]; framecalc using r0)
  exact sf_region_merge (a := c) (n₁ := 24) (n₂ := 8) (by decide) (m := m) (by framecalc using r1)

theorem sf_region48_to_tables {tbl : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region tbl 48 ⋆ R) m) :
    ∃ t0 t1 t2 t3 t4 t5, (lkSfDecTablesMem tbl t0 t1 t2 t3 t4 t5 ⋆ R) m := by
  obtain ⟨vs, hvLen, hvs⟩ := sf_region_split_u64s (base := tbl) (n := 6) (m := m) (R := R)
    (by decide) hm
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5,
    _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp at hvLen)
  refine ⟨v0, v1, v2, v3, v4, v5, ?_⟩
  unfold lkSfDecTablesMem; simp only [array64, BitVec.add_assoc] at hvs ⊢; framecalc using hvs

theorem sf_tables_to_region48 {tbl t0 t1 t2 t3 t4 t5 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lkSfDecTablesMem tbl t0 t1 t2 t3 t4 t5 ⋆ R) m) :
    (region tbl 48 ⋆ R) m := by
  have h6 : (array64 tbl [t0, t1, t2, t3, t4, t5] ⋆ R) m := by
    unfold lkSfDecTablesMem at hm; simp only [array64, BitVec.add_assoc] at hm ⊢; framecalc using hm
  exact sf_array64_to_region (base := tbl) (vs := [t0, t1, t2, t3, t4, t5]) (by simp) (m := m) h6

private theorem sf_allocMap_erase_insert_ne {L : AllocMap} {a b : BitVec 64} {c : Nat} (hne : a ≠
  b) :
    AllocMap.erase (L.insert a c) b = (AllocMap.erase L b).insert a c := by
  funext q; unfold AllocMap.erase AllocMap.insert
  by_cases hqb : q = b
  · subst hqb; simp [hne.symm]
  · simp [hqb]

private theorem sf_allocMap_none_of_insert {L : AllocMap} {a b : BitVec 64} {c : Nat}
    (h : (L.insert a c) b = none) : L b = none ∧ b ≠ a := by
  unfold AllocMap.insert at h; split at h
  · cases h
  · exact ⟨h, by assumption⟩

/-! ## 1. Cell-Guarded `lk_sf_dec_levels`, `lk_sf_dec_exprs`, & Parametric `lk_sf_decode_file` -/

attribute [local irreducible] sfCanonΓL1

private theorem list_sublist_of_filter_eq_dec {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem sfL1_has_dec_sub (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {coreCallees decCallees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hCore : List.Sublist coreCallees lkCoreFullMod.fns)
    (hDec : List.Sublist (decCallees ++ [f]) lkSfDecodeLayer1_fns)
    (hLive : ((coreCallees ++ decCallees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hfWf : f.Wf)
    (hCalls : Module.checkFnsCallsOk [] ((coreCallees ++ decCallees).map Fn.sig) [] [f] = true)
    (hNoInd : fnNoCallInd f = true) (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub : List.Sublist ((coreCallees ++ decCallees) ++ [f]) lkSfRtCoreEnv_fns := by
    rw [List.append_assoc]; dsimp only [lkSfRtCoreEnv_fns]
    exact (hCore.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))))).append hDec
  have hSub0 := sublist_rtLive_filter_split hSub
  have hfLive : ((coreCallees ++ decCallees) ++ [f]).filter (fun g => sfIsLiveName g.name) =
      (coreCallees ++ decCallees) ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk ((coreCallees ++ decCallees).map Fn.sig ++ []) [] := by
    have hc :=
      Module.checkFnsCallsOk_ok [] ((coreCallees ++
        decCallees).map Fn.sig) [] [f] [] f [] hCalls rfl
    simpa using hc
  unfold sfCanonΓL1 at hWp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hWp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hfWf hcalls hNoInd hxf hWp

/-- Cell-guarded `lk_sf_cur_u8` spec: carries `∃ R, (cell64 addr val ⋆ R) m` at entry! -/
@[expose] def sfCurU8WithCell (addr val : BitVec 64) : Spec [i64] [i32] :=
  fun (c, ()) m Q X => (∃ R, (cell64 addr val ⋆ R) m) ∧ sfCurU8Spec (c, ()) m Q X

/-- Cell-guarded `lk_sf_dec_levels` spec: `cell64 (tbl + 24#64) numLevels` is carried at every loop
entry and exit directly (ZERO universal memory-inversion obligation!). -/
@[expose] def sfDecLevelsInvSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (levelsPtr numLevels : BitVec 64) (olds : List (BitVec 64)),
      olds.length = numLevels.toNat ∧ numLevels.toNat * 8 < 2 ^ 64 ∧
      lkSfDecLevelsLoopSpec (sfCurU8WithCell (tbl + 24#64) numLevels) sfCurU32Spec lkIncSpec
        lkLevelMkSuccSpec rt c tbl levelsPtr 0 olds m
        (fun r m' => (∃ R, (cell64 (tbl + 24#64) numLevels ⋆ R) m') ∧ Q r m')

private theorem sf_lkIncSpec_mono' : SfSpecMono lkIncSpec :=
  fun _ _ _ _ _ _ h imp => lkIncSpec_mono h imp

private theorem sf_lkLevelMkSuccSpec_mono' : SfSpecMono lkLevelMkSuccSpec := by
  rintro ⟨rt0, u0, ⟨⟩⟩ m0 P1 P2 _ _ ⟨ud, hAt, hbr⟩ imp0
  refine ⟨ud, hAt, ?_⟩
  by_cases hd : lkLevelMaxDepth < lkLvlDataDepth ud + 1
  · rw [ite_eq_left hd] at hbr ⊢
    exact LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono hbr fun _ m' h =>
      imp0 _ m' h
  · rw [ite_eq_right hd] at hbr ⊢
    rcases hbr with ⟨regs, live, rm, R, hm, hoom, hok⟩
    exact ⟨regs, live, rm, R, hm,
      fun m1 ho hm1 => LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono
        (hoom m1 ho hm1) fun _ m2 h => imp0 _ m2 h,
      fun p m' hp => imp0 _ m' (hok p m' hp)⟩

theorem sfDecLevelsInvSpec_mono : SfSpecMono sfDecLevelsInvSpec := by
  have hLoop : ∀ rt c tbl lvs nl idx ds m Q1 Q2, (∀ r m', Q1 r m' → Q2 r m') →
      lkSfDecLevelsLoopSpec (sfCurU8WithCell (tbl + 24#64) nl) sfCurU32Spec lkIncSpec
        lkLevelMkSuccSpec rt c tbl lvs idx ds m Q1 →
      lkSfDecLevelsLoopSpec (sfCurU8WithCell (tbl + 24#64) nl) sfCurU32Spec lkIncSpec
        lkLevelMkSuccSpec rt c tbl lvs idx ds m Q2 := by
    intro rt c tbl lvs nl idx ds; induction ds generalizing idx with
    | nil => intro m Q1 Q2 imp h; exact imp _ _ h
    | cons old rest ih =>
      intro m Q1 Q2 imp ⟨hcell, hu8⟩
      refine ⟨hcell, sfCurU8Spec_mono _ _ _ _ _ _ hu8 fun ⟨tag, ⟨⟩⟩ m1 ⟨h1, hbr⟩ => ⟨h1, ?_⟩⟩
      by_cases ht0 : tag = 0#32
      · rw [ite_eq_left ht0] at hbr ⊢; rcases hbr with ⟨Rw, hmw, hk⟩
        exact ⟨Rw, hmw, fun m2 hm2 => ih (idx + 1) m2 Q1 Q2 imp (hk m2 hm2)⟩
      · rw [ite_eq_right ht0] at hbr ⊢
        refine ⟨hbr.1, sfCurU32Spec_mono _ _ _ _ _ _ hbr.2 fun ⟨u32, ⟨⟩⟩ m2 ⟨⟨R2, hm2⟩, hlt, u, Ru,
          hmu, hinc⟩ =>
          ⟨⟨R2, hm2⟩, hlt, u, Ru, hmu, lkIncSpec_mono hinc fun () m3 ⟨hm3, hmk⟩ =>
            ⟨hm3, sf_lkLevelMkSuccSpec_mono' _ _ _ _ _ _ hmk fun ⟨lv, ⟨⟩⟩ m4 ⟨hlv, Rw, hmw, hk⟩ =>
              ⟨hlv, Rw, hmw, fun m5 hm5 => ih (idx + 1) m5 Q1 Q2 imp (hk m5 hm5)⟩⟩⟩⟩
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨lvs, nl, olds, hlen, hfit, hlp⟩ imp
  exact ⟨lvs, nl, olds, hlen, hfit, hLoop rt c tbl lvs nl 0 olds m _ _
    (fun r m' ⟨hc, hq⟩ => ⟨hc, imp r m' hq⟩) hlp⟩

theorem sfCanonΓL1_has_dec_levels_inv (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_levels" sfDecLevelsInvSpec := by
  have hU8 := sfCanonΓL1_has_cur_u8 ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hZero := sfCanonΓL1_has_level_zero ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hMkSucc := sfCanonΓL1_has_level_mk_succ ro hnd
  have hCoreCal : List.Sublist
      [lk_inc, lk_level_zero, lk_level_mk_succ, lk_level_mk_max_raw,
       lk_level_mk_imax_raw, lk_level_mk_param] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc] lkObj_fns :=
      list_sublist_of_filter_eq_dec (fun f => f.name == "lk_inc") rfl
    have hLev : List.Sublist
        [lk_level_zero, lk_level_mk_succ, lk_level_mk_max_raw,
         lk_level_mk_imax_raw, lk_level_mk_param] lkLevel_fns :=
      list_sublist_of_filter_eq_dec (fun f =>
        (["lk_level_zero", "lk_level_mk_succ", "lk_level_mk_max_raw",
          "lk_level_mk_imax_raw", "lk_level_mk_param"] : List Sym).contains f.name) rfl
    exact lkCore_sub_of_parts (List.nil_sublist _) hObj (List.nil_sublist _) hLev
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  refine sfL1_has_dec_sub (decCallees := [lk_sf_cur_u8, lk_sf_cur_u32]) (f := lk_sf_dec_levels)
    ro hnd hCoreCal
    (list_sublist_of_filter_eq_dec (fun f =>
      (["lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_dec_levels"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_dec_levels_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q ⟨lvs, nl, olds, hlen, hfit, hlp⟩
  refine wp_mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) _ m
    (lk_sf_dec_levels_wp _
      (S_u8 := sfCurU8WithCell (tbl + 24#64) nl) (S_u32 := sfCurU32Spec)
      (S_inc := lkIncSpec) (S_mkSucc := lkLevelMkSuccSpec)
      (fun _ _ _ _ _ _ h imp => ⟨h.1, sfCurU8Spec_mono _ _ _ _ _ _ h.2 imp⟩)
      sfCurU32Spec_mono sf_lkIncSpec_mono' sf_lkLevelMkSuccSpec_mono'
      (fun xs m' Q' X' h => hU8 xs m' Q' X' h.2) hU32 hZero hInc hMkSucc
      rt c tbl lvs nl olds m _ _ hlen hfit
      (fun _ ds _ h => by cases ds with | nil => exact h.1 | cons _ _ => exact h.1) hlp)

/-- Cell-guarded `lk_sf_dec_expr_one` spec: carries `∃ R, (cell64 addr val ⋆ R) m` at entry! -/
@[expose] def sfDecExprOneSortWithCell (addr val : BitVec 64) : Spec [i64, i64, i64, i64] [i64] :=
  fun xs m Q X =>
    (∃ R, (cell64 addr val ⋆ R) m) ∧
    lkSfDecExprOneSortSpec sfCurU8Spec sfCurU32Spec lkIncSpec lkExprMkSortSpec xs m Q X

/-- Cell-guarded `lk_sf_dec_exprs` spec over `.sort` entries (ZERO memory-inversion obligation!). -/
@[expose] def sfDecExprsSortInvSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (exprsPtr numExprs : BitVec 64) (olds : List (BitVec 64)),
      olds.length = numExprs.toNat ∧ numExprs.toNat * 8 < 2 ^ 64 ∧
      lkSfDecExprsLoopSpec (sfDecExprOneSortWithCell (tbl + 40#64) numExprs)
        rt c tbl exprsPtr 0 olds m
        (fun r m' => (∃ R, (cell64 (tbl + 40#64) numExprs ⋆ R) m') ∧ Q r m')

private theorem sf_lkExprMkSortSpec_mono' : SfSpecMono lkExprMkSortSpec := by
  rintro ⟨rt0, u0, ⟨⟩⟩ m0 P1 P2 _ _ ⟨ud, regs, live, rm, R, hAt, hm0, hOom, hOk⟩ imp0
  exact ⟨ud, regs, live, rm, R, hAt, hm0,
    fun m1 ho hm1 =>
      LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono (hOom m1 ho hm1)
        fun _ m2 hq => imp0 _ m2 hq,
    fun p m' hp => imp0 _ m' (hOk p m' hp)⟩

theorem sfDecExprsSortInvSpec_mono : SfSpecMono sfDecExprsSortInvSpec := by
  have hOneM : ∀ a v, SfSpecMono (sfDecExprOneSortWithCell a v) := fun a v =>
    fun _ _ _ _ _ _ h imp => ⟨h.1, lkSfDecExprOneSortSpec_mono sfCurU8Spec_mono sfCurU32Spec_mono
      sf_lkIncSpec_mono' sf_lkExprMkSortSpec_mono' _ _ _ _ _ _ h.2 imp⟩
  have hLoop : ∀ rt c tbl ex ne idx ds m Q1 Q2, (∀ r m', Q1 r m' → Q2 r m') →
      lkSfDecExprsLoopSpec (sfDecExprOneSortWithCell (tbl + 40#64) ne) rt c tbl ex idx ds m Q1 →
      lkSfDecExprsLoopSpec (sfDecExprOneSortWithCell (tbl + 40#64) ne) rt c tbl ex idx ds m Q2 := by
    intro rt c tbl ex ne idx ds; induction ds generalizing idx with
    | nil => intro m Q1 Q2 imp h; exact imp _ _ h
    | cons old rest ih =>
      intro m Q1 Q2 imp h
      refine hOneM _ _ _ _ _ _ _ _ h fun ⟨e, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases he : e = 0#64
      · rw [ite_eq_left he] at h1 ⊢; exact imp _ _ h1
      · rw [ite_eq_right he] at h1 ⊢; rcases h1 with ⟨Rw, hmw, hk⟩
        exact ⟨Rw, hmw, fun m2 hm2 => ih (idx + 1) m2 Q1 Q2 imp (hk m2 hm2)⟩
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ex, ne, olds, hlen, hfit, hlp⟩ imp
  exact ⟨ex, ne, olds, hlen, hfit, hLoop rt c tbl ex ne 0 olds m _ _
    (fun r m' ⟨hc, hq⟩ => ⟨hc, imp r m' hq⟩) hlp⟩

theorem sfCanonΓL1_has_dec_exprs_sort_inv (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_exprs" sfDecExprsSortInvSpec := by
  have hOne := sfCanonΓL1_has_dec_expr_one_sort ro hnd
  have hOneM : ∀ a v, SfSpecMono (sfDecExprOneSortWithCell a v) := fun a v =>
    fun _ _ _ _ _ _ h imp => ⟨h.1, lkSfDecExprOneSortSpec_mono sfCurU8Spec_mono sfCurU32Spec_mono
      sf_lkIncSpec_mono' sf_lkExprMkSortSpec_mono' _ _ _ _ _ _ h.2 imp⟩
  refine sfL1_has_dec_sub (decCallees := [lk_sf_dec_expr_one]) (f := lk_sf_dec_exprs)
    ro hnd (List.nil_sublist _)
    (list_sublist_of_filter_eq_dec (fun f =>
      f.name == "lk_sf_dec_expr_one" || f.name == "lk_sf_dec_exprs") rfl)
    (by t_kernel_rfl) lk_sf_dec_exprs_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q ⟨ex, ne, olds, hlen, hfit, hlp⟩
  refine wp_mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) _ m
    (lk_sf_dec_exprs_wp _ (hOneM _ _) (fun xs m' Q' X' h => hOne xs m' Q' X' h.2)
      rt c tbl ex ne olds m _ _ hlen hfit (fun _ h => h)
      (fun _ ds _ h => by cases ds with | nil => exact h.1 | cons _ _ => exact h.1) hlp)

/-- Parametric cell-guarded `lk_sf_decode_file` spec for `.sort`-expr `LK_DECL_DEFN` streams
(supports BOTH `lkDecCoreSpec` for `sfStreamDefP0` AND `sfDecGenSpec` for `sfStreamBadSort`!). -/
@[expose] def sfDecodeFileOkDefnGenSpec (S_decArr : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  lkSfDecodeFileOkSpec c0MheapMallocSpec c0MheapFreeSpec sfCurU32Spec
    (lkSfAllocZeroU64sSpec c0MheapMallocSpec)
    (lkSfFreeObjArraySpec S_decArr c0MheapFreeSpec)
    sfDecNamesSpec sfDecLevelsInvSpec sfDecExprsSortInvSpec sfDecDeclOneDefnSpec

theorem sfCanonΓL1_has_decode_file_ok_defn_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (S_decArr : Spec [i64, i64] [i32]) (hDecM : SfSpecMono S_decArr)
    (hFA : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_obj_array"
      (lkSfFreeObjArraySpec S_decArr c0MheapFreeSpec)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file" (sfDecodeFileOkDefnGenSpec S_decArr) := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hAlZ := sfCanonΓL1_has_alloc_zero_u64s ro hnd
  have hDN := sfCanonΓL1_has_dec_names ro hnd
  have hDL := sfCanonΓL1_has_dec_levels_inv ro hnd
  have hDE := sfCanonΓL1_has_dec_exprs_sort_inv ro hnd
  have hDD := sfCanonΓL1_has_dec_decl_one_defn ro hnd
  have hMalM : SfSpecMono c0MheapMallocSpec :=
    fun _ _ _ _ _ _ ⟨r, l, R, hm, hk⟩ imp => ⟨r, l, R, hm, fun p m' hp => imp _ _ (hk p m' hp)⟩
  have hFrM : SfSpecMono c0MheapFreeSpec := fun ⟨mh, p, ⟨⟩⟩ _ _ _ _ _ ⟨r, l, R, hb⟩ imp => by
    refine ⟨r, l, R, ?_⟩
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
    · rw [ite_eq_right hp] at hb ⊢; rcases hb with ⟨cap, hl, hm, hk⟩
      exact ⟨cap, hl, hm, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩
  have hAlZM : SfSpecMono (lkSfAllocZeroU64sSpec c0MheapMallocSpec) := by
    rintro ⟨rt, cnt, ⟨⟩⟩ m Q1 Q2 _ _ h imp; dsimp only [lkSfAllocZeroU64sSpec] at h ⊢
    by_cases hc : cnt = 0#64
    · rw [ite_eq_left hc] at h ⊢; exact imp _ _ h
    · rw [ite_eq_right hc] at h ⊢
      refine sfCps_mono hMalM h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h1 ⊢; exact imp _ _ h1
      · rw [ite_eq_right hr] at h1 ⊢; rcases h1 with ⟨o, R, hl, hf, hm1, hk⟩
        exact ⟨o, R, hl, hf, hm1, fun m2 hm2 => imp _ _ (hk m2 hm2)⟩
  have hIncM : SfSpecMono lkIncSpec := fun _ _ _ _ _ _ h imp => lkIncSpec_mono h imp
  have hStrM : SfSpecMono (lkSfDecStringSpec sfCurU32Spec lkAllocStringRegionSpec) :=
    lkSfDecStringSpec_mono sfCurU32Spec_mono fun ⟨rt, sz, sc, ul, ⟨⟩⟩ m Q1 Q2 _ _ h imp => by
      dsimp only [lkAllocStringRegionSpec] at h ⊢
      by_cases hb : sz = 0#64 ∨ sc.toNat < sz.toNat ∨ 0x10000000 < sc.toNat
      · rw [ite_eq_left hb] at h ⊢; exact imp _ _ h
      · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨r, l, rm, R, hm, hk⟩
        exact ⟨r, l, rm, R, hm, fun p m' hp => imp _ _ (hk p m' hp)⟩
  have hDNLoop : ∀ rt c nms idx ds mx Q1 Q2, (∀ r mz, Q1 r mz → Q2 r mz) →
      lkSfDecNamesLoopSpec sfCurU8Spec sfCurU32Spec
        (lkSfDecStringSpec sfCurU32Spec lkAllocStringRegionSpec) lkIncSpec sfNameMkStrSpec
        rt c nms idx ds mx Q1 →
      lkSfDecNamesLoopSpec sfCurU8Spec sfCurU32Spec
        (lkSfDecStringSpec sfCurU32Spec lkAllocStringRegionSpec) lkIncSpec sfNameMkStrSpec
        rt c nms idx ds mx Q2 := by
    intro rt c nms idx ds; induction ds generalizing idx with
    | nil => intro mx Q1 Q2 imp h; exact imp _ _ h
    | cons _ rest ih =>
      intro mx Q1 Q2 imp h
      refine sfCps_mono sfCurU8Spec_mono h fun ⟨tag, ⟨⟩⟩ m1 ⟨h1, hbr⟩ => ⟨h1, ?_⟩
      by_cases ht0 : tag = 0#32
      · rw [ite_eq_left ht0] at hbr ⊢; rcases hbr with ⟨Rw, hmw, hk⟩
        exact ⟨Rw, hmw, fun m2 hm2 => ih (idx + 1) m2 Q1 Q2 imp (hk m2 hm2)⟩
      · rw [ite_eq_right ht0] at hbr ⊢
        exact ⟨hbr.1, sfCps_mono sfCurU32Spec_mono hbr.2 fun ⟨pre32, ⟨⟩⟩ m2 ⟨h2a, h2b, h2c⟩ =>
          ⟨h2a, h2b, sfCps_mono hStrM h2c fun ⟨s, ⟨⟩⟩ m3 ⟨hs, pNm, R3, hm3, h3⟩ =>
            ⟨hs, pNm, R3, hm3, sfCps_mono hIncM h3 fun () m4 ⟨h4a, h4b⟩ =>
              ⟨h4a, sfCps_mono sfNameMkStrSpec_mono h4b fun ⟨nm, ⟨⟩⟩ m5 ⟨hnm, Rw, hmw, hk6⟩ =>
                ⟨hnm, Rw, hmw, fun m6 hm6 => ih (idx + 1) m6 Q1 Q2 imp (hk6 m6 hm6)⟩⟩⟩⟩⟩
  have hDNM : SfSpecMono sfDecNamesSpec := fun ⟨rt, c, nms, nn, ⟨⟩⟩ m Q1 Q2 _ _ ⟨o, hl, hf,
    hlp⟩ imp =>
    ⟨o, hl, hf, hDNLoop rt c nms 0 o m Q1 Q2 imp hlp⟩
  have hMkCtorM : ∀ {rt tag objs sc drops m Q1 Q2}, (∀ r m', Q1 r m' → Q2 r m') →
      lkMkCtorSpecCore rt tag objs sc drops m Q1 → lkMkCtorSpecCore rt tag objs sc drops m Q2 := by
    intro rt tag objs sc drops m Q1 Q2 imp ⟨r, l, rm, R, hm, hoom, hok⟩
    have hCh : ∀ ds mx, lkDecChainSpec rt ds mx (fun m2 => Q1 (0#64, ()) m2) →
        lkDecChainSpec rt ds mx (fun m2 => Q2 (0#64, ()) m2) := by
      intro ds; induction ds with
      | nil => intro mx h; exact imp _ _ h
      | cons x xs ih =>
        intro mx h
        exact LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono h fun _ m' h'
          => ih m' h'
    exact ⟨r, l, rm, R, hm, fun m1 ho hm1 => hCh drops m1 (hoom m1 ho hm1),
      fun p m' hp => imp _ _ (hok p m' hp)⟩
  have hDDM : SfSpecMono sfDecDeclOneDefnSpec :=
    lkSfDecDeclOneDefnSpec_mono sfCurU8Spec_mono sfCurU32Spec_mono
      (lkSfDecCvalOkSpec_mono sfCurU32Spec_mono sfDecIdxListEmptySpec_mono hIncM
        (fun _ _ _ _ _ _ h imp => hMkCtorM imp h))
      (lkSfDecHintsSpec_mono sfCurU8Spec_mono sfCurU32Spec_mono (fun _ _ _ _ _ _ h _ =>
        False.elim h))
      hIncM (fun _ _ _ _ _ _ h imp => hMkCtorM imp h) (fun _ _ _ _ _ _ h imp => hMkCtorM imp h)
  have hCoreCal : List.Sublist [c0_mheap_malloc, c0_mheap_free] lkCoreFullMod.fns := by
    have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq_dec (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
    exact lkCore_sub_of_parts hM (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
  exact sfL1_has_dec_sub
    (decCallees := [lk_sf_cur_u32, lk_sf_free_obj_array, lk_sf_alloc_zero_u64s,
      lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs, lk_sf_dec_decl_one])
    (f := lk_sf_decode_file) ro hnd hCoreCal
    (list_sublist_of_filter_eq_dec (fun f =>
      (["lk_sf_cur_u32", "lk_sf_free_obj_array", "lk_sf_alloc_zero_u64s",
        "lk_sf_dec_names", "lk_sf_dec_levels", "lk_sf_dec_exprs",
        "lk_sf_dec_decl_one", "lk_sf_decode_file"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_decode_file_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sf_decode_file_ok_wp _ hMalM hFrM sfCurU32Spec_mono hAlZM
        (lkSfFreeObjArraySpec_mono hDecM hFrM) hDNM sfDecLevelsInvSpec_mono
        sfDecExprsSortInvSpec_mono hDDM hMal hFr hU32 hAlZ hFA hDN hDL hDE hDD xs m Q _ hs)

/-! ## 2. `sf_decode_defP0` Sub-Helpers & Phase B Proof -/

/-- Helper for `lkSfAllocZeroU64sSpec` when `1 ≤ cnt ≤ 2` under `SfHeapBudget1`. -/
theorem sf_alloc_zero_u64s_ok {rt : BitVec 64} {cnt k : Nat}
    {regsA : List RegionEntry} {liveA : AllocMap} {RA : Mem 64 → Prop}
    {mA : Mem 64} {QA : Post [i64]}
    (hc1 : 1 ≤ cnt) (hc2 : cnt ≤ 2) (hBA : SfHeapBudget1 regsA liveA (k + 1))
    (hmA : (MultiHeapInv rt regsA liveA ⋆ RA) mA)
    (hKA : ∀ (arr : BitVec 64) (regsB : List RegionEntry) (aCap : Nat) (mB : Mem 64),
      SameRegionsGeom regsA regsB → arr ≠ 0#64 → cnt * 8 ≤ aCap → aCap = allocCap (cnt * 8) →
      liveA arr = none → SfHeapBudget1 regsB (AllocMap.insert liveA arr aCap) k →
      (MultiHeapInv rt regsB (AllocMap.insert liveA arr aCap) ⋆
       array64 arr (List.replicate cnt 0#64) ⋆
       region (arr + BitVec.ofNat 64 (cnt * 8)) (aCap - cnt * 8) ⋆ RA) mB →
      QA (arr, ()) mB) :
    sfCps (lkSfAllocZeroU64sSpec c0MheapMallocSpec) (rt, BitVec.ofNat 64 cnt, ()) QA mA := by
  dsimp only [sfCps, lkSfAllocZeroU64sSpec]
  have hcntNe : BitVec.ofNat 64 cnt ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  rw [ite_eq_right hcntNe]
  have hshl : (BitVec.ofNat 64 cnt <<< 3#64).toNat = cnt * 8 := by
    have : cnt = 1 ∨ cnt = 2 := by omega
    rcases this with rfl | rfl <;> decide
  refine ⟨regsA, liveA, RA, hmA, fun arr mB hB => ?_⟩
  rcases hB with ⟨rfl, hoom, _⟩ |
    ⟨regsB, aCap, hgB, harrNe, _, hge, hcapEq, _, _, _, hnoneB, hmB⟩
  · rw [hshl] at hoom
    exact absurd hoom (sfHeapBudget1_not_multiMayOom hmA hBA (by omega))
  · rw [hshl] at hge hcapEq
    dsimp only; rw [ite_eq_right harrNe]
    have hfitA : cnt * 8 + (aCap - cnt * 8) ≤ 2 ^ 64 := by
      have := sf_allocCap_le_2048 (n := cnt * 8) (by omega); omega
    have hspA := sf_region_split (a := arr) (n₁ := cnt * 8) (n₂ := aCap - cnt * 8) hfitA (m := mB)
      (by rw [show cnt * 8 + (aCap - cnt * 8) = aCap by omega]; framecalc using hmB)
    obtain ⟨olds, holdLen, hmB'⟩ := sf_region_split_u64s (base := arr) (n := cnt) (m := mB)
      (by omega) (by framecalc using hspA)
    have hcntNat : (BitVec.ofNat 64 cnt).toNat = cnt := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨olds,
      MultiHeapInv rt regsB (AllocMap.insert liveA arr aCap) ⋆
      region (arr + BitVec.ofNat 64 (cnt * 8)) (aCap - cnt * 8) ⋆ RA,
      by rw [holdLen, hcntNat], by rw [hcntNat]; omega,
      by framecalc using hmB', fun mC hmC => ?_⟩
    rw [hcntNat] at hmC
    exact hKA arr regsB aCap mC hgB harrNe hge hcapEq hnoneB
      (sfHeapBudget1_alloc_small hBA hgB (hcapEq ▸ sf_allocCap_le_2048 (by omega)))
      (by framecalc using hmC)

/-- Sub-helper 1: decode `names` (`[1#64, nm]`) from pos `20..32` of `sfStreamDefP0`. -/
private theorem sf_decode_defP0_names {rt st filePtr names : BitVec 64}
    {regs5 : List RegionEntry} {live5d : AllocMap} {rm : LkRtMeta} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hlo0 : rm.liveObjs = 0) (hbud5 : SfHeapBudget1 regs5 live5d 56)
    (hm : (sfCursorMem st filePtr 71#64 20#64 0#32 0#32 ⋆
           MultiHeapInv rt regs5 live5d ⋆ lkRtMetaMem rt rm ⋆
           array64 names [0#64, 0#64] ⋆ bytes filePtr sfStreamDefP0 ⋆ R) m)
    (hK : ∀ (strP0 nm : BitVec 64) (strCap nmCap : Nat) (regs7 : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs5 regs7 →
      strP0 ≠ 0#64 → isTaggedScalar strP0 = false → 35 ≤ strCap → strCap = allocCap 35 →
      live5d strP0 = none →
      nm ≠ 0#64 → isTaggedScalar nm = false → 32 ≤ nmCap → nmCap = allocCap 32 →
      (live5d.insert strP0 strCap) nm = none →
      SfHeapBudget1 regs7 ((live5d.insert strP0 strCap).insert nm nmCap) 54 →
      (sfCursorMem st filePtr 71#64 32#64 0#32 0#32 ⋆
       MultiHeapInv rt regs7 ((live5d.insert strP0 strCap).insert nm nmCap) ⋆
       lkRtMetaMem rt { rm with liveObjs := 2 } ⋆
       array64 names [1#64, nm] ⋆
       LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
       cell64 (strP0 + 8#64) 3#64 ⋆ cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
       bytes (strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ region (strP0 + 35#64) (strCap - 35) ⋆
       LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
       cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) strP0 ⋆
       cell64 (nm + 24#64) sfNameP0Hash ⋆ region (nm + 32#64) (nmCap - 32) ⋆
       bytes filePtr sfStreamDefP0 ⋆ R) m' →
      Q (1#32, ()) m') :
    sfCps sfDecNamesSpec (rt, st, names, 2#64, ()) Q m := by
  have hlen71 : sfStreamDefP0.length = 71 := sfStreamDefP0_len
  refine ⟨[0#64, 0#64], rfl, by decide, ?_⟩
  -- Name[0]: tag 0 at pos 20 -> names[0] = 1#64
  refine sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 20) (v := 0#32) (by decide) (by decide) rfl
    (m := m) (by rw [hlen71]; framecalc using hm) fun m12a hm12a => ?_
  refine ⟨⟨_, by unfold sfCursorMem at hm12a; framecalc using hm12a⟩, ?_⟩
  rw [ite_eq_left rfl]
  refine ⟨sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 21#64 0#32 0#32 ⋆
      bytes filePtr sfStreamDefP0 ⋆ MultiHeapInv rt regs5 live5d ⋆ lkRtMetaMem rt rm ⋆
      cell64 (names + 8#64) 0#64 ⋆ R,
    by simp only [array64] at hm12a ⊢; framecalc using hm12a, fun m12b hm12b => ?_⟩
  -- Name[1]: tag 1 at pos 21, pre=0 at pos 22, str("P0") at pos 26..32
  refine sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 21) (v := 1#32) (by decide) (by decide) rfl
    (m := m12b) (by framecalc using hm12b) fun m12c hm12c => ?_
  refine ⟨⟨_, by unfold sfCursorMem at hm12c; framecalc using hm12c⟩, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨rfl, ?_⟩
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 22) (v := 0#32) (by decide) (by decide) rfl
    (m := m12c) (by framecalc using hm12c) fun m12d hm12d => ?_
  refine ⟨⟨_, by unfold sfCursorMem at hm12d; framecalc using hm12d⟩, by decide, ?_⟩
  -- `lk_sf_dec_string` at pos 26: slen=2, bytes=[0x50, 0x30]
  dsimp only [sfCps, lkSfDecStringSpec]
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 26) (v := 2#32) (by decide) (by decide) rfl
    (m := m12d) (by framecalc using hm12d) fun m12e hm12e => ?_
  rw [hlen71] at hm12e
  refine ⟨filePtr, 71#64, 30#64, 0#32, 0#32, _, by framecalc using hm12e, ?_⟩
  rw [ite_eq_right (by decide)]
  have hP0Slice := sf_bytes_slice_of_bytes (bs := sfStreamDefP0) (pos := 30) (n := 2)
    (by decide) (by decide) (m := m12e) (by framecalc using hm12e)
  have hP0Eq : (sfStreamDefP0.drop 30).take 2 = [0x50, 0x30] := rfl
  rw [hP0Eq] at hP0Slice
  refine ⟨[0x50, 0x30], _, rfl, hP0Slice, ?_⟩
  -- `lk_alloc_string(rt, 3, 3, 2)`
  dsimp only [sfCps, lkAllocStringRegionSpec]; rw [ite_eq_right (by decide)]
  refine ⟨regs5, live5d, rm,
    sfCursorMem st filePtr 71#64 30#64 0#32 0#32 ⋆ bytes filePtr sfStreamDefP0 ⋆
    cell64 names 1#64 ⋆ cell64 (names + 8#64) 0#64 ⋆ R,
    by framecalc using hm12e, fun strP0 m12f hstr => ?_⟩
  rcases hstr with ⟨rfl, hoom, _⟩ |
    ⟨regs6, strCap, hg6, hstrNe, _, hnsStr, hstrGe, hstrCap, _, hnoneStr, hm12f⟩
  · exact absurd hoom (sfHeapBudget1_not_multiMayOom (m :=
      m12e) (by framecalc using hm12e) hbud5 (by decide))
  have h3 : (2#32 : BitVec 32).setWidth 64 + 1#64 = 3#64 := rfl
  have hutf : BitVec.ofNat 64 (sfUtf8Len [0x50, 0x30]) = 2#64 := rfl
  rw [h3] at hstrGe hstrCap hm12f; rw [hutf] at hm12f
  have hstrGe' : 35 ≤ strCap := hstrGe
  have hstrCap' : strCap = allocCap 35 := hstrCap
  have hbud6 : SfHeapBudget1 regs6 (live5d.insert strP0 strCap) 55 :=
    sfHeapBudget1_alloc_small hbud5 hg6 (hstrCap' ▸ sf_allocCap_le_2048 (by decide))
  rw [sf_liveObjs_add1 (by omega), hlo0] at hm12f
  rw [ite_eq_right hstrNe]
  have hstrReg3 : (region (strP0 + 32#64) 3 ⋆
      (bytes (filePtr + 30#64) [0x50, 0x30] ⋆
       sfCursorMem st filePtr 71#64 30#64 0#32 0#32 ⋆
       bytes filePtr (sfStreamDefP0.take 30) ⋆
       bytes (filePtr + 32#64) (sfStreamDefP0.drop 32) ⋆
       MultiHeapInv rt regs6 (live5d.insert strP0 strCap) ⋆
       lkRtMetaMem rt { rm with liveObjs := 1 } ⋆
       LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
       cell64 (strP0 + 8#64) 3#64 ⋆ cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
       region (strP0 + 35#64) (strCap - 35) ⋆
       cell64 names 1#64 ⋆ cell64 (names + 8#64) 0#64 ⋆ R)) m12f := by
    have hsp0 := sf_bytes_slice_of_bytes (bs := sfStreamDefP0) (pos := 30) (n := 2)
      (by decide) (by decide) (m := m12f) (by framecalc using hm12f)
    rw [hP0Eq] at hsp0
    have h34 : strP0 + 32#64 + 3#64 - 1#64 = strP0 + 34#64 := by
      rw [BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have h35 : strP0 + 32#64 + 3#64 = strP0 + 35#64 := by rw [BitVec.add_assoc]; rfl
    have hsp0' : (cell (t := i8) (strP0 + 34#64) 0#8 ⋆
        (region (strP0 + 32#64) 2 ⋆ bytes (filePtr + 30#64) [0x50, 0x30] ⋆
         sfCursorMem st filePtr 71#64 30#64 0#32 0#32 ⋆
         bytes filePtr (sfStreamDefP0.take 30) ⋆
         bytes (filePtr + 32#64) (sfStreamDefP0.drop 32) ⋆
         MultiHeapInv rt regs6 (live5d.insert strP0 strCap) ⋆
         lkRtMetaMem rt { rm with liveObjs := 1 } ⋆
         LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
         cell64 (strP0 + 8#64) 3#64 ⋆ cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
         region (strP0 + 35#64) (strCap - 35) ⋆
         cell64 names 1#64 ⋆ cell64 (names + 8#64) 0#64 ⋆ R)) m12f := by
      rw [h34, h35] at hsp0
      change (cell (t := i8) (strP0 + 34#64) 0#8 ⋆ _) m12f
      framecalc using hsp0
    have hc1 := sep_mono (P := cell (t := i8) (strP0 + 34#64) 0#8) (P' := region (strP0 + 34#64) 1)
      (fun mx h => bytes_to_region (by
        change cell (t := i8) (strP0 + 34#64) (0 : UInt8).toBitVec mx at h
        rw [← sf_bytes_singleton_eq_cell (a := strP0 + 34#64) (u := 0)] at h; exact h)) hsp0'
    have hmg := sf_region_merge (a := strP0 + 32#64) (n₁ := 2) (n₂ := 1) (by decide) (m := m12f)
      (by rw [BitVec.add_assoc]; framecalc using hc1)
    framecalc using hmg
  refine ⟨_, by framecalc using hstrReg3, fun m12g hm12g => ?_⟩
  have hBytesBack : (bytes filePtr sfStreamDefP0 ⋆
      (sfCursorMem st filePtr 71#64 32#64 0#32 0#32 ⋆
       bytes (strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆
       MultiHeapInv rt regs6 (live5d.insert strP0 strCap) ⋆
       lkRtMetaMem rt { rm with liveObjs := 1 } ⋆
       LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
       cell64 (strP0 + 8#64) 3#64 ⋆ cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
       region (strP0 + 35#64) (strCap - 35) ⋆
       cell64 names 1#64 ⋆ cell64 (names + 8#64) 0#64 ⋆ R)) m12g := by
    rw [sf_bytes_split_at filePtr sfStreamDefP0 30 (by decide) (by decide)]
    have h2 := sf_bytes_split_at (filePtr + 30#64) (sfStreamDefP0.drop 30) 2 (by decide) (by decide)
    rw [hP0Eq, List.drop_drop, BitVec.add_assoc] at h2
    rw [h2]; framecalc using hm12g
  refine ⟨hstrNe, 1#64, _,
    by
      rw [show (0#32 : BitVec 32).setWidth 64 * 8#64 = 0#64 from rfl,
        BitVec.add_zero]; framecalc using hBytesBack, ?_⟩
  -- `lk_inc(1#64)` + `lk_name_mk_str(rt, 1#64, strP0)`
  dsimp only [sfCps, lkIncSpec]; rw [ite_eq_left (Or.inr (by decide))]
  refine ⟨⟨_, by unfold sfCursorMem at hBytesBack; framecalc using hBytesBack⟩, ?_⟩
  have hP0b : (bytes (strP0 + 32#64) [0x50, 0x30] ⋆
      (bytes (strP0 + 34#64) [0] ⋆ cell64 (strP0 + 8#64) 3#64 ⋆
       bytes filePtr sfStreamDefP0 ⋆ sfCursorMem st filePtr 71#64 32#64 0#32 0#32 ⋆
       MultiHeapInv rt regs6 (live5d.insert strP0 strCap) ⋆
       lkRtMetaMem rt { rm with liveObjs := 1 } ⋆ LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
       cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
       region (strP0 + 35#64) (strCap - 35) ⋆ cell64 names 1#64 ⋆ cell64 (names + 8#64) 0#64 ⋆
         R)) m12g := by
    have hsp := sf_bytes_split_at (strP0 + 32#64) ([0x50, 0x30] ++ [0]) 2 (by decide) (by decide)
    simp only [BitVec.add_assoc] at hsp
    have hbb := hBytesBack; rw [hsp] at hbb; framecalc using hbb
  refine ⟨1723#64, [0x50, 0x30], emp, _, rfl, by decide, by framecalc using hP0b, ?_⟩
  dsimp only [sfCps, lkAllocCtorRegionSpec]; rw [ite_eq_right (by decide)]
  refine ⟨regs6, live5d.insert strP0 strCap, { rm with liveObjs := 1 },
    bytes filePtr sfStreamDefP0 ⋆ sfCursorMem st filePtr 71#64 32#64 0#32 0#32 ⋆
    bytes (strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
    cell64 (strP0 + 8#64) 3#64 ⋆ cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
    region (strP0 + 35#64) (strCap - 35) ⋆ cell64 names 1#64 ⋆ cell64 (names + 8#64) 0#64 ⋆ R,
    by framecalc using hBytesBack, fun nm m12h hnm => ?_⟩
  rcases hnm with ⟨rfl, hoom, _⟩ |
    ⟨regs7, nmCap, hg7, hnmNe, _, hnsNm, hnmGe, hnmCap, _, _, _, hnoneNm, hm12h⟩
  · exact absurd hoom (sfHeapBudget1_not_multiMayOom (m :=
      m12g) (by framecalc using hBytesBack) hbud6 (by decide))
  have hnmGe' : 32 ≤ nmCap := hnmGe
  have hnmCap' : nmCap = allocCap 32 := hnmCap
  have hbud7 : SfHeapBudget1 regs7 ((live5d.insert strP0 strCap).insert nm nmCap) 54 :=
    sfHeapBudget1_alloc_small hbud6 hg7 (hnmCap' ▸ sf_allocCap_le_2048 (by decide))
  rw [sf_liveObjs_add1 (by dsimp only; omega)] at hm12h
  rw [ite_eq_right hnmNe]
  have hnmSp := sf_region_split (a := nm + 24#64) (n₁ := 8) (n₂ := nmCap - 32)
    (by have := sf_allocCap_le_2048 (n := 32) (by decide); omega) (m := m12h)
    (by rw [show 8 + (nmCap - 32) = nmCap - 24 by omega]; framecalc using hm12h)
  obtain ⟨f2, hf2Len,
    hf2⟩ := sf_region_split_u64s (base := nm + 24#64) (n := 1) (by decide) (m := m12h)
    (by framecalc using hnmSp)
  rcases f2 with _ | ⟨v2, _ | _⟩ <;> try (simp at hf2Len)
  rw [show List.replicate (2#32).toNat (1#64 : BitVec 64) = [1#64, 1#64] from rfl] at hf2
  refine ⟨1#64, 1#64, v2,
    LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆ region (nm + 32#64) (nmCap - 32) ⋆
    MultiHeapInv rt regs7 ((live5d.insert strP0 strCap).insert nm nmCap) ⋆
    lkRtMetaMem rt { rm with liveObjs := 2 } ⋆
    bytes filePtr sfStreamDefP0 ⋆ sfCursorMem st filePtr 71#64 32#64 0#32 0#32 ⋆
    bytes (strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
    cell64 (strP0 + 8#64) 3#64 ⋆ cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
    region (strP0 + 35#64) (strCap - 35) ⋆ cell64 names 1#64 ⋆ cell64 (names + 8#64) 0#64 ⋆ R,
    by simp only [array64, BitVec.add_assoc] at hf2 ⊢; framecalc using hf2, fun m12i hm12i => ?_⟩
  refine ⟨hnmNe,
    sfCursorMem st filePtr 71#64 32#64 0#32 0#32 ⋆
    MultiHeapInv rt regs7 ((live5d.insert strP0 strCap).insert nm nmCap) ⋆
    lkRtMetaMem rt { rm with liveObjs := 2 } ⋆ cell64 names 1#64 ⋆
    LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
    cell64 (strP0 + 8#64) 3#64 ⋆ cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
    bytes (strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ region (strP0 + 35#64) (strCap - 35) ⋆
    LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
    cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) strP0 ⋆
    cell64 (nm + 24#64) sfNameP0Hash ⋆ region (nm + 32#64) (nmCap - 32) ⋆
    bytes filePtr sfStreamDefP0 ⋆ R,
    by unfold sfNameP0Hash; framecalc using hm12i, fun m13 hm13 => ?_⟩
  exact hK strP0 nm strCap nmCap regs7 m13 (sf_geom_trans hg6 hg7)
    hstrNe hnsStr hstrGe' hstrCap' hnoneStr hnmNe hnsNm hnmGe' hnmCap' hnoneNm hbud7
    (by simp only [array64]; framecalc using hm13)

/-- Sub-helper 2: decode `levels` (`[1#64, lv1]`) + `exprs` (`[s0, s1]`) from pos `32..48`. -/
private theorem sf_decode_defP0_lv_ex {rt st filePtr names levels exprs : BitVec 64}
    {regs7 : List RegionEntry} {live7 : AllocMap} {rm : LkRtMeta} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hlo2 : rm.liveObjs = 2) (hbud7 : SfHeapBudget1 regs7 live7 54)
    (hm : (sfCursorMem st filePtr 71#64 32#64 0#32 0#32 ⋆
           lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
           MultiHeapInv rt regs7 live7 ⋆ lkRtMetaMem rt rm ⋆
           array64 levels [0#64, 0#64] ⋆ array64 exprs [0#64, 0#64] ⋆
           bytes filePtr sfStreamDefP0 ⋆ R) m)
    (hK : ∀ (lv1 s0 s1 : BitVec 64) (lv1Cap s0Cap s1Cap : Nat) (regs10 : List RegionEntry) (m' :
      Mem 64),
      SameRegionsGeom regs7 regs10 →
      lv1 ≠ 0#64 → isTaggedScalar lv1 = false → 24 ≤ lv1Cap → lv1Cap = allocCap 24 →
        live7 lv1 = none →
      s0 ≠ 0#64 → isTaggedScalar s0 = false → 24 ≤ s0Cap → s0Cap = allocCap 24 →
        (live7.insert lv1 lv1Cap) s0 = none →
      s1 ≠ 0#64 → isTaggedScalar s1 = false → 24 ≤ s1Cap → s1Cap = allocCap 24 →
        ((live7.insert lv1 lv1Cap).insert s0 s0Cap) s1 = none →
      SfHeapBudget1 regs10 (((live7.insert lv1 lv1Cap).insert s0 s0Cap).insert s1 s1Cap) 51 →
      (sfCursorMem st filePtr 71#64 48#64 0#32 0#32 ⋆
       lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
       MultiHeapInv rt regs10 (((live7.insert lv1 lv1Cap).insert s0 s0Cap).insert s1 s1Cap) ⋆
       lkRtMetaMem rt { rm with liveObjs := 5 } ⋆
       array64 levels [1#64, lv1] ⋆ array64 exprs [s0, s1] ⋆
       LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
       cell64 (lv1 + 8#64) 1#64 ⋆ cell64 (lv1 + 16#64) sfLv1Data ⋆
         region (lv1 + 24#64) (lv1Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
       cell64 (s0 + 8#64) 1#64 ⋆ cell64 (s0 + 16#64) sfSort0Data ⋆
         region (s0 + 24#64) (s0Cap - 24) ⋆
       LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆
       cell64 (s1 + 8#64) lv1 ⋆ cell64 (s1 + 16#64) sfSort1Data ⋆ region (s1 + 24#64) (s1Cap - 24) ⋆
       bytes filePtr sfStreamDefP0 ⋆ R) m' →
      Q (1#32, ()) m') :
    sfCps sfDecLevelsInvSpec (rt, st, st + 32#64, ()) (fun (ok2, ()) m14 =>
      ok2 ≠ 0#32 ∧ sfCps sfDecExprsSortInvSpec (rt, st, st + 32#64, ()) Q m14) m := by
  have hlen71 : sfStreamDefP0.length = 71 := sfStreamDefP0_len
  refine ⟨levels, 2#64, [0#64, 0#64], rfl, by decide, ?_⟩
  -- Level[0]: tag 0 at pos 32 -> levels[0] = 1#64
  refine ⟨⟨_,
    by unfold lkSfDecTablesMem at hm; simp only [BitVec.add_assoc] at hm ⊢; framecalc using hm⟩,
    sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 32) (v := 0#32) (by decide) (by decide) rfl
      (m := m) (by rw [hlen71]; framecalc using hm) fun m13a hm13a => ?_⟩
  refine ⟨⟨_, by unfold sfCursorMem at hm13a; framecalc using hm13a⟩, ?_⟩
  rw [ite_eq_left rfl]
  refine ⟨sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 33#64 0#32 0#32 ⋆
      bytes filePtr sfStreamDefP0 ⋆ cell64 (st + 32#64) names ⋆ cell64 (st + 40#64) 2#64 ⋆
      cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 64#64) exprs ⋆ cell64 (st + 72#64) 2#64 ⋆
      MultiHeapInv rt regs7 live7 ⋆ lkRtMetaMem rt rm ⋆ cell64 (levels + 8#64) 0#64 ⋆
      array64 exprs [0#64, 0#64] ⋆ R,
    by
      unfold lkSfDecTablesMem at hm13a; simp only [array64,
        BitVec.add_assoc] at hm13a ⊢; framecalc using hm13a,
    fun m13b hm13b => ?_⟩
  -- Level[1]: tag 1 at pos 33, u=0 at pos 34..38 -> lk_level_mk_succ(rt, 1#64) = lv1
  refine ⟨⟨_, by simp only [BitVec.add_assoc]; framecalc using hm13b⟩,
    sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 33) (v := 1#32) (by decide) (by decide) rfl
      (m := m13b) (by framecalc using hm13b) fun m13c hm13c => ?_⟩
  refine ⟨⟨_, by unfold sfCursorMem at hm13c; framecalc using hm13c⟩, ?_⟩
  rw [ite_eq_right (by decide)]; refine ⟨rfl, ?_⟩
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 34) (v := 0#32) (by decide) (by decide) rfl
    (m := m13c) (by framecalc using hm13c) fun m13d hm13d => ?_
  refine ⟨⟨_,
    by unfold sfCursorMem at hm13d; simp only [BitVec.add_assoc] at hm13d ⊢; framecalc using hm13d⟩,
    by decide, 1#64, _,
    by
      rw [show (0#32 : BitVec 32).setWidth 64 * 8#64 = 0#64 from rfl,
        BitVec.add_zero]; framecalc using hm13d, ?_⟩
  dsimp only [sfCps, lkIncSpec]; rw [ite_eq_left (Or.inr (by decide))]
  refine ⟨⟨_, by simp only [BitVec.add_assoc]
                 rw [show (0#32 : BitVec 32).setWidth 64 * 8#64 = 0#64 from rfl, BitVec.add_zero]
                 framecalc using hm13d⟩, ?_⟩
  refine ⟨2221#64, by dsimp [lkLevelDataAt]; rw [ite_eq_left (by decide)], ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨regs7, live7, rm,
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 38#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ cell64 (st + 32#64) names ⋆ cell64 (st + 40#64) 2#64 ⋆
    cell64 (st + 48#64) levels ⋆ cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 64#64) exprs ⋆
    cell64 (st + 72#64) 2#64 ⋆ cell64 levels 1#64 ⋆ cell64 (levels + 8#64) 0#64 ⋆
    array64 exprs [0#64, 0#64] ⋆ R,
    by framecalc using hm13d,
    fun m1 hoom hm1 =>
      absurd hoom (sfHeapBudget1_not_multiMayOom (by
        rw [Std.ExtHashMap.sep_assoc] at hm1; exact
          hm1) hbud7 (by decide)),
    fun lv1 m13e ⟨regs8, lv1Cap, hg8, hlv1Ne, _, hnsLv1, hlv1Ge, hlv1Cap, hnoneLv1, hm13e⟩ => ?_⟩
  have hbud8 := sfHeapBudget1_alloc_small (p :=
    lv1) hbud7 hg8 (hlv1Cap ▸ sf_allocCap_le_2048 (by decide))
  rw [sf_liveObjs_add1 (by omega), hlo2] at hm13e
  refine ⟨hlv1Ne,
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 38#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ cell64 (st + 32#64) names ⋆ cell64 (st + 40#64) 2#64 ⋆
    cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 64#64) exprs ⋆ cell64 (st + 72#64) 2#64 ⋆
    MultiHeapInv rt regs8 (live7.insert lv1 lv1Cap) ⋆ lkRtMetaMem rt { rm with liveObjs := 3 } ⋆
    cell64 levels 1#64 ⋆ array64 exprs [0#64, 0#64] ⋆
    LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆ cell64 (lv1 + 8#64) 1#64 ⋆
    cell64 (lv1 + 16#64) sfLv1Data ⋆ region (lv1 + 24#64) (lv1Cap - 24) ⋆ R,
    by unfold sfLv1Data; simp only [BitVec.add_assoc]; framecalc using hm13e, fun m14 hm14 => ?_⟩
  -- Exprs (pos 38..48)
  refine ⟨⟨_, by simp only [BitVec.add_assoc]; framecalc using hm14⟩, by decide, exprs, 2#64,
    [0#64, 0#64],
    rfl, by decide, ?_⟩
  -- Expr[0]: tag 3 at pos 38, li=0 at pos 39..43 -> s0
  refine ⟨⟨_, by simp only [BitVec.add_assoc]; framecalc using hm14⟩, ?_⟩
  dsimp only [lkSfDecExprOneSortSpec]
  refine sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 38) (v := 3#32) (by decide) (by decide) rfl
    (m := m14) (by framecalc using hm14) fun m14a hm14a => ?_
  refine ⟨rfl, ⟨_, by unfold sfCursorMem at hm14a; framecalc using hm14a⟩, ?_⟩
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 39) (v := 0#32) (by decide) (by decide) rfl
    (m := m14a) (by framecalc using hm14a) fun m14b hm14b => ?_
  refine ⟨levels, 2#64, 1#64, _,
    by unfold sfCursorMem at hm14b; simp only [BitVec.add_assoc] at hm14b ⊢
       rw [show (0#32 : BitVec 32).setWidth 64 * 8#64 = 0#64 from rfl,
         BitVec.add_zero]; framecalc using hm14b,
    by decide, ?_⟩
  dsimp only [sfCps, lkIncSpec]; rw [ite_eq_left (Or.inr (by decide))]
  refine ⟨⟨_, by simp only [BitVec.add_assoc]
                 rw [show (0#32 : BitVec 32).setWidth 64 * 8#64 = 0#64 from rfl, BitVec.add_zero]
                 framecalc using hm14b⟩, ?_⟩
  refine ⟨2221#64, regs8, live7.insert lv1 lv1Cap, { rm with liveObjs := 3 },
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 43#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ cell64 (st + 32#64) names ⋆ cell64 (st + 40#64) 2#64 ⋆
    cell64 (st + 48#64) levels ⋆ cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 64#64) exprs ⋆
    cell64 (st + 72#64) 2#64 ⋆ cell64 levels 1#64 ⋆ cell64 (levels + 8#64) lv1 ⋆
    array64 exprs [0#64, 0#64] ⋆ LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
    cell64 (lv1 + 8#64) 1#64 ⋆ cell64 (lv1 + 16#64) sfLv1Data ⋆
      region (lv1 + 24#64) (lv1Cap - 24) ⋆ R,
    by dsimp [lkLevelDataAt]; rw [ite_eq_left (by decide)], by framecalc using hm14b,
    fun m1 hoom hm1 =>
      absurd hoom (sfHeapBudget1_not_multiMayOom (by
        rw [Std.ExtHashMap.sep_assoc] at hm1; exact
          hm1) hbud8 (by decide)),
    fun s0 m14c ⟨regs9, s0Cap, hg9, hs0Ne, _, hnsS0, hs0Ge, hs0Cap, hnoneS0, hm14c⟩ => ?_⟩
  have hbud9 := sfHeapBudget1_alloc_small (p :=
    s0) hbud8 hg9 (hs0Cap ▸ sf_allocCap_le_2048 (by decide))
  rw [sf_liveObjs_add1 (by dsimp only; omega)] at hm14c
  refine ⟨hs0Ne, ?_⟩; rw [ite_eq_right hs0Ne]
  refine ⟨
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 43#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ cell64 (st + 32#64) names ⋆ cell64 (st + 40#64) 2#64 ⋆
    cell64 (st + 48#64) levels ⋆ cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 72#64) 2#64 ⋆
    MultiHeapInv rt regs9 ((live7.insert lv1 lv1Cap).insert s0 s0Cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := 4 } ⋆
    cell64 levels 1#64 ⋆ cell64 (levels + 8#64) lv1 ⋆ cell64 (exprs + 8#64) 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆ cell64 (lv1 + 8#64) 1#64 ⋆
    cell64 (lv1 + 16#64) sfLv1Data ⋆ region (lv1 + 24#64) (lv1Cap - 24) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆ cell64 (s0 + 8#64) 1#64 ⋆
    cell64 (s0 + 16#64) sfSort0Data ⋆ region (s0 + 24#64) (s0Cap - 24) ⋆ R,
    by unfold sfSort0Data; simp only [array64, BitVec.add_assoc] at hm14c ⊢; framecalc using hm14c,
    fun m14d hm14d => ?_⟩
  -- Expr[1]: tag 3 at pos 43, li=1 at pos 44..48 -> s1 (inc lv1: 1→2)
  refine ⟨⟨_, by simp only [BitVec.add_assoc]; framecalc using hm14d⟩, ?_⟩
  dsimp only [lkSfDecExprOneSortSpec]
  refine sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 43) (v := 3#32) (by decide) (by decide) rfl
    (m := m14d) (by framecalc using hm14d) fun m14e hm14e => ?_
  refine ⟨rfl, ⟨_, by unfold sfCursorMem at hm14e; framecalc using hm14e⟩, ?_⟩
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 44) (v := 1#32) (by decide) (by decide) rfl
    (m := m14e) (by framecalc using hm14e) fun m14f hm14f => ?_
  refine ⟨levels, 2#64, lv1, _,
    by unfold sfCursorMem at hm14f; simp only [BitVec.add_assoc] at hm14f ⊢; framecalc using hm14f,
    by decide, ?_⟩
  dsimp only [sfCps, lkIncSpec]; rw [ite_eq_right (by simp [hlv1Ne, hnsLv1])]
  refine ⟨lkMkCtorHdr 1 1 8,
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 48#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ cell64 (st + 32#64) names ⋆ cell64 (st + 40#64) 2#64 ⋆
    cell64 (st + 48#64) levels ⋆ cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 64#64) exprs ⋆
    cell64 (st + 72#64) 2#64 ⋆ MultiHeapInv rt regs9 ((live7.insert lv1 lv1Cap).insert s0 s0Cap) ⋆
    lkRtMetaMem rt { rm with liveObjs := 4 } ⋆ cell64 levels 1#64 ⋆ cell64 (levels + 8#64) lv1 ⋆
    cell64 exprs s0 ⋆ cell64 (exprs + 8#64) 0#64 ⋆
    cell64 (lv1 + 8#64) 1#64 ⋆ cell64 (lv1 + 16#64) sfLv1Data ⋆ region (lv1 + 24#64) (lv1Cap - 24) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆ cell64 (s0 + 8#64) 1#64 ⋆
    cell64 (s0 + 16#64) sfSort0Data ⋆ region (s0 + 24#64) (s0Cap - 24) ⋆ R,
    by framecalc using hm14f, fun m14g hm14g => ?_⟩
  refine ⟨⟨_, by simp only [BitVec.add_assoc]; framecalc using hm14g⟩, ?_⟩
  have hlv1At : lkLevelDataAt lv1 sfLv1Data m14g := by
    dsimp [lkLevelDataAt]; rw [ite_eq_right (by simp [hnsLv1])]
    exact ⟨lkIncRcN (lkMkCtorHdr 1 1 8) 1, _, by
      rw [show (lkIncRcN (lkMkCtorHdr 1 1 8) 1).other.setWidth 64 <<< 3 = 8#64 by decide,
        BitVec.add_assoc]
      framecalc using hm14g⟩
  refine ⟨sfLv1Data, regs9, (live7.insert lv1 lv1Cap).insert s0 s0Cap, { rm with liveObjs := 4 },
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 48#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ cell64 (st + 32#64) names ⋆ cell64 (st + 40#64) 2#64 ⋆
    cell64 (st + 48#64) levels ⋆ cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 64#64) exprs ⋆
    cell64 (st + 72#64) 2#64 ⋆ cell64 levels 1#64 ⋆ cell64 (levels + 8#64) lv1 ⋆
    cell64 exprs s0 ⋆ cell64 (exprs + 8#64) 0#64 ⋆
    LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
    cell64 (lv1 + 8#64) 1#64 ⋆ cell64 (lv1 + 16#64) sfLv1Data ⋆ region (lv1 + 24#64) (lv1Cap - 24) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆ cell64 (s0 + 8#64) 1#64 ⋆
    cell64 (s0 + 16#64) sfSort0Data ⋆ region (s0 + 24#64) (s0Cap - 24) ⋆ R,
    hlv1At, by framecalc using hm14g,
    fun m1 hoom hm1 =>
      absurd hoom (sfHeapBudget1_not_multiMayOom (by
        rw [Std.ExtHashMap.sep_assoc] at hm1; exact
          hm1) hbud9 (by decide)),
    fun s1 m14h ⟨regs10, s1Cap, hg10, hs1Ne, _, hnsS1, hs1Ge, hs1Cap, hnoneS1, hm14h⟩ => ?_⟩
  have hbud10 := sfHeapBudget1_alloc_small (p :=
    s1) hbud9 hg10 (hs1Cap ▸ sf_allocCap_le_2048 (by decide))
  rw [sf_liveObjs_add1 (by dsimp only; omega)] at hm14h
  refine ⟨hs1Ne, ?_⟩; rw [ite_eq_right hs1Ne]
  refine ⟨
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 48#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ cell64 (st + 32#64) names ⋆ cell64 (st + 40#64) 2#64 ⋆
    cell64 (st + 48#64) levels ⋆ cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 72#64) 2#64 ⋆
    MultiHeapInv rt regs10 (((live7.insert lv1 lv1Cap).insert s0 s0Cap).insert s1 s1Cap) ⋆
    lkRtMetaMem rt { rm with liveObjs := 5 } ⋆ cell64 levels 1#64 ⋆ cell64 (levels + 8#64) lv1 ⋆
    cell64 exprs s0 ⋆ LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
    cell64 (lv1 + 8#64) 1#64 ⋆ cell64 (lv1 + 16#64) sfLv1Data ⋆ region (lv1 + 24#64) (lv1Cap - 24) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆ cell64 (s0 + 8#64) 1#64 ⋆
    cell64 (s0 + 16#64) sfSort0Data ⋆ region (s0 + 24#64) (s0Cap - 24) ⋆
    LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ cell64 (s1 + 8#64) lv1 ⋆
    cell64 (s1 + 16#64) sfSort1Data ⋆ region (s1 + 24#64) (s1Cap - 24) ⋆ R,
    by unfold sfSort1Data; simp only [BitVec.add_assoc]; framecalc using hm14h, fun m15 hm15 => ?_⟩
  rw [hlen71] at hm15
  refine ⟨⟨_, by simp only [BitVec.add_assoc]; framecalc using hm15⟩,
    hK lv1 s0 s1 lv1Cap s0Cap s1Cap regs10 m15 (sf_geom_trans hg8 (sf_geom_trans hg9 hg10))
      hlv1Ne hnsLv1 hlv1Ge hlv1Cap hnoneLv1 hs0Ne hnsS0 hs0Ge hs0Cap hnoneS0 hs1Ne hnsS1 hs1Ge
        hs1Cap hnoneS1 hbud10
      (by unfold lkSfDecTablesMem; simp only [array64, BitVec.add_assoc]; framecalc using hm15)⟩

/-- Sub-helper 3: decode `Decl[0]` (`cval, dv, decl`) from pos `48..71` of `sfStreamDefP0`. -/
private theorem sf_decode_defP0_decl {rt st filePtr names levels exprs decls nm s0 s1 : BitVec 64}
    {regs10 : List RegionEntry} {live10 : AllocMap} {rm : LkRtMeta} {R : Mem 64 → Prop}
    {m : Mem 64} {K : Mem 64 → Prop}
    (hnmNe : nm ≠ 0#64) (hnsNm : isTaggedScalar nm = false)
    (hs0Ne : s0 ≠ 0#64) (hnsS0 : isTaggedScalar s0 = false)
    (hs1Ne : s1 ≠ 0#64) (hnsS1 : isTaggedScalar s1 = false)
    (hlo5 : rm.liveObjs = 5) (hbud10 : SfHeapBudget1 regs10 live10 51)
    (hm : (sfCursorMem st filePtr 71#64 48#64 0#32 0#32 ⋆
           lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
           MultiHeapInv rt regs10 live10 ⋆ lkRtMetaMem rt rm ⋆
           array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
           LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
           LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
           LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆
           bytes filePtr sfStreamDefP0 ⋆ R) m)
    (hK : ∀ (cval dv decl : BitVec 64) (cvalCap dvCap declCap : Nat) (regs13 : List RegionEntry)
      (m' : Mem 64),
      SameRegionsGeom regs10 regs13 →
      cval ≠ 0#64 → isTaggedScalar cval = false → 32 ≤ cvalCap → cvalCap = allocCap 32 →
        live10 cval = none →
      dv ≠ 0#64 → isTaggedScalar dv = false → 48 ≤ dvCap → dvCap = allocCap 48 →
        (live10.insert cval cvalCap) dv = none →
      decl ≠ 0#64 → isTaggedScalar decl = false → 16 ≤ declCap → declCap = allocCap 16 →
        ((live10.insert cval cvalCap).insert dv dvCap) decl = none →
      SfHeapBudget1 regs13 (((live10.insert cval cvalCap).insert dv dvCap).insert decl declCap) 48 →
      (sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
       lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
       MultiHeapInv rt regs13 (((live10.insert cval cvalCap).insert dv dvCap).insert decl declCap) ⋆
       lkRtMetaMem rt { rm with liveObjs := 8 } ⋆
       array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ cell64 decls decl ⋆
       LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
       LeanObjHdr.bytesRep.atPtr s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
       LeanObjHdr.bytesRep.atPtr cval (lkMkCtorHdr 0 3 0) ⋆
       cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆ cell64 (cval + 24#64) s1 ⋆
       region (cval + 32#64) (cvalCap - 32) ⋆
       LeanObjHdr.bytesRep.atPtr dv (lkMkCtorHdr 0 4 1) ⋆
       cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) s0 ⋆ cell64 (dv + 24#64) 1#64 ⋆
       cell64 (dv + 32#64) 1#64 ⋆ cell (t := i8) (dv + 40#64) 1#8 ⋆
         region (dv + 41#64) (dvCap - 41) ⋆
       LeanObjHdr.bytesRep.atPtr decl (lkMkCtorHdr 1 1 0) ⋆
       cell64 (decl + 8#64) dv ⋆ region (decl + 16#64) (declCap - 16) ⋆
       bytes filePtr sfStreamDefP0 ⋆ R) m' →
      K m') :
    lkSfDecDeclsLoopSpec sfDecDeclOneDefnSpec rt st (st + 32#64) decls 0 [0#64] m K := by
  have hlen71 : sfStreamDefP0.length = 71 := sfStreamDefP0_len
  dsimp only [lkSfDecDeclsLoopSpec, sfCps, sfDecDeclOneDefnSpec, lkSfDecDeclOneDefnSpec]
  refine sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 48) (v := 1#32) (by decide) (by decide) rfl
    (m := m) (by rw [hlen71]; framecalc using hm) fun m15a hm15a => ?_
  refine ⟨rfl, ⟨_, by unfold sfCursorMem at hm15a; framecalc using hm15a⟩, ?_⟩
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 49) (v := 1#32) (by decide) (by decide) rfl
    (m := m15a) (by framecalc using hm15a) fun m15b hm15b => ?_
  refine ⟨names, 2#64, _,
    by
      unfold sfCursorMem lkSfDecTablesMem at hm15b
      simp only [BitVec.add_assoc] at hm15b ⊢; framecalc using hm15b,
    by decide, ?_⟩
  dsimp only [sfCps, sfDecIdxListEmptySpec]
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 53) (v := 0#32) (by decide) (by decide) rfl
    (m := m15b) (by framecalc using hm15b) fun m15c hm15c => ?_
  refine ⟨rfl, filePtr, 71#64, 57#64, 0#32,
    bytes filePtr sfStreamDefP0 ⋆ lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
    MultiHeapInv rt regs10 live10 ⋆ lkRtMetaMem rt rm ⋆
    array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
    LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
    LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ R,
    by rw [hlen71] at hm15c; framecalc using hm15c, fun m15c' hm15c' => ⟨by decide, ?_⟩⟩
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 57) (v := 1#32) (by decide) (by decide) rfl
    (m := m15c') (by rw [hlen71]; framecalc using hm15c') fun m15d hm15d => ?_
  refine ⟨exprs, 2#64, nm, s1, _,
    by
      unfold sfCursorMem lkSfDecTablesMem at hm15d; simp only [array64,
        BitVec.add_assoc] at hm15d ⊢; framecalc using hm15d,
    by decide, ?_⟩
  dsimp only [sfCps, lkIncSpec]; rw [ite_eq_right (by simp [hnmNe, hnsNm])]
  refine ⟨lkMkCtorHdr 1 2 8,
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 61#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
    MultiHeapInv rt regs10 live10 ⋆ lkRtMetaMem rt rm ⋆
    array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
    LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ R,
    by framecalc using hm15d, fun m15e hm15e => ?_⟩
  refine ⟨⟨_, by
    unfold lkSfDecTablesMem at hm15e; simp only [array64,
      BitVec.add_assoc] at hm15e ⊢; framecalc using hm15e⟩, ?_⟩
  rw [ite_eq_right (by simp [hs1Ne, hnsS1])]
  refine ⟨lkMkCtorHdr 3 1 8,
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 61#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
    MultiHeapInv rt regs10 live10 ⋆ lkRtMetaMem rt rm ⋆
    array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
    LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆ R,
    by framecalc using hm15e, fun m15f hm15f => ?_⟩
  refine ⟨⟨_, by
    unfold lkSfDecTablesMem at hm15f; simp only [array64,
      BitVec.add_assoc] at hm15f ⊢; framecalc using hm15f⟩, ?_⟩
  refine ⟨regs10, live10, rm,
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 61#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
    array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
    LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
    LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆ R,
    by framecalc using hm15f,
    fun m1 hoom hm1 =>
      absurd hoom (sfHeapBudget1_not_multiMayOom (by
        rw [Std.ExtHashMap.sep_assoc] at hm1; exact
          hm1) hbud10 (by simp only [List.length_cons, List.length_nil]; decide)),
    fun cval m15g ⟨regs11, cvalCap, hg11, hcvNe, _, hnsCv, hcvGe, hcvCap, hnoneCv, hm15g⟩ => ?_⟩
  have hbud11 := sfHeapBudget1_alloc_small (p :=
    cval) hbud10 hg11 (hcvCap ▸ sf_allocCap_le_2048 (by
      simp only [List.length_cons,
        List.length_nil]; decide))
  rw [sf_liveObjs_add1 (by omega), hlo5] at hm15g
  refine ⟨hcvNe, hcvNe, ?_⟩
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 61) (v := 0#32) (by decide) (by decide) rfl
    (m := m15g) (by framecalc using hm15g) fun m15h hm15h => ?_
  refine ⟨2#64, _,
    by
      unfold sfCursorMem lkSfDecTablesMem at hm15h
      simp only [BitVec.add_assoc] at hm15h ⊢; framecalc using hm15h,
    by decide, ?_⟩
  refine sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 65) (v := 0#32) (by decide) (by decide) rfl
    (m := m15h) (by framecalc using hm15h) fun m15i hm15i => ?_
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 66) (v := 0#32) (by decide) (by decide) rfl
    (m := m15i) (by framecalc using hm15i) fun m15j hm15j => ?_
  refine ⟨0#32, _, by unfold sfCursorMem at hm15j; framecalc using hm15j, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_left rfl]; refine ⟨by decide, ?_⟩
  refine sf_cur_u8_lit (bs := sfStreamDefP0) (pos := 70) (v := 1#32) (by decide) (by decide) rfl
    (m := m15j) (by framecalc using hm15j) fun m15k hm15k => ?_
  refine ⟨exprs, s0, _,
    by unfold sfCursorMem lkSfDecTablesMem at hm15k
       rw [show (0#32 : BitVec 32).setWidth 64 * 8#64 = 0#64 from rfl, BitVec.add_zero]
       simp only [array64, BitVec.add_assoc] at hm15k ⊢; framecalc using hm15k, ?_⟩
  dsimp only [sfCps, lkIncSpec]; rw [ite_eq_right (by simp [hs0Ne, hnsS0])]
  refine ⟨lkMkCtorHdr 3 1 8,
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 71#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
    MultiHeapInv rt regs11 (live10.insert cval cvalCap) ⋆ lkRtMetaMem rt { rm with liveObjs := 6 } ⋆
    array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
    LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr cval (lkMkCtorHdr 0 3 0) ⋆ array64 (cval + 8#64) [nm, 1#64, s1] ⋆
    array (t := i8) (cval + 32#64) [] ⋆ region (cval + 32#64) (cvalCap - 32) ⋆ R,
    by framecalc using hm15k, fun m15l hm15l => ?_⟩
  refine ⟨⟨_, by unfold lkSfDecTablesMem at hm15l
                 rw [show (0#32 : BitVec 32).setWidth 64 * 8#64 = 0#64 from rfl, BitVec.add_zero]
                 simp only [array64, BitVec.add_assoc] at hm15l ⊢; framecalc using hm15l⟩, ?_⟩
  refine ⟨regs11, live10.insert cval cvalCap, { rm with liveObjs := 6 },
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 71#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
    array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
    LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr cval (lkMkCtorHdr 0 3 0) ⋆ array64 (cval + 8#64) [nm, 1#64, s1] ⋆
    array (t := i8) (cval + 32#64) [] ⋆ region (cval + 32#64) (cvalCap - 32) ⋆ R,
    by framecalc using hm15l,
    fun m1 hoom hm1 =>
      absurd hoom (sfHeapBudget1_not_multiMayOom (by
        rw [Std.ExtHashMap.sep_assoc] at hm1; exact
          hm1) hbud11 (by simp only [List.length_cons, List.length_nil]; decide)),
    fun dv m15m ⟨regs12, dvCap, hg12, hdvNe, _, hnsDv, hdvGe, hdvCap, hnoneDv, hm15m⟩ => ?_⟩
  have hbud12 := sfHeapBudget1_alloc_small (p :=
    dv) hbud11 hg12 (hdvCap ▸ sf_allocCap_le_2048 (by
      simp only [List.length_cons,
        List.length_nil]; decide))
  rw [sf_liveObjs_add1 (by dsimp only; omega)] at hm15m
  refine ⟨hdvNe, regs12, (live10.insert cval cvalCap).insert dv dvCap, { rm with liveObjs := 7 },
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 71#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
    array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
    LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr cval (lkMkCtorHdr 0 3 0) ⋆ array64 (cval + 8#64) [nm, 1#64, s1] ⋆
    array (t := i8) (cval + 32#64) [] ⋆ region (cval + 32#64) (cvalCap - 32) ⋆
    LeanObjHdr.bytesRep.atPtr dv (lkMkCtorHdr 0 4 1) ⋆ array64 (dv + 8#64) [cval, s0, 1#64, 1#64] ⋆
    array (t := i8) (dv + 40#64) [1#8] ⋆ region (dv + 41#64) (dvCap - 41) ⋆ R,
    by framecalc using hm15m,
    fun m1 hoom hm1 =>
      absurd hoom (sfHeapBudget1_not_multiMayOom (by
        rw [Std.ExtHashMap.sep_assoc] at hm1; exact
          hm1) hbud12 (by simp only [List.length_cons, List.length_nil]; decide)),
    fun decl m15n ⟨regs13, declCap, hg13, hdNe, _, hnsD, hdGe, hdCap, hnoneD, hm15n⟩ => ?_⟩
  have hbud13 := sfHeapBudget1_alloc_small (p :=
    decl) hbud12 hg13 (hdCap ▸ sf_allocCap_le_2048 (by
      simp only [List.length_cons,
        List.length_nil]; decide))
  rw [sf_liveObjs_add1 (by dsimp only; omega)] at hm15n
  refine ⟨hdNe, hdNe,
    sfCursorMem st filePtr (BitVec.ofNat 64 sfStreamDefP0.length) 71#64 0#32 0#32 ⋆
    bytes filePtr sfStreamDefP0 ⋆ lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
    MultiHeapInv rt regs13 (((live10.insert cval cvalCap).insert dv dvCap).insert decl declCap) ⋆
    lkRtMetaMem rt { rm with liveObjs := 8 } ⋆ array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆
    LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
    LeanObjHdr.bytesRep.atPtr cval (lkMkCtorHdr 0 3 0) ⋆ array64 (cval + 8#64) [nm, 1#64, s1] ⋆
    array (t := i8) (cval + 32#64) [] ⋆ region (cval + 32#64) (cvalCap - 32) ⋆
    LeanObjHdr.bytesRep.atPtr dv (lkMkCtorHdr 0 4 1) ⋆ array64 (dv + 8#64) [cval, s0, 1#64, 1#64] ⋆
    array (t := i8) (dv + 40#64) [1#8] ⋆ region (dv + 41#64) (dvCap - 41) ⋆
    LeanObjHdr.bytesRep.atPtr decl (lkMkCtorHdr 1 1 0) ⋆ array64 (decl + 8#64) [dv] ⋆
    array (t := i8) (decl + 16#64) [] ⋆ region (decl + 16#64) (declCap - 16) ⋆ R,
    by simp only [array64] at hm15n ⊢; framecalc using hm15n, fun m16 hm16 => ?_⟩
  rw [hlen71] at hm16
  exact hK cval dv decl cvalCap dvCap declCap regs13 m16 (sf_geom_trans hg11 (sf_geom_trans hg12
    hg13))
    hcvNe hnsCv
      (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcvGe)
      (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcvCap) hnoneCv
    hdvNe hnsDv
      (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hdvGe)
      (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hdvCap) hnoneDv
    hdNe hnsD
      (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hdGe)
      (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hdCap) hnoneD hbud13
    (by simp only [array64, array, BitVec.add_assoc, sep_emp] at hm16 ⊢; framecalc using hm16)

private theorem sf_decode_defP0_postLoop
    {rt filePtr outDecls outN st names levels exprs decls nm lv1 s0 s1 : BitVec 64}
    {stCap nmArrCap lvArrCap exArrCap : Nat} {regs13 : List RegionEntry} {live13 : AllocMap}
    {Fkeep0 : Mem 64 → Prop} {m16 : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hnmANe : names ≠ 0#64) (hlvANe : levels ≠ 0#64)
    (hexANe : exprs ≠ 0#64) (hnmNe : nm ≠ 0#64) (hnsNm : isTaggedScalar nm = false)
    (hlv1Ne : lv1 ≠ 0#64) (hnsLv1 : isTaggedScalar lv1 = false)
    (hs0Ne : s0 ≠ 0#64) (hnsS0 : isTaggedScalar s0 = false)
    (hs1Ne : s1 ≠ 0#64) (hnsS1 : isTaggedScalar s1 = false)
    (hstGe : 80 ≤ stCap) (hfitSt : 80 + (stCap - 80) ≤ 2 ^ 64)
    (hnmACap : nmArrCap = allocCap 16)
    (hlvAGe : 16 ≤ lvArrCap) (hlvACap : lvArrCap = allocCap 16)
    (hexACap : exArrCap = allocCap 16)
    (hEx13 : live13 exprs = some exArrCap)
    (hLv14 : (AllocMap.erase live13 exprs) levels = some lvArrCap)
    (hNm15 : (AllocMap.erase (AllocMap.erase live13 exprs) levels) names = some nmArrCap)
    (hSt16 : (AllocMap.erase (AllocMap.erase (AllocMap.erase live13 exprs) levels) names) st =
      some stCap)
    (hm16b : (sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
      lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
      MultiHeapInv rt regs13 live13 ⋆
      array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
      array64 levels [1#64, lv1] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
      array64 exprs [s0, s1] ⋆ region (exprs + 16#64) (exArrCap - 16) ⋆
      region (st + 80#64) (stCap - 80) ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ Fkeep0) m16)
    (hPost : ∀ regs17 m21, SameRegionsGeom regs13 regs17 →
      (MultiHeapInv rt regs17
        (AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase live13 exprs) levels) names)
          st) ⋆
       LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
       LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
       LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆
       cell64 outDecls decls ⋆ cell64 outN 1#64 ⋆ Fkeep0) m21 →
      Q (0#32, ()) m21) :
    lkSfDecodeFilePostLoopSpec c0MheapFreeSpec (lkSfFreeObjArraySpec lkDecCoreSpec c0MheapFreeSpec)
      rt 71#64 outDecls outN st 2#64 2#64 2#64 1#64 names levels exprs decls m16 Q := by
  let Fkeep : Mem 64 → Prop := cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ Fkeep0
  dsimp only [lkSfDecodeFilePostLoopSpec]
  refine ⟨_, by
    unfold sfCursorMem lkSfDecTablesMem at hm16b
    simp only [BitVec.add_assoc] at hm16b ⊢; framecalc using hm16b, ?_⟩
  dsimp only [sfCps, lkSfFreeObjArraySpec]; rw [ite_eq_right (by simp [hrt, hexANe])]
  refine ⟨[s0, s1], rfl, by decide, ?_⟩
  refine ⟨⟨_, by
    rw [show exprs + BitVec.ofNat 64 (0 * 8) = exprs by simp]
    simp only [array64] at hm16b; framecalc using hm16b⟩, ?_⟩
  rw [ite_eq_right hs0Ne]
  refine show lkDecCoreSpec (rt, s0, ()) m16 _ (fun _ _ _ _ => False) from Or.inr (by
    dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hs0Ne, hnsS0])]
    refine ⟨lkIncRcN (lkMkCtorHdr 3 1 8) 1,
      sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
      lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
      MultiHeapInv rt regs13 live13 ⋆
      array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
      array64 levels [1#64, lv1] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
      array64 exprs [s0, s1] ⋆ region (exprs + 16#64) (exArrCap - 16) ⋆
      region (st + 80#64) (stCap - 80) ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆ Fkeep,
      by decide, by dsimp only [Fkeep]; framecalc using hm16b, fun m16a hm16a => ?_⟩
    rw [show lkDecRc1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) = lkMkCtorHdr 3 1 8 by decide] at hm16a
    refine ⟨⟨_, by
      rw [show exprs + BitVec.ofNat 64 (1 * 8) = exprs + 8#64 by rfl]
      simp only [array64] at hm16a; framecalc using hm16a⟩, ?_⟩
    rw [ite_eq_right hs1Ne]
    refine show lkDecCoreSpec (rt, s1, ()) m16a _ (fun _ _ _ _ => False) from Or.inr (by
      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hs1Ne, hnsS1])]
      refine ⟨lkIncRcN (lkMkCtorHdr 3 1 8) 1,
        sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
        lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
        MultiHeapInv rt regs13 live13 ⋆
        array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
        array64 levels [1#64, lv1] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
        array64 exprs [s0, s1] ⋆ region (exprs + 16#64) (exArrCap - 16) ⋆
        region (st + 80#64) (stCap - 80) ⋆
        LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
        LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
        LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆ Fkeep,
        by decide, by framecalc using hm16a, fun m16b hm16b => ?_⟩
      rw [show lkDecRc1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) = lkMkCtorHdr 3 1 8 by decide] at hm16b
      let Rex : Mem 64 → Prop :=
        sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
        lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
        MultiHeapInv rt regs13 live13 ⋆
        array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
        array64 levels [1#64, lv1] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
        region (st + 80#64) (stCap - 80) ⋆
        LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
        LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
        LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
        LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep
      have hexReg : (region exprs 16 ⋆ (region (exprs + 16#64) (exArrCap - 16) ⋆ Rex)) m16b :=
        sf_array64_to_region (base := exprs) (vs := [s0, s1]) (by simp) (m := m16b)
          (by dsimp only [Rex]; framecalc using hm16b)
      have hexFull : (region exprs exArrCap ⋆ Rex) m16b := by
        have hleEx : exArrCap ≤ 2048 := hexACap ▸ sf_allocCap_le_2048 (by decide)
        have hmg := sf_region_merge (a := exprs) (n₁ := 16) (n₂ := exArrCap - 16)
          (by omega) (m := m16b) (by framecalc using hexReg)
        rwa [show 16 + (exArrCap - 16) = exArrCap by omega] at hmg
      let RexF : Mem 64 → Prop :=
        sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
        lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
        array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
        array64 levels [1#64, lv1] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
        region (st + 80#64) (stCap - 80) ⋆
        LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
        LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
        LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
        LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep
      dsimp only [lkSfFreeObjArrayLoopSpec, c0MheapFreeSpec]
      refine ⟨regs13, live13, RexF, ?_⟩; rw [ite_eq_right hexANe]
      refine ⟨exArrCap, hEx13, by dsimp only [Rex, RexF] at hexFull ⊢; framecalc using hexFull,
        fun regs14 m17 hg14 hm17 => ?_⟩
      dsimp only [RexF] at hm17
      refine ⟨⟨_, by
        unfold lkSfDecTablesMem at hm17; simp only [BitVec.add_assoc] at hm17 ⊢
        framecalc using hm17⟩, ?_⟩
      rw [ite_eq_right (by simp [hrt, hlvANe])]
      refine ⟨[1#64, lv1], rfl, by decide, ?_⟩
      refine ⟨⟨_, by
        rw [show levels + BitVec.ofNat 64 (0 * 8) = levels by simp]
        simp only [array64] at hm17; framecalc using hm17⟩, ?_⟩
      rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      refine show lkDecCoreSpec (rt, 1#64, ()) m17 _ (fun _ _ _ _ => False) from Or.inr (by
        dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
        refine ⟨⟨_, by
          rw [show levels + BitVec.ofNat 64 (1 * 8) = levels + 8#64 by rfl]
          simp only [array64] at hm17; framecalc using hm17⟩, ?_⟩
        rw [ite_eq_right hlv1Ne]
        refine show lkDecCoreSpec (rt, lv1, ()) m17 _ (fun _ _ _ _ => False) from Or.inr (by
          dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hlv1Ne, hnsLv1])]
          refine ⟨lkIncRcN (lkMkCtorHdr 1 1 8) 1,
            sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
            lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
            MultiHeapInv rt regs14 (AllocMap.erase live13 exprs) ⋆
            array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
            array64 levels [1#64, lv1] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
            region (st + 80#64) (stCap - 80) ⋆
            LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
            LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
            LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep,
            by decide, by framecalc using hm17, fun m17a hm17a => ?_⟩
          rw [show lkDecRc1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) = lkMkCtorHdr 1 1 8 by decide] at hm17a
          let Rlv : Mem 64 → Prop :=
            sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
            lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
            MultiHeapInv rt regs14 (AllocMap.erase live13 exprs) ⋆
            array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
            region (st + 80#64) (stCap - 80) ⋆
            LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
            LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
            LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
            LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep
          have hlvReg : (region levels 16 ⋆ (region (levels + 16#64) (lvArrCap - 16) ⋆ Rlv)) m17a :=
            sf_array64_to_region (base := levels) (vs := [1#64, lv1]) (by simp) (m := m17a)
              (by dsimp only [Rlv]; framecalc using hm17a)
          have hlvFull : (region levels lvArrCap ⋆ Rlv) m17a := by
            have hleLv : lvArrCap ≤ 2048 := hlvACap ▸ sf_allocCap_le_2048 (by decide)
            have hmg := sf_region_merge (a := levels) (n₁ := 16) (n₂ := lvArrCap - 16)
              (by omega) (m := m17a) (by framecalc using hlvReg)
            rwa [show 16 + (lvArrCap - 16) = lvArrCap by omega] at hmg
          let RlvF : Mem 64 → Prop :=
            sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
            lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
            array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
            region (st + 80#64) (stCap - 80) ⋆
            LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
            LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
            LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
            LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep
          dsimp only [lkSfFreeObjArrayLoopSpec, c0MheapFreeSpec]
          refine ⟨regs14, AllocMap.erase live13 exprs, RlvF, ?_⟩; rw [ite_eq_right hlvANe]
          refine ⟨lvArrCap, hLv14, by dsimp only [Rlv, RlvF] at hlvFull ⊢; framecalc using hlvFull,
            fun regs15 m18 hg15 hm18 => ?_⟩
          dsimp only [RlvF] at hm18
          refine ⟨⟨_, by unfold lkSfDecTablesMem at hm18; framecalc using hm18⟩, ?_⟩
          rw [ite_eq_right (by simp [hrt, hnmANe])]
          refine ⟨[1#64, nm], rfl, by decide, ?_⟩
          refine ⟨⟨_, by
            rw [show names + BitVec.ofNat 64 (0 * 8) = names by simp]
            simp only [array64] at hm18; framecalc using hm18⟩, ?_⟩
          rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
          refine show lkDecCoreSpec (rt, 1#64, ()) m18 _ (fun _ _ _ _ => False) from Or.inr (by
            dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
            refine ⟨⟨_, by
              rw [show names + BitVec.ofNat 64 (1 * 8) = names + 8#64 by rfl]
              simp only [array64] at hm18; framecalc using hm18⟩, ?_⟩
            rw [ite_eq_right hnmNe]
            refine show lkDecCoreSpec (rt, nm, ()) m18 _ (fun _ _ _ _ => False) from Or.inr (by
              dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right (by simp [hnmNe, hnsNm])]
              refine ⟨lkIncRcN (lkMkCtorHdr 1 2 8) 1,
                sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
                lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
                MultiHeapInv rt regs15 (AllocMap.erase (AllocMap.erase live13 exprs) levels) ⋆
                array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
                region (st + 80#64) (stCap - 80) ⋆
                LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep,
                by decide, by framecalc using hm18, fun m18a hm18a => ?_⟩
              rw [show lkDecRc1 (lkIncRcN (lkMkCtorHdr 1 2 8) 1) =
                lkMkCtorHdr 1 2 8 by decide] at hm18a
              let Rnm : Mem 64 → Prop :=
                sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
                lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
                MultiHeapInv rt regs15 (AllocMap.erase (AllocMap.erase live13 exprs) levels) ⋆
                region (st + 80#64) (stCap - 80) ⋆
                LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
                LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep
              have hnmReg : (region names 16 ⋆ (region (names + 16#64) (nmArrCap - 16) ⋆
                Rnm)) m18a :=
                sf_array64_to_region (base := names) (vs := [1#64, nm]) (by simp) (m := m18a)
                  (by dsimp only [Rnm]; framecalc using hm18a)
              have hnmFull : (region names nmArrCap ⋆ Rnm) m18a := by
                have hleNm : nmArrCap ≤ 2048 := hnmACap ▸ sf_allocCap_le_2048 (by decide)
                have hmg := sf_region_merge (a := names) (n₁ := 16) (n₂ := nmArrCap - 16)
                  (by omega) (m := m18a) (by framecalc using hnmReg)
                rwa [show 16 + (nmArrCap - 16) = nmArrCap by omega] at hmg
              let RnmF : Mem 64 → Prop :=
                sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
                lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
                region (st + 80#64) (stCap - 80) ⋆
                LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
                LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep
              dsimp only [lkSfFreeObjArrayLoopSpec, c0MheapFreeSpec]
              refine ⟨regs15, AllocMap.erase (AllocMap.erase live13 exprs) levels, RnmF, ?_⟩
              rw [ite_eq_right hnmANe]
              refine ⟨nmArrCap, hNm15,
                by dsimp only [Rnm, RnmF] at hnmFull ⊢; framecalc using hnmFull,
                fun regs16 m19 hg16 hm19 => ?_⟩
              dsimp only [RnmF] at hm19
              let Rst : Mem 64 → Prop :=
                MultiHeapInv rt regs16
                  (AllocMap.erase (AllocMap.erase (AllocMap.erase live13 exprs) levels) names) ⋆
                LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
                LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep
              have hstCur : (region st 32 ⋆
                  (lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
                   region (st + 80#64) (stCap - 80) ⋆ Rst)) m19 :=
                sf_cursor_to_region32 (c := st) (m :=
                  m19) (by dsimp only [Rst]; framecalc using hm19)
              have hstTbl : (region (st + 32#64) 48 ⋆
                  (region st 32 ⋆ region (st + 80#64) (stCap - 80) ⋆ Rst)) m19 :=
                sf_tables_to_region48 (tbl := st + 32#64) (m := m19) (by framecalc using hstCur)
              have hst80 : (region st 80 ⋆ (region (st + 80#64) (stCap - 80) ⋆ Rst)) m19 :=
                sf_region_merge (a := st) (n₁ := 32) (n₂ := 48) (by decide) (m := m19)
                  (by framecalc using hstTbl)
              have hstFull : (region st stCap ⋆ Rst) m19 := by
                have hmg := sf_region_merge (a := st) (n₁ := 80) (n₂ := stCap - 80) hfitSt
                  (m := m19) (by framecalc using hst80)
                rwa [show 80 + (stCap - 80) = stCap by omega] at hmg
              let RstF : Mem 64 → Prop :=
                LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
                LeanObjHdr.bytesRep.atPtr lv1 (lkMkCtorHdr 1 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
                LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆ Fkeep
              refine ⟨regs16,
                AllocMap.erase (AllocMap.erase (AllocMap.erase live13 exprs) levels) names, RstF,
                  ?_⟩
              rw [ite_eq_right hstNe]
              refine ⟨stCap, hSt16, by dsimp only [Rst, RstF] at hstFull ⊢; framecalc using hstFull,
                fun regs17 m20 hg17 hm20 => ?_⟩
              refine ⟨0#64, 0#64, _, by dsimp only [RstF, Fkeep] at hm20; framecalc using hm20,
                fun m21 hm21 => hPost regs17 m21
                  (sf_geom_trans hg14 (sf_geom_trans hg15 (sf_geom_trans hg16 hg17)))
                  (by framecalc using hm21)⟩))))))

/-- Exact non-OOM Phase B decoder proof: `lk_sf_decode_file` on `sfStreamDefP0` (`71` B)
from `SfHeapBudget1 regs live 61` (`rm.liveObjs = 0`, `rm.delCap = 0`) returns `0#32` with
`decls` (`[o.decl]`), all 8 objects `o : SfDefP0Objs` live at `rc = 1`, `rm.liveObjs = 8`,
and `SfHeapBudget1 regs' live' 48`! -/
theorem sf_decode_defP0 {rt filePtr outDecls outN oldD oldN : BitVec 64}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hfp : filePtr ≠ 0#64) (hod : outDecls ≠ 0#64) (hon : outN ≠ 0#64)
    (hlo0 : rm.liveObjs = 0) (hbud : SfHeapBudget1 regs live 61)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
           cell64 outDecls oldD ⋆ cell64 outN oldN ⋆ bytes filePtr sfStreamDefP0 ⋆ R) m)
    (hK : ∀ (decls : BitVec 64) (dCap : Nat) (o : SfDefP0Objs)
            (regs' : List RegionEntry) (live' : AllocMap) (m' : Mem 64),
      SameRegionsGeom regs regs' →
      decls ≠ 0#64 → 8 ≤ dCap → dCap = allocCap 8 →
      o.Wf → o.LiveIn live' →
      (o.eraseAll live') decls = some dCap →
      (o.eraseAll live').erase decls = live →
      SfHeapBudget1 regs' live' 48 →
      (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt { rm with liveObjs := 8 } ⋆
       cell64 outDecls decls ⋆ cell64 outN 1#64 ⋆
       cell64 decls o.decl ⋆ region (decls + 8#64) (dCap - 8) ⋆
       o.mem ⋆ bytes filePtr sfStreamDefP0 ⋆ R) m' →
      Q (0#32, ()) m') :
    sfDecodeFileOkDefnGenSpec lkDecCoreSpec (rt, filePtr, 71#64, outDecls, outN, ()) m Q
      (fun _ _ _ _ => False) := by
  have hlen71 : sfStreamDefP0.length = 71 := sfStreamDefP0_len
  refine ⟨hrt, hfp, hod, hon, by decide, oldD, oldN,
    MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ bytes filePtr sfStreamDefP0 ⋆ R,
    by framecalc using hm, fun m0 hm0 => ?_⟩
  -- 1. malloc(80) for decoder state `st` (budget: 61 → 60)
  refine ⟨regs, live, cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ lkRtMetaMem rt rm ⋆
    bytes filePtr sfStreamDefP0 ⋆ R,
    by framecalc using hm0, fun st m1 hst => ?_⟩
  rcases hst with ⟨rfl, hoom, _⟩ | ⟨regs1, stCap, hg1, hstNe, _, hge80, hcapSt, _, _, _, hnoneSt,
    hm1⟩
  · exact absurd hoom (sfHeapBudget1_not_multiMayOom (m :=
      m0) (by framecalc using hm0) hbud (by decide))
  have hge80' : 80 ≤ stCap := hge80
  have hbud1 : SfHeapBudget1 regs1 (AllocMap.insert live st stCap) 60 :=
    sfHeapBudget1_alloc_small hbud hg1 (hcapSt ▸ sf_allocCap_le_2048 (by decide))
  have hfitSt : 80 + (stCap - 80) ≤ 2 ^ 64 := by rw [hcapSt]; decide
  have hspSt := sf_region_split (a := st) (n₁ := 80) (n₂ := stCap - 80) hfitSt (m := m1)
    (by rw [show 80 + (stCap - 80) = stCap by omega]; framecalc using hm1)
  have hsp32 := sf_region_split (a := st) (n₁ := 32) (n₂ := 48) (by decide) (m := m1)
    (by framecalc using hspSt)
  obtain ⟨c0, c1, c2, ce, cp, hm1c⟩ := sf_region32_to_cursor (c := st) (m := m1)
    (by framecalc using hsp32)
  obtain ⟨t0, t1, t2, t3, t4, t5, hm1t⟩ := sf_region48_to_tables (tbl := st + 32#64) (m := m1)
    (by framecalc using hm1c)
  refine ⟨hstNe, c0, c1, c2, ce, cp, t0, t1, t2, t3, t4, t5,
    region (st + 80#64) (stCap - 80) ⋆ MultiHeapInv rt regs1 (AllocMap.insert live st stCap) ⋆
    cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ lkRtMetaMem rt rm ⋆ bytes filePtr sfStreamDefP0 ⋆ R,
    by framecalc using hm1t, fun m2 hm2 => ?_⟩
  -- 2. Read 20-byte header (`magic=0x46534b4c, nn=2, nl=2, ne=2, nd=1`)
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 0) (v :=
    0x46534b4c#32) (by decide) (by decide) rfl
    (m := m2) (by rw [hlen71]; framecalc using hm2) fun m3 hm3 => ?_
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 4) (v := 2#32) (by decide) (by decide) rfl
    (m := m3) (by framecalc using hm3) fun m4 hm4 => ?_
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 8) (v := 2#32) (by decide) (by decide) rfl
    (m := m4) (by framecalc using hm4) fun m5 hm5 => ?_
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 12) (v := 2#32) (by decide) (by decide) rfl
    (m := m5) (by framecalc using hm5) fun m6 hm6 => ?_
  refine sf_cur_u32_lit (bs := sfStreamDefP0) (pos := 16) (v := 1#32) (by decide) (by decide) rfl
    (m := m6) (by framecalc using hm6) fun m7 hm7 => ?_
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, 0#64, 0#64, 0#64,
    cell64 st filePtr ⋆ cell64 (st + 8#64) 71#64 ⋆ cell64 (st + 16#64) 20#64 ⋆
    cell (t := i32) (st + 28#64) 0#32 ⋆ cell64 (st + 32#64) 0#64 ⋆
    cell64 (st + 48#64) 0#64 ⋆ cell64 (st + 64#64) 0#64 ⋆
    region (st + 80#64) (stCap - 80) ⋆ MultiHeapInv rt regs1 (AllocMap.insert live st stCap) ⋆
    cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ lkRtMetaMem rt rm ⋆ bytes filePtr sfStreamDefP0 ⋆ R,
    by rw [hlen71] at hm7; unfold sfCursorMem lkSfDecTablesMem at hm7; simp only [BitVec.add_assoc]
      at hm7; framecalc using hm7,
    fun m8 hm8 => ?_⟩
  clear hm hm0 hm1 hspSt hsp32 hm1c hm1t hm2 hm3 hm4 hm5 hm6 hm7
  -- 3. Allocate 4 zeroed arrays: `names` (16B), `levels` (16B), `exprs` (16B), `decls` (8B)
  -- (budget: 60 → 56)
  dsimp only [lkSfDecodeFileAllocSpec]
  have hsw2 : (2#32 : BitVec 32).setWidth 64 = 2#64 := rfl
  have hsw1 : (1#32 : BitVec 32).setWidth 64 = 1#64 := rfl
  rw [hsw2] at hm8; rw [hsw2, hsw1]
  let Fhdr : Mem 64 → Prop :=
    cell64 st filePtr ⋆ cell64 (st + 8#64) 71#64 ⋆ cell64 (st + 16#64) 20#64 ⋆
    cell (t := i32) (st + 24#64) 0#32 ⋆ cell (t := i32) (st + 28#64) 0#32 ⋆
    cell64 (st + 40#64) 2#64 ⋆ cell64 (st + 56#64) 2#64 ⋆ cell64 (st + 72#64) 2#64 ⋆
    region (st + 80#64) (stCap - 80) ⋆
    cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ lkRtMetaMem rt rm ⋆ bytes filePtr sfStreamDefP0 ⋆ R
  have hm8b : (MultiHeapInv rt regs1 (AllocMap.insert live st stCap) ⋆
      cell64 (st + 32#64) 0#64 ⋆ cell64 (st + 48#64) 0#64 ⋆ cell64 (st + 64#64) 0#64 ⋆
        Fhdr) m8 := by
    dsimp only [Fhdr]; framecalc using hm8
  clear hm8
  have hrep2 : List.replicate 2 (0#64 : BitVec 64) = [0#64, 0#64] := rfl
  have hrep1 : List.replicate 1 (0#64 : BitVec 64) = [0#64] := rfl
  refine sf_alloc_zero_u64s_ok (cnt := 2) (k :=
    59) (by decide) (by decide) hbud1 (by framecalc using hm8b)
    fun names regs2 nmArrCap m9 hg2 hnmANe hnmAGe hnmACap hnoneNmA hbud2 hm9 => ?_
  rw [hrep2] at hm9
  refine ⟨hnmANe, 0#64,
    MultiHeapInv rt regs2 ((AllocMap.insert live st stCap).insert names nmArrCap) ⋆
    array64 names [0#64, 0#64] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
    cell64 (st + 48#64) 0#64 ⋆ cell64 (st + 64#64) 0#64 ⋆ Fhdr,
    by dsimp only [Fhdr]; framecalc using hm9, fun m9b hm9b => ?_⟩
  refine sf_alloc_zero_u64s_ok (cnt := 2) (k :=
    58) (by decide) (by decide) hbud2 (by framecalc using hm9b)
    fun levels regs3 lvArrCap m10 hg3 hlvANe hlvAGe hlvACap hnoneLvA hbud3 hm10 => ?_
  rw [hrep2] at hm10
  refine ⟨hlvANe, 0#64,
    MultiHeapInv rt regs3 (((AllocMap.insert live st stCap).insert names nmArrCap).insert levels
      lvArrCap) ⋆
    array64 names [0#64, 0#64] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
    array64 levels [0#64, 0#64] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
    cell64 (st + 32#64) names ⋆ cell64 (st + 64#64) 0#64 ⋆ Fhdr,
    by dsimp only [Fhdr]; framecalc using hm10, fun m10b hm10b => ?_⟩
  refine sf_alloc_zero_u64s_ok (cnt := 2) (k :=
    57) (by decide) (by decide) hbud3 (by framecalc using hm10b)
    fun exprs regs4 exArrCap m11 hg4 hexANe hexAGe hexACap hnoneExA hbud4 hm11 => ?_
  rw [hrep2] at hm11
  refine ⟨hexANe, 0#64,
    MultiHeapInv rt regs4 ((((AllocMap.insert live st stCap).insert names nmArrCap).insert levels
      lvArrCap).insert exprs exArrCap) ⋆
    array64 names [0#64, 0#64] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
    array64 levels [0#64, 0#64] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
    array64 exprs [0#64, 0#64] ⋆ region (exprs + 16#64) (exArrCap - 16) ⋆
    cell64 (st + 32#64) names ⋆ cell64 (st + 48#64) levels ⋆ Fhdr,
    by dsimp only [Fhdr]; framecalc using hm11, fun m11b hm11b => ?_⟩
  refine sf_alloc_zero_u64s_ok (cnt := 1) (k :=
    56) (by decide) (by decide) hbud4 (by framecalc using hm11b)
    fun decls regs5 dcArrCap m12 hg5 hdcANe hdcAGe hdcACap hnoneDcA hbud5 hm12 => ?_
  rw [hrep1] at hm12
  clear hm8b hm9 hm9b hm10 hm10b hm11 hm11b
  let live5 :=
    (((AllocMap.insert live st stCap).insert names nmArrCap).insert levels lvArrCap).insert exprs
      exArrCap
  let live5d := live5.insert decls dcArrCap
  let Ftail : Mem 64 → Prop :=
    cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆
    region (names + 16#64) (nmArrCap - 16) ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
    region (exprs + 16#64) (exArrCap - 16) ⋆ region (decls + 8#64) (dcArrCap - 8) ⋆
    region (st + 80#64) (stCap - 80) ⋆ R
  have hcur20 : (sfCursorMem st filePtr 71#64 20#64 0#32 0#32 ⋆
      lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
      MultiHeapInv rt regs5 live5d ⋆ lkRtMetaMem rt rm ⋆
      array64 names [0#64, 0#64] ⋆ array64 levels [0#64, 0#64] ⋆
      array64 exprs [0#64, 0#64] ⋆ array64 decls [0#64] ⋆
      bytes filePtr sfStreamDefP0 ⋆ Ftail) m12 := by
    unfold sfCursorMem lkSfDecTablesMem; dsimp only [Fhdr, Ftail, live5d, live5] at hm12 ⊢
    rw [show st + 32#64 + 8#64 = st + 40#64 by rw [BitVec.add_assoc]; rfl,
        show st + 32#64 + 16#64 = st + 48#64 by rw [BitVec.add_assoc]; rfl,
        show st + 32#64 + 24#64 = st + 56#64 by rw [BitVec.add_assoc]; rfl,
        show st + 32#64 + 32#64 = st + 64#64 by rw [BitVec.add_assoc]; rfl,
        show st + 32#64 + 40#64 = st + 72#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hm12
  clear hm12
  refine ⟨hdcANe, _, by unfold lkSfDecTablesMem at hcur20; framecalc using hcur20, ?_⟩
  -- 4. Names (pos 20..32)
  refine sf_decode_defP0_names hlo0 hbud5 (by framecalc using hcur20)
    fun strP0 nm strCap nmCap regs7 m13 hg7 hstrNe hnsStr hstrGe hstrCap hnoneStr
      hnmNe hnsNm hnmGe hnmCap hnoneNm hbud7 hm13 => ?_
  refine ⟨by decide, ?_⟩
  -- 5 & 6. Levels + Exprs (pos 32..48)
  let MstrP0 : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr strP0 lkStrHdr ⋆
    cell64 (strP0 + 8#64) 3#64 ⋆ cell64 (strP0 + 16#64) 3#64 ⋆ cell64 (strP0 + 24#64) 2#64 ⋆
    bytes (strP0 + 32#64) ([0x50, 0x30] ++ [0]) ⋆ region (strP0 + 35#64) (strCap - 35)
  let MnmRest : Mem 64 → Prop :=
    cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) strP0 ⋆
    cell64 (nm + 24#64) sfNameP0Hash ⋆ region (nm + 32#64) (nmCap - 32)
  have hm13b : (sfCursorMem st filePtr 71#64 32#64 0#32 0#32 ⋆
      lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
      MultiHeapInv rt regs7 ((live5d.insert strP0 strCap).insert nm nmCap) ⋆
      lkRtMetaMem rt { rm with liveObjs := 2 } ⋆
      array64 levels [0#64, 0#64] ⋆ array64 exprs [0#64, 0#64] ⋆
      bytes filePtr sfStreamDefP0 ⋆
      (array64 names [1#64, nm] ⋆ array64 decls [0#64] ⋆
       LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆ MnmRest ⋆ MstrP0 ⋆ Ftail)) m13 := by
    dsimp only [MstrP0, MnmRest, Ftail]; framecalc using hm13
  clear hcur20 hm13
  refine sf_decode_defP0_lv_ex rfl hbud7 hm13b
    fun lv1 s0 s1 lv1Cap s0Cap s1Cap regs10 m15 hg10 hlv1Ne hnsLv1 hlv1Ge hlv1Cap hnoneLv1
      hs0Ne hnsS0 hs0Ge hs0Cap hnoneS0 hs1Ne hnsS1 hs1Ge hs1Cap hnoneS1 hbud10 hm15 => ?_
  -- 7. Decl[0] (pos 48..71)
  refine ⟨by decide, [0#64], rfl, ?_⟩
  let Mlv1 : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
    cell64 (lv1 + 8#64) 1#64 ⋆ cell64 (lv1 + 16#64) sfLv1Data ⋆ region (lv1 + 24#64) (lv1Cap - 24)
  let Ms0Rest : Mem 64 → Prop :=
    cell64 (s0 + 8#64) 1#64 ⋆ cell64 (s0 + 16#64) sfSort0Data ⋆ region (s0 + 24#64) (s0Cap - 24)
  let Ms1Rest : Mem 64 → Prop :=
    cell64 (s1 + 8#64) lv1 ⋆ cell64 (s1 + 16#64) sfSort1Data ⋆ region (s1 + 24#64) (s1Cap - 24)
  have hm15b : (sfCursorMem st filePtr 71#64 48#64 0#32 0#32 ⋆
      lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
      MultiHeapInv rt regs10 (((((live5d.insert strP0 strCap).insert nm nmCap).insert lv1
        lv1Cap).insert s0 s0Cap).insert s1 s1Cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := 5 } ⋆
      array64 names [1#64, nm] ⋆ array64 exprs [s0, s1] ⋆ array64 decls [0#64] ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
      LeanObjHdr.bytesRep.atPtr s0 (lkMkCtorHdr 3 1 8) ⋆
      LeanObjHdr.bytesRep.atPtr s1 (lkMkCtorHdr 3 1 8) ⋆
      bytes filePtr sfStreamDefP0 ⋆
      (array64 levels [1#64, lv1] ⋆ Mlv1 ⋆ Ms0Rest ⋆ Ms1Rest ⋆ MnmRest ⋆ MstrP0 ⋆ Ftail)) m15 := by
    dsimp only [Mlv1, Ms0Rest, Ms1Rest]; framecalc using hm15
  clear hm13b hm15
  refine sf_decode_defP0_decl hnmNe hnsNm hs0Ne hnsS0 hs1Ne hnsS1 rfl hbud10 hm15b
    fun cval dv decl cvalCap dvCap declCap regs13 m16 hg13 hcvNe hnsCv hcvGe hcvCap hnoneCv
      hdvNe hnsDv hdvGe hdvCap hnoneDv hdNe hnsD hdGe hdCap hnoneD hbud13 hm16 => ?_
  clear hm15b
  -- 8. Post-loop cleanup: free `exprs` (`[s0, s1]`), `levels` (`[1, lv1]`), `names` (`[1, nm]`),
  -- `st`!
  -- First derive all pointer distinctnesses cleanly from the `hnone*` chain:
  have ⟨hnoneNmA0, hNmA_st⟩ := sf_allocMap_none_of_insert hnoneNmA
  have ⟨hnoneLvA1, hLvA_nmA⟩ := sf_allocMap_none_of_insert hnoneLvA
  have ⟨hnoneLvA0, hLvA_st⟩ := sf_allocMap_none_of_insert hnoneLvA1
  have ⟨hnoneExA2, hExA_lvA⟩ := sf_allocMap_none_of_insert hnoneExA
  have ⟨hnoneExA1, hExA_nmA⟩ := sf_allocMap_none_of_insert hnoneExA2
  have ⟨hnoneExA0, hExA_st⟩ := sf_allocMap_none_of_insert hnoneExA1
  have hDrop4 : ∀ {f : AllocMap} {x : BitVec 64},
      (∀ y, f y = none → live5 y = none → live y = none) →
      (f x = none) → True := fun _ _ => trivial
  -- Use `sf_allocMap_none_of_insert` to pull `st, names, levels, exprs` to the top of `live13`!
  let L0 := live
  let L1 := L0.insert decls dcArrCap
  let L2 := L1.insert strP0 strCap
  let L3 := L2.insert nm nmCap
  let L4 := L3.insert lv1 lv1Cap
  let L5 := L4.insert s0 s0Cap
  let L6 := L5.insert s1 s1Cap
  let L7 := L6.insert cval cvalCap
  let L8 := L7.insert dv dvCap
  let L9 := L8.insert decl declCap
  -- Generic helper: inserting `x` at a fresh point in a super-map implies `x` ≠ all 4 temp buffers
  have hNe4 : ∀ {a : BitVec 64} {M : AllocMap},
      M a = none →
      (∀ q, ((((live.insert st stCap).insert names nmArrCap).insert levels lvArrCap).insert exprs
        exArrCap) q ≠ none → M q ≠ none) →
      a ≠ exprs ∧ a ≠ levels ∧ a ≠ names ∧ a ≠ st := by
    intro a M hMa hSub
    refine ⟨fun h => by subst h; exact hSub a (by simp [AllocMap.insert]) (by simp [hMa]),
      fun h => by subst h; exact hSub a (by simp [AllocMap.insert, hExA_lvA.symm]) (by simp [hMa]),
      fun h => by
        subst h; exact hSub a
          (by simp [AllocMap.insert, hExA_nmA.symm, hLvA_nmA.symm]) (by simp [hMa]),
      fun h => by
        subst h; exact hSub a
          (by simp [AllocMap.insert, hExA_st.symm, hLvA_st.symm, hNmA_st.symm]) (by simp [hMa])⟩
  have hSubIns : ∀ {A B : AllocMap} {p : BitVec 64} {c : Nat},
      (∀ q, A q ≠ none → B q ≠ none) → ∀ q, A q ≠ none → (B.insert p c) q ≠ none := by
    intro A B p c h q hq; unfold AllocMap.insert; split
    · simp
    · exact h q hq
  have hSub0 : ∀ q, live5 q ≠ none → live5 q ≠ none := fun _ h => h
  have hSub1 := hSubIns (p := decls) (c := dcArrCap) hSub0
  have hSub2 := hSubIns (p := strP0) (c := strCap) hSub1
  have hSub3 := hSubIns (p := nm) (c := nmCap) hSub2
  have hSub4 := hSubIns (p := lv1) (c := lv1Cap) hSub3
  have hSub5 := hSubIns (p := s0) (c := s0Cap) hSub4
  have hSub6 := hSubIns (p := s1) (c := s1Cap) hSub5
  have hSub7 := hSubIns (p := cval) (c := cvalCap) hSub6
  have hSub8 := hSubIns (p := dv) (c := dvCap) hSub7
  have ⟨hdc_ex, hdc_lv, hdc_nm, hdc_st⟩ := hNe4 hnoneDcA hSub0
  have ⟨hst_ex, hst_lv, hst_nm, hst_st⟩ := hNe4 hnoneStr hSub1
  have ⟨hnm_ex, hnm_lv, hnm_nm, hnm_st⟩ := hNe4 hnoneNm hSub2
  have ⟨hlv_ex, hlv_lv, hlv_nm, hlv_st⟩ := hNe4 hnoneLv1 hSub3
  have ⟨hs0_ex, hs0_lv, hs0_nm, hs0_st⟩ := hNe4 hnoneS0 hSub4
  have ⟨hs1_ex, hs1_lv, hs1_nm, hs1_st⟩ := hNe4 hnoneS1 hSub5
  have ⟨hcv_ex, hcv_lv, hcv_nm, hcv_st⟩ := hNe4 hnoneCv hSub6
  have ⟨hdv_ex, hdv_lv, hdv_nm, hdv_st⟩ := hNe4 hnoneDv hSub7
  have ⟨hd_ex, hd_lv, hd_nm, hd_st⟩ := hNe4 hnoneD hSub8
  -- Lookups of `exprs`, `levels`, `names`, `st` + final erased map = `L9`!
  let live13 :=
    ((((((((live5d.insert strP0 strCap).insert nm nmCap).insert lv1 lv1Cap).insert s0 s0Cap).insert
      s1 s1Cap).insert cval cvalCap).insert dv dvCap).insert decl declCap)
  have hEx13 : live13 exprs = some exArrCap := by
    simp only [live13, live5d, live5, AllocMap.insert, hd_ex.symm, hdv_ex.symm, hcv_ex.symm,
      hs1_ex.symm, hs0_ex.symm, hlv_ex.symm, hnm_ex.symm, hst_ex.symm, hdc_ex.symm, ↓reduceIte]
  have hLv14 : (AllocMap.erase live13 exprs) levels = some lvArrCap := by
    simp only [live13, live5d, live5, AllocMap.erase, AllocMap.insert, hExA_lvA.symm, hd_lv.symm,
      hdv_lv.symm, hcv_lv.symm, hs1_lv.symm, hs0_lv.symm, hlv_lv.symm, hnm_lv.symm, hst_lv.symm,
      hdc_lv.symm, ↓reduceIte]
  have hNm15 : (AllocMap.erase (AllocMap.erase live13 exprs) levels) names = some nmArrCap := by
    simp only [live13, live5d, live5, AllocMap.erase, AllocMap.insert, hExA_nmA.symm, hLvA_nmA.symm,
      hd_nm.symm, hdv_nm.symm, hcv_nm.symm, hs1_nm.symm, hs0_nm.symm, hlv_nm.symm, hnm_nm.symm,
      hst_nm.symm, hdc_nm.symm, ↓reduceIte]
  have hSt16 : (AllocMap.erase (AllocMap.erase (AllocMap.erase live13 exprs) levels) names) st =
    some stCap := by
    simp only [live13, live5d, live5, AllocMap.erase, AllocMap.insert, hExA_st.symm, hLvA_st.symm,
      hNmA_st.symm, hd_st.symm, hdv_st.symm, hcv_st.symm, hs1_st.symm, hs0_st.symm, hlv_st.symm,
      hnm_st.symm, hst_st.symm, hdc_st.symm, ↓reduceIte]
  have hFinEq : AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase live13 exprs)
    levels) names) st = L9 := by
    dsimp only [live13, live5d, live5, L9, L8, L7, L6, L5, L4, L3, L2, L1, L0]
    rw [sf_allocMap_erase_insert_ne hd_ex, sf_allocMap_erase_insert_ne hdv_ex,
        sf_allocMap_erase_insert_ne hcv_ex, sf_allocMap_erase_insert_ne hs1_ex,
        sf_allocMap_erase_insert_ne hs0_ex, sf_allocMap_erase_insert_ne hlv_ex,
        sf_allocMap_erase_insert_ne hnm_ex, sf_allocMap_erase_insert_ne hst_ex,
        sf_allocMap_erase_insert_ne hdc_ex, sf_allocMap_erase_insert_self _ _ hnoneExA]
    rw [sf_allocMap_erase_insert_ne hd_lv, sf_allocMap_erase_insert_ne hdv_lv,
        sf_allocMap_erase_insert_ne hcv_lv, sf_allocMap_erase_insert_ne hs1_lv,
        sf_allocMap_erase_insert_ne hs0_lv, sf_allocMap_erase_insert_ne hlv_lv,
        sf_allocMap_erase_insert_ne hnm_lv, sf_allocMap_erase_insert_ne hst_lv,
        sf_allocMap_erase_insert_ne hdc_lv, sf_allocMap_erase_insert_self _ _ hnoneLvA]
    rw [sf_allocMap_erase_insert_ne hd_nm, sf_allocMap_erase_insert_ne hdv_nm,
        sf_allocMap_erase_insert_ne hcv_nm, sf_allocMap_erase_insert_ne hs1_nm,
        sf_allocMap_erase_insert_ne hs0_nm, sf_allocMap_erase_insert_ne hlv_nm,
        sf_allocMap_erase_insert_ne hnm_nm, sf_allocMap_erase_insert_ne hst_nm,
        sf_allocMap_erase_insert_ne hdc_nm, sf_allocMap_erase_insert_self _ _ hnoneNmA]
    rw [sf_allocMap_erase_insert_ne hd_st, sf_allocMap_erase_insert_ne hdv_st,
        sf_allocMap_erase_insert_ne hcv_st, sf_allocMap_erase_insert_ne hs1_st,
        sf_allocMap_erase_insert_ne hs0_st, sf_allocMap_erase_insert_ne hlv_st,
        sf_allocMap_erase_insert_ne hnm_st, sf_allocMap_erase_insert_ne hst_st,
        sf_allocMap_erase_insert_ne hdc_st, sf_allocMap_erase_insert_self _ _ hnoneSt]
  -- Now run `lkSfDecodeFilePostLoopSpec`!
  let MdeclObjs : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr cval (lkMkCtorHdr 0 3 0) ⋆
    cell64 (cval + 8#64) nm ⋆ cell64 (cval + 16#64) 1#64 ⋆ cell64 (cval + 24#64) s1 ⋆
    region (cval + 32#64) (cvalCap - 32) ⋆
    LeanObjHdr.bytesRep.atPtr dv (lkMkCtorHdr 0 4 1) ⋆
    cell64 (dv + 8#64) cval ⋆ cell64 (dv + 16#64) s0 ⋆ cell64 (dv + 24#64) 1#64 ⋆
    cell64 (dv + 32#64) 1#64 ⋆ cell (t := i8) (dv + 40#64) 1#8 ⋆ region (dv + 41#64) (dvCap - 41) ⋆
    LeanObjHdr.bytesRep.atPtr decl (lkMkCtorHdr 1 1 0) ⋆
    cell64 (decl + 8#64) dv ⋆ region (decl + 16#64) (declCap - 16) ⋆
    MnmRest ⋆ MstrP0 ⋆ Ms0Rest ⋆ Ms1Rest ⋆ cell64 decls decl ⋆ bytes filePtr sfStreamDefP0
  let Fkeep0 : Mem 64 → Prop :=
    lkRtMetaMem rt { rm with liveObjs := 8 } ⋆
    cell64 (lv1 + 8#64) 1#64 ⋆ cell64 (lv1 + 16#64) sfLv1Data ⋆ region (lv1 + 24#64) (lv1Cap - 24) ⋆
    MdeclObjs ⋆ region (decls + 8#64) (dcArrCap - 8) ⋆ R
  have hm16b : (sfCursorMem st filePtr 71#64 71#64 0#32 0#32 ⋆
      lkSfDecTablesMem (st + 32#64) names 2#64 levels 2#64 exprs 2#64 ⋆
      MultiHeapInv rt regs13 live13 ⋆
      array64 names [1#64, nm] ⋆ region (names + 16#64) (nmArrCap - 16) ⋆
      array64 levels [1#64, lv1] ⋆ region (levels + 16#64) (lvArrCap - 16) ⋆
      array64 exprs [s0, s1] ⋆ region (exprs + 16#64) (exArrCap - 16) ⋆
      region (st + 80#64) (stCap - 80) ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkIncRcN (lkMkCtorHdr 1 2 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr lv1 (lkIncRcN (lkMkCtorHdr 1 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr s0 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      LeanObjHdr.bytesRep.atPtr s1 (lkIncRcN (lkMkCtorHdr 3 1 8) 1) ⋆
      cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ Fkeep0) m16 := by
    dsimp only [Fkeep0, MdeclObjs, Mlv1, MnmRest, MstrP0, Ms0Rest, Ms1Rest, Ftail, live13] at hm16 ⊢
    framecalc using hm16
  clear hm16
  refine sf_decode_defP0_postLoop hrt hstNe hnmANe hlvANe hexANe hnmNe hnsNm hlv1Ne hnsLv1
    hs0Ne hnsS0 hs1Ne hnsS1 hge80' hfitSt hnmACap hlvAGe hlvACap hexACap
    hEx13 hLv14 hNm15 hSt16 hm16b fun regs17 m21 hg1417 hm21 => ?_
  let o : SfDefP0Objs :=
    ⟨decl, dv, cval, nm, strP0, lv1, s1, s0, declCap, dvCap, cvalCap, nmCap, strCap, lv1Cap, s1Cap,
      s0Cap⟩
  have hwfO : o.Wf := ⟨hdNe, hnsD, hdGe,
    by dsimp only [o]; rw [hdCap]; exact sf_allocCap_le_2048 (by decide),
    hdvNe, hnsDv, hdvGe, by dsimp only [o]; rw [hdvCap]; exact sf_allocCap_le_2048 (by decide),
    hcvNe, hnsCv, hcvGe, by dsimp only [o]; rw [hcvCap]; exact sf_allocCap_le_2048 (by decide),
    hnmNe, hnsNm, hnmGe, by dsimp only [o]; rw [hnmCap]; exact sf_allocCap_le_2048 (by decide),
    hstrNe, hnsStr, hstrGe, by dsimp only [o]; rw [hstrCap]; exact sf_allocCap_le_2048 (by decide),
    hlv1Ne, hnsLv1, hlv1Ge, by dsimp only [o]; rw [hlv1Cap]; exact sf_allocCap_le_2048 (by decide),
    hs1Ne, hnsS1, hs1Ge, by dsimp only [o]; rw [hs1Cap]; exact sf_allocCap_le_2048 (by decide),
    hs0Ne, hnsS0, hs0Ge, by dsimp only [o]; rw [hs0Cap]; exact sf_allocCap_le_2048 (by decide)⟩
  have hbud17 : SfHeapBudget1 regs17 L9 48 := by
    rw [← hFinEq]
    exact sfHeapBudget1_erase (sfHeapBudget1_erase (sfHeapBudget1_erase (sfHeapBudget1_erase
      hbud13 (sf_geom_refl _)) (sf_geom_refl _)) (sf_geom_refl _)) hg1417
  have hND : ∀ {A : AllocMap} {p q : BitVec 64} {c : Nat},
      (A.insert p c) q = none → A q = none ∧ q ≠ p := fun h => sf_allocMap_none_of_insert h
  have ⟨hn1, hstr_dc⟩ := hND hnoneStr
  have ⟨hn2a, hnm_str⟩ := hND hnoneNm; have ⟨hn2b, hnm_dc⟩ := hND hn2a
  have ⟨hn3a, hlv_nm⟩ := hND hnoneLv1; have ⟨hn3b, hlv_str⟩ := hND hn3a; have ⟨hn3c,
    hlv_dc⟩ := hND hn3b
  have ⟨hn4a, hs0_lv⟩ := hND hnoneS0; have ⟨hn4b, hs0_nm⟩ := hND hn4a; have ⟨hn4c,
    hs0_str⟩ := hND hn4b
  have ⟨hn4d, hs0_dc⟩ := hND hn4c
  have ⟨hn5a, hs1_s0⟩ := hND hnoneS1; have ⟨hn5b, hs1_lv⟩ := hND hn5a; have ⟨hn5c,
    hs1_nm⟩ := hND hn5b
  have ⟨hn5d, hs1_str⟩ := hND hn5c; have ⟨hn5e, hs1_dc⟩ := hND hn5d
  have ⟨hn6a, hcv_s1⟩ := hND hnoneCv; have ⟨hn6b, hcv_s0⟩ := hND hn6a; have ⟨hn6c,
    hcv_lv⟩ := hND hn6b
  have ⟨hn6d, hcv_nm⟩ := hND hn6c; have ⟨hn6e, hcv_str⟩ := hND hn6d; have ⟨hn6f, hcv_dc⟩ := hND hn6e
  have ⟨hn7a, hdv_cv⟩ := hND hnoneDv; have ⟨hn7b, hdv_s1⟩ := hND hn7a; have ⟨hn7c,
    hdv_s0⟩ := hND hn7b
  have ⟨hn7d, hdv_lv⟩ := hND hn7c; have ⟨hn7e, hdv_nm⟩ := hND hn7d; have ⟨hn7f, hdv_str⟩ := hND hn7e
  have ⟨hn7g, hdv_dc⟩ := hND hn7f
  have ⟨hn8a, hd_dv⟩ := hND hnoneD; have ⟨hn8b, hd_cv⟩ := hND hn8a; have ⟨hn8c, hd_s1⟩ := hND hn8b
  have ⟨hn8d, hd_s0⟩ := hND hn8c; have ⟨hn8e, hd_lv⟩ := hND hn8d; have ⟨hn8f, hd_nm⟩ := hND hn8e
  have ⟨hn8g, hd_str⟩ := hND hn8f; have ⟨hn8h, hd_dc⟩ := hND hn8g
  have hLiveO : o.LiveIn L9 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [o, L9, L8, L7, L6, L5, L4, L3, L2, L1, L0, AllocMap.erase, AllocMap.insert,
        hd_dv.symm, hd_cv.symm, hd_s1.symm, hd_s0.symm, hd_lv.symm, hd_nm.symm, hd_str.symm,
        hdv_cv.symm, hdv_s1.symm, hdv_s0.symm, hdv_lv.symm, hdv_nm.symm, hdv_str.symm,
        hcv_s1.symm, hcv_s0.symm, hcv_lv.symm, hcv_nm.symm, hcv_str.symm,
        hs1_s0.symm, hs1_lv.symm, hs1_nm.symm, hs1_str.symm,
        hs0_lv.symm, hs0_nm.symm, hs0_str.symm, hlv_nm.symm, hlv_str.symm, hnm_str.symm,
        hcv_s0, hs1_s0, ↓reduceIte]
  have hEraseDc : (o.eraseAll L9) decls = some dcArrCap := by
    simp only [o, SfDefP0Objs.eraseAll, L9, L8, L7, L6, L5, L4, L3, L2, L1, L0,
      AllocMap.erase, AllocMap.insert, hd_dc.symm, hdv_dc.symm, hcv_dc.symm,
      hs1_dc.symm, hs0_dc.symm, hlv_dc.symm, hnm_dc.symm, hstr_dc.symm, ↓reduceIte]
  have hEraseAllLive : (o.eraseAll L9).erase decls = live := by
    have hLv0 : ∀ p, live5 p = none → live p = none := fun p h =>
      (hND (hND (hND (hND h).1).1).1).1
    funext q
    dsimp only [o, SfDefP0Objs.eraseAll, L9, L8, L7, L6, L5, L4, L3, L2, L1, L0,
      AllocMap.erase, AllocMap.insert]
    by_cases h1 : q = decls
    · subst h1; simp only [↓reduceIte]; exact (hLv0 _ hnoneDcA).symm
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q = strP0
      · subst h2; simp only [↓reduceIte]; exact (hLv0 _ hn1).symm
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q = nm
        · subst h3; simp only [↓reduceIte]; exact (hLv0 _ hn2b).symm
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q = lv1
          · subst h4; simp only [↓reduceIte]; exact (hLv0 _ hn3c).symm
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q = s1
            · subst h5; simp only [↓reduceIte]; exact (hLv0 _ hn5e).symm
            · simp only [h5, ↓reduceIte]
              by_cases h6 : q = cval
              · subst h6; simp only [↓reduceIte]; exact (hLv0 _ hn6f).symm
              · simp only [h6, ↓reduceIte]
                by_cases h7 : q = s0
                · subst h7; simp only [↓reduceIte]; exact (hLv0 _ hn4d).symm
                · simp only [h7, ↓reduceIte]
                  by_cases h8 : q = dv
                  · subst h8; simp only [↓reduceIte]; exact (hLv0 _ hn7g).symm
                  · simp only [h8, ↓reduceIte]
                    by_cases h9 : q = decl
                    · subst h9; simp only [↓reduceIte]; exact (hLv0 _ hn8h).symm
                    · simp only [h9, ↓reduceIte]
  rw [hFinEq] at hm21
  refine hK decls dcArrCap o regs17 L9 m21
    (sf_geom_trans hg1 (sf_geom_trans hg2 (sf_geom_trans hg3 (sf_geom_trans hg4
      (sf_geom_trans hg5 (sf_geom_trans hg7 (sf_geom_trans hg10 (sf_geom_trans hg13 hg1417))))))))
    hdcANe hdcAGe hdcACap hwfO hLiveO hEraseDc hEraseAllLive hbud17 ?_
  dsimp only [o, SfDefP0Objs.mem, Fkeep0, MdeclObjs, MnmRest, MstrP0, Ms0Rest, Ms1Rest] at hm21 ⊢
  framecalc using hm21

end

private theorem lkSfFullWpDefP0Decode_std3_bundle : True := by
  let _ := @sf_region32_to_cursor
  let _ := @sf_cursor_to_region32
  let _ := @sf_region48_to_tables
  let _ := @sf_tables_to_region48
  let _ := @sf_alloc_zero_u64s_ok
  let _ := @sfCanonΓL1_has_dec_levels_inv
  let _ := @sfCanonΓL1_has_dec_exprs_sort_inv
  let _ := @sfCanonΓL1_has_decode_file_ok_defn_gen
  let _ := @sf_decode_defP0
  trivial

#assert_std3 lkSfFullWpDefP0Decode_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDefP0Decode
