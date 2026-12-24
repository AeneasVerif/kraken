/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue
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
# RO-Guarded `lk_sf_decode_mode_v_blob` WP on `lkDecodeModelRo` (`SingleFile/UnivV2DecMvRoBlob`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`) RO-disjoint lift of `UnivDecodeHelpersWp9.lk_sf_decode_mode_v_blob_univ_wp`
propagating `drNotInRo roMem` from `lkDecodeModelRo roMem` directly into every cursor/table
call site (`lk_sf_cur_{u32,u64}`, `lk_sf_dec_{names,levels,exprs,mode_v_spec}`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoBlob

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DecMvRoBlob leaked arch imports: {arch.toList}"

public section

/-- RO-guarded `lk_sf_cur_u32` spec requiring `drNotInRo roMem c 32`. -/
@[expose] def drBlobCurU32Spec (roMem : Mem 64) : Spec [i64] [i32] :=
  fun (c, ()) m Q X => drNotInRo roMem c 32 ∧ univCurU32Spec (c, ()) m Q X

/-- RO-guarded `lk_sf_cur_u64` spec requiring `drNotInRo roMem c 32`. -/
@[expose] def drBlobCurU64Spec (roMem : Mem 64) : Spec [i64] [i64] :=
  fun (c, ()) m Q X => drNotInRo roMem c 32 ∧ univCurU64Spec (c, ()) m Q X

/-- RO-guarded `lk_sf_dec_names` spec requiring `drNotInRo` on cursor and names array. -/
@[expose] def drBlobDecNamesSpec (roMem : Mem 64) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, c, names, nn, ()) m Q X =>
    drNotInRo roMem c 32 ∧ drNotInRo roMem names (nn.toNat * 8) ∧
    univDecNamesSpec (lkDecodeModelRo roMem) (rt, c, names, nn, ()) m Q X

/-- RO-guarded `lk_sf_dec_levels` spec carrying `drCallPreGuard`-compatible table guards. -/
@[expose] def drBlobDecLevelsSpec (roMem : Mem 64) : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q X =>
    drNotInRo roMem c 32 ∧ drNotInRo roMem tbl 48 ∧
    (∀ lv nlv, loadVal m i64 (tbl + 16#64) = some lv → loadVal m i64 (tbl + 24#64) = some nlv →
      drNotInRo roMem lv (nlv.toNat * 8)) ∧
    univDecLevelsSpec (lkDecodeModelRo roMem) (rt, c, tbl, ()) m Q X

/-- RO-guarded `lk_sf_dec_exprs` spec carrying `drCallPreGuard`-compatible table guards. -/
@[expose] def drBlobDecExprsSpec (roMem : Mem 64) : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q X =>
    drNotInRo roMem c 32 ∧ drNotInRo roMem tbl 48 ∧
    (∀ ex nex, loadVal m i64 (tbl + 32#64) = some ex → loadVal m i64 (tbl + 40#64) = some nex →
      drNotInRo roMem ex (nex.toNat * 8)) ∧
    univDecExprsSpec (lkDecodeModelRo roMem) (rt, c, tbl, ()) m Q X

/-- RO-guarded `lk_sf_dec_mode_v_spec` spec carrying `drCallPreGuard`-compatible table guards. -/
@[expose] def drBlobDecMvSpec (roMem : Mem 64) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, c, tbl, mv, np, ()) m Q X =>
    drNotInRo roMem c 32 ∧ drNotInRo roMem mv 72 ∧
    (∀ nm nn, loadVal m i64 tbl = some nm → loadVal m i64 (tbl + 8#64) = some nn →
      drNotInRo roMem nm (nn.toNat * 8)) ∧
    (∀ ex nex, loadVal m i64 (tbl + 32#64) = some ex → loadVal m i64 (tbl + 40#64) = some nex →
      drNotInRo roMem ex (nex.toNat * 8)) ∧
    univDecModeVSpecSpec (lkDecodeModelRo roMem) (rt, c, tbl, mv, np, ()) m Q X

end

private theorem drBlobCurU32Spec_mono (roMem : Mem 64) : SfSpecMono (drBlobCurU32Spec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2⟩ imp => ⟨h1, univCurU32Spec_mono _ _ _ _ _ _ h2 imp⟩

private theorem drBlobCurU64Spec_mono (roMem : Mem 64) : SfSpecMono (drBlobCurU64Spec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2⟩ imp => ⟨h1, univCurU64Spec_mono _ _ _ _ _ _ h2 imp⟩

private theorem drBlobDecNamesSpec_mono (roMem : Mem 64) :
    SfSpecMono (drBlobDecNamesSpec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2, h3⟩ imp =>
    ⟨h1, h2, univDecNamesSpec_mono (lkDecodeModelRo roMem) _ _ _ _ _ _ h3 imp⟩

private theorem drBlobDecLevelsSpec_mono (roMem : Mem 64) :
    SfSpecMono (drBlobDecLevelsSpec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2, h3, h4⟩ imp =>
    ⟨h1, h2, h3, univDecLevelsSpec_mono (lkDecodeModelRo roMem) _ _ _ _ _ _ h4 imp⟩

private theorem drBlobDecExprsSpec_mono (roMem : Mem 64) :
    SfSpecMono (drBlobDecExprsSpec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2, h3, h4⟩ imp =>
    ⟨h1, h2, h3, univDecExprsSpec_mono (lkDecodeModelRo roMem) _ _ _ _ _ _ h4 imp⟩

private theorem drBlobDecMvSpec_mono (roMem : Mem 64) :
    SfSpecMono (drBlobDecMvSpec roMem) :=
  fun _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5⟩ imp =>
    ⟨h1, h2, h3, h4, univDecModeVSpecSpec_mono (lkDecodeModelRo roMem) _ _ _ _ _ _ h5 imp⟩

private theorem dr_optRawArray64_notInRo {roMem : Mem 64} {st : DecodeSt} {p : BitVec 64}
    {n : Nat} {tok : Option Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (optRawArray64 (lkDecodeModelRo roMem) st p (List.replicate n 0#64) tok ⋆ R) m) :
    drNotInRo roMem p (n * 8) := by
  by_cases hn0 : n = 0
  · subst hn0; intro i hi; omega
  · obtain ⟨t, _, _, _, hmA⟩ := optRawArray64_unpack_pos (M := lkDecodeModelRo roMem)
      (xs := List.replicate n 0#64) (by simp; omega) (R := R) hm
    rw [List.length_replicate] at hmA
    exact dr_rawSlack_notInRo (tok := t) (m := m) (by framecalc using hmA)

private theorem dr_load_cell64_sep {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : loadVal m i64 a = some v :=
  loadVal_cell64 hm

private theorem dr_load_tbl_nm {roMem : Mem 64} {tbl np nn lp nl ep ne : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ R) m)
    (hnm : drNotInRo roMem np (nn.toNat * 8)) :
    ∀ nm n0, loadVal m i64 tbl = some nm → loadVal m i64 (tbl + 8#64) = some n0 →
      drNotInRo roMem nm (n0.toNat * 8) := by
  unfold lkSfDecTablesMem at hm
  have h1 : loadVal m i64 tbl = some np := dr_load_cell64_sep (by framecalc using hm)
  have h2 : loadVal m i64 (tbl + 8#64) = some nn := dr_load_cell64_sep (by framecalc using hm)
  intro nm n0 hl1 hl2
  have e1 : nm = np := Option.some.inj (hl1.symm.trans h1)
  have e2 : n0 = nn := Option.some.inj (hl2.symm.trans h2)
  subst e1; subst e2; exact hnm

private theorem dr_load_tbl_lv {roMem : Mem 64} {tbl np nn lp nl ep ne : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ R) m)
    (hlv : drNotInRo roMem lp (nl.toNat * 8)) :
    ∀ lv n0, loadVal m i64 (tbl + 16#64) = some lv → loadVal m i64 (tbl + 24#64) = some n0 →
      drNotInRo roMem lv (n0.toNat * 8) := by
  unfold lkSfDecTablesMem at hm
  have h1 : loadVal m i64 (tbl + 16#64) = some lp := dr_load_cell64_sep (by framecalc using hm)
  have h2 : loadVal m i64 (tbl + 24#64) = some nl := dr_load_cell64_sep (by framecalc using hm)
  intro lv n0 hl1 hl2
  have e1 : lv = lp := Option.some.inj (hl1.symm.trans h1)
  have e2 : n0 = nl := Option.some.inj (hl2.symm.trans h2)
  subst e1; subst e2; exact hlv

private theorem dr_load_tbl_ex {roMem : Mem 64} {tbl np nn lp nl ep ne : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ R) m)
    (hex : drNotInRo roMem ep (ne.toNat * 8)) :
    ∀ ex n0, loadVal m i64 (tbl + 32#64) = some ex → loadVal m i64 (tbl + 40#64) = some n0 →
      drNotInRo roMem ex (n0.toNat * 8) := by
  unfold lkSfDecTablesMem at hm
  have h1 : loadVal m i64 (tbl + 32#64) = some ep := dr_load_cell64_sep (by framecalc using hm)
  have h2 : loadVal m i64 (tbl + 40#64) = some ne := dr_load_cell64_sep (by framecalc using hm)
  intro ex n0 hl1 hl2
  have e1 : ex = ep := Option.some.inj (hl1.symm.trans h1)
  have e2 : n0 = ne := Option.some.inj (hl2.symm.trans h2)
  subst e1; subst e2; exact hex

private theorem univDecU64_of_take8 {bs : List UInt8} {v : Nat} {rem : List UInt8}
    (h8 : 8 ≤ bs.length) (h : univDecU64 (bs.take 8) = some (v, rem)) :
    univDecU64 bs = some (v, bs.drop 8) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, tl⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at h8)
  simp [univDecU64] at h ⊢; exact h.1

private theorem univDecodeModeVBlobPure_of_parts {bs : List UInt8}
    {totalLen nNames nLevels nExprs nPins pos7 pos8 pos9 pos10 pos11 : Nat}
    {names : Array LkName} {levels : Array LkLevel} {exprs : Array LkExpr} {mvM : UnivModeVBlob}
    (h32 : 32 ≤ totalLen) (hmax : totalLen ≤ 16777216) (htlLe : totalLen ≤ bs.length)
    (hu64 : univDecU64 bs = some (totalLen, bs.drop 8))
    (hmag : univDecU32 ((bs.take totalLen).drop 8) =
      some (univMagicLkmv, (bs.take totalLen).drop 12))
    (hnn : univDecU32 ((bs.take totalLen).drop 12) = some (nNames, (bs.take totalLen).drop 16))
    (hnl : univDecU32 ((bs.take totalLen).drop 16) = some (nLevels, (bs.take totalLen).drop 20))
    (hne : univDecU32 ((bs.take totalLen).drop 20) = some (nExprs, (bs.take totalLen).drop 24))
    (hnp : univDecU32 ((bs.take totalLen).drop 24) = some (nPins, (bs.take totalLen).drop 28))
    (hres : univDecU32 ((bs.take totalLen).drop 28) = some (0, (bs.take totalLen).drop pos7))
    (hbn : nNames ≤ 65536) (hbl : nLevels ≤ 65536) (hbe : nExprs ≤ 65536)
    (hbp1 : 1 ≤ nPins) (hbp2 : nPins ≤ 256)
    (hdN : univDecNamesAux nNames #[] ((bs.take totalLen).drop pos7) =
      some (names, (bs.take totalLen).drop pos8))
    (hdL : univDecLevelsAux names nLevels #[] ((bs.take totalLen).drop pos8) =
      some (levels, (bs.take totalLen).drop pos9))
    (hdE : univDecExprsAux names levels nExprs #[] ((bs.take totalLen).drop pos9) =
      some (exprs, (bs.take totalLen).drop pos10))
    (hdM : univDecModeVSpec names exprs nPins ((bs.take totalLen).drop pos10) =
      some (mvM, (bs.take totalLen).drop pos11))
    (hEnd : pos11 = totalLen) :
    univDecodeModeVBlobPure bs = some mvM := by
  dsimp only [univDecodeModeVBlobPure, bind, Option.bind]
  rw [hu64]; dsimp only
  have hc1 : (totalLen < 32 || totalLen > 16777216 || bs.length < totalLen) = false := by
    simp; omega
  rw [ite_eq_right (by rw [hc1]; decide)]
  rw [hmag]; dsimp only; rw [hnn]; dsimp only; rw [hnl]; dsimp only
  rw [hne]; dsimp only; rw [hnp]; dsimp only; rw [hres]; dsimp only
  have hc2 : (univMagicLkmv != univMagicLkmv || (0 : Nat) != 0 || nNames > 65536 ||
      nLevels > 65536 || nExprs > 65536 || nPins == 0 || nPins > 256) = false := by
    simp; omega
  rw [ite_eq_right (by rw [hc2]; decide)]
  rw [hdN]; dsimp only; rw [hdL]; dsimp only; rw [hdE]; dsimp only; rw [hdM]; dsimp only
  subst pos11
  have hnil : ((bs.take totalLen).drop totalLen) = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_take_of_le htlLe]; exact Nat.le_refl _)
  rw [hnil]; rfl

private structure DecMvCtx (M : DecodeModel) (rt mvPtr outMv : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) where
  hrt : rt ≠ 0#64
  hmv : mvPtr ≠ 0#64
  hout : outMv ≠ 0#64
  bs : List UInt8
  st : M.St
  roots : Bag
  mvPad : BitVec 32
  R : Mem 64 → Prop
  h8 : 8 ≤ bs.length
  hfit : bs.length < 2 ^ 64
  htlBound : ∀ totalLen rest, univDecU64 bs = some (totalLen, rest) →
    32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ bs.length
  hm : (M.inv rt st roots ⋆ bytes mvPtr bs ⋆
    sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ R) m
  herr : ∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
    rc ≠ 0#32 → M.PreservesRoots st st' roots →
    (M.inv rt st' (bagAdd extra roots) ⋆ bytes mvPtr bs ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ R) m' →
    Q (rc, ()) m'
  hok : ∀ (st' : M.St) (extra : Bag) (rsl ev ro pm cw cs pins np : BitVec 64)
    (pes : List PinEntryTuple) (tokP : M.RawTok) (mvM : UnivModeVBlob) (m' : Mem 64),
    M.PreservesRoots st st' roots →
    univDecodeModeVBlobPure bs = some mvM →
    1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧ pes.length = np.toNat ∧
    M.rawLive st' pins (np.toNat * 32) tokP ∧
    ModeVBlobDen M st' rsl ev ro pm cw cs pes mvM →
    (M.inv rt st' (bagAdd extra (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
      (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
        (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
          roots)))))))) ⋆
      bytes mvPtr bs ⋆
      sfModeVSpecMem outMv rsl ev ro pm cw cs pins np 1#32 mvPad ⋆
      univPinArrayMem pins pes ⋆ M.rawSlack pins (np.toNat * 32) tokP ⋆ R) m' →
    Q (0#32, ()) m'

private def mvHasValidHeader (bs : List UInt8) : Prop :=
  ∃ totalLen nNames nLevels nExprs nPins,
    32 ≤ totalLen ∧ totalLen ≤ 16777216 ∧ totalLen ≤ bs.length ∧
    univDecU64 bs = some (totalLen, bs.drop 8) ∧
    univDecU32 ((bs.take totalLen).drop 8) = some (univMagicLkmv, (bs.take totalLen).drop 12) ∧
    univDecU32 ((bs.take totalLen).drop 12) = some (nNames, (bs.take totalLen).drop 16) ∧
    univDecU32 ((bs.take totalLen).drop 16) = some (nLevels, (bs.take totalLen).drop 20) ∧
    univDecU32 ((bs.take totalLen).drop 20) = some (nExprs, (bs.take totalLen).drop 24) ∧
    univDecU32 ((bs.take totalLen).drop 24) = some (nPins, (bs.take totalLen).drop 28) ∧
    univDecU32 ((bs.take totalLen).drop 28) = some (0, (bs.take totalLen).drop 32) ∧
    nNames ≤ 65536 ∧ nLevels ≤ 65536 ∧ nExprs ≤ 65536 ∧ 1 ≤ nPins ∧ nPins ≤ 256

private theorem optRawArray64_rawLive_of_ne_zero {M : DecodeModel} {st : M.St} {p : BitVec 64}
    {n : Nat} {tok : Option M.RawTok} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (optRawArray64 M st p (List.replicate n 0#64) tok ⋆ R) m) (hpNe : p ≠ 0#64) :
    ∃ t, M.rawLive st p (n * 8) t := by
  by_cases hn0 : n = 0
  · subst hn0; unfold optRawArray64 at hm; simp only [List.length_replicate, ite_true] at hm
    rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨h0, _⟩, _⟩; exact absurd h0 hpNe
  · obtain ⟨t, _, _, hl, _⟩ := optRawArray64_unpack_pos (xs := List.replicate n 0#64)
      (by simp; omega) (R := R) hm
    rw [List.length_replicate] at hl; exact ⟨t, hl⟩

private theorem decode_mv_unpack3 {M : DecodeModel} {st : M.St}
    {np lp ep : BitVec 64} {nn nl ne : Nat} {tokN tokL tokE : Option M.RawTok}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (optRawArray64 M st np (List.replicate nn 0#64) tokN ⋆
      optRawArray64 M st lp (List.replicate nl 0#64) tokL ⋆
      optRawArray64 M st ep (List.replicate ne 0#64) tokE ⋆ R) m) :
    ∃ (PN PL PE : Mem 64 → Prop),
      (array64 np (List.replicate nn 0#64) ⋆ PN ⋆ array64 lp (List.replicate nl 0#64) ⋆ PL ⋆
       array64 ep (List.replicate ne 0#64) ⋆ PE ⋆ R) m ∧
      (∀ st' xs' F m', xs'.length = nn →
        (∀ t, M.rawLive st np (nn * 8) t → M.rawLive st' np (nn * 8) t) →
        (array64 np xs' ⋆ PN ⋆ F) m' → (optRawArray64 M st' np xs' tokN ⋆ F) m') ∧
      (∀ st' xs' F m', xs'.length = nl →
        (∀ t, M.rawLive st lp (nl * 8) t → M.rawLive st' lp (nl * 8) t) →
        (array64 lp xs' ⋆ PL ⋆ F) m' → (optRawArray64 M st' lp xs' tokL ⋆ F) m') ∧
      (∀ st' xs' F m', xs'.length = ne →
        (∀ t, M.rawLive st ep (ne * 8) t → M.rawLive st' ep (ne * 8) t) →
        (array64 ep xs' ⋆ PE ⋆ F) m' → (optRawArray64 M st' ep xs' tokE ⋆ F) m') := by
  obtain ⟨PN, h1, hpN⟩ := optRawArray64_to_array64 (m := m)
    (R := optRawArray64 M st lp (List.replicate nl 0#64) tokL ⋆
      optRawArray64 M st ep (List.replicate ne 0#64) tokE ⋆ R) (by framecalc using hm)
  obtain ⟨PL, h2, hpL⟩ := optRawArray64_to_array64 (m := m)
    (R := array64 np (List.replicate nn 0#64) ⋆ PN ⋆
      optRawArray64 M st ep (List.replicate ne 0#64) tokE ⋆ R) (by framecalc using h1)
  obtain ⟨PE, h3, hpE⟩ := optRawArray64_to_array64 (m := m)
    (R := array64 np (List.replicate nn 0#64) ⋆ PN ⋆
      array64 lp (List.replicate nl 0#64) ⋆ PL ⋆ R) (by framecalc using h2)
  refine ⟨PN, PL, PE, by framecalc using h3,
    fun s x F mx hx hl h => hpN s x F mx (by rw [List.length_replicate]; exact hx)
      (by rw [List.length_replicate]; exact hl) h,
    fun s x F mx hx hl h => hpL s x F mx (by rw [List.length_replicate]; exact hx)
      (by rw [List.length_replicate]; exact hl) h,
    fun s x F mx hx hl h => hpE s x F mx (by rw [List.length_replicate]; exact hx)
      (by rw [List.length_replicate]; exact hl) h⟩

private theorem decode_mv_free_st_cps {M : DecodeModel}
    {rt mvPtr stRaw np nn lp nl ep ne lenCur : BitVec 64}
    {pos : Nat} {err : BitVec 32} {rc : BitVec 32}
    {st0 stF : M.St} {roots : Bag} {tokSt : M.RawTok} {F : Mem 64 → Prop} {mF : Mem 64}
    {Q : Post [i32]}
    (hpF : M.PreservesRoots st0 stF roots)
    (hliveStF : M.rawLive stF stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ stRaw)
    (hmF : (M.inv rt stF roots ⋆ sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) err 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆ F) mF)
    (hk : ∀ (st' : M.St) (m' : Mem 64),
      M.PreservesRoots st0 st' roots → (M.inv rt st' roots ⋆ F) m' → Q (rc, ()) m') :
    sfCps (mheapFreeObjSpec M) (rt, stRaw, ()) (fun () m' => Q (rc, ()) m') mF := by
  have hreg := cursor_tables_to_region80 (p := stRaw) (m := mF)
    (R := M.inv rt stF roots ⋆ M.rawSlack stRaw 80 tokSt ⋆ F) (by framecalc using hmF)
  refine ⟨stF, roots, 80, tokSt, F, hliveStF, by framecalc using hreg, fun st' m' hp' hm' => ?_⟩
  exact hk st' m'
    ⟨fun q v hq hd => hp'.1 q v hq (hpF.1 q v hq hd),
     fun q sz tk hl => hp'.2 q sz tk (hneSt q sz tk hl) (hpF.2 q sz tk hl)⟩ hm'

private theorem decode_mv_free3_and_st_cps {M : DecodeModel}
    {rt mvPtr stRaw np nn lp nl ep ne lenCur : BitVec 64}
    {pos : Nat} {err : BitVec 32}
    {st st0 : M.St} {roots restExtra : Bag}
    {nps lps eps : List (BitVec 64)} {tokSt : M.RawTok} {tokN tokL tokE : Option M.RawTok}
    {F : Mem 64 → Prop} {m0 : Mem 64} {K : Mem 64 → Prop}
    (hrt : rt ≠ 0#64)
    (hlenN : nps.length = nn.toNat) (hlenL : lps.length = nl.toNat) (hlenE : eps.length = ne.toNat)
    (hfitN : nn.toNat * 8 < 2 ^ 64) (hfitL : nl.toNat * 8 < 2 ^ 64) (hfitE : ne.toNat * 8 < 2 ^ 64)
    (hp0 : M.PreservesRoots st st0 roots)
    (hliveSt : M.rawLive st0 stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st q sz tk → q ≠ stRaw)
    (hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ np)
    (hneL : lp ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ lp)
    (hneE : ep ≠ 0#64 → ∀ q sz tk, M.rawLive st q sz tk → q ≠ ep)
    (hdisjStN : np ≠ 0#64 → stRaw ≠ np) (hdisjStL : lp ≠ 0#64 → stRaw ≠ lp)
    (hdisjStE : ep ≠ 0#64 → stRaw ≠ ep) (hdisjNL : np ≠ 0#64 → lp ≠ 0#64 → np ≠ lp)
    (hdisjNE : np ≠ 0#64 → ep ≠ 0#64 → np ≠ ep) (hdisjLE : lp ≠ 0#64 → ep ≠ 0#64 → lp ≠ ep)
    (hm0 : (M.inv rt st0 (bagAdd (bagOfNzList eps) (bagAdd (bagOfNzList lps)
        (bagAdd (bagOfNzList nps) (bagAdd restExtra roots)))) ⋆
      sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) err 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
      optRawArray64 M st0 np nps tokN ⋆ optRawArray64 M st0 lp lps tokL ⋆
      optRawArray64 M st0 ep eps tokE ⋆ F) m0)
    (hk : ∀ (stF : M.St) (exF : Bag) (mF : Mem 64),
      M.PreservesRoots st stF roots →
      (∀ q v, 0 < restExtra q → M.den st0 q v → M.den stF q v) →
      (∀ q sz tk, q ≠ stRaw → (np ≠ 0#64 → q ≠ np) → (lp ≠ 0#64 → q ≠ lp) →
        (ep ≠ 0#64 → q ≠ ep) → M.rawLive st0 q sz tk → M.rawLive stF q sz tk) →
      (M.inv rt stF (bagAdd exF (bagAdd restExtra roots)) ⋆ F) mF → K mF) :
    sfCps (univFreeObjArraySpec M) (rt, ep, ne, ()) (fun () m1 =>
      (∃ Rl, (cell64 (stRaw + 48#64) lp ⋆ Rl) m1) ∧
      sfCps (univFreeObjArraySpec M) (rt, lp, nl, ()) (fun () m2 =>
        (∃ Rn, (cell64 (stRaw + 32#64) np ⋆ Rn) m2) ∧
        sfCps (univFreeObjArraySpec M) (rt, np, nn, ()) (fun () m3 =>
          sfCps (mheapFreeObjSpec M) (rt, stRaw, ()) (fun () m4 => K m4) m3) m2) m1) m0 := by
  refine ⟨hrt, hfitE, st0, eps, tokE,
    bagAdd (bagOfNzList lps) (bagAdd (bagOfNzList nps) (bagAdd restExtra roots)),
    sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) err 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
      optRawArray64 M st0 np nps tokN ⋆ optRawArray64 M st0 lp lps tokL ⋆ F,
    hlenE, by framecalc using hm0, fun st1 ex1 m1 hp1 hz1 hm1 => ?_⟩
  have hlSt1 := rawLive_of_free_opt hp1 hz1 hdisjStE hliveSt
  have hm1a := optRawArray64_preserve_free_opt hp1 hz1 hdisjLE (m := m1) (by framecalc using hm1)
  have hm1' := optRawArray64_preserve_free_opt hp1 hz1 hdisjNE (m := m1) (by framecalc using hm1a)
  refine ⟨⟨_, by
    unfold lkSfDecTablesMem at hm1'
    have hA : stRaw + 32#64 + 16#64 = stRaw + 48#64 := by rw [BitVec.add_assoc]; rfl
    rw [hA] at hm1'; framecalc using hm1'⟩, ?_⟩
  have hsw1 : bagAdd ex1 (bagAdd (bagOfNzList lps) (bagAdd (bagOfNzList nps)
      (bagAdd restExtra roots))) =
      bagAdd (bagOfNzList lps) (bagAdd ex1 (bagAdd (bagOfNzList nps)
        (bagAdd restExtra roots))) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hsw1] at hm1'
  refine ⟨hrt, hfitL, st1, lps, tokL,
    bagAdd ex1 (bagAdd (bagOfNzList nps) (bagAdd restExtra roots)),
    sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) err 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
      optRawArray64 M st1 np nps tokN ⋆ F,
    hlenL, by framecalc using hm1', fun st2 ex2 m2 hp2 hz2 hm2 => ?_⟩
  have hlSt2 := rawLive_of_free_opt hp2 hz2 hdisjStL hlSt1
  have hm2' := optRawArray64_preserve_free_opt hp2 hz2 hdisjNL (m := m2) (by framecalc using hm2)
  refine ⟨⟨_, by unfold lkSfDecTablesMem at hm2'; framecalc using hm2'⟩, ?_⟩
  have hsw2 : bagAdd ex2 (bagAdd ex1 (bagAdd (bagOfNzList nps) (bagAdd restExtra roots))) =
      bagAdd (bagOfNzList nps) (bagAdd (bagAdd ex2 ex1) (bagAdd restExtra roots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hsw2] at hm2'
  refine ⟨hrt, hfitN, st2, nps, tokN, bagAdd (bagAdd ex2 ex1) (bagAdd restExtra roots),
    sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) err 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆ F,
    hlenN, by framecalc using hm2', fun st3 ex3 m3 hp3 hz3 hm3 => ?_⟩
  have hlSt3 := rawLive_of_free_opt hp3 hz3 hdisjStN hlSt2
  rw [← bagAdd_assoc] at hm3
  have hreg := cursor_tables_to_region80 (p := stRaw) (m := m3)
    (R := M.inv rt st3 (bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd restExtra roots)) ⋆
      M.rawSlack stRaw 80 tokSt ⋆ F) (by framecalc using hm3)
  refine ⟨st3, bagAdd (bagAdd ex3 (bagAdd ex2 ex1)) (bagAdd restExtra roots), 80, tokSt, F,
    hlSt3, by framecalc using hreg, fun st4 m4 hp4 hm4 => ?_⟩
  exact hk st4 (bagAdd ex3 (bagAdd ex2 ex1)) m4
    ⟨fun q v hq hd =>
        hp4.1 q v (bagAdd_pos_right (bagAdd_pos_right hq))
          (hp3.1 q v (bagAdd_pos_right (bagAdd_pos_right hq))
            (hp2.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
              (hp1.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
                (hp0.1 q v hq hd)))),
     fun q sz tk hl =>
        let h1 := rawLive_of_free_opt hp1 hz1 (fun hne => hneE hne q sz tk hl) (hp0.2 q sz tk hl)
        let h2 := rawLive_of_free_opt hp2 hz2 (fun hne => hneL hne q sz tk hl) h1
        let h3 := rawLive_of_free_opt hp3 hz3 (fun hne => hneN hne q sz tk hl) h2
        hp4.2 q sz tk (hneSt q sz tk hl) h3⟩
    (fun q v hq hd =>
      hp4.1 q v (bagAdd_pos_right (bagAdd_pos_left hq))
        (hp3.1 q v (bagAdd_pos_right (bagAdd_pos_left hq))
          (hp2.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))
            (hp1.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) hd))))
    (fun q sz tk hst hnp hlp hep hl =>
      let h1 := rawLive_of_free_opt hp1 hz1 hep hl
      let h2 := rawLive_of_free_opt hp2 hz2 hlp h1
      let h3 := rawLive_of_free_opt hp3 hz3 hnp h2
      hp4.2 q sz tk hst h3)
    hm4

/-! ## 3. Post-Allocation Pipeline (`dec_mv_post_alloc_wp`) -/

private abbrev decMvPostAllocExpr (rt outMv stRaw nn nl ne np : BitVec 64) :
    Expr Val Cont [i32] :=
  Expr.load i64 (Arg.var (stRaw + 32#64)) fun ld =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_sf_dec_names"
      (Arg.var rt, Arg.var stRaw, Arg.var ld, Arg.var nn, ()) fun p47 =>
      Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p48 =>
        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p49 =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p50 =>
            Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p51 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var stRaw, Arg.imm (t := i64) 24, ()) } fun p52 =>
                Expr.load i32 (Arg.var p52.fst) fun ld =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (stRaw + 32#64), Arg.imm (t := i64) 32, ()) } fun p53 =>
                    Expr.load i64 (Arg.var p53.fst) fun ld1 =>
                      Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                        (Arg.var rt, Arg.var ld1, Arg.var ne, ()) fun _ =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (stRaw + 32#64), Arg.imm (t := i64) 16, ()) }
                          fun p55 =>
                          Expr.load i64 (Arg.var p55.fst) fun ld2 =>
                            Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                              (Arg.var rt, Arg.var ld2, Arg.var nl, ()) fun _ =>
                              Expr.load i64 (Arg.var (stRaw + 32#64)) fun ld3 =>
                                Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                                  (Arg.var rt, Arg.var ld3, Arg.var nn, ()) fun _ =>
                                  Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                    (Arg.var rt, Arg.var stRaw, ()) fun _ =>
                                    Expr.let_
                                      { sig := [i32, i32],
                                        code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                        args := (Arg.var p51.fst, Arg.imm (t := i32) 0, ()) }
                                      fun p =>
                                      Expr.jnz (Arg.var p.fst)
                                        (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons
                                          (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
                                          fun Js => Expr.let_
                                            { sig := [i32, i32],
                                              code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                              args := (Arg.var ld, Arg.imm (t := i32) 2, ()) }
                                            fun p => Expr.jnz (Arg.var p.fst)
                                              (Expr.jump Js.fst (Arg.imm (t := i32) 15, ()))
                                              (Expr.jump Js.fst (Arg.imm (t := i32) 13, ())))
                                        (Expr.ret (Arg.imm (t := i32) 0, ()))) Blocks.nil)
              fun Js => Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                  args := (Arg.var p50.fst, Arg.imm (t := i32) 0, ()) } fun p51 =>
                Expr.jnz (Arg.var p51.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var stRaw, Arg.imm (t := i64) 16, ()) } fun p52 =>
                    Expr.load i64 (Arg.var p52.fst) fun ld =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var stRaw, Arg.imm (t := i64) 8, ()) } fun p53 =>
                        Expr.load i64 (Arg.var p53.fst) fun ld1 =>
                          Expr.let_
                            { sig := [i64, i64],
                              code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
                              args := (Arg.var ld, Arg.var ld1, ()) } fun p54 =>
                            Expr.jnz (Arg.var p54.fst)
                              (Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var stRaw, Arg.imm (t := i64) 24, ()) } fun p55 =>
                                Expr.store (t := i32) (Arg.imm 1) (Arg.var p55.fst)
                                  (Expr.call (as := [i64, i64]) (bs := [])
                                    "lk_sf_free_mode_v_spec" (Arg.var rt, Arg.var outMv, ())
                                    fun _ => Expr.jump Js.fst (Arg.imm (t := i32) 0, ())))
                              (Expr.jump Js.fst (Arg.var p50.fst, ())))
                  (Expr.jump Js.fst (Arg.var p50.fst, ()))) Blocks.nil)
            fun Js => Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                args := (Arg.var p49.fst, Arg.imm (t := i32) 0, ()) } fun p50 =>
              Expr.jnz (Arg.var p50.fst)
                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i32])
                  "lk_sf_dec_mode_v_spec"
                  (Arg.var rt, Arg.var stRaw, Arg.var (stRaw + 32#64),
                    Arg.var outMv, Arg.var np, ())
                  fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                (Expr.jump Js.fst (Arg.var p49.fst, ()))) Blocks.nil)
          fun Js => Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
              args := (Arg.var p48.fst, Arg.imm (t := i32) 0, ()) } fun p49 =>
            Expr.jnz (Arg.var p49.fst)
              (Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_sf_dec_exprs"
                (Arg.var rt, Arg.var stRaw, Arg.var (stRaw + 32#64), ()) fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ()))
              (Expr.jump Js.fst (Arg.var p48.fst, ()))) Blocks.nil)
        fun Js => Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
            args := (Arg.var p47.fst, Arg.imm (t := i32) 0, ()) } fun p48 =>
          Expr.jnz (Arg.var p48.fst)
            (Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_sf_dec_levels"
              (Arg.var rt, Arg.var stRaw, Arg.var (stRaw + 32#64), ()) fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ()))
            (Expr.jump Js.fst (Arg.var p47.fst, ()))

private structure DecMvPostCtx (M : DecodeModel) (rt mvPtr outMv stRaw : BitVec 64)
    (namesPtr levelsPtr exprsPtr nn nl ne np : BitVec 64)
    (totalLen pos7 : Nat) (tokSt : M.RawTok) (tokN tokL tokE : Option M.RawTok)
    (m0 mE : Mem 64) (Q : Post [i32]) (E : DecMvCtx M rt mvPtr outMv m0 Q) where
  stE : M.St
  h32 : 32 ≤ totalLen
  hmax : totalLen ≤ 16777216
  htlLe : totalLen ≤ E.bs.length
  hpos7 : pos7 ≤ totalLen
  hu64 : univDecU64 E.bs = some (totalLen, E.bs.drop 8)
  hmag : univDecU32 ((E.bs.take totalLen).drop 8) =
    some (univMagicLkmv, (E.bs.take totalLen).drop 12)
  hnn : univDecU32 ((E.bs.take totalLen).drop 12) =
    some (nn.toNat, (E.bs.take totalLen).drop 16)
  hnl : univDecU32 ((E.bs.take totalLen).drop 16) =
    some (nl.toNat, (E.bs.take totalLen).drop 20)
  hne : univDecU32 ((E.bs.take totalLen).drop 20) =
    some (ne.toNat, (E.bs.take totalLen).drop 24)
  hnp : univDecU32 ((E.bs.take totalLen).drop 24) =
    some (np.toNat, (E.bs.take totalLen).drop 28)
  hres : univDecU32 ((E.bs.take totalLen).drop 28) =
    some (0, (E.bs.take totalLen).drop pos7)
  hbn : nn.toNat ≤ 65536
  hbl : nl.toNat ≤ 65536
  hbe : ne.toNat ≤ 65536
  hbp1 : 1 ≤ np.toNat
  hbp2 : np.toNat ≤ 256
  hp0E : M.PreservesRoots E.st stE E.roots
  hliveSt : M.rawLive stE stRaw 80 tokSt
  hneSt : ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ stRaw
  hneN : namesPtr ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ namesPtr
  hneL : levelsPtr ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ levelsPtr
  hneE : exprsPtr ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ exprsPtr
  hdisjStN : namesPtr ≠ 0#64 → stRaw ≠ namesPtr
  hdisjStL : levelsPtr ≠ 0#64 → stRaw ≠ levelsPtr
  hdisjStE : exprsPtr ≠ 0#64 → stRaw ≠ exprsPtr
  hdisjNL : namesPtr ≠ 0#64 → levelsPtr ≠ 0#64 → namesPtr ≠ levelsPtr
  hdisjNE : namesPtr ≠ 0#64 → exprsPtr ≠ 0#64 → namesPtr ≠ exprsPtr
  hdisjLE : levelsPtr ≠ 0#64 → exprsPtr ≠ 0#64 → levelsPtr ≠ exprsPtr
  hm : (M.inv rt stE E.roots ⋆
    sfCursorMem stRaw mvPtr (BitVec.ofNat 64 totalLen) (BitVec.ofNat 64 pos7) 0#32 0#32 ⋆
    bytes mvPtr (E.bs.take totalLen) ⋆
    bytes (mvPtr + BitVec.ofNat 64 totalLen) (E.bs.drop totalLen) ⋆
    lkSfDecTablesMem (stRaw + 32#64) namesPtr nn levelsPtr nl exprsPtr ne ⋆
    M.rawSlack stRaw 80 tokSt ⋆
    optRawArray64 M stE namesPtr (List.replicate nn.toNat 0#64) tokN ⋆
    optRawArray64 M stE levelsPtr (List.replicate nl.toNat 0#64) tokL ⋆
    optRawArray64 M stE exprsPtr (List.replicate ne.toNat 0#64) tokE ⋆
    sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 E.mvPad ⋆ E.R) mE

private def decMvArrMem (M : DecodeModel) (rt mvPtr stRaw np nn lp nl ep ne : BitVec 64)
    (bs : List UInt8) (totalLen : Nat) (tokSt : M.RawTok) (PN PL PE R : Mem 64 → Prop)
    (st : M.St) (roots : Bag) (pos : Nat) (err : BitVec 32)
    (nps lps eps : List (BitVec 64)) (Fmv : Mem 64 → Prop) : Mem 64 → Prop :=
  M.inv rt st roots ⋆
  sfCursorMem stRaw mvPtr (BitVec.ofNat 64 totalLen) (BitVec.ofNat 64 pos) err 0#32 ⋆
  bytes mvPtr (bs.take totalLen) ⋆
  bytes (mvPtr + BitVec.ofNat 64 totalLen) (bs.drop totalLen) ⋆
  lkSfDecTablesMem (stRaw + 32#64) np nn lp nl ep ne ⋆
  M.rawSlack stRaw 80 tokSt ⋆ array64 np nps ⋆ PN ⋆ array64 lp lps ⋆ PL ⋆
  array64 ep eps ⋆ PE ⋆ Fmv ⋆ R

private theorem modeVBlobDen_of_den {M : DecodeModel} {st st' : M.St}
    {rsl ev ro pm cw cs : BitVec 64} {entries : List PinEntryTuple} {mv : UnivModeVBlob}
    (h : ModeVBlobDen M st rsl ev ro pm cw cs entries mv)
    (hden : ∀ q v, 0 < bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
      (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
        (bagOfPins (entries.map fun e => (e.1, e.2.1)))))))) q →
      M.den st q v → M.den st' q v) :
    ModeVBlobDen M st' rsl ev ro pm cw cs entries mv := by
  have optP : ∀ {α : Type} {p : BitVec 64} {v : Option α} {toVal : α → LkDecVal},
      OptDen M st p v toVal → (p ≠ 0#64 → ∀ w, M.den st p w → M.den st' p w) →
      OptDen M st' p v toVal := fun {α p v toVal} ho hp => by
    cases v with
    | none => exact ho
    | some a => exact ⟨ho.1, hp ho.1 _ ho.2⟩
  refine ⟨optP h.1 fun hne w hw => hden _ w (by
      rw [bagOfOpt_ne_zero hne]; exact bagAdd_pos_left (bagSingle_pos _)) hw,
    optP h.2.1 fun hne w hw => hden _ w (by
      rw [bagOfOpt_ne_zero hne]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))) hw,
    optP h.2.2.1 fun hne w hw => hden _ w (by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))) hw,
    optP h.2.2.2.1 fun hne w hw => hden _ w (by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_left (bagSingle_pos _))))) hw,
    optP h.2.2.2.2.1 fun hne w hw => hden _ w (by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_left (bagSingle_pos _)))))) hw,
    optP h.2.2.2.2.2.1 fun hne w hw => hden _ w (by
      rw [bagOfOpt_ne_zero hne]
      exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))))))) hw,
    ⟨h.2.2.2.2.2.2.1, fun i hi1 hi2 => by
      have ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.2.2.2.2.2.2.2 i hi1 hi2
      have ⟨hp1, hp2⟩ := bagOfPins_pos_of_getElem hi1
      exact ⟨a1, a2, a3, a4,
        hden _ _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_right (hp1 a1))))))) a5,
        hden _ _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_right (hp2 a2))))))) a6, a7⟩⟩⟩

private theorem dec_mv_post_alloc_wp {roMem : Mem 64} {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" (mheapFreeObjSpec (lkDecodeModelRo roMem)))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec (lkDecodeModelRo roMem)))
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec (lkDecodeModelRo roMem)))
    (hDecNames : Γ.Has "lk_sf_dec_names" (drBlobDecNamesSpec roMem))
    (hDecLevels : Γ.Has "lk_sf_dec_levels" (drBlobDecLevelsSpec roMem))
    (hDecExprs : Γ.Has "lk_sf_dec_exprs" (drBlobDecExprsSpec roMem))
    (hDecMv : Γ.Has "lk_sf_dec_mode_v_spec" (drBlobDecMvSpec roMem))
    {rt mvPtr outMv stRaw namesPtr levelsPtr exprsPtr nn nl ne np : BitVec 64}
    {totalLen pos7 : Nat} {tokSt : (lkDecodeModelRo roMem).RawTok}
    {tokN tokL tokE : Option (lkDecodeModelRo roMem).RawTok}
    {m0 mE : Mem 64} {Q : Post [i32]} {X : XPost}
    (houtRo : drNotInRo roMem outMv 72)
    (E : DecMvCtx (lkDecodeModelRo roMem) rt mvPtr outMv m0 Q)
    (S : DecMvPostCtx (lkDecodeModelRo roMem) rt mvPtr outMv stRaw namesPtr levelsPtr exprsPtr
      nn nl ne np totalLen pos7 tokSt tokN tokL tokE m0 mE Q E) :
    wp Γ Q X (decMvPostAllocExpr rt outMv stRaw nn nl ne np) mE := by
  let M := lkDecodeModelRo roMem
  have hstRo : drNotInRo roMem stRaw 80 :=
    dr_rawSlack_notInRo (tok := tokSt) (m := mE) (by have hmS := S.hm; framecalc using hmS)
  have hcRo : drNotInRo roMem stRaw 32 := fun i hi => hstRo i (by omega)
  have htblRo : drNotInRo roMem (stRaw + 32#64) 48 :=
    dr_notInRo_shift (off := 32) (n := 48) hstRo (by decide)
  have hbn := S.hbn; have hbl := S.hbl; have hbe := S.hbe
  have hbp1 := S.hbp1; have hbp2 := S.hbp2; have htlLe := S.htlLe; have hmax := S.hmax
  have h32 := S.h32; have h8 := E.h8; have hfit := E.hfit
  have hlenT : (E.bs.take totalLen).length = totalLen := List.length_take_of_le htlLe
  have hfitT : (E.bs.take totalLen).length < 2 ^ 64 := by rw [hlenT]; omega
  have hsplit := univ_bytes_split_at mvPtr E.bs totalLen htlLe (by omega)
  have hmE := S.hm
  have ⟨RnE, hmNE⟩ : ∃ RnE,
      (optRawArray64 M S.stE namesPtr (List.replicate nn.toNat 0#64) tokN ⋆ RnE) mE :=
    ⟨_, by framecalc using hmE⟩
  have ⟨RlE, hmLE⟩ : ∃ RlE,
      (optRawArray64 M S.stE levelsPtr (List.replicate nl.toNat 0#64) tokL ⋆ RlE) mE :=
    ⟨_, by framecalc using hmE⟩
  have ⟨ReE, hmEE⟩ : ∃ ReE,
      (optRawArray64 M S.stE exprsPtr (List.replicate ne.toNat 0#64) tokE ⋆ ReE) mE :=
    ⟨_, by framecalc using hmE⟩
  have hliveN_E : namesPtr ≠ 0#64 → ∃ t, M.rawLive S.stE namesPtr (nn.toNat * 8) t :=
    fun hne => optRawArray64_rawLive_of_ne_zero hmNE hne
  have hliveL_E : levelsPtr ≠ 0#64 → ∃ t, M.rawLive S.stE levelsPtr (nl.toNat * 8) t :=
    fun hne => optRawArray64_rawLive_of_ne_zero hmLE hne
  have hliveE_E : exprsPtr ≠ 0#64 → ∃ t, M.rawLive S.stE exprsPtr (ne.toNat * 8) t :=
    fun hne => optRawArray64_rawLive_of_ne_zero hmEE hne
  have hnmRo : drNotInRo roMem namesPtr (nn.toNat * 8) := dr_optRawArray64_notInRo hmNE
  have hlvRo : drNotInRo roMem levelsPtr (nl.toNat * 8) := dr_optRawArray64_notInRo hmLE
  have hexRo : drNotInRo roMem exprsPtr (ne.toNat * 8) := dr_optRawArray64_notInRo hmEE
  clear hmNE hmLE hmEE
  obtain ⟨PN, PL, PE, hmE', hPackN, hPackL, hPackE⟩ :=
    decode_mv_unpack3 (m := mE) (by framecalc using hmE)
  clear hmE
  let Fmv0 := sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 E.mvPad
  let AM := decMvArrMem M rt mvPtr stRaw namesPtr nn levelsPtr nl exprsPtr ne E.bs totalLen
    tokSt PN PL PE E.R
  obtain ⟨Rnp, hmNp⟩ : ∃ Rnp, (cell64 (stRaw + 32#64) namesPtr ⋆ Rnp) mE := by
    unfold lkSfDecTablesMem at hmE'; exact ⟨_, by framecalc using hmE'⟩
  sym => fsteps_nogrp; ftactic =>
    clear hmNp
    refine sf_wp_call_m hDecNames (drBlobDecNamesSpec_mono roMem) ?_ (fun _ _ h => h)
    refine ⟨hcRo, hnmRo,
      mvPtr, E.bs.take totalLen, pos7, 0#32, S.stE, E.roots, _, by rw [hlenT]; exact S.hpos7,
      hfitT, by dsimp only [Arg.val]; change nn.toNat * 8 < 2 ^ 64; omega,
      by rw [hlenT]; framecalc using hmE',
      fun ok1 pos8 err8 st8 nps8 ex8 m8 hpos8 hlenN8 hp8 hm8 hok1 => ?_⟩
    clear hmE'; rw [hlenT] at hpos8 hm8; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jok1, ⟨⟩⟩ ⟨hJok1, _⟩; dsimp only [Blocks.get] at hJok1
      have hAfterLvls (ok2 : BitVec 32) (pos9 : Nat) (err9 : BitVec 32) (st9 : M.St)
          (lps9 : List (BitVec 64)) (ex9 : Bag) (m9 : Mem 64)
          (hpos9 : pos9 ≤ totalLen) (hlenL9 : lps9.length = nl.toNat)
          (hp9 : M.PreservesRoots S.stE st9 E.roots)
          (hm9 : AM st9 (bagAdd ex9 (bagAdd (bagOfNzList lps9) (bagAdd (bagOfNzList nps8)
            E.roots))) pos9 err9 nps8 lps9 (List.replicate ne.toNat 0#64) Fmv0 m9)
          (hOk2 : ok2 ≠ 0#32 → err9 = 0#32 ∧ ex9 = bagEmpty ∧
            ∃ (nvs : Array LkName) (lvs : Array LkLevel),
              nvs.size = nn.toNat ∧ lvs.size = nl.toNat ∧
              TableDen M st9 nps8 nvs LkDecVal.name ∧ TableDen M st9 lps9 lvs LkDecVal.level ∧
              univDecNamesAux nn.toNat #[] ((E.bs.take totalLen).drop pos7) =
                some (nvs, (E.bs.take totalLen).drop pos8) ∧
              univDecLevelsAux nvs nl.toNat #[] ((E.bs.take totalLen).drop pos8) =
                some (lvs, (E.bs.take totalLen).drop pos9)) : _Jok1 (ok2, ()) m9 := by
        apply hJok1; clear hJok1; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jok2, ⟨⟩⟩ ⟨hJok2, _⟩; dsimp only [Blocks.get] at hJok2
          have hAfterExprs (ok3 : BitVec 32) (pos10 : Nat) (err10 : BitVec 32) (st10 : M.St)
              (eps10 : List (BitVec 64)) (ex10 : Bag) (m10 : Mem 64)
              (hpos10 : pos10 ≤ totalLen) (hlenE10 : eps10.length = ne.toNat)
              (hp10 : M.PreservesRoots S.stE st10 E.roots)
              (hm10 : AM st10 (bagAdd ex10 (bagAdd (bagOfNzList eps10) (bagAdd (bagOfNzList lps9)
                (bagAdd (bagOfNzList nps8) E.roots)))) pos10 err10 nps8 lps9 eps10 Fmv0 m10)
              (hOk3 : ok3 ≠ 0#32 → err10 = 0#32 ∧ ex10 = bagEmpty ∧
                ∃ (nvs : Array LkName) (lvs : Array LkLevel) (evs : Array LkExpr),
                  nvs.size = nn.toNat ∧ lvs.size = nl.toNat ∧ evs.size = ne.toNat ∧
                  TableDen M st10 nps8 nvs LkDecVal.name ∧ TableDen M st10 eps10 evs LkDecVal.expr ∧
                  univDecNamesAux nn.toNat #[] ((E.bs.take totalLen).drop pos7) =
                    some (nvs, (E.bs.take totalLen).drop pos8) ∧
                  univDecLevelsAux nvs nl.toNat #[] ((E.bs.take totalLen).drop pos8) =
                    some (lvs, (E.bs.take totalLen).drop pos9) ∧
                  univDecExprsAux nvs lvs ne.toNat #[] ((E.bs.take totalLen).drop pos9) =
                    some (evs, (E.bs.take totalLen).drop pos10)) : _Jok2 (ok3, ()) m10 := by
            apply hJok2; clear hJok2; sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jok3, ⟨⟩⟩ ⟨hJok3, _⟩; dsimp only [Blocks.get] at hJok3
              have hAfterMv (ok4 : BitVec 32) (pos11 : Nat) (err11 : BitVec 32) (st11 : M.St)
                  (rsl ev ro pm cw cs pins npOut : BitVec 64) (en : BitVec 32)
                  (pes : List PinEntryTuple) (tokP : Option M.RawTok) (ex11 : Bag) (m11 : Mem 64)
                  (hpos11 : pos11 ≤ totalLen) (hp11 : M.PreservesRoots S.stE st11 E.roots)
                  (hStOk : if ok4 = 0#32 then
                    rsl = 0#64 ∧ ev = 0#64 ∧ ro = 0#64 ∧ pm = 0#64 ∧ cw = 0#64 ∧ cs = 0#64 ∧
                    pins = 0#64 ∧ npOut = 0#64 ∧ en = 0#32 ∧ pes = [] ∧ tokP = none
                   else
                    err11 = 0#32 ∧ pins ≠ 0#64 ∧ npOut = np ∧ en = 1#32 ∧
                    pes.length = np.toNat ∧
                    (∃ t, tokP = some t ∧ M.rawLive st11 pins (np.toNat * 32) t ∧
                      ∀ q sz tk, M.rawLive S.stE q sz tk → q ≠ pins) ∧
                    ex11 = bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
                      (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
                        (bagOfPins (pes.map fun e => (e.1, e.2.1)))))))) ∧
                    ∃ mvM : UnivModeVBlob,
                      (pos11 = totalLen → univDecodeModeVBlobPure E.bs = some mvM) ∧
                      ModeVBlobDen M st11 rsl ev ro pm cw cs pes mvM)
                  (hm11 : AM st11 (bagAdd ex11 (bagAdd (bagOfNzList eps10) (bagAdd
                    (bagOfNzList lps9) (bagAdd (bagOfNzList nps8) E.roots)))) pos11 err11
                    nps8 lps9 eps10
                    (sfModeVSpecMem outMv rsl ev ro pm cw cs pins npOut en E.mvPad ⋆
                      univPinArrayMem pins pes ⋆
                      tokP.elim emp (fun t => M.rawSlack pins (np.toNat * 32) t)) m11) :
                  _Jok3 (ok4, ()) m11 := by
                apply hJok3; clear hJok3; sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jok4, ⟨⟩⟩ ⟨hJok4, _⟩; dsimp only [Blocks.get] at hJok4
                  have hFinal (okF : BitVec 32) (errF : BitVec 32) (stF : M.St)
                      (rsl' ev' ro' pm' cw' cs' pins' np' : BitVec 64) (en' : BitVec 32)
                      (pes' : List PinEntryTuple) (tokP' : Option M.RawTok) (exF : Bag)
                      (mF : Mem 64)
                      (hpF : M.PreservesRoots S.stE stF E.roots)
                      (hOkF : if okF = 0#32 then
                        rsl' = 0#64 ∧ ev' = 0#64 ∧ ro' = 0#64 ∧ pm' = 0#64 ∧ cw' = 0#64 ∧
                        cs' = 0#64 ∧ pins' = 0#64 ∧ np' = 0#64 ∧ en' = 0#32 ∧ pes' = [] ∧
                        tokP' = none
                       else
                        pins' ≠ 0#64 ∧ np' = np ∧ en' = 1#32 ∧ pes'.length = np.toNat ∧
                        (∃ t, tokP' = some t ∧ M.rawLive stF pins' (np.toNat * 32) t ∧
                          ∀ q sz tk, M.rawLive S.stE q sz tk → q ≠ pins') ∧
                        exF = bagAdd (bagOfOpt rsl') (bagAdd (bagOfOpt ev') (bagAdd (bagOfOpt ro')
                          (bagAdd (bagOfOpt pm') (bagAdd (bagOfOpt cw') (bagAdd (bagOfOpt cs')
                            (bagOfPins (pes'.map fun e => (e.1, e.2.1)))))))) ∧
                        ∃ mvM : UnivModeVBlob, univDecodeModeVBlobPure E.bs = some mvM ∧
                          ModeVBlobDen M stF rsl' ev' ro' pm' cw' cs' pes' mvM)
                      (hmF : AM stF (bagAdd exF (bagAdd (bagOfNzList eps10) (bagAdd
                        (bagOfNzList lps9) (bagAdd (bagOfNzList nps8) E.roots)))) pos11 errF
                        nps8 lps9 eps10
                        (sfModeVSpecMem outMv rsl' ev' ro' pm' cw' cs' pins' np' en' E.mvPad ⋆
                          univPinArrayMem pins' pes' ⋆
                          tokP'.elim emp (fun t => M.rawSlack pins' (np.toNat * 32) t)) mF) :
                      _Jok4 (okF, ()) mF := by
                    apply hJok4; clear hJok4
                    dsimp only [AM, decMvArrMem] at hmF
                    have hpack1 := hPackN stF nps8 _ mF hlenN8 (fun t hl => hpF.2 _ _ t hl)
                      (by framecalc using hmF)
                    have hpack2 := hPackL stF lps9 _ mF hlenL9 (fun t hl => hpF.2 _ _ t hl)
                      (by framecalc using hpack1)
                    have hpack := hPackE stF eps10 _ mF hlenE10 (fun t hl => hpF.2 _ _ t hl)
                      (by framecalc using hpack2)
                    clear hmF hpack1 hpack2
                    have hbagSw : bagAdd exF (bagAdd (bagOfNzList eps10) (bagAdd (bagOfNzList lps9)
                        (bagAdd (bagOfNzList nps8) E.roots))) =
                        bagAdd (bagOfNzList eps10) (bagAdd (bagOfNzList lps9)
                          (bagAdd (bagOfNzList nps8) (bagAdd exF E.roots))) := by
                      funext q; dsimp only [bagAdd]; omega
                    rw [hbagSw] at hpack
                    obtain ⟨Rld, hmLd⟩ : ∃ Rld, (cell (t := i32) (stRaw + 24#64) errF ⋆
                        cell64 (stRaw + 64#64) exprsPtr ⋆ Rld) mF := by
                      unfold sfCursorMem lkSfDecTablesMem at hpack
                      have hA : stRaw + 32#64 + 32#64 = stRaw + 64#64 := by
                        rw [BitVec.add_assoc]; rfl
                      rw [hA] at hpack; exact ⟨_, by framecalc using hpack⟩
                    have hKeepF : ∃ _ : Unit, _ := ⟨(), hpack⟩; clear hpack
                    sym => fsteps; ftactic =>
                      rcases hKeepF with ⟨_, hpack⟩; clear hmLd
                      have hCps := decode_mv_free3_and_st_cps (st := E.st) (st0 := stF) (m0 := mF)
                        (restExtra := exF) (F := bytes mvPtr E.bs ⋆
                          sfModeVSpecMem outMv rsl' ev' ro' pm' cw' cs' pins' np' en' E.mvPad ⋆
                          univPinArrayMem pins' pes' ⋆
                          tokP'.elim emp (fun t => M.rawSlack pins' (np.toNat * 32) t) ⋆ E.R)
                        (K := fun m4 => wp Γ Q X
                          ((Expr.let_
                            { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                              args := (Arg.var okF, Arg.imm (t := i32) 0, ()) } fun p =>
                            Expr.jnz (Arg.var p.fst)
                              (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons
                                (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
                                fun Js => Expr.let_
                                  { sig := [i32, i32],
                                    code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                    args := (Arg.var errF, Arg.imm (t := i32) 2, ()) } fun p =>
                                  Expr.jnz (Arg.var p.fst)
                                    (Expr.jump Js.fst (Arg.imm (t := i32) 15, ()))
                                    (Expr.jump Js.fst (Arg.imm (t := i32) 13, ())))
                              (Expr.ret (Arg.imm (t := i32) 0, ()))) : Expr Val Cont [i32]) m4)
                        E.hrt hlenN8 hlenL9 hlenE10
                        (by dsimp only [Arg.val]; omega) (by omega) (by omega)
                        (S.hp0E.trans hpF) (hpF.2 _ _ _ S.hliveSt) S.hneSt S.hneN S.hneL S.hneE
                        S.hdisjStN S.hdisjStL S.hdisjStE S.hdisjNL S.hdisjNE S.hdisjLE
                        (by rw [hsplit]; framecalc using hpack)
                        fun stZ exZ mZ hpZ hdenEx hrawEx hmZ => ?_
                      · refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) hCps
                          fun () m1 ⟨⟨_, hm1L⟩, h2⟩ => by
                          sym => fsteps; ftactic =>
                            refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) h2
                              fun () m2 ⟨⟨_, hm2N⟩, h3⟩ => by
                              sym => fsteps; ftactic =>
                                refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) h3
                                  fun () m3 h4 =>
                                  sf_wp_call_m hFree (mheapFreeObjSpec_mono M) h4 (fun _ _ h => h)
                      · by_cases hok0 : okF = 0#32
                        · subst hok0
                          rw [ite_eq_left rfl] at hOkF
                          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hOkF
                          rw [← bagAdd_assoc] at hmZ
                          simp only [univPinArrayMem, Option.elim] at hmZ
                          sym => fsteps_nogrp; ftactic =>
                            rintro ⟨_Jrc, ⟨⟩⟩ ⟨hJrc, _⟩; dsimp only [Blocks.get] at hJrc
                            by_cases he2 : errF = 2#32
                            · subst he2
                              have hgo : _Jrc (15#32, ()) mZ := hJrc (15#32, ()) mZ (by
                                sym => fsteps; ftactic =>
                                  exact E.herr 15#32 stZ _ mZ (by decide) hpZ
                                    (by framecalc using hmZ))
                              clear hJrc; sym => fsteps
                            · have hgo : _Jrc (13#32, ()) mZ := hJrc (13#32, ()) mZ (by
                                sym => fsteps; ftactic =>
                                  exact E.herr 13#32 stZ _ mZ (by decide) hpZ
                                    (by framecalc using hmZ))
                              clear hJrc; sym => fsteps
                        · rw [ite_eq_right hok0] at hOkF
                          obtain ⟨hpinsNe, hnpEq', rfl, hpesLen, ⟨tP, rfl, hliveP, hfreshE⟩,
                            rfl, mvM, hpure, hdenMv⟩ := hOkF
                          subst np'
                          simp only [Option.elim] at hmZ
                          sym => fsteps; ftactic =>
                            refine E.hok stZ exZ rsl' ev' ro' pm' cw' cs' pins' np pes' tP mvM mZ
                              hpZ hpure ⟨hbp1, hbp2, hpinsNe, hpesLen,
                                hrawEx pins' (np.toNat * 32) tP
                                  (Ne.symm (hfreshE stRaw 80 tokSt S.hliveSt))
                                  (fun h => let ⟨t, hl⟩ := hliveN_E h
                                            Ne.symm (hfreshE namesPtr _ t hl))
                                  (fun h => let ⟨t, hl⟩ := hliveL_E h
                                            Ne.symm (hfreshE levelsPtr _ t hl))
                                  (fun h => let ⟨t, hl⟩ := hliveE_E h
                                            Ne.symm (hfreshE exprsPtr _ t hl))
                                  hliveP,
                                modeVBlobDen_of_den hdenMv hdenEx⟩ ?_
                            have hbagEnd : bagAdd exZ (bagAdd (bagAdd (bagOfOpt rsl')
                                (bagAdd (bagOfOpt ev') (bagAdd (bagOfOpt ro')
                                  (bagAdd (bagOfOpt pm') (bagAdd (bagOfOpt cw')
                                    (bagAdd (bagOfOpt cs') (bagOfPins (pes'.map fun e =>
                                      (e.1, e.2.1))))))))) E.roots) =
                                bagAdd exZ (bagAdd (bagOfOpt rsl') (bagAdd (bagOfOpt ev')
                                  (bagAdd (bagOfOpt ro') (bagAdd (bagOfOpt pm')
                                    (bagAdd (bagOfOpt cw') (bagAdd (bagOfOpt cs')
                                      (bagAdd (bagOfPins (pes'.map fun e => (e.1, e.2.1)))
                                        E.roots))))))) := by
                              funext q; dsimp only [bagAdd]; omega
                            rw [hbagEnd] at hmZ; framecalc using hmZ
                  clear hJok4
                  by_cases hok4 : ok4 = 0#32
                  · subst hok4
                    have hgo := hFinal 0#32 err11 st11 rsl ev ro pm cw cs pins npOut en pes tokP
                      ex11 m11 hp11 hStOk hm11
                    clear hFinal; sym => fsteps
                  · rw [ite_eq_right hok4] at hStOk
                    obtain ⟨rfl, hpinsNe, hnpOutEq, rfl, hpesLen, ⟨tP, rfl, hliveP, hfreshE⟩,
                      rfl, mvM, hpure, hdenMv⟩ := hStOk
                    subst npOut
                    dsimp only [AM, decMvArrMem] at hm11; unfold sfCursorMem at hm11
                    by_cases htrail : pos11 = totalLen
                    · have heqBv : BitVec.ofNat 64 pos11 = BitVec.ofNat 64 totalLen := by
                        rw [htrail]
                      have hgo := hFinal ok4 0#32 st11 rsl ev ro pm cw cs pins np 1#32 pes (some tP)
                        _ m11 hp11 (by
                          rw [ite_eq_right hok4]
                          exact ⟨hpinsNe, rfl, rfl, hpesLen, ⟨tP, rfl, hliveP, hfreshE⟩,
                            rfl, mvM, hpure htrail, hdenMv⟩)
                        (by dsimp only [AM, decMvArrMem]; unfold sfCursorMem; framecalc using hm11)
                      clear hFinal; sym => fsteps
                    · have hneBv : BitVec.ofNat 64 pos11 ≠ BitVec.ofNat 64 totalLen := fun h =>
                        htrail (by
                          have h1 := congrArg BitVec.toNat h
                          simp only [BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega : pos11 < 2 ^ 64),
                            Nat.mod_eq_of_lt (by omega : totalLen < 2 ^ 64)] at h1; exact h1)
                      sym => fsteps; ftactic =>
                        refine sf_wp_call_m hFreeMv (univFreeModeVSpecSpec_mono M) ?_
                          (fun _ _ h => h)
                        dsimp only [sfCps, univFreeModeVSpecSpec, vals, Arg.val]
                        rw [ite_eq_right (not_or.mpr ⟨E.hrt, E.hout⟩)]
                        have hbagFree : bagAdd (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
                            (bagAdd (bagOfOpt ro) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
                              (bagAdd (bagOfOpt cs) (bagOfPins (pes.map fun e =>
                                (e.1, e.2.1)))))))))
                            (bagAdd (bagOfNzList eps10) (bagAdd (bagOfNzList lps9)
                              (bagAdd (bagOfNzList nps8) E.roots))) =
                            bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt ro)
                              (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
                                (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                                  (bagAdd (bagOfNzList eps10) (bagAdd (bagOfNzList lps9)
                                    (bagAdd (bagOfNzList nps8) E.roots))))))))) := by
                          funext q; dsimp only [bagAdd]; omega
                        refine ⟨st11, rsl, ev, ro, pm, cw, cs, pins, np, 1#32, E.mvPad, pes,
                          some tP, bagAdd (bagOfNzList eps10) (bagAdd (bagOfNzList lps9)
                            (bagAdd (bagOfNzList nps8) E.roots)),
                          sfCursorMem stRaw mvPtr (BitVec.ofNat 64 totalLen)
                            (BitVec.ofNat 64 pos11) 1#32 0#32 ⋆
                          bytes mvPtr (E.bs.take totalLen) ⋆
                          bytes (mvPtr + BitVec.ofNat 64 totalLen) (E.bs.drop totalLen) ⋆
                          lkSfDecTablesMem (stRaw + 32#64) namesPtr nn levelsPtr nl exprsPtr ne ⋆
                          M.rawSlack stRaw 80 tokSt ⋆ array64 namesPtr nps8 ⋆ PN ⋆
                          array64 levelsPtr lps9 ⋆ PL ⋆ array64 exprsPtr eps10 ⋆ PE ⋆ E.R,
                          by rw [ite_eq_right hpinsNe]; exact ⟨hpesLen, by omega, tP, rfl, hliveP⟩,
                          by rw [← hbagFree]; unfold sfCursorMem; framecalc,
                          fun stF exF mF hpF hmF => ?_⟩
                        rw [ite_eq_right hpinsNe] at hpF
                        have hpEF : M.PreservesRoots S.stE stF E.roots :=
                          ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right (bagAdd_pos_right
                              (bagAdd_pos_right hq))) (hp11.1 q v hq hd),
                           fun q sz tk hl =>
                             hpF.2 q sz tk (hfreshE q sz tk hl) (hp11.2 q sz tk hl)⟩
                        have hgo := hFinal 0#32 1#32 stF 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
                          0#32 [] none exF mF hpEF (by rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl,
                            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                          (by dsimp only [AM, decMvArrMem]; simp only [univPinArrayMem, Option.elim]
                              framecalc using hmF)
                        clear hFinal; sym => fsteps
              clear hJok3
              by_cases hok3 : ok3 = 0#32
              · subst hok3
                have hgo := hAfterMv 0#32 pos10 err10 st10 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
                  0#32 [] none ex10 m10 hpos10 hp10
                  (by rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl⟩)
                  (by dsimp only [AM, decMvArrMem, Fmv0] at hm10 ⊢
                      simp only [univPinArrayMem, Option.elim]; framecalc using hm10)
                clear hAfterMv; sym => fsteps
              · obtain ⟨rfl, rfl, nvs, lvs, evs, hszN, hszL, hszE, htdN, htdE, hdN, hdL, hdE⟩ :=
                  hOk3 hok3
                rw [bagAdd_empty_left] at hm10
                sym => fsteps; ftactic =>
                  refine sf_wp_call_m hDecMv (drBlobDecMvSpec_mono roMem) ?_ (fun _ _ h => h)
                  refine ⟨hcRo, houtRo,
                    dr_load_tbl_nm
                      (by dsimp only [AM, decMvArrMem, Arg.val] at hm10 ⊢; framecalc using hm10)
                      hnmRo,
                    dr_load_tbl_ex
                      (by dsimp only [AM, decMvArrMem, Arg.val] at hm10 ⊢; framecalc using hm10)
                      hexRo,
                    E.hrt, E.hout, mvPtr, E.bs.take totalLen, pos10, 0#32, st10, namesPtr, nn,
                    levelsPtr, nl, exprsPtr, ne, nps8, eps10, nvs, evs, E.mvPad,
                    bagAdd (bagOfNzList eps10) (bagAdd (bagOfNzList lps9)
                      (bagAdd (bagOfNzList nps8) E.roots)), _,
                    by rw [hlenT]; exact hpos10, hfitT, by omega, by omega, hlenN8, hszN, hlenE10,
                    hszE, htdN, htdE,
                    fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left h)),
                    fun _ h => bagAdd_pos_left h,
                    by dsimp only [AM, decMvArrMem, Fmv0] at hm10; rw [hlenT]; framecalc using hm10,
                    fun ok4 pos11 err11 st11 rsl ev ro pm cw cs pins npOut en pes tokP ex11 m11
                      hpos11 hp11 hmvPost hm11 => ?_⟩
                  rw [hlenT] at hpos11 hm11
                  have hpE11 : M.PreservesRoots S.stE st11 E.roots :=
                    hp10.trans (DecodeModel.PreservesRoots.of_add_right
                      (DecodeModel.PreservesRoots.of_add_right
                        (DecodeModel.PreservesRoots.of_add_right hp11)))
                  have hgo := hAfterMv ok4 pos11 err11 st11 rsl ev ro pm cw cs pins npOut en pes
                    tokP ex11 m11 hpos11 hpE11 ?_
                    (by dsimp only [AM, decMvArrMem]; framecalc using hm11)
                  · clear hAfterMv; sym => fsteps
                  · by_cases hk4 : ok4 = 0#32
                    · rw [ite_eq_left hk4] at hmvPost ⊢; exact hmvPost
                    · rw [ite_eq_right hk4] at hmvPost ⊢
                      obtain ⟨rfl, _, _, hpinsNe, rfl, rfl, hpesLen, ⟨tP, rfl, hliveP, hfreshP⟩,
                        rfl, mvM, hdecMv, hdenMv⟩ := hmvPost
                      refine ⟨rfl, hpinsNe, rfl, rfl, hpesLen,
                        ⟨tP, rfl, hliveP, fun q sz tk hl => hfreshP q sz tk (hp10.2 q sz tk hl)⟩,
                        rfl, mvM, fun hEnd => univDecodeModeVBlobPure_of_parts h32 hmax htlLe
                          S.hu64 S.hmag S.hnn S.hnl S.hne S.hnp S.hres hbn hbl hbe hbp1 hbp2
                          hdN hdL hdE hdecMv hEnd, hdenMv⟩
          clear hJok2
          by_cases hok2 : ok2 = 0#32
          · subst hok2
            have hgo := hAfterExprs 0#32 pos9 err9 st9 (List.replicate ne.toNat 0#64) ex9 m9 hpos9
              List.length_replicate hp9
              (by rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; exact hm9)
              (fun h => absurd rfl h)
            clear hAfterExprs; sym => fsteps
          · obtain ⟨rfl, rfl, nvs, lvs, hszN, hszL, htdN, htdL, hdN, hdL⟩ := hOk2 hok2
            rw [bagAdd_empty_left] at hm9
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hDecExprs (drBlobDecExprsSpec_mono roMem) ?_ (fun _ _ h => h)
              refine ⟨hcRo, htblRo,
                dr_load_tbl_ex
                  (by dsimp only [AM, decMvArrMem, Arg.val] at hm9 ⊢; framecalc using hm9) hexRo,
                mvPtr, E.bs.take totalLen, pos9, 0#32, st9, namesPtr, nn, levelsPtr, nl,
                exprsPtr, ne, nps8, lps9, nvs, lvs,
                bagAdd (bagOfNzList lps9) (bagAdd (bagOfNzList nps8) E.roots), _,
                by rw [hlenT]; exact hpos9, hfitT, by omega, by omega, by omega,
                hlenN8, hszN, hlenL9, hszL, htdN, htdL,
                fun _ h => bagAdd_pos_right (bagAdd_pos_left h), fun _ h => bagAdd_pos_left h,
                by dsimp only [AM, decMvArrMem] at hm9; rw [hlenT]; framecalc using hm9,
                fun ok3 pos10 err10 st10 eps10 ex10 m10 hpos10 hlenE10 hp10 hm10 hok3 => ?_⟩
              rw [hlenT] at hpos10 hm10
              have hgo := hAfterExprs ok3 pos10 err10 st10 eps10 ex10 m10 hpos10 hlenE10
                (hp9.trans (DecodeModel.PreservesRoots.of_add_right
                  (DecodeModel.PreservesRoots.of_add_right hp10)))
                (by dsimp only [AM, decMvArrMem, Fmv0]; framecalc using hm10) fun hne => by
                obtain ⟨rfl, rfl, evs, hszE, htdE, hdE⟩ := hok3 hne
                exact ⟨rfl, rfl, nvs, lvs, evs, hszN, hszL, hszE,
                  htdN.preserve (fun _ h => bagAdd_pos_right (bagAdd_pos_left h)) hp10.1,
                  htdE, hdN, hdL, hdE⟩
              clear hAfterExprs; sym => fsteps
      clear hJok1
      by_cases hok1z : ok1 = 0#32
      · subst hok1z
        have hgo := hAfterLvls 0#32 pos8 err8 st8 (List.replicate nl.toNat 0#64) ex8 m8 hpos8
          List.length_replicate hp8
          (by dsimp only [AM, decMvArrMem, Fmv0]; rw [bagOfNzList_replicate_zero, bagAdd_empty_left]
              framecalc using hm8)
          (fun h => absurd rfl h)
        clear hAfterLvls; sym => fsteps
      · obtain ⟨rfl, rfl, nvs, hszN, htdN, hdN⟩ := hok1 hok1z
        rw [bagAdd_empty_left] at hm8
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hDecLevels (drBlobDecLevelsSpec_mono roMem) ?_ (fun _ _ h => h)
          refine ⟨hcRo, htblRo, dr_load_tbl_lv (by framecalc using hm8) hlvRo,
            mvPtr, E.bs.take totalLen, pos8, 0#32, st8, namesPtr, nn, levelsPtr, nl,
            exprsPtr, ne, nps8, nvs, bagAdd (bagOfNzList nps8) E.roots, _,
            by rw [hlenT]; exact hpos8, hfitT, by omega, by omega, hlenN8, hszN, htdN,
            fun _ h => bagAdd_pos_left h, by rw [hlenT]; framecalc using hm8,
            fun ok2 pos9 err9 st9 lps9 ex9 m9 hpos9 hlenL9 hp9 hm9 hok2 => ?_⟩
          rw [hlenT] at hpos9 hm9
          have hgo := hAfterLvls ok2 pos9 err9 st9 lps9 ex9 m9 hpos9 hlenL9
            (hp8.trans (DecodeModel.PreservesRoots.of_add_right hp9))
            (by dsimp only [AM, decMvArrMem, Fmv0]; framecalc using hm9) fun hne => by
            obtain ⟨rfl, rfl, lvs, hszL, htdL, hdL⟩ := hok2 hne
            exact ⟨rfl, rfl, nvs, lvs, hszN, hszL,
              htdN.preserve (fun _ h => bagAdd_pos_left h) hp9.1, htdL, hdN, hdL⟩
          clear hAfterLvls; sym => fsteps

/-! ## 4. OOM Cleanup, Header Validation, & Master `lk_sf_decode_mode_v_blob_univ_wp` -/

private theorem decode_mv_oom_levels_cps {M : DecodeModel}
    {rt mvPtr stRaw np nn nl ep ne lenCur : BitVec 64} {pos : Nat}
    {st0 st1 : M.St} {roots : Bag} {tokSt : M.RawTok} {tokN : Option M.RawTok}
    {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hfitN : nn.toNat * 8 < 2 ^ 64)
    (hp01 : M.PreservesRoots st0 st1 roots) (hliveSt1 : M.rawLive st1 stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ stRaw)
    (hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ np)
    (hdisjStN : np ≠ 0#64 → stRaw ≠ np)
    (hm1 : (M.inv rt st1 roots ⋆ sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) 0#32 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn 0#64 nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
      optRawArray64 M st1 np (List.replicate nn.toNat 0#64) tokN ⋆ F) m1)
    (hk : ∀ (st' : M.St) (ex' : Bag) (m' : Mem 64),
      M.PreservesRoots st0 st' roots →
      (M.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (15#32, ()) m') :
    sfCps (univFreeObjArraySpec M) (rt, np, nn, ()) (fun () m2 =>
      sfCps (mheapFreeObjSpec M) (rt, stRaw, ()) (fun () m3 => Q (15#32, ()) m3) m2) m1 := by
  refine ⟨hrt, hfitN, st1, List.replicate nn.toNat 0#64, tokN, roots,
    sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) 0#32 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn 0#64 nl ep ne ⋆ M.rawSlack stRaw 80 tokSt ⋆ F,
    List.length_replicate,
    by rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; framecalc using hm1,
    fun st2 ex2 m2 hp2 hz2 hm2 => ?_⟩
  have hlSt2 := rawLive_of_free_opt hp2 hz2 hdisjStN hliveSt1
  have hreg := cursor_tables_to_region80 (p := stRaw) (m := m2)
    (R := M.inv rt st2 (bagAdd ex2 roots) ⋆ M.rawSlack stRaw 80 tokSt ⋆ F) (by framecalc using hm2)
  refine ⟨st2, bagAdd ex2 roots, 80, tokSt, F, hlSt2, by framecalc using hreg,
    fun st3 m3 hp3 hm3 => ?_⟩
  exact hk st3 ex2 m3
    ⟨fun q v hq hd => hp3.1 q v (bagAdd_pos_right hq) (hp2.1 q v hq (hp01.1 q v hq hd)),
     fun q sz tk hl => hp3.2 q sz tk (hneSt q sz tk hl)
       (rawLive_of_free_opt hp2 hz2 (fun hne => hneN hne q sz tk hl) (hp01.2 q sz tk hl))⟩ hm3

private theorem decode_mv_oom_exprs_cps {M : DecodeModel}
    {rt mvPtr stRaw np nn lp nl ne lenCur : BitVec 64} {pos : Nat}
    {st0 st1 : M.St} {roots : Bag} {tokSt : M.RawTok} {tokN tokL : Option M.RawTok}
    {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i32]}
    (hrt : rt ≠ 0#64) (hfitN : nn.toNat * 8 < 2 ^ 64) (hfitL : nl.toNat * 8 < 2 ^ 64)
    (hp01 : M.PreservesRoots st0 st1 roots) (hliveSt1 : M.rawLive st1 stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ stRaw)
    (hneN : np ≠ 0#64 → ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ np)
    (hneL : lp ≠ 0#64 → ∀ q sz tk, M.rawLive st0 q sz tk → q ≠ lp)
    (hdisjStN : np ≠ 0#64 → stRaw ≠ np) (hdisjStL : lp ≠ 0#64 → stRaw ≠ lp)
    (hdisjNL : np ≠ 0#64 → lp ≠ 0#64 → np ≠ lp)
    (hm1 : (M.inv rt st1 roots ⋆ sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) 0#32 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
      optRawArray64 M st1 np (List.replicate nn.toNat 0#64) tokN ⋆
      optRawArray64 M st1 lp (List.replicate nl.toNat 0#64) tokL ⋆ F) m1)
    (hk : ∀ (st' : M.St) (ex' : Bag) (m' : Mem 64),
      M.PreservesRoots st0 st' roots →
      (M.inv rt st' (bagAdd ex' roots) ⋆ F) m' → Q (15#32, ()) m') :
    sfCps (univFreeObjArraySpec M) (rt, lp, nl, ()) (fun () m2 =>
      (∃ Rn, (cell64 (stRaw + 32#64) np ⋆ Rn) m2) ∧
      sfCps (univFreeObjArraySpec M) (rt, np, nn, ()) (fun () m3 =>
        sfCps (mheapFreeObjSpec M) (rt, stRaw, ()) (fun () m4 => Q (15#32, ()) m4) m3) m2) m1 := by
  refine ⟨hrt, hfitL, st1, List.replicate nl.toNat 0#64, tokL, roots,
    sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) 0#32 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
      optRawArray64 M st1 np (List.replicate nn.toNat 0#64) tokN ⋆ F,
    List.length_replicate,
    by rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; framecalc using hm1,
    fun st2 ex2 m2 hp2 hz2 hm2 => ?_⟩
  have hlSt2 := rawLive_of_free_opt hp2 hz2 hdisjStL hliveSt1
  have hm2' := optRawArray64_preserve_free_opt hp2 hz2 hdisjNL (m := m2) (by framecalc using hm2)
  refine ⟨⟨_, by unfold lkSfDecTablesMem at hm2'; framecalc using hm2'⟩, ?_⟩
  refine ⟨hrt, hfitN, st2, List.replicate nn.toNat 0#64, tokN, bagAdd ex2 roots,
    sfCursorMem stRaw mvPtr lenCur (BitVec.ofNat 64 pos) 0#32 0#32 ⋆
      lkSfDecTablesMem (stRaw + 32#64) np nn lp nl 0#64 ne ⋆ M.rawSlack stRaw 80 tokSt ⋆ F,
    List.length_replicate,
    by rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; framecalc using hm2',
    fun st3 ex3 m3 hp3 hz3 hm3 => ?_⟩
  have hlSt3 := rawLive_of_free_opt hp3 hz3 hdisjStN hlSt2
  rw [← bagAdd_assoc] at hm3
  have hreg := cursor_tables_to_region80 (p := stRaw) (m := m3)
    (R := M.inv rt st3 (bagAdd (bagAdd ex3 ex2) roots) ⋆ M.rawSlack stRaw 80 tokSt ⋆ F)
    (by framecalc using hm3)
  refine ⟨st3, bagAdd (bagAdd ex3 ex2) roots, 80, tokSt, F, hlSt3, by framecalc using hreg,
    fun st4 m4 hp4 hm4 => ?_⟩
  exact hk st4 (bagAdd ex3 ex2) m4
    ⟨fun q v hq hd => hp4.1 q v (bagAdd_pos_right hq)
        (hp3.1 q v (bagAdd_pos_right hq) (hp2.1 q v hq (hp01.1 q v hq hd))),
     fun q sz tk hl => hp4.2 q sz tk (hneSt q sz tk hl)
        (rawLive_of_free_opt hp3 hz3 (fun hne => hneN hne q sz tk hl)
          (rawLive_of_free_opt hp2 hz2 (fun hne => hneL hne q sz tk hl) (hp01.2 q sz tk hl)))⟩ hm4

private theorem dec_mv_bad_hdr_wp {roMem : Mem 64} {Γ : Env}
    (hMal : Γ.Has "c0_mheap_malloc" (mheapMallocObjSpec (lkDecodeModelRo roMem)))
    (hFree : Γ.Has "c0_mheap_free" (mheapFreeObjSpec (lkDecodeModelRo roMem)))
    (hU32 : Γ.Has "lk_sf_cur_u32" (drBlobCurU32Spec roMem))
    (hU64 : Γ.Has "lk_sf_cur_u64" (drBlobCurU64Spec roMem))
    {rt mvPtr outMv : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (E : DecMvCtx (lkDecodeModelRo roMem) rt mvPtr outMv m Q) (hbad : ¬ mvHasValidHeader E.bs) :
    Func.wp Γ lk_sf_decode_mode_v_blob.body (rt, mvPtr, outMv, ()) m Q X := by
  let M := lkDecodeModelRo roMem
  have hrt := E.hrt; have hmv := E.hmv; have hout := E.hout
  have h8 := E.h8; have hfit := E.hfit
  have hsp8 := univ_bytes_split_at mvPtr E.bs 8 h8 (by omega)
  have hlen8 : (E.bs.take 8).length = 8 := List.length_take_of_le h8
  let Fout := sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 E.mvPad ⋆ E.R
  dsimp [lk_sf_decode_mode_v_blob]; unfold Func.wp lk_sf_decode_mode_v_blob_body
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hMal (mheapMallocObjSpec_mono M) ?_ (fun _ _ h => h)
    refine ⟨by decide, E.st, E.roots, bytes mvPtr E.bs ⋆ Fout,
      by have hm0 := E.hm; dsimp only [Fout]; framecalc using hm0,
      fun stO mO hpO hmO => by
        sym => fsteps; ftactic =>
          exact E.herr 15#32 stO bagEmpty mO (by decide) hpO
            (by rw [bagAdd_empty_left]; dsimp only [Fout] at hmO; framecalc using hmO),
      fun stRaw st1 tokSt m1 hstNe hp1 hliveSt hneSt hm1 => ?_⟩
    have hstRo : drNotInRo roMem stRaw 80 :=
      dr_rawSlack_notInRo (tok := tokSt) (m := m1) (by framecalc using hm1)
    have hcRo : drNotInRo roMem stRaw 32 := fun i hi => hstRo i (by omega)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm1'⟩ := region80_to_cursor_tables (p := stRaw)
      (m := m1) (R := M.inv rt st1 E.roots ⋆ M.rawSlack stRaw 80 tokSt ⋆ bytes mvPtr E.bs ⋆ Fout)
      (by framecalc using hm1)
    clear hm1; unfold sfCursorMem lkSfDecTablesMem at hm1'; sym => fsteps; ftactic =>
      rename_i mInit hmInit; rw [hsp8] at hmInit
      refine sf_wp_call_m hU64 (drBlobCurU64Spec_mono roMem) ?_ (fun _ _ h => h)
      refine ⟨hcRo,
        mvPtr, E.bs.take 8, 0, 0#32, 0#32, M.inv rt st1 E.roots ⋆
        lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
        M.rawSlack stRaw 80 tokSt ⋆ bytes (mvPtr + 8#64) (E.bs.drop 8) ⋆ Fout,
        Nat.zero_le _, by rw [hlen8]; decide,
        by rw [hlen8]; unfold sfCursorMem lkSfDecTablesMem; framecalc using hmInit,
        fun totLen pos1 err1 m2 hpos1 hm2 herr1 hu64 => ?_⟩
      clear hmInit
      have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by rw [hlen8]; decide⟩; subst he1
      obtain ⟨hpos1Eq, hu64Eq⟩ := hu64 rfl
      have hpos1E : pos1 = 8 := by omega
      subst hpos1E
      rw [List.drop_zero] at hu64Eq
      have hu64Full := univDecU64_of_take8 h8 hu64Eq
      by_cases hbadLen : totLen.ult 32#64 = true ∨ (16777216#64 : BitVec 64).ult totLen = true
      · sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
          have hFail1 : _J1 () m2 := by
            apply hJ1; clear hJ1
            have hCps := decode_mv_free_st_cps (rc := 13#32) (F := bytes mvPtr E.bs ⋆ Fout)
              (mF := m2) hp1 hliveSt hneSt
              (by rw [hsp8]; framecalc using hm2)
              fun st' m' hp' hm' => E.herr 13#32 st' bagEmpty m' (by decide) hp'
                (by rw [bagAdd_empty_left]; dsimp only [Fout] at hm'; framecalc using hm')
            refine sf_wp_call_m hFree (mheapFreeObjSpec_mono M) hCps
              (fun () _ (hq : Q (13#32, ()) _) => FC.Head.head_wp_ret rfl hq)
          clear hJ1; unfold sfCursorMem at hm2
          by_cases hlt32 : totLen.ult 32#64 = true; · sym => fsteps
          have hgtMax : (16777216#64 : BitVec 64).ult totLen = true := by
            rcases hbadLen with h | h; exact absurd h hlt32; exact h
          have hlt32f : totLen.ult 32#64 = false := Bool.eq_false_iff.mpr hlt32
          sym => fsteps
      · have ⟨hlt32n, hgtMaxN⟩ := not_or.mp hbadLen
        have hlt32f : totLen.ult 32#64 = false := Bool.eq_false_iff.mpr hlt32n
        have hgtMaxF : (16777216#64 : BitVec 64).ult totLen = false := Bool.eq_false_iff.mpr hgtMaxN
        have h32 : 32 ≤ totLen.toNat := by
          unfold BitVec.ult at hlt32f; simp only [decide_eq_false_iff_not] at hlt32f
          have : (32#64 : BitVec 64).toNat = 32 := rfl; omega
        have hmax : totLen.toNat ≤ 16777216 := by
          unfold BitVec.ult at hgtMaxF; simp only [decide_eq_false_iff_not] at hgtMaxF
          have : (16777216#64 : BitVec 64).toNat = 16777216 := rfl; omega
        have htlLe : totLen.toNat ≤ E.bs.length := E.htlBound _ _ hu64Full h32 hmax
        have hlenT : (E.bs.take totLen.toNat).length = totLen.toNat := List.length_take_of_le htlLe
        have hfitT : (E.bs.take totLen.toNat).length < 2 ^ 64 := by rw [hlenT]; omega
        have hspT := univ_bytes_split_at mvPtr E.bs totLen.toNat htlLe (by omega)
        have hbvTl : BitVec.ofNat 64 totLen.toNat = totLen :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt totLen.isLt])
        unfold sfCursorMem at hm2
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic =>
            rename_i m2' hm2'
            let F2 := M.inv rt st1 E.roots ⋆
              lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
              M.rawSlack stRaw 80 tokSt ⋆
              bytes (mvPtr + BitVec.ofNat 64 totLen.toNat) (E.bs.drop totLen.toNat) ⋆ Fout
            have hm2T : (sfCursorMem stRaw mvPtr (BitVec.ofNat 64 (E.bs.take totLen.toNat).length)
                (BitVec.ofNat 64 8) 0#32 0#32 ⋆ bytes mvPtr (E.bs.take totLen.toNat) ⋆ F2) m2' := by
              have hre : (bytes mvPtr E.bs ⋆ (M.inv rt st1 E.roots ⋆
                  lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
                  M.rawSlack stRaw 80 tokSt ⋆ Fout ⋆
                  cell64 stRaw mvPtr ⋆ cell64 (stRaw + 8#64) totLen ⋆ cell64 (stRaw + 16#64) 8#64 ⋆
                  cell (t := i32) (stRaw + 24#64) 0#32 ⋆
                  cell (t := i32) (stRaw + 28#64) 0#32)) m2' :=
                by rw [hsp8]; framecalc using hm2'
              rw [hspT] at hre
              rw [hlenT, hbvTl]; unfold sfCursorMem; dsimp only [F2]; framecalc using hre
            refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
            refine ⟨hcRo,
              mvPtr, E.bs.take totLen.toNat, 8, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT,
              hm2T, fun mag pos2 err2 m3 hpos2 hm3 herr2 hu1 => ?_⟩
            have he2 : err2 = 0#32 := herr2.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he2
            obtain ⟨hp2, hu1Eq⟩ := hu1 rfl
            have hp2E : pos2 = 12 := by omega
            subst hp2E
            refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
            refine ⟨hcRo,
              mvPtr, E.bs.take totLen.toNat, 12, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT,
              hm3, fun nn32 pos3 err3 m4 hpos3 hm4 herr3 hu2 => ?_⟩
            apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
            have he3 : err3 = 0#32 := herr3.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he3
            obtain ⟨hp3, hu2Eq⟩ := hu2 rfl
            have hp3E : pos3 = 16 := by omega
            subst hp3E
            refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
            refine ⟨hcRo,
              mvPtr, E.bs.take totLen.toNat, 16, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT,
              hm4, fun nl32 pos4 err4 m5 hpos4 hm5 herr4 hu3 => ?_⟩
            apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
            have he4 : err4 = 0#32 := herr4.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he4
            obtain ⟨hp4, hu3Eq⟩ := hu3 rfl
            have hp4E : pos4 = 20 := by omega
            subst hp4E
            refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
            refine ⟨hcRo,
              mvPtr, E.bs.take totLen.toNat, 20, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT,
              hm5, fun ne32 pos5 err5 m6 hpos5 hm6 herr5 hu4 => ?_⟩
            apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
            have he5 : err5 = 0#32 := herr5.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he5
            obtain ⟨hp5, hu4Eq⟩ := hu4 rfl
            have hp5E : pos5 = 24 := by omega
            subst hp5E
            refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
            refine ⟨hcRo,
              mvPtr, E.bs.take totLen.toNat, 24, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT,
              hm6, fun np32 pos6 err6 m7 hpos6 hm7 herr6 hu5 => ?_⟩
            apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
            have he6 : err6 = 0#32 := herr6.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he6
            obtain ⟨hp6, hu5Eq⟩ := hu5 rfl
            have hp6E : pos6 = 28 := by omega
            subst hp6E
            refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
            refine ⟨hcRo,
              mvPtr, E.bs.take totLen.toNat, 28, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT,
              hm7, fun resv pos7 err7 m8 hpos7 hm8 herr7 hu6 => ?_⟩
            have he7 : err7 = 0#32 := herr7.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he7
            obtain ⟨hp7, hu6Eq⟩ := hu6 rfl
            have hp7E : pos7 = 32 := by omega
            subst hp7E
            let nn := nn32.setWidth 64; let nl := nl32.setWidth 64
            let ne := ne32.setWidth 64; let np := np32.setWidth 64
            have hnnN : nn.toNat = nn32.toNat := bv64_setWidth32_toNat nn32
            have hnlN : nl.toNat = nl32.toNat := bv64_setWidth32_toNat nl32
            have hneN : ne.toNat = ne32.toNat := bv64_setWidth32_toNat ne32
            have hnpN : np.toNat = np32.toNat := bv64_setWidth32_toNat np32
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only [Blocks.get] at hJ2
              have hFail2 : _J2 () m8 := by
                apply hJ2; clear hJ2
                have hCps := decode_mv_free_st_cps (rc := 13#32) (F := bytes mvPtr E.bs ⋆ Fout)
                  (mF := m8) hp1 hliveSt hneSt
                  (by rw [hspT]; dsimp only [F2] at hm8; framecalc using hm8)
                  fun st' m' hp' hm' => E.herr 13#32 st' bagEmpty m' (by decide) hp'
                    (by rw [bagAdd_empty_left]; dsimp only [Fout] at hm'; framecalc using hm')
                refine sf_wp_call_m hFree (mheapFreeObjSpec_mono M) hCps
                  (fun () _ (hq : Q (13#32, ()) _) => FC.Head.head_wp_ret rfl hq)
              clear hJ2
              obtain ⟨Rchk, hm8Chk⟩ : ∃ Rchk, (cell (t := i32) (stRaw + 24#64) 0#32 ⋆ Rchk) m8 := by
                unfold sfCursorMem at hm8; exact ⟨_, by framecalc using hm8⟩
              clear hm8 hm2 hm2T hm3 hm4 hm5 hm6 hm7
              by_cases h1 : mag ≠ 0x564D4B4C#32; · sym => fsteps
              have hmEq : mag = 0x564D4B4C#32 := Classical.not_not.mp h1; subst hmEq
              by_cases h2 : resv ≠ 0#32; · sym => fsteps
              have hrEq : resv = 0#32 := Classical.not_not.mp h2; subst hrEq
              by_cases h3 : (65536#64 : BitVec 64).ult nn = true; · sym => fsteps
              have h3f : (65536#64 : BitVec 64).ult nn = false := Bool.eq_false_iff.mpr h3
              by_cases h4 : (65536#64 : BitVec 64).ult nl = true; · sym => fsteps
              have h4f : (65536#64 : BitVec 64).ult nl = false := Bool.eq_false_iff.mpr h4
              by_cases h5 : (65536#64 : BitVec 64).ult ne = true; · sym => fsteps
              have h5f : (65536#64 : BitVec 64).ult ne = false := Bool.eq_false_iff.mpr h5
              by_cases h6 : np32.setWidth 64 = 0#64; · sym => fsteps
              by_cases h7 : (256#64 : BitVec 64).ult np = true; · sym => fsteps
              have h7f : (256#64 : BitVec 64).ult np = false := Bool.eq_false_iff.mpr h7
              exfalso; apply hbad
              have hbn : nn.toNat ≤ 65536 := by
                unfold BitVec.ult at h3f; simp only [decide_eq_false_iff_not] at h3f
                have : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega
              have hbl : nl.toNat ≤ 65536 := by
                unfold BitVec.ult at h4f; simp only [decide_eq_false_iff_not] at h4f
                have : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega
              have hbe : ne.toNat ≤ 65536 := by
                unfold BitVec.ult at h5f; simp only [decide_eq_false_iff_not] at h5f
                have : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega
              have hbp1 : 1 ≤ np.toNat :=
                Nat.pos_of_ne_zero fun h => h6 (BitVec.eq_of_toNat_eq h)
              have hbp2 : np.toNat ≤ 256 := by
                unfold BitVec.ult at h7f; simp only [decide_eq_false_iff_not] at h7f
                have : (256#64 : BitVec 64).toNat = 256 := rfl; omega
              exact ⟨totLen.toNat, nn.toNat, nl.toNat, ne.toNat, np.toNat, h32, hmax, htlLe,
                hu64Full, by simpa [univMagicLkmv] using hu1Eq, by rw [hnnN]; exact hu2Eq,
                by rw [hnlN]; exact hu3Eq, by rw [hneN]; exact hu4Eq, by rw [hnpN]; exact hu5Eq,
                by simpa using hu6Eq, hbn, hbl, hbe, hbp1, hbp2⟩

private abbrev decMvAlloc3Expr (rt outMv stRaw nn nl ne np : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        decMvPostAllocExpr rt outMv stRaw nn nl ne np) Blocks.nil)
      (fun Js => Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
          args := (Arg.var ne, Arg.imm (t := i64) 0, ()) } fun p46 =>
        Expr.jnz (Arg.var p46.fst)
          (Expr.call (as := [i64, i64]) (bs := [i64]) "lk_sf_alloc_zero_u64s"
            (Arg.var rt, Arg.var ne, ()) fun p47 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (stRaw + 32#64), Arg.imm (t := i64) 32, ()) } fun p48 =>
              Expr.store (t := i64) (Arg.var p47.fst) (Arg.var p48.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (stRaw + 32#64), Arg.imm (t := i64) 32, ()) } fun p49 =>
                  Expr.load i64 (Arg.var p49.fst) fun ld =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                        args := (Arg.var ld, Arg.imm (t := i64) 0, ()) } fun p50 =>
                      Expr.jnz (Arg.var p50.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (stRaw + 32#64), Arg.imm (t := i64) 16, ()) }
                          fun p51 =>
                          Expr.load i64 (Arg.var p51.fst) fun ld =>
                            Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                              (Arg.var rt, Arg.var ld, Arg.var nl, ()) fun _ =>
                              Expr.load i64 (Arg.var (stRaw + 32#64)) fun ld =>
                                Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                                  (Arg.var rt, Arg.var ld, Arg.var nn, ()) fun _ =>
                                  Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                                    (Arg.var rt, Arg.var stRaw, ()) fun _ =>
                                    Expr.ret (Arg.imm (t := i32) 15, ()))
                        (Expr.jump Js.fst ())))
          (Expr.jump Js.fst ()))) Blocks.nil)
    (fun Js => Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
        args := (Arg.var nl, Arg.imm (t := i64) 0, ()) } fun p45 =>
      Expr.jnz (Arg.var p45.fst)
        (Expr.call (as := [i64, i64]) (bs := [i64]) "lk_sf_alloc_zero_u64s"
          (Arg.var rt, Arg.var nl, ()) fun p46 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (stRaw + 32#64), Arg.imm (t := i64) 16, ()) } fun p47 =>
            Expr.store (t := i64) (Arg.var p46.fst) (Arg.var p47.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (stRaw + 32#64), Arg.imm (t := i64) 16, ()) } fun p48 =>
                Expr.load i64 (Arg.var p48.fst) fun ld =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      args := (Arg.var ld, Arg.imm (t := i64) 0, ()) } fun p49 =>
                    Expr.jnz (Arg.var p49.fst)
                      (Expr.load i64 (Arg.var (stRaw + 32#64)) fun ld =>
                        Expr.call (as := [i64, i64, i64]) (bs := []) "lk_sf_free_obj_array"
                          (Arg.var rt, Arg.var ld, Arg.var nn, ()) fun _ =>
                          Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                            (Arg.var rt, Arg.var stRaw, ()) fun _ =>
                            Expr.ret (Arg.imm (t := i32) 15, ()))
                      (Expr.jump Js.fst ())))
        (Expr.jump Js.fst ()))) Blocks.nil)
  (fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
      args := (Arg.var nn, Arg.imm (t := i64) 0, ()) } fun p44 =>
    Expr.jnz (Arg.var p44.fst)
      (Expr.call (as := [i64, i64]) (bs := [i64]) "lk_sf_alloc_zero_u64s"
        (Arg.var rt, Arg.var nn, ()) fun p45 =>
        Expr.store (t := i64) (Arg.var p45.fst) (Arg.var (stRaw + 32#64))
          (Expr.load i64 (Arg.var (stRaw + 32#64)) fun ld =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                args := (Arg.var ld, Arg.imm (t := i64) 0, ()) } fun p46 =>
              Expr.jnz (Arg.var p46.fst)
                (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                  (Arg.var rt, Arg.var stRaw, ()) fun _ => Expr.ret (Arg.imm (t := i32) 15, ()))
                (Expr.jump Js.fst ())))
      (Expr.jump Js.fst ()))

private theorem dec_mv_alloc3_wp {roMem : Mem 64} {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" (mheapFreeObjSpec (lkDecodeModelRo roMem)))
    (hAlloc : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec (lkDecodeModelRo roMem)))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec (lkDecodeModelRo roMem)))
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec (lkDecodeModelRo roMem)))
    (hDecNames : Γ.Has "lk_sf_dec_names" (drBlobDecNamesSpec roMem))
    (hDecLevels : Γ.Has "lk_sf_dec_levels" (drBlobDecLevelsSpec roMem))
    (hDecExprs : Γ.Has "lk_sf_dec_exprs" (drBlobDecExprsSpec roMem))
    (hDecMv : Γ.Has "lk_sf_dec_mode_v_spec" (drBlobDecMvSpec roMem))
    {rt mvPtr outMv stRaw nn nl ne np : BitVec 64} {tlM : Nat}
    {st1 : (lkDecodeModelRo roMem).St} {tokSt : (lkDecodeModelRo roMem).RawTok}
    {m0 mA : Mem 64} {Q : Post [i32]} {X : XPost}
    (houtRo : drNotInRo roMem outMv 72)
    (E : DecMvCtx (lkDecodeModelRo roMem) rt mvPtr outMv m0 Q)
    (h32M : 32 ≤ tlM) (hmaxM : tlM ≤ 16777216) (htlLeM : tlM ≤ E.bs.length)
    (hu64M : univDecU64 E.bs = some (tlM, E.bs.drop 8))
    (hmagM : univDecU32 ((E.bs.take tlM).drop 8) = some (univMagicLkmv, (E.bs.take tlM).drop 12))
    (hnnM : univDecU32 ((E.bs.take tlM).drop 12) = some (nn.toNat, (E.bs.take tlM).drop 16))
    (hnlM : univDecU32 ((E.bs.take tlM).drop 16) = some (nl.toNat, (E.bs.take tlM).drop 20))
    (hneM : univDecU32 ((E.bs.take tlM).drop 20) = some (ne.toNat, (E.bs.take tlM).drop 24))
    (hnpM : univDecU32 ((E.bs.take tlM).drop 24) = some (np.toNat, (E.bs.take tlM).drop 28))
    (hresM : univDecU32 ((E.bs.take tlM).drop 28) = some (0, (E.bs.take tlM).drop 32))
    (hbn : nn.toNat ≤ 65536) (hbl : nl.toNat ≤ 65536) (hbe : ne.toNat ≤ 65536)
    (hbp1 : 1 ≤ np.toNat) (hbp2 : np.toNat ≤ 256)
    (hp1 : (lkDecodeModelRo roMem).PreservesRoots E.st st1 E.roots)
    (hliveSt : (lkDecodeModelRo roMem).rawLive st1 stRaw 80 tokSt)
    (hneSt : ∀ q sz tk, (lkDecodeModelRo roMem).rawLive E.st q sz tk → q ≠ stRaw)
    (hmA : ((lkDecodeModelRo roMem).inv rt st1 E.roots ⋆
      sfCursorMem stRaw mvPtr (BitVec.ofNat 64 tlM) (BitVec.ofNat 64 32) 0#32 0#32 ⋆
      bytes mvPtr (E.bs.take tlM) ⋆ bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆
      lkSfDecTablesMem (stRaw + 32#64) 0#64 nn 0#64 nl 0#64 ne ⋆
      (lkDecodeModelRo roMem).rawSlack stRaw 80 tokSt ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 E.mvPad ⋆ E.R) mA) :
    wp Γ Q X (decMvAlloc3Expr rt outMv stRaw nn nl ne np) mA := by
  let M := lkDecodeModelRo roMem
  have hrt := E.hrt; have hfit := E.hfit
  have hspT := univ_bytes_split_at mvPtr E.bs tlM htlLeM (by omega)
  let Fout := sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 E.mvPad ⋆ E.R
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jn, ⟨⟩⟩ ⟨hJn, _⟩; dsimp only [Blocks.get] at hJn
    have hAfterN (npP : BitVec 64) (stN : M.St) (tokN : Option M.RawTok) (mN : Mem 64)
        (hpN : M.PreservesRoots E.st stN E.roots) (hliveStN : M.rawLive stN stRaw 80 tokSt)
        (hneN : npP ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ npP)
        (hdisjStN : npP ≠ 0#64 → stRaw ≠ npP)
        (hmN : (M.inv rt stN E.roots ⋆
          sfCursorMem stRaw mvPtr (BitVec.ofNat 64 tlM) (BitVec.ofNat 64 32) 0#32 0#32 ⋆
          bytes mvPtr (E.bs.take tlM) ⋆ bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆
          lkSfDecTablesMem (stRaw + 32#64) npP nn 0#64 nl 0#64 ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
          optRawArray64 M stN npP (List.replicate nn.toNat 0#64) tokN ⋆ Fout) mN) :
        _Jn () mN := by
      apply hJn; clear hJn; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jl, ⟨⟩⟩ ⟨hJl, _⟩; dsimp only [Blocks.get] at hJl
        have hAfterL (lpP : BitVec 64) (stL : M.St) (tokL : Option M.RawTok) (mL : Mem 64)
            (hpL : M.PreservesRoots E.st stL E.roots) (hliveStL : M.rawLive stL stRaw 80 tokSt)
            (hneL : lpP ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ lpP)
            (hdisjStL : lpP ≠ 0#64 → stRaw ≠ lpP)
            (hdisjNL : npP ≠ 0#64 → lpP ≠ 0#64 → npP ≠ lpP)
            (hmL : (M.inv rt stL E.roots ⋆
              sfCursorMem stRaw mvPtr (BitVec.ofNat 64 tlM) (BitVec.ofNat 64 32) 0#32 0#32 ⋆
              bytes mvPtr (E.bs.take tlM) ⋆ bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆
              lkSfDecTablesMem (stRaw + 32#64) npP nn lpP nl 0#64 ne ⋆ M.rawSlack stRaw 80 tokSt ⋆
              optRawArray64 M stL npP (List.replicate nn.toNat 0#64) tokN ⋆
              optRawArray64 M stL lpP (List.replicate nl.toNat 0#64) tokL ⋆ Fout) mL) :
            _Jl () mL := by
          apply hJl; clear hJl; sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; dsimp only [Blocks.get] at hJe
            have hAfterE (epP : BitVec 64) (stE : M.St) (tokE : Option M.RawTok) (mE : Mem 64)
                (hpE : M.PreservesRoots E.st stE E.roots)
                (hliveStE : M.rawLive stE stRaw 80 tokSt)
                (hneE : epP ≠ 0#64 → ∀ q sz tk, M.rawLive E.st q sz tk → q ≠ epP)
                (hdisjStE : epP ≠ 0#64 → stRaw ≠ epP)
                (hdisjNE : npP ≠ 0#64 → epP ≠ 0#64 → npP ≠ epP)
                (hdisjLE : lpP ≠ 0#64 → epP ≠ 0#64 → lpP ≠ epP)
                (hmE : (M.inv rt stE E.roots ⋆
                  sfCursorMem stRaw mvPtr (BitVec.ofNat 64 tlM) (BitVec.ofNat 64 32) 0#32 0#32 ⋆
                  bytes mvPtr (E.bs.take tlM) ⋆
                  bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆
                  lkSfDecTablesMem (stRaw + 32#64) npP nn lpP nl epP ne ⋆
                  M.rawSlack stRaw 80 tokSt ⋆
                  optRawArray64 M stE npP (List.replicate nn.toNat 0#64) tokN ⋆
                  optRawArray64 M stE lpP (List.replicate nl.toNat 0#64) tokL ⋆
                  optRawArray64 M stE epP (List.replicate ne.toNat 0#64) tokE ⋆ Fout) mE) :
                _Je () mE := by
              apply hJe; clear hJe
              exact dec_mv_post_alloc_wp hFree hFreeArr hFreeMv hDecNames hDecLevels hDecExprs
                hDecMv houtRo E
                ⟨stE, h32M, hmaxM, htlLeM, h32M, hu64M, hmagM, hnnM, hnlM, hneM, hnpM,
                hresM, hbn, hbl, hbe, hbp1, hbp2, hpE, hliveStE, hneSt, hneN, hneL, hneE, hdisjStN,
                hdisjStL, hdisjStE, hdisjNL, hdisjNE, hdisjLE,
                by dsimp only [Fout] at hmE; framecalc using hmE⟩
            clear hJe
            by_cases hne0 : ne = 0#64
            · subst hne0
              have hgo := hAfterE 0#64 stL none mL hpL hliveStL (fun h => absurd rfl h)
                (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
                (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero]
                    have hnil := optRawArray64_nil M stL hmL; framecalc using hnil)
              clear hAfterE; sym => fsteps
            · have hnePos : 0 < ne.toNat :=
                Nat.pos_of_ne_zero fun h => hne0 (BitVec.eq_of_toNat_eq h)
              have hneGt : (0#64 : BitVec 64).ult ne = true := by simp [BitVec.ult, hnePos]
              sym => fsteps; ftactic =>
                refine sf_wp_call_m hAlloc (univAllocZeroU64sSpec_mono M) ?_ (fun _ _ h => h)
                refine ⟨by dsimp only [Arg.val]; omega, stL, E.roots,
                  sfCursorMem stRaw mvPtr (BitVec.ofNat 64 tlM) (BitVec.ofNat 64 32) 0#32 0#32 ⋆
                  bytes mvPtr (E.bs.take tlM) ⋆
                  bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆
                  lkSfDecTablesMem (stRaw + 32#64) npP nn lpP nl 0#64 ne ⋆
                  M.rawSlack stRaw 80 tokSt ⋆
                  optRawArray64 M stL npP (List.replicate nn.toNat 0#64) tokN ⋆
                  optRawArray64 M stL lpP (List.replicate nl.toNat 0#64) tokL ⋆ Fout,
                  by framecalc using hmL,
                  fun stO mO hpO hmO => by
                    clear hAfterE; unfold lkSfDecTablesMem at hmO; sym => fsteps_nogrp; ftactic =>
                      rename_i mO1 hmO1
                      have hCps := decode_mv_oom_exprs_cps (mvPtr := mvPtr)
                        (lenCur := BitVec.ofNat 64 tlM) (pos := 32) (nn := nn) (nl := nl)
                        (ne := ne) (tokN := tokN) (tokL := tokL) (F := bytes mvPtr E.bs ⋆ Fout)
                        (m1 := mO1) hrt (by omega) (by omega) (hpL.trans hpO)
                        (hpO.2 _ _ _ hliveStL) hneSt hneN hneL hdisjStN hdisjStL hdisjNL
                        (by rw [hspT]; unfold lkSfDecTablesMem; dsimp only [Fout]
                            have h1 := optRawArray64_preserve (st' := stO)
                              (fun t hl => hpO.2 npP _ t hl) (m := mO1) (by framecalc using hmO1)
                            have h2 := optRawArray64_preserve (st' := stO)
                              (fun t hl => hpO.2 lpP _ t hl) (m := mO1) (by framecalc using h1)
                            framecalc using h2)
                        fun st' ex' m' hp' hm' => E.herr 15#32 st' ex' m' (by decide) hp'
                          (by dsimp only [Fout] at hm'; framecalc using hm')
                      refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) hCps
                        fun () m2 ⟨⟨_, hm2N⟩, h3⟩ => by
                        sym => fsteps; ftactic =>
                          refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) h3
                            fun () m3 h4 => sf_wp_call_m hFree (mheapFreeObjSpec_mono M) h4
                              fun () _ (hq : Q (15#32, ()) _) => FC.Head.head_wp_ret rfl hq,
                  fun epP stE tokE mE _ hepNe hpE hliveE hfreshE hmE => ?_⟩
                have ⟨_, hmLN⟩ : ∃ R1,
                    (optRawArray64 M stL npP (List.replicate nn.toNat 0#64) tokN ⋆ R1) mL :=
                  ⟨_, by framecalc using hmL⟩
                have ⟨_, hmLL⟩ : ∃ R1,
                    (optRawArray64 M stL lpP (List.replicate nl.toNat 0#64) tokL ⋆ R1) mL :=
                  ⟨_, by framecalc using hmL⟩
                unfold lkSfDecTablesMem at hmE; sym => fsteps; ftactic =>
                  rename_i mE1 hmE1
                  exact hAfterE epP stE (some tokE) mE1 (hpL.trans hpE) (hpE.2 _ _ _ hliveStL)
                    (fun _ q sz tk hl => hfreshE q sz tk (hpL.2 q sz tk hl))
                    (fun _ => hfreshE stRaw 80 tokSt hliveStL)
                    (fun hnp' _ =>
                      let ⟨tN, hlN⟩ := optRawArray64_rawLive_of_ne_zero hmLN hnp'
                      hfreshE npP _ tN hlN)
                    (fun hlp' _ =>
                      let ⟨tL, hlL⟩ := optRawArray64_rawLive_of_ne_zero hmLL hlp'
                      hfreshE lpP _ tL hlL)
                    (by have h1 := optRawArray64_preserve (st' := stE)
                          (fun t hl => hpE.2 npP _ t hl) (m := mE1) (by framecalc using hmE1)
                        have h2 := optRawArray64_preserve (st' := stE)
                          (fun t hl => hpE.2 lpP _ t hl) (m := mE1) (by framecalc using h1)
                        unfold lkSfDecTablesMem; dsimp only [Fout]; framecalc using h2)
        clear hJl
        by_cases hnl0 : nl = 0#64
        · subst hnl0
          have hgo := hAfterL 0#64 stN none mN hpN hliveStN (fun h => absurd rfl h)
            (fun h => absurd rfl h) (fun _ h => absurd rfl h)
            (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero]
                have hnil := optRawArray64_nil M stN hmN; framecalc using hnil)
          clear hAfterL; sym => fsteps
        · have hnlPos : 0 < nl.toNat := Nat.pos_of_ne_zero fun h => hnl0 (BitVec.eq_of_toNat_eq h)
          have hnlGt : (0#64 : BitVec 64).ult nl = true := by simp [BitVec.ult, hnlPos]
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hAlloc (univAllocZeroU64sSpec_mono M) ?_ (fun _ _ h => h)
            refine ⟨by dsimp only [Arg.val]; omega, stN, E.roots,
              sfCursorMem stRaw mvPtr (BitVec.ofNat 64 tlM) (BitVec.ofNat 64 32) 0#32 0#32 ⋆
              bytes mvPtr (E.bs.take tlM) ⋆ bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆
              lkSfDecTablesMem (stRaw + 32#64) npP nn 0#64 nl 0#64 ne ⋆
              M.rawSlack stRaw 80 tokSt ⋆
              optRawArray64 M stN npP (List.replicate nn.toNat 0#64) tokN ⋆ Fout,
              by framecalc using hmN,
              fun stO mO hpO hmO => by
                clear hAfterL; unfold lkSfDecTablesMem at hmO; sym => fsteps_nogrp; ftactic =>
                  rename_i mO1 hmO1
                  have hCps := decode_mv_oom_levels_cps (mvPtr := mvPtr)
                    (lenCur := BitVec.ofNat 64 tlM) (pos := 32) (nn := nn) (nl := nl) (ep := 0#64)
                    (ne := ne) (tokN := tokN) (F := bytes mvPtr E.bs ⋆ Fout) (m1 := mO1) hrt
                    (by omega) (hpN.trans hpO) (hpO.2 _ _ _ hliveStN) hneSt hneN hdisjStN
                    (by rw [hspT]; unfold lkSfDecTablesMem; dsimp only [Fout]
                        have h1 := optRawArray64_preserve (st' := stO)
                          (fun t hl => hpO.2 npP _ t hl) (m := mO1) (by framecalc using hmO1)
                        framecalc using h1)
                    fun st' ex' m' hp' hm' => E.herr 15#32 st' ex' m' (by decide) hp'
                      (by dsimp only [Fout] at hm'; framecalc using hm')
                  refine sf_wp_call_m hFreeArr (univFreeObjArraySpec_mono M) hCps fun () m2 h3 =>
                    sf_wp_call_m hFree (mheapFreeObjSpec_mono M) h3
                      fun () _ (hq : Q (15#32, ()) _) => FC.Head.head_wp_ret rfl hq,
              fun lpP stL tokL mL _ hlpNe hpL hliveL hfreshL hmL => ?_⟩
            have ⟨_, hmNN⟩ : ∃ R1,
                (optRawArray64 M stN npP (List.replicate nn.toNat 0#64) tokN ⋆ R1) mN :=
              ⟨_, by framecalc using hmN⟩
            unfold lkSfDecTablesMem at hmL; sym => fsteps; ftactic =>
              rename_i mL1 hmL1
              exact hAfterL lpP stL (some tokL) mL1 (hpN.trans hpL) (hpL.2 _ _ _ hliveStN)
                (fun _ q sz tk hl => hfreshL q sz tk (hpN.2 q sz tk hl))
                (fun _ => hfreshL stRaw 80 tokSt hliveStN)
                (fun hnp' _ =>
                  let ⟨tN, hlN⟩ := optRawArray64_rawLive_of_ne_zero hmNN hnp'
                  hfreshL npP _ tN hlN)
                (by have h1 := optRawArray64_preserve (st' := stL)
                      (fun t hl => hpL.2 npP _ t hl) (m := mL1) (by framecalc using hmL1)
                    unfold lkSfDecTablesMem; dsimp only [Fout]; framecalc using h1)
    clear hJn
    by_cases hnn0 : nn = 0#64
    · subst hnn0
      have hgo := hAfterN 0#64 st1 none mA hp1 hliveSt (fun h => absurd rfl h)
        (fun h => absurd rfl h)
        (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero]
            have hnil := optRawArray64_nil M st1 hmA; dsimp only [Fout]; framecalc using hnil)
      clear hAfterN; sym => fsteps
    · have hnnPos : 0 < nn.toNat := Nat.pos_of_ne_zero fun h => hnn0 (BitVec.eq_of_toNat_eq h)
      have hnnGt : (0#64 : BitVec 64).ult nn = true := by simp [BitVec.ult, hnnPos]
      sym => fsteps; ftactic =>
        refine sf_wp_call_m hAlloc (univAllocZeroU64sSpec_mono M) ?_ (fun _ _ h => h)
        refine ⟨by dsimp only [Arg.val]; omega, st1, E.roots,
          sfCursorMem stRaw mvPtr (BitVec.ofNat 64 tlM) (BitVec.ofNat 64 32) 0#32 0#32 ⋆
          bytes mvPtr (E.bs.take tlM) ⋆ bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆
          lkSfDecTablesMem (stRaw + 32#64) 0#64 nn 0#64 nl 0#64 ne ⋆
          M.rawSlack stRaw 80 tokSt ⋆ Fout,
          by dsimp only [Fout]; framecalc using hmA,
          fun stO mO hpO hmO => by
            clear hAfterN; unfold lkSfDecTablesMem at hmO; sym => fsteps_nogrp; ftactic =>
              rename_i mO1 hmO1
              have hCps := decode_mv_free_st_cps (rt := rt) (mvPtr := mvPtr)
                (lenCur := BitVec.ofNat 64 tlM) (pos := 32) (err := 0#32)
                (np := 0#64) (nn := nn) (lp := 0#64) (nl := nl) (ep := 0#64) (ne := ne)
                (rc := 15#32) (F := bytes mvPtr E.bs ⋆ Fout)
                (mF := mO1) (hp1.trans hpO) (hpO.2 _ _ _ hliveSt) hneSt
                (by rw [hspT]; unfold lkSfDecTablesMem; framecalc using hmO1)
                fun st' m' hp' hm' => E.herr 15#32 st' bagEmpty m' (by decide) hp'
                  (by rw [bagAdd_empty_left]; dsimp only [Fout] at hm'; framecalc using hm')
              refine sf_wp_call_m hFree (mheapFreeObjSpec_mono M) hCps
                fun () _ (hq : Q (15#32, ()) _) => FC.Head.head_wp_ret rfl hq,
          fun npP stN tokN mN _ hnpNe hpN hliveN hfreshN hmN => ?_⟩
        unfold lkSfDecTablesMem at hmN; sym => fsteps; ftactic =>
          rename_i mN1 hmN1
          exact hAfterN npP stN (some tokN) mN1 (hp1.trans hpN) (hpN.2 _ _ _ hliveSt)
            (fun _ q sz tk hl => hfreshN q sz tk (hp1.2 q sz tk hl))
            (fun _ => hfreshN stRaw 80 tokSt hliveSt)
            (by unfold lkSfDecTablesMem; framecalc using hmN1)

private theorem dec_mv_valid_hdr_wp {roMem : Mem 64} {Γ : Env}
    (hMal : Γ.Has "c0_mheap_malloc" (mheapMallocObjSpec (lkDecodeModelRo roMem)))
    (hFree : Γ.Has "c0_mheap_free" (mheapFreeObjSpec (lkDecodeModelRo roMem)))
    (hU32 : Γ.Has "lk_sf_cur_u32" (drBlobCurU32Spec roMem))
    (hU64 : Γ.Has "lk_sf_cur_u64" (drBlobCurU64Spec roMem))
    (hAlloc : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec (lkDecodeModelRo roMem)))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec (lkDecodeModelRo roMem)))
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec (lkDecodeModelRo roMem)))
    (hDecNames : Γ.Has "lk_sf_dec_names" (drBlobDecNamesSpec roMem))
    (hDecLevels : Γ.Has "lk_sf_dec_levels" (drBlobDecLevelsSpec roMem))
    (hDecExprs : Γ.Has "lk_sf_dec_exprs" (drBlobDecExprsSpec roMem))
    (hDecMv : Γ.Has "lk_sf_dec_mode_v_spec" (drBlobDecMvSpec roMem))
    {rt mvPtr outMv : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (houtRo : drNotInRo roMem outMv 72)
    (E : DecMvCtx (lkDecodeModelRo roMem) rt mvPtr outMv m Q) (hval : mvHasValidHeader E.bs) :
    Func.wp Γ lk_sf_decode_mode_v_blob.body (rt, mvPtr, outMv, ()) m Q X := by
  let M := lkDecodeModelRo roMem
  have hrt := E.hrt; have hmv := E.hmv; have hout := E.hout
  have h8 := E.h8; have hfit := E.hfit
  rcases hval with ⟨tlM, nnM, nlM, neM, npM, h32M, hmaxM, htlLeM, hu64M, hmagM, hnnM, hnlM,
    hneM, hnpM, hresM, hbnM, hblM, hbeM, hbp1M, hbp2M⟩
  have hsp8 := univ_bytes_split_at mvPtr E.bs 8 h8 (by omega)
  have hlen8 : (E.bs.take 8).length = 8 := List.length_take_of_le h8
  let Fout := sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 E.mvPad ⋆ E.R
  dsimp [lk_sf_decode_mode_v_blob]; unfold Func.wp lk_sf_decode_mode_v_blob_body
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hMal (mheapMallocObjSpec_mono M) ?_ (fun _ _ h => h)
    refine ⟨by decide, E.st, E.roots, bytes mvPtr E.bs ⋆ Fout,
      by have hm0 := E.hm; dsimp only [Fout]; framecalc using hm0,
      fun stO mO hpO hmO => by
        sym => fsteps; ftactic =>
          exact E.herr 15#32 stO bagEmpty mO (by decide) hpO
            (by rw [bagAdd_empty_left]; dsimp only [Fout] at hmO; framecalc using hmO),
      fun stRaw st1 tokSt m1 hstNe hp1 hliveSt hneSt hm1 => ?_⟩
    have hstRo : drNotInRo roMem stRaw 80 :=
      dr_rawSlack_notInRo (tok := tokSt) (m := m1) (by framecalc using hm1)
    have hcRo : drNotInRo roMem stRaw 32 := fun i hi => hstRo i (by omega)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm1'⟩ := region80_to_cursor_tables (p := stRaw)
      (m := m1) (R := M.inv rt st1 E.roots ⋆ M.rawSlack stRaw 80 tokSt ⋆ bytes mvPtr E.bs ⋆ Fout)
      (by framecalc using hm1)
    clear hm1; unfold sfCursorMem lkSfDecTablesMem at hm1'; sym => fsteps; ftactic =>
      rename_i mInit hmInit; rw [hsp8] at hmInit
      refine sf_wp_call_m hU64 (drBlobCurU64Spec_mono roMem) ?_ (fun _ _ h => h)
      refine ⟨hcRo,
        mvPtr, E.bs.take 8, 0, 0#32, 0#32, M.inv rt st1 E.roots ⋆
        lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
        M.rawSlack stRaw 80 tokSt ⋆ bytes (mvPtr + 8#64) (E.bs.drop 8) ⋆ Fout,
        Nat.zero_le _, by rw [hlen8]; decide,
        by rw [hlen8]; unfold sfCursorMem lkSfDecTablesMem; framecalc using hmInit,
        fun totLen pos1 err1 m2 hpos1 hm2 herr1 hu64 => ?_⟩
      clear hmInit
      have he1 : err1 = 0#32 := herr1.mpr ⟨rfl, by rw [hlen8]; decide⟩; subst he1
      obtain ⟨hpos1Eq, hu64Eq⟩ := hu64 rfl
      have hpos1E : pos1 = 8 := by omega
      subst hpos1E
      rw [List.drop_zero] at hu64Eq
      have hu64Full := univDecU64_of_take8 h8 hu64Eq
      rw [hu64M] at hu64Full
      have htlEq : totLen.toNat = tlM := (Prod.mk.inj (Option.some.inj hu64Full)).1.symm
      have hlt32f : totLen.ult 32#64 = false := by
        unfold BitVec.ult
        exact decide_eq_false (by have : (32#64 : BitVec 64).toNat = 32 := rfl; omega)
      have hgtMaxF : (16777216#64 : BitVec 64).ult totLen = false := by
        unfold BitVec.ult
        exact decide_eq_false (by have : (16777216#64 : BitVec 64).toNat = 16777216 := rfl; omega)
      have hlenT : (E.bs.take tlM).length = tlM := List.length_take_of_le htlLeM
      have hfitT : (E.bs.take tlM).length < 2 ^ 64 := by rw [hlenT]; omega
      have hspT := univ_bytes_split_at mvPtr E.bs tlM htlLeM (by omega)
      have hbvTl : BitVec.ofNat 64 tlM = totLen :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htlEq])
      unfold sfCursorMem at hm2
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J1, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps; ftactic =>
          rename_i m2' hm2'
          let F2 := M.inv rt st1 E.roots ⋆
            lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
            M.rawSlack stRaw 80 tokSt ⋆
            bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆ Fout
          have hm2T : (sfCursorMem stRaw mvPtr (BitVec.ofNat 64 (E.bs.take tlM).length)
              (BitVec.ofNat 64 8) 0#32 0#32 ⋆ bytes mvPtr (E.bs.take tlM) ⋆ F2) m2' := by
            have hre : (bytes mvPtr E.bs ⋆ (M.inv rt st1 E.roots ⋆
                lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
                M.rawSlack stRaw 80 tokSt ⋆ Fout ⋆
                cell64 stRaw mvPtr ⋆ cell64 (stRaw + 8#64) totLen ⋆ cell64 (stRaw + 16#64) 8#64 ⋆
                cell (t := i32) (stRaw + 24#64) 0#32 ⋆
                cell (t := i32) (stRaw + 28#64) 0#32)) m2' :=
              by rw [hsp8]; framecalc using hm2'
            rw [hspT] at hre
            rw [hlenT, hbvTl]; unfold sfCursorMem; dsimp only [F2]; framecalc using hre
          refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
          refine ⟨hcRo,
            mvPtr, E.bs.take tlM, 8, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT, hm2T,
            fun mag pos2 err2 m3 hpos2 hm3 herr2 hu1 => ?_⟩
          have he2 : err2 = 0#32 := herr2.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he2
          obtain ⟨hp2, hu1Eq⟩ := hu1 rfl
          have hp2E : pos2 = 12 := by omega
          subst hp2E
          refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
          refine ⟨hcRo,
            mvPtr, E.bs.take tlM, 12, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT, hm3,
            fun nn32 pos3 err3 m4 hpos3 hm4 herr3 hu2 => ?_⟩
          apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
          have he3 : err3 = 0#32 := herr3.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he3
          obtain ⟨hp3, hu2Eq⟩ := hu2 rfl
          have hp3E : pos3 = 16 := by omega
          subst hp3E
          refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
          refine ⟨hcRo,
            mvPtr, E.bs.take tlM, 16, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT, hm4,
            fun nl32 pos4 err4 m5 hpos4 hm5 herr4 hu3 => ?_⟩
          apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
          have he4 : err4 = 0#32 := herr4.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he4
          obtain ⟨hp4, hu3Eq⟩ := hu3 rfl
          have hp4E : pos4 = 20 := by omega
          subst hp4E
          refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
          refine ⟨hcRo,
            mvPtr, E.bs.take tlM, 20, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT, hm5,
            fun ne32 pos5 err5 m6 hpos5 hm6 herr5 hu4 => ?_⟩
          apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
          have he5 : err5 = 0#32 := herr5.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he5
          obtain ⟨hp5, hu4Eq⟩ := hu4 rfl
          have hp5E : pos5 = 24 := by omega
          subst hp5E
          refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
          refine ⟨hcRo,
            mvPtr, E.bs.take tlM, 24, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT, hm6,
            fun np32 pos6 err6 m7 hpos6 hm7 herr6 hu5 => ?_⟩
          apply FC.Head.head_wp_zext rfl (by decide); dsimp only [Arg.val]
          have he6 : err6 = 0#32 := herr6.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he6
          obtain ⟨hp6, hu5Eq⟩ := hu5 rfl
          have hp6E : pos6 = 28 := by omega
          subst hp6E
          refine sf_wp_call_m hU32 (drBlobCurU32Spec_mono roMem) ?_ (fun _ _ h => h)
          refine ⟨hcRo,
            mvPtr, E.bs.take tlM, 28, 0#32, 0#32, F2, by rw [hlenT]; omega, hfitT, hm7,
            fun resv pos7 err7 m8 hpos7 hm8 herr7 hu6 => ?_⟩
          have he7 : err7 = 0#32 := herr7.mpr ⟨rfl, by rw [hlenT]; omega⟩; subst he7
          obtain ⟨hp7, hu6Eq⟩ := hu6 rfl
          have hp7E : pos7 = 32 := by omega
          subst hp7E
          let nn := nn32.setWidth 64; let nl := nl32.setWidth 64
          let ne := ne32.setWidth 64; let np := np32.setWidth 64
          have hmagEq : mag = 0x564D4B4C#32 := by
            rw [hmagM] at hu1Eq
            exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj hu1Eq)).1.symm
          have hresEq : resv = 0#32 := by
            rw [hresM] at hu6Eq
            exact BitVec.eq_of_toNat_eq (Prod.mk.inj (Option.some.inj hu6Eq)).1.symm
          have hnnEq : nn.toNat = nnM := by
            rw [bv64_setWidth32_toNat, hnnM] at *
            exact (Prod.mk.inj (Option.some.inj hu2Eq)).1.symm
          have hnlEq : nl.toNat = nlM := by
            rw [bv64_setWidth32_toNat, hnlM] at *
            exact (Prod.mk.inj (Option.some.inj hu3Eq)).1.symm
          have hneEq : ne.toNat = neM := by
            rw [bv64_setWidth32_toNat, hneM] at *
            exact (Prod.mk.inj (Option.some.inj hu4Eq)).1.symm
          have hnpEq : np.toNat = npM := by
            rw [bv64_setWidth32_toNat, hnpM] at *
            exact (Prod.mk.inj (Option.some.inj hu5Eq)).1.symm
          subst hmagEq; subst hresEq
          have hbn : nn.toNat ≤ 65536 := by omega
          have hbl : nl.toNat ≤ 65536 := by omega
          have hbe : ne.toNat ≤ 65536 := by omega
          have hbp1 : 1 ≤ np.toNat := by omega
          have hbp2 : np.toNat ≤ 256 := by omega
          have h3f : (65536#64 : BitVec 64).ult nn = false := by
            unfold BitVec.ult
            exact decide_eq_false (by have : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega)
          have h4f : (65536#64 : BitVec 64).ult nl = false := by
            unfold BitVec.ult
            exact decide_eq_false (by have : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega)
          have h5f : (65536#64 : BitVec 64).ult ne = false := by
            unfold BitVec.ult
            exact decide_eq_false (by have : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega)
          have h6ne : np ≠ 0#64 := fun h => by rw [h] at hbp1; simp at hbp1
          have h7f : (256#64 : BitVec 64).ult np = false := by
            unfold BitVec.ult
            exact decide_eq_false (by have : (256#64 : BitVec 64).toNat = 256 := rfl; omega)
          dsimp only [F2] at hm8; rw [hlenT] at hm8
          obtain ⟨Fkeep8, hFkeep8, hm8S⟩ : ∃ Fkeep8 : Mem 64 → Prop,
              Fkeep8 = (M.inv rt st1 E.roots ⋆ cell64 stRaw mvPtr ⋆
                cell64 (stRaw + 8#64) (BitVec.ofNat 64 tlM) ⋆ cell64 (stRaw + 16#64) 32#64 ⋆
                cell (t := i32) (stRaw + 28#64) 0#32 ⋆ bytes mvPtr (E.bs.take tlM) ⋆
                bytes (mvPtr + BitVec.ofNat 64 tlM) (E.bs.drop tlM) ⋆ cell64 (stRaw + 32#64) 0#64 ⋆
                cell64 (stRaw + 32#64 + 16#64) 0#64 ⋆ cell64 (stRaw + 32#64 + 32#64) 0#64 ⋆
                M.rawSlack stRaw 80 tokSt ⋆ Fout) ∧
              (cell (t := i32) (stRaw + 24#64) 0#32 ⋆ cell64 (stRaw + 32#64 + 8#64) 0#64 ⋆
                cell64 (stRaw + 32#64 + 24#64) 0#64 ⋆ cell64 (stRaw + 32#64 + 40#64) 0#64 ⋆
                Fkeep8) m8 :=
            ⟨_, rfl, by unfold sfCursorMem lkSfDecTablesMem at hm8; framecalc using hm8⟩
          clear hm8 hm2 hm2T hm3 hm4 hm5 hm6 hm7
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J2, ⟨⟩⟩ ⟨_, _⟩; sym => fsteps_nogrp; ftactic =>
              rename_i mPostHdr hmPostHdr
              exact dec_mv_alloc3_wp hFree hAlloc hFreeArr hFreeMv hDecNames hDecLevels hDecExprs
                hDecMv houtRo E h32M hmaxM htlLeM hu64M hmagM (by rw [hnnEq]; exact hnnM)
                (by rw [hnlEq]; exact hnlM) (by rw [hneEq]; exact hneM) (by rw [hnpEq]; exact hnpM)
                hresM hbn hbl hbe hbp1 hbp2 hp1 hliveSt hneSt
                (by subst hFkeep8; dsimp only [Fout] at hmPostHdr
                    unfold sfCursorMem lkSfDecTablesMem; framecalc using hmPostHdr)

public section

/-- **Master RO-Guarded `lk_sf_decode_mode_v_blob` WP on `lkDecodeModelRo roMem`:**
discharges `univDecodeModeVBlobSpec (lkDecodeModelRo roMem)` directly on compiled
`lk_sf_decode_mode_v_blob.body`, propagating `drNotInRo roMem` into every cursor and table
callee! -/
theorem lk_sf_decode_mode_v_blob_liveRo_wp (roMem : Mem 64) (Γ : Env)
    (hMal : Γ.Has "c0_mheap_malloc" (mheapMallocObjSpec (lkDecodeModelRo roMem)))
    (hFree : Γ.Has "c0_mheap_free" (mheapFreeObjSpec (lkDecodeModelRo roMem)))
    (hU32 : Γ.Has "lk_sf_cur_u32" (drBlobCurU32Spec roMem))
    (hU64 : Γ.Has "lk_sf_cur_u64" (drBlobCurU64Spec roMem))
    (hAlloc : Γ.Has "lk_sf_alloc_zero_u64s" (univAllocZeroU64sSpec (lkDecodeModelRo roMem)))
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" (univFreeObjArraySpec (lkDecodeModelRo roMem)))
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec (lkDecodeModelRo roMem)))
    (hDecNames : Γ.Has "lk_sf_dec_names" (drBlobDecNamesSpec roMem))
    (hDecLevels : Γ.Has "lk_sf_dec_levels" (drBlobDecLevelsSpec roMem))
    (hDecExprs : Γ.Has "lk_sf_dec_exprs" (drBlobDecExprsSpec roMem))
    (hDecMv : Γ.Has "lk_sf_dec_mode_v_spec" (drBlobDecMvSpec roMem)) :
    ∀ (rt mvPtr outMv : BitVec 64) m Q X,
      drNotInRo roMem outMv 72 →
      univDecodeModeVBlobSpec (lkDecodeModelRo roMem) (rt, mvPtr, outMv, ()) m Q X →
      Func.wp Γ lk_sf_decode_mode_v_blob.body (rt, mvPtr, outMv, ()) m Q X := by
  intro rt mvPtr outMv m Q X houtRo
    ⟨hrt, hmv, hout, bs, st, roots, mvPad, R, h8, hfit, htlB, hm, herr, hok⟩
  let E : DecMvCtx (lkDecodeModelRo roMem) rt mvPtr outMv m Q :=
    ⟨hrt, hmv, hout, bs, st, roots, mvPad, R, h8, hfit, htlB, hm, herr, hok⟩
  by_cases hval : mvHasValidHeader bs
  · exact dec_mv_valid_hdr_wp hMal hFree hU32 hU64 hAlloc hFreeArr hFreeMv
      hDecNames hDecLevels hDecExprs hDecMv houtRo E hval
  · exact dec_mv_bad_hdr_wp hMal hFree hU32 hU64 E hval

end

#assert_std3 drBlobCurU32Spec
#assert_std3 drBlobCurU64Spec
#assert_std3 drBlobDecNamesSpec
#assert_std3 drBlobDecLevelsSpec
#assert_std3 drBlobDecExprsSpec
#assert_std3 drBlobDecMvSpec
#assert_std3 lk_sf_decode_mode_v_blob_liveRo_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoBlob
