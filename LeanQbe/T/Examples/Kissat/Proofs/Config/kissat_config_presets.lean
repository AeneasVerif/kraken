/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Config.kissat_config_presets
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_set_watermark
public import LeanQbe.T.Examples.Kissat.Src.Config
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Config.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep

/-!
# WP Proofs for Preset Writers (`Proofs.Config.kissat_config_presets`)

Proves `kissat_config_{default,plain,basic,sat,unsat}_wp` against `configPresetSetSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Config

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open scoped LeanQbe.T.FC

private theorem preset_post_ok {ext ext1 ext2 : List (BitVec 64)}
    {r1 val preset : BitVec 64}
    (hExt : M6ExtOk ext) (hOk : CfgPresetOk preset)
    (hInit1 : M6ExtInitOk ext1)
    (hEq1 : M6ExtInitOk ext → ext1 = ext)
    (hZero1 : ¬ M6ExtInitOk ext → ∀ j, 26 ≤ j → j < 32 → ext1[j]? = some 0#64)
    (hr1 : r1 = ext1[m6WWmBase + (4#64).toNat]?.getD 0#64)
    (hVal : val = cfgEncodeWm4 r1 preset)
    (hInit2 : M6ExtInitOk ext2)
    (hEq2 : M6ExtInitOk ext1 → ext2 = ext1.set (m6WWmBase + (4#64).toNat) val) :
    (M6ExtInitOk ext →
      ext2 = ext.set m6WmCfgIdx (cfgEncodeWm4 (ext[m6WmCfgIdx]?.getD 0#64) preset)) ∧
    ext2[m6WmCfgIdx]? = some (cfgEncodeWm4 (cfgRawWm4 ext) preset) ∧
    (M6ExtInitOk ext → ∀ j, j ≠ m6WmCfgIdx → ext2[j]? = ext[j]?) ∧
    (CfgPresetOk preset → cfgWordOfExt ext2 = preset) := by
  have hRaw : r1 = cfgRawWm4 ext := hr1.trans (wmGet_rawWm4 hExt hEq1 hZero1)
  have h2 : ext2 = ext1.set m6WmCfgIdx (cfgEncodeWm4 r1 preset) := by
    have he := hEq2 hInit1
    rw [m6WWmBase] at he
    change ext2 = ext1.set m6WmCfgIdx val at he
    rw [hVal] at he
    exact he
  have hSelf : ext2[m6WmCfgIdx]? = some (cfgEncodeWm4 (cfgRawWm4 ext) preset) := by
    rw [h2, ← hRaw]
    exact ext_set_wm_self hInit1.1 _
  refine ⟨?_, hSelf, ?_, ?_⟩
  · intro hInit
    rw [h2, hEq1 hInit, hr1, hEq1 hInit, m6WmCfg_idx_eq]
  · intro hInit j hj
    rw [h2, hEq1 hInit]
    exact ext_set_wm_ne ext _ hj
  · intro _
    exact cfgWordOfExt_after_encode hInit2 hSelf hOk

local macro "cfg_preset_wp" body:ident hWmGet:ident hWmSet:ident
    preset:ident presetOk:ident : tactic =>
  `(tactic| (
    rintro ⟨h, ⟨⟩⟩ m Q X ⟨init, ext, sw, R, hExt, hInitOf, hm, hQ⟩
    unfold Func.wp $body
    sym =>
    fsteps
    ftactic =>
      c0_hcall $hWmGet
      refine ⟨init, ext, sw, R, m6WmCfg_lt_eight, hExt, hInitOf, ?_, ?_⟩
      · framecalc
      · intro r1 ext1 m1 hInit1 hEq1 hZero1 hr1 hm1
        sym =>
        fsteps
        ftactic =>
          c0_hcall $hWmSet
          refine ⟨init, ext1, sw, R, m6WmCfg_lt_eight, hInit1.1, fun _ => hInit1, ?_, ?_⟩
          · framecalc
          · intro ext2 m2 hInit2 hEq2 _ hm2
            have hPost := preset_post_ok hExt $presetOk hInit1 hEq1 hZero1 hr1
              (val := cfgEncodeWm4 r1 $preset)
              (by simp [cfgEncodeWm4, m6WmCfgLoMask, m6WmCfgBitsMask, m6WmCfgShift,
                cfgFlagInit, cfgBitInit, $preset:ident, cfgDefault, cfgPlain, cfgBasic,
                cfgSat, cfgUnsat, cfgPlainDisableMask, cfgBasicExtraMask, cfgFlagStableOnly,
                cfgFlagTargetSat, cfgFlagRestartintSat, cfgFlagFocusedOnly, cfgBitStableOnly,
                cfgBitTargetSat, cfgBitRestartintSat, cfgBitFocusedOnly])
              hInit2 hEq2
            rcases hPost with ⟨hp1, hp2, hp3, hp4⟩
            sym =>
            fsteps
            ftactic =>
              exact hQ ext2 m2 hInit2 hp1 hp2 hp3 hp4 (by framecalc)))

public section

theorem kissat_config_default_wp (Γ : Env)
    (hWmGet : Γ.Has "kissat_get_watermark" wmGetSpec)
    (hWmSet : Γ.Has "kissat_set_watermark" wmSetSpec) :
    ∀ a m Q X, configPresetSetSpec cfgDefault a m Q X →
      Func.wp Γ Src.Config.kissat_config_default_body a m Q X := by
  cfg_preset_wp Src.Config.kissat_config_default_body hWmGet hWmSet
    cfgDefault cfgPresetOk_default

theorem kissat_config_plain_wp (Γ : Env)
    (hWmGet : Γ.Has "kissat_get_watermark" wmGetSpec)
    (hWmSet : Γ.Has "kissat_set_watermark" wmSetSpec) :
    ∀ a m Q X, configPresetSetSpec cfgPlain a m Q X →
      Func.wp Γ Src.Config.kissat_config_plain_body a m Q X := by
  cfg_preset_wp Src.Config.kissat_config_plain_body hWmGet hWmSet
    cfgPlain cfgPresetOk_plain

theorem kissat_config_basic_wp (Γ : Env)
    (hWmGet : Γ.Has "kissat_get_watermark" wmGetSpec)
    (hWmSet : Γ.Has "kissat_set_watermark" wmSetSpec) :
    ∀ a m Q X, configPresetSetSpec cfgBasic a m Q X →
      Func.wp Γ Src.Config.kissat_config_basic_body a m Q X := by
  cfg_preset_wp Src.Config.kissat_config_basic_body hWmGet hWmSet
    cfgBasic cfgPresetOk_basic

theorem kissat_config_sat_wp (Γ : Env)
    (hWmGet : Γ.Has "kissat_get_watermark" wmGetSpec)
    (hWmSet : Γ.Has "kissat_set_watermark" wmSetSpec) :
    ∀ a m Q X, configPresetSetSpec cfgSat a m Q X →
      Func.wp Γ Src.Config.kissat_config_sat_body a m Q X := by
  cfg_preset_wp Src.Config.kissat_config_sat_body hWmGet hWmSet
    cfgSat cfgPresetOk_sat

theorem kissat_config_unsat_wp (Γ : Env)
    (hWmGet : Γ.Has "kissat_get_watermark" wmGetSpec)
    (hWmSet : Γ.Has "kissat_set_watermark" wmSetSpec) :
    ∀ a m Q X, configPresetSetSpec cfgUnsat a m Q X →
      Func.wp Γ Src.Config.kissat_config_unsat_body a m Q X := by
  cfg_preset_wp Src.Config.kissat_config_unsat_body hWmGet hWmSet
    cfgUnsat cfgPresetOk_unsat

end

end LeanQbe.T.Examples.Kissat.Proofs.Config
