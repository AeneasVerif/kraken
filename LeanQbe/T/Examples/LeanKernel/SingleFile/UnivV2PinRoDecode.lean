/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundModeVWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundNb5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeBase
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Compiled-C0 `.rodata` Pin-Decode, `ToRo` Injectivity & Tier-1/Tier-3 Miss Bridge
(`SingleFile/UnivV2PinRoDecode`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev`):

1. **Exact `ToRo` Injectivity & `roCheckPinEntryPure` Soundness:**
   - `LkExprNoMData` / `LkConstInfoNoMData` mdata-free predicates (`mv_kissat` pins satisfy
     `LkConstInfoNoMData` and `isReflexive = false`).
   - Exact injectivity of `lkLevelToRo`, `lkLitToRo`, `lkBinderInfo_toU8`, `lkExprToRo` (on
     mdata-free targets), `lkConstValToRo`, `lkHintsToRo`, `lkDefSafety_toU8`, `lkQuotKind_toU8`,
     `lkInductFlags5`, and `lkRecRuleToRo`.
   - `LkPinConstMatch` and `roCheckPinEntryPure_lkConstInfo_sound`: proves `roCheckPinEntryPure
     (lkConstInfoToRo got) (lkConstInfoToRo exp) (BitVec.ofNat 32 pk) = true` implies exact
     `LkConstInfo` agreement (verbatim `got = exp` for `pk ∈ {1, 2, 3, 4, 5}` when `isReflexive =
     false`, and exact `toConstantVal` + non-unsafe agreement for `pk = 0`).
   - `LkEnvPinsMatch` / `LkEnvBlobPinsMatch` and monotonic preservation under `lkenv` extensions.
2. **Part A — Compiled `lk_sf_decode_mode_v_blob` Exact `.rodata` Decoding WP:**
   - `LkSfModeVBlobTier13Null`: identifies `LKMV` blobs whose `rslWpName`, `resOkHead`,
     `prodMkHead`, and `csWithinHead` are all `none` (e.g. `mv_kissat` and CIC-faithful
     12-pin blobs).
   - `lk_sf_decode_mode_v_blob_ro_exact_wp`: for ANY `LKMV` byte slice in `.rodata` decoded by
     `decodeLkmvBlob bs = some blob`, proves compiled `lk_sf_decode_mode_v_blob` decodes all 6
     trigger fields identically (putting `0#64` in all 4 Tier-1/Tier-3 pointer slots when
     `LkSfModeVBlobTier13Null blob`) and every `i < blob.pins.length` pin entry to exact
     `(blob.pins[i].name, blob.pins[i].expected, blob.pins[i].pinKind)`.
3. **Unconditional Tier-1 & Tier-3 Miss on Null Heads:**
   - `lk_sf_v2_native_bin_cb_miss_of_null_heads`, `lk_sf_v2_mode_v_cb_miss_of_null_heads`, and
     `lk_sf_v2_accel_cb_reduces_to_nb5_of_null_heads`: whenever `roH = 0#64 ∧ pm = 0#64 ∧
     cw = 0#64`, compiled Tier-1 (`lk_sf_v2_native_bin_cb`) and Tier-3 (`lk_sf_v2_mode_v_cb`)
     unconditionally return `0#64`, reducing `lk_sf_v2_accel_cb` strictly to Tier-2
     (`lk_sf_v2_native_bin5_cb`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinRoDecode

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Accel.Hook.Spec TypeChecker.EngineWpState
open SingleFile.Decode SingleFile.Kernel SingleFile.KernelV2 SingleFile.Wp SingleFile.Wp2
open SingleFile.ConcreteWitnesses SingleFile.KissatWitness
open SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.FullWpDecode
open SingleFile.UnivCanonAxiomsWpBase
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8 SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivDecodeBridgeWpBase SingleFile.UnivDecodeBridgeWpSpecs
open SingleFile.UnivArenaTotalSafetyWpLoop
open SingleFile.UnivModeVTotalSafeBase
open SingleFile.UnivV2DriverWpRo
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PinRoDecode leaked arch imports: {arch.toList}"

private theorem prd_list_map_inj {α β : Type} {f : α → β} (hinj : ∀ {a b}, f a = f b → a = b)
    {xs ys : List α} (h : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hinj h.1, ih h.2]

private theorem prd_bv8_ite_inj {a b : Bool}
    (h : (if a then (1#8 : BitVec 8) else 0#8) = (if b then 1#8 else 0#8)) : a = b := by
  cases a <;> cases b <;> simp at h <;> rfl

private theorem prd_u8_toBitVec_nat {n m : Nat}
    (h : n.toUInt8.toBitVec = m.toUInt8.toBitVec) : n % 256 = m % 256 := by
  have h1 := congrArg BitVec.toNat h
  simpa [UInt8.toNat_toBitVec, Nat.toUInt8] using h1

private theorem prd_u8_eq_cw (bs : List UInt8) : univDecU8 bs = ConcreteWitnesses.sfDecU8 bs := by
  cases bs <;> rfl

private theorem prd_u32_eq_cw (bs : List UInt8) :
    univDecU32 bs = ConcreteWitnesses.sfDecU32 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rfl

private theorem prd_u64_eq_cw (bs : List UInt8) :
    univDecU64 bs = ConcreteWitnesses.sfDecU64 bs := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem prd_bytes_eq_cw :
    ∀ n bs, univDecBytesExact n bs = ConcreteWitnesses.sfDecBytesExact n bs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: r => by
    simp only [univDecBytesExact, ConcreteWitnesses.sfDecBytesExact, prd_bytes_eq_cw k r]

private theorem prd_str_eq_cw (bs : List UInt8) :
    univDecString bs = ConcreteWitnesses.sfDecString bs := by
  unfold univDecString ConcreteWitnesses.sfDecString
  rw [prd_u32_eq_cw]; cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl | some p => dsimp only [bind, Option.bind]; split <;> simp [prd_bytes_eq_cw]

private theorem prd_idxListAux_eq_cw {α : Type} (t : Array α) :
    ∀ n bs, univDecIdxListAux t n bs = ConcreteWitnesses.sfDecIdxListAux t n bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecIdxListAux ConcreteWitnesses.sfDecIdxListAux
    rw [prd_u32_eq_cw]; cases ConcreteWitnesses.sfDecU32 bs with
    | none => rfl
    | some p =>
      dsimp only [bind, Option.bind]
      cases t[p.1]? with | none => rfl | some _ => dsimp; rw [prd_idxListAux_eq_cw t k p.2]

private theorem prd_idxList_eq_cw {α : Type} (t : Array α) (bs : List UInt8) :
    univDecIdxList t bs = ConcreteWitnesses.sfDecIdxList t bs := by
  unfold univDecIdxList ConcreteWitnesses.sfDecIdxList
  rw [prd_u32_eq_cw]; cases ConcreteWitnesses.sfDecU32 bs with
  | none => rfl | some p => dsimp only [bind, Option.bind]; split <;> simp [prd_idxListAux_eq_cw]

private theorem prd_namesAux_eq_cw :
    ∀ n acc bs, univDecNamesAux n acc bs = ConcreteWitnesses.sfDecNamesAux n acc bs
  | 0, _, _ => rfl
  | k + 1, acc, bs => by
    unfold univDecNamesAux ConcreteWitnesses.sfDecNamesAux
    simp only [prd_u8_eq_cw, prd_u32_eq_cw, prd_u64_eq_cw, prd_str_eq_cw]
    cases ConcreteWitnesses.sfDecU8 bs with
    | none => rfl
    | some p =>
      dsimp only [bind, Option.bind]
      split; · exact prd_namesAux_eq_cw k _ _
      split
      · cases ConcreteWitnesses.sfDecU32 p.2 with
        | none => rfl
        | some p2 =>
          dsimp only [Option.bind]; cases acc[p2.1]? with
          | none => rfl
          | some _ =>
            dsimp only [Option.bind]; cases ConcreteWitnesses.sfDecString p2.2 with
            | none => rfl | some _ => dsimp; exact prd_namesAux_eq_cw k _ _
      split
      · cases ConcreteWitnesses.sfDecU32 p.2 with
        | none => rfl
        | some p2 =>
          dsimp only [Option.bind]; cases ConcreteWitnesses.sfDecU64 p2.2 with
          | none => rfl
          | some _ =>
            dsimp only [Option.bind]; cases acc[p2.1]? with
            | none => rfl | some _ => dsimp; exact prd_namesAux_eq_cw k _ _
      · rfl

private theorem prd_limbsAux_eq_cw :
    ∀ n bs, univDecLimbsAux n bs = ConcreteWitnesses.sfDecLimbsAux n bs
  | 0, _ => rfl
  | k + 1, bs => by
    unfold univDecLimbsAux ConcreteWitnesses.sfDecLimbsAux
    rw [prd_u64_eq_cw]; cases ConcreteWitnesses.sfDecU64 bs with
    | none => rfl | some p => dsimp only [bind, Option.bind]; rw [prd_limbsAux_eq_cw k p.2]

private theorem prd_limbsToNat_eq_cw :
    ∀ ls, univLimbsToNat ls = ConcreteWitnesses.sfLimbsToNat ls
  | [] => rfl
  | _ :: ws => by simp [univLimbsToNat, ConcreteWitnesses.sfLimbsToNat, prd_limbsToNat_eq_cw ws]

private theorem prd_bi_eq_cw (n : Nat) :
    univDecBinderInfo n = ConcreteWitnesses.sfDecBinderInfo n := by
  rcases n with _ | _ | _ | _ <;> rfl

private theorem prd_levelsAux_sound (ns : Array LkName) :
    ∀ (k : Nat) (acc res : Array LkLevel) (b r : List UInt8),
      univDecLevelsAux ns k acc b = some (res, r) →
      ConcreteWitnesses.sfDecLevelsAux ns k acc b = some (res, r)
  | 0, acc, res, _, _, h => by
    simp only [univDecLevelsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | k + 1, acc, res, b, r, h => by
    unfold univDecLevelsAux at h; rw [prd_u8_eq_cw] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨tag, b1⟩, htag, h⟩; dsimp only at h
    unfold ConcreteWitnesses.sfDecLevelsAux; rw [htag]; dsimp only [bind, Option.bind]
    by_cases ht0 : (tag == 0) = true
    · simp only [ht0, ↓reduceIte] at h ⊢; exact prd_levelsAux_sound ns k _ _ _ _ h
    simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte, prd_u32_eq_cw] at h ⊢
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨u, b2⟩, hu, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨lu, hlu, h⟩; dsimp only at h
      rw [hu]; dsimp only [Option.bind]; rw [hlu]; dsimp only [Option.bind]
      split at h; · cases h
      exact prd_levelsAux_sound ns k _ _ _ _ h
    simp only [ht1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases ht23 : ((tag == 2) || (tag == 3)) = true
    · simp only [ht23, ↓reduceIte, prd_u32_eq_cw] at h ⊢
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨u, b2⟩, hu, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨v, b3⟩, hv, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨lu, hlu, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨lv, hlv, h⟩; dsimp only at h
      rw [hu]; dsimp only [Option.bind]; rw [hv]; dsimp only [Option.bind]
      rw [hlu]; dsimp only [Option.bind]; rw [hlv]; dsimp only [Option.bind]
      split at h; · cases h
      exact prd_levelsAux_sound ns k _ _ _ _ h
    simp only [ht23, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases ht4 : (tag == 4) = true
    · simp only [ht4, ↓reduceIte, prd_u32_eq_cw] at h ⊢
      rcases Option.bind_eq_some_iff.mp h with ⟨⟨ni, b2⟩, hni, h⟩
      rcases Option.bind_eq_some_iff.mp h with ⟨nm, hnm, h⟩; dsimp only at h
      rw [hni]; dsimp only [Option.bind]; rw [hnm]; dsimp only [Option.bind]
      exact prd_levelsAux_sound ns k _ _ _ _ h
    simp only [ht4, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem prd_exprOne_sound {ns : Array LkName} {ls : Array LkLevel} {acc : Array LkExpr}
    {b r : List UInt8} {e : LkExpr} (h : univDecExprOne ns ls acc b = some (e, r)) :
    ConcreteWitnesses.sfDecExprOne ns ls acc b = some (e, r) := by
  unfold univDecExprOne at h; rw [prd_u8_eq_cw] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tag, b1⟩, htag, h⟩; dsimp only at h
  unfold ConcreteWitnesses.sfDecExprOne; rw [htag]; dsimp only [bind, Option.bind]
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte, prd_u64_eq_cw] at h ⊢
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨bv, b2⟩, hbv, h⟩; dsimp only at h
    rw [hbv]; dsimp only [Option.bind]
    split at h; · exact h
    · cases h
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simpa only [prd_u8_eq_cw, prd_u32_eq_cw, prd_u64_eq_cw, prd_str_eq_cw, prd_idxList_eq_cw,
      prd_limbsAux_eq_cw, prd_limbsToNat_eq_cw, prd_bi_eq_cw, bind, Option.bind] using h

private theorem prd_exprsAux_sound (ns : Array LkName) (ls : Array LkLevel) :
    ∀ (k : Nat) (acc res : Array LkExpr) (b r : List UInt8),
      univDecExprsAux ns ls k acc b = some (res, r) →
      ConcreteWitnesses.sfDecExprsAux ns ls k acc b = some (res, r)
  | 0, acc, res, _, _, h => by
    simp only [univDecExprsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | k + 1, acc, res, b, r, h => by
    unfold univDecExprsAux at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨e, b1⟩, he, h⟩
    unfold ConcreteWitnesses.sfDecExprsAux
    rw [prd_exprOne_sound he]; dsimp only [bind, Option.bind]
    exact prd_exprsAux_sound ns ls k _ _ _ _ h

private theorem prd_hints_eq_cw (bs : List UInt8) :
    univDecHints bs = ConcreteWitnesses.sfDecHints bs := by
  unfold univDecHints ConcreteWitnesses.sfDecHints
  simp only [prd_u8_eq_cw, prd_u32_eq_cw]

private theorem prd_pinOne_of_cw {ns : Array LkName} {es : Array LkExpr}
    {b r : List UInt8} {p : LkSfPinSpec}
    (h : ConcreteWitnesses.sfDecPinOne ns es b = some (p, r)) :
    univDecPinOne ns es b = some (⟨p.name, p.expected, p.pinKind⟩, r) := by
  unfold ConcreteWitnesses.sfDecPinOne at h
  rcases Option.bind_eq_some_iff.mp h with ⟨p1, h1, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨p2, h2, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨nm, hnm, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨p3, h3, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨p4, h4, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨ty, hty, h⟩
  unfold univDecPinOne
  simp only [prd_u8_eq_cw, prd_u32_eq_cw, prd_u64_eq_cw, prd_idxList_eq_cw,
    prd_hints_eq_cw, h1, h2, hnm, h3, h4, hty, bind, Option.bind]
  by_cases hk0 : (p1.1 == 0) = true
  · simp only [hk0, ↓reduceIte] at h ⊢
    rcases Option.bind_eq_some_iff.mp h with ⟨p5, h5, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨val, hv, h⟩
    simp only [h5, hv, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk1 : (p1.1 == 1) = true
  · simp only [hk1, ↓reduceIte] at h ⊢
    rcases Option.bind_eq_some_iff.mp h with ⟨p5, h5, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨val, hv, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p6, h6, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p7, h7, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨saf, hsaf, h⟩
    have hcl : univDecSafetyClamp p7.1 = saf := by
      unfold ConcreteWitnesses.sfDecSafety at hsaf
      match p7.1, hsaf with | 0, rfl => rfl | 1, rfl => rfl | 2, rfl => rfl
    simp only [h5, hv, h6, h7, hcl, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  simp only [hk1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk2 : (p1.1 == 2) = true
  · simp only [hk2, ↓reduceIte] at h ⊢
    rcases Option.bind_eq_some_iff.mp h with ⟨p5, h5, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p6, h6, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p7, h7, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p8, h8, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p9, h9, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p10, h10, h⟩
    simp only [h5, h6, h7, h8, h9, h10, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  simp only [hk2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk3 : (p1.1 == 3) = true
  · simp only [hk3, ↓reduceIte] at h ⊢
    rcases Option.bind_eq_some_iff.mp h with ⟨p5, h5, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨indNm, hind, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p6, h6, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p7, h7, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p8, h8, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p9, h9, h⟩
    simp only [h5, hind, h6, h7, h8, h9, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  simp only [hk3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases hk5 : (p1.1 == 5) = true
  · simp only [hk5, ↓reduceIte] at h ⊢
    rcases Option.bind_eq_some_iff.mp h with ⟨p5, h5, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨qk, hqk, h⟩
    have hcl : univDecQuotKindClamp p5.1 = qk := by
      unfold ConcreteWitnesses.sfDecQuotKind at hqk
      match p5.1, hqk with | 0, rfl => rfl | 1, rfl => rfl | 2, rfl => rfl | 3, rfl => rfl
    simp only [h5, hcl, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hp, hrem⟩; rw [← hp, ← hrem]; exact ⟨rfl, rfl⟩
  · simp only [hk5, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem prd_pinsAux_of_cw {ns : Array LkName} {es : Array LkExpr} :
    ∀ (k : Nat) (b r : List UInt8) (ps : List LkSfPinSpec),
      ConcreteWitnesses.sfDecPinsAux ns es k b = some (ps, r) →
      univDecPinsAux ns es k b = some (ps.map fun p => ⟨p.name, p.expected, p.pinKind⟩, r)
  | 0, _, _, _, h => by
    simp only [ConcreteWitnesses.sfDecPinsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | k + 1, b, r, ps, h => by
    unfold ConcreteWitnesses.sfDecPinsAux at h
    rcases Option.bind_eq_some_iff.mp h with ⟨p1, h1, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p2, h2, h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    unfold univDecPinsAux
    rw [prd_pinOne_of_cw h1]; dsimp only [bind, Option.bind]
    rw [prd_pinsAux_of_cw k p1.2 p2.2 p2.1 h2]; rfl

private theorem prd_sfEvalExprsRev_one_len (ns : List LkName) (ls : List LkLevel)
    (e : SfExprEnc) (len : Nat) (acc r : List LkExpr)
    (h : sfEvalExprsRev ns ls [e] len acc = some r) : r.length = acc.length + 1 := by
  cases e with
  | bvar _ | litNat _ | litNatBig _ => simp [sfEvalExprsRev] at h; subst h; rfl
  | sort _ =>
    simp only [sfEvalExprsRev] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | const _ lvs =>
    simp only [sfEvalExprsRev] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    by_cases hgt : lvs.length > 256
    · simp only [hgt, ↓reduceIte] at h; cases h
    · simp only [hgt, ↓reduceIte] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | app _ _ =>
    simp only [sfEvalExprsRev] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; injection h with h; subst h; rfl
  | lam _ _ _ _ | forallE _ _ _ _ =>
    simp only [sfEvalExprsRev] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩; injection h with h; subst h; rfl

private theorem prd_kwEvalExprsAux_eq_rev (ns : List LkName) (ls : List LkLevel)
    (exprs : List KwExprEnc) (acc : List LkExpr) :
    kwEvalExprsAux (Array.mk ns) (Array.mk ls) exprs (Array.mk acc) =
      (kwEvalExprsRev ns ls exprs acc.length acc.reverse).map (fun r => Array.mk r.reverse) := by
  induction exprs generalizing acc with
  | nil => simp [kwEvalExprsAux, kwEvalExprsRev]
  | cons ex rest ih =>
    cases ex with
    | base e =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sfEvalExprsAux_eq_rev]
      cases h1 : sfEvalExprsRev ns ls [e] acc.length acc.reverse with
      | none => rfl
      | some r1 =>
        simp only [Option.map_some]
        have hlen : r1.reverse.length = acc.length + 1 := by
          rw [List.length_reverse, prd_sfEvalExprsRev_one_len ns ls e acc.length acc.reverse r1 h1,
            List.length_reverse]
        change kwEvalExprsAux _ _ _ _ = _
        rw [ih r1.reverse, hlen, List.reverse_reverse]; rfl
    | litStr s =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sf_arr_push_mk]
      have h := ih (acc ++ [.lit (.strVal s.toUTF8.data.toList)])
      simpa [List.reverse_append] using h

public section

/-! ## 1. MData-Free Predicates & Exact `ToRo` Injectivity Suite -/

/-- Structural predicate asserting that an `LkExpr` contains no `.mdata` wrapper nodes. -/
@[expose] def LkExprNoMData : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a => LkExprNoMData f ∧ LkExprNoMData a
  | .lam _ ty bd _ | .forallE _ ty bd _ => LkExprNoMData ty ∧ LkExprNoMData bd
  | .letE _ ty val bd _ => LkExprNoMData ty ∧ LkExprNoMData val ∧ LkExprNoMData bd
  | .mdata _ _ => False
  | .proj _ _ st => LkExprNoMData st

/-- Structural predicate asserting that an `LkConstInfo` has no `.mdata` nodes in its type,
value, or recursor rules. -/
@[expose] def LkConstInfoNoMData : LkConstInfo → Prop
  | .axInfo v => LkExprNoMData v.toConstantVal.type
  | .defnInfo v => LkExprNoMData v.toConstantVal.type ∧ LkExprNoMData v.value
  | .thmInfo v => LkExprNoMData v.toConstantVal.type ∧ LkExprNoMData v.value
  | .opaqueInfo v => LkExprNoMData v.toConstantVal.type ∧ LkExprNoMData v.value
  | .quotInfo v => LkExprNoMData v.toConstantVal.type
  | .inductInfo v => LkExprNoMData v.toConstantVal.type
  | .ctorInfo v => LkExprNoMData v.toConstantVal.type
  | .recInfo v =>
    LkExprNoMData v.toConstantVal.type ∧ ∀ rr ∈ v.rules, LkExprNoMData rr.rhs

/-- Decidable Boolean checker for `LkExprNoMData`. -/
@[expose] def lkExprNoMDataBool : LkExpr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => lkExprNoMDataBool f && lkExprNoMDataBool a
  | .lam _ ty bd _ | .forallE _ ty bd _ => lkExprNoMDataBool ty && lkExprNoMDataBool bd
  | .letE _ ty val bd _ =>
    lkExprNoMDataBool ty && lkExprNoMDataBool val && lkExprNoMDataBool bd
  | .mdata _ _ => false
  | .proj _ _ st => lkExprNoMDataBool st

/-- Decidable Boolean checker for `LkConstInfoNoMData`. -/
@[expose] def lkConstInfoNoMDataBool : LkConstInfo → Bool
  | .axInfo v => lkExprNoMDataBool v.toConstantVal.type
  | .defnInfo v => lkExprNoMDataBool v.toConstantVal.type && lkExprNoMDataBool v.value
  | .thmInfo v => lkExprNoMDataBool v.toConstantVal.type && lkExprNoMDataBool v.value
  | .opaqueInfo v => lkExprNoMDataBool v.toConstantVal.type && lkExprNoMDataBool v.value
  | .quotInfo v => lkExprNoMDataBool v.toConstantVal.type
  | .inductInfo v => lkExprNoMDataBool v.toConstantVal.type
  | .ctorInfo v => lkExprNoMDataBool v.toConstantVal.type
  | .recInfo v =>
    lkExprNoMDataBool v.toConstantVal.type && v.rules.all fun rr => lkExprNoMDataBool rr.rhs

/-- Soundness of `lkExprNoMDataBool` into `LkExprNoMData`. -/
theorem lkExprNoMData_of_bool {e : LkExpr} (h : lkExprNoMDataBool e = true) : LkExprNoMData e := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => trivial
  | app f a ihf iha =>
    simp only [lkExprNoMDataBool, Bool.and_eq_true] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ ty bd _ iht ihb | forallE _ ty bd _ iht ihb =>
    simp only [lkExprNoMDataBool, Bool.and_eq_true] at h
    exact ⟨iht h.1, ihb h.2⟩
  | letE _ ty val bd _ iht ihv ihb =>
    simp only [lkExprNoMDataBool, Bool.and_eq_true] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | mdata _ _ _ => simp [lkExprNoMDataBool] at h
  | proj _ _ st ihs => exact ihs h

/-- Soundness of `lkConstInfoNoMDataBool` into `LkConstInfoNoMData`. -/
theorem lkConstInfoNoMData_of_bool {ci : LkConstInfo} (h : lkConstInfoNoMDataBool ci = true) :
    LkConstInfoNoMData ci := by
  cases ci with
  | axInfo v | quotInfo v | inductInfo v | ctorInfo v =>
    exact lkExprNoMData_of_bool h
  | defnInfo v | thmInfo v | opaqueInfo v =>
    simp only [lkConstInfoNoMDataBool, Bool.and_eq_true] at h
    exact ⟨lkExprNoMData_of_bool h.1, lkExprNoMData_of_bool h.2⟩
  | recInfo v =>
    simp only [lkConstInfoNoMDataBool, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨lkExprNoMData_of_bool h.1, fun rr hrr => lkExprNoMData_of_bool (h.2 rr hrr)⟩

/-- Exact injectivity of `lkLevelToRo`. -/
theorem lkLevelToRo_inj {a b : LkLevel} (h : lkLevelToRo a = lkLevelToRo b) : a = b := by
  induction a generalizing b with
  | zero => cases b <;> simp [lkLevelToRo] at h; rfl
  | succ u ih =>
    cases b with
    | succ v => simp only [lkLevelToRo, RoLevelVal.succ.injEq] at h; rw [ih h]
    | _ => simp [lkLevelToRo] at h
  | max u1 v1 ihu ihv =>
    cases b with
    | max u2 v2 =>
      simp only [lkLevelToRo, RoLevelVal.max.injEq] at h; rw [ihu h.1, ihv h.2]
    | _ => simp [lkLevelToRo] at h
  | imax u1 v1 ihu ihv =>
    cases b with
    | imax u2 v2 =>
      simp only [lkLevelToRo, RoLevelVal.imax.injEq] at h; rw [ihu h.1, ihv h.2]
    | _ => simp [lkLevelToRo] at h
  | param n1 =>
    cases b with
    | param n2 =>
      simp only [lkLevelToRo, RoLevelVal.param.injEq] at h; rw [lkNameToRo_inj h]
    | _ => simp [lkLevelToRo] at h
  | mvar n1 =>
    cases b with
    | mvar n2 =>
      simp only [lkLevelToRo, RoLevelVal.mvar.injEq] at h; rw [lkNameToRo_inj h]
    | _ => simp [lkLevelToRo] at h

/-- Exact injectivity of `lkLitToRo`. -/
theorem lkLitToRo_inj {a b : LkLiteral} (h : lkLitToRo a = lkLitToRo b) : a = b := by
  cases a with
  | natVal n1 =>
    cases b with
    | natVal n2 => simp only [lkLitToRo, RoLitVal.natVal.injEq] at h; rw [h]
    | strVal _ => simp [lkLitToRo] at h
  | strVal s1 =>
    cases b with
    | natVal _ => simp [lkLitToRo] at h
    | strVal s2 =>
      simp only [lkLitToRo, RoLitVal.strVal.injEq] at h
      rw [List.append_cancel_right h]

/-- Exact injectivity of `LkBinderInfo.toU8`. -/
theorem lkBinderInfo_toU8_inj {a b : LkBinderInfo} (h : a.toU8 = b.toU8) : a = b := by
  cases a <;> cases b <;> simp [LkBinderInfo.toU8] at h <;> rfl

/-- Exact injectivity of `lkExprToRo` whenever the target expression is mdata-free. -/
theorem lkExprToRo_inj_of_noMData {a b : LkExpr} (hb : LkExprNoMData b)
    (h : lkExprToRo a = lkExprToRo b) : a = b := by
  induction a generalizing b with
  | bvar i1 =>
    cases b <;> simp only [lkExprToRo, RoExprVal.bvar.injEq, reduceCtorEq] at h
    rw [h.2]
  | fvar id1 =>
    cases b with
    | fvar id2 => simp only [lkExprToRo, RoExprVal.fvar.injEq] at h; rw [lkNameToRo_inj h.2]
    | _ => simp [lkExprToRo] at h
  | mvar id1 =>
    cases b with
    | mvar id2 => simp only [lkExprToRo, RoExprVal.mvar.injEq] at h; rw [lkNameToRo_inj h.2]
    | _ => simp [lkExprToRo] at h
  | sort u1 =>
    cases b with
    | sort u2 => simp only [lkExprToRo, RoExprVal.sort.injEq] at h; rw [lkLevelToRo_inj h.2]
    | _ => simp [lkExprToRo] at h
  | const n1 us1 =>
    cases b with
    | const n2 us2 =>
      simp only [lkExprToRo, RoExprVal.const.injEq] at h
      rw [lkNameToRo_inj h.2.1, prd_list_map_inj lkLevelToRo_inj h.2.2]
    | _ => simp [lkExprToRo] at h
  | app f1 a1 ihf iha =>
    cases b with
    | app f2 a2 =>
      dsimp only [LkExprNoMData] at hb
      simp only [lkExprToRo, RoExprVal.app.injEq] at h
      rw [ihf hb.1 h.2.1, iha hb.2 h.2.2]
    | _ => simp [lkExprToRo] at h
  | lam n1 t1 bd1 bi1 iht ihb =>
    cases b with
    | lam n2 t2 bd2 bi2 =>
      dsimp only [LkExprNoMData] at hb
      simp only [lkExprToRo, RoExprVal.lam.injEq] at h
      rw [lkNameToRo_inj h.2.2.1, iht hb.1 h.2.2.2.1, ihb hb.2 h.2.2.2.2,
        lkBinderInfo_toU8_inj h.2.1]
    | _ => simp [lkExprToRo] at h
  | forallE n1 t1 bd1 bi1 iht ihb =>
    cases b with
    | forallE n2 t2 bd2 bi2 =>
      dsimp only [LkExprNoMData] at hb
      simp only [lkExprToRo, RoExprVal.forallE.injEq] at h
      rw [lkNameToRo_inj h.2.2.1, iht hb.1 h.2.2.2.1, ihb hb.2 h.2.2.2.2,
        lkBinderInfo_toU8_inj h.2.1]
    | _ => simp [lkExprToRo] at h
  | letE n1 t1 v1 bd1 nd1 iht ihv ihb =>
    cases b with
    | letE n2 t2 v2 bd2 nd2 =>
      dsimp only [LkExprNoMData] at hb
      simp only [lkExprToRo, RoExprVal.letE.injEq] at h
      rw [lkNameToRo_inj h.2.2.1, iht hb.1 h.2.2.2.1, ihv hb.2.1 h.2.2.2.2.1,
        ihb hb.2.2 h.2.2.2.2.2, prd_bv8_ite_inj h.2.1]
    | _ => simp [lkExprToRo] at h
  | lit l1 =>
    cases b with
    | lit l2 => simp only [lkExprToRo, RoExprVal.lit.injEq] at h; rw [lkLitToRo_inj h.2]
    | _ => simp [lkExprToRo] at h
  | mdata _ _ _ =>
    cases b with
    | mdata _ _ => exact False.elim hb
    | _ => simp [lkExprToRo] at h
  | proj s1 i1 st1 ihs =>
    cases b with
    | proj s2 i2 st2 =>
      dsimp only [LkExprNoMData] at hb
      simp only [lkExprToRo, RoExprVal.proj.injEq] at h
      rw [lkNameToRo_inj h.2.1, h.2.2.1, ihs hb h.2.2.2]
    | _ => simp [lkExprToRo] at h

/-- Exact injectivity of `lkConstValToRo` whenever the target type is mdata-free. -/
theorem lkConstValToRo_inj_of_noMData {a b : LkConstantVal} (hb : LkExprNoMData b.type)
    (h : lkConstValToRo a = lkConstValToRo b) : a = b := by
  cases a; cases b
  simp only [lkConstValToRo, RoConstVal.mk.injEq] at h
  rw [lkNameToRo_inj h.1, prd_list_map_inj lkNameToRo_inj h.2.1,
    lkExprToRo_inj_of_noMData hb h.2.2]

/-- Exact injectivity of `lkHintsToRo`. -/
theorem lkHintsToRo_inj {a b : LkReducibilityHints} (h : lkHintsToRo a = lkHintsToRo b) :
    a = b := by
  cases a with
  | opaqueHint => cases b <;> simp [lkHintsToRo] at h; rfl
  | abbrevHint => cases b <;> simp [lkHintsToRo] at h; rfl
  | regularHint h1 =>
    cases b with
    | regularHint h2 =>
      simp only [lkHintsToRo, RoHintsVal.regular.injEq] at h
      have hb0 := prd_u8_toBitVec_nat h.1
      have hb1 := prd_u8_toBitVec_nat h.2.1
      have hb2 := prd_u8_toBitVec_nat h.2.2.1
      have hb3 := prd_u8_toBitVec_nat h.2.2.2
      have hlt1 : h1.toNat < 2 ^ 32 := h1.isLt
      have hlt2 : h2.toNat < 2 ^ 32 := h2.isLt
      exact congrArg LkReducibilityHints.regularHint (BitVec.eq_of_toNat_eq (by omega))
    | _ => simp [lkHintsToRo] at h

/-- Exact injectivity of `LkDefSafety.toU8`. -/
theorem lkDefSafety_toU8_inj {a b : LkDefSafety} (h : a.toU8 = b.toU8) : a = b := by
  cases a <;> cases b <;> simp [LkDefSafety.toU8] at h <;> rfl

/-- Exact injectivity of `LkQuotKind.toU8`. -/
theorem lkQuotKind_toU8_inj {a b : LkQuotKind} (h : a.toU8 = b.toU8) : a = b := by
  cases a <;> cases b <;> simp [LkQuotKind.toU8] at h <;> rfl

/-- Exact injectivity of `lkInductFlags5` on all 5 Lean `4.38.0` `InductiveVal` booleans. -/
theorem lkInductFlags5_inj {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Bool}
    (h : lkInductFlags5 a1 a2 a3 a4 a5 = lkInductFlags5 b1 b2 b3 b4 b5) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 := by
  have hbits : ∀ (c1 c2 c3 c4 c5 : Bool),
      (lkInductFlags5 c1 c2 c3 c4 c5).getLsbD 0 = c1 ∧
      (lkInductFlags5 c1 c2 c3 c4 c5).getLsbD 1 = c2 ∧
      (lkInductFlags5 c1 c2 c3 c4 c5).getLsbD 2 = c3 ∧
      (lkInductFlags5 c1 c2 c3 c4 c5).getLsbD 3 = c4 ∧
      (lkInductFlags5 c1 c2 c3 c4 c5).getLsbD 4 = c5 := by
    intro c1 c2 c3 c4 c5
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide
  have ha := hbits a1 a2 a3 a4 a5
  have hb := hbits b1 b2 b3 b4 b5
  exact ⟨by rw [← ha.1, ← hb.1, h], by rw [← ha.2.1, ← hb.2.1, h],
    by rw [← ha.2.2.1, ← hb.2.2.1, h], by rw [← ha.2.2.2.1, ← hb.2.2.2.1, h],
    by rw [← ha.2.2.2.2, ← hb.2.2.2.2, h]⟩

/-- Exact injectivity of `lkRecRuleToRo` whenever the target rule's `rhs` is mdata-free. -/
theorem lkRecRuleToRo_inj_of_noMData {a b : LkRecursorRule} (hb : LkExprNoMData b.rhs)
    (h : lkRecRuleToRo a = lkRecRuleToRo b) : a = b := by
  cases a; cases b
  simp only [lkRecRuleToRo, RoRecRuleVal.mk.injEq] at h
  rw [lkNameToRo_inj h.1, h.2.1, lkExprToRo_inj_of_noMData hb h.2.2]

private theorem prd_recRules_inj {xs ys : List LkRecursorRule}
    (hy : ∀ rr ∈ ys, LkExprNoMData rr.rhs)
    (h : xs.map lkRecRuleToRo = ys.map lkRecRuleToRo) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [lkRecRuleToRo_inj_of_noMData (hy y List.mem_cons_self) h.1,
        ih (fun rr hrr => hy rr (List.mem_cons_of_mem _ hrr)) h.2]

/-! ## 2. Exact `roCheckPinEntryPure` → `LkPinConstMatch` Soundness -/

/-- Exact semantic constant-declaration match established by `lk_ro_check_pin_entry == 1` for each
`pinKind ∈ 0..5` (matching `Accel/Hook/SpecEnv.roCheckPinEntryPure` on `LkConstInfo`). -/
@[expose] def LkPinConstMatch (got exp : LkConstInfo) (pinKind : Nat) : Prop :=
  match pinKind with
  | 0 =>
    ((∃ gv, got = .thmInfo gv) ∨ (∃ gv, got = .axInfo gv ∧ gv.isUnsafe = false)) ∧
    ((∃ ev, exp = .thmInfo ev) ∨ (∃ ev, exp = .axInfo ev ∧ ev.isUnsafe = false)) ∧
    got.toConstantVal = exp.toConstantVal
  | 1 =>
    ∃ gv ev, got = .defnInfo gv ∧ exp = .defnInfo ev ∧ gv.safety = .safeDef ∧ got = exp
  | 2 =>
    ∃ gv ev, got = .inductInfo gv ∧ exp = .inductInfo ev ∧
      gv.isUnsafe = false ∧ ev.isUnsafe = false ∧
      gv.toConstantVal = ev.toConstantVal ∧
      gv.numParams = ev.numParams ∧ gv.numIndices = ev.numIndices ∧
      gv.numNested = ev.numNested ∧ gv.all = ev.all ∧ gv.ctors = ev.ctors ∧
      gv.isRec = ev.isRec ∧ gv.isImpredicative = ev.isImpredicative ∧
      gv.isK = ev.isK ∧ gv.hasProjections = ev.hasProjections ∧
      gv.hasEta = ev.hasEta ∧ gv.hasLargeElim = ev.hasLargeElim
  | 3 =>
    ∃ gv ev, got = .ctorInfo gv ∧ exp = .ctorInfo ev ∧ gv.isUnsafe = false ∧ got = exp
  | 4 =>
    ∃ gv ev, got = .recInfo gv ∧ exp = .recInfo ev ∧ gv.isUnsafe = false ∧ got = exp
  | 5 =>
    ∃ gv ev, got = .quotInfo gv ∧ exp = .quotInfo ev ∧ got = exp
  | _ => False

/-- Exact upgrade from `LkPinConstMatch` to verbatim `LkConstInfo` equality for every non-theorem
pin kind (`pinKind ∈ {1, 2, 3, 4, 5}`), given `isReflexive = false` on `.inductInfo`. -/
theorem lkPinConstMatch_eq_of_kind_pos {got exp : LkConstInfo} {pinKind : Nat}
    (hpos : 1 ≤ pinKind) (hMatch : LkPinConstMatch got exp pinKind)
    (hgRefl : ∀ iv, got = .inductInfo iv → iv.isReflexive = false)
    (heRefl : ∀ iv, exp = .inductInfo iv → iv.isReflexive = false) :
    got = exp := by
  match pinKind with
  | 0 => omega
  | 1 => rcases hMatch with ⟨_, _, _, _, _, heq⟩; exact heq
  | 2 =>
    rcases hMatch with ⟨gv, ev, rfl, rfl, hgu, heu, hcv, hnp, hni, hnn, hall, hct, hrec,
      himp, hik, hhp, hhe, hhl⟩
    have hgr : gv.isReflexive = false := hgRefl gv rfl
    have her : ev.isReflexive = false := heRefl ev rfl
    cases gv; cases ev
    simp only at hgu heu hcv hnp hni hnn hall hct hrec himp hik hhp hhe hhl hgr her
    subst hcv; subst hnp; subst hni; subst hnn; subst hall; subst hct; subst hrec
    subst hgu; subst heu; subst himp; subst hik; subst hhp; subst hhe; subst hhl
    subst hgr; subst her; rfl
  | 3 => rcases hMatch with ⟨_, _, _, _, _, heq⟩; exact heq
  | 4 => rcases hMatch with ⟨_, _, _, _, _, heq⟩; exact heq
  | 5 => rcases hMatch with ⟨_, _, _, _, heq⟩; exact heq
  | _ + 6 => exact False.elim hMatch

/-- **Master Pure Pin-Check Soundness Theorem (`roCheckPinEntryPure_lkConstInfo_sound`):**
whenever `roCheckPinEntryPure (lkConstInfoToRo got) (lkConstInfoToRo exp) (BitVec.ofNat 32 pk)`
evaluates to `true` and `exp` is mdata-free (`LkConstInfoNoMData exp`), exact `LkPinConstMatch
got exp pk` holds! -/
theorem roCheckPinEntryPure_lkConstInfo_sound {got exp : LkConstInfo} {pk : Nat}
    (hpkLt : pk < 2 ^ 32) (hNoMd : LkConstInfoNoMData exp)
    (hChk : roCheckPinEntryPure (lkConstInfoToRo got) (lkConstInfoToRo exp)
      (BitVec.ofNat 32 pk) = true) :
    LkPinConstMatch got exp pk := by
  unfold roCheckPinEntryPure at hChk
  by_cases h0 : (BitVec.ofNat 32 pk == 0#32) = true
  · have hpk0 : pk = 0 := by
      have ha : BitVec.ofNat 32 pk = 0#32 := beq_iff_eq.mp h0
      have hb := congrArg BitVec.toNat ha
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpkLt] at hb; exact hb
    subst hpk0; simp only [h0, ↓reduceIte] at hChk
    cases got with
    | axInfo gv =>
      cases exp with
      | axInfo ev =>
        cases hgu : gv.isUnsafe <;> cases heu : ev.isUnsafe <;>
          simp [lkConstInfoToRo, hgu, heu] at hChk
        exact ⟨Or.inr ⟨gv, rfl, hgu⟩, Or.inr ⟨ev, rfl, heu⟩,
          lkConstValToRo_inj_of_noMData hNoMd hChk⟩
      | thmInfo ev =>
        cases hgu : gv.isUnsafe <;> simp [lkConstInfoToRo, hgu] at hChk
        exact ⟨Or.inr ⟨gv, rfl, hgu⟩, Or.inl ⟨ev, rfl⟩,
          lkConstValToRo_inj_of_noMData hNoMd.1 hChk⟩
      | _ => simp [lkConstInfoToRo] at hChk
    | thmInfo gv =>
      cases exp with
      | axInfo ev =>
        cases heu : ev.isUnsafe <;> simp [lkConstInfoToRo, heu] at hChk
        exact ⟨Or.inl ⟨gv, rfl⟩, Or.inr ⟨ev, rfl, heu⟩,
          lkConstValToRo_inj_of_noMData hNoMd hChk⟩
      | thmInfo ev =>
        simp [lkConstInfoToRo] at hChk
        exact ⟨Or.inl ⟨gv, rfl⟩, Or.inl ⟨ev, rfl⟩, lkConstValToRo_inj_of_noMData hNoMd.1 hChk⟩
      | _ => simp [lkConstInfoToRo] at hChk
    | _ => cases exp <;> simp [lkConstInfoToRo] at hChk
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases h1 : (BitVec.ofNat 32 pk == 1#32) = true
  · have hpk1 : pk = 1 := by
      have ha : BitVec.ofNat 32 pk = 1#32 := beq_iff_eq.mp h1
      have hb := congrArg BitVec.toNat ha
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpkLt] at hb; exact hb
    subst hpk1; simp only [h1, ↓reduceIte] at hChk
    cases got with
    | defnInfo gv =>
      cases exp with
      | defnInfo ev =>
        cases hgs : gv.safety <;> cases hes : ev.safety <;>
          simp [lkConstInfoToRo, LkDefSafety.toU8, hgs, hes] at hChk
        rcases hChk with ⟨⟨⟨hcv, hv⟩, hh⟩, hall⟩
        have hcvEq : gv.toConstantVal = ev.toConstantVal :=
          lkConstValToRo_inj_of_noMData hNoMd.1 hcv
        have hvEq : gv.value = ev.value := lkExprToRo_inj_of_noMData hNoMd.2 hv
        have hhEq : gv.hints = ev.hints := lkHintsToRo_inj hh
        have hallEq : gv.all = ev.all := prd_list_map_inj lkNameToRo_inj hall
        have hdefEq : gv = ev := by
          cases gv; cases ev
          simp only at hgs hes hcvEq hvEq hhEq hallEq
          rw [hcvEq, hvEq, hhEq, hgs, hes, hallEq]
        exact ⟨gv, ev, rfl, rfl, hgs, congrArg LkConstInfo.defnInfo hdefEq⟩
      | _ => simp [lkConstInfoToRo] at hChk
    | _ => cases exp <;> simp [lkConstInfoToRo] at hChk
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases h2 : (BitVec.ofNat 32 pk == 2#32) = true
  · have hpk2 : pk = 2 := by
      have ha : BitVec.ofNat 32 pk = 2#32 := beq_iff_eq.mp h2
      have hb := congrArg BitVec.toNat ha
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpkLt] at hb; exact hb
    subst hpk2; simp only [h2, ↓reduceIte] at hChk
    cases got with
    | inductInfo gv =>
      cases exp with
      | inductInfo ev =>
        cases hgu : gv.isUnsafe <;> cases heu : ev.isUnsafe <;>
          simp [lkConstInfoToRo, hgu, heu] at hChk
        rcases hChk with ⟨⟨⟨⟨⟨⟨⟨hcv, hnp⟩, hni⟩, hnn⟩, hall⟩, hct⟩, hrec⟩, hfl⟩
        have ⟨hf1, hf2, hf3, hf4, hf5⟩ := lkInductFlags5_inj hfl
        exact ⟨gv, ev, rfl, rfl, hgu, heu, lkConstValToRo_inj_of_noMData hNoMd hcv,
          hnp, hni, hnn, prd_list_map_inj lkNameToRo_inj hall,
          prd_list_map_inj lkNameToRo_inj hct, prd_bv8_ite_inj hrec, hf1, hf2, hf3, hf4, hf5⟩
      | _ => simp [lkConstInfoToRo] at hChk
    | _ => cases exp <;> simp [lkConstInfoToRo] at hChk
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases h3 : (BitVec.ofNat 32 pk == 3#32) = true
  · have hpk3 : pk = 3 := by
      have ha : BitVec.ofNat 32 pk = 3#32 := beq_iff_eq.mp h3
      have hb := congrArg BitVec.toNat ha
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpkLt] at hb; exact hb
    subst hpk3; simp only [h3, ↓reduceIte] at hChk
    cases got with
    | ctorInfo gv =>
      cases exp with
      | ctorInfo ev =>
        cases hgu : gv.isUnsafe <;> cases heu : ev.isUnsafe <;>
          simp [lkConstInfoToRo, hgu, heu] at hChk
        rcases hChk with ⟨⟨⟨⟨hcv, hind⟩, hcidx⟩, hnp⟩, hnf⟩
        have hcvEq := lkConstValToRo_inj_of_noMData hNoMd hcv
        have hindEq := lkNameToRo_inj hind
        have hctEq : gv = ev := by
          cases gv; cases ev
          simp only at hgu heu hcvEq hindEq hcidx hnp hnf
          rw [hcvEq, hindEq, hcidx, hnp, hnf, hgu, heu]
        exact ⟨gv, ev, rfl, rfl, hgu, congrArg LkConstInfo.ctorInfo hctEq⟩
      | _ => simp [lkConstInfoToRo] at hChk
    | _ => cases exp <;> simp [lkConstInfoToRo] at hChk
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases h4 : (BitVec.ofNat 32 pk == 4#32) = true
  · have hpk4 : pk = 4 := by
      have ha : BitVec.ofNat 32 pk = 4#32 := beq_iff_eq.mp h4
      have hb := congrArg BitVec.toNat ha
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpkLt] at hb; exact hb
    subst hpk4; simp only [h4, ↓reduceIte] at hChk
    cases got with
    | recInfo gv =>
      cases exp with
      | recInfo ev =>
        cases hgu : gv.isUnsafe <;> cases heu : ev.isUnsafe <;>
          simp [lkConstInfoToRo, hgu, heu] at hChk
        rcases hChk with ⟨⟨⟨⟨⟨⟨⟨hcv, hall⟩, hnp⟩, hni⟩, hnm⟩, hnmi⟩, hrr⟩, hk⟩
        have hcvEq := lkConstValToRo_inj_of_noMData hNoMd.1 hcv
        have hallEq := prd_list_map_inj lkNameToRo_inj hall
        have hrrEq := prd_recRules_inj hNoMd.2 hrr
        have hkEq := prd_bv8_ite_inj hk
        have hrecEq : gv = ev := by
          cases gv; cases ev
          simp only at hgu heu hcvEq hallEq hnp hni hnm hnmi hrrEq hkEq
          rw [hcvEq, hallEq, hnp, hni, hnm, hnmi, hrrEq, hkEq, hgu, heu]
        exact ⟨gv, ev, rfl, rfl, hgu, congrArg LkConstInfo.recInfo hrecEq⟩
      | _ => simp [lkConstInfoToRo] at hChk
    | _ => cases exp <;> simp [lkConstInfoToRo] at hChk
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases h5 : (BitVec.ofNat 32 pk == 5#32) = true
  · have hpk5 : pk = 5 := by
      have ha : BitVec.ofNat 32 pk = 5#32 := beq_iff_eq.mp h5
      have hb := congrArg BitVec.toNat ha
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpkLt] at hb; exact hb
    subst hpk5; simp only [h5, ↓reduceIte] at hChk
    cases got with
    | quotInfo gv =>
      cases exp with
      | quotInfo ev =>
        simp [lkConstInfoToRo] at hChk
        rcases hChk with ⟨⟨hcv, hqk⟩, _⟩
        have hcvEq := lkConstValToRo_inj_of_noMData hNoMd hcv
        have hqkEq := lkQuotKind_toU8_inj hqk
        have hqEq : gv = ev := by
          cases gv; cases ev; simp only at hcvEq hqkEq; rw [hcvEq, hqkEq]
        exact ⟨gv, ev, rfl, rfl, congrArg LkConstInfo.quotInfo hqEq⟩
      | _ => simp [lkConstInfoToRo] at hChk
    | _ => cases exp <;> simp [lkConstInfoToRo] at hChk
  · simp [h5] at hChk

/-- Environment pin-match predicate over decoded `List UnivPinSpec`: EVERY pin `p ∈ pins` is
present in `lkenv` with matching constant declaration (`LkPinConstMatch`) and `isReflexive =
false` on any `.inductInfo`. -/
@[expose] def LkEnvPinsMatch (lkenv : LkEnv) (pins : List UnivPinSpec) : Prop :=
  ∀ p ∈ pins, ∃ got : LkConstInfo,
    lkenv.find? p.name = some got ∧
    LkPinConstMatch got p.expected p.pinKind ∧
    (∀ iv, got = .inductInfo iv → iv.isReflexive = false)

/-- Environment pin-match predicate over `LkSfModeVBlob.pins` (directly feeding dynamic 12-pin
soundness for any `LKMV` blob such as `mv_kissat` / CIC-faithful 12-pin blobs). -/
@[expose] def LkEnvBlobPinsMatch (lkenv : LkEnv) (blob : LkSfModeVBlob) : Prop :=
  ∀ p ∈ blob.pins, ∃ got : LkConstInfo,
    lkenv.find? p.name = some got ∧
    LkPinConstMatch got p.expected p.pinKind ∧
    (∀ iv, got = .inductInfo iv → iv.isReflexive = false)

/-- `LkEnvPinsMatch` is preserved under any monotonic `LkEnv` extension. -/
theorem lkEnvPinsMatch_mono {lkenv lkenv' : LkEnv} {pins : List UnivPinSpec}
    (hmono : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci)
    (h : LkEnvPinsMatch lkenv pins) : LkEnvPinsMatch lkenv' pins := fun p hp =>
  let ⟨got, hfind, hm, hr⟩ := h p hp
  ⟨got, hmono p.name got hfind, hm, hr⟩

/-- `LkEnvBlobPinsMatch` is preserved under any monotonic `LkEnv` extension. -/
theorem lkEnvBlobPinsMatch_mono {lkenv lkenv' : LkEnv} {blob : LkSfModeVBlob}
    (hmono : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci)
    (h : LkEnvBlobPinsMatch lkenv blob) : LkEnvBlobPinsMatch lkenv' blob := fun p hp =>
  let ⟨got, hfind, hm, hr⟩ := h p hp
  ⟨got, hmono p.name got hfind, hm, hr⟩

/-- Exact equivalence between `LkEnvPinsMatch` on `blob.pins.map ...` and `LkEnvBlobPinsMatch`. -/
theorem lkEnvPinsMatch_iff_blob {lkenv : LkEnv} {blob : LkSfModeVBlob} :
    LkEnvPinsMatch lkenv (blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩) ↔
      LkEnvBlobPinsMatch lkenv blob := by
  constructor
  · intro h p hp
    exact h ⟨p.name, p.expected, p.pinKind⟩ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro h p hp
    rcases List.mem_map.mp hp with ⟨bp, hbp, rfl⟩
    exact h bp hbp

/-- Extract `∃ ci, lkenv.find? nm = some ci` for any named pin from `LkEnvPinsMatch`. -/
theorem lkEnvPinsMatch_find_of_mem {lkenv : LkEnv} {pins : List UnivPinSpec} {nm : LkName}
    (h : LkEnvPinsMatch lkenv pins) (hmem : ∃ p ∈ pins, p.name = nm) :
    ∃ got : LkConstInfo, lkenv.find? nm = some got := by
  rcases hmem with ⟨p, hp, rfl⟩
  rcases h p hp with ⟨got, hfind, _, _⟩
  exact ⟨got, hfind⟩

/-! ## 3. Part A — Compiled `lk_sf_decode_mode_v_blob` Exact `.rodata` Decoding WP -/

/-- Pure predicate asserting that an `LKMV` blob leaves all 4 Tier-1/Tier-3 trigger/helper heads
absent (`rslWpName = resOkHead = prodMkHead = csWithinHead = none`), as in `mv_kissat` and
CIC-faithful 12-pin blobs. -/
@[expose] def LkSfModeVBlobTier13Null (blob : LkSfModeVBlob) : Prop :=
  blob.rslWpName = none ∧ blob.resOkHead = none ∧
  blob.prodMkHead = none ∧ blob.csWithinHead = none

/-- Exact agreement between `univDecodeModeVBlobPure` and `decodeLkmvBlob` whenever BOTH succeed
on the same byte slice `bs` (no table-bound repetition needed!). -/
theorem univDecodeModeVBlobPure_eq_of_decodeLkmvBlob {bs : List UInt8} {mvM : UnivModeVBlob}
    {blob : LkSfModeVBlob}
    (hu : univDecodeModeVBlobPure bs = some mvM) (hd : decodeLkmvBlob bs = some blob) :
    mvM = { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
          , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
          , csWithinHead := blob.csWithinHead, csHead := blob.csHead
          , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ } := by
  unfold univDecodeModeVBlobPure at hu
  unfold decodeLkmvBlob at hd
  rw [prd_u64_eq_cw] at hu
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨tl, bs1⟩, h0, hu⟩
  rw [h0] at hd; dsimp only [bind, Option.bind] at hu hd
  split at hu; · cases hu
  split at hd; · cases hd
  rename_i _ hnotD
  have hlen : tl = bs.length := by simp at hnotD; omega
  have hbody : (bs.take tl).drop 8 = bs1 := by
    rw [hlen, List.take_length]
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | r⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [ConcreteWitnesses.sfDecU64] at h0
    exact h0.2
  rw [hbody] at hu
  simp only [prd_u32_eq_cw] at hu
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨magic, bs2⟩, h1, hu⟩
  rw [h1] at hd; dsimp only [bind, Option.bind] at hu hd
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨nN, bs3⟩, h2, hu⟩
  rw [h2] at hd; dsimp only [bind, Option.bind] at hu hd
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨nL, bs4⟩, h3, hu⟩
  rw [h3] at hd; dsimp only [bind, Option.bind] at hu hd
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨nE, bs5⟩, h4, hu⟩
  rw [h4] at hd; dsimp only [bind, Option.bind] at hu hd
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨nP, bs6⟩, h5, hu⟩
  rw [h5] at hd; dsimp only [bind, Option.bind] at hu hd
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨rsv, bs7⟩, h6, hu⟩
  rw [h6] at hd; dsimp only [bind, Option.bind] at hu hd
  split at hu; · cases hu
  split at hd; · cases hd
  rw [prd_namesAux_eq_cw] at hu
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨ns, bs8⟩, hn, hu⟩
  rw [hn] at hd; dsimp only [bind, Option.bind] at hu hd
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨ls, bs9⟩, hl, hu⟩
  rw [prd_levelsAux_sound ns nL #[] ls bs8 bs9 hl] at hd; dsimp only [bind, Option.bind] at hu hd
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨es, bs10⟩, he, hu⟩
  rw [prd_exprsAux_sound ns ls nE #[] es bs9 bs10 he] at hd; dsimp only [bind, Option.bind] at hu hd
  rcases Option.bind_eq_some_iff.mp hu with ⟨⟨mv, rem1⟩, hmv, hu⟩
  dsimp only at hu
  by_cases hemp1 : rem1.isEmpty = false
  · simp only [hemp1, Bool.false_eq_true, ↓reduceIte] at hu; cases hu
  have hemp1T : rem1.isEmpty = true := by cases h : rem1.isEmpty <;> simp [h] at hemp1 ⊢
  simp only [hemp1T, ↓reduceIte, Option.some.injEq] at hu; subst hu
  unfold univDecModeVSpec at hmv
  by_cases hnpBad : (nP == 0 || nP > 256) = true
  · simp only [hnpBad, ↓reduceIte] at hmv; cases hmv
  simp only [hnpBad, Bool.false_eq_true, ↓reduceIte, prd_u32_eq_cw] at hmv
  rcases Option.bind_eq_some_iff.mp hd with ⟨⟨r1, bs11⟩, hr1, hd⟩
  rw [hr1] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨⟨r2, bs12⟩, hr2, hd⟩
  rw [hr2] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨⟨r3, bs13⟩, hr3, hd⟩
  rw [hr3] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨⟨r4, bs14⟩, hr4, hd⟩
  rw [hr4] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨⟨r5, bs15⟩, hr5, hd⟩
  rw [hr5] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨⟨r6, bs16⟩, hr6, hd⟩
  rw [hr6] at hmv; dsimp only [bind, Option.bind] at hmv hd
  have hopt : ∀ {α : Type} (t : Array α) (i : Nat),
      univOptTableGet t i = ConcreteWitnesses.sfOptTableGet t i := fun _ _ => rfl
  simp only [hopt] at hmv
  rcases Option.bind_eq_some_iff.mp hd with ⟨o1, ho1, hd⟩
  rw [ho1] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨o2, ho2, hd⟩
  rw [ho2] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨o3, ho3, hd⟩
  rw [ho3] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨o4, ho4, hd⟩
  rw [ho4] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨o5, ho5, hd⟩
  rw [ho5] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨o6, ho6, hd⟩
  rw [ho6] at hmv; dsimp only [bind, Option.bind] at hmv hd
  rcases Option.bind_eq_some_iff.mp hd with ⟨⟨pins, bs17⟩, hp, hd⟩
  rw [prd_pinsAux_of_cw nP bs16 bs17 pins hp] at hmv
  dsimp only [bind, Option.bind] at hmv hd
  split at hd
  · injection hd with hbl; subst hbl
    injection hmv with hmv; exact (Prod.mk.inj hmv).1.symm
  · cases hd

/-- Exact `univDecPinOne` inductive `isReflexive = false` invariant. -/
theorem univDecPinOne_induct_not_refl {names : Array LkName} {exprs : Array LkExpr}
    {bs rem : List UInt8} {p : UnivPinSpec}
    (h : univDecPinOne names exprs bs = some (p, rem)) :
    ∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false := by
  unfold univDecPinOne at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨pk, bs1⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ni, bs2⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨nm, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨lps, bs3⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ti, bs4⟩, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨ty, _, h⟩
  dsimp only at h
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    injection h with h; rcases Prod.mk.inj h with ⟨rfl, _⟩; intro _ hi; cases hi
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    injection h with h; rcases Prod.mk.inj h with ⟨rfl, _⟩; intro _ hi; cases hi
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    injection h with h; rcases Prod.mk.inj h with ⟨rfl, _⟩
    intro iv hi; injection hi with hi; rw [← hi]
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    injection h with h; rcases Prod.mk.inj h with ⟨rfl, _⟩; intro _ hi; cases hi
  split at h
  · rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
    injection h with h; rcases Prod.mk.inj h with ⟨rfl, _⟩; intro _ hi; cases hi
  · cases h

private theorem prd_decPinsAux_induct_not_refl {names : Array LkName} {exprs : Array LkExpr} :
    ∀ (k : Nat) {bs rem : List UInt8} {ps : List UnivPinSpec},
      univDecPinsAux names exprs k bs = some (ps, rem) →
      ∀ p ∈ ps, ∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false
  | 0, _, _, _, h => by
    simp only [univDecPinsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; intro _ hm; cases hm
  | k + 1, _, _, _, h => by
    unfold univDecPinsAux at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨p1, bs1⟩, h1, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ps2, bs2⟩, h2, h⟩
    injection h with h; rcases Prod.mk.inj h with ⟨rfl, _⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · exact univDecPinOne_induct_not_refl h1
    · exact prd_decPinsAux_induct_not_refl k h2 p htl

/-- Every `.inductInfo` pin decoded by `univDecodeModeVBlobPure` has `isReflexive = false`. -/
theorem univDecodeModeVBlobPure_induct_not_refl {bs : List UInt8} {mvM : UnivModeVBlob}
    (h : univDecodeModeVBlobPure bs = some mvM) :
    ∀ p ∈ mvM.pins, ∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false := by
  unfold univDecodeModeVBlobPure at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨tl, _⟩, _, h⟩; dsimp only at h
  by_cases h0 : (tl < 32 || tl > 16777216 || bs.length < tl) = true
  · simp only [h0, ↓reduceIte] at h; cases h
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨magic, _⟩, _, h⟩; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨nN, _⟩, _, h⟩; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨nL, _⟩, _, h⟩; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨nE, _⟩, _, h⟩; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨nP, _⟩, _, h⟩; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨rsv, _⟩, _, h⟩; dsimp only at h
  by_cases h1 : (magic != univMagicLkmv || rsv != 0 || nN > 65536 || nL > 65536 ||
      nE > 65536 || nP == 0 || nP > 256) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ns, _⟩, _, h⟩; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ls, _⟩, _, h⟩; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨es, _⟩, _, h⟩; dsimp only at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨mv, rem⟩, hmv, h⟩; dsimp only at h
  by_cases hemp : rem.isEmpty = true
  · simp only [hemp, ↓reduceIte, Option.some.injEq] at h; subst h
    unfold univDecModeVSpec at hmv
    by_cases hnp : (nP == 0 || nP > 256) = true
    · simp only [hnp, ↓reduceIte] at hmv; cases hmv
    simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hmv
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨_, _, hmv⟩
    rcases Option.bind_eq_some_iff.mp hmv with ⟨⟨ps, _⟩, hps, hmv⟩
    injection hmv with hmv; rcases Prod.mk.inj hmv with ⟨rfl, _⟩
    exact prd_decPinsAux_induct_not_refl _ hps
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Exact `.rodata` decoding postcondition for compiled `lk_sf_decode_mode_v_blob` on ANY valid
`LKMV` byte slice `bs` (`decodeLkmvBlob bs = some blob`):
1. Every trigger field (`rsl`, `ev`, `roH`, `pm`, `cw`, `cs`) denotes the exact optional
   `LkName` / `LkExpr` in `blob` (in particular, `LkSfModeVBlobTier13Null blob` forces
   `rsl = 0#64 ∧ roH = 0#64 ∧ pm = 0#64 ∧ cw = 0#64`!).
2. Every `i < blob.pins.length` entry in `pes` denotes exact `(blob.pins[i].name,
   blob.pins[i].expected, blob.pins[i].pinKind)`.
3. Preserves `Eq ro.mem` verbatim, `0` leaks, and `SfModeVRootsIn`. -/
theorem lk_sf_decode_mode_v_blob_ro_exact_wp
    {Γ : Env} {ro : RoState} {Rmut Rro : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {bs : List UInt8} {blob : LkSfModeVBlob}
    {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hHas : Γ.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel))
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : m.inter ro.mem = ∅)
    (hLen8 : 8 ≤ bs.length) (hFit : bs.length < 2 ^ 64)
    (hHdrSafe : ∀ totalLen rest, univDecU64 bs = some (totalLen, rest) →
      32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ bs.length)
    (hDecBlob : decodeLkmvBlob bs = some blob)
    (hRo : (bytes pMv bs ⋆ Rro) ro.mem)
    (hm : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : DecodeSt) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
      let mvM : UnivModeVBlob :=
        { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
        , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
        , csWithinHead := blob.csWithinHead, csHead := blob.csHead
        , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag rsl ev roH pm cw cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure bs = some mvM →
      1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧
      np.toNat = blob.pins.length ∧ pes.length = blob.pins.length ∧
      lkDecodeModel.rawLive st' pins (np.toNat * 32) tokP ∧
      OptDen lkDecodeModel st' rsl blob.rslWpName LkDecVal.name ∧
      OptDen lkDecodeModel st' ev blob.evalWpName LkDecVal.name ∧
      OptDen lkDecodeModel st' roH blob.resOkHead LkDecVal.expr ∧
      OptDen lkDecodeModel st' pm blob.prodMkHead LkDecVal.expr ∧
      OptDen lkDecodeModel st' cw blob.csWithinHead LkDecVal.expr ∧
      OptDen lkDecodeModel st' cs blob.csHead LkDecVal.expr ∧
      (LkSfModeVBlobTier13Null blob → rsl = 0#64 ∧ roH = 0#64 ∧ pm = 0#64 ∧ cw = 0#64) ∧
      (∀ (i : Nat) (hi1 : i < pes.length) (hi2 : i < blob.pins.length),
        let e := pes[i]'hi1
        let bp := blob.pins[i]'hi2
        e.1 ≠ 0#64 ∧ e.2.1 ≠ 0#64 ∧
        lkDecodeModel.denName st' e.1 bp.name ∧
        lkDecodeModel.denCinfo st' e.2.1 bp.expected ∧
        e.2.2.1.toNat = bp.pinKind ∧
        (∀ iv, bp.expected = .inductInfo iv → iv.isReflexive = false)) ∧
      ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM ∧
      SfModeVRootsIn rsl ev roH pm cw cs pes roots' ∧
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) m' →
      Q (0#32, ()) m') :
    Γ "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (m.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m') X := by
  apply hHas
  refine univDecodeModeVBlobSpec_mono lkDecodeModel _ _ _ _ (fun _ _ _ _ => False) X ?_
    (fun _ _ hq => hq)
  refine univDecodeModeVBlobRoSpec_to_framed ro lkDecodeModel _ m Q (fun _ _ _ _ => False) hdisj
    (Or.inr ⟨hrt, hpMv, hout, hdisj, bs, st, roots, mvPad, Rmut, Rro,
      hLen8, hFit, hHdrSafe, hRo, hm, hErr, ?_⟩)
  intro st' extra rsl ev roH pm cw cs pins np pes tokP mvM' m' hpr hdec' hmeta hm'
  have hmvEq := univDecodeModeVBlobPure_eq_of_decodeLkmvBlob hdec' hDecBlob
  subst hmvEq
  have hNotRefl := univDecodeModeVBlobPure_induct_not_refl hdec'
  rcases hmeta with ⟨hnp1, hnp256, hpinsNe, hpesLen, hrawL, hDen⟩
  have hPins := hDen.2.2.2.2.2.2
  have hpesBlobLen : pes.length = blob.pins.length := by simpa using hPins.1
  have hnpBlobLen : np.toNat = blob.pins.length := hpesLen.symm.trans hpesBlobLen
  have hRootsEq :
      bagAdd extra (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
        (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
          (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) roots))))))) =
      bagAdd extra (bagAdd (sfModeVRootsBag rsl ev roH pm cw cs pes) roots) := by
    funext q; simp only [sfModeVRootsBag, bagAdd]; omega
  have hRootsIn : SfModeVRootsIn rsl ev roH pm cw cs pes
      (bagAdd extra (bagAdd (sfModeVRootsBag rsl ev roH pm cw cs pes) roots)) := by
    intro q _; simp only [bagAdd]; omega
  rw [hRootsEq] at hm'
  refine hOk st' extra rsl ev roH pm cw cs pins np pes tokP m' hpr hdec'
    ⟨hnp1, hnp256, hpinsNe, hnpBlobLen, hpesBlobLen, hrawL,
      hDen.1, hDen.2.1, hDen.2.2.1, hDen.2.2.2.1, hDen.2.2.2.2.1, hDen.2.2.2.2.2.1,
      fun ⟨hr1, hr2, hr3, hr4⟩ =>
        ⟨by have h := hDen.1; rw [hr1] at h; exact h,
         by have h := hDen.2.2.1; rw [hr2] at h; exact h,
         by have h := hDen.2.2.2.1; rw [hr3] at h; exact h,
         by have h := hDen.2.2.2.2.1; rw [hr4] at h; exact h⟩,
      fun i hi1 hi2 => by
        have hPi := hPins.2 i hi1 (by simpa using hi2)
        have hbpRefl := hNotRefl _ (List.mem_map.mpr ⟨blob.pins[i]'hi2, List.getElem_mem hi2, rfl⟩)
        exact ⟨hPi.1, hPi.2.1, by simpa using hPi.2.2.2.2.1,
          by simpa using hPi.2.2.2.2.2.1, by simpa using hPi.2.2.2.2.2.2, hbpRefl⟩,
      hDen, hRootsIn, hm'⟩

/-- Every pin in baked-in `mv_kissat` is mdata-free (`LkConstInfoNoMData`), non-reflexive on
`.inductInfo`, and satisfies `LkSfModeVBlobTier13Null`. -/
theorem mv_kissat_pins_noMData_and_tier13_null :
    ∃ mvM : UnivModeVBlob,
      univDecodeModeVBlobPure mv_kissat = some mvM ∧
      mvM.rslWpName = none ∧ mvM.resOkHead = none ∧
      mvM.prodMkHead = none ∧ mvM.csWithinHead = none ∧
      mvM.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      mvM.csHead = some (.const (lkStrName1 "NativeBinWp") []) ∧
      mvM.pins.length = 12 ∧
      (∀ p ∈ mvM.pins, LkConstInfoNoMData p.expected ∧
        (∀ iv, p.expected = .inductInfo iv → iv.isReflexive = false)) ∧
      (∃ pin ∈ mvM.pins, pin.name = lkV2BaMkName) := by
  obtain ⟨mvM, hu, hrsl, hev, hro, hpm, hcw, hcs, hplen, _, hBa, _, _⟩ :=
    univDecodeModeVBlobPure_mv_kissat
  have hDec : decodeLkmvBlob mv_kissat = kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok")
      kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } := by
    have hU : kissatUnsatProgBytes.length ≤ 510 := by
      rw [kissatUnsatProgBytes_length]; decide
    have hLen : mv_kissat.length ≤ 16777216 := by rw [mv_kissat_length_eq]; decide
    have hEncLt : ∀ {bs : List UInt8}, bs.length ≤ 510 → encodeBytes bs < (2 ^ 64) ^ 64 := by
      intro bs hle; unfold encodeBytes
      have hlt := littleEndian_lt bs
      have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
        rw [Nat.pow_succ]; omega
      have hmul : ∀ a b : Nat, 8 * bs.length + 1 < a * b →
          2 ^ (8 * bs.length + 1) < (2 ^ a) ^ b := fun a b hab => by
        rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) hab
      exact Nat.lt_trans h1 (hmul 64 64 (by omega))
    have hB0 : kissatUnsatProgNat < (2 ^ 64) ^ 64 := hEncLt hU
    have hB1 : kissatFuelNat < (2 ^ 64) ^ 64 := hEncLt (by rw [kissatFuelBytes_length]; decide)
    have hExOk : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
        kissatWorkCap 20 20).all kwExprEncOkB = true := by
      generalize kissatUnsatProgNat = pN at hB0 ⊢
      generalize kissatFuelNat = fN at hB1 ⊢
      simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
        decide_eq_true hB0, decide_eq_true hB1]; decide
    have hNmOk : (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").all sfNameEncOkB = true := by
      simp only [kwBaseNames, List.all_cons, List.all_nil, sfNameEncOkB, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]; decide
    unfold mv_kissat at hLen ⊢
    exact decodeLkmvBlob_kwEncLkmvBlob _ _ _ _ hNmOk (by decide) hExOk
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ (by decide)
      ⟨by decide, by decide, by simp [kwBaseExprs], by decide, by decide, hLen⟩
  have hEvB : ∀ pN fN : Nat,
      ∃ blob, kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
        (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20)
        { evalWpName := 14, csHead := 28, pins := mvKissatPins } = some blob ∧
        blob.pins.all (fun p => lkConstInfoNoMDataBool p.expected) = true := by
    intro pN fN
    unfold kwEvalLkmv
    have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length > 65536 ||
        kwBaseLevels.length > 65536 ||
        (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20).length > 65536 ||
        mvKissatPins.length == 0 || mvKissatPins.length > 256) = false := by
      simp [kwBaseNames, kwBaseLevels, kwBaseExprs, mvKissatPins]
    have hNmEv : sfEvalNamesAux (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") #[] =
        some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
              , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
              , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
              , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
              , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
              , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_ok", lkStrName1 "a"
              , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
              , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α" ] := by
      simp only [kwBaseNames, sfEvalNamesAux, lkStrName1, lkStrName2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; rfl
    simp only [hG, Bool.false_eq_true, ↓reduceIte, hNmEv, bind, Option.bind]
    rw [show sfEvalLevelsAux _ kwBaseLevels #[] =
      some #[.zero, .succ .zero, .param (lkStrName1 "u")] from rfl]
    dsimp only [Option.bind]
    rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, prd_kwEvalExprsAux_eq_rev]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨blob, hblob, hAllBlob⟩ := hEvB kissatUnsatProgNat kissatFuelNat
  have hmvEq := univDecodeModeVBlobPure_eq_of_decodeLkmvBlob hu (hDec.trans hblob)
  have hAllB : mvM.pins.all (fun p => lkConstInfoNoMDataBool p.expected) = true := by
    rw [hmvEq]; simpa [List.all_map] using hAllBlob
  exact ⟨mvM, hu, hrsl, hro, hpm, hcw, hev, hcs, hplen,
    fun p hp => ⟨lkConstInfoNoMData_of_bool (List.all_eq_true.mp hAllB p hp),
      univDecodeModeVBlobPure_induct_not_refl hu p hp⟩, hBa⟩

/-! ## 4. Unconditional Tier-1 & Tier-3 Miss on Decoded Null Heads -/

/-- **Unconditional Tier-1 (`lk_sf_v2_native_bin_cb`, 4-arg) Miss on Null Heads:**
whenever `sbaH = 0#64` (i.e. `mv.resOkHead = none`, decoded to `0#64` by
`lk_sf_decode_mode_v_blob`), compiled `lk_sf_v2_native_bin_cb` unconditionally returns `0#64`
without invoking `S_recog` or `S_gates`! -/
theorem lk_sf_v2_native_bin_cb_miss_of_null_heads (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt pins nPins tbl nEnt trBuf singH pm cw mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt : rt ≠ 0#64) (hw : wctx ≠ 0#64) (hcb : cbCtx ≠ 0#64) (he : e ≠ 0#64)
    (henv : env ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH
      0#64 pm cw mrd fl rsv ⋆ Rm) m)
    (hQ : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  let S_bot4 : Spec [i64, i64, i64, i64] [i32] := fun _ _ _ _ => False
  let S_bot3 : Spec [i64, i64, i64] [i64] := fun _ _ _ _ => False
  refine lk_sf_v2_native_bin_cb_wp ro Γ Ψ
    (S_recog := S_bot4) (S_gates := S_bot3)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
    (rt, wctx, e, cbCtx, ()) m Q X ?_
  dsimp only [lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by intro h; rcases h with h | h | h | h; exact hrt h; exact hw h
                       exact hcb h; exact he h)]
  refine ⟨env, 0#64, R0, by simp only [henv, ↓reduceIte]; exact hm0, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact henv h; exact h rfl)]
  refine ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, 0#64, pm, cw, mrd, fl, rsv, Rm, hmM, ?_⟩
  rw [ite_eq_left (by simp)]
  exact hQ

/-- **Unconditional Tier-3 (`lk_sf_v2_mode_v_cb`) Miss on Null Heads:**
whenever `prodMk = 0#64` (i.e. `mv.prodMkHead = none`, decoded to `0#64` by
`lk_sf_decode_mode_v_blob`), compiled `lk_sf_v2_mode_v_cb` unconditionally returns `0#64`
without invoking `S_recog` or `S_gates`! -/
theorem lk_sf_v2_mode_v_cb_miss_of_null_heads (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt hCfg trBuf resOk csW cs jitFn o1 o2 mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt : rt ≠ 0#64) (hw : wctx ≠ 0#64) (hcb : cbCtx ≠ 0#64) (he : e ≠ 0#64)
    (henv : env ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk 0#64 csW cs jitFn
      o1 o2 mrd fl rsv ⋆ Rm) m)
    (hQ : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  let S_bot4 : Spec [i64, i64, i64, i64] [i32] := fun _ _ _ _ => False
  let S_bot4r : Spec [i64, i64, i64, i32] [i64] := fun _ _ _ _ => False
  refine lk_sf_v2_mode_v_cb_wp ro Γ Ψ
    (S_recog := S_bot4) (S_gates := S_bot4r)
    (fun _ _ _ _ _ _ h _ => False.elim h) (fun _ _ _ _ _ _ h _ => False.elim h)
    (fun _ _ _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
    (rt, wctx, e, cbCtx, ()) m Q X ?_
  dsimp only [lkSfModeVCbSpec]
  rw [ite_eq_right (by intro h; rcases h with h | h | h | h; exact hrt h; exact hw h
                       exact hcb h; exact he h)]
  refine ⟨env, 0#64, R0, by simp only [henv, ↓reduceIte]; exact hm0, ?_⟩
  rw [ite_eq_right (by intro h; rcases h with h | h; exact henv h; exact h rfl)]
  refine ⟨tcSt, hCfg, trBuf, resOk, 0#64, csW, cs, jitFn, o1, o2, mrd, fl, rsv, Rm, hmM, ?_⟩
  rw [ite_eq_left (by simp)]
  exact hQ

/-- **Tier-1 & Tier-3 Elimination for Unified `lk_sf_v2_accel_cb` on Null Heads:**
whenever `mctx.prodMk = 0#64` and `nctx.sizedToBaHead = 0#64` (as guaranteed by
`lk_sf_decode_mode_v_blob` on any `LkSfModeVBlobTier13Null` blob such as `mv_kissat`), compiled
`lk_sf_v2_accel_cb` bypasses BOTH Tier-1 and Tier-3 unconditionally and delegates strictly to
Tier-2 `lk_sf_v2_native_bin5_cb`! -/
theorem lk_sf_v2_accel_cb_reduces_to_nb5_of_null_heads (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]} (h5M : SpecMono S_nb5)
    (hNb4 : ∀ xs m Q X, Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body xs m Q X →
      Γ "lk_sf_v2_native_bin_cb" [i64, i64, i64, i64] [i64] xs m Q X)
    (hNb5 : Γ.Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMv : ∀ xs m Q X, Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body xs m Q X →
      Γ "lk_sf_v2_mode_v_cb" [i64, i64, i64, i64] [i64] xs m Q X)
    {rt wctx e cbCtx mctx nctx hCfg evalWp env : BitVec 64}
    {tcSt1 pins nPins tbl nEnt trBuf1 singH pm cw mrd1 fl1 rsv1 : BitVec 64}
    {tcSt3 trBuf3 resOk csW cs jitFn o1 o2 mrd3 fl3 rsv3 : BitVec 64}
    {Ra R0 Rw1 Rn Rm Rh : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt : rt ≠ 0#64) (hw : wctx ≠ 0#64) (hcb : cbCtx ≠ 0#64) (he : e ≠ 0#64)
    (hmctx : mctx ≠ 0#64) (hnctx : nctx ≠ 0#64) (hhcfg : hCfg ≠ 0#64) (henv : env ≠ 0#64)
    (hmA : (lkSfV2AccelCtxMem cbCtx mctx nctx ⋆ Ra) m)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmW1 : (cell (t := i32) (wctx + 64#64) 0#32 ⋆ Rw1) m)
    (hmN : (lkSfNativeBinCtxMem nctx tcSt1 pins nPins tbl nEnt trBuf1 singH
      0#64 pm cw mrd1 fl1 rsv1 ⋆ Rn) m)
    (hmM : (lkSfModeVCtxMem mctx tcSt3 hCfg trBuf3 resOk 0#64 csW cs jitFn
      o1 o2 mrd3 fl3 rsv3 ⋆ Rm) m)
    (hmH : (cell64 (hCfg + 8#64) evalWp ⋆ Rh) m)
    (hNb5Call : lkCps S_nb5 (rt, wctx, e, nctx, evalWp, ()) (fun (r, ()) m' =>
      ∃ (werr2 : BitVec 32) (Rw2 : Mem 64 → Prop),
        (cell (t := i32) (wctx + 64#64) werr2 ⋆ Rw2) m' ∧
        (r ≠ 0#64 ∨ werr2 ≠ 0#32 → Q (r, ()) m') ∧
        (r = 0#64 → werr2 = 0#32 →
          (∃ RmA, (cell64 cbCtx mctx ⋆ RmA) m') ∧
          (∃ env' R0', env' ≠ 0#64 ∧ (cell64 wctx env' ⋆ cell64 (env' + 48#64) 0#64 ⋆ R0') m') ∧
          (∃ tcSt' hCfg' trBuf' resOk' csW' cs' jitFn' o1' o2' mrd' fl' rsv' Rm',
            (lkSfModeVCtxMem mctx tcSt' hCfg' trBuf' resOk' 0#64 csW' cs' jitFn'
              o1' o2' mrd' fl' rsv' ⋆ Rm') m') ∧
          Q (0#64, ()) m')) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_accel_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  let S_miss4 : Spec [i64, i64, i64, i64] [i64] :=
    fun xs m0 Q0 _ => Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body xs m0 Q0
      (fun _ _ _ _ => False)
  let S_missMv : Spec [i64, i64, i64, i64] [i64] :=
    fun xs m0 Q0 _ => Func.wpRoInd ro Γ Ψ lk_sf_v2_mode_v_cb.body xs m0 Q0
      (fun _ _ _ _ => False)
  have hM4 : SpecMono S_miss4 := fun _ _ _ _ _ _ h hi =>
    wpRoInd_mono hi (fun _ _ _ _ x => x) _ _ h
  have hMMv : SpecMono S_missMv := fun _ _ _ _ _ _ h hi =>
    wpRoInd_mono hi (fun _ _ _ _ x => x) _ _ h
  refine lk_sf_v2_accel_cb_wp ro Γ Ψ hM4 h5M hMMv
    (fun xs m0 Q0 X0 h => hNb4 xs m0 Q0 X0 (wpRoInd_mono (fun _ _ hq => hq)
      (fun _ _ _ _ hf => False.elim hf) _ m0 h))
    hNb5
    (fun xs m0 Q0 X0 h => hMv xs m0 Q0 X0 (wpRoInd_mono (fun _ _ hq => hq)
      (fun _ _ _ _ hf => False.elim hf) _ m0 h))
    (rt, wctx, e, cbCtx, ()) m Q X ?_
  dsimp only [lkSfV2AccelCbSpec]
  rw [ite_eq_right (by intro h; rcases h with h | h | h | h; exact hrt h; exact hw h
                       exact hcb h; exact he h)]
  refine ⟨mctx, nctx, Ra, hmA, ?_⟩
  rw [ite_eq_right hnctx]
  refine lk_sf_v2_native_bin_cb_miss_of_null_heads ro Γ Ψ hrt hw hnctx he henv hm0 hmN ?_
  refine ⟨0#32, Rw1, hmW1, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨mctx, _, by unfold lkSfV2AccelCtxMem at hmA; framecalc using hmA, ?_⟩
  rw [ite_eq_right hmctx]
  refine ⟨hCfg, _, by unfold lkSfModeVCtxMem at hmM; framecalc using hmM, ?_⟩
  rw [ite_eq_right hhcfg]
  refine ⟨nctx, evalWp, _, Rh, by unfold lkSfV2AccelCtxMem at hmA; framecalc using hmA, hmH, ?_⟩
  refine lkCps_mono h5M hNb5Call fun ⟨r, ⟨⟩⟩ m' ⟨werr2, Rw2, hmW2, hHit, hMiss⟩ => ?_
  refine ⟨werr2, Rw2, hmW2, ?_⟩
  by_cases hr : r ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left hr]; exact hHit hr
  · rw [ite_eq_right hr]
    have ⟨hr0n, hw0n⟩ := not_or.mp hr
    have hr0 : r = 0#64 := Classical.not_not.mp hr0n
    have hw0 : werr2 = 0#32 := Classical.not_not.mp hw0n
    obtain ⟨⟨RmA, hmA'⟩, ⟨env', R0', henv', hm0'⟩,
      ⟨tcSt', hCfg', trBuf', resOk', csW', cs', jitFn', o1', o2', mrd', fl', rsv', Rm', hmM'⟩,
      hQ0⟩ := hMiss hr0 hw0
    refine ⟨mctx, RmA, hmA', ?_⟩
    rw [ite_eq_right hmctx]
    exact lk_sf_v2_mode_v_cb_miss_of_null_heads ro Γ Ψ hrt hw hmctx he henv' hm0' hmM' hQ0

end

#assert_std3 LkExprNoMData
#assert_std3 LkConstInfoNoMData
#assert_std3 lkExprNoMDataBool
#assert_std3 lkConstInfoNoMDataBool
#assert_std3 lkExprNoMData_of_bool
#assert_std3 lkConstInfoNoMData_of_bool
#assert_std3 lkLevelToRo_inj
#assert_std3 lkLitToRo_inj
#assert_std3 lkBinderInfo_toU8_inj
#assert_std3 lkExprToRo_inj_of_noMData
#assert_std3 lkConstValToRo_inj_of_noMData
#assert_std3 lkHintsToRo_inj
#assert_std3 lkDefSafety_toU8_inj
#assert_std3 lkQuotKind_toU8_inj
#assert_std3 lkInductFlags5_inj
#assert_std3 lkRecRuleToRo_inj_of_noMData
#assert_std3 LkPinConstMatch
#assert_std3 lkPinConstMatch_eq_of_kind_pos
#assert_std3 roCheckPinEntryPure_lkConstInfo_sound
#assert_std3 LkEnvPinsMatch
#assert_std3 LkEnvBlobPinsMatch
#assert_std3 lkEnvPinsMatch_mono
#assert_std3 lkEnvBlobPinsMatch_mono
#assert_std3 lkEnvPinsMatch_iff_blob
#assert_std3 lkEnvPinsMatch_find_of_mem
#assert_std3 LkSfModeVBlobTier13Null
#assert_std3 univDecodeModeVBlobPure_eq_of_decodeLkmvBlob
#assert_std3 univDecPinOne_induct_not_refl
#assert_std3 univDecodeModeVBlobPure_induct_not_refl
#assert_std3 lk_sf_decode_mode_v_blob_ro_exact_wp
#assert_std3 mv_kissat_pins_noMData_and_tier13_null
#assert_std3 lk_sf_v2_native_bin_cb_miss_of_null_heads
#assert_std3 lk_sf_v2_mode_v_cb_miss_of_null_heads
#assert_std3 lk_sf_v2_accel_cb_reduces_to_nb5_of_null_heads

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinRoDecode
