/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo2
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpProofs
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 Safe-Miss Expr Scan & Mode-V Trigger Recognizer (`SingleFile/UnivV2AccelTcPlugRo3`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) compiled C0 safe-miss specs for
MR 128 (`LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk` + `LkBadMpzRo H mObjBad`, ZERO `mpAlloc < 2^31`
and ZERO `depth ≤ 64` preconditions):

1. `PlugRoLevel`, `PlugRoLevelList`, `PlugRoExpr`, `PlugStkOk`, `PlugLvlStkOk`: MR 128
   read-only Level/Expr/stack predicates backed directly by `LiveLevelIn H` / `LiveExprIn H`.
2. `lkRoPushRecRulesSafeSpec` (`lk_ro_push_rec_rules_safe_wp`), `lkRoPushCinfoExprsSafeSpec`
   (`lk_ro_push_cinfo_exprs_safe_wp`), `lkRoScanExprStkSafeSpec` (`lk_ro_scan_expr_stk_safe_wp`).
3. `lkRoFillWpBaseSafeSpec` (`lk_ro_fill_wp_base_safe_wp`) & `lkRoRecognizeWpTriggerSafeSpec`
   (`lk_ro_recognize_wp_trigger_safe_wp`): depth-free MR 128 Mode-V/JIT trigger recognizer!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec
open Accel (maxArenaLen)
open Accel.Hook.Codec Accel.Hook.Spec Accel.Hook.ProofGateSpec Accel.Hook.ProofGate
open Accel.Hook.DispatchWp Accel.Hook.ProofsBase Accel.Hook.Proofs
open Accel.Hook.ProofGateCoreProofs
open TypeChecker.EngineWpState (SpecMono)
open UnivHeapDen hiding LkHeapDen
open UnivModeVTotalSafeRo
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugRo3 leaked arch imports: {arch.toList}"


/-! ## 1. MR 128 Level & Expr Stack Predicates -/

public section

/-- MR 128 read-only `Level` witness backed directly by `LiveLevelIn H p u`. -/
@[expose] def PlugRoLevel (H : LkHeapMap) (mObjOk : Mem 64) (p : BitVec 64) : Prop :=
  LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ ∃ u : LkLevel, LiveLevelIn H p u

/-- MR 128 read-only `List Level` witness backed directly by `LkListRealizes`. -/
@[expose] def PlugRoLevelList (H : LkHeapMap) (mObjOk : Mem 64) (p : BitVec 64) : Prop :=
  LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧
  ∃ us : List LkLevel,
    LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us p

/-- MR 128 read-only `Expr` witness backed directly by `LiveExprIn H p e`. -/
@[expose] def PlugRoExpr (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (p : BitVec 64) : Prop :=
  LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
  ∃ e : LkExpr, LiveExprIn H p e

/-- Pointwise MR 128 expression-stack invariant (elements are `1#64` pop-depth sentinels or
`PlugRoExpr` pointers). -/
@[expose] def PlugStkOk (H : LkHeapMap) (mObjOk mObjBad : Mem 64)
    (stkWs : List (BitVec 64)) (sp : Nat) : Prop :=
  sp ≤ stkWs.length ∧
  ∀ k, k < sp → ∀ (hkw : k < stkWs.length),
    stkWs[k]'hkw = 1#64 ∨ PlugRoExpr H mObjOk mObjBad (stkWs[k]'hkw)

/-- Pointwise MR 128 level-stack invariant. -/
@[expose] def PlugLvlStkOk (H : LkHeapMap) (mObjOk : Mem 64)
    (wlWs : List (BitVec 64)) (lsp : Nat) : Prop :=
  lsp ≤ wlWs.length ∧
  ∀ k, k < lsp → ∀ (hkw : k < wlWs.length), PlugRoLevel H mObjOk (wlWs[k]'hkw)

end

private theorem ro3_liveCtor_good {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hns, ⟨o, ho, htg, hoth, hpy⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨hp0, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hoth, hpy⟩⟩
  · cases hp

private def ro3ExprTag : LkExpr → BitVec 32
  | .bvar _ => 0#32 | .fvar _ => 1#32 | .mvar _ => 2#32 | .sort _ => 3#32
  | .const _ _ => 4#32 | .app _ _ => 5#32 | .lam _ _ _ _ => 6#32
  | .forallE _ _ _ _ => 7#32 | .letE _ _ _ _ _ => 8#32 | .lit _ => 9#32
  | .mdata _ _ => 10#32 | .proj _ _ _ => 11#32

private def ro3ExprNumObjs : LkExpr → BitVec 32
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => 1#32
  | .const _ _ | .app _ _ | .mdata _ _ => 2#32
  | .lam _ _ _ _ | .forallE _ _ _ _ | .proj _ _ _ => 3#32
  | .letE _ _ _ _ _ => 4#32

private theorem ro3_liveExpr_hdr {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mObj) (hE : LiveExprIn H p e) :
    RoExprHdr mObj p (ro3ExprTag e) (ro3ExprNumObjs e) e.data := by
  have hmk : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      t ≤ 11 → objs.length ≤ 4 → LkTwoZoneCtor H LkPersistMap.empty p t objs sc →
      (sc = scalarToBytes i64 e.data ∨ ∃ b, sc = scalarToBytes i64 e.data ++ [b]) →
      RoExprHdr mObj p (BitVec.ofNat 32 t) (BitVec.ofNat 32 objs.length) e.data := by
    intro t objs sc ht hno hct hsc
    obtain ⟨hdr, hne, hev, htg, hnum, hcH, _, hbytes, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    have hshEq : ((BitVec.ofNat 32 objs.length).setWidth 64 <<< (3 : BitVec 64)) =
        BitVec.ofNat 64 (objs.length * 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (3 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hcD : RoCell64 mObj (p + 8#64 + ((BitVec.ofNat 32 objs.length).setWidth 64 <<<
        (3 : BitVec 64))) e.data := by
      rw [hshEq]; rcases hbytes with ⟨Rb, hmb⟩
      rcases hsc with rfl | ⟨b, rfl⟩
      · exact ⟨Rb, hmb⟩
      · have hs := bytes_append_split (p + 8#64 + BitVec.ofNat 64 (objs.length * 8))
          (scalarToBytes i64 e.data) [b] 8 (scalarToBytes_length i64 e.data)
          (by rw [List.length_append, scalarToBytes_length, List.length_singleton]; decide)
        change (bytes _ _ ⋆ Rb) mObj at hmb; rw [hs] at hmb
        exact ⟨bytes (p + 8#64 + BitVec.ofNat 64 (objs.length * 8) + 8#64) [b] ⋆ Rb, by
          change (bytes _ (scalarToBytes i64 e.data) ⋆ _) mObj; fperm hmb⟩
    exact ⟨hdr, hne, hev, htg, hnum, hcH, hcD⟩
  cases e with
  | bvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | fvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | mvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | sort _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | const _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | app _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | lam _ _ _ bi =>
    rcases hE with ⟨_, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨bi.toU8.toNat.toUInt8, rfl⟩)
  | forallE _ _ _ bi =>
    rcases hE with ⟨_, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨bi.toU8.toNat.toUInt8, rfl⟩)
  | letE _ _ _ _ nd =>
    rcases hE with ⟨_, _, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨if nd then 1 else 0, rfl⟩)
  | lit _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | mdata _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | proj _ _ _ => rcases hE with ⟨_, _, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)

private theorem ro3_roArr {mObj : Mem 64} {p : BitVec 64} {vs : List (BitVec 64)} {i : Nat}
    (hi : i < vs.length) (h : RoArray64 mObj (p + 8#64) vs) :
    RoCell64 mObj (p + 8#64 + BitVec.ofNat 64 (i * 8)) (vs[i]'hi) := by
  induction i generalizing p vs with
  | zero =>
    cases vs with
    | nil => simp at hi
    | cons v tl =>
      rcases h with ⟨R, hm⟩; simp only [array64] at hm
      rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact ⟨_, by fperm hm⟩
  | succ k ih =>
    cases vs with
    | nil => simp at hi
    | cons v tl =>
      rcases h with ⟨R, hm⟩; simp only [array64] at hm
      have htl : RoArray64 mObj ((p + 8#64) + 8#64) tl := ⟨cell64 (p + 8#64) v ⋆ R, by fperm hm⟩
      have hrec := ih (p := p + 8#64) (by simpa using hi) htl
      have hoff : (p + 8#64) + 8#64 + BitVec.ofNat 64 (k * 8) =
          p + 8#64 + BitVec.ofNat 64 ((k + 1) * 8) := by
        rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add,
          BitVec.add_comm (BitVec.ofNat 64 (k * 8)) 8#64, ← BitVec.add_assoc]
      rwa [hoff] at hrec

private theorem ro3_roArr0 {mObj : Mem 64} {p a : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (a :: tl)) : RoCell64 mObj (p + 8#64) a := by
  rcases h with ⟨R, hm⟩; simp only [array64] at hm; exact ⟨_, by fperm hm⟩

private theorem ro3_roArr1 {mObj : Mem 64} {p a b : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (a :: b :: tl)) : RoCell64 mObj (p + 16#64) b := by
  have h1 := ro3_roArr (i := 1) (by simp) h
  simpa [show p + 8#64 + 8#64 = p + 16#64 by bv_omega] using h1

private theorem ro3_roArr2 {mObj : Mem 64} {p a b c : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (a :: b :: c :: tl)) : RoCell64 mObj (p + 24#64) c := by
  have h2 := ro3_roArr (i := 2) (by simp) h
  simpa [show p + 8#64 + 16#64 = p + 24#64 by bv_omega] using h2

private theorem ro3_roArr3 {mObj : Mem 64} {p a b c d : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (a :: b :: c :: d :: tl)) : RoCell64 mObj (p + 32#64) d := by
  have h3 := ro3_roArr (i := 3) (by simp) h
  simpa [show p + 8#64 + 24#64 = p + 32#64 by bv_omega] using h3

private theorem ro3_stk_push {H : LkHeapMap} {mOk mBad : Mem 64} {ws : List (BitVec 64)}
    {sp : Nat} {v : BitVec 64} (hStk : PlugStkOk H mOk mBad ws sp) (hlt : sp < ws.length)
    (hv : v = 1#64 ∨ PlugRoExpr H mOk mBad v) :
    PlugStkOk H mOk mBad (ws.set sp v) (sp + 1) := by
  refine ⟨by rw [List.length_set]; omega, fun k hk hkw => ?_⟩
  by_cases hke : k = sp
  · subst hke; rw [List.getElem_set_self]; exact hv
  · rw [List.getElem_set_ne (Ne.symm hke)]
    exact hStk.2 k (by omega) (by rw [List.length_set] at hkw; exact hkw)

private theorem ro3_lvl_set {H : LkHeapMap} {mOk : Mem 64} {ws : List (BitVec 64)}
    {lsp : Nat} {v : BitVec 64} (hLvl : PlugLvlStkOk H mOk ws lsp) (hlt : lsp < ws.length)
    (hv : PlugRoLevel H mOk v) : PlugLvlStkOk H mOk (ws.set lsp v) (lsp + 1) := by
  refine ⟨by rw [List.length_set]; omega, fun k hk hkw => ?_⟩
  by_cases hke : k = lsp
  · subst hke; rw [List.getElem_set_self]; exact hv
  · rw [List.getElem_set_ne (Ne.symm hke)]
    exact hLvl.2 k (by omega) (by rw [List.length_set] at hkw; exact hkw)

private theorem ro3_plugRoLevel_cases {H : LkHeapMap} {mOk : Mem 64} {p : BitVec 64}
    (h : PlugRoLevel H mOk p) :
    p = 1#64 ∨
    (∃ hdr uP, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 mOk p hdr ∧ RoCell64 mOk (p + 8#64) uP ∧ PlugRoLevel H mOk uP) ∨
    (∃ hdr uP vP, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ (hdrTag hdr = 2#32 ∨ hdrTag hdr = 3#32) ∧
      RoCell64 mOk p hdr ∧ RoCell64 mOk (p + 8#64) uP ∧ RoCell64 mOk (p + 16#64) vP ∧
      PlugRoLevel H mOk uP ∧ PlugRoLevel H mOk vP) ∨
    (∃ hdr, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ (hdrTag hdr = 4#32 ∨ hdrTag hdr = 5#32) ∧
      RoCell64 mOk p hdr) := by
  rcases h with ⟨hRo, u, hu⟩
  cases u with
  | zero => exact Or.inl hu
  | succ u0 =>
    rcases hu with ⟨uP, hct, hu0⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    exact Or.inr (Or.inl ⟨hdr, uP, hne, hev, htg, hcH, ro3_roArr0 harr, ⟨hRo, u0, hu0⟩⟩)
  | max u0 v0 =>
    rcases hu with ⟨uP, vP, hct, hu0, hv0⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    exact Or.inr (Or.inr (Or.inl ⟨hdr, uP, vP, hne, hev, Or.inl htg, hcH, ro3_roArr0 harr,
      ro3_roArr1 harr, ⟨hRo, u0, hu0⟩, ⟨hRo, v0, hv0⟩⟩))
  | imax u0 v0 =>
    rcases hu with ⟨uP, vP, hct, hu0, hv0⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    exact Or.inr (Or.inr (Or.inl ⟨hdr, uP, vP, hne, hev, Or.inr htg, hcH, ro3_roArr0 harr,
      ro3_roArr1 harr, ⟨hRo, u0, hu0⟩, ⟨hRo, v0, hv0⟩⟩))
  | param _ =>
    rcases hu with ⟨_, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, _, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    exact Or.inr (Or.inr (Or.inr ⟨hdr, hne, hev, Or.inl htg, hcH⟩))
  | mvar _ =>
    rcases hu with ⟨_, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, _, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    exact Or.inr (Or.inr (Or.inr ⟨hdr, hne, hev, Or.inr htg, hcH⟩))

private theorem ro3_plugRoLevelList_cases {H : LkHeapMap} {mOk : Mem 64} {p : BitVec 64}
    (h : PlugRoLevelList H mOk p) :
    p = 1#64 ∨
    (∃ hdr hdP tlP, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 mOk p hdr ∧ RoCell64 mOk (p + 8#64) hdP ∧ RoCell64 mOk (p + 16#64) tlP ∧
      PlugRoLevel H mOk hdP ∧ PlugRoLevelList H mOk tlP) := by
  rcases h with ⟨hRo, us, hus⟩
  cases us with
  | nil => exact Or.inl hus
  | cons u rest =>
    rcases hus with ⟨hdP, tlP, hct, hu, hrest⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    exact Or.inr ⟨hdr, hdP, tlP, hne, hev, htg, hcH, ro3_roArr0 harr, ro3_roArr1 harr,
      ⟨hRo, u, hu⟩, ⟨hRo, rest, hrest⟩⟩


/-! ## 2. Safe-Miss `lk_ro_push_rec_rules` & `lk_ro_push_cinfo_exprs` over `LiveCInfoIn H` -/

public section

/-- Total-safety MR 128 spec for `lk_ro_push_rec_rules` over `LkRecursorRule.Realizes` +
`PlugStkOk`. -/
@[expose] def lkRoPushRecRulesSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rulesPtr, stkPtr, cap, spOutPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (rules : List LkRecursorRule)
      (stkWs : List (BitVec 64)) (sp0 : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rules
        rulesPtr ∧
      stkWs.length = cap.toNat ∧ stkWs.length * 8 < 2 ^ 64 ∧
      PlugStkOk H mObjOk mObjBad stkWs sp0.toNat ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 stkPtr stkWs ⋆ cell64 spOutPtr sp0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (stkWs' : List (BitVec 64)) (sp' : BitVec 64) (m' : Mem 64),
        stkWs'.length = stkWs.length → (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → PlugStkOk H mObjOk mObjBad stkWs' sp'.toNat) →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 stkPtr stkWs' ⋆ cell64 spOutPtr sp' ⋆ R) m' →
        Q (r, ()) m'

/-- `XFree` proof for `lkRoPushRecRulesSafeSpec`. -/
theorem lkRoPushRecRulesSafeSpec_xfree : lkRoPushRecRulesSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoPushRecRulesSafeSpec`. -/
theorem lkRoPushRecRulesSafeSpec_mono : SpecMono lkRoPushRecRulesSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, rs, ws, sp, R, hRo, hBad, hRs, hL, h8, hStk, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, rs, ws, sp, R, hRo, hBad, hRs, hL, h8, hStk, hm,
     fun r ws' sp' m' hL' hr hStk' hm' => hi _ _ (hQ r ws' sp' m' hL' hr hStk' hm')⟩

/-- Real compiled C0 WP for `lk_ro_push_rec_rules.body` under `lkRoPushRecRulesSafeSpec`. -/
theorem lk_ro_push_rec_rules_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, lkRoPushRecRulesSafeSpec xs m Q X →
      Func.wp Γ lk_ro_push_rec_rules.body xs m Q X := by
  dsimp [lk_ro_push_rec_rules]
  rintro ⟨rules0, stkPtr, cap, spOutPtr, ⟨⟩⟩ m0 Q X
    ⟨H, mOk, mBad, rList0, stkWs0, sp0, R, hRo, hBad, hr0, hstkL0, hstk8, hStk0, hm0, hQ⟩
  unfold Func.wp lk_ro_push_rec_rules_body; dsimp only
  have hmSp0 : (cell64 spOutPtr sp0 ⋆ (Eq mOk ⋆ Eq mBad ⋆ array64 stkPtr stkWs0 ⋆ R)) m0 := by
    fperm hm0
  sym =>
    ftactic => refine wp_load_cell64 hmSp0 ?_
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (rules, sp, steps, ()) m' =>
        steps.toNat ≤ 256 ∧ ∃ (rem : List LkRecursorRule) (stkWs : List (BitVec 64)),
          stkWs.length = stkWs0.length ∧
          LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rem
            rules ∧
          PlugStkOk H mOk mBad stkWs sp.toNat ∧
          (Eq mOk ⋆ Eq mBad ⋆ array64 stkPtr stkWs ⋆ cell64 spOutPtr sp0 ⋆ R) m'
      refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ =>
          hJ (rules0, sp0, 0#32, ()) m0 ⟨Nat.zero_le _, rList0, stkWs0, rfl, hr0, hStk0, hm0⟩)
        (fun J (rules, sp, steps, ()) m' hInv ih => ?_)
      rcases hInv with ⟨hstLe, rem, stkWs, hstkL, hrem, hStk, hm'⟩
      by_cases hstGe : 256 ≤ steps.toNat
      · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp; omega
        cases rem with
        | nil =>
          have hr1 : rules = 1#64 := hrem; subst hr1
          have hm'Sp : (cell64 spOutPtr sp0 ⋆ (Eq mOk ⋆ Eq mBad ⋆ array64 stkPtr stkWs ⋆
            R)) m' := by
            fperm hm'
          sym =>
            fsteps
            tactic =>
              rename_i hm1
              exact hQ 1#32 stkWs sp _ hstkL (Or.inr rfl) (fun _ => hStk) (by fperm hm1)
        | cons _ _ =>
          rcases hrem with ⟨_, _, hct, _, _⟩
          obtain ⟨_, _, hev, _, _, _, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
          have hne1 : rules ≠ 1#64 := fun h => by rw [h] at hev; cases hev
          sym =>
            fsteps
            tactic => exact hQ 0#32 stkWs sp0 m' hstkL (Or.inl rfl) (fun h => by cases h) hm'
      have hstLt : steps.toNat < 256 := by omega
      have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hstLt
      cases rem with
      | nil =>
        have hr1 : rules = 1#64 := hrem; subst hr1
        have hm'Sp : (cell64 spOutPtr sp0 ⋆ (Eq mOk ⋆ Eq mBad ⋆ array64 stkPtr stkWs ⋆ R)) m' := by
          fperm hm'
        sym =>
          fsteps
          tactic =>
            rename_i hm1
            exact hQ 1#32 stkWs sp _ hstkL (Or.inr rfl) (fun _ => hStk) (by fperm hm1)
      | cons rr rest =>
        rcases rr with ⟨_, _, rhs⟩
        rcases hrem with ⟨hdP, tlP, hct, hrrL, hrest⟩
        rcases hrrL with ⟨_, _, rhsP, hctR, _, _, hRhsL⟩
        obtain ⟨hdr, hne, hev, htag, _, hcH, harr, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
        obtain ⟨_, hneR, hevR, _, _, _, harrR, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctR)
        have hne1 : rules ≠ 1#64 := fun h => by rw [h] at hev; cases hev
        have hm'Ok : (Eq mOk ⋆ (Eq mBad ⋆ array64 stkPtr stkWs ⋆ cell64 spOutPtr sp0 ⋆ R)) m' := by
          fperm hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm'Ok ?_; rw [htag]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr) hm'Ok ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneR, hevR, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          · tactic => exact hQ 0#32 stkWs sp0 m' hstkL (Or.inl rfl) (fun h => by cases h) hm'
          · ftactic =>
              have hspLt : sp.toNat < cap.toNat := by bv_omega
              have hspL : sp.toNat < stkWs.length := by rw [hstkL, hstkL0]; exact hspLt
              have hstk8' : stkWs.length * 8 < 2 ^ 64 := by rw [hstkL]; exact hstk8
              have h24 : hdP + 8#64 + 16#64 = hdP + 24#64 := by bv_omega
              refine pg_store_stk1 (idx := 2#32) hGet
                (by change RoCell64 mOk (hdP + 8#64 + 16#64) rhsP; rw [h24]; exact ro3_roArr2 harrR)
                hspL hstk8' (by fperm hm') fun m1 hm1 => ?_
              refine wp_call_ro_ctor_get hGet (roCell64_off (ro3_roArr1 harr)) (by fperm hm1) ?_
              have hspN : (sp + 1#64).toNat = sp.toNat + 1 := by have := cap.isLt; bv_omega
              have hstN : (steps + 1#32).toNat = steps.toNat + 1 := by bv_omega
              exact ih (tlP, sp + 1#64, steps + 1#32, ()) m1 (by dsimp only; omega)
                ⟨by omega, rest, stkWs.set sp.toNat rhsP, (List.length_set).trans hstkL, hrest,
                 hspN ▸ ro3_stk_push hStk hspL (Or.inr ⟨hRo, hBad, rhs, hRhsL⟩), by fperm hm1⟩

/-- Total-safety MR 128 spec for `lk_ro_push_cinfo_exprs` over `LiveCInfoIn H` + `PlugStkOk`. -/
@[expose] def lkRoPushCinfoExprsSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (ciPtr, stkPtr, cap, spOutPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (ci : LkConstInfo)
      (stkWs : List (BitVec 64)) (sp0 : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LiveCInfoIn H ciPtr ci ∧
      stkWs.length = cap.toNat ∧ stkWs.length * 8 < 2 ^ 64 ∧
      PlugStkOk H mObjOk mObjBad stkWs sp0.toNat ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 stkPtr stkWs ⋆ cell64 spOutPtr sp0 ⋆ R) m ∧
      ∀ (r : BitVec 32) (stkWs' : List (BitVec 64)) (sp' : BitVec 64) (m' : Mem 64),
        stkWs'.length = stkWs.length → (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → PlugStkOk H mObjOk mObjBad stkWs' sp'.toNat) →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ array64 stkPtr stkWs' ⋆ cell64 spOutPtr sp' ⋆ R) m' →
        Q (r, ()) m'

/-- `XFree` proof for `lkRoPushCinfoExprsSafeSpec`. -/
theorem lkRoPushCinfoExprsSafeSpec_xfree : lkRoPushCinfoExprsSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoPushCinfoExprsSafeSpec`. -/
theorem lkRoPushCinfoExprsSafeSpec_mono : SpecMono lkRoPushCinfoExprsSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, ci, ws, sp, R, hRo, hBad, hci, hL, h8, hStk, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, ci, ws, sp, R, hRo, hBad, hci, hL, h8, hStk, hm,
     fun r ws' sp' m' hL' hr hStk' hm' => hi _ _ (hQ r ws' sp' m' hL' hr hStk' hm')⟩

/-- Real compiled C0 WP for `lk_ro_push_cinfo_exprs.body` under `lkRoPushCinfoExprsSafeSpec`. -/
theorem lk_ro_push_cinfo_exprs_safe_wp (Γ : Env)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hPushRec : Γ.Has "lk_ro_push_rec_rules" lkRoPushRecRulesSafeSpec) :
    ∀ xs m Q X, lkRoPushCinfoExprsSafeSpec xs m Q X →
      Func.wp Γ lk_ro_push_cinfo_exprs.body xs m Q X := by
  dsimp [lk_ro_push_cinfo_exprs]
  rintro ⟨ciPtr, stkPtr, cap, spOutPtr, ⟨⟩⟩ m Q X
    ⟨H, mOk, mBad, ci, ws0, sp0, R, hRo, hBad, hci, hws0L, hcap8, hStk0, hm, hQ⟩
  unfold Func.wp lk_ro_push_cinfo_exprs_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ array64 stkPtr ws0 ⋆ cell64 spOutPtr sp0 ⋆ R)) m := by fperm hm
  have hmSp : (cell64 spOutPtr sp0 ⋆ (Eq mOk ⋆ Eq mBad ⋆ array64 stkPtr ws0 ⋆ R)) m := by fperm hm
  have hCommon : ∀ (tag : BitVec 32) (vp cvp tyP : BitVec 64) (tyE : LkExpr),
      (∃ hdr, ciPtr ≠ 0#64 ∧ (ciPtr &&& 1#64) = 0#64 ∧ hdrTag hdr = tag ∧ RoCell64 mOk ciPtr hdr) →
      RoCell64 mOk (ciPtr + 8#64) vp → RoCell64 mOk (vp + 8#64) cvp →
      RoCell64 mOk (cvp + 24#64) tyP → LiveExprIn H tyP tyE →
      (tag = 1#32 ∨ tag = 2#32 → ∃ valP valE, RoCell64 mOk (vp + 16#64) valP ∧
        LiveExprIn H valP valE) →
      (tag = 7#32 → ∃ rP rules, RoCell64 mOk (vp + 8#64 + 48#64) rP ∧
        LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rules rP)
          →
      wp Γ Q X (lk_ro_push_cinfo_exprs_body Val Cont (ciPtr, stkPtr, cap, spOutPtr, ())) m := by
    intro tag vp cvp tyP tyE ⟨_, h0, he0, htg, hc0⟩ hcv hcvP hcTy hTyL hValOpt hRecOpt
    sym =>
      ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he0 hc0 hmOk ?_; rw [htg]
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmOk ?_
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcvP) hmOk ?_
      fsteps_nogrp
      ftactic => refine wp_load_cell64 hmSp ?_
      fsteps_nogrp
      · tactic => exact hQ 0#32 ws0 sp0 m rfl (Or.inl rfl) (fun h => by cases h) hm
      · ftactic =>
          have hspLt : sp0.toNat < cap.toNat := by bv_omega
          have hspL0 : sp0.toNat < ws0.length := by rw [hws0L]; exact hspLt
          have h24 : cvp + 8#64 + 16#64 = cvp + 24#64 := by bv_omega
          refine pg_store_stk1 (idx := 2#32) hGet
            (by change RoCell64 mOk (cvp + 8#64 + 16#64) tyP; rw [h24]; exact hcTy)
            hspL0 hcap8 (by fperm hm) fun m1 hm1 => ?_
          have hsp1 : (sp0 + 1#64).toNat = sp0.toNat + 1 := by have := cap.isLt; bv_omega
          have hStk1 : PlugStkOk H mOk mBad (ws0.set sp0.toNat tyP) (sp0 + 1#64).toNat :=
            hsp1 ▸ ro3_stk_push hStk0 hspL0 (Or.inr ⟨hRo, hBad, tyE, hTyL⟩)
          have hsp1Len : (ws0.set sp0.toNat tyP).length = cap.toNat := by
            rw [List.length_set, hws0L]
          rw [wp]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
          by_cases h1 : tag = 1#32
          · rw [h1]; obtain ⟨valP, valE, hcVal, hValL⟩ := hValOpt (Or.inl h1)
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_cmp_uge_vv_jnz
              (fun _ => hQ 0#32 (ws0.set sp0.toNat tyP) sp0 m1 List.length_set (Or.inl rfl)
                (fun h => by cases h) (by fperm hm1))
              (fun hlt1 => ?_)
            have hsp1Lt : (sp0 + 1#64).toNat < cap.toNat := by simpa using hlt1
            refine pg_store_stk1 hGet (roCell64_off hcVal) (by rw [hsp1Len]; exact hsp1Lt)
              (by rw [List.length_set]; exact hcap8) hm1 fun m2 hm2 => ?_
            have hsp2 : (sp0 + 1#64 + 1#64).toNat = (sp0 + 1#64).toNat + 1 := by
              have := cap.isLt; bv_omega
            have hm2Sp : (cell64 spOutPtr sp0 ⋆ (Eq mOk ⋆ Eq mBad ⋆
                array64 stkPtr ((ws0.set sp0.toNat tyP).set (sp0 + 1#64).toNat valP) ⋆ R)) m2 := by
              fperm hm2
            obtain ⟨hok3, hm3⟩ := store_cell64 (sp0 + 1#64 + 1#64) hm2Sp
            rw [wp]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
            refine ⟨by dsimp only [Arg.val]; exact hok3, ?_⟩
            exact hQ 1#32 _ (sp0 + 1#64 + 1#64) _ (by simp) (Or.inr rfl)
              (fun _ => hsp2 ▸ ro3_stk_push hStk1 (by rw [hsp1Len]; exact hsp1Lt)
                (Or.inr ⟨hRo, hBad, valE, hValL⟩)) (by dsimp only [Arg.val]; fperm hm3)
          · refine wp_cmp_eq_jnz (fun h => absurd h h1) (fun _ => ?_)
            by_cases h2 : tag = 2#32
            · rw [h2]; obtain ⟨valP, valE, hcVal, hValL⟩ := hValOpt (Or.inr h2)
              refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
              refine wp_cmp_uge_vv_jnz
                (fun _ => hQ 0#32 (ws0.set sp0.toNat tyP) sp0 m1 List.length_set (Or.inl rfl)
                  (fun h => by cases h) (by fperm hm1))
                (fun hlt1 => ?_)
              have hsp1Lt : (sp0 + 1#64).toNat < cap.toNat := by simpa using hlt1
              refine pg_store_stk1 hGet (roCell64_off hcVal) (by rw [hsp1Len]; exact hsp1Lt)
                (by rw [List.length_set]; exact hcap8) hm1 fun m2 hm2 => ?_
              have hsp2 : (sp0 + 1#64 + 1#64).toNat = (sp0 + 1#64).toNat + 1 := by
                have := cap.isLt; bv_omega
              have hm2Sp : (cell64 spOutPtr sp0 ⋆ (Eq mOk ⋆ Eq mBad ⋆
                  array64 stkPtr ((ws0.set sp0.toNat tyP).set (sp0 + 1#64).toNat valP) ⋆
                    R)) m2 := by
                fperm hm2
              obtain ⟨hok3, hm3⟩ := store_cell64 (sp0 + 1#64 + 1#64) hm2Sp
              rw [wp]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              refine ⟨by dsimp only [Arg.val]; exact hok3, ?_⟩
              exact hQ 1#32 _ (sp0 + 1#64 + 1#64) _ (by simp) (Or.inr rfl)
                (fun _ => hsp2 ▸ ro3_stk_push hStk1 (by rw [hsp1Len]; exact hsp1Lt)
                  (Or.inr ⟨hRo, hBad, valE, hValL⟩)) (by dsimp only [Arg.val]; fperm hm3)
            · refine wp_cmp_eq_jnz (fun h => absurd h h2) (fun _ => ?_)
              have hm1Sp : (cell64 spOutPtr sp0 ⋆ (Eq mOk ⋆ Eq mBad ⋆
                  array64 stkPtr (ws0.set sp0.toNat tyP) ⋆ R)) m1 := by fperm hm1
              obtain ⟨hok2, hm2⟩ := store_cell64 (sp0 + 1#64) hm1Sp
              refine ⟨by dsimp only [Arg.val]; exact hok2, ?_⟩
              by_cases h7 : tag = 7#32
              · rw [h7]; obtain ⟨rP, rules, hcR, hRL⟩ := hRecOpt h7
                refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
                refine wp_call_ro_ctor_get hGet hcR (by dsimp only [Arg.val]; fperm hm2) ?_
                apply wp_call_of_spec; apply hPushRec
                refine ⟨H, mOk, mBad, rules, ws0.set sp0.toNat tyP, sp0 + 1#64, R, hRo, hBad,
                  hRL, by rw [List.length_set]; exact hws0L, by rw [List.length_set]; exact hcap8,
                  hStk1, by dsimp only [Arg.val]; fperm hm2, fun r ws' sp' m' hL' hr hStk' hm' =>
                    hQ r ws' sp' m' (hL'.trans List.length_set) hr hStk' hm'⟩
              · refine wp_cmp_eq_jnz (fun h => absurd h h7) (fun _ => ?_)
                exact hQ 1#32 _ (sp0 + 1#64) _ List.length_set (Or.inr rfl)
                  (fun _ => hStk1) (by dsimp only [Arg.val]; fperm hm2)
  cases ci with
  | axInfo av =>
    rcases av with ⟨⟨_, _, tyE⟩, _⟩
    rcases hci with ⟨vp, hct0, cvp, hctV, _, _, tyP, hctC, _, _, hTyL⟩
    obtain ⟨hdr, h0, he0, ht0, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctV)
    obtain ⟨_, _, _, _, _, _, harrC, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctC)
    exact hCommon 0#32 vp cvp tyP tyE ⟨hdr, h0, he0, ht0, hc0⟩ (ro3_roArr0 harr0) (ro3_roArr0 harrV)
      (ro3_roArr2 harrC) hTyL (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
  | defnInfo dv =>
    rcases dv with ⟨⟨_, _, tyE⟩, valE, _, _, _⟩
    rcases hci with ⟨vp, hct0, cvp, valP, _, _, hctV, ⟨_, _, tyP, hctC, _, _, hTyL⟩, hValL, _, _⟩
    obtain ⟨hdr, h0, he0, ht0, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctV)
    obtain ⟨_, _, _, _, _, _, harrC, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctC)
    exact hCommon 1#32 vp cvp tyP tyE ⟨hdr, h0, he0, ht0, hc0⟩ (ro3_roArr0 harr0) (ro3_roArr0 harrV)
      (ro3_roArr2 harrC) hTyL (fun _ => ⟨valP, valE, ro3_roArr1 harrV, hValL⟩) (fun h => by cases h)
  | thmInfo tv =>
    rcases tv with ⟨⟨_, _, tyE⟩, valE, _⟩
    rcases hci with ⟨vp, hct0, cvp, valP, _, hctV, ⟨_, _, tyP, hctC, _, _, hTyL⟩, hValL, _⟩
    obtain ⟨hdr, h0, he0, ht0, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctV)
    obtain ⟨_, _, _, _, _, _, harrC, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctC)
    exact hCommon 2#32 vp cvp tyP tyE ⟨hdr, h0, he0, ht0, hc0⟩ (ro3_roArr0 harr0) (ro3_roArr0 harrV)
      (ro3_roArr2 harrC) hTyL (fun _ => ⟨valP, valE, ro3_roArr1 harrV, hValL⟩) (fun h => by cases h)
  | opaqueInfo ov =>
    rcases ov with ⟨⟨_, _, tyE⟩, _, _, _⟩
    rcases hci with ⟨vp, hct0, cvp, _, _, hctV, ⟨_, _, tyP, hctC, _, _, hTyL⟩, _, _⟩
    obtain ⟨hdr, h0, he0, ht0, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctV)
    obtain ⟨_, _, _, _, _, _, harrC, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctC)
    exact hCommon 3#32 vp cvp tyP tyE ⟨hdr, h0, he0, ht0, hc0⟩ (ro3_roArr0 harr0) (ro3_roArr0 harrV)
      (ro3_roArr2 harrC) hTyL (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
  | quotInfo qv =>
    rcases qv with ⟨⟨_, _, tyE⟩, _⟩
    rcases hci with ⟨vp, hct0, cvp, hctV, _, _, tyP, hctC, _, _, hTyL⟩
    obtain ⟨hdr, h0, he0, ht0, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctV)
    obtain ⟨_, _, _, _, _, _, harrC, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctC)
    exact hCommon 4#32 vp cvp tyP tyE ⟨hdr, h0, he0, ht0, hc0⟩ (ro3_roArr0 harr0) (ro3_roArr0 harrV)
      (ro3_roArr2 harrC) hTyL (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
  | inductInfo iv =>
    rcases iv with ⟨⟨_, _, tyE⟩, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp, hct0, _, cvp, _, _, _, _, _, hctV, ⟨_, _, tyP, hctC, _, _, hTyL⟩, _, _, _,
      _, _⟩
    obtain ⟨hdr, h0, he0, ht0, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctV)
    obtain ⟨_, _, _, _, _, _, harrC, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctC)
    exact hCommon 5#32 vp cvp tyP tyE ⟨hdr, h0, he0, ht0, hc0⟩ (ro3_roArr0 harr0) (ro3_roArr0 harrV)
      (ro3_roArr2 harrC) hTyL (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
  | ctorInfo cv =>
    rcases cv with ⟨⟨_, _, tyE⟩, _, _, _, _, _⟩
    rcases hci with ⟨vp, hct0, cvp, _, _, _, _, hctV, ⟨_, _, tyP, hctC, _, _, hTyL⟩, _, _, _, _⟩
    obtain ⟨hdr, h0, he0, ht0, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctV)
    obtain ⟨_, _, _, _, _, _, harrC, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctC)
    exact hCommon 6#32 vp cvp tyP tyE ⟨hdr, h0, he0, ht0, hc0⟩ (ro3_roArr0 harr0) (ro3_roArr0 harrV)
      (ro3_roArr2 harrC) hTyL (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
  | recInfo rv =>
    rcases rv with ⟨⟨_, _, tyE⟩, _, _, _, _, _, rules, _, _⟩
    rcases hci with ⟨vp, hct0, cvp, _, _, _, _, _, rP, hctV, ⟨_, _, tyP, hctC, _, _, hTyL⟩, _, _, _,
      _, _, hRL⟩
    obtain ⟨hdr, h0, he0, ht0, _, hc0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
    obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctV)
    obtain ⟨_, _, _, _, _, _, harrC, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctC)
    exact hCommon 7#32 vp cvp tyP tyE ⟨hdr, h0, he0, ht0, hc0⟩ (ro3_roArr0 harr0) (ro3_roArr0 harrV)
      (ro3_roArr2 harrC) hTyL (fun h => by rcases h with h | h <;> cases h)
      (fun _ => ⟨rP, rules, by simpa using ro3_roArr (i := 6) (by simp) harrV, hRL⟩)


/-! ## 3. Safe-Miss `lk_ro_scan_expr_stk` over `PlugStkOk` + `PlugVisOk` -/

/-- Total-safety MR 128 spec for `lk_ro_scan_expr_stk` over `PlugStkOk` + `PlugVisOk`
(ZERO `mpAlloc < 2^31`, ZERO `depth ≤ 64`!). -/
@[expose] def lkRoScanExprStkSafeSpec : Spec [i64, i64, i64] [i64] :=
  fun (scPtr, _dataMask, steps0, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64)
      (exprStk exprCap exprSp0 visBuf visCap visLen0 maxSteps
        pairsPtr capPairs wlMaxSteps : BitVec 64)
      (stkWs visWs wlWs : List (BitVec 64)) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      stkWs.length = exprCap.toNat ∧ exprCap.toNat * 8 < 2 ^ 64 ∧
      visWs.length = visCap.toNat ∧ visCap.toNat * 8 < 2 ^ 64 ∧
      wlWs.length = 2 * capPairs.toNat ∧ 16 * capPairs.toNat < 2 ^ 64 ∧
      steps0.toNat ≤ maxSteps.toNat ∧
      PlugStkOk H mObjOk mObjBad stkWs exprSp0.toNat ∧
      PlugVisOk H mObjOk mObjBad visWs visLen0.toNat ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆
        proofGateScratchMem scPtr exprStk exprCap exprSp0 visBuf visCap visLen0 maxSteps
          pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆ R) m ∧
      ∀ (steps1 exprSp1 visLen1 : BitVec 64)
        (stkWs' visWs' wlWs' : List (BitVec 64)) (m' : Mem 64),
        stkWs'.length = stkWs.length → visWs'.length = visWs.length →
        wlWs'.length = wlWs.length →
        steps0.toNat ≤ steps1.toNat → steps1.toNat ≤ maxSteps.toNat →
        PlugVisOk H mObjOk mObjBad visWs' visLen1.toNat →
        (Eq mObjOk ⋆ Eq mObjBad ⋆
          proofGateScratchMem scPtr exprStk exprCap exprSp1 visBuf visCap visLen1 maxSteps
            pairsPtr capPairs wlMaxSteps stkWs' visWs' wlWs' ⋆ R) m' →
        Q (steps1, ()) m'

/-- `XFree` proof for `lkRoScanExprStkSafeSpec`. -/
theorem lkRoScanExprStkSafeSpec_xfree : lkRoScanExprStkSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoScanExprStkSafeSpec`. -/
theorem lkRoScanExprStkSafeSpec_mono : SpecMono lkRoScanExprStkSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, eS, eC, eSp, vB, vC, vL, mSt, pP, cP, wM,
      sW, vW, wW, R, hRo, hBad, hsL, hs8, hvL, hv8, hwL, hw16, hst0, hStk, hVis, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, eS, eC, eSp, vB, vC, vL, mSt, pP, cP, wM, sW, vW, wW, R, hRo, hBad,
     hsL, hs8, hvL, hv8, hwL, hw16, hst0, hStk, hVis, hm,
     fun s1 e1 v1 sw' vw' ww' m' h1 h2 h3 h4 h5 hv' hm' =>
       hi _ _ (hQ s1 e1 v1 sw' vw' ww' m' h1 h2 h3 h4 h5 hv' hm')⟩

end

private theorem ro3_scan_lvl_step_wp {Γ : Env}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i64]} {X : XPost} {H : LkHeapMap} {mOk mC : Mem 64} {F : Mem 64 → Prop}
    {dataMask pairsPtr capPairs stNext lsp1 : BitVec 64}
    {wWC : List (BitVec 64)} {Jl : Cont [i64, i64]}
    {ok1 okP okZ okPm okPmM okS okSc okM okMc okI okIc}
    (hLvlPop : PlugLvlStkOk H mOk wWC lsp1.toNat) (hlsp1W : lsp1.toNat < wWC.length)
    (hlvOk : PlugRoLevel H mOk (wWC[lsp1.toNat]'hlsp1W))
    (hwCL0 : wWC.length = 2 * capPairs.toNat) (hw16 : 16 * capPairs.toNat < 2 ^ 64)
    (hlsp1Le : lsp1.toNat ≤ capPairs.toNat)
    (hmC : (Eq mOk ⋆ array64 pairsPtr wWC ⋆ F) mC)
    (hFail : Q (stNext, ()) mC)
    (hCont : ∀ (lspN : BitVec 64) (wW' : List (BitVec 64)) (m' : Mem 64),
      lspN.toNat ≤ capPairs.toNat → wW'.length = wWC.length →
      PlugLvlStkOk H mOk wW' lspN.toNat →
      (Eq mOk ⋆ array64 pairsPtr wW' ⋆ F) m' → Jl (stNext, lspN, ()) m') :
    let lv := wWC[lsp1.toNat]'hlsp1W
    wp Γ Q X
      (.let_ (ts := [Ty.bool])
        { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok1,
          args := (Arg.var lv, Arg.imm 1, ()) } fun p1 =>
       .jnz (Arg.var p1.fst) (.jump Jl (Arg.var stNext, Arg.var lsp1, ()))
        (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (Arg.var lv, ()) fun rp =>
         .let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okP,
            args := (Arg.var rp.fst, Arg.imm 0, ()) } fun pp =>
         .jnz (Arg.var pp.fst) (.ret (Arg.var stNext, ()))
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var lv, ()) fun lt =>
           .let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okZ,
              args := (Arg.var lt.fst, Arg.imm 0, ()) } fun pz =>
           .jnz (Arg.var pz.fst) (.jump Jl (Arg.var stNext, Arg.var lsp1, ()))
            (.let_ (ts := [Ty.bool])
              { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okPm,
                args := (Arg.var lt.fst, Arg.imm 4, ()) } fun ppm =>
             .jnz (Arg.var ppm.fst)
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.and i64,
                   args := (Arg.var dataMask, Arg.var 0x0000080000000000#64, ()) } fun pa =>
                .let_ (ts := [Ty.bool])
                 { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool okPmM,
                   args := (Arg.var pa.fst, Arg.imm 0, ()) } fun pm =>
                .jnz (Arg.var pm.fst) (.ret (Arg.var stNext, ()))
                  (.jump Jl (Arg.var stNext, Arg.var lsp1, ())))
              (.let_ (ts := [Ty.bool])
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okS,
                  args := (Arg.var lt.fst, Arg.imm 1, ()) } fun ps =>
               .jnz (Arg.var ps.fst)
                 (.let_ (ts := [Ty.bool])
                   { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool okSc,
                     args := (Arg.var lsp1, Arg.var capPairs, ()) } fun pc =>
                  .jnz (Arg.var pc.fst) (.ret (Arg.var stNext, ()))
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var lsp1, Arg.imm 8, ()) } fun a0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pairsPtr, Arg.var a0.fst, ()) } fun a1 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var lv, Arg.imm 0, ()) fun v0 =>
                    .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var lsp1, Arg.imm 1, ()) } fun lN =>
                      .jump Jl (Arg.var stNext, Arg.var lN.fst, ()))))
                (.let_ (ts := [Ty.bool])
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okM,
                    args := (Arg.var lt.fst, Arg.imm 2, ()) } fun pmx =>
                 .jnz (Arg.var pmx.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var capPairs, Arg.var lsp1, ()) } fun pd =>
                    .let_ (ts := [Ty.bool])
                     { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool okMc,
                       args := (Arg.var pd.fst, Arg.imm 2, ()) } fun pc =>
                    .jnz (Arg.var pc.fst) (.ret (Arg.var stNext, ()))
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var lsp1, Arg.imm 8, ()) } fun a0 =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var pairsPtr, Arg.var a0.fst, ()) } fun a1 =>
                      .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                        (Arg.var lv, Arg.imm 0, ()) fun v0 =>
                      .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                       (.let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var lsp1, Arg.imm 1, ()) } fun b0 =>
                        .let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                        .let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pairsPtr, Arg.var b1.fst, ()) } fun b2 =>
                        .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                          (Arg.var lv, Arg.imm 1, ()) fun v1 =>
                        .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                         (.let_ (ts := [i64])
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var lsp1, Arg.imm 2, ()) } fun lN =>
                          .jump Jl (Arg.var stNext, Arg.var lN.fst, ())))))
                  (.let_ (ts := [Ty.bool])
                    { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okI,
                      args := (Arg.var lt.fst, Arg.imm 3, ()) } fun pimx =>
                   .jnz (Arg.var pimx.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var capPairs, Arg.var lsp1, ()) } fun pd =>
                      .let_ (ts := [Ty.bool])
                       { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool okIc,
                         args := (Arg.var pd.fst, Arg.imm 2, ()) } fun pc =>
                      .jnz (Arg.var pc.fst) (.ret (Arg.var stNext, ()))
                       (.let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var lsp1, Arg.imm 8, ()) } fun a0 =>
                        .let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pairsPtr, Arg.var a0.fst, ()) } fun a1 =>
                        .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                          (Arg.var lv, Arg.imm 0, ()) fun v0 =>
                        .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                         (.let_ (ts := [i64])
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var lsp1, Arg.imm 1, ()) } fun b0 =>
                          .let_ (ts := [i64])
                           { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                          .let_ (ts := [i64])
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var pairsPtr, Arg.var b1.fst, ()) } fun b2 =>
                          .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                            (Arg.var lv, Arg.imm 1, ()) fun v1 =>
                          .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                           (.let_ (ts := [i64])
                             { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var lsp1, Arg.imm 2, ()) } fun lN =>
                            .jump Jl (Arg.var stNext, Arg.var lN.fst, ())))))
                    (.ret (Arg.var stNext, ()))))))))) mC := by
  have hmCOk : (Eq mOk ⋆ (array64 pairsPtr wWC ⋆ F)) mC := by fperm hmC
  have hw8 : wWC.length * 8 < 2 ^ 64 := by omega
  rcases ro3_plugRoLevel_cases hlvOk with hlv1 |
      ⟨hdr, uP, hne, hev, htg, hcH, hc0, huOk⟩ |
      ⟨hdr, uP, vP, hne, hev, htg, hcH, hc0, hc1, huOk, hvOk⟩ |
      ⟨hdr, hne, hev, htg, hcH⟩
  · dsimp only; rw [hlv1]
    exact wp_cmp_eq_jnz (fun _ => hCont lsp1 wWC mC hlsp1Le rfl hLvlPop hmC) (fun h => absurd rfl h)
  · have hne1 : wWC[lsp1.toNat]'hlsp1W ≠ 1#64 := fun h => by rw [h] at hev; cases hev
    refine wp_cmp_eq_jnz (fun h => absurd h hne1) (fun _ => ?_)
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmCOk ?_; rw [htg]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
    refine wp_cmp_uge_vv_jnz (fun _ => hFail) (fun hlt => ?_)
    have hltN : lsp1.toNat < capPairs.toNat := by simpa using hlt
    refine pg_store_stk1 hGet (by simpa using hc0) (by omega) hw8 hmC fun m2 hm2 => ?_
    have hN : (lsp1 + 1).toNat = lsp1.toNat + 1 := by have := capPairs.isLt; bv_omega
    exact hCont (lsp1 + 1) _ m2 (by omega) List.length_set
      (hN ▸ ro3_lvl_set hLvlPop (by omega) huOk) hm2
  · have hne1 : wWC[lsp1.toNat]'hlsp1W ≠ 1#64 := fun h => by rw [h] at hev; cases hev
    refine wp_cmp_eq_jnz (fun h => absurd h hne1) (fun _ => ?_)
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmCOk ?_
    rcases htg with h2 | h3
    · rw [h2]
      refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))))
      refine wp_sub_ult_jnz hlsp1Le (fun _ => hFail) (fun h2c => ?_)
      have h2n : (2 : BitVec 64).toNat = 2 := rfl
      have h1 : (lsp1 + 1#64).toNat = lsp1.toNat + 1 := by bv_omega
      have hN : (lsp1 + 2).toNat = lsp1.toNat + 2 := by bv_omega
      refine pg_store_stk1 hGet (by simpa using hc0) (by omega) hw8 hmC fun m1 hm1 => ?_
      refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc1)
        (by rw [List.length_set, h1]; omega) (by rw [List.length_set]; exact hw8) hm1 fun m2 hm2 =>
          ?_
      rw [h1] at hm2
      have hL1 := ro3_lvl_set hLvlPop (by omega) huOk
      have hL2 := ro3_lvl_set hL1 (by rw [List.length_set]; omega) hvOk
      exact hCont (lsp1 + 2) _ m2 (by omega) (by rw [List.length_set, List.length_set])
        (by rwa [hN]) hm2
    · rw [h3]
      refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))))
      refine wp_sub_ult_jnz hlsp1Le (fun _ => hFail) (fun h2c => ?_)
      have h2n : (2 : BitVec 64).toNat = 2 := rfl
      have h1 : (lsp1 + 1#64).toNat = lsp1.toNat + 1 := by bv_omega
      have hN : (lsp1 + 2).toNat = lsp1.toNat + 2 := by bv_omega
      refine pg_store_stk1 hGet (by simpa using hc0) (by omega) hw8 hmC fun m1 hm1 => ?_
      refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc1)
        (by rw [List.length_set, h1]; omega) (by rw [List.length_set]; exact hw8) hm1 fun m2 hm2 =>
          ?_
      rw [h1] at hm2
      have hL1 := ro3_lvl_set hLvlPop (by omega) huOk
      have hL2 := ro3_lvl_set hL1 (by rw [List.length_set]; omega) hvOk
      exact hCont (lsp1 + 2) _ m2 (by omega) (by rw [List.length_set, List.length_set])
        (by rwa [hN]) hm2
  · have hne1 : wWC[lsp1.toNat]'hlsp1W ≠ 1#64 := fun h => by rw [h] at hev; cases hev
    refine wp_cmp_eq_jnz (fun h => absurd h hne1) (fun _ => ?_)
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmCOk ?_
    rcases htg with h4 | h5
    · rw [h4]
      exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => wp_and_ne0_jnz (fun _ => hFail)
          (fun _ => hCont lsp1 wWC mC hlsp1Le rfl hLvlPop hmC)) (fun h => absurd rfl h))
    · rw [h5]
      exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ => hFail)))))

private theorem ro3_scan_nonleaf_head_wp {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i64]} {X : XPost} {H : LkHeapMap} {mOk mBad m' : Mem 64} {F : Mem 64 → Prop}
    {exprStk exprCap sp1 depth stepsNext ePtr : BitVec 64}
    {sW : List (BitVec 64)} {eVal : LkExpr} {J : Cont [i64, i64, i64]}
    {kRest : Expr Val Cont [i64]} {ok5 ok5c ok6 ok6c ok6d ok7 ok7c ok7d}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (hStkPop : PlugStkOk H mOk mBad sW sp1.toNat) (heL : LiveExprIn H ePtr eVal)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ exprCap.toNat)
    (hNotLeaf : ro3ExprTag eVal ≠ 0#32 ∧ ro3ExprTag eVal ≠ 1#32 ∧ ro3ExprTag eVal ≠ 2#32 ∧
      ro3ExprTag eVal ≠ 3#32 ∧ ro3ExprTag eVal ≠ 4#32 ∧ ro3ExprTag eVal ≠ 9#32)
    (hm' : (Eq mOk ⋆ array64 exprStk sW ⋆ F) m')
    (hFail0 : Q (stepsNext, ()) m')
    (hJump : ∀ (spN depthN : BitVec 64) (sW' : List (BitVec 64)) (mN : Mem 64),
      spN.toNat ≤ exprCap.toNat → sW'.length = sW.length →
      PlugStkOk H mOk mBad sW' spN.toNat →
      (Eq mOk ⋆ array64 exprStk sW' ⋆ F) mN → J (stepsNext, spN, depthN, ()) mN)
    (hkRest : ro3ExprTag eVal ≠ 5#32 → ro3ExprTag eVal ≠ 6#32 → ro3ExprTag eVal ≠ 7#32 →
      wp Γ Q X kRest m') :
    let tag := ro3ExprTag eVal
    wp Γ Q X
      (.let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok5,
          args := (Arg.var tag, Arg.imm 5, ()) } fun p5 =>
       .jnz (Arg.var p5.fst)
         (.let_ (ts := [i64])
           { sig := [i64, i64], code := OpCode.sub i64,
             args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
          .let_ (ts := [Ty.bool])
           { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok5c,
             args := (Arg.var ps.fst, Arg.imm 2, ()) } fun pc =>
          .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
            (.let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
             .let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
             .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
               (Arg.var ePtr, Arg.imm 0, ()) fun v0 =>
             .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
              (.let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
               .let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
               .let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
               .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                 (Arg.var ePtr, Arg.imm 1, ()) fun v1 =>
               .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                (.let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var sp1, Arg.imm 2, ()) } fun spN =>
                 .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depth, ())))))
        (.let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok6,
            args := (Arg.var tag, Arg.imm 6, ()) } fun p6 =>
         .jnz (Arg.var p6.fst)
           (.let_ (ts := [i64])
             { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
            .let_ (ts := [Ty.bool])
             { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok6c,
               args := (Arg.var ps.fst, Arg.imm 3, ()) } fun pc =>
            .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
             (.let_ (ts := [Ty.bool])
               { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok6d,
                 args := (Arg.var depth, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) } fun pd =>
              .jnz (Arg.var pd.fst) (.ret (Arg.var stepsNext, ()))
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                  (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
                .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                 (.let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                  .store (t := i64) (Arg.imm 1) (Arg.var b2.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var sp1, Arg.imm 2, ()) } fun c0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var c0.fst, Arg.imm 8, ()) } fun c1 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var c1.fst, ()) } fun c2 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                    .store (t := i64) (Arg.var v1.fst) (Arg.var c2.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 3, ()) } fun spN =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var depth, Arg.imm 1, ()) } fun depthN =>
                      .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depthN.fst, ())))))))
          (.let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok7,
              args := (Arg.var tag, Arg.imm 7, ()) } fun p7 =>
           .jnz (Arg.var p7.fst)
             (.let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.sub i64,
                 args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
              .let_ (ts := [Ty.bool])
               { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok7c,
                 args := (Arg.var ps.fst, Arg.imm 3, ()) } fun pc =>
              .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
               (.let_ (ts := [Ty.bool])
                 { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok7d,
                   args := (Arg.var depth, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) } fun pd =>
                .jnz (Arg.var pd.fst) (.ret (Arg.var stepsNext, ()))
                 (.let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                  .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                    (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
                  .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                    .store (t := i64) (Arg.imm 1) (Arg.var b2.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 2, ()) } fun c0 =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var c0.fst, Arg.imm 8, ()) } fun c1 =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var exprStk, Arg.var c1.fst, ()) } fun c2 =>
                      .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                        (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                      .store (t := i64) (Arg.var v1.fst) (Arg.var c2.fst)
                       (.let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var sp1, Arg.imm 3, ()) } fun spN =>
                        .let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var depth, Arg.imm 1, ()) } fun depthN =>
                        .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depthN.fst, ())))))))
             kRest))) m' := by
  have hs8W : sW.length * 8 < 2 ^ 64 := by rw [hsL]; exact hs8
  cases eVal with
  | bvar _ => exact absurd rfl hNotLeaf.1
  | fvar _ => exact absurd rfl hNotLeaf.2.1
  | mvar _ => exact absurd rfl hNotLeaf.2.2.1
  | sort _ => exact absurd rfl hNotLeaf.2.2.2.1
  | const _ _ => exact absurd rfl hNotLeaf.2.2.2.2.1
  | lit _ => exact absurd rfl hNotLeaf.2.2.2.2.2
  | app fn arg =>
    rcases heL with ⟨fP, aP, hct, hf, ha⟩
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    dsimp only [ro3ExprTag]
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun h2c => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have h1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hN : (sp1 + 2).toNat = sp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (by simpa using ro3_roArr0 harr) (by omega) hs8W hm' fun m2 hm2 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off (ro3_roArr1 harr))
      (by rw [List.length_set, h1]; omega) (by rw [List.length_set]; exact hs8W) hm2 fun m3 hm3 =>
        ?_
    rw [h1] at hm3
    have hS1 := ro3_stk_push hStkPop (by omega) (Or.inr ⟨hRo, hBad, fn, hf⟩)
    have hS2 := ro3_stk_push hS1 (by rw [List.length_set]; omega) (Or.inr ⟨hRo, hBad, arg, ha⟩)
    exact hJump (sp1 + 2) depth _ m3 (by omega) (by rw [List.length_set, List.length_set])
      (by rwa [hN]) hm3
  | lam _ ty bd _ | forallE _ ty bd _ =>
    rcases heL with ⟨_, tP, bP, hct, _, ht, hb⟩
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    dsimp only [ro3ExprTag]
    first
    | refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
    | refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun h3c => ?_)
    refine wp_cmp_eq_jnz (fun _ => hFail0) (fun _ => ?_)
    have h3n : (3 : BitVec 64).toNat = 3 := rfl
    have h1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have h2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    have hN : (sp1 + 3).toNat = sp1.toNat + 3 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off (ro3_roArr1 harr)) (by omega) hs8W hm' fun m2 hm2 => ?_
    refine pg_store_imm_off (off := 1#64) (imm := 1#64)
      (by rw [List.length_set, h1]; omega) (by rw [List.length_set]; exact hs8W) hm2 fun m3 hm3 =>
        ?_
    have h24 : ePtr + 8#64 + 16#64 = ePtr + 24#64 := by bv_omega
    refine pg_store_stk_off (off := 2#64) (idx := 2#32) hGet
      (by change RoCell64 mOk (ePtr + 8#64 + 16#64) bP; rw [h24]; exact ro3_roArr2 harr)
      (by rw [List.length_set, List.length_set, h2]; omega)
      (by rw [List.length_set, List.length_set]; exact hs8W) hm3 fun m4 hm4 => ?_
    rw [h1, h2] at hm4
    have hS1 := ro3_stk_push hStkPop (by omega) (Or.inr ⟨hRo, hBad, ty, ht⟩)
    have hS2 := ro3_stk_push hS1 (by rw [List.length_set]; omega) (Or.inl rfl)
    have hS3 := ro3_stk_push hS2 (by rw [List.length_set, List.length_set]; omega) (Or.inr ⟨hRo,
      hBad, bd, hb⟩)
    exact hJump (sp1 + 3) (depth + 1) _ m4 (by omega)
      (by rw [List.length_set, List.length_set, List.length_set])
      (by rwa [hN, show sp1.toNat + 3 = sp1.toNat + 1 + 1 + 1 by omega]) hm4
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    dsimp only [ro3ExprTag]
    exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        hkRest (by dsimp only [ro3ExprTag]; decide)
          (by dsimp only [ro3ExprTag]; decide) (by dsimp only [ro3ExprTag]; decide))))

/-- Helper for `lk_ro_scan_expr_stk_safe_wp` handling tags 8 (`letE`), 10 (`mdata`), 11 (`proj`). -/
private theorem ro3_scan_nonleaf_tail_wp {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSafeSpec)
    {Q : Post [i64]} {X : XPost} {H : LkHeapMap} {mOk mBad m' : Mem 64} {F : Mem 64 → Prop}
    {scPtr exprStk exprCap visBuf visCap vl sp1 depth stepsNext ePtr : BitVec 64}
    {sW vW : List (BitVec 64)} {eVal : LkExpr} {J : Cont [i64, i64, i64]}
    {ok8 ok8c ok8d ok10 ok10c ok11 ok11c ok11s}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (hStkPop : PlugStkOk H mOk mBad sW sp1.toNat) (hVis : PlugVisOk H mOk mBad vW vl.toNat)
    (heL : LiveExprIn H ePtr eVal)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : vW.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ exprCap.toNat)
    (hOnly81011 : ro3ExprTag eVal = 8#32 ∨ ro3ExprTag eVal = 10#32 ∨ ro3ExprTag eVal = 11#32)
    (hm' : (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
      array64 visBuf vW ⋆ F) m')
    (hFail : ∀ (vl' : BitVec 64) (vW' : List (BitVec 64)) (m2 : Mem 64),
      vW'.length = vW.length → PlugVisOk H mOk mBad vW' vl'.toNat →
      (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 40#64) vl' ⋆ array64 exprStk sW ⋆
        array64 visBuf vW' ⋆ F) m2 → Q (stepsNext, ()) m2)
    (hJump : ∀ (spN depthN vl' : BitVec 64) (sW' vW' : List (BitVec 64)) (mN : Mem 64),
      spN.toNat ≤ exprCap.toNat → sW'.length = sW.length → vW'.length = vW.length →
      PlugStkOk H mOk mBad sW' spN.toNat → PlugVisOk H mOk mBad vW' vl'.toNat →
      (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 40#64) vl' ⋆ array64 exprStk sW' ⋆
        array64 visBuf vW' ⋆ F) mN → J (stepsNext, spN, depthN, ()) mN) :
    let tag := ro3ExprTag eVal
    wp Γ Q X
      (.let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok8,
          args := (Arg.var tag, Arg.imm 8, ()) } fun p8 =>
       .jnz (Arg.var p8.fst)
         (.let_ (ts := [i64])
           { sig := [i64, i64], code := OpCode.sub i64,
             args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
          .let_ (ts := [Ty.bool])
           { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok8c,
             args := (Arg.var ps.fst, Arg.imm 4, ()) } fun pc =>
          .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
           (.let_ (ts := [Ty.bool])
             { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok8d,
               args := (Arg.var depth, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) } fun pd =>
            .jnz (Arg.var pd.fst) (.ret (Arg.var stepsNext, ()))
             (.let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
              .let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
              .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
              .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                  (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                 (.let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var sp1, Arg.imm 2, ()) } fun c0 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var c0.fst, Arg.imm 8, ()) } fun c1 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var exprStk, Arg.var c1.fst, ()) } fun c2 =>
                  .store (t := i64) (Arg.imm 1) (Arg.var c2.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var sp1, Arg.imm 3, ()) } fun d0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var d0.fst, Arg.imm 8, ()) } fun d1 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var d1.fst, ()) } fun d2 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var ePtr, Arg.imm 3, ()) fun v3 =>
                    .store (t := i64) (Arg.var v3.fst) (Arg.var d2.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 4, ()) } fun spN =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var depth, Arg.imm 1, ()) } fun depthN =>
                      .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depthN.fst, ()))))))))
         (.let_ (ts := [Ty.bool])
           { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok10,
             args := (Arg.var tag, Arg.imm 10, ()) } fun p10 =>
          .jnz (Arg.var p10.fst)
            (.let_ (ts := [Ty.bool])
              { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok10c,
                args := (Arg.var sp1, Arg.var exprCap, ()) } fun pu =>
             .jnz (Arg.var pu.fst) (.ret (Arg.var stepsNext, ()))
              (.let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
               .let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
               .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                 (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
               .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                (.let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var sp1, Arg.imm 1, ()) } fun spN =>
                 .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depth, ()))))
            (.let_ (ts := [Ty.bool])
              { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok11,
                args := (Arg.var tag, Arg.imm 11, ()) } fun p11 =>
             .jnz (Arg.var p11.fst)
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var scPtr, Arg.imm 40, ()) } fun vlPtr =>
                .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                  (Arg.var ePtr, Arg.imm 0, ()) fun nmV =>
                .call "lk_ro_vis_enqueue" (as := [i64, i64, i64, i64]) (bs := [i32])
                  (Arg.var visBuf, Arg.var visCap, Arg.var vlPtr.fst, Arg.var nmV.fst,
                    ()) fun eqR =>
                .let_ (ts := [Ty.bool])
                 { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok11c,
                   args := (Arg.var eqR.fst, Arg.imm 0, ()) } fun peq =>
                .jnz (Arg.var peq.fst) (.ret (Arg.var stepsNext, ()))
                 (.let_ (ts := [Ty.bool])
                   { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok11s,
                     args := (Arg.var sp1, Arg.var exprCap, ()) } fun pu =>
                  .jnz (Arg.var pu.fst) (.ret (Arg.var stepsNext, ()))
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var ePtr, Arg.imm 2, ()) fun v2 =>
                    .store (t := i64) (Arg.var v2.fst) (Arg.var a1.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 1, ()) } fun spN =>
                      .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depth, ())))))
               (.ret (Arg.var stepsNext, ()))))) m' := by
  have hs8W : sW.length * 8 < 2 ^ 64 := by rw [hsL]; exact hs8
  have hFail0 : Q (stepsNext, ()) m' := hFail vl vW m' rfl hVis hm'
  cases eVal with
  | letE _ ty vlE bd _ =>
    rcases heL with ⟨_, tP, vP, bP, hct, _, ht, hv, hb⟩
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    dsimp only [ro3ExprTag]
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun h4c => ?_)
    refine wp_cmp_eq_jnz (fun _ => hFail0) (fun _ => ?_)
    have h4n : (4 : BitVec 64).toNat = 4 := rfl
    have h1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have h2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    have h3 : (sp1 + 3#64).toNat = sp1.toNat + 3 := by bv_omega
    have hN : (sp1 + 4).toNat = sp1.toNat + 4 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off (ro3_roArr1 harr)) (by omega) hs8W
      (by fperm hm') fun m2 hm2 => ?_
    have h24 : ePtr + 8#64 + 16#64 = ePtr + 24#64 := by bv_omega
    refine pg_store_stk_off (off := 1#64) (idx := 2#32) hGet
      (by change RoCell64 mOk (ePtr + 8#64 + 16#64) vP; rw [h24]; exact ro3_roArr2 harr)
      (by rw [List.length_set, h1]; omega) (by rw [List.length_set]; exact hs8W) hm2 fun m3 hm3 =>
        ?_
    refine pg_store_imm_off (off := 2#64) (imm := 1#64)
      (by rw [List.length_set, List.length_set, h2]; omega)
      (by rw [List.length_set, List.length_set]; exact hs8W) hm3 fun m4 hm4 => ?_
    have h32 : ePtr + 8#64 + 24#64 = ePtr + 32#64 := by bv_omega
    refine pg_store_stk_off (off := 3#64) (idx := 3#32) hGet
      (by change RoCell64 mOk (ePtr + 8#64 + 24#64) bP; rw [h32]; exact ro3_roArr3 harr)
      (by rw [List.length_set, List.length_set, List.length_set, h3]; omega)
      (by rw [List.length_set, List.length_set, List.length_set]; exact hs8W) hm4 fun m5 hm5 => ?_
    rw [h1, h2, h3] at hm5
    have hS1 := ro3_stk_push hStkPop (by omega) (Or.inr ⟨hRo, hBad, ty, ht⟩)
    have hS2 := ro3_stk_push hS1 (by rw [List.length_set]; omega) (Or.inr ⟨hRo, hBad, vlE, hv⟩)
    have hS3 := ro3_stk_push hS2 (by rw [List.length_set, List.length_set]; omega) (Or.inl rfl)
    have hS4 := ro3_stk_push hS3 (by rw [List.length_set, List.length_set, List.length_set]; omega)
      (Or.inr ⟨hRo, hBad, bd, hb⟩)
    exact hJump (sp1 + 4) (depth + 1) vl
      ((((sW.set sp1.toNat tP).set (sp1.toNat + 1) vP).set (sp1.toNat + 2) 1#64).set (sp1.toNat +
        3) bP)
      vW m5 (by omega)
      (by simp only [List.length_set]) rfl
      (by rw [hN, show sp1.toNat + 4 = sp1.toNat + 1 + 1 + 1 + 1 by omega]; exact hS4)
      hVis (by fperm hm5)
  | mdata _ e0 =>
    rcases heL with ⟨_, eP, hct, _, he0⟩
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    dsimp only [ro3ExprTag]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
    refine wp_cmp_uge_vv_jnz (fun _ => hFail0) (fun hlt => ?_)
    have hspLt : sp1.toNat < exprCap.toNat := by simpa using hlt
    refine pg_store_stk1 hGet (roCell64_off (ro3_roArr1 harr)) (by omega) hs8W
      (by fperm hm') fun m2 hm2 => ?_
    have hN : (sp1 + 1).toNat = sp1.toNat + 1 := by have := exprCap.isLt; bv_omega
    exact hJump (sp1 + 1) depth vl _ vW m2 (by omega) List.length_set rfl
      (hN ▸ ro3_stk_push hStkPop (by omega) (Or.inr ⟨hRo, hBad, e0, he0⟩)) hVis (by fperm hm2)
  | proj sn _ st =>
    rcases heL with ⟨snP, _, stP, hct, hsn, _, hst⟩
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    dsimp only [ro3ExprTag]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
    rw [wp]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
    refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr) (by fperm hm') ?_
    apply wp_call_of_spec; apply hEnq
    refine ⟨H, mOk, mBad, vW, vl, array64 exprStk sW ⋆ F,
      by dsimp only [Arg.val]; exact hvL,
      by rw [hvL]; exact hv8, hVis, ⟨hRo, hBad, sn, hsn⟩, by fperm hm',
      fun r vW1 vl1 m2 hvL1 hr hVis1 hm2 => ?_⟩
    rcases hr with rfl | rfl
    · exact wp_cmp_eq_jnz (fun _ => hFail vl1 vW1 m2 hvL1 hVis1 (by fperm hm2))
        (fun h => absurd rfl h)
    · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_cmp_uge_vv_jnz (fun _ => hFail vl1 vW1 m2 hvL1 hVis1 (by fperm hm2)) (fun hlt => ?_)
      have hspLt : sp1.toNat < exprCap.toNat := by simpa using hlt
      have h24 : ePtr + 8#64 + 16#64 = ePtr + 24#64 := by bv_omega
      refine pg_store_stk1 (idx := 2#32) hGet
        (by change RoCell64 mOk (ePtr + 8#64 + 16#64) stP; rw [h24]; exact ro3_roArr2 harr)
        (by omega) hs8W (by fperm hm2) fun m3 hm3 => ?_
      have hN : (sp1 + 1).toNat = sp1.toNat + 1 := by have := exprCap.isLt; bv_omega
      exact hJump (sp1 + 1) depth vl1 _ vW1 m3 (by omega) List.length_set hvL1
        (hN ▸ ro3_stk_push hStkPop (by omega) (Or.inr ⟨hRo, hBad, st, hst⟩)) hVis1 (by fperm hm3)
  | _ => rcases hOnly81011 with h | h | h <;> simp [ro3ExprTag] at h

public section

/-- Real compiled C0 WP for `lk_ro_scan_expr_stk.body` under `lkRoScanExprStkSafeSpec`. -/
theorem lk_ro_scan_expr_stk_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSafeSpec) :
    ∀ xs m Q X, lkRoScanExprStkSafeSpec xs m Q X →
      Func.wp Γ lk_ro_scan_expr_stk.body xs m Q X := by
  dsimp [lk_ro_scan_expr_stk]
  rintro ⟨scPtr, dataMask, steps0, ⟨⟩⟩ m0 Q X
    ⟨H, mOk, mBad, exprStk, exprCap, exprSp0, visBuf, visCap, visLen0, maxSteps,
     pairsPtr, capPairs, wlMaxSteps, stkWs0, visWs0, wlWs0, R,
     hRo, hBad, hsL0, hs8, hvL0, hv8, hwL0, hw16, hst0Le, hStk0, hVis0, hm0, hQ⟩
  unfold Func.wp lk_ro_scan_expr_stk_body; dsimp only
  let Ffix : Mem 64 → Prop :=
    cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆ cell64 (scPtr + 24#64) visBuf ⋆
    cell64 (scPtr + 32#64) visCap ⋆ cell64 (scPtr + 48#64) maxSteps ⋆
    cell64 (scPtr + 56#64) pairsPtr ⋆ cell64 (scPtr + 64#64) capPairs ⋆
    cell64 (scPtr + 72#64) wlMaxSteps ⋆ R
  have h64a : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by bv_omega
  have h72a : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by bv_omega
  have hPack : ∀ spC vlC sW vW wW m',
      (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' →
      (Eq mOk ⋆ Eq mBad ⋆ proofGateScratchMem scPtr exprStk exprCap spC visBuf visCap vlC maxSteps
        pairsPtr capPairs wlMaxSteps sW vW wW ⋆ R) m' := fun spC vlC sW vW wW m' hx => by
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
    rw [h64a, h72a]; dsimp only [Ffix] at hx; framecalc using hx
  unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hm0; rw [h64a, h72a] at hm0
  have hFail0 : ∀ m1, (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
      cell64 (scPtr + 40#64) visLen0 ⋆ array64 exprStk stkWs0 ⋆ array64 visBuf visWs0 ⋆
      array64 pairsPtr wlWs0 ⋆ Ffix) m1 → Q (steps0, ()) m1 := fun m1 hm1 =>
    hQ steps0 1#64 visLen0 stkWs0 visWs0 wlWs0 m1 rfl rfl rfl (Nat.le_refl _) hst0Le hVis0
      (hPack 1#64 visLen0 stkWs0 visWs0 wlWs0 m1 hm1)
  sym =>
    fsteps_nogrp
    · tactic => rename_i m1 hm1; exact hFail0 m1 (by dsimp only [Ffix]; framecalc using hm1)
    · tactic => rename_i m1 hm1 _hc1; exact hFail0 m1 (by dsimp only [Ffix]; framecalc using hm1)
    · ftactic =>
        rename_i m1 hm1 _hc1
        have hcapPos : 0 < capPairs.toNat := by
          have hnz : capPairs ≠ 0#64 := by assumption
          have : capPairs.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h); omega
        have hm1' : (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
            cell64 (scPtr + 40#64) visLen0 ⋆ array64 exprStk stkWs0 ⋆ array64 visBuf visWs0 ⋆
            array64 pairsPtr wlWs0 ⋆ Ffix) m1 := by dsimp only [Ffix]; framecalc using hm1
        let Inv : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (steps, sp, depth, ()) m' =>
          sp.toNat ≤ exprCap.toNat ∧ steps0.toNat ≤ steps.toNat ∧ steps.toNat ≤ maxSteps.toNat ∧
          ∃ (vl : BitVec 64) (sW vW wW : List (BitVec 64)),
            sW.length = stkWs0.length ∧ vW.length = visWs0.length ∧ wW.length = wlWs0.length ∧
            PlugStkOk H mOk mBad sW sp.toNat ∧ PlugVisOk H mOk mBad vW vl.toNat ∧
            (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl ⋆
              array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m'
        refine wp_loop_inv Inv (fun (steps, _, _, ()) _ => maxSteps.toNat - steps.toNat)
          (fun J hJ => hJ (steps0, exprSp0, 0#64, ()) m1
            ⟨by have := hStk0.1; omega, Nat.le_refl _, hst0Le, visLen0, stkWs0, visWs0, wlWs0,
             rfl, rfl, rfl, hStk0, hVis0, hm1'⟩)
          (fun J (steps, sp, depth, ()) m' hInv ih => ?_)
        rcases hInv with ⟨hspLe, hstGe0, hstLe, vl, sW, vW, wW, hsL, hvL, hwL, hStk, hVis, hm'⟩
        by_cases hsp0 : sp.toNat = 0
        · have hgtSp : (0#64 : BitVec 64).ult sp = false := by unfold BitVec.ult; simp [hsp0]
          have hm'Sp : (cell64 (scPtr + 16#64) 1#64 ⋆ (Eq mOk ⋆ Eq mBad ⋆
              cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆ array64 visBuf vW ⋆
              array64 pairsPtr wW ⋆ Ffix)) m' := by fperm hm'
          sym =>
            fsteps
            tactic =>
              rename_i hm2
              exact hQ steps 0#64 vl sW vW wW _ hsL hvL hwL hstGe0 hstLe hVis
                (hPack 0#64 vl sW vW wW _ (by fperm hm2))
        have hgtSp : (0#64 : BitVec 64).ult sp = true := by unfold BitVec.ult; simp; omega
        by_cases hstGe : maxSteps.toNat ≤ steps.toNat
        · have hultSt : steps.ult maxSteps = false := by unfold BitVec.ult; simp [hstGe]
          sym =>
            fsteps
            tactic =>
              exact hQ steps 1#64 vl sW vW wW m' hsL hvL hwL hstGe0 hstLe hVis
                (hPack 1#64 vl sW vW wW m' hm')
        have hultSt : steps.ult maxSteps = true := by unfold BitVec.ult; simp; omega
        have hstNext : (steps + 1#64).toNat = steps.toNat + 1 := by have := maxSteps.isLt; bv_omega
        let sp1 := sp - 1#64
        have hsp1Nat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
        have hsp1W : sp1.toNat < sW.length := by have := hStk.1; omega
        have hStkPop : PlugStkOk H mOk mBad sW sp1.toNat :=
          ⟨by omega, fun k hk hkw => hStk.2 k (by omega) hkw⟩
        have hFailGen : ∀ (stepsF vl' : BitVec 64) (vW' wW' : List (BitVec 64)) (m2 : Mem 64),
            steps0.toNat ≤ stepsF.toNat → stepsF.toNat ≤ maxSteps.toNat →
            vW'.length = vW.length → wW'.length = wW.length →
            PlugVisOk H mOk mBad vW' vl'.toNat →
            (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl' ⋆
              array64 exprStk sW ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW' ⋆ Ffix) m2 →
            Q (stepsF, ()) m2 := fun stepsF vl' vW' wW' m2 hgeF hleF hvL' hwL' hVis' hm2 =>
          hQ stepsF 1#64 vl' sW vW' wW' m2 hsL (hvL'.trans hvL) (hwL'.trans hwL) hgeF hleF hVis'
            (hPack 1#64 vl' sW vW' wW' m2 hm2)
        have hFailHere : Q (steps + 1#64, ()) m' :=
          hFailGen (steps + 1#64) vl vW wW m' (by omega) (by omega) rfl rfl hVis hm'
        have hm'Stk : (array64 exprStk sW ⋆ (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
            cell64 (scPtr + 40#64) vl ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
          fperm hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            refine Accel.Hook.ProofGateCoreProofs.wp_load_array64 (idx := sp1) (by omega)
              (by omega) hm'Stk ?_
          ftactic =>
            rcases hStk.2 sp1.toNat (by omega) hsp1W with hPop1 | ⟨_, _, eVal, heL⟩
            · rw [hPop1]
              refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
              by_cases hd0 : depth = 0#64
              · subst hd0; exact wp_cmp_eq_jnz (fun _ => hFailHere) (fun h => absurd rfl h)
              · refine wp_cmp_eq_jnz (fun h => absurd h hd0) (fun _ => ?_)
                exact ih (steps + 1#64, sp1, depth - 1#64, ()) m' (by dsimp only; omega)
                  ⟨by omega, by omega, by omega, vl, sW, vW, wW, hsL, hvL, hwL, hStkPop, hVis, hm'⟩
            · have heHdr := ro3_liveExpr_hdr hRo heL
              have ⟨hdrE, heNe, heEv, heTag, _, hcEH, _⟩ := heHdr
              have htagLe11 : (ro3ExprTag eVal).toNat ≤ 11 := by
                cases eVal <;> dsimp only [ro3ExprTag] <;> decide
              have heNe1 : sW[sp1.toNat]'hsp1W ≠ 1#64 := fun h1 => by rw [h1] at heEv; cases heEv
              have hm'Ok : (Eq mOk ⋆ (Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                  cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆ array64 visBuf vW ⋆
                  array64 pairsPtr wW ⋆ Ffix)) m' := by fperm hm'
              refine wp_cmp_eq_jnz (fun h => absurd h heNe1) (fun _ => ?_)
              sym =>
                ftactic =>
                  apply wp_call_ro_is_ptr hIsPtr
                  simp only [Arg.val, bne_iff_ne.mpr heNe, heEv, beq_self_eq_true, Bool.and_self,
                    ↓reduceIte]
                fsteps_nogrp
                ftactic => refine wp_call_ro_obj_tag_ptr hTag heNe heEv hcEH hm'Ok ?_; rw [heTag]
                ftactic =>
                  have h11 : (11 : BitVec 32).toNat = 11 := rfl
                  refine wp_cmp_ugt_jnz (fun hgt => by dsimp only at hgt; omega) (fun _ => ?_)
                  refine wp_call_ro_expr_data hEData heHdr hm'Ok ?_
                  refine wp_and_ne0_jnz (fun _ => hFailHere) (fun _ => ?_)
                  have hStepLeaf : ∀ (st' vl' : BitVec 64) (vW' wW' : List (BitVec 64)) (m2 : Mem
                    64),
                      steps.toNat < st'.toNat → st'.toNat ≤ maxSteps.toNat →
                      vW'.length = vW.length → wW'.length = wW.length →
                      PlugVisOk H mOk mBad vW' vl'.toNat →
                      (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl' ⋆
                        array64 exprStk sW ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW' ⋆ Ffix) m2 →
                      J (st', sp1, depth, ()) m2 :=
                    fun st' vl' vW' wW' m2 hstInc' hstLe' hvL' hwL' hVis' hm2 =>
                      ih (st', sp1, depth, ()) m2 (by dsimp only; omega)
                        ⟨by omega, by omega, hstLe', vl', sW, vW', wW', hsL,
                         hvL'.trans hvL, hwL'.trans hwL, hStkPop, hVis', hm2⟩
                  have hStepPush : ∀ (spN depthN : BitVec 64) (sW' vW' : List (BitVec 64))
                      (vl' : BitVec 64) (m2 : Mem 64),
                      spN.toNat ≤ exprCap.toNat → sW'.length = sW.length → vW'.length = vW.length →
                      PlugStkOk H mOk mBad sW' spN.toNat → PlugVisOk H mOk mBad vW' vl'.toNat →
                      (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl' ⋆
                        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW ⋆ Ffix) m2 →
                      J (steps + 1#64, spN, depthN, ()) m2 :=
                    fun spN depthN sW' vW' vl' m2 hspN' hsW' hvW' hStk' hVis' hm2 =>
                      ih (steps + 1#64, spN, depthN, ()) m2 (by dsimp only; omega)
                        ⟨hspN', by omega, by omega, vl', sW', vW', wW, hsW'.trans hsL,
                         hvW'.trans hvL, hwL, hStk', hVis', hm2⟩
                  by_cases h34 : ro3ExprTag eVal = 3#32 ∨ ro3ExprTag eVal = 4#32
                  · refine wp_cmp_eq_jnz (fun h => by rcases h34 with h3 | h4 <;> simp_all)
                      (fun _ => wp_cmp_eq_jnz (fun h => by rcases h34 with h3 | h4 <;> simp_all)
                      (fun _ => wp_cmp_eq_jnz (fun h => by rcases h34 with h3 | h4 <;> simp_all)
                      (fun _ => wp_cmp_eq_jnz (fun h => by rcases h34 with h3 | h4 <;> simp_all)
                      (fun _ => ?_))))
                    refine wp_join_group (fun () mJ => mJ = m')
                      (fun _ () mJ hmJ => by
                        subst mJ
                        refine wp_join_group
                          (fun (stL, lspL, ()) mL =>
                            steps.toNat < stL.toNat ∧ stL.toNat ≤ maxSteps.toNat ∧
                            lspL.toNat ≤ capPairs.toNat ∧
                            ∃ vlL vW1 wW1, vW1.length = vW.length ∧ wW1.length = wW.length ∧
                              PlugVisOk H mOk mBad vW1 vlL.toNat ∧
                                PlugLvlStkOk H mOk wW1 lspL.toNat ∧
                              (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                cell64 (scPtr + 40#64) vlL ⋆ array64 exprStk sW ⋆
                                array64 visBuf vW1 ⋆ array64 pairsPtr wW1 ⋆ Ffix) mL)
                          (fun _ (stepsL, lsp0, ()) mL
                            ⟨hstLgt, hstLle, hlsp0Le, vlL, vW1, wW1, hv1L, hw1L, hVis1, hLvl0,
                              hmL⟩ => by
                            let InvL : Tup Val [i64, i64] → Mem 64 → Prop :=
                              fun (stC, lspC, ()) mC =>
                                lspC.toNat ≤ capPairs.toNat ∧ steps.toNat < stC.toNat ∧
                                stC.toNat ≤ maxSteps.toNat ∧
                                ∃ wWC, wWC.length = wW.length ∧ PlugLvlStkOk H mOk wWC lspC.toNat ∧
                                  (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                    cell64 (scPtr + 40#64) vlL ⋆ array64 exprStk sW ⋆
                                    array64 visBuf vW1 ⋆ array64 pairsPtr wWC ⋆ Ffix) mC
                            refine wp_loop_inv InvL
                              (fun (stC, _, ()) _ => maxSteps.toNat - stC.toNat)
                              (fun Jl hJl => hJl (stepsL, lsp0, ()) mL
                                ⟨hlsp0Le, hstLgt, hstLle, wW1, hw1L, hLvl0, hmL⟩)
                              (fun Jl (stC, lspC, ()) mC hInvL ihL => ?_)
                            rcases hInvL with ⟨hlspLe, hstCgt, hstCle, wWC, hwCL, hLvlC, hmC⟩
                            by_cases hlsp0 : lspC.toNat = 0
                            · refine wp_cmp_ugt_jnz (fun h => by dsimp only at h; omega) (fun _ =>
                                hStepLeaf stC vlL vW1 wWC mC hstCgt hstCle hv1L hwCL hVis1 hmC)
                            refine wp_cmp_ugt_jnz (fun _ => ?_) (fun h => by
                              dsimp only at h; have : (0 : BitVec 64).toNat = 0 := rfl; omega)
                            refine wp_cmp_uge_vv_jnz
                              (fun _ => hFailGen stC vlL vW1 wWC mC (by omega) hstCle hv1L hwCL
                                hVis1 hmC)
                              (fun hstClt => ?_)
                            dsimp only at hstClt
                            have hstCNext : (stC + 1#64).toNat = stC.toNat + 1 := by
                              have := maxSteps.isLt; bv_omega
                            let lsp1 := lspC - 1#64
                            have hlsp1Nat : lsp1.toNat = lspC.toNat - 1 := by
                              dsimp only [lsp1]; bv_omega
                            have hlsp1W : lsp1.toNat < wWC.length := by have := hLvlC.1; omega
                            have hLvlPop : PlugLvlStkOk H mOk wWC lsp1.toNat :=
                              ⟨by omega, fun k hk hkw => hLvlC.2 k (by omega) hkw⟩
                            have hmCStk : (array64 pairsPtr wWC ⋆ (Eq mOk ⋆ Eq mBad ⋆
                                cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vlL ⋆
                                array64 exprStk sW ⋆ array64 visBuf vW1 ⋆ Ffix)) mC := by fperm hmC
                            have h16w : wWC.length * 8 < 2 ^ 64 := by rw [hwCL, hwL, hwL0]; omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine Accel.Hook.ProofGateCoreProofs.wp_load_array64 (idx := lsp1)
                                  (by omega) h16w hmCStk ?_
                              ftactic =>
                                refine ro3_scan_lvl_step_wp hIsPtr hTag hGet hLvlPop hlsp1W
                                  (hLvlC.2 lsp1.toNat (by omega) hlsp1W)
                                  (hwCL.trans (hwL.trans hwL0)) hw16 (by omega) (by fperm hmC)
                                  (hFailGen (stC + 1#64) vlL vW1 wWC mC (by omega) (by omega) hv1L
                                    hwCL hVis1 hmC)
                                  (fun lspN wW' m2 hlspN hwW' hLvl' hm2 =>
                                    ihL (stC + 1#64, lspN, ()) m2 (by dsimp only; omega)
                                      ⟨hlspN, by omega, by omega, wW', hwW'.trans hwCL, hLvl',
                                       by fperm hm2⟩))
                          (fun _ hJlvl => by
                            cases eVal with
                            | sort u =>
                              rcases heL with ⟨uP, hct, hu, _⟩
                              obtain ⟨_, _, _, _, _, _, harr, _, _⟩ :=
                                lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
                              dsimp only [ro3ExprTag]
                              refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
                              refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr) hm'Ok
                                ?_
                              have ⟨hokS, hmU⟩ := store_array64 (i :=
                                0) uP (by rw [hwL, hwL0]; omega)
                                (by fperm hm' : (array64 pairsPtr wW ⋆
                                  (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                   cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
                                   array64 visBuf vW ⋆ Ffix)) m')
                              have ha0 : pairsPtr + BitVec.ofNat 64 (8 * 0) = pairsPtr := by
                                bv_omega
                              rw [ha0] at hokS hmU
                              have ha0' : lift2 (fun {n} x1 x2 => x1 + x2) (fun x1 x2 => x1 ^^ x2)
                                  (Ty.bits 64) pairsPtr
                                  (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2)
                                    (Ty.bits 64) 0 8) = pairsPtr := by
                                change pairsPtr + 0#64 * 8#64 = pairsPtr; bv_omega
                              refine ⟨by dsimp only [Arg.val]; rw [ha0']; exact hokS, ?_⟩
                              have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
                              exact hJlvl (steps + 1#64, 1#64, ()) _
                                ⟨by omega, by omega, by omega, vl, vW, wW.set 0 uP, rfl,
                                 List.length_set, hVis,
                                 ⟨by rw [List.length_set, hwL, hwL0]; omega, fun k hk hkw => by
                                   have hk0 : k = 0 := by omega
                                   subst hk0; rw [List.getElem_set_self]; exact ⟨hRo, u, hu⟩⟩,
                                 by dsimp only [Arg.val]; rw [ha0']; fperm hmU⟩
                            | const nm us =>
                              rcases heL with ⟨nmP, usP, hct, hnm, hus, _⟩
                              obtain ⟨_, _, _, _, _, _, harr, _, _⟩ :=
                                lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
                              dsimp only [ro3ExprTag]
                              refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                              refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr) hm'Ok
                                ?_
                              apply wp_call_of_spec; apply hEnq
                              refine ⟨H, mOk, mBad, vW, vl, cell64 (scPtr + 16#64) 1#64 ⋆
                                array64 exprStk sW ⋆ array64 pairsPtr wW ⋆ Ffix,
                                by dsimp only [Arg.val]; rw [hvL, hvL0],
                                by rw [hvL, hvL0]; exact hv8,
                                hVis, ⟨hRo, hBad, nm, hnm⟩, by fperm hm',
                                fun r vW1 vl1 m2 hvL1 hr hVis1 hm2 => ?_⟩
                              rcases hr with rfl | rfl
                              · exact wp_cmp_eq_jnz
                                  (fun _ => hFailGen (steps + 1#64) vl1 vW1 wW m2 (by omega)
                                    (by omega) hvL1 rfl hVis1 (by fperm hm2))
                                  (fun h => absurd rfl h)
                              · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                                refine wp_call_ro_ctor_get hGet (roCell64_off (ro3_roArr1 harr))
                                  (by fperm hm2) ?_
                                let InvU : Tup Val [i64, i64, i64] → Mem 64 → Prop :=
                                  fun (stU, lspU, usC, ()) mU =>
                                    lspU.toNat ≤ capPairs.toNat ∧ steps.toNat < stU.toNat ∧
                                    stU.toNat ≤ maxSteps.toNat ∧
                                    ∃ wWU, wWU.length = wW.length ∧
                                      PlugLvlStkOk H mOk wWU lspU.toNat ∧
                                      PlugRoLevelList H mOk usC ∧
                                      (Eq mOk ⋆ Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                        cell64 (scPtr + 40#64) vl1 ⋆ array64 exprStk sW ⋆
                                        array64 visBuf vW1 ⋆ array64 pairsPtr wWU ⋆ Ffix) mU
                                refine wp_loop_inv InvU
                                  (fun (stU, _, _, ()) _ => maxSteps.toNat - stU.toNat)
                                  (fun Ju hJu =>
                                    have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
                                    hJu (steps + 1#64, 0#64, usP, ()) m2
                                      ⟨Nat.zero_le _, by omega, by omega, wW, rfl,
                                       ⟨Nat.zero_le _, fun _ hk => absurd hk (by omega)⟩,
                                       ⟨hRo, us, hus⟩, by fperm hm2⟩)
                                  (fun Ju (stU, lspU, usC, ()) mU hInvU ihU => ?_)
                                rcases hInvU with
                                  ⟨hlspULe, hstUgt, hstUle, wWU, hwUL, hLvlU, husC, hmU⟩
                                have hwUL0 : wWU.length = 2 * capPairs.toNat :=
                                  hwUL.trans (hwL.trans hwL0)
                                rcases ro3_plugRoLevelList_cases husC with rfl |
                                    ⟨hdrU, hdP, tlP, hneU, hevU, htgU, hcHU, hc0U, hc1U, hhdU, htlU⟩
                                · exact wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ =>
                                    hJlvl (stU, lspU, ()) mU ⟨hstUgt, hstUle, hlspULe, vl1, vW1,
                                      wWU, hvL1, hwUL, hVis1, hLvlU, hmU⟩)
                                · have hne1U : usC ≠ 1#64 := fun h => by rw [h] at hevU; cases hevU
                                  refine wp_cmp_ne_jnz (fun _ => ?_) (fun h => absurd h hne1U)
                                  refine wp_cmp_uge_vv_jnz
                                    (fun _ => hFailGen stU vl1 vW1 wWU mU (by omega) hstUle hvL1
                                      hwUL hVis1 hmU) (fun hstUlt => ?_)
                                  dsimp only at hstUlt
                                  have hstUN : (stU + 1#64).toNat = stU.toNat + 1 := by
                                    have := maxSteps.isLt; bv_omega
                                  have hmUOk : (Eq mOk ⋆ (Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                      cell64 (scPtr + 40#64) vl1 ⋆ array64 exprStk sW ⋆
                                      array64 visBuf vW1 ⋆ array64 pairsPtr wWU ⋆ Ffix)) mU := by
                                    fperm hmU
                                  apply wp_call_ro_is_ptr hIsPtr
                                  simp only [Arg.val, bne_iff_ne.mpr hneU, hevU, beq_self_eq_true,
                                    Bool.and_self, ↓reduceIte]
                                  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                                  refine wp_call_ro_obj_tag_ptr hTag hneU hevU hcHU hmUOk ?_
                                  rw [htgU]
                                  refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
                                  refine wp_cmp_uge_vv_jnz
                                    (fun _ => hFailGen (stU + 1#64) vl1 vW1 wWU mU (by omega)
                                      (by omega) hvL1 hwUL hVis1 hmU) (fun hlspUlt => ?_)
                                  have hlspUN : lspU.toNat < capPairs.toNat := by
                                    simpa using hlspUlt
                                  have hwu8 : wWU.length * 8 < 2 ^ 64 := by omega
                                  refine pg_store_stk1 hGet (by simpa using hc0U) (by omega) hwu8
                                    (by fperm hmU) fun mU1 hmU1 => ?_
                                  refine wp_call_ro_ctor_get hGet (roCell64_off hc1U)
                                    (by fperm hmU1) ?_
                                  have hlN : (lspU + 1).toNat = lspU.toNat + 1 := by
                                    have := capPairs.isLt; bv_omega
                                  exact ihU (stU + 1#64, lspU + 1, tlP, ()) mU1
                                    (by dsimp only; omega)
                                    ⟨by omega, by omega, by omega, wWU.set lspU.toNat hdP,
                                     (List.length_set).trans hwUL,
                                     hlN ▸ ro3_lvl_set hLvlU (by omega) hhdU, htlU, by fperm hmU1⟩
                            | _ => rcases h34 with h | h <;> simp [ro3ExprTag] at h))
                      (fun _ hJor => by
                        rcases h34 with h3 | h4
                        · rw [h3]
                          exact wp_cmp_eq_jnz (fun _ => hJor () m' rfl) (fun h => absurd rfl h)
                        · rw [h4]; exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                            wp_cmp_eq_jnz (fun _ => hJor () m' rfl) (fun h => absurd rfl h)))
                  by_cases h0 : ro3ExprTag eVal = 0#32
                  · rw [h0]; refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
                    cases eVal with
                    | bvar _ =>
                      rcases heL with ⟨ip, hct, _⟩
                      obtain ⟨_, _, _, _, _, _, harr, _, _⟩ :=
                        lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
                      refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr) hm'Ok ?_
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hFailHere
                        · tactic => exact hFailHere
                        · tactic =>
                            exact hStepLeaf (steps + 1#64) vl vW wW m' (by omega) (by omega)
                              rfl rfl hVis hm'
                    | _ => simp [ro3ExprTag] at h0
                  by_cases h9 : ro3ExprTag eVal = 9#32
                  · rw [h9]
                    exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                      wp_cmp_eq_jnz (fun _ => hStepLeaf (steps + 1#64) vl vW wW m' (by omega)
                        (by omega) rfl rfl hVis hm') (fun h => absurd rfl h))
                  by_cases h1 : ro3ExprTag eVal = 1#32
                  · rw [h1]
                    exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                      wp_cmp_eq_jnz (fun _ => hFailHere) (fun h => absurd rfl h)))
                  by_cases h2 : ro3ExprTag eVal = 2#32
                  · rw [h2]
                    exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                      wp_cmp_eq_jnz (fun _ => hFailHere) (fun h => absurd rfl h))))
                  have hNL6 : ro3ExprTag eVal ≠ 0#32 ∧ ro3ExprTag eVal ≠ 1#32 ∧
                      ro3ExprTag eVal ≠ 2#32 ∧ ro3ExprTag eVal ≠ 3#32 ∧
                      ro3ExprTag eVal ≠ 4#32 ∧ ro3ExprTag eVal ≠ 9#32 :=
                    ⟨h0, h1, h2, fun h => h34 (.inl h), fun h => h34 (.inr h), h9⟩
                  have hsL0' : sW.length = exprCap.toNat := hsL.trans hsL0
                  have hs8W : sW.length * 8 < 2 ^ 64 := by rw [hsL0']; exact hs8
                  refine wp_cmp_eq_jnz (fun h => absurd h h0) (fun _ =>
                    wp_cmp_eq_jnz (fun h => absurd h h9) (fun _ =>
                    wp_cmp_eq_jnz (fun h => absurd h h1) (fun _ =>
                    wp_cmp_eq_jnz (fun h => absurd h h2) (fun _ =>
                    wp_join_group (fun () _ => False) (fun _ () _ hf => False.elim hf)
                      (fun _ _ => wp_cmp_eq_jnz (fun h => absurd h hNL6.2.2.2.1) (fun _ =>
                        wp_cmp_eq_jnz (fun h => absurd h hNL6.2.2.2.2.1) (fun _ =>
                          ro3_scan_nonleaf_head_wp
                            (F := Eq mBad ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                              cell64 (scPtr + 40#64) vl ⋆ array64 visBuf vW ⋆
                              array64 pairsPtr wW ⋆ Ffix)
                            hGet hRo hBad hStkPop heL hsL0' hs8
                            (by have := hStk.1; bv_omega)
                            hNL6 (by fperm hm') hFailHere
                            (fun spN depthN sW' mN h1 h2 h3 hmN =>
                              hStepPush spN depthN sW' vW vl mN h1 h2 rfl h3 hVis (by fperm hmN))
                            fun h5 h6 h7 =>
                              ro3_scan_nonleaf_tail_wp
                                (F := cell64 (scPtr + 16#64) 1#64 ⋆ array64 pairsPtr wW ⋆ Ffix)
                                hGet hEnq hRo hBad hStkPop hVis heL hsL0' hs8
                                (hvL.trans hvL0) hv8
                                (by have := hStk.1; bv_omega)
                                (by cases eVal <;> simp [ro3ExprTag] at h0 h1 h2 h9 h5 h6 h7 hNL6 ⊢)
                                (by fperm hm')
                                (fun vl' vW' m2 hvL' hVis' hm2 =>
                                  hFailGen (steps + 1#64) vl' vW' wW m2 (by omega) (by omega)
                                    hvL' rfl hVis' (by fperm hm2))
                                (fun spN depthN vl' sW' vW' mN h1 h2 h3 h4 h5 hmN =>
                                  hStepPush spN depthN sW' vW' vl' mN h1 h2 h3 h4 h5 (by fperm hmN))
                                )))))))


/-! ## 4. Safe-Miss `lk_ro_fill_wp_base` & `lk_ro_recognize_wp_trigger` (MR 128, No Depth!) -/

/-- Safe-miss MR 128 spec for `lk_ro_fill_wp_base` over `LiveExprIn H` + `HeapReach H S`. -/
@[expose] def lkRoFillWpBaseSafeSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (aProg, aInBuf, aScr, aProof, outPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (S : BitVec 64 → Prop) (mObjOk mObjBad : Mem 64)
      (eProg eInBuf eScr eProof : LkExpr) (tK tP : BitVec 32)
      (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LiveExprIn H aProg eProg ∧ HeapReach H S aProg ∧
      LiveExprIn H aInBuf eInBuf ∧ HeapReach H S aInBuf ∧
      LiveExprIn H aScr eScr ∧ HeapReach H S aScr ∧
      LiveExprIn H aProof eProof ∧ HeapReach H S aProof ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ triggerMem outPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (tPr' tIn' tSc' tPf' : BitVec 64) (m' : Mem 64),
        (rc = 0#32 →
          (∃ nP, LiveNatIn H tPr' nP ∧ HeapReach H S tPr') ∧
          (∃ nI, LiveNatIn H tIn' nI ∧ HeapReach H S tIn') ∧
          tSc'.toNat ≤ maxArenaLen ∧ tPf' = aProof ∧ lkDataIsGround eProof.data = true) →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ triggerMem outPtr tK tP tPr' tIn' tSc' tFu tPf' ⋆ R) m' →
        Q (rc, ()) m'

/-- `XFree` proof for `lkRoFillWpBaseSafeSpec`. -/
theorem lkRoFillWpBaseSafeSpec_xfree : lkRoFillWpBaseSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoFillWpBaseSafeSpec`. -/
theorem lkRoFillWpBaseSafeSpec_mono : SpecMono lkRoFillWpBaseSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, S, mOk, mBad, eP, eI, eS, ePf, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
      hRo, hBad, h1, h2, h3, h4, h5, h6, h7, h8, hm, hQ⟩ hi =>
    ⟨H, S, mOk, mBad, eP, eI, eS, ePf, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hRo, hBad, h1, h2, h3, h4, h5, h6, h7, h8, hm,
     fun rc a b c d m' hok hm' => hi _ _ (hQ rc a b c d m' hok hm')⟩

end

private theorem ro3_wp_extractNatLit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {mOk mBad m : Mem 64} {F : Mem 64 → Prop}
    {a outPtr : Arg Val i64} {e : LkExpr} {old : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (h : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (he : LiveExprIn H a.val e)
    (hRe : HeapReach H S a.val)
    (hm : (Eq mOk ⋆ Eq mBad ⋆ cell64 outPtr.val old ⋆ F) m)
    (hkNat : ∀ (n : Nat) (natP : BitVec 64), LiveNatIn H natP n → HeapReach H S natP →
      ∀ m', (Eq mOk ⋆ Eq mBad ⋆ cell64 outPtr.val natP ⋆ F) m' → wp Γ Q X (k (1#32, ())) m')
    (hkFail : wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_extract_nat_lit" (as := [i64, i64]) (bs :=
      [i32]) (a, outPtr, ()) k) m := by
  have hmOk : (Eq mOk ⋆ cell64 outPtr.val old ⋆ (Eq mBad ⋆ F)) m := by fperm hm
  cases e with
  | lit lv =>
    rcases he with ⟨litP, hctE, hlit⟩
    obtain ⟨eHdr, ene, eev, etag, _, hceH, harrE, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctE)
    have hRlit : HeapReach H S litP := TwoZoneReach.step hRe (Or.inl ⟨9, [litP], _, hctE, by simp⟩)
    cases lv with
    | natVal n =>
      rcases hlit with ⟨natP, hctL, hnat⟩
      obtain ⟨lHdr, lne, lev, ltag, _, hclH, harrL, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctL)
      have hRnat : HeapReach H S natP :=
        TwoZoneReach.step hRlit (Or.inl ⟨0, [natP], _, hctL, by simp⟩)
      apply wp_call_of_spec; apply h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨mOk, eHdr, litP, lHdr, natP, old, Eq mBad ⋆ F, ene, eev, lne, lev,
          hceH, ro3_roArr0 harrE, hclH, ro3_roArr0 harrL, etag, ltag, hmOk,
          fun m' hm' => hkNat n natP hnat hRnat m' (by fperm hm')⟩))))))
    | strVal _ =>
      rcases hlit with ⟨_, hctL, _⟩
      obtain ⟨lHdr, lne, lev, ltag, _, hclH, _, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctL)
      apply wp_call_of_spec; apply h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨mOk, eHdr, litP, lHdr, cell64 outPtr.val old ⋆ Eq mBad ⋆ F, ene, eev, lne, lev,
          hceH, ro3_roArr0 harrE, hclH, etag, by rw [ltag]; decide, by fperm hmOk, hkFail⟩))))))
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    obtain ⟨hdr, hne, hev, htag, _, hcH, _⟩ := ro3_liveExpr_hdr hRo he
    obtain ⟨R', hR'⟩ := roCell64_lift hcH (by fperm hm : (Eq mOk ⋆ _) m)
    apply wp_call_of_spec; apply h
    exact .inr (.inl ⟨hdr, R', hne, hev, hR', by rw [htag]; dsimp only [ro3ExprTag]; decide,
      hkFail⟩)

private theorem ro3_wp_natToU64Safe {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {H : LkHeapMap} {mOk mBad m : Mem 64} {F : Mem 64 → Prop}
    {a outPtr : Arg Val i64} {n : Nat} {old : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (h : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (hn : LiveNatIn H a.val n) (hm : (Eq mOk ⋆ Eq mBad ⋆ cell64 outPtr.val old ⋆ F) m)
    (hkOk : n < 2 ^ 64 → ∀ m', (Eq mOk ⋆ Eq mBad ⋆ cell64 outPtr.val (BitVec.ofNat 64 n) ⋆ F) m' →
      wp Γ Q X (k (1#32, ())) m')
    (hkFail : wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_nat_to_u64" (as := [i64, i64]) (bs := [i32]) (a, outPtr, ()) k) m := by
  apply wp_call_of_spec; apply h
  rcases plug_liveNat_roOrBadMpz hRo hBad hn with hRoN |
      ⟨hdrB, mpAB, mpSB, mpDB, Rbad, hneB, hevB, htgB, hsltB, hmBad⟩
  · exact Or.inl (.inr (.inr ⟨mOk, n, old, Eq mBad ⋆ F, hRoN, by fperm hm,
      fun hlt m' hm' => hkOk hlt m' (by fperm hm'), fun _ => hkFail⟩))
  · have hmB : (Eq mBad ⋆ (Eq mOk ⋆ cell64 outPtr.val old ⋆ F)) m := by fperm hm
    have hmBad' : (lkMpzCell a.val hdrB mpAB mpSB mpDB ⋆
        (Rbad ⋆ (Eq mOk ⋆ cell64 outPtr.val old ⋆ F))) m := by
      have h1 := sep_mono (P := Eq mBad) (fun _ hx => hx ▸ hmBad) hmB; fperm h1
    exact Or.inr ⟨hdrB, mpAB, mpSB, mpDB, _, hneB, hevB, hmBad', htgB, hsltB, hkFail⟩

private theorem ro3_wp_exprIsGround {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {H : LkHeapMap} {mOk m : Mem 64} {F : Mem 64 → Prop} {a : Arg Val i64} {e : LkExpr}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (h : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (he : LiveExprIn H a.val e)
    (hm : (Eq mOk ⋆ F) m)
    (hk : wp Γ Q X (k (if exprDataIsGround e.data then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_expr_is_ground" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  obtain ⟨hdr, hne, hev, htg, hnum, hcH, hcD⟩ := ro3_liveExpr_hdr hRo he
  have hnoLe : (hdrNumObjs hdr).toNat ≤ 4 := by
    rw [hnum]; cases e <;> dsimp only [ro3ExprNumObjs] <;> decide
  have hsh : ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)).toNat =
    (hdrNumObjs hdr).toNat * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hoff : (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat =
      8 + (hdrNumObjs hdr).toNat * 8 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, hsh,
      Nat.mod_eq_of_lt (by omega)]
  have hcD' : RoCell64 mOk (a.val + (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))))
      e.data := by rw [← BitVec.add_assoc, hnum]; exact hcD
  obtain ⟨R0, hm0⟩ := roCell64_disjoint_pair hcH hcD' (by omega) (by omega)
  have hmLift := sep_mono (P := Eq mOk) (fun _ hx => hx ▸ hm0) hm
  rw [← BitVec.add_assoc] at hmLift
  have htgOk : (11#32 : BitVec 32).ult (hdrTag hdr) = false := by
    rw [htg]; cases e <;> dsimp only [ro3ExprTag] <;> decide
  apply wp_call_of_spec; apply h
  exact .inr (.inr ⟨hdr, e.data, R0 ⋆ F, hne, hev, by fperm hmLift, htgOk, hk⟩)

public section

/-- Real compiled C0 WP for `lk_ro_fill_wp_base.body` under `lkRoFillWpBaseSafeSpec`. -/
theorem lk_ro_fill_wp_base_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec) :
    ∀ xs m Q X, lkRoFillWpBaseSafeSpec xs m Q X → Func.wp Γ lk_ro_fill_wp_base.body xs m Q X := by
  dsimp [lk_ro_fill_wp_base]
  rintro ⟨aProg, aInBuf, aScr, aProof, outPtr, ⟨⟩⟩ m Q X
    ⟨H, S, mOk, mBad, eProg, eInBuf, eScr, eProof, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hRo, hBad, hProg, hRProg, hIn, hRIn, hScr, hRScr, hProof, hRProof, hm, hQ⟩
  unfold Func.wp lk_ro_fill_wp_base_body; dsimp only
  have hFail : ∀ rc tPr' tIn' tSc' tPf' m', rc ≠ 0#32 →
      (Eq mOk ⋆ Eq mBad ⋆ triggerMem outPtr tK tP tPr' tIn' tSc' tFu tPf' ⋆ R) m' → Q (rc, ()) m' :=
    fun rc tPr' tIn' tSc' tPf' m' hne hm' => hQ rc tPr' tIn' tSc' tPf' m' (fun h =>
      absurd h hne) hm'
  unfold triggerMem at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ro3_wp_extractNatLit hExtNat hRo hProg hRProg
        (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
          cell64 (outPtr + 16#64) tIn ⋆ cell64 (outPtr + 24#64) tSc ⋆
          cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
        (by dsimp only [Arg.val]; rw [show (8 : BitVec 64) = 8#64 from rfl]; fperm hm) ?_ ?_
      · intro nP progP hProgN hRP m1 hm1
        dsimp only [Arg.val] at hm1; rw [show (8 : BitVec 64) = 8#64 from rfl] at hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ro3_wp_extractNatLit hExtNat hRo hIn hRIn
              (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                cell64 (outPtr + 8#64) progP ⋆ cell64 (outPtr + 24#64) tSc ⋆
                cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
              (by dsimp only [Arg.val]; rw [show (16 : BitVec 64) =
                16#64 from rfl]; fperm hm1) ?_ ?_
            · intro nI inP hInN hRI m2 hm2
              dsimp only [Arg.val] at hm2; rw [show (16 : BitVec 64) = 16#64 from rfl] at hm2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ro3_wp_extractNatLit hExtNat hRo hScr hRScr
                    (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                      cell64 (outPtr + 8#64) progP ⋆ cell64 (outPtr + 16#64) inP ⋆
                      cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
                    (by dsimp only [Arg.val]; rw [show (24 : BitVec 64) =
                      24#64 from rfl]; fperm hm2)
                    ?_ ?_
                  · intro scrLen scrP hScrN _ m3 hm3
                    dsimp only [Arg.val] at hm3; rw [show (24 : BitVec 64) = 24#64 from rfl] at hm3
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i hm4
                        refine ro3_wp_natToU64Safe hNatU64 hRo hBad hScrN
                          (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                            cell64 (outPtr + 8#64) progP ⋆ cell64 (outPtr + 16#64) inP ⋆
                            cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
                          (by dsimp only [Arg.val]; rw [show (24 : BitVec 64) =
                            24#64 from rfl]; fperm hm4)
                          ?_ ?_
                        · intro hScr64 m5 hm5
                          dsimp only [Arg.val] at hm5
                          rw [show (24 : BitVec 64) = 24#64 from rfl] at hm5
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                rename_i hm6
                                exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                                  (by unfold triggerMem; fperm hm6)
                            · ftactic =>
                                have hScrLe : (BitVec.ofNat 64 scrLen).toNat ≤ maxArenaLen := by
                                  unfold maxArenaLen; bv_omega
                                obtain ⟨_, hpNe, hpEv, _, _, _, _⟩ := ro3_liveExpr_hdr hRo hProof
                                apply wp_call_ro_is_ptr hIsPtr
                                simp only [Arg.val, bne_iff_ne.mpr hpNe, hpEv, beq_self_eq_true,
                                  Bool.and_self, ↓reduceIte]
                              fsteps_nogrp
                              ftactic =>
                                refine ro3_wp_exprIsGround hGround hRo hProof
                                  (by fperm hm5 : (Eq mOk ⋆ _) m5) ?_
                                cases hgP : exprDataIsGround eProof.data with
                                | false =>
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm6
                                      exact hFail 2#32 0#64 0#64 0#64 tPf _ (by decide)
                                        (by unfold triggerMem; fperm hm6)
                                | true =>
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm6
                                      refine hQ 0#32 progP inP (BitVec.ofNat 64 scrLen) aProof _
                                        (fun _ => ⟨⟨nP, hProgN, hRP⟩, ⟨nI, hInN, hRI⟩, hScrLe, rfl,
                                          ?_⟩)
                                        (by unfold triggerMem; fperm hm6)
                                      simpa [lkDataIsGround, exprDataIsGround,
                                        Env.Spec.lkNonGroundMask, Accel.Hook.Spec.lkNonGroundMask]
                                        using hgP
                        · sym =>
                            fsteps
                            tactic =>
                              rename_i hm5
                              exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                                (by unfold triggerMem; fperm hm5)
                  · sym =>
                      fsteps
                      tactic =>
                        rename_i hm3
                        exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                          (by unfold triggerMem; fperm hm3)
            · sym =>
                fsteps
                tactic =>
                  rename_i hm2
                  exact hFail 4#32 0#64 0#64 tSc tPf _ (by decide)
                    (by unfold triggerMem; fperm hm2)
      · sym =>
          fsteps
          tactic =>
            rename_i hm1
            exact hFail 4#32 0#64 tIn tSc tPf _ (by decide)
              (by unfold triggerMem; fperm hm1)

/-- Safe-miss MR 128 spec for `lk_ro_recognize_wp_trigger` over `LiveExprIn H` + `HeapReach H S`
(ZERO `mpAlloc < 2^31`, ZERO `depth ≤ 64`!). -/
@[expose] def lkRoRecognizeWpTriggerSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (exprPtr, rslPtr, evalPtr, outPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (S : BitVec 64 → Prop) (mObjOk mObjBad : Mem 64) (eE : LkExpr)
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LiveExprIn H exprPtr eE ∧ HeapReach H S exprPtr ∧
      (rslPtr = 0#64 ∨ PlugRoName H mObjOk mObjBad rslPtr) ∧
      (evalPtr = 0#64 ∨ PlugRoName H mObjOk mObjBad evalPtr) ∧
      outPtr ≠ 0#64 ∧
      (Eq mObjOk ⋆ Eq mObjBad ⋆ triggerMem outPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64) (m' : Mem 64),
        (rc = 0#32 →
          (tK' = 2#32 ∨ tK' = 3#32) ∧
          (∃ nP, LiveNatIn H tPr' nP ∧ HeapReach H S tPr') ∧
          (∃ nI, LiveNatIn H tIn' nI ∧ HeapReach H S tIn') ∧
          tSc'.toNat ≤ maxArenaLen ∧
          (∃ pfE, LiveExprIn H tPf' pfE ∧ lkDataIsGround pfE.data = true ∧ HeapReach H S tPf')) →
        (Eq mObjOk ⋆ Eq mObjBad ⋆ triggerMem outPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' →
        Q (rc, ()) m'

/-- `XFree` proof for `lkRoRecognizeWpTriggerSafeSpec`. -/
theorem lkRoRecognizeWpTriggerSafeSpec_xfree : lkRoRecognizeWpTriggerSafeSpec.XFree :=
  fun _ _ _ _ _ h => h

/-- Postcondition monotonicity (`SpecMono`) for `lkRoRecognizeWpTriggerSafeSpec`. -/
theorem lkRoRecognizeWpTriggerSafeSpec_mono : SpecMono lkRoRecognizeWpTriggerSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, S, mOk, mBad, eE, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
      hRo, hBad, hE, hRE, hRsl, hEv, hout, hm, hQ⟩ hi =>
    ⟨H, S, mOk, mBad, eE, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hRo, hBad, hE, hRE, hRsl, hEv, hout, hm,
     fun rc k a b c d e m' hok hm' => hi _ _ (hQ rc k a b c d e m' hok hm')⟩

end

private theorem ro3_wp_peelApp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {mOk m : Mem 64} {F : Mem 64 → Prop}
    {cur : BitVec 64} {e : LkExpr} {ok1 ok2}
    {k : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i32]}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (he : LiveExprIn H cur e) (hRe : HeapReach H S cur)
    (hm : (Eq mOk ⋆ F) m) (hFail : Q (1#32, ()) m)
    (hkApp : ∀ fnE argE fnP argP, LiveExprIn H fnP fnE → LiveExprIn H argP argE →
      HeapReach H S fnP → HeapReach H S argP → wp Γ Q X (k (argP, ()) (fnP, ())) m) :
    wp Γ Q X
      (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (Arg.var cur, ()) fun p1 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok1,
          args := (Arg.var p1.fst, Arg.imm 0, ()) } fun p2 =>
       .jnz (Arg.var p2.fst) (.ret (Arg.imm 1, ()))
       (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var cur, ()) fun p3 =>
        .let_ (ts := [Ty.bool])
         { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok2,
           args := (Arg.var p3.fst, Arg.imm 5, ()) } fun p4 =>
        .jnz (Arg.var p4.fst) (.ret (Arg.imm 1, ()))
        (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var cur, Arg.imm 1, ()) fun p5 =>
         .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var cur, Arg.imm 0, ()) fun p6 =>
         k p5 p6))) m := by
  obtain ⟨hdr, hne, hev, htg, _, hcH, _⟩ := ro3_liveExpr_hdr hRo he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htg]
  cases e with
  | app fnE argE =>
    rcases he with ⟨fP, aP, hct, hfn, harg⟩
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct)
    dsimp only [ro3ExprTag]
    refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (roCell64_off (ro3_roArr1 harr)) hm ?_
    refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr) hm ?_
    exact hkApp fnE argE fP aP hfn harg
      (TwoZoneReach.step hRe (Or.inl ⟨5, [fP, aP], _, hct, by simp⟩))
      (TwoZoneReach.step hRe (Or.inl ⟨5, [fP, aP], _, hct, by simp⟩))
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [ro3ExprTag]; exact wp_cmp_ne_jnz (fun _ => hFail) (fun h => by cases h)

public section

/-- Real compiled C0 WP for `lk_ro_recognize_wp_trigger.body` under
`lkRoRecognizeWpTriggerSafeSpec`. -/
theorem lk_ro_recognize_wp_trigger_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hFill : Γ.Has "lk_ro_fill_wp_base" lkRoFillWpBaseSafeSpec) :
    ∀ xs m Q X, lkRoRecognizeWpTriggerSafeSpec xs m Q X →
      Func.wp Γ lk_ro_recognize_wp_trigger.body xs m Q X := by
  dsimp [lk_ro_recognize_wp_trigger]
  rintro ⟨exprPtr, rslPtr, evalPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨H, S, mOk, mBad, eE, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hRo, hBad, hE, hRE, hRsl, hEv, _, hm, hQ⟩
  unfold Func.wp lk_ro_recognize_wp_trigger_body; dsimp only
  have hFail : ∀ rc tK' tPr' tIn' tSc' tFu' tPf' m', rc ≠ 0#32 →
      (Eq mOk ⋆ Eq mBad ⋆ triggerMem outPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆
        R) m' → Q (rc, ()) m' :=
    fun rc tK' tPr' tIn' tSc' tFu' tPf' m' hne hm' =>
      hQ rc tK' tPr' tIn' tSc' tFu' tPf' m' (fun h => absurd h hne) hm'
  unfold triggerMem at hm
  have hmS : (Eq mOk ⋆ Eq mBad ⋆ cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
      cell64 (outPtr + 8#64) tPr ⋆ cell64 (outPtr + 16#64) tIn ⋆
      cell64 (outPtr + 24#64) tSc ⋆ cell64 (outPtr + 32#64) tFu ⋆
      cell64 (outPtr + 40#64) tPf ⋆ R) m := by fperm hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1 m2 hm2 m3 hm3 m4 hm4 m5 hm5 m6 hm6
      have hTrig0 : (Eq mOk ⋆ Eq mBad ⋆
          triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R) m6 := by
        unfold triggerMem; fperm hm6
      have hm6Ok : (Eq mOk ⋆ (Eq mBad ⋆
          triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R)) m6 := by fperm hTrig0
      have hFail1 : Q (1#32, ()) m6 := hFail 1#32 _ _ _ _ _ _ _ (by decide) hTrig0
      obtain ⟨hdr0, hne0, hev0, htag0, _, hc0H, _⟩ := ro3_liveExpr_hdr hRo hE
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hne0, hev0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_call_ro_obj_tag_ptr hTag hne0 hev0 hc0H hm6Ok ?_; rw [htag0]
      cases eE with
      | app e1E aLastE =>
        rcases hE with ⟨e1P, aLastP, hct0, he1, haLast⟩
        obtain ⟨_, _, _, _, _, _, harr0, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct0)
        dsimp only [ro3ExprTag]
        refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
        refine ro3_wp_exprIsGround hGround hRo
          (e := LkExpr.app e1E aLastE) ⟨e1P, aLastP, hct0, he1, haLast⟩ hm6Ok ?_
        cases hg0 : exprDataIsGround (LkExpr.app e1E aLastE).data with
        | false =>
          exact wp_cmp_eq_jnz (fun _ => hFail 2#32 _ _ _ _ _ _ _ (by decide) hTrig0)
            (fun h => absurd rfl h)
        | true =>
          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_ctor_get hGet (roCell64_off (ro3_roArr1 harr0)) hm6Ok ?_
          refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr0) hm6Ok ?_
          have hRe1 : HeapReach H S e1P :=
            TwoZoneReach.step hRE (Or.inl ⟨5, [e1P, aLastP], _, hct0, by simp⟩)
          have hRaLast : HeapReach H S aLastP :=
            TwoZoneReach.step hRE (Or.inl ⟨5, [e1P, aLastP], _, hct0, by simp⟩)
          refine ro3_wp_peelApp hIsPtr hTag hGet hRo he1 hRe1 hm6Ok hFail1
            fun e2E aM1E e2P aM1P he2 haM1 hRe2 hRaM1 => ?_
          refine ro3_wp_peelApp hIsPtr hTag hGet hRo he2 hRe2 hm6Ok hFail1
            fun e3E aM2E e3P aM2P he3 haM2 hRe3 hRaM2 => ?_
          refine ro3_wp_peelApp hIsPtr hTag hGet hRo he3 hRe3 hm6Ok hFail1
            fun e4E aM3E e4P aM3P he4 haM3 hRe4 hRaM3 => ?_
          obtain ⟨hdr4, hne4, hev4, htag4, _, hc4H, _⟩ := ro3_liveExpr_hdr hRo he4
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hne4, hev4, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_obj_tag_ptr hTag hne4 hev4 hc4H hm6Ok ?_; rw [htag4]
          cases e4E with
          | const hnm us =>
            rcases he4 with ⟨hnP, usP, hct4, hHn, hUs, _⟩
            obtain ⟨_, _, _, _, _, _, harr4, _, _⟩ :=
              lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct4)
            dsimp only [ro3ExprTag]
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_call_ro_ctor_get hGet (roCell64_off (ro3_roArr1 harr4)) hm6Ok ?_
            cases us with
            | cons _ _ =>
              rcases hUs with ⟨_, _, hctU, _, _⟩
              obtain ⟨_, _, hevU, _, _, _, _, _, _⟩ :=
                lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctU)
              have hne1 : usP ≠ 1#64 := fun h => by rw [h] at hevU; cases hevU
              exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => absurd h hne1)
            | nil =>
              have hu1 : usP = 1#64 := hUs; subst hu1
              refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
              rcases hEv with rfl | hEvNm
              · exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
              · by_cases hev0 : evalPtr = 0#64
                · subst hev0; exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                · refine wp_cmp_eq_jnz (fun h => absurd h hev0) (fun _ => ?_)
                  refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr4) hm6Ok ?_
                  apply wp_call_of_spec; apply hNameEq
                  refine ⟨H, mOk, mBad, triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R,
                    ⟨hRo, hBad, hnm, hHn⟩, hEvNm, by fperm hTrig0, fun rE hrE => ?_⟩
                  rcases hrE with rfl | rfl
                  · exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                  · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                    apply wp_call_of_spec; apply hFill
                    refine ⟨H, S, mOk, mBad, aM3E, aM2E, aM1E, aLastE,
                      0#32, tP, 0#64, 0#64, 0#64, 0#64, 0#64, R,
                      hRo, hBad, haM3, hRaM3, haM2, hRaM2, haM1, hRaM1, haLast, hRaLast, hTrig0,
                      fun brc tPr' tIn' tSc' tPf' m1 hbrc hm1 => ?_⟩
                    refine wp_cmp_ne_jnz (fun hne =>
                      hFail brc 0#32 tPr' tIn' tSc' 0#64 tPf' m1 hne hm1)
                      (fun hb0 => ?_)
                    subst hb0; obtain ⟨hPr, hIn, hScLe, hPfEq, hgPf⟩ := hbrc rfl
                    rw [hPfEq] at hm1
                    unfold triggerMem at hm1
                    sym =>
                      fsteps
                      tactic =>
                        rename_i hm2
                        exact hQ 0#32 3#32 tPr' tIn' tSc' 0#64 aLastP _
                          (fun _ => ⟨Or.inr rfl, hPr, hIn, hScLe, ⟨aLastE, haLast, hgPf, hRaLast⟩⟩)
                          (by unfold triggerMem; fperm hm2)
          | app hdE aProgE =>
            rcases he4 with ⟨hdP, aProgP, hct4, hHd, hProg⟩
            obtain ⟨_, _, _, _, _, _, harr4, _, _⟩ :=
              lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hct4)
            have hRProg : HeapReach H S aProgP :=
              TwoZoneReach.step hRe4 (Or.inl ⟨5, [hdP, aProgP], _, hct4, by simp⟩)
            dsimp only [ro3ExprTag]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
            refine wp_call_ro_ctor_get hGet (roCell64_off (ro3_roArr1 harr4)) hm6Ok ?_
            refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harr4) hm6Ok ?_
            obtain ⟨hdrH, hneH, hevH, htagH, _, hcHH, _⟩ := ro3_liveExpr_hdr hRo hHd
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneH, hevH, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_call_ro_obj_tag_ptr hTag hneH hevH hcHH hm6Ok ?_; rw [htagH]
            cases hdE with
            | const hnm us =>
              rcases hHd with ⟨hnP, usP, hctH, hHn, hUs, _⟩
              obtain ⟨_, _, _, _, _, _, harrH, _, _⟩ :=
                lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctH)
              dsimp only [ro3ExprTag]
              refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
              refine wp_call_ro_ctor_get hGet (roCell64_off (ro3_roArr1 harrH)) hm6Ok ?_
              cases us with
              | cons _ _ =>
                rcases hUs with ⟨_, _, hctU, _, _⟩
                obtain ⟨_, _, hevU, _, _, _, _, _, _⟩ :=
                  lkDecodeObjsRo_ctor_ro hRo (ro3_liveCtor_good hctU)
                have hne1 : usP ≠ 1#64 := fun h => by rw [h] at hevU; cases hevU
                exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => absurd h hne1)
              | nil =>
                have hu1 : usP = 1#64 := hUs; subst hu1
                refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
                rcases hRsl with rfl | hRslNm
                · exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                · by_cases hr0 : rslPtr = 0#64
                  · subst hr0; exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                  · refine wp_cmp_eq_jnz (fun h => absurd h hr0) (fun _ => ?_)
                    refine wp_call_ro_ctor_get hGet (by simpa using ro3_roArr0 harrH) hm6Ok ?_
                    apply wp_call_of_spec; apply hNameEq
                    refine ⟨H, mOk, mBad, triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R,
                      ⟨hRo, hBad, hnm, hHn⟩, hRslNm, by fperm hTrig0, fun rR hrR => ?_⟩
                    rcases hrR with rfl | rfl
                    · exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                    · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                      apply wp_call_of_spec; apply hFill
                      refine ⟨H, S, mOk, mBad, aProgE, aM3E, aM2E, aLastE,
                        0#32, tP, 0#64, 0#64, 0#64, 0#64, 0#64, R,
                        hRo, hBad, hProg, hRProg, haM3, hRaM3, haM2, hRaM2, haLast, hRaLast, hTrig0,
                        fun brc tPr' tIn' tSc' tPf' m1 hbrc hm1 => ?_⟩
                      refine wp_cmp_ne_jnz
                        (fun hne => hFail brc 0#32 tPr' tIn' tSc' 0#64 tPf' m1 hne hm1) (fun hb0 =>
                          ?_)
                      subst hb0; obtain ⟨hPr, hIn, hScLe, hPfEq, hgPf⟩ := hbrc rfl
                      rw [hPfEq] at hm1
                      unfold triggerMem at hm1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ro3_wp_extractNatLit (old := 0#64) hExtNat hRo haM1 hRaM1
                            (F := cell (t := i32) outPtr 0#32 ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                              cell64 (outPtr + 8#64) tPr' ⋆ cell64 (outPtr + 16#64) tIn' ⋆
                              cell64 (outPtr + 24#64) tSc' ⋆ cell64 (outPtr + 40#64) aLastP ⋆ R)
                            (by dsimp only [Arg.val]; rw [show (32 : BitVec 64) =
                              32#64 from rfl]; fperm hm1)
                            ?_ ?_
                          · intro fuel fuelP hFuN _ m2 hm2
                            dsimp only [Arg.val] at hm2
                            rw [show (32 : BitVec 64) = 32#64 from rfl] at hm2
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i hm3
                                refine ro3_wp_natToU64Safe hNatU64 hRo hBad hFuN
                                  (F := cell (t := i32) outPtr 0#32 ⋆
                                    cell (t := i32) (outPtr + 4#64) tP ⋆
                                    cell64 (outPtr + 8#64) tPr' ⋆ cell64 (outPtr + 16#64) tIn' ⋆
                                    cell64 (outPtr + 24#64) tSc' ⋆ cell64 (outPtr + 40#64) aLastP ⋆
                                      R)
                                  (by dsimp only [Arg.val]; rw [show (32 : BitVec 64) =
                                    32#64 from rfl]; fperm hm3)
                                  ?_ ?_
                                · intro _ m4 hm4
                                  dsimp only [Arg.val] at hm4
                                  rw [show (32 : BitVec 64) = 32#64 from rfl] at hm4
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm5
                                      exact hQ 0#32 2#32 tPr' tIn' tSc' (BitVec.ofNat 64 fuel)
                                        aLastP _
                                        (fun _ => ⟨Or.inl rfl, hPr, hIn, hScLe,
                                          ⟨aLastE, haLast, hgPf, hRaLast⟩⟩)
                                        (by unfold triggerMem; fperm hm5)
                                · sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm4
                                      exact hFail 4#32 0#32 0#64 0#64 0#64 0#64 0#64 _ (by decide)
                                        (by unfold triggerMem; fperm hm4)
                          · sym =>
                              fsteps
                              tactic =>
                                rename_i hm2
                                exact hFail 4#32 0#32 0#64 0#64 0#64 0#64 0#64 _ (by decide)
                                  (by unfold triggerMem; fperm hm2)
            | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
            | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
              dsimp only [ro3ExprTag]; exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => by cases h)
          | bvar _ | fvar _ | mvar _ | sort _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
            dsimp only [ro3ExprTag]
            exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              wp_cmp_eq_jnz (fun h => by cases h) (fun _ => hFail1))
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        dsimp only [ro3ExprTag]; exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => by cases h)

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 PlugRoLevel
#assert_std3 PlugRoLevelList
#assert_std3 PlugRoExpr
#assert_std3 PlugStkOk
#assert_std3 PlugLvlStkOk
#assert_std3 lkRoPushRecRulesSafeSpec
#assert_std3 lkRoPushRecRulesSafeSpec_xfree
#assert_std3 lkRoPushRecRulesSafeSpec_mono
#assert_std3 lk_ro_push_rec_rules_safe_wp
#assert_std3 lkRoPushCinfoExprsSafeSpec
#assert_std3 lkRoPushCinfoExprsSafeSpec_xfree
#assert_std3 lkRoPushCinfoExprsSafeSpec_mono
#assert_std3 lk_ro_push_cinfo_exprs_safe_wp
#assert_std3 lkRoScanExprStkSafeSpec
#assert_std3 lkRoScanExprStkSafeSpec_xfree
#assert_std3 lkRoScanExprStkSafeSpec_mono
#assert_std3 lk_ro_scan_expr_stk_safe_wp
#assert_std3 lkRoFillWpBaseSafeSpec
#assert_std3 lkRoFillWpBaseSafeSpec_xfree
#assert_std3 lkRoFillWpBaseSafeSpec_mono
#assert_std3 lk_ro_fill_wp_base_safe_wp
#assert_std3 lkRoRecognizeWpTriggerSafeSpec
#assert_std3 lkRoRecognizeWpTriggerSafeSpec_xfree
#assert_std3 lkRoRecognizeWpTriggerSafeSpec_mono
#assert_std3 lk_ro_recognize_wp_trigger_safe_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo3
