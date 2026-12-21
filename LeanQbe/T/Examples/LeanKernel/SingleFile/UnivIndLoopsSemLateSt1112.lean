/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Late Inductive Loop Semantics: Stages 11 & 12 (`SingleFile/UnivIndLoopsSemLateSt1112`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
`ok = true` heap-denotation semantic dischargers for compiled C0 Stages 11 & 12
(`lkAddIndDeclRecsSpec` on `lkIndPreK 38` and `lkAddIndChkRecsSpec` on `lkIndPreK 39`):

1. **Stage 11 (`lkAddIndDeclRecsSpec` on `lkIndPreK 38`)**:
   - `sfIndStage11_recFlags_unpack`: exact 2-bit unpacking of `lkIndStage11RecFlags kt iu`
     matching `lkRecValFinishSpec` byte stores (`o + 64..65`) and `LkRecursorVal.Realizes`.
   - `sfIndStage11_bsKissat_recFlags`: exact Stage-11 `recFlags` across all 6 `bs_kissat` shapes
     (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`).
   - `sfIndStage11_mkRecRules_sem`: unwraps real compiled `"lean__add_inductive_fn__mk_rec_rules"`
     at `lkIndPreK 38` (`lkAddIndMkRecRulesSpec`), pinning `hasLE` at `self + 268#64` and handling
     both `mle = 0#32` (`lk_list_nil`) and `mle ≠ 0#32` (`lkAddIndMkRecRulesLoop`).
   - `LkIndStage11LoopInv`, `SfIndStage11LoopCtx`, `sfIndStage11_declRecsLoop_sem`,
     `sfIndStage11_declareRecs_ok_sem` (`LkIndLoopOkSpec`), and
     `sfIndStage11_declareRecs_stage_sem` (`LkIndLoopStageSpec` via
     `sfIndStage11_declareRecs_compiled`).
2. **Stage 12 (`lkAddIndChkRecsSpec` on `lkIndPreK 39`)**:
   - `LkIndStage12LoopInv`, `sfIndStage12_chkRecCtorLoop_sem`, `SfIndStage12LoopCtx`,
     `sfIndStage12_chkRecIndLoop_sem`, `sfIndStage12_checkRecs_ok_sem` (`LkIndLoopOkSpec`), and
     `sfIndStage12_checkRecs_stage_sem` (`LkIndLoopStageSpec` via
     `sfIndStage12_checkRecs_compiled`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt1112

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Late
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemLateSt1112 leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)

private theorem nat_testBit_one_of_pos_s11 {i : Nat} (h1 : 1 ≤ i) :
    Nat.testBit 1 i = false := by
  cases i with
  | zero => omega
  | succ k => simp [Nat.testBit_succ]

private theorem bv8_eq_of_bit0_mask_s11 {x y : BitVec 8}
    (h0 : x.getLsbD 0 = y.getLsbD 0)
    (hx : ∀ i, 1 ≤ i → i < 8 → x.getLsbD i = false)
    (hy : ∀ i, 1 ≤ i → i < 8 → y.getLsbD i = false) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => exact h0
  | succ k => rw [hx (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) hi,
                  hy (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) hi]

private theorem bv32_bit_and1_setWidth8_s11 (v : BitVec 32) :
    ∀ i, 1 ≤ i → i < 8 → ((v &&& 1#32).setWidth 8).getLsbD i = false := by
  intro i h1 hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  have h1b : (1#32 : BitVec 32).getLsbD i = false := by
    rw [BitVec.getLsbD_ofNat]; simp [nat_testBit_one_of_pos_s11 h1]
  rw [h1b, Bool.and_false]

private theorem bv64_ult_false_ge_s11 {a b : BitVec 64} (h : a.ult b = false) :
    b.toNat ≤ a.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not] at h; omega

private theorem bv64_ult_true_lt_s11 {a b : BitVec 64} (h : a.ult b = true) :
    a.toNat < b.toNat := by
  rw [BitVec.ult, decide_eq_true_eq] at h; exact h

private theorem bv64_ofNat_add1_s11 {n : Nat} (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt h]

private theorem declRecsTail_kmono_s11 {Γc : Env}
    {rt self cs minors all recLps dIdx : BitVec 64} {flags : BitVec 32}
    {rnm rules recTy : BitVec 64} {live : List (BitVec 64)}
    {exitOut : Bool → BitVec 32 → Mem 64 → Prop} {K1 K2 : Mem 64 → Prop}
    (hK : ∀ m, K1 m → K2 m) {m : Mem 64}
    (h : lkAddIndDeclRecsTail Γc rt self cs minors all recLps dIdx flags rnm rules recTy live
      exitOut K1 m) :
    lkAddIndDeclRecsTail Γc rt self cs minors all recLps dIdx flags rnm rules recTy live
      exitOut K2 m := by
  dsimp only [lkAddIndDeclRecsTail] at h ⊢
  refine wp6_mRd64_lift h fun _ _ h1 => wp6_mRd64_lift h1 fun _ _ h2 =>
    wp6_cCall1_mono (b := i32) h2 fun has _ h3 => ?_
  by_cases hh : has ≠ 0#32
  · rw [ite_eq_left hh] at h3 ⊢; exact h3
  · rw [ite_eq_right hh] at h3 ⊢
    exact wp6_cCall0_mono h3 fun _ h4 => wp6_cCall0_mono h4 fun _ h5 =>
      wp6_cAdopt_mono h5 (fun _ _ hx => hx) fun _ _ h6 =>
      wp6_cCall0_mono h6 fun _ h7 => wp6_mRd64_lift h7 fun _ _ h8 =>
      wp6_cCall1_mono (b := i64) h8 fun _ _ h9 =>
      wp6_mArrAt_lift h9 fun _ h10 => wp6_cCall1_mono (b := i64) h10 fun _ _ h11 =>
      wp6_mRd64_lift h11 fun _ _ h12 => wp6_cCall1_mono (b := i64) h12 fun _ _ h13 =>
      wp6_cAdopt_mono h13 (fun _ _ hx => hx) fun _ _ h14 =>
      wp6_mRd64_lift h14 fun _ _ h15 => wp6_cCall1_mono (b := i64) h15 fun _ _ h16 =>
      wp6_cAdopt_mono h16 (fun _ _ hx => hx) fun _ _ h17 =>
      wp6_cAdopt_mono h17 (fun _ _ hx => hx) fun _ _ h18 =>
      wp6_cTryV_mono h18 (fun _ _ hx => hx) fun _ h19 =>
      wp6_cDecs_mono h19 fun _ h20 => hK _ h20

private theorem chkRecPiLoop_kmono_s12 {Γc : Env} {rt self bu : BitVec 64}
    {onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop}
    {onDone1 onDone2 : BitVec 64 → Mem 64 → Prop} (hD : ∀ t m, onDone1 t m → onDone2 t m) :
    ∀ {np : Nat} {t i : BitVec 64} {m : Mem 64},
      lkAddIndChkRecPiLoop Γc rt self bu onErr onDone1 np t i m →
      lkAddIndChkRecPiLoop Γc rt self bu onErr onDone2 np t i m := by
  intro np
  induction np with
  | zero => intro _ _ _ h; exact False.elim h
  | succ _ ih =>
    intro t i m h
    dsimp only [lkAddIndChkRecPiLoop] at h ⊢
    refine wp6_cCall1_mono (b := i32) h fun tag _ h0 => ?_
    by_cases ht : tag ≠ 7#32
    · rw [ite_eq_left ht] at h0 ⊢; exact hD _ _ h0
    · rw [ite_eq_right ht] at h0 ⊢
      refine wp6_mRd64_lift h0 fun np0 _ h1 => ?_
      by_cases hi : i.ult np0 = true
      · rw [ite_eq_left hi] at h1 ⊢
        exact wp6_cCall1_mono (b := i64) h1 fun _ _ h2 =>
          wp6_mArrAt_lift h2 fun _ h3 =>
          wp6_cAdopt_mono h3 (fun _ _ hx => hx) fun _ _ h4 =>
          wp6_cDec_mono h4 fun _ h5 => ih h5
      · rw [ite_eq_right hi] at h1 ⊢
        exact wp6_cAdopt_mono h1 (fun _ _ hx => hx) fun _ _ h2 =>
          wp6_cPushV_mono h2 (fun _ _ hx => hx) fun _ h3 =>
          wp6_cCall1_mono (b := i64) h3 fun _ _ h4 =>
          wp6_cAdopt_mono h4 (fun _ _ hx => hx) fun _ _ h5 =>
          wp6_cDecs_mono h5 fun _ h6 => ih h6

private theorem chkRecCtorTail_kmono_s12 {Γc : Env}
    {rt self recPre cnm bu tEnd cs : BitVec 64} {errL : BitVec 32 → Mem 64 → Prop}
    {K1 K2 : BitVec 64 → Mem 64 → Prop} (hK : ∀ nxt m, K1 nxt m → K2 nxt m) {m : Mem 64}
    (h : lkAddIndChkRecCtorTail Γc rt self recPre cnm bu tEnd cs errL K1 m) :
    lkAddIndChkRecCtorTail Γc rt self recPre cnm bu tEnd cs errL K2 m := by
  dsimp only [lkAddIndChkRecCtorTail] at h ⊢
  refine wp6_cAdopt_mono h (fun _ _ hx => hx) fun _ _ h1 =>
    wp6_cTryE_mono h1 (fun _ _ hx => hx) fun _ _ h2 =>
    wp6_mRd64_lift h2 fun _ _ h3 => wp6_cCall0_mono h3 fun _ h4 =>
    wp6_cCall0_mono h4 fun _ h5 => wp6_mRd64_lift h5 fun _ _ h6 =>
    wp6_cAdopt_mono h6 (fun _ _ hx => hx) fun _ _ h7 =>
    wp6_mVecSzDOff_lift h7 fun _ _ h8 =>
    wp6_cAdopt_mono h8 (fun _ _ hx => hx) fun _ _ h9 =>
    wp6_mVecSzD_lift h9 fun _ _ h10 =>
    wp6_cAdopt_mono h10 (fun _ _ hx => hx) fun _ _ h11 =>
    wp6_mVecSzD_lift h11 fun _ _ h12 =>
    wp6_cAdopt_mono h12 (fun _ _ hx => hx) fun _ _ h13 =>
    wp6_cAdopt_mono h13 (fun _ _ hx => hx) fun _ _ h14 =>
    wp6_cTryE_mono h14 (fun _ _ hx => hx) fun _ _ h15 =>
    wp6_cTryE_mono h15 (fun _ _ hx => hx) fun _ _ h16 =>
    wp6_cTryE_mono h16 (fun _ _ hx => hx) fun _ _ h17 =>
    wp6_cTryB_mono h17 (fun _ _ hx => hx) fun eq _ h18 => ?_
  by_cases heq : eq = false
  · rw [ite_eq_left heq] at h18 ⊢; exact h18
  · rw [ite_eq_right heq] at h18 ⊢
    exact wp6_cCall1_mono (b := i64) h18 fun _ _ h19 =>
      wp6_cDecs_mono h19 fun _ h20 => wp6_cVecDel_mono h20 fun _ h21 => hK _ _ h21

public section

/-! ## 1. Stage 11 Exact Recursor Flags, `mk_rec_rules`, & Compiled Walker (`lkIndPreK 38`) -/

/-- Exact 2-bit unpacking of `lkIndStage11RecFlags kt iu` matching `lkRecValFinishSpec`'s 2 byte
stores at `o + 64..65` and `LkRecursorVal.Realizes`! -/
theorem sfIndStage11_recFlags_unpack (kt iu : BitVec 32) :
    let fl := lkIndStage11RecFlags kt iu
    (fl &&& 1#32).setWidth 8 = (kt &&& 1#32).setWidth 8 ∧
    ((fl >>> 1#32) &&& 1#32).setWidth 8 = (iu &&& 1#32).setWidth 8 := by
  dsimp only [lkIndStage11RecFlags]
  refine ⟨?_, ?_⟩
  · apply bv8_eq_of_bit0_mask_s11 _ (bv32_bit_and1_setWidth8_s11 _) (bv32_bit_and1_setWidth8_s11 _)
    simp
  · apply bv8_eq_of_bit0_mask_s11 _ (bv32_bit_and1_setWidth8_s11 _) (bv32_bit_and1_setWidth8_s11 _)
    simp

/-- Exact Stage-11 2-bit recursor flags across all 6 `bs_kissat` inductive shapes (`Eq` has
`k = 1, isUnsafe = 0 → fl = 1#32`; all other 5 shapes have `k = 0, isUnsafe = 0 → fl = 0#32`). -/
theorem sfIndStage11_bsKissat_recFlags (s : BsKissatIndShape) :
    let md := bsKissatIndMeta s
    let fl := lkIndStage11RecFlags md.isKTarget md.isUnsafe
    (fl &&& 1#32).setWidth 8 = md.isKTarget.setWidth 8 ∧
    ((fl >>> 1#32) &&& 1#32).setWidth 8 = 0#8 ∧
    fl = (if s = .indEq then 1#32 else 0#32) := by
  cases s <;> decide

/-- **Compiled `mk_rec_rules` Semantic Walker (`sfIndStage11_mkRecRules_sem`)**:
unwraps real compiled `"lean__add_inductive_fn__mk_rec_rules"` at `lkIndPreK 38`
(`lkAddIndMkRecRulesSpec`), pins `hasLE` at `self + 268#64`, and discharges `ok = true →
PostRules rules m'` across both `mle = 0#32` (`lk_list_nil`) and `mle ≠ 0#32`
(`lkAddIndMkRecRulesLoop`)! -/
theorem sfIndStage11_mkRecRules_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt self dIdx csVec minors midxP : BitVec 64} {hasLE : BitVec 32} {Rle : Mem 64 → Prop}
    {PostRules : BitVec 64 → Mem 64 → Prop} {m : Mem 64} {Q : Post tyExpE}
    (hPinLE : (cell (t := i32) (self + 268#64) hasLE ⋆ Rle) m)
    (hZero : hasLE = 0#32 → ∀ K : BitVec 64 → Mem 64 → Prop,
      Env.InductiveWp6.cCall1 (lkIndPreK 37 Γext Ψ ro) "lk_list_nil" [] i64 () K m →
      Env.InductiveWp6.cCall1 (lkIndPreK 37 Γext Ψ ro) "lk_list_nil" [] i64 ()
        (fun nil m1 => K nil m1 ∧ PostRules nil m1) m)
    (hPos : hasLE ≠ 0#32 → ∀ Q1 : Post tyExpE,
      (cAdopt (lkIndPreK 37 Γext Ψ ro) "lk_ind_get_rec_levels" ty1 (self, ())
        (fun e m' => Q1 (false, 0#64, e, ()) m') fun recLvls =>
      cNewVec (lkIndPreK 37 Γext Ψ ro) rt
        (fun e => Env.InductiveWp6.cDec (lkIndPreK 37 Γext Ψ ro) rt recLvls fun m' =>
          Q1 (false, 0#64, e, ()) m') fun rules =>
      mIndAt self dIdx fun it => cIndCtors (lkIndPreK 37 Γext Ψ ro) it fun cs0 m1 =>
        ∃ n : Nat, lkAddIndMkRecRulesLoop (lkIndPreK 37 Γext Ψ ro) rt self csVec minors midxP
          recLvls rules Q1 n cs0 m1) m →
      (cAdopt (lkIndPreK 37 Γext Ψ ro) "lk_ind_get_rec_levels" ty1 (self, ())
        (fun e m' => Q1 (false, 0#64, e, ()) m' ∧ (false = true → PostRules 0#64 m')) fun recLvls =>
      cNewVec (lkIndPreK 37 Γext Ψ ro) rt
        (fun e => Env.InductiveWp6.cDec (lkIndPreK 37 Γext Ψ ro) rt recLvls fun m' =>
          Q1 (false, 0#64, e, ()) m' ∧ (false = true → PostRules 0#64 m')) fun rules =>
      mIndAt self dIdx fun it => cIndCtors (lkIndPreK 37 Γext Ψ ro) it fun cs0 m1 =>
        ∃ n : Nat, lkAddIndMkRecRulesLoop (lkIndPreK 37 Γext Ψ ro) rt self csVec minors midxP
          recLvls rules
          (fun (ok, raw, err, ()) m' => Q1 (ok, raw, err, ()) m' ∧ (ok = true → PostRules raw m'))
          n cs0 m1) m)
    (hCall : lkIndPreK 38 Γext Ψ ro "lean__add_inductive_fn__mk_rec_rules" ty6 tyExpE
      (rt, self, dIdx, csVec, minors, midxP, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 38 Γext Ψ ro "lean__add_inductive_fn__mk_rec_rules" ty6 tyExpE
      (rt, self, dIdx, csVec, minors, midxP, ()) m
      (fun (ok, raw, err, ()) m' => Q (ok, raw, err, ()) m' ∧ (ok = true → PostRules raw m'))
      (fun _ _ _ _ => False) := by
  obtain ⟨Q1, hSpec, hQ1⟩ := lkIndPre38_unwrap_mk_rec_rules hCall
  have hEnter : lkAddIndMkRecRulesSpec (lkIndPreK 37 Γext Ψ ro)
      (rt, self, dIdx, csVec, minors, midxP, ()) m
      (fun (ok, raw, err, ()) m' => Q1 (ok, raw, err, ()) m' ∧ (ok = true → PostRules raw m'))
      (fun _ _ _ _ => False) := by
    dsimp only [lkAddIndMkRecRulesSpec] at hSpec ⊢
    refine wp6_mRd32_pin hPinLE hSpec fun h0 => ?_
    by_cases hle0 : hasLE = 0#32
    · rw [ite_eq_left hle0] at h0 ⊢
      exact wp6_cCall1_mono (b := i64) (hZero hle0 _ h0) fun nil m1 ⟨hq1, hp⟩ =>
        ⟨hq1, fun _ => hp⟩
    · rw [ite_eq_right hle0] at h0 ⊢
      exact hPos hle0 Q1 h0
  exact lkIndPreK_post_mono 38 Γext Ψ ro (lkIndPre38_enter_mk_rec_rules hEnter)
    fun ⟨ok, raw, err, ⟨⟩⟩ m' ⟨hq1, hp⟩ => ⟨hQ1 _ _ hq1, hp⟩

/-- Stage-11 outer loop invariant holding after declaring the first `d` recursors
(`0 ≤ d ≤ tys.length`), preserving all Stage-8 `.inductInfo` and Stage-9 `.ctorInfo` entries,
extending `LkIndAddedDomain` with exact `.recInfo` entries, and advancing `self + 240/248`! -/
@[expose] def LkIndStage11LoopInv (den : Env.InductiveCicBridge.LkHeapDen)
    (lkenv0 : LkEnv) (env : Spec.VEnv) (envPtr self : BitVec 64)
    (lps : List LkName) (np n9 : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (d : Nat) (m : Mem 64) : Prop :=
  d ≤ tys.length ∧ tys.length < 2 ^ 64 ∧
  (∃ Rsz, (cell64 (self + 176#64) (BitVec.ofNat 64 tys.length) ⋆ Rsz) m) ∧
  LkIndTrackedNamesState self (n9 + d) m ∧
  ∃ (lkenvCur : LkEnv) (added : List (LkName × LkConstInfo)),
    den.denEnv m envPtr lkenvCur ∧
    LkIndAddedDomain lkenv0 lkenvCur added ∧
    (∀ (j : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
      tys[j]? = some lkIt → vd.types[j]? = some vIt →
      LkIndStage8Entry lkenvCur lps np tys vd lkIt vIt) ∧
    (∀ (j : Nat) (lkIt : LkInductiveType) (vIt : VInductType)
       (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      tys[j]? = some lkIt → vd.types[j]? = some vIt →
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      LkIndStage9Entry lkenvCur lps np lkIt lkC vC ci) ∧
    (∀ (j : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
      j < d → tys[j]? = some lkIt → vd.types[j]? = some vIt →
      LkIndStage11Entry lkenvCur env np tys vd j lkIt vIt) ∧
    (∀ p ∈ added,
      ∃ (j : Nat) (lkIt : LkInductiveType),
        tys[j]? = some lkIt ∧
        ((p.1 = lkIt.name ∧ ∃ iv, p.2 = .inductInfo iv) ∨
         (∃ (cidx : Nat) (lkC : LkConstructor),
           lkIt.ctors[cidx]? = some lkC ∧ p.1 = lkC.name ∧ ∃ cv, p.2 = .ctorInfo cv) ∨
         (j < d ∧ p.1 = vNameToLkName (lkNameToVName lkIt.name).mkRec ∧
           ∃ rv, p.2 = .recInfo rv)))

/-- Per-iteration semantic bundle for compiled Stage 11 (`lkAddIndDeclRecsSpec` on
`lkIndPreK 38`): couples the setup preamble (`collect_Cs`, `collect_minor_premises`,
`all_names_list`, `get_rec_lparams`, `midx := 0`, `flags := lkIndStage11RecFlags kt iu`), each
recursor declaration iteration (`d < tys.length` via `mk_rec_rules` + `add_const_tracked`), and
the cleanup exit freeing `[midx, recLps, all, minors, cs]`. -/
structure SfIndStage11LoopCtx (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (lkenv0 : LkEnv) (env : Spec.VEnv)
    (rt envPtr self : BitVec 64) (lps : List LkName) (np n9 : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl)
    (InvPre InvPost : Mem 64 → Prop) : Prop where
  preamble : ∀ {m : Mem 64} {Q : Post tyExpV},
    InvPre m →
    lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro) (rt, self, ()) m Q (fun _ _ _ _ => False) →
    (cNewVec (lkIndPreK 38 Γext Ψ ro) rt
      (fun e m' => Q (false, e, ()) m' ∧ (false = true → InvPost m')) fun cs =>
    cNewVec (lkIndPreK 38 Γext Ψ ro) rt
      (fun e => cVecDel (lkIndPreK 38 Γext Ψ ro) rt cs fun m' =>
        Q (false, e, ()) m' ∧ (false = true → InvPost m')) fun minors =>
    let cl2 e := cVecDel (lkIndPreK 38 Γext Ψ ro) rt minors <|
      cVecDel (lkIndPreK 38 Γext Ψ ro) rt cs fun m' =>
        Q (false, e, ()) m' ∧ (false = true → InvPost m')
    cTryV (lkIndPreK 38 Γext Ψ ro) "lean__add_inductive_fn__collect_Cs" ty3
      (rt, self, cs, ()) cl2 <|
    cTryV (lkIndPreK 38 Γext Ψ ro) "lean__add_inductive_fn__collect_minor_premises" ty3
      (rt, self, minors, ()) cl2 <|
    cAdopt (lkIndPreK 38 Γext Ψ ro) "lk_ind_all_names_list" ty1 (self, ()) cl2 fun all =>
    let cl3 e := Env.InductiveWp6.cDec (lkIndPreK 38 Γext Ψ ro) rt all (cl2 e)
    cAdopt (lkIndPreK 38 Γext Ψ ro) "lk_ind_get_rec_lparams" ty1 (self, ()) cl3 fun recLps =>
    cAdopt (lkIndPreK 38 Γext Ψ ro) "c0_mheap_malloc" ty2 (rt, 8#64, ())
      (fun e => Env.InductiveWp6.cDec (lkIndPreK 38 Γext Ψ ro) rt recLps (cl3 e)) fun midx =>
    Env.InductiveWp6.mWr64 midx 0#64 <|
    Env.InductiveWp6.mRd32 (self + 124#64) fun kt =>
    Env.InductiveWp6.mRd32 (self + 88#64) fun iu m1 =>
      let flags := lkIndStage11RecFlags kt iu
      LkIndStage11LoopInv den lkenv0 env envPtr self lps np n9 tys vd 0 m1 ∧
      ∃ n : Nat, lkAddIndDeclRecsLoop (lkIndPreK 38 Γext Ψ ro) rt self cs minors all recLps midx
        flags Q n 0#64 m1) m
  iter_step : ∀ {cs minors all recLps midx : BitVec 64} {flags : BitVec 32} {d : Nat}
      {m : Mem 64} {Q : Post tyExpV} {Knext : Mem 64 → Prop},
    d < tys.length →
    LkIndStage11LoopInv den lkenv0 env envPtr self lps np n9 tys vd d m →
    (let exitOut (ok : Bool) (e : BitVec 32) :=
       cFree (lkIndPreK 38 Γext Ψ ro) rt midx <|
       Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [recLps, all] <|
       cVecDel (lkIndPreK 38 Γext Ψ ro) rt minors <|
       cVecDel (lkIndPreK 38 Γext Ψ ro) rt cs fun m' => Q (ok, e, ()) m'
     Env.InductiveWp6.mRd64 (self + 152#64) fun riBase =>
     let info := riBase + BitVec.ofNat 64 d * 64#64
     Env.InductiveWp6.mRd64 info fun mC => mVecSzDOff info 16#64 24#64 fun idxSz idxD =>
     cAppB (lkIndPreK 38 Γext Ψ ro) rt mC idxSz idxD (exitOut false) fun capp0 =>
     Env.InductiveWp6.mRd64 (info + 8#64) fun maj1 =>
     cInc (lkIndPreK 38 Γext Ψ ro) maj1 <|
     Env.InductiveWp6.mRd64 (info + 8#64) fun maj2 =>
     cMkApp (lkIndPreK 38 Γext Ψ ro) rt capp0 maj2
       (fun e => Env.InductiveWp6.cDec (lkIndPreK 38 Γext Ψ ro) rt 1#64 (exitOut false e))
       fun capp =>
     Env.InductiveWp6.mRd64 (info + 8#64) fun maj3 =>
     Env.InductiveWp6.mWr64 (self + 136#64) maj3 <|
     cMkPi (lkIndPreK 38 Γext Ψ ro) rt self 1#64 (self + 136#64) capp
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [capp, 1#64] (exitOut false e))
       fun rt1 =>
     mVecSzDOff info 16#64 24#64 fun iSz2 iD2 =>
     cMkPi (lkIndPreK 38 Γext Ψ ro) rt self iSz2 iD2 rt1
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [rt1, capp, 1#64]
         (exitOut false e)) fun rt2 =>
     cPiVec (lkIndPreK 38 Γext Ψ ro) rt self minors rt2
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [rt2, rt1, capp, 1#64]
         (exitOut false e)) fun rt3 =>
     cPiVec (lkIndPreK 38 Γext Ψ ro) rt self cs rt3
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [rt3, rt2, rt1, capp, 1#64]
         (exitOut false e)) fun rt4 =>
     mVecSzDOff self 192#64 200#64 fun pSz pD =>
     cMkPi (lkIndPreK 38 Γext Ψ ro) rt self pSz pD rt4
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [rt4, rt3, rt2, rt1, capp, 1#64]
         (exitOut false e)) fun rt5 =>
     let live := [rt5, rt4, rt3, rt2, rt1, capp, 1#64]
     cAdopt (lkIndPreK 38 Γext Ψ ro) "lk_expr_infer_implicit" [i64, i64, i32] (rt, rt5, 1#32, ())
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt live (exitOut false e))
       fun recTy =>
     cTryE (lkIndPreK 38 Γext Ψ ro) "lean__add_inductive_fn__mk_rec_rules" ty6
       (rt, self, BitVec.ofNat 64 d, cs, minors, midx, ())
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt (recTy :: live)
         (exitOut false e)) fun rules =>
     mIndAt self (BitVec.ofNat 64 d) fun it => cIndName (lkIndPreK 38 Γext Ψ ro) it fun inm =>
     cMkRecNm (lkIndPreK 38 Γext Ψ ro) rt inm
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt (rules :: recTy :: live)
         (exitOut false e)) fun rnm =>
     lkAddIndDeclRecsTail (lkIndPreK 38 Γext Ψ ro) rt self cs minors all recLps (BitVec.ofNat 64 d)
       flags rnm rules recTy live exitOut Knext) m →
    (let exitOut (ok : Bool) (e : BitVec 32) :=
       cFree (lkIndPreK 38 Γext Ψ ro) rt midx <|
       Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [recLps, all] <|
       cVecDel (lkIndPreK 38 Γext Ψ ro) rt minors <|
       cVecDel (lkIndPreK 38 Γext Ψ ro) rt cs fun m' =>
         Q (ok, e, ()) m' ∧ (ok = true → InvPost m')
     Env.InductiveWp6.mRd64 (self + 152#64) fun riBase =>
     let info := riBase + BitVec.ofNat 64 d * 64#64
     Env.InductiveWp6.mRd64 info fun mC => mVecSzDOff info 16#64 24#64 fun idxSz idxD =>
     cAppB (lkIndPreK 38 Γext Ψ ro) rt mC idxSz idxD (exitOut false) fun capp0 =>
     Env.InductiveWp6.mRd64 (info + 8#64) fun maj1 =>
     cInc (lkIndPreK 38 Γext Ψ ro) maj1 <|
     Env.InductiveWp6.mRd64 (info + 8#64) fun maj2 =>
     cMkApp (lkIndPreK 38 Γext Ψ ro) rt capp0 maj2
       (fun e => Env.InductiveWp6.cDec (lkIndPreK 38 Γext Ψ ro) rt 1#64 (exitOut false e))
       fun capp =>
     Env.InductiveWp6.mRd64 (info + 8#64) fun maj3 =>
     Env.InductiveWp6.mWr64 (self + 136#64) maj3 <|
     cMkPi (lkIndPreK 38 Γext Ψ ro) rt self 1#64 (self + 136#64) capp
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [capp, 1#64] (exitOut false e))
       fun rt1 =>
     mVecSzDOff info 16#64 24#64 fun iSz2 iD2 =>
     cMkPi (lkIndPreK 38 Γext Ψ ro) rt self iSz2 iD2 rt1
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [rt1, capp, 1#64]
         (exitOut false e)) fun rt2 =>
     cPiVec (lkIndPreK 38 Γext Ψ ro) rt self minors rt2
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [rt2, rt1, capp, 1#64]
         (exitOut false e)) fun rt3 =>
     cPiVec (lkIndPreK 38 Γext Ψ ro) rt self cs rt3
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [rt3, rt2, rt1, capp, 1#64]
         (exitOut false e)) fun rt4 =>
     mVecSzDOff self 192#64 200#64 fun pSz pD =>
     cMkPi (lkIndPreK 38 Γext Ψ ro) rt self pSz pD rt4
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [rt4, rt3, rt2, rt1, capp, 1#64]
         (exitOut false e)) fun rt5 =>
     let live := [rt5, rt4, rt3, rt2, rt1, capp, 1#64]
     cAdopt (lkIndPreK 38 Γext Ψ ro) "lk_expr_infer_implicit" [i64, i64, i32] (rt, rt5, 1#32, ())
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt live (exitOut false e))
       fun recTy =>
     cTryE (lkIndPreK 38 Γext Ψ ro) "lean__add_inductive_fn__mk_rec_rules" ty6
       (rt, self, BitVec.ofNat 64 d, cs, minors, midx, ())
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt (recTy :: live)
         (exitOut false e)) fun rules =>
     mIndAt self (BitVec.ofNat 64 d) fun it => cIndName (lkIndPreK 38 Γext Ψ ro) it fun inm =>
     cMkRecNm (lkIndPreK 38 Γext Ψ ro) rt inm
       (fun e => Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt (rules :: recTy :: live)
         (exitOut false e)) fun rnm =>
     lkAddIndDeclRecsTail (lkIndPreK 38 Γext Ψ ro) rt self cs minors all recLps (BitVec.ofNat 64 d)
       flags rnm rules recTy live exitOut
       (fun mx => Knext mx ∧
         LkIndStage11LoopInv den lkenv0 env envPtr self lps np n9 tys vd (d + 1) mx)) m
  exit_clean : ∀ {cs minors all recLps midx : BitVec 64} {m : Mem 64} {K : Mem 64 → Prop},
    LkIndStage11LoopInv den lkenv0 env envPtr self lps np n9 tys vd tys.length m →
    (cFree (lkIndPreK 38 Γext Ψ ro) rt midx <|
     Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [recLps, all] <|
     cVecDel (lkIndPreK 38 Γext Ψ ro) rt minors <|
     cVecDel (lkIndPreK 38 Γext Ψ ro) rt cs K) m →
    (cFree (lkIndPreK 38 Γext Ψ ro) rt midx <|
     Env.InductiveWp6.cDecs (lkIndPreK 38 Γext Ψ ro) rt [recLps, all] <|
     cVecDel (lkIndPreK 38 Γext Ψ ro) rt minors <|
     cVecDel (lkIndPreK 38 Γext Ψ ro) rt cs fun m' => K m' ∧ InvPost m') m

/-- Inductive compiled loop walker for Stage 11 (`lkAddIndDeclRecsLoop`): pins `self + 176#64 =
tys.length` at every iteration, walks `d = 0 .. tys.length - 1`, and proves `d = tys.length` at
exit! -/
theorem sfIndStage11_declRecsLoop_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self cs minors all recLps midx : BitVec 64} {flags : BitVec 32}
    {lps : List LkName} {np n9 : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage11LoopCtx Γext Ψ ro den lkenv0 env rt envPtr self lps np n9 tys vd
      InvPre InvPost) :
    ∀ {n d : Nat} {m : Mem 64} {Q : Post tyExpV},
      LkIndStage11LoopInv den lkenv0 env envPtr self lps np n9 tys vd d m →
      lkAddIndDeclRecsLoop (lkIndPreK 38 Γext Ψ ro) rt self cs minors all recLps midx flags Q n
        (BitVec.ofNat 64 d) m →
      lkAddIndDeclRecsLoop (lkIndPreK 38 Γext Ψ ro) rt self cs minors all recLps midx flags
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m')) n
        (BitVec.ofNat 64 d) m := by
  rcases ctx with ⟨_, hIter, hExit⟩
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact False.elim h
  | succ n ih =>
    intro d m Q hInv hL
    dsimp only [lkAddIndDeclRecsLoop] at hL ⊢
    rcases hInv with ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩
    refine wp6_mRd64_pin hmSz hL fun h0 => ?_
    by_cases hlt : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 tys.length) = false
    · rw [ite_eq_left hlt] at h0 ⊢
      have hge := bv64_ult_false_ge_s11 hlt
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at hge
      have hdEq : d = tys.length := by omega
      subst hdEq
      exact wp6_cCall0_mono (hExit ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩ h0) fun _ h1 =>
        wp6_cDecs_mono h1 fun _ h2 => wp6_cVecDel_mono h2 fun _ h3 =>
        wp6_cVecDel_mono h3 fun _ ⟨hq, hp⟩ => ⟨hq, fun _ => hp⟩
    · rw [ite_eq_right hlt] at h0 ⊢
      have hltT : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 tys.length) = true := by
        cases h : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 tys.length)
        · exact absurd h hlt
        · rfl
      have hdLt := bv64_ult_true_lt_s11 hltT
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at hdLt
      have hAdd : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) :=
        bv64_ofNat_add1_s11 (by omega)
      rw [hAdd] at h0 ⊢
      have h1 := hIter hdLt ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩ h0
      exact wp6_mRd64_lift h1 fun _ _ a1 => wp6_mRd64_lift a1 fun _ _ a2 =>
        wp6_mVecSzDOff_lift a2 fun _ _ a3 =>
        wp6_cAdopt_mono a3 (fun _ _ hx => hx) fun _ _ a4 =>
        wp6_mRd64_lift a4 fun _ _ a5 => wp6_cCall0_mono a5 fun _ a6 =>
        wp6_mRd64_lift a6 fun _ _ a7 =>
        wp6_cAdopt_mono a7 (fun _ _ hx => hx) fun _ _ a8 =>
        wp6_mRd64_lift a8 fun _ _ a9 => wp6_mWr64_lift a9 fun _ a10 =>
        wp6_cMkBind_mono a10 (fun _ _ hx => hx) fun _ _ a11 =>
        wp6_mVecSzDOff_lift a11 fun _ _ a12 =>
        wp6_cMkBind_mono a12 (fun _ _ hx => hx) fun _ _ a13 =>
        wp6_mVecSzD_lift a13 fun _ _ a14 =>
        wp6_cMkBind_mono a14 (fun _ _ hx => hx) fun _ _ a15 =>
        wp6_mVecSzD_lift a15 fun _ _ a16 =>
        wp6_cMkBind_mono a16 (fun _ _ hx => hx) fun _ _ a17 =>
        wp6_mVecSzDOff_lift a17 fun _ _ a18 =>
        wp6_cMkBind_mono a18 (fun _ _ hx => hx) fun _ _ a19 =>
        wp6_cAdopt_mono a19 (fun _ _ hx => hx) fun _ _ a20 =>
        wp6_cTryE_mono a20 (fun _ _ hx => hx) fun _ _ a21 =>
        wp6_mArrAt_lift a21 fun _ a22 => wp6_cCall1_mono (b := i64) a22 fun _ _ a23 =>
        wp6_cAdopt_mono a23 (fun _ _ hx => hx) fun _ _ a24 =>
        declRecsTail_kmono_s11 (fun _ ⟨hNextL, hNextI⟩ => ih hNextI hNextL) a24

/-- **Stage 11 `ok = true` Heap-Denotation Discharger (`sfIndStage11_declareRecs_ok_sem`)**:
discharges `LkIndLoopOkSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))` via
`sfIndStage11_declRecsLoop_sem`! -/
theorem sfIndStage11_declareRecs_ok_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n9 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage11LoopCtx Γext Ψ ro den lkenv0 env rt envPtr self lps np n9 tys vd
      InvPre InvPost) :
    LkIndLoopOkSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
      rt self InvPre InvPost := by
  rcases ctx with ⟨hPre, hIter, hExit⟩
  intro m Q hInv hSpec
  have h1 := hPre hInv hSpec
  dsimp only [lkAddIndDeclRecsSpec]
  exact wp6_cAdopt_mono h1 (fun _ _ hx => hx) fun _ _ a1 =>
    wp6_cAdopt_mono a1 (fun _ _ hx => hx) fun _ _ a2 =>
    wp6_cTryV_mono a2 (fun _ _ hx => hx) fun _ a3 =>
    wp6_cTryV_mono a3 (fun _ _ hx => hx) fun _ a4 =>
    wp6_cAdopt_mono a4 (fun _ _ hx => hx) fun _ _ a5 =>
    wp6_cAdopt_mono a5 (fun _ _ hx => hx) fun _ _ a6 =>
    wp6_cAdopt_mono a6 (fun _ _ hx => hx) fun _ _ a7 =>
    wp6_mWr64_lift a7 fun _ a8 =>
    wp6_mRd32_lift a8 fun _ _ a9 => wp6_mRd32_lift a9 fun _ _ ⟨hInv0, n, hL⟩ =>
      ⟨n, sfIndStage11_declRecsLoop_sem ⟨hPre, hIter, hExit⟩ (d := 0) hInv0 hL⟩

/-- **Stage 11 Full Compiled Stage Discharger (`sfIndStage11_declareRecs_stage_sem`)**:
upgrades `sfIndStage11_declareRecs_ok_sem` via `MR 108`'s `sfIndStage11_declareRecs_compiled` into
full `LkIndLoopStageSpec` (with unconditional `ok = false → err ≠ 0#32`). -/
theorem sfIndStage11_declareRecs_stage_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    (hΨm : CodeSpecMono (Ψ ro))
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n9 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage11LoopCtx Γext Ψ ro den lkenv0 env rt envPtr self lps np n9 tys vd
      InvPre InvPost) :
    LkIndLoopStageSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
      rt self InvPre InvPost :=
  sfIndStage11_declareRecs_compiled hΨm (sfIndStage11_declareRecs_ok_sem ctx)

/-! ## 2. Stage 12 Compiled Recursor Type & Reduction Checker (`lkIndPreK 39`) -/

/-- Stage-12 loop invariant holding after checking the first `d` recursors (`0 ≤ d ≤ tys.length`):
preserves `lkenv11` (`den.denEnv m envPtr lkenv11`) and `self + 240/248` (`LkIndTrackedNamesState`)
for Stage 13 while accumulating `TrConstVal` on every checked recursor `j < d`! -/
@[expose] def LkIndStage12LoopInv (den : Env.InductiveCicBridge.LkHeapDen)
    (lkenv11 : LkEnv) (env : Spec.VEnv) (envPtr self : BitVec 64) (n11 : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl) (d : Nat) (m : Mem 64) : Prop :=
  d ≤ tys.length ∧ tys.length < 2 ^ 64 ∧
  (∃ Rsz, (cell64 (self + 176#64) (BitVec.ofNat 64 tys.length) ⋆ Rsz) m) ∧
  LkIndTrackedNamesState self n11 m ∧
  den.denEnv m envPtr lkenv11 ∧
  ∀ (j : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
    j < d → tys[j]? = some lkIt → vd.types[j]? = some vIt →
    ∃ rv : LkRecursorVal,
      lkenv11.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
      TrConstVal (vd.addInduct env) lkenv11 rv.toConstantVal ⟨vd.recUvars, vd.recTypeExpr j vIt⟩

/-- Compiled Stage-12 constructor-reduction check loop walker (`lkAddIndChkRecCtorLoop`): threads
any per-constructor invariant `InvC` across every constructor check (`cInfer`/`cWhnf`/`cDefEq`)! -/
theorem sfIndStage12_chkRecCtorLoop_sem {Γc : Env} {rt self recPre : BitVec 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {K1 K2 : Mem 64 → Prop}
    {InvC : BitVec 64 → Mem 64 → Prop}
    (hDone : ∀ {cs m}, (cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64) → InvC cs m → K1 m → K2 m)
    (hStep : ∀ {cs m} {Knext : BitVec 64 → Mem 64 → Prop},
      ¬ (cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64) → InvC cs m →
      (cListHead Γc cs fun cnstr => cCtorName Γc cnstr fun cnm =>
       mLctxEnter Γc (self + 48#64) fun sh sn =>
       let errG e := mLctxExit Γc rt (self + 48#64) sh sn (onErr e)
       cNewVec Γc rt errG fun bu => let errB e := cVecDel Γc rt bu (errG e)
       cCtorType Γc cnstr fun cty => cInc Γc cty fun m1 =>
         ∃ np : Nat, lkAddIndChkRecPiLoop Γc rt self bu
           (fun e tCur => Env.InductiveWp6.cDec Γc rt tCur (errB e))
           (fun tEnd => lkAddIndChkRecCtorTail Γc rt self recPre cnm bu tEnd cs
             (fun e => Env.InductiveWp6.cDec Γc rt tEnd (errB e))
             (fun csNxt => Env.InductiveWp6.cDec Γc rt tEnd <| cVecDel Γc rt bu <|
               mLctxExit Γc rt (self + 48#64) sh sn (Knext csNxt)))
           np cty 0#64 m1) m →
      (cListHead Γc cs fun cnstr => cCtorName Γc cnstr fun cnm =>
       mLctxEnter Γc (self + 48#64) fun sh sn =>
       let errG e := mLctxExit Γc rt (self + 48#64) sh sn (onErr e)
       cNewVec Γc rt errG fun bu => let errB e := cVecDel Γc rt bu (errG e)
       cCtorType Γc cnstr fun cty => cInc Γc cty fun m1 =>
         ∃ np : Nat, lkAddIndChkRecPiLoop Γc rt self bu
           (fun e tCur => Env.InductiveWp6.cDec Γc rt tCur (errB e))
           (fun tEnd => lkAddIndChkRecCtorTail Γc rt self recPre cnm bu tEnd cs
             (fun e => Env.InductiveWp6.cDec Γc rt tEnd (errB e))
             (fun csNxt => Env.InductiveWp6.cDec Γc rt tEnd <| cVecDel Γc rt bu <|
               mLctxExit Γc rt (self + 48#64) sh sn
                 (fun mx => Knext csNxt mx ∧ InvC csNxt mx)))
           np cty 0#64 m1) m) :
    ∀ {nc : Nat} {cs : BitVec 64} {m : Mem 64},
      InvC cs m →
      lkAddIndChkRecCtorLoop Γc rt self recPre onErr K1 nc cs m →
      lkAddIndChkRecCtorLoop Γc rt self recPre onErr K2 nc cs m := by
  intro nc
  induction nc with
  | zero => intro _ _ _ h; exact False.elim h
  | succ _ ih =>
    intro cs m hInv hL
    dsimp only [lkAddIndChkRecCtorLoop] at hL ⊢
    by_cases hnil : cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hnil] at hL ⊢; exact hDone hnil hInv hL
    · rw [ite_eq_right hnil] at hL ⊢
      have h1 := hStep hnil hInv hL
      exact wp6_cCall1_mono (b := i64) h1 fun _ _ a1 =>
        wp6_cCall1_mono (b := i64) a1 fun _ _ a2 =>
        wp6_mLctxEnter_mono a2 fun _ _ _ a3 =>
        wp6_cAdopt_mono a3 (fun _ _ hx => hx) fun _ _ a4 =>
        wp6_cCall1_mono (b := i64) a4 fun _ _ a5 =>
        wp6_cCall0_mono a5 fun _ ⟨np, hPi⟩ =>
          ⟨np, chkRecPiLoop_kmono_s12 (fun _ _ hT =>
            chkRecCtorTail_kmono_s12 (fun _ _ hD =>
              wp6_cDec_mono hD fun _ hV => wp6_cVecDel_mono hV fun _ hE =>
                wp6_mLctxExit_mono hE fun _ ⟨hNextL, hNextI⟩ => ih hNextI hNextL) hT) hPi⟩

/-- Per-iteration semantic bundle for compiled Stage 12 (`lkAddIndChkRecsSpec` on
`lkIndPreK 39`): couples the setup preamble (`collect_Cs`, `collect_minor_premises`,
`get_rec_lparams`, `get_rec_levels`), each inductive recursor check (`lk_env_find_rt` + `tc_check`
+ `lkAddIndChkRecCtorLoop`), and the cleanup exit preparing `self + 240/248` for Stage 13! -/
structure SfIndStage12LoopCtx (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (lkenv11 : LkEnv) (env : Spec.VEnv)
    (rt envPtr self : BitVec 64) (n11 : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (InvPre InvPost : Mem 64 → Prop) : Prop where
  preamble : ∀ {m : Mem 64} {Q : Post tyExpV},
    InvPre m →
    lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro) (rt, self, ()) m Q (fun _ _ _ _ => False) →
    (cNewVec (lkIndPreK 39 Γext Ψ ro) rt
      (fun e m' => Q (false, e, ()) m' ∧ (false = true → InvPost m')) fun cs =>
    cNewVec (lkIndPreK 39 Γext Ψ ro) rt
      (fun e => cVecDel (lkIndPreK 39 Γext Ψ ro) rt cs fun m' =>
        Q (false, e, ()) m' ∧ (false = true → InvPost m')) fun minors =>
    let cl2 e := cVecDel (lkIndPreK 39 Γext Ψ ro) rt minors <|
      cVecDel (lkIndPreK 39 Γext Ψ ro) rt cs fun m' =>
        Q (false, e, ()) m' ∧ (false = true → InvPost m')
    cTryV (lkIndPreK 39 Γext Ψ ro) "lean__add_inductive_fn__collect_Cs" ty3
      (rt, self, cs, ()) cl2 <|
    cTryV (lkIndPreK 39 Γext Ψ ro) "lean__add_inductive_fn__collect_minor_premises" ty3
      (rt, self, minors, ()) cl2 <|
    cAdopt (lkIndPreK 39 Γext Ψ ro) "lk_ind_get_rec_lparams" ty1 (self, ()) cl2 fun recLps =>
    cAdopt (lkIndPreK 39 Γext Ψ ro) "lk_ind_get_rec_levels" ty1 (self, ())
      (fun e => Env.InductiveWp6.cDec (lkIndPreK 39 Γext Ψ ro) rt recLps (cl2 e))
    fun recLvls m1 =>
      LkIndStage12LoopInv den lkenv11 env envPtr self n11 tys vd 0 m1 ∧
      ∃ n : Nat, lkAddIndChkRecIndLoop (lkIndPreK 39 Γext Ψ ro) rt self cs minors recLps recLvls
        Q n 0#64 m1) m
  iter_step : ∀ {cs minors recLps recLvls : BitVec 64} {d : Nat} {m : Mem 64}
      {Q : Post tyExpV} {Knext : Mem 64 → Prop},
    d < tys.length →
    LkIndStage12LoopInv den lkenv11 env envPtr self n11 tys vd d m →
    (let exitOut (ok : Bool) (e : BitVec 32) :=
       Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt [recLvls, recLps] <|
       cVecDel (lkIndPreK 39 Γext Ψ ro) rt minors <|
       cVecDel (lkIndPreK 39 Γext Ψ ro) rt cs fun m' => Q (ok, e, ()) m'
     mIndAt self (BitVec.ofNat 64 d) fun it => cIndName (lkIndPreK 39 Γext Ψ ro) it fun inm =>
     cMkRecNm (lkIndPreK 39 Γext Ψ ro) rt inm (exitOut false) fun rnm =>
     let errR e := Env.InductiveWp6.cDec (lkIndPreK 39 Γext Ψ ro) rt rnm (exitOut false e)
     Env.InductiveWp6.mRd64 (self + 8#64) fun pool =>
     Env.InductiveWp6.mRd64 (self + 16#64) fun envP =>
     Env.InductiveWp6.cCall1 (lkIndPreK 39 Γext Ψ ro) "lk_env_find_rt" ty4 i64
       (rt, pool, envP, rnm, ()) fun recCi m1 =>
       if recCi = 0#64 then errR 15#32 m1
       else
         (Env.InductiveWp6.cCall1 (lkIndPreK 39 Γext Ψ ro) "lk_cinfo_type" ty1 i64 (recCi, ())
           fun rty =>
         cTryE (lkIndPreK 39 Γext Ψ ro) "lean__add_inductive_fn__tc_check" ty4
           (rt, self, rty, recLps, ()) (fun _ => errR 15#32) fun chkV =>
         let errC e := Env.InductiveWp6.cDec (lkIndPreK 39 Γext Ψ ro) rt chkV (errR e)
         cInc (lkIndPreK 39 Γext Ψ ro) rnm <| cInc (lkIndPreK 39 Γext Ψ ro) recLvls <|
         cMkConst (lkIndPreK 39 Γext Ψ ro) rt rnm recLvls errC fun rp0 =>
         mVecSzDOff self 192#64 200#64 fun pSz pD =>
         cAppN (lkIndPreK 39 Γext Ψ ro) rt rp0 pSz pD
           (fun e => Env.InductiveWp6.cDec (lkIndPreK 39 Γext Ψ ro) rt 1#64 (errC e)) fun rp1 =>
         cAppVecN (lkIndPreK 39 Γext Ψ ro) rt rp1 cs
           (fun e => Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt [1#64, 1#64] (errC e))
           fun rp2 =>
         cAppVecN (lkIndPreK 39 Γext Ψ ro) rt rp2 minors
           (fun e => Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt [1#64, 1#64, 1#64]
             (errC e)) fun recPre =>
         let clP k := Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt
           [recPre, 1#64, 1#64, 1#64, chkV, rnm] k
         cIndCtors (lkIndPreK 39 Γext Ψ ro) it fun cs0 m2 =>
           ∃ nc : Nat, lkAddIndChkRecCtorLoop (lkIndPreK 39 Γext Ψ ro) rt self recPre
             (fun e => clP (exitOut false e)) (clP Knext) nc cs0 m2) m1) m →
    (let exitOut (ok : Bool) (e : BitVec 32) :=
       Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt [recLvls, recLps] <|
       cVecDel (lkIndPreK 39 Γext Ψ ro) rt minors <|
       cVecDel (lkIndPreK 39 Γext Ψ ro) rt cs fun m' =>
         Q (ok, e, ()) m' ∧ (ok = true → InvPost m')
     mIndAt self (BitVec.ofNat 64 d) fun it => cIndName (lkIndPreK 39 Γext Ψ ro) it fun inm =>
     cMkRecNm (lkIndPreK 39 Γext Ψ ro) rt inm (exitOut false) fun rnm =>
     let errR e := Env.InductiveWp6.cDec (lkIndPreK 39 Γext Ψ ro) rt rnm (exitOut false e)
     Env.InductiveWp6.mRd64 (self + 8#64) fun pool =>
     Env.InductiveWp6.mRd64 (self + 16#64) fun envP =>
     Env.InductiveWp6.cCall1 (lkIndPreK 39 Γext Ψ ro) "lk_env_find_rt" ty4 i64
       (rt, pool, envP, rnm, ()) fun recCi m1 =>
       if recCi = 0#64 then errR 15#32 m1
       else
         (Env.InductiveWp6.cCall1 (lkIndPreK 39 Γext Ψ ro) "lk_cinfo_type" ty1 i64 (recCi, ())
           fun rty =>
         cTryE (lkIndPreK 39 Γext Ψ ro) "lean__add_inductive_fn__tc_check" ty4
           (rt, self, rty, recLps, ()) (fun _ => errR 15#32) fun chkV =>
         let errC e := Env.InductiveWp6.cDec (lkIndPreK 39 Γext Ψ ro) rt chkV (errR e)
         cInc (lkIndPreK 39 Γext Ψ ro) rnm <| cInc (lkIndPreK 39 Γext Ψ ro) recLvls <|
         cMkConst (lkIndPreK 39 Γext Ψ ro) rt rnm recLvls errC fun rp0 =>
         mVecSzDOff self 192#64 200#64 fun pSz pD =>
         cAppN (lkIndPreK 39 Γext Ψ ro) rt rp0 pSz pD
           (fun e => Env.InductiveWp6.cDec (lkIndPreK 39 Γext Ψ ro) rt 1#64 (errC e)) fun rp1 =>
         cAppVecN (lkIndPreK 39 Γext Ψ ro) rt rp1 cs
           (fun e => Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt [1#64, 1#64] (errC e))
           fun rp2 =>
         cAppVecN (lkIndPreK 39 Γext Ψ ro) rt rp2 minors
           (fun e => Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt [1#64, 1#64, 1#64]
             (errC e)) fun recPre =>
         let clP k := Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt
           [recPre, 1#64, 1#64, 1#64, chkV, rnm] k
         cIndCtors (lkIndPreK 39 Γext Ψ ro) it fun cs0 m2 =>
           ∃ nc : Nat, lkAddIndChkRecCtorLoop (lkIndPreK 39 Γext Ψ ro) rt self recPre
             (fun e => clP (exitOut false e))
             (clP (fun mx => Knext mx ∧
               LkIndStage12LoopInv den lkenv11 env envPtr self n11 tys vd (d + 1) mx))
             nc cs0 m2) m1) m
  exit_clean : ∀ {cs minors recLps recLvls : BitVec 64} {m : Mem 64} {K : Mem 64 → Prop},
    LkIndStage12LoopInv den lkenv11 env envPtr self n11 tys vd tys.length m →
    (Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt [recLvls, recLps] <|
     cVecDel (lkIndPreK 39 Γext Ψ ro) rt minors <|
     cVecDel (lkIndPreK 39 Γext Ψ ro) rt cs K) m →
    (Env.InductiveWp6.cDecs (lkIndPreK 39 Γext Ψ ro) rt [recLvls, recLps] <|
     cVecDel (lkIndPreK 39 Γext Ψ ro) rt minors <|
     cVecDel (lkIndPreK 39 Γext Ψ ro) rt cs fun m' => K m' ∧ InvPost m') m

/-- Inductive compiled outer-loop walker for Stage 12 (`lkAddIndChkRecIndLoop`): pins
`self + 176#64 = tys.length` at every iteration, walks `d = 0 .. tys.length - 1`, and proves
`d = tys.length` at exit! -/
theorem sfIndStage12_chkRecIndLoop_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv11 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self cs minors recLps recLvls : BitVec 64} {n11 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage12LoopCtx Γext Ψ ro den lkenv11 env rt envPtr self n11 tys vd
      InvPre InvPost) :
    ∀ {n d : Nat} {m : Mem 64} {Q : Post tyExpV},
      LkIndStage12LoopInv den lkenv11 env envPtr self n11 tys vd d m →
      lkAddIndChkRecIndLoop (lkIndPreK 39 Γext Ψ ro) rt self cs minors recLps recLvls Q n
        (BitVec.ofNat 64 d) m →
      lkAddIndChkRecIndLoop (lkIndPreK 39 Γext Ψ ro) rt self cs minors recLps recLvls
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m')) n
        (BitVec.ofNat 64 d) m := by
  rcases ctx with ⟨_, hIter, hExit⟩
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact False.elim h
  | succ n ih =>
    intro d m Q hInv hL
    dsimp only [lkAddIndChkRecIndLoop] at hL ⊢
    rcases hInv with ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hDen, hChk⟩
    refine wp6_mRd64_pin hmSz hL fun h0 => ?_
    by_cases hlt : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 tys.length) = false
    · rw [ite_eq_left hlt] at h0 ⊢
      have hge := bv64_ult_false_ge_s11 hlt
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at hge
      have hdEq : d = tys.length := by omega
      subst hdEq
      exact wp6_cDecs_mono (hExit ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hDen, hChk⟩ h0) fun _ h1 =>
        wp6_cVecDel_mono h1 fun _ h2 => wp6_cVecDel_mono h2 fun _ ⟨hq, hp⟩ => ⟨hq, fun _ => hp⟩
    · rw [ite_eq_right hlt] at h0 ⊢
      have hltT : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 tys.length) = true := by
        cases h : (BitVec.ofNat 64 d).ult (BitVec.ofNat 64 tys.length)
        · exact absurd h hlt
        · rfl
      have hdLt := bv64_ult_true_lt_s11 hltT
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at hdLt
      have hAdd : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) :=
        bv64_ofNat_add1_s11 (by omega)
      rw [hAdd] at h0 ⊢
      have h1 := hIter hdLt ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hDen, hChk⟩ h0
      refine wp6_mArrAt_lift h1 fun _ a1 => wp6_cCall1_mono (b := i64) a1 fun _ _ a2 =>
        wp6_cAdopt_mono a2 (fun _ _ hx => hx) fun _ _ a3 =>
        wp6_mRd64_lift a3 fun _ _ a4 => wp6_mRd64_lift a4 fun _ _ a5 =>
        wp6_cCall1_mono (b := i64) a5 fun recCi _ a6 => ?_
      by_cases hci : recCi = 0#64
      · rw [ite_eq_left hci] at a6 ⊢; exact a6
      · rw [ite_eq_right hci] at a6 ⊢
        exact wp6_cCall1_mono (b := i64) a6 fun _ _ b1 =>
          wp6_cTryE_mono b1 (fun _ _ hx => hx) fun _ _ b2 =>
          wp6_cCall0_mono b2 fun _ b3 => wp6_cCall0_mono b3 fun _ b4 =>
          wp6_cAdopt_mono b4 (fun _ _ hx => hx) fun _ _ b5 =>
          wp6_mVecSzDOff_lift b5 fun _ _ b6 =>
          wp6_cAdopt_mono b6 (fun _ _ hx => hx) fun _ _ b7 =>
          wp6_mVecSzD_lift b7 fun _ _ b8 =>
          wp6_cAdopt_mono b8 (fun _ _ hx => hx) fun _ _ b9 =>
          wp6_mVecSzD_lift b9 fun _ _ b10 =>
          wp6_cAdopt_mono b10 (fun _ _ hx => hx) fun _ _ b11 =>
          wp6_cCall1_mono (b := i64) b11 fun _ _ ⟨nc, hC⟩ =>
            ⟨nc, sfIndStage12_chkRecCtorLoop_sem (InvC := fun _ _ => True)
              (fun _ _ hCl => wp6_cDecs_mono hCl fun _ ⟨hNextL, hNextI⟩ => ih hNextI hNextL)
              (fun _ _ h => wp6_cCall1_mono (b := i64) h fun _ _ c1 =>
                wp6_cCall1_mono (b := i64) c1 fun _ _ c2 =>
                wp6_mLctxEnter_mono c2 fun _ _ _ c3 =>
                wp6_cAdopt_mono c3 (fun _ _ hx => hx) fun _ _ c4 =>
                wp6_cCall1_mono (b := i64) c4 fun _ _ c5 =>
                wp6_cCall0_mono c5 fun _ ⟨np, hPi⟩ =>
                  ⟨np, chkRecPiLoop_kmono_s12 (fun _ _ hT =>
                    chkRecCtorTail_kmono_s12 (fun _ _ hD =>
                      wp6_cDec_mono hD fun _ hV => wp6_cVecDel_mono hV fun _ hE =>
                        wp6_mLctxExit_mono hE fun _ hk => ⟨hk, trivial⟩) hT) hPi⟩)
              trivial hC⟩

/-- **Stage 12 `ok = true` Heap-Denotation Discharger (`sfIndStage12_checkRecs_ok_sem`)**:
discharges `LkIndLoopOkSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))` via
`sfIndStage12_chkRecIndLoop_sem`! -/
theorem sfIndStage12_checkRecs_ok_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv11 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self : BitVec 64} {n11 : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage12LoopCtx Γext Ψ ro den lkenv11 env rt envPtr self n11 tys vd
      InvPre InvPost) :
    LkIndLoopOkSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
      rt self InvPre InvPost := by
  rcases ctx with ⟨hPre, hIter, hExit⟩
  intro m Q hInv hSpec
  have h1 := hPre hInv hSpec
  dsimp only [lkAddIndChkRecsSpec]
  exact wp6_cAdopt_mono h1 (fun _ _ hx => hx) fun _ _ a1 =>
    wp6_cAdopt_mono a1 (fun _ _ hx => hx) fun _ _ a2 =>
    wp6_cTryV_mono a2 (fun _ _ hx => hx) fun _ a3 =>
    wp6_cTryV_mono a3 (fun _ _ hx => hx) fun _ a4 =>
    wp6_cAdopt_mono a4 (fun _ _ hx => hx) fun _ _ a5 =>
    wp6_cAdopt_mono a5 (fun _ _ hx => hx) fun _ _ ⟨hInv0, n, hL⟩ =>
      ⟨n, sfIndStage12_chkRecIndLoop_sem ⟨hPre, hIter, hExit⟩ (d := 0) hInv0 hL⟩

/-- **Stage 12 Full Compiled Stage Discharger (`sfIndStage12_checkRecs_stage_sem`)**:
upgrades `sfIndStage12_checkRecs_ok_sem` via `MR 108`'s `sfIndStage12_checkRecs_compiled` into
full `LkIndLoopStageSpec` (with unconditional `ok = false → err ≠ 0#32`). -/
theorem sfIndStage12_checkRecs_stage_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv11 : LkEnv} {env : Spec.VEnv}
    {rt envPtr self : BitVec 64} {n11 : Nat} {tys : List LkInductiveType} {vd : VInductDecl}
    {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage12LoopCtx Γext Ψ ro den lkenv11 env rt envPtr self n11 tys vd
      InvPre InvPost) :
    LkIndLoopStageSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
      rt self InvPre InvPost :=
  sfIndStage12_checkRecs_compiled (sfIndStage12_checkRecs_ok_sem ctx)

end

/-! ## 3. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfIndStage11_recFlags_unpack
#assert_std3 sfIndStage11_bsKissat_recFlags
#assert_std3 sfIndStage11_mkRecRules_sem
#assert_std3 LkIndStage11LoopInv
#assert_std3 SfIndStage11LoopCtx
#assert_std3 sfIndStage11_declRecsLoop_sem
#assert_std3 sfIndStage11_declareRecs_ok_sem
#assert_std3 sfIndStage11_declareRecs_stage_sem
#assert_std3 LkIndStage12LoopInv
#assert_std3 sfIndStage12_chkRecCtorLoop_sem
#assert_std3 SfIndStage12LoopCtx
#assert_std3 sfIndStage12_chkRecIndLoop_sem
#assert_std3 sfIndStage12_checkRecs_ok_sem
#assert_std3 sfIndStage12_checkRecs_stage_sem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt1112
