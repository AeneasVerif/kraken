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
# Wave-E6 Late Inductive Loop Semantics: Stages 8 & 9 (`SingleFile/UnivIndLoopsSemLateSt89`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
`ok = true` heap-denotation semantic dischargers for compiled C0 inductive commit stages 8 and 9:

1. **Stage 8 (`lkAddIndDeclareTypesSpec` on `lkIndPreK 30`)**:
   - `sfIndStage8_flags_unpack`: exact 7-bit unpacking of `lkIndStage8Flags` matching
     `lkInductValFinishSpec` byte stores (`o + 56..62`) and `LkInductiveVal.Realizes`,
   - `sfIndStage8_bsKissat_flags_unpack`: exact 7-flag agreement across all 6 `bs_kissat` shapes
     (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq`),
   - `SfIndStage8LoopCtx`, `sfIndStage8_ctorNamesLoop_sem`, `sfIndStage8_typesLoop_sem`:
     parametric loop-context harness and inductive walkers over compiled `lkDeclIndTypesLoop` +
     `lkDeclIndCtorsLoop` + `lkDeclIndAfterCtors`, wiring `sfIndStage8_declareTypes_baseFlags_pin`
     (`Base.sfInd_addConstTracked_sem_step` is a standalone building block for instantiating
     `SfIndStage8LoopCtx.iter_step`),
   - `sfIndStage8_declareTypes_ok_sem` (`LkIndLoopOkSpec`) and `sfIndStage8_declareTypes_stage_sem`
     (`LkIndLoopStageSpec` via `sfIndStage8_declareTypes_compiled`).
2. **Stage 9 (`lkAddIndDeclareCtorsSpec` on `lkIndPreK 33`)**:
   - `lkExprPiArity`: pure leading-`∀` binder count of an `LkExpr`,
   - `sfIndStage9_arityLoop_sem`: walks compiled `lkDeclCtorsArityLoop`, proving exact `arity`
     accumulation (`arity = arity0 + BitVec.ofNat 64 (lkExprPiArity e)`),
   - `SfIndStage9LoopCtx`, `sfIndStage9_ctorsInnerLoop_sem`, `sfIndStage9_ctorsOuterLoop_sem`:
     parametric loop-context harness and inductive walkers over compiled `lkDeclCtorsOuterLoop` +
     `lkDeclCtorsInnerLoop` + `lkDeclCtorsAfterArity` (`Base.sfInd_addConstTracked_sem_step` is a
     standalone building block for instantiating `SfIndStage9LoopCtx.inner_step`),
   - `sfIndStage9_declareCtors_ok_sem` (`LkIndLoopOkSpec`) and `sfIndStage9_declareCtors_stage_sem`
     (`LkIndLoopStageSpec` via `sfIndStage9_declareCtors_compiled`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt89

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Early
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
    throwError "SingleFile.UnivIndLoopsSemLateSt89 leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

private theorem bv8_eq_of_bit0_mask {x y : BitVec 8}
    (h0 : x.getLsbD 0 = y.getLsbD 0)
    (hx : ∀ i, 1 ≤ i → i < 8 → x.getLsbD i = false)
    (hy : ∀ i, 1 ≤ i → i < 8 → y.getLsbD i = false) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => exact h0
  | succ k => rw [hx (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) hi,
                  hy (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) hi]

private theorem nat_testBit_one_of_pos {i : Nat} (h1 : 1 ≤ i) : Nat.testBit 1 i = false := by
  cases i with
  | zero => omega
  | succ k => simp [Nat.testBit_succ]

private theorem bv32_bit_and1_setWidth8 (v : BitVec 32) :
    ∀ i, 1 ≤ i → i < 8 → ((v &&& 1#32).setWidth 8).getLsbD i = false := by
  intro i h1 hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  have h1b : (1#32 : BitVec 32).getLsbD i = false := by
    rw [BitVec.getLsbD_ofNat]; simp [nat_testBit_one_of_pos h1]
  rw [h1b, Bool.and_false]

private theorem bv8_bit_and1 (v : BitVec 8) :
    ∀ i, 1 ≤ i → (v &&& 1#8).getLsbD i = false := by
  intro i h1
  simp only [BitVec.getLsbD_and]
  have h1b : (1#8 : BitVec 8).getLsbD i = false := by
    rw [BitVec.getLsbD_ofNat]; simp [nat_testBit_one_of_pos h1]
  rw [h1b, Bool.and_false]

private theorem bv64_ult_false_ge {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  rw [BitVec.ult, decide_eq_false_iff_not] at h; omega

private theorem bv64_ult_true_lt {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  rw [BitVec.ult, decide_eq_true_eq] at h; exact h

private theorem bv64_ofNat_add1_s89 {n : Nat} (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt h]

private theorem lkDeclIndCtorsLoop_kmono_s89 {Γc : Env} {rt all cnVec : BitVec 64}
    {Q : Post tyExpV} {K1 K2 : Mem 64 → Prop} (hK : ∀ m, K1 m → K2 m) :
    ∀ {nc : Nat} {cs : BitVec 64} {m : Mem 64},
      lkDeclIndCtorsLoop Γc rt all cnVec Q K1 nc cs m →
      lkDeclIndCtorsLoop Γc rt all cnVec Q K2 nc cs m
  | 0, _, _, ⟨he, hk⟩ => ⟨he, hK _ hk⟩
  | _ + 1, _, _, ⟨hne, hns, hb⟩ =>
    ⟨hne, hns, wp5_cCall1_mono (b := i64) hb fun _ _ u1 =>
      wp5_cCall1_mono (b := i64) u1 fun _ _ u2 =>
      wp5_cCall1_mono (b := i32) u2 fun okP _ u3 => by
        by_cases ho : okP = 0#32
        · rw [ite_eq_left ho] at u3 ⊢; exact u3
        · rw [ite_eq_right ho] at u3 ⊢
          exact wp5_cCall1_mono (b := i64) u3 fun _ _ u4 => lkDeclIndCtorsLoop_kmono_s89 hK u4⟩

private theorem lkDeclCtorsArityLoop_kmono_s89 {Γc : Env}
    {K1 K2 : BitVec 64 → Mem 64 → Prop} (hK : ∀ a m, K1 a m → K2 a m) :
    ∀ {na : Nat} {c a : BitVec 64} {m : Mem 64},
      lkDeclCtorsArityLoop Γc K1 na c a m → lkDeclCtorsArityLoop Γc K2 na c a m
  | 0, _, _, _, h => by
    dsimp only [lkDeclCtorsArityLoop] at h ⊢
    exact wp5_cTag_mono h fun _ _ ⟨ht, hk⟩ => ⟨ht, hK _ _ hk⟩
  | _ + 1, _, _, _, h => by
    dsimp only [lkDeclCtorsArityLoop] at h ⊢
    exact wp5_cTag_mono h fun _ _ ⟨ht, hg⟩ =>
      ⟨ht, wp5_cGet_mono hg fun _ _ hr => lkDeclCtorsArityLoop_kmono_s89 hK hr⟩

private theorem lkDeclCtorsAfterArity_kmono_s89 {Γc : Env}
    {rt self indNm cs cidx nm ty arity : BitVec 64} {Q : Post tyExpV}
    {K1 K2 : BitVec 64 → Mem 64 → Prop} (hK : ∀ nxt m, K1 nxt m → K2 nxt m) {m : Mem 64}
    (hA : lkDeclCtorsAfterArity Γc rt self indNm cs cidx nm ty arity Q K1 m) :
    lkDeclCtorsAfterArity Γc rt self indNm cs cidx nm ty arity Q K2 m := by
  dsimp only [lkDeclCtorsAfterArity] at hA ⊢
  refine wp5_mRd_lift hA fun np _ ha1 => ?_
  by_cases har : arity.ult np = true
  · rw [ite_eq_left har] at ha1 ⊢; exact ha1
  · rw [ite_eq_right har] at ha1 ⊢
    refine wp5_mRd_lift ha1 fun _ _ hb1 => wp5_mRd_lift hb1 fun _ _ hb2 =>
      wp5_mRd_lift hb2 fun _ _ hb3 =>
      wp5_cCall1_mono (b := i32) hb3 fun cont _ hb4 => ?_
    by_cases hc : cont ≠ 0#32
    · rw [ite_eq_left hc] at hb4 ⊢; exact hb4
    · rw [ite_eq_right hc] at hb4 ⊢
      refine wp5_mRd_lift hb4 fun _ _ hc1 => wp5_cInc_mono hc1 fun _ hc2 =>
        wp5_cInc_mono hc2 fun _ hc3 => wp5_mRd_lift hc3 fun _ _ hc4 =>
        wp5_cInc_mono hc4 fun _ hc5 =>
        wp5_cCall1_mono (b := i64) hc5 fun cval _ hc6 => ?_
      by_cases hcv : cval = 0#64
      · rw [ite_eq_left hcv] at hc6 ⊢; exact hc6
      · rw [ite_eq_right hcv] at hc6 ⊢
        refine wp5_cInc_mono hc6 fun _ hd1 => wp5_cCall1_mono (b := i64) hd1 fun _ _ hd2 =>
          wp5_mRd_lift hd2 fun _ _ hd3 => wp5_cCall1_mono (b := i64) hd3 fun _ _ hd4 =>
          wp5_cCall1_mono (b := i64) hd4 fun _ _ hd5 =>
          wp5_cCall1_mono (b := i64) hd5 fun ctorv _ hd6 => ?_
        by_cases hct : ctorv = 0#64
        · rw [ite_eq_left hct] at hd6 ⊢; exact hd6
        · rw [ite_eq_right hct] at hd6 ⊢
          refine wp5_mRd_lift hd6 fun _ _ he1 =>
            wp5_cCall1_mono (b := i64) he1 fun _ _ he2 =>
            wp5_cCall1_mono (b := i64) he2 fun ci _ he3 => ?_
          by_cases hci : ci = 0#64
          · rw [ite_eq_left hci] at he3 ⊢; exact he3
          · rw [ite_eq_right hci] at he3 ⊢
            refine wp5_cCall_mono he3 fun ⟨okT, _, ⟨⟩⟩ _ he4 => ?_
            cases okT
            · simp only [↓reduceIte] at he4 ⊢; exact he4
            · simp only [Bool.true_eq_false, ↓reduceIte] at he4 ⊢
              exact wp5_cCall1_mono (b := i64) he4 fun _ _ hf1 =>
                wp5_cDec_mono hf1 fun _ hf2 => wp5_cDecN_mono hf2 fun _ hk => hK _ _ hk

public section

/-! ## 1. Stage 8 Exact 7-Bit Flag Unpacking & Compiled Walker (`lkIndPreK 30`) -/

/-- Exact 7-bit unpacking of `lkIndStage8Flags` matching `lkInductValFinishSpec`'s 7 byte writes
at `o + 56..62` and `LkInductiveVal.Realizes`! -/
theorem sfIndStage8_flags_unpack (rec : Bool) (isU imp kt le : BitVec 32) (hp he : BitVec 8) :
    let fl := lkIndStage8Flags (if rec then 1#32 else 0#32) isU imp kt le hp he
    (fl &&& 1#32).setWidth 8 = (if rec then 1#8 else 0#8) ∧
    ((fl >>> 1#32) &&& 1#32).setWidth 8 = (isU &&& 1#32).setWidth 8 ∧
    ((fl >>> 2#32) &&& 1#32).setWidth 8 = (imp &&& 1#32).setWidth 8 ∧
    ((fl >>> 3#32) &&& 1#32).setWidth 8 = (kt &&& 1#32).setWidth 8 ∧
    ((fl >>> 4#32) &&& 1#32).setWidth 8 = (hp &&& 1#8) ∧
    ((fl >>> 5#32) &&& 1#32).setWidth 8 = (he &&& 1#8) ∧
    ((fl >>> 6#32) &&& 1#32).setWidth 8 = (le &&& 1#32).setWidth 8 := by
  dsimp only [lkIndStage8Flags]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply bv8_eq_of_bit0_mask _ (bv32_bit_and1_setWidth8 _)
    · intro i h1 _; cases rec <;> simp [BitVec.getLsbD_ofNat, nat_testBit_one_of_pos h1]
    · cases rec <;> simp
  · apply bv8_eq_of_bit0_mask _ (bv32_bit_and1_setWidth8 _) (bv32_bit_and1_setWidth8 _)
    cases rec <;> simp
  · apply bv8_eq_of_bit0_mask _ (bv32_bit_and1_setWidth8 _) (bv32_bit_and1_setWidth8 _)
    cases rec <;> simp
  · apply bv8_eq_of_bit0_mask _ (bv32_bit_and1_setWidth8 _) (bv32_bit_and1_setWidth8 _)
    cases rec <;> simp
  · apply bv8_eq_of_bit0_mask _ (bv32_bit_and1_setWidth8 _) (fun i h1 _ => bv8_bit_and1 _ i h1)
    cases rec <;> simp
  · apply bv8_eq_of_bit0_mask _ (bv32_bit_and1_setWidth8 _) (fun i h1 _ => bv8_bit_and1 _ i h1)
    cases rec <;> simp
  · apply bv8_eq_of_bit0_mask _ (bv32_bit_and1_setWidth8 _) (bv32_bit_and1_setWidth8 _)
    cases rec <;> simp

/-- Exact Stage-8 7-bit flag agreement across all 6 `bs_kissat` inductive shapes (`False`, `Nat`,
`String`, `UInt64`, `ByteArray`, `Eq`). -/
theorem sfIndStage8_bsKissat_flags_unpack (s : BsKissatIndShape) :
    let md := bsKissatIndMeta s
    let fl := lkIndStage8Flags (if md.isRec then 1#32 else 0#32)
      md.isUnsafe md.isImpred md.isKTarget md.hasLargeElim md.hasProj md.hasEta
    fl = bsKissatIndShape_indValFlags s ∧
    (fl &&& 1#32).setWidth 8 = (if md.isRec then 1#8 else 0#8) ∧
    ((fl >>> 1#32) &&& 1#32).setWidth 8 = 0#8 ∧
    ((fl >>> 2#32) &&& 1#32).setWidth 8 = md.isImpred.setWidth 8 ∧
    ((fl >>> 3#32) &&& 1#32).setWidth 8 = md.isKTarget.setWidth 8 ∧
    ((fl >>> 4#32) &&& 1#32).setWidth 8 = md.hasProj ∧
    ((fl >>> 5#32) &&& 1#32).setWidth 8 = md.hasEta ∧
    ((fl >>> 6#32) &&& 1#32).setWidth 8 = md.hasLargeElim.setWidth 8 := by
  cases s <;> decide

/-- Stage-8 loop invariant holding after declaring the first `idx` inductive types (`0 ≤ idx ≤
tys.length`): exact `LkIndAddedDomain` with `.inductInfo` entries + tracked added-names count in
`self + 240/248` + pinned `self + 176#64 = tys.length`! -/
@[expose] def LkIndStage8LoopInv (den : Env.InductiveCicBridge.LkHeapDen)
    (lkenv0 : LkEnv) (envPtr self : BitVec 64) (lps : List LkName) (np n0 : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl)
    (idx : Nat) (m : Mem 64) : Prop :=
  idx ≤ tys.length ∧ tys.length < 2 ^ 64 ∧
  (∃ Rsz, (cell64 (self + 176#64) (BitVec.ofNat 64 tys.length) ⋆ Rsz) m) ∧
  LkIndTrackedNamesState self (n0 + idx) m ∧
  ∃ (lkenvCur : LkEnv) (added : List (LkName × LkConstInfo)),
    den.denEnv m envPtr lkenvCur ∧
    LkIndAddedDomain lkenv0 lkenvCur added ∧
    (∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
      d < idx → tys[d]? = some lkIt → vd.types[d]? = some vIt →
      LkIndStage8Entry lkenvCur lps np tys vd lkIt vIt) ∧
    (∀ p ∈ added, ∃ (d : Nat) (lkIt : LkInductiveType) (iv : LkInductiveVal),
      d < idx ∧ tys[d]? = some lkIt ∧ p.1 = lkIt.name ∧ p.2 = .inductInfo iv)

/-- Compiled Stage-8 constructor-name collector walker (`lkDeclIndCtorsLoop`): preserves any
loop-body state invariant `InvC` across every constructor name push into `cnVec` until the
constructor list terminates (`cs = 0#64 ∨ isTaggedScalar cs = true`). -/
theorem sfIndStage8_ctorNamesLoop_sem {Γc : Env} {rt all cnVec : BitVec 64}
    {Q : Post tyExpV} {K : Mem 64 → Prop} {InvC : BitVec 64 → Mem 64 → Prop}
    (hStep : ∀ {cs m0 Knext},
      InvC cs m0 → cs ≠ 0#64 → isTaggedScalar cs = false →
      (Env.InductiveWp5.cCall1 Γc "lk_list_head" ty1 i64 (cs, ()) fun hd =>
       Env.InductiveWp5.cCall1 Γc "lk_ctor_decl_name" ty1 i64 (hd, ()) fun cnm =>
       Env.InductiveWp5.cCall1 Γc "lk_ind_objvec_push_borrowed" ty3 i32 (rt, cnVec, cnm, ())
         fun okP m1 =>
           if okP = 0#32 then
             cDelVec Γc rt cnVec
               (Env.InductiveWp5.cDec Γc rt all fun m2 => Q (false, 1#32, ()) m2) m1
           else
             Env.InductiveWp5.cCall1 Γc "lk_list_tail" ty1 i64 (cs, ()) Knext m1) m0 →
      (Env.InductiveWp5.cCall1 Γc "lk_list_head" ty1 i64 (cs, ()) fun hd =>
       Env.InductiveWp5.cCall1 Γc "lk_ctor_decl_name" ty1 i64 (hd, ()) fun cnm =>
       Env.InductiveWp5.cCall1 Γc "lk_ind_objvec_push_borrowed" ty3 i32 (rt, cnVec, cnm, ())
         fun okP m1 =>
           if okP = 0#32 then
             cDelVec Γc rt cnVec
               (Env.InductiveWp5.cDec Γc rt all fun m2 => Q (false, 1#32, ()) m2) m1
           else
             Env.InductiveWp5.cCall1 Γc "lk_list_tail" ty1 i64 (cs, ())
               (fun nxt m2 => Knext nxt m2 ∧ InvC nxt m2) m1) m0) :
    ∀ {nc : Nat} {cs : BitVec 64} {m : Mem 64},
      InvC cs m →
      lkDeclIndCtorsLoop Γc rt all cnVec Q K nc cs m →
      lkDeclIndCtorsLoop Γc rt all cnVec Q
        (fun m' => K m' ∧ ∃ csEnd, (csEnd = 0#64 ∨ isTaggedScalar csEnd = true) ∧ InvC csEnd m')
        nc cs m
  | 0, cs, _, hInv, ⟨hend, hk⟩ => ⟨hend, hk, cs, hend, hInv⟩
  | _ + 1, cs, _, hInv, ⟨hne, hns, hbody⟩ => by
    refine ⟨hne, hns, ?_⟩
    have h1 := hStep hInv hne hns hbody
    refine wp5_cCall1_mono (b := i64) h1 fun _ _ h2 =>
      wp5_cCall1_mono (b := i64) h2 fun _ _ h3 =>
      wp5_cCall1_mono (b := i32) h3 fun okP _ h4 => ?_
    by_cases hok0 : okP = 0#32
    · rw [ite_eq_left hok0] at h4 ⊢; exact h4
    · rw [ite_eq_right hok0] at h4 ⊢
      exact wp5_cCall1_mono (b := i64) h4 fun _ _ ⟨hnext, hInvNext⟩ =>
        sfIndStage8_ctorNamesLoop_sem hStep hInvNext hnext

/-- Per-iteration semantic bundle for compiled Stage 8 (`lkAddIndDeclareTypesSpec` on
`lkIndPreK 30`): couples `is_rec`, `lk_ind_all_names_list`, `baseFlags` cell pins, and each
`lkDeclIndTypesLoop` iteration (which adds `.inductInfo iv` via `add_const_tracked` and increments
the tracked added-names vector `self + 240/248`). -/
structure SfIndStage8LoopCtx (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (lkenv0 : LkEnv)
    (rt envPtr self : BitVec 64) (lps : List LkName) (np n0 : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl)
    (InvPre InvPost : Mem 64 → Prop) : Prop where
  isRec_step : ∀ {m K}, InvPre m →
    Env.InductiveWp5.cCall (lkIndPreK 30 Γext Ψ ro) "lean__add_inductive_fn__is_rec" ty2 tyExpB
      (rt, self, ()) K m →
    Env.InductiveWp5.cCall (lkIndPreK 30 Γext Ψ ro) "lean__add_inductive_fn__is_rec" ty2 tyExpB
      (rt, self, ())
      (fun (okR, rec, errR, ()) m1 => K (okR, rec, errR, ()) m1 ∧
        (okR = true → rec = vd.isRec ∧ InvPre m1)) m
  allNames_step : ∀ {m K}, InvPre m →
    Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_ind_all_names_list" ty1 i64
      (self, ()) K m →
    Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_ind_all_names_list" ty1 i64
      (self, ())
      (fun all m2 => K all m2 ∧
        (all ≠ 0#64 →
          ∃ (isU imp kt le : BitVec 32) (R1 R2 R3 R4 : Mem 64 → Prop),
            isU = 0#32 ∧ (kt ≠ 0#32 ↔ vd.isK = true) ∧ (le ≠ 0#32 ↔ vd.largeElim = true) ∧
            (cell (t := i32) (self + 88#64) isU ⋆ R1) m2 ∧
            (cell (t := i32) (self + 264#64) imp ⋆ R2) m2 ∧
            (cell (t := i32) (self + 124#64) kt ⋆ R3) m2 ∧
            (cell (t := i32) (self + 268#64) le ⋆ R4) m2 ∧
            LkIndStage8LoopInv den lkenv0 envPtr self lps np n0 tys vd 0 m2)) m
  iter_step : ∀ {all : BitVec 64} {bf : BitVec 32} {idx : Nat} {m : Mem 64}
      {Q : Post tyExpV} {Knext : Mem 64 → Prop},
    idx < tys.length →
    LkIndStage8LoopInv den lkenv0 envPtr self lps np n0 tys vd idx m →
    (mRd64 (self + 168#64) fun itData =>
     mRd64 (itData + BitVec.ofNat 64 idx * 8#64) fun it =>
     Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_indtype_name" ty1 i64 (it, ()) fun nm =>
     Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_indtype_type" ty1 i64 (it, ()) fun ty =>
     mRd64 (self + 8#64) fun pool => mRd64 (self + 16#64) fun env =>
     Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_env_contains" ty3 i32
       (pool, env, nm, ()) fun cont m1 =>
       if cont ≠ 0#32 then
         Env.InductiveWp5.cDec (lkIndPreK 30 Γext Ψ ro) rt all (fun m2 => Q (false, 4#32, ()) m2) m1
       else
         Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_ind_objvec_new" ty1 i64 (rt, ())
           (fun cnVec m2 =>
             if cnVec = 0#64 then
               Env.InductiveWp5.cDec (lkIndPreK 30 Γext Ψ ro) rt all
                 (fun m3 => Q (false, 1#32, ()) m3) m2
             else
               Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_indtype_ctors" ty1 i64
                 (it, ()) (fun cs0 =>
                   mFuel fun nc => lkDeclIndCtorsLoop (lkIndPreK 30 Γext Ψ ro) rt all cnVec Q
                     (lkDeclIndAfterCtors (lkIndPreK 30 Γext Ψ ro) rt self all cnVec nm ty
                       (BitVec.ofNat 64 idx) bf Q Knext)
                     nc cs0) m2) m1) m →
    (mRd64 (self + 168#64) fun itData =>
     mRd64 (itData + BitVec.ofNat 64 idx * 8#64) fun it =>
     Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_indtype_name" ty1 i64 (it, ()) fun nm =>
     Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_indtype_type" ty1 i64 (it, ()) fun ty =>
     mRd64 (self + 8#64) fun pool => mRd64 (self + 16#64) fun env =>
     Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_env_contains" ty3 i32
       (pool, env, nm, ()) fun cont m1 =>
       if cont ≠ 0#32 then
         Env.InductiveWp5.cDec (lkIndPreK 30 Γext Ψ ro) rt all
           (fun m2 => Q (false, 4#32, ()) m2 ∧ (false = true → InvPost m2)) m1
       else
         Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_ind_objvec_new" ty1 i64 (rt, ())
           (fun cnVec m2 =>
             if cnVec = 0#64 then
               Env.InductiveWp5.cDec (lkIndPreK 30 Γext Ψ ro) rt all
                 (fun m3 => Q (false, 1#32, ()) m3 ∧ (false = true → InvPost m3)) m2
             else
               Env.InductiveWp5.cCall1 (lkIndPreK 30 Γext Ψ ro) "lk_indtype_ctors" ty1 i64
                 (it, ()) (fun cs0 =>
                   mFuel fun nc => lkDeclIndCtorsLoop (lkIndPreK 30 Γext Ψ ro) rt all cnVec
                     (fun (ok, err, ()) mx => Q (ok, err, ()) mx ∧ (ok = true → InvPost mx))
                     (lkDeclIndAfterCtors (lkIndPreK 30 Γext Ψ ro) rt self all cnVec nm ty
                       (BitVec.ofNat 64 idx) bf
                       (fun (ok, err, ()) mx => Q (ok, err, ()) mx ∧ (ok = true → InvPost mx))
                       (fun mx => Knext mx ∧
                         LkIndStage8LoopInv den lkenv0 envPtr self lps np n0 tys vd (idx + 1) mx))
                     nc cs0) m2) m1) m
  decAll_exit : ∀ {all m} {K : Mem 64 → Prop},
    LkIndStage8LoopInv den lkenv0 envPtr self lps np n0 tys vd tys.length m →
    Env.InductiveWp5.cDec (lkIndPreK 30 Γext Ψ ro) rt all K m →
    Env.InductiveWp5.cDec (lkIndPreK 30 Γext Ψ ro) rt all
      (fun m' => K m' ∧ InvPost m') m

/-- Inductive compiled loop walker for Stage 8 (`lkDeclIndTypesLoop`): pins `self + 176#64 =
tys.length` at every guard, advances `idx ↦ idx + 1`, and proves `idx = tys.length` at exit! -/
theorem sfIndStage8_typesLoop_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv}
    {rt envPtr self all : BitVec 64} {bf : BitVec 32} {lps : List LkName} {np n0 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage8LoopCtx Γext Ψ ro den lkenv0 rt envPtr self lps np n0 tys vd InvPre InvPost) :
    ∀ {n idx : Nat} {m : Mem 64} {Q : Post tyExpV},
      LkIndStage8LoopInv den lkenv0 envPtr self lps np n0 tys vd idx m →
      lkDeclIndTypesLoop (lkIndPreK 30 Γext Ψ ro) rt self all bf Q n (BitVec.ofNat 64 idx) m →
      lkDeclIndTypesLoop (lkIndPreK 30 Γext Ψ ro) rt self all bf
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        n (BitVec.ofNat 64 idx) m
  | 0, idx, m, Q, hInv, hL => by
    rcases ctx with ⟨_, _, _, hDecAll⟩
    dsimp only [lkDeclIndTypesLoop] at hL ⊢
    rcases hInv with ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩
    refine wp5_mGuard64_lift hL fun hguard hDec => ?_
    obtain ⟨sz, R0, hm0, hge0⟩ := hguard
    have hszEq : sz = BitVec.ofNat 64 tys.length := sfLoopCell64_agree hm0 hmSz
    subst hszEq
    have hge : (BitVec.ofNat 64 tys.length).toNat ≤ (BitVec.ofNat 64 idx).toNat :=
      bv64_ult_false_ge hge0
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at hge
    have hidxEq : idx = tys.length := by omega
    subst hidxEq
    exact wp5_cDec_mono
      (hDecAll ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩ hDec)
      fun _ ⟨hq, hp⟩ => ⟨hq, fun _ => hp⟩
  | n + 1, idx, m, Q, hInv, hL => by
    rcases ctx with ⟨hIsRec, hAll, hIter, hDecAll⟩
    dsimp only [lkDeclIndTypesLoop] at hL ⊢
    rcases hInv with ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩
    refine wp5_mGuard64_lift hL fun hguard hBody => ?_
    obtain ⟨sz, R0, hm0, hlt0⟩ := hguard
    have hszEq : sz = BitVec.ofNat 64 tys.length := sfLoopCell64_agree hm0 hmSz
    subst hszEq
    have hlt : (BitVec.ofNat 64 idx).toNat < (BitVec.ofNat 64 tys.length).toNat :=
      bv64_ult_true_lt hlt0
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at hlt
    have hStep := hIter hlt ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩ hBody
    have hAdd : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) :=
      bv64_ofNat_add1_s89 (by omega)
    rw [hAdd] at hStep ⊢
    refine wp5_mRd_lift hStep fun _ _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
      wp5_cCall1_mono (b := i64) h2 fun nm _ h3 => wp5_cCall1_mono (b := i64) h3 fun ty _ h4 =>
      wp5_mRd_lift h4 fun _ _ h5 => wp5_mRd_lift h5 fun _ _ h6 =>
      wp5_cCall1_mono (b := i32) h6 fun cont _ h7 => ?_
    by_cases hc : cont ≠ 0#32
    · rw [ite_eq_left hc] at h7 ⊢; exact h7
    · rw [ite_eq_right hc] at h7 ⊢
      refine wp5_cCall1_mono (b := i64) h7 fun cnVec _ h8 => ?_
      by_cases hcn : cnVec = 0#64
      · rw [ite_eq_left hcn] at h8 ⊢; exact h8
      · rw [ite_eq_right hcn] at h8 ⊢
        refine wp5_cCall1_mono (b := i64) h8 fun _ _ h9 =>
          wp5_mFuel_lift h9 fun _ hCL => ?_
        refine lkDeclIndCtorsLoop_kmono_s89 (fun mx hA => ?_) hCL
        dsimp only [lkDeclIndAfterCtors] at hA ⊢
        refine wp5_mRd_lift hA fun _ _ ha1 => wp5_mRd_lift ha1 fun _ _ ha2 =>
          wp5_cCall1_mono (b := i64) ha2 fun cnList _ ha3 => ?_
        by_cases hcl0 : cnList = 0#64
        · rw [ite_eq_left hcl0] at ha3 ⊢; exact ha3
        · rw [ite_eq_right hcl0] at ha3 ⊢
          refine wp5_mRd_lift ha3 fun _ _ ha4 => wp5_cInc_mono ha4 fun _ ha5 =>
            wp5_cInc_mono ha5 fun _ ha6 => wp5_mRd_lift ha6 fun _ _ ha7 =>
            wp5_cInc_mono ha7 fun _ ha8 =>
            wp5_cCall1_mono (b := i64) ha8 fun cval _ ha9 => ?_
          by_cases hcv0 : cval = 0#64
          · rw [ite_eq_left hcv0] at ha9 ⊢; exact ha9
          · rw [ite_eq_right hcv0] at ha9 ⊢
            refine wp5_mRd_lift ha9 fun _ _ hb1 => wp5_mRd_lift hb1 fun _ _ hb2 =>
              wp5_mRd_lift hb2 fun _ _ hb3 => wp5_mRd_lift hb3 fun _ _ hb4 =>
              wp5_mRd_lift hb4 fun _ _ hb5 => wp5_cCall1_mono (b := i64) hb5 fun _ _ hb6 =>
              wp5_mRd_lift hb6 fun _ _ hb7 => wp5_mRd_lift hb7 fun _ _ hb8 =>
              wp5_cCall1_mono (b := i64) hb8 fun _ _ hb9 => wp5_cInc_mono hb9 fun _ hb10 =>
              wp5_cCall1_mono (b := i64) hb10 fun ival0 _ hb11 => ?_
            by_cases hi0 : ival0 = 0#64
            · rw [ite_eq_left hi0] at hb11 ⊢; exact hb11
            · rw [ite_eq_right hi0] at hb11 ⊢
              refine wp5_mRd_lift hb11 fun _ _ hc1 =>
                wp5_cCall1_mono (b := i64) hc1 fun _ _ hc2 =>
                wp5_cCall1_mono (b := i64) hc2 fun ival _ hc3 => ?_
              by_cases hi1 : ival = 0#64
              · rw [ite_eq_left hi1] at hc3 ⊢; exact hc3
              · rw [ite_eq_right hi1] at hc3 ⊢
                refine wp5_cCall1_mono (b := i64) hc3 fun ci _ hc4 => ?_
                by_cases hci0 : ci = 0#64
                · rw [ite_eq_left hci0] at hc4 ⊢; exact hc4
                · rw [ite_eq_right hci0] at hc4 ⊢
                  refine wp5_cCall_mono hc4 fun ⟨okT, _, ⟨⟩⟩ _ hc5 => ?_
                  cases okT
                  · simp only [↓reduceIte] at hc5 ⊢; exact hc5
                  · simp only [Bool.true_eq_false, ↓reduceIte] at hc5 ⊢
                    exact wp5_cDec_mono hc5 fun _ hd1 => wp5_cDecN_mono hd1 fun _ hd2 =>
                      wp5_cDelVec_mono hd2 fun _ ⟨hNextL, hNextInv⟩ =>
                        sfIndStage8_typesLoop_sem ⟨hIsRec, hAll, hIter, hDecAll⟩ hNextInv hNextL

/-- **Stage 8 `ok = true` Heap-Denotation Discharger (`sfIndStage8_declareTypes_ok_sem`)**:
discharges `LkIndLoopOkSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))` using
`sfIndStage8_declareTypes_baseFlags_pin` and `sfIndStage8_typesLoop_sem`! -/
theorem sfIndStage8_declareTypes_ok_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n0 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage8LoopCtx Γext Ψ ro den lkenv0 rt envPtr self lps np n0 tys vd InvPre InvPost) :
    LkIndLoopOkSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
      rt self InvPre InvPost := by
  rcases ctx with ⟨hIsRec, hAll, hIter, hDecAll⟩
  intro m Q hPre hSpec
  dsimp only [lkAddIndDeclareTypesSpec] at hSpec ⊢
  refine wp5_cCall_mono (hIsRec hPre hSpec) fun ⟨okR, rec, errR, ⟨⟩⟩ m1 ⟨h1, hokR⟩ => ?_
  cases okR
  · simp only [↓reduceIte] at h1 ⊢; exact ⟨h1, fun hf => by cases hf⟩
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    obtain ⟨_, hPre1⟩ := hokR rfl
    refine wp5_cCall1_mono (b := i64) (hAll hPre1 h1) fun all m2 ⟨h2, hall⟩ => ?_
    by_cases ha0 : all = 0#64
    · rw [ite_eq_left ha0] at h2 ⊢; exact ⟨h2, fun hf => by cases hf⟩
    · rw [ite_eq_right ha0] at h2 ⊢
      obtain ⟨isU, imp, kt, le, R1, R2, R3, R4, _, _, _, hU, hI, hK, hL, hInv0⟩ := hall ha0
      exact sfIndStage8_declareTypes_baseFlags_pin hU hI hK hL h2
        (fun n hLoop => sfIndStage8_typesLoop_sem ⟨hIsRec, hAll, hIter, hDecAll⟩
          (idx := 0) hInv0 hLoop)

/-- **Stage 8 Full Compiled Stage Discharger (`sfIndStage8_declareTypes_stage_sem`)**:
upgrades `sfIndStage8_declareTypes_ok_sem` via `MR 108`'s `sfIndStage8_declareTypes_compiled` into
full `LkIndLoopStageSpec` (with unconditional `ok = false → err ≠ 0#32`). -/
theorem sfIndStage8_declareTypes_stage_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n0 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage8LoopCtx Γext Ψ ro den lkenv0 rt envPtr self lps np n0 tys vd InvPre InvPost) :
    LkIndLoopStageSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
      rt self InvPre InvPost :=
  sfIndStage8_declareTypes_compiled (sfIndStage8_declareTypes_ok_sem ctx)

/-! ## 2. Stage 9 Pi-Arity Exactness & Compiled Walker (`lkIndPreK 33`) -/

/-- Exact leading-`∀` (`forallE`) binder count of an `LkExpr`. -/
@[expose] def lkExprPiArity : LkExpr → Nat
  | .forallE _ _ body _ => lkExprPiArity body + 1
  | _ => 0

/-- Compiled Stage-9 Pi-arity loop walker (`lkDeclCtorsArityLoop`): tracks the exact `LkExpr`
realized at `cur` through every `tg = 7#32` step, proving exit `arity = arity0 + lkExprPiArity e`!
-/
theorem sfIndStage9_arityLoop_sem {Γc : Env} {K : BitVec 64 → Mem 64 → Prop}
    {ExprAt : Mem 64 → BitVec 64 → LkExpr → Prop}
    (hTag : ∀ {cur e m K1}, ExprAt m cur e →
      Env.InductiveWp5.cTag Γc cur K1 m →
      Env.InductiveWp5.cTag Γc cur (fun tg m1 => K1 tg m1 ∧
        ExprAt m1 cur e ∧ (tg = 7#32 ↔ ∃ n t b bi, e = .forallE n t b bi)) m)
    (hBody : ∀ {cur n t b bi m K1}, ExprAt m cur (.forallE n t b bi) →
      Env.InductiveWp5.cGet Γc cur 2#32 K1 m →
      Env.InductiveWp5.cGet Γc cur 2#32 (fun body m1 => K1 body m1 ∧ ExprAt m1 body b) m) :
    ∀ {na : Nat} {cur arity0 : BitVec 64} {e : LkExpr} {m : Mem 64},
      ExprAt m cur e →
      lkDeclCtorsArityLoop Γc K na cur arity0 m →
      lkDeclCtorsArityLoop Γc
        (fun arity m' => K arity m' ∧ arity = arity0 + BitVec.ofNat 64 (lkExprPiArity e))
        na cur arity0 m
  | 0, cur, arity0, e, _, hAt, hL => by
    dsimp only [lkDeclCtorsArityLoop] at hL ⊢
    refine wp5_cTag_mono (hTag hAt hL) fun tg m1 ⟨⟨htne, hk⟩, _, hiff⟩ => ?_
    have h0 : lkExprPiArity e = 0 := by
      cases e with
      | forallE n t b bi =>
        exact absurd (hiff.mpr ⟨n, t, b, bi, rfl⟩) htne
      | _ => rfl
    refine ⟨htne, hk, ?_⟩
    rw [h0]; simp
  | na + 1, cur, arity0, e, _, hAt, hL => by
    dsimp only [lkDeclCtorsArityLoop] at hL ⊢
    refine wp5_cTag_mono (hTag hAt hL) fun tg m1 ⟨⟨hteq, hGet⟩, hAt1, hiff⟩ => ?_
    obtain ⟨n, t, b, bi, rfl⟩ := hiff.mp hteq
    refine ⟨hteq, wp5_cGet_mono (hBody hAt1 hGet) fun body m2 ⟨hRec, hAtB⟩ => ?_⟩
    have hSub := sfIndStage9_arityLoop_sem hTag hBody hAtB hRec
    exact lkDeclCtorsArityLoop_kmono_s89 (fun a _ ⟨hk, ha⟩ => ⟨hk, by
      rw [ha, lkExprPiArity]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega⟩) hSub

/-- Stage-9 outer loop invariant after declaring all constructors of the first `idx` inductive types
(`0 ≤ idx ≤ tys.length`), preserving all Stage-8 `.inductInfo` entries and tracking all added
`.ctorInfo` entries in `lkenvCur` and `self + 240/248`! -/
@[expose] def LkIndStage9OuterInv (den : Env.InductiveCicBridge.LkHeapDen)
    (lkenv0 : LkEnv) (envPtr self : BitVec 64) (lps : List LkName) (np n8 : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl)
    (idx : Nat) (m : Mem 64) : Prop :=
  idx ≤ tys.length ∧ tys.length < 2 ^ 64 ∧
  (∃ Rsz, (cell64 (self + 176#64) (BitVec.ofNat 64 tys.length) ⋆ Rsz) m) ∧
  LkIndTrackedNamesState self (n8 + ((tys.take idx).map (fun it => it.ctors.length)).sum) m ∧
  ∃ (lkenvCur : LkEnv) (added : List (LkName × LkConstInfo)),
    den.denEnv m envPtr lkenvCur ∧
    LkIndAddedDomain lkenv0 lkenvCur added ∧
    (∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType),
      tys[d]? = some lkIt → vd.types[d]? = some vIt →
      LkIndStage8Entry lkenvCur lps np tys vd lkIt vIt) ∧
    (∀ (d : Nat) (lkIt : LkInductiveType) (vIt : VInductType)
       (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      d < idx → tys[d]? = some lkIt → vd.types[d]? = some vIt →
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      LkIndStage9Entry lkenvCur lps np lkIt lkC vC ci) ∧
    (∀ p ∈ added,
      ∃ (d : Nat) (lkIt : LkInductiveType),
        tys[d]? = some lkIt ∧
        ((p.1 = lkIt.name ∧ ∃ iv, p.2 = .inductInfo iv) ∨
         (∃ (cidx : Nat) (lkC : LkConstructor),
           d < idx ∧ lkIt.ctors[cidx]? = some lkC ∧ p.1 = lkC.name ∧
           ∃ cv, p.2 = .ctorInfo cv)))

/-- Per-iteration semantic bundle for compiled Stage 9 (`lkAddIndDeclareCtorsSpec` on
`lkIndPreK 33`): couples each outer inductive type (`idx < tys.length`) and inner constructor loop
(`lkDeclCtorsInnerLoop` + `lkDeclCtorsAfterArity` + `add_const_tracked`). -/
structure SfIndStage9LoopCtx (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : Env.InductiveCicBridge.LkHeapDen) (lkenv0 : LkEnv)
    (rt envPtr self : BitVec 64) (lps : List LkName) (np n8 : Nat)
    (tys : List LkInductiveType) (vd : VInductDecl)
    (InvPre InvPost : Mem 64 → Prop) : Prop where
  entry : ∀ {m}, InvPre m →
    LkIndStage9OuterInv den lkenv0 envPtr self lps np n8 tys vd 0 m
  inner_step : ∀ {idx : Nat} {m : Mem 64} {Q : Post tyExpV} {Knext : Mem 64 → Prop},
    idx < tys.length →
    LkIndStage9OuterInv den lkenv0 envPtr self lps np n8 tys vd idx m →
    (mRd64 (self + 168#64) fun itData =>
     mRd64 (itData + BitVec.ofNat 64 idx * 8#64) fun it =>
     Env.InductiveWp5.cCall1 (lkIndPreK 33 Γext Ψ ro) "lk_indtype_name" ty1 i64 (it, ())
       fun indNm =>
     Env.InductiveWp5.cCall1 (lkIndPreK 33 Γext Ψ ro) "lk_indtype_ctors" ty1 i64 (it, ())
       fun cs0 =>
       mFuel fun nc => lkDeclCtorsInnerLoop (lkIndPreK 33 Γext Ψ ro) rt self indNm Q Knext
         nc cs0 0#64) m →
    (mRd64 (self + 168#64) fun itData =>
     mRd64 (itData + BitVec.ofNat 64 idx * 8#64) fun it =>
     Env.InductiveWp5.cCall1 (lkIndPreK 33 Γext Ψ ro) "lk_indtype_name" ty1 i64 (it, ())
       fun indNm =>
     Env.InductiveWp5.cCall1 (lkIndPreK 33 Γext Ψ ro) "lk_indtype_ctors" ty1 i64 (it, ())
       fun cs0 =>
       mFuel fun nc => lkDeclCtorsInnerLoop (lkIndPreK 33 Γext Ψ ro) rt self indNm
         (fun (ok, err, ()) mx => Q (ok, err, ()) mx ∧ (ok = true → InvPost mx))
         (fun mx => Knext mx ∧
           LkIndStage9OuterInv den lkenv0 envPtr self lps np n8 tys vd (idx + 1) mx)
         nc cs0 0#64) m
  exit : ∀ {m},
    LkIndStage9OuterInv den lkenv0 envPtr self lps np n8 tys vd tys.length m → InvPost m

/-- Compiled Stage-9 inner constructor loop walker (`lkDeclCtorsInnerLoop`): threads any per-ctor
invariant `InvI` from `cidx = 0` to list termination (`cs = 0#64 ∨ isTaggedScalar cs = true`). -/
theorem sfIndStage9_ctorsInnerLoop_sem {Γc : Env} {rt self indNm : BitVec 64}
    {Q1 Q2 : Post tyExpV} {K1 K2 : Mem 64 → Prop}
    {InvI : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hEnd : ∀ {cs cidx m}, (cs = 0#64 ∨ isTaggedScalar cs = true) → InvI cs cidx m →
      K1 m → K2 m)
    (hStep : ∀ {cs cidx m Knext},
      cs ≠ 0#64 → isTaggedScalar cs = false → InvI cs cidx m →
      (Env.InductiveWp5.cCall1 Γc "lk_list_head" ty1 i64 (cs, ()) fun cnstr =>
       Env.InductiveWp5.cCall1 Γc "lk_ctor_decl_name" ty1 i64 (cnstr, ()) fun nm =>
       Env.InductiveWp5.cCall1 Γc "lk_ctor_decl_type" ty1 i64 (cnstr, ()) fun ty =>
       mFuel fun na => lkDeclCtorsArityLoop Γc
         (fun arity => lkDeclCtorsAfterArity Γc rt self indNm cs cidx nm ty arity Q1 Knext)
         na ty 0#64) m →
      (Env.InductiveWp5.cCall1 Γc "lk_list_head" ty1 i64 (cs, ()) fun cnstr =>
       Env.InductiveWp5.cCall1 Γc "lk_ctor_decl_name" ty1 i64 (cnstr, ()) fun nm =>
       Env.InductiveWp5.cCall1 Γc "lk_ctor_decl_type" ty1 i64 (cnstr, ()) fun ty =>
       mFuel fun na => lkDeclCtorsArityLoop Γc
         (fun arity => lkDeclCtorsAfterArity Γc rt self indNm cs cidx nm ty arity Q2
           (fun nxt m' => Knext nxt m' ∧ InvI nxt (cidx + 1#64) m'))
         na ty 0#64) m) :
    ∀ {nc : Nat} {cs cidx : BitVec 64} {m : Mem 64},
      InvI cs cidx m →
      lkDeclCtorsInnerLoop Γc rt self indNm Q1 K1 nc cs cidx m →
      lkDeclCtorsInnerLoop Γc rt self indNm Q2 K2 nc cs cidx m := by
  intro nc
  induction nc with
  | zero =>
    intro cs cidx m hInv ⟨hend, hk⟩
    exact ⟨hend, hEnd hend hInv hk⟩
  | succ nc ih =>
    intro cs cidx m hInv ⟨hne, hns, hbody⟩
    refine ⟨hne, hns, ?_⟩
    have h1 := hStep hne hns hInv hbody
    exact wp5_cCall1_mono (b := i64) h1 fun _ _ h2 =>
      wp5_cCall1_mono (b := i64) h2 fun _ _ h3 =>
      wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
      wp5_mFuel_lift h4 fun _ hAr =>
        lkDeclCtorsArityLoop_kmono_s89 (fun _ _ hA =>
          lkDeclCtorsAfterArity_kmono_s89 (fun _ _ ⟨hL', hI'⟩ => ih hI' hL') hA) hAr

/-- Inductive compiled outer-loop walker for Stage 9 (`lkDeclCtorsOuterLoop`): pins
`self + 176#64 = tys.length` at every guard, advances `idx ↦ idx + 1`, and proves
`idx = tys.length` at exit! -/
theorem sfIndStage9_ctorsOuterLoop_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n8 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage9LoopCtx Γext Ψ ro den lkenv0 rt envPtr self lps np n8 tys vd InvPre InvPost) :
    ∀ {n idx : Nat} {m : Mem 64} {Q : Post tyExpV},
      LkIndStage9OuterInv den lkenv0 envPtr self lps np n8 tys vd idx m →
      lkDeclCtorsOuterLoop (lkIndPreK 33 Γext Ψ ro) rt self Q n (BitVec.ofNat 64 idx) m →
      lkDeclCtorsOuterLoop (lkIndPreK 33 Γext Ψ ro) rt self
        (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧ (ok = true → InvPost m'))
        n (BitVec.ofNat 64 idx) m
  | 0, idx, m, Q, hInv, hL => by
    rcases ctx with ⟨_, _, hExit⟩
    dsimp only [lkDeclCtorsOuterLoop] at hL ⊢
    rcases hInv with ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩
    refine wp5_mGuard64_lift hL fun hguard hq => ?_
    obtain ⟨sz, _, hm0, hge0⟩ := hguard
    have hszEq : sz = BitVec.ofNat 64 tys.length := sfLoopCell64_agree hm0 hmSz
    subst hszEq
    have hge : (BitVec.ofNat 64 tys.length).toNat ≤ (BitVec.ofNat 64 idx).toNat :=
      bv64_ult_false_ge hge0
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at hge
    have hidxEq : idx = tys.length := by omega
    subst hidxEq
    exact ⟨hq, fun _ => hExit ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩⟩
  | n + 1, idx, m, Q, hInv, hL => by
    rcases ctx with ⟨hEntry, hInner, hExit⟩
    dsimp only [lkDeclCtorsOuterLoop] at hL ⊢
    rcases hInv with ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩
    refine wp5_mGuard64_lift hL fun hguard hBody => ?_
    obtain ⟨sz, _, hm0, hlt0⟩ := hguard
    have hszEq : sz = BitVec.ofNat 64 tys.length := sfLoopCell64_agree hm0 hmSz
    subst hszEq
    have hlt : (BitVec.ofNat 64 idx).toNat < (BitVec.ofNat 64 tys.length).toNat :=
      bv64_ult_true_lt hlt0
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)] at hlt
    have hStep := hInner hlt ⟨hle, hfit, ⟨Rsz, hmSz⟩, hTrk, hEnv⟩ hBody
    have hAdd : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) :=
      bv64_ofNat_add1_s89 (by omega)
    rw [hAdd] at hStep ⊢
    refine wp5_mRd_lift hStep fun _ _ h1 => wp5_mRd_lift h1 fun _ _ h2 =>
      wp5_cCall1_mono (b := i64) h2 fun _ _ h3 => wp5_cCall1_mono (b := i64) h3 fun _ _ h4 =>
      wp5_mFuel_lift h4 fun _ hIn => ?_
    exact sfIndStage9_ctorsInnerLoop_sem (InvI := fun _ _ _ => True)
      (fun _ _ ⟨hNextL, hNextInv⟩ =>
        sfIndStage9_ctorsOuterLoop_sem ⟨hEntry, hInner, hExit⟩ hNextInv hNextL)
      (fun _ _ _ h =>
        wp5_cCall1_mono (b := i64) h fun _ _ u1 =>
          wp5_cCall1_mono (b := i64) u1 fun _ _ u2 =>
          wp5_cCall1_mono (b := i64) u2 fun _ _ u3 =>
          wp5_mFuel_lift u3 fun _ uAr =>
            lkDeclCtorsArityLoop_kmono_s89 (fun _ _ hA =>
              lkDeclCtorsAfterArity_kmono_s89 (fun _ _ hk => ⟨hk, trivial⟩) hA) uAr)
      trivial hIn

/-- **Stage 9 `ok = true` Heap-Denotation Discharger (`sfIndStage9_declareCtors_ok_sem`)**:
discharges `LkIndLoopOkSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))` via
`sfIndStage9_ctorsOuterLoop_sem`! -/
theorem sfIndStage9_declareCtors_ok_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n8 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage9LoopCtx Γext Ψ ro den lkenv0 rt envPtr self lps np n8 tys vd InvPre InvPost) :
    LkIndLoopOkSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
      rt self InvPre InvPost := by
  rcases ctx with ⟨hEntry, hInner, hExit⟩
  intro m Q hPre ⟨n, hL⟩
  exact ⟨n, sfIndStage9_ctorsOuterLoop_sem ⟨hEntry, hInner, hExit⟩ (idx := 0) (hEntry hPre) hL⟩

/-- **Stage 9 Full Compiled Stage Discharger (`sfIndStage9_declareCtors_stage_sem`)**:
upgrades `sfIndStage9_declareCtors_ok_sem` via `MR 108`'s `sfIndStage9_declareCtors_compiled` into
full `LkIndLoopStageSpec` (with unconditional `ok = false → err ≠ 0#32`). -/
theorem sfIndStage9_declareCtors_stage_sem {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {lkenv0 : LkEnv}
    {rt envPtr self : BitVec 64} {lps : List LkName} {np n8 : Nat}
    {tys : List LkInductiveType} {vd : VInductDecl} {InvPre InvPost : Mem 64 → Prop}
    (ctx : SfIndStage9LoopCtx Γext Ψ ro den lkenv0 rt envPtr self lps np n8 tys vd InvPre InvPost) :
    LkIndLoopStageSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
      rt self InvPre InvPost :=
  sfIndStage9_declareCtors_compiled (sfIndStage9_declareCtors_ok_sem ctx)

end

/-! ## 3. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfIndStage8_flags_unpack
#assert_std3 sfIndStage8_bsKissat_flags_unpack
#assert_std3 LkIndStage8LoopInv
#assert_std3 sfIndStage8_ctorNamesLoop_sem
#assert_std3 SfIndStage8LoopCtx
#assert_std3 sfIndStage8_typesLoop_sem
#assert_std3 sfIndStage8_declareTypes_ok_sem
#assert_std3 sfIndStage8_declareTypes_stage_sem
#assert_std3 lkExprPiArity
#assert_std3 sfIndStage9_arityLoop_sem
#assert_std3 LkIndStage9OuterInv
#assert_std3 SfIndStage9LoopCtx
#assert_std3 sfIndStage9_ctorsInnerLoop_sem
#assert_std3 sfIndStage9_ctorsOuterLoop_sem
#assert_std3 sfIndStage9_declareCtors_ok_sem
#assert_std3 sfIndStage9_declareCtors_stage_sem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemLateSt89
