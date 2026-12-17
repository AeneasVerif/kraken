/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.CheckBytesHelpersBase
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Logic.FrameCalcExt.SubExprLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.CheckBytesHelpers`: WP Proof for `bwen_l0_card_check_bytes` (`<=
std3`)

Verifies Function 19 (`bwen_l0_card_check_bytes`, `bwen_l0_card_checker.h:1225-1338`),
carving the caller-supplied byte buffer `work` into `pool_pHi`, `pool_beta`, `BwenL0C1Prob`,
`BwenL0C1State`, and all 14 scratch arrays, chaining `l0c1_work_bytes`, `l0c1_parse_prob_bytes`,
`l0c1_validate_prob`, and `l0c1_replay_stream`, and producing `BwenL0CardCheckerBytesWitness`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytesHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

open CheckBytesHelpersBase

private c0_subexpr_slice! cbAfterCsSlice from cbAfterCsSub at []
  cut [k_rep at [body 0, to_jnz 1, jnzF,
    after_call "l0c1_replay_stream", to_jnz 1, jnzT,
    after_call "l0c1_certify_unseen_x", to_jnz 1, jnzT]]

private theorem bv64_add_ofNat_small {a b c : Nat} (hab : a + b = c)
    (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  subst hab
  have ha64 := nat_lt_pow64_of_pow60 ha; have hb64 := nat_lt_pow64_of_pow60 hb
  have hab64 : a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hab64]

private theorem bv64_mul_ofNat_left {x : BitVec 64} {c : Nat}
    (hc : c < 2 ^ 30) (hx : x.toNat < 2 ^ 30) :
    BitVec.ofNat 64 c * x = BitVec.ofNat 64 (c * x.toNat) := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hcx : c * x.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hc) (Nat.le_of_lt hx)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hcx]

private theorem bv64_mul_ofNat_right {x : BitVec 64} {c : Nat}
    (hc : c < 2 ^ 30) (hx : x.toNat < 2 ^ 30) :
    x * BitVec.ofNat 64 c = BitVec.ofNat 64 (x.toNat * c) := by
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hcx : x.toNat * c < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hc)) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt hcx]

private theorem bv64_c_mul_x_mul8 {x : BitVec 64} {c : Nat}
    (hc : c ≤ 16) (hx : x.toNat ≤ 1048576) :
    BitVec.ofNat 64 c * x * 8#64 = BitVec.ofNat 64 (c * x.toNat * 8) := by
  have hc30 : c < 2 ^ 30 := Nat.lt_of_le_of_lt hc (by decide)
  have hx30 : x.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hx (by decide)
  have hcx30 : c * x.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt (Nat.mul_le_mul hc hx) (by decide)
  have hcx64 : c * x.toNat < 2 ^ 64 := Nat.lt_trans hcx30 (by decide)
  have hcx' : (BitVec.ofNat 64 (c * x.toNat)).toNat < 2 ^ 30 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcx64]; exact hcx30
  rw [bv64_mul_ofNat_left hc30 hx30, bv64_mul_ofNat_right (by decide) hcx',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcx64]

public theorem cb_st_offs {ph2 ph3 maxDBV : BitVec 64}
  {maxD o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 : Nat}
    (hnM : ph2.toNat ≤ bwenMaxDim) (hpM : ph3.toNat ≤ l0c1MaxP)
    (hdM : maxD ≤ ph3.toNat + 2) (hMaxDEq : maxDBV.toNat = maxD)
    (ho3 : o3 < 2 ^ 50)
    (ho4 : o3 + 312 = o4) (ho5 : o4 + 2 * ph2.toNat * 8 = o5) (ho6 : o5 + ph3.toNat * 8 = o6)
    (ho7 : o6 + bwenAlign8 ph3.toNat = o7) (ho8 : o7 + maxD * bwenAlign8 ph3.toNat = o8)
    (ho9 : o8 + maxD * 8 = o9) (ho10 : o9 + 16 * bwenAlign8 ph3.toNat = o10)
    (ho11 : o10 + 16 * ph2.toNat * 8 = o11) (ho12 : o11 + 1024 = o12) (ho13 : o12 + 256 = o13)
    (ho14 : o13 + 16 * ph3.toNat * 8 = o14) (ho15 : o14 + 8192 = o15) (ho16 : o15 + 8192 = o16)
    (ho17 : o16 + ph3.toNat * 8 = o17) :
    BitVec.ofNat 64 o3 + (319#64 &&& ~~~7#64) = BitVec.ofNat 64 o4 ∧
    BitVec.ofNat 64 o4 + 2#64 * ph2 * 8#64 = BitVec.ofNat 64 o5 ∧
    BitVec.ofNat 64 o5 + ph3 * 8#64 = BitVec.ofNat 64 o6 ∧
    BitVec.ofNat 64 o6 + BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o7 ∧
    BitVec.ofNat 64 o7 + maxDBV * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o8 ∧
    BitVec.ofNat 64 o8 + maxDBV * 8#64 = BitVec.ofNat 64 o9 ∧
    BitVec.ofNat 64 o9 + 16#64 * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) = BitVec.ofNat 64 o10 ∧
    BitVec.ofNat 64 o10 + 16#64 * ph2 * 8#64 = BitVec.ofNat 64 o11 ∧
    BitVec.ofNat 64 o11 + 1024#64 = BitVec.ofNat 64 o12 ∧
    BitVec.ofNat 64 o12 + 256#64 = BitVec.ofNat 64 o13 ∧
    BitVec.ofNat 64 o13 + 16#64 * ph3 * 8#64 = BitVec.ofNat 64 o14 ∧
    BitVec.ofNat 64 o14 + 8192#64 = BitVec.ofNat 64 o15 ∧
    BitVec.ofNat 64 o15 + 8192#64 = BitVec.ofNat 64 o16 ∧
    BitVec.ofNat 64 o16 + ph3 * 8#64 = BitVec.ofNat 64 o17 := by
  have hn1M : ph2.toNat ≤ 1048576 := hnM; have hp16k : ph3.toNat ≤ 16384 := hpM
  have hp1M : ph3.toNat ≤ 1048576 := Nat.le_trans hp16k (by decide)
  have hd16k : maxD ≤ 16386 := Nat.le_trans hdM (Nat.add_le_add_right hp16k 2)
  have hStr : bwenAlign8 ph3.toNat ≤ 16391 := nat_bwenAlign8_ub hp16k
  have hStr30 : bwenAlign8 ph3.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hStr (by decide)
  have hStr64 : bwenAlign8 ph3.toNat < 2 ^ 64 := Nat.lt_trans hStr30 (by decide)
  have hd30 : maxDBV.toNat < 2 ^ 30 := hMaxDEq ▸ Nat.lt_of_le_of_lt hd16k (by decide)
  have hp30 : ph3.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hp16k (by decide)
  have hb4 : 312 < 2 ^ 40 := by decide
  have hb5 : 2 * ph2.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 2 hn1M)) (by decide)
  have hb6 : ph3.toNat * 8 < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hp16k) (by decide)
  have hb7 : bwenAlign8 ph3.toNat < 2 ^ 40 := Nat.lt_of_le_of_lt hStr (by decide)
  have hb8 : maxD * bwenAlign8 ph3.toNat < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hd16k hStr) (by decide)
  have hb9 : maxD * 8 < 2 ^ 40 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hd16k) (by decide)
  have hb10 : 16 * bwenAlign8 ph3.toNat < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 hStr) (by decide)
  have hb11 : 16 * ph2.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 16 hn1M)) (by decide)
  have hb12 : 1024 < 2 ^ 40 := by decide
  have hb13 : 256 < 2 ^ 40 := by decide
  have hb14 : 16 * ph3.toNat * 8 < 2 ^ 40 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 16 hp16k)) (by decide)
  have hb15 : 8192 < 2 ^ 40 := by decide
  have hBump : ∀ {x y z k : Nat}, x + y = z → x < 2 ^ 50 + k * 2 ^ 40 → y < 2 ^ 40 →
      z < 2 ^ 50 + (k + 1) * 2 ^ 40 := fun {x y z k} hxy hx hy => by
    have h1 : x + y < 2 ^ 50 + k * 2 ^ 40 + 2 ^ 40 := Nat.add_lt_add hx hy
    rw [hxy, Nat.add_assoc, ← Nat.succ_mul] at h1; exact h1
  have hLt60 : ∀ {x k : Nat}, k ≤ 14 → x < 2 ^ 50 + k * 2 ^ 40 → x < 2 ^ 60 := fun hk hx =>
    Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
      (by decide))
  have ho3' : o3 < 2 ^ 50 + 0 * 2 ^ 40 := ho3; have ho4' := hBump ho4 ho3' hb4
  have ho5' := hBump ho5 ho4' hb5; have ho6' := hBump ho6 ho5' hb6
  have ho7' := hBump ho7 ho6' hb7; have ho8' := hBump ho8 ho7' hb8
  have ho9' := hBump ho9 ho8' hb9; have ho10' := hBump ho10 ho9' hb10
  have ho11' := hBump ho11 ho10' hb11; have ho12' := hBump ho12 ho11' hb12
  have ho13' := hBump ho13 ho12' hb13; have ho14' := hBump ho14 ho13' hb14
  have ho15' := hBump ho15 ho14' hb15; have ho16' := hBump ho16 ho15' hb15
  have h40_60 : ∀ {b : Nat}, b < 2 ^ 40 → b < 2 ^ 60 := fun h => Nat.lt_trans h (by decide)
  have h312 : (319#64 &&& ~~~7#64 : BitVec 64) = 312#64 := by decide
  have h2n8 := bv64_c_mul_x_mul8 (x := ph2) (c := 2) (by decide) hn1M
  have hp8 := bv64_mul_ofNat_right (x := ph3) (c := 8) (by decide) hp30
  have hdsV : maxDBV * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) =
      BitVec.ofNat 64 (maxD * bwenAlign8 ph3.toNat) := by
    rw [bv64_mul_ofNat_right hStr30 hd30, hMaxDEq]
  have hd8V : maxDBV * 8#64 = BitVec.ofNat 64 (maxD * 8) := by
    rw [bv64_mul_ofNat_right (by decide) hd30, hMaxDEq]
  have h16s : 16#64 * BitVec.ofNat 64 (bwenAlign8 ph3.toNat) =
      BitVec.ofNat 64 (16 * bwenAlign8 ph3.toNat) := by
    rw [bv64_mul_ofNat_left (by decide)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStr64]; exact hStr30),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hStr64]
  have h16n8 := bv64_c_mul_x_mul8 (x := ph2) (c := 16) (by decide) hn1M
  have h16p8 := bv64_c_mul_x_mul8 (x := ph3) (c := 16) (by decide) hp1M
  refine ⟨by rw [h312]; exact bv64_add_ofNat_small ho4 (hLt60 (by decide) ho3') (h40_60 hb4),
    by rw [h2n8]; exact bv64_add_ofNat_small ho5 (hLt60 (by decide) ho4') (h40_60 hb5),
    by rw [hp8]; exact bv64_add_ofNat_small ho6 (hLt60 (by decide) ho5') (h40_60 hb6),
    bv64_add_ofNat_small ho7 (hLt60 (by decide) ho6') (h40_60 hb7),
    by rw [hdsV]; exact bv64_add_ofNat_small ho8 (hLt60 (by decide) ho7') (h40_60 hb8),
    by rw [hd8V]; exact bv64_add_ofNat_small ho9 (hLt60 (by decide) ho8') (h40_60 hb9),
    by rw [h16s]; exact bv64_add_ofNat_small ho10 (hLt60 (by decide) ho9') (h40_60 hb10),
    by rw [h16n8]; exact bv64_add_ofNat_small ho11 (hLt60 (by decide) ho10') (h40_60 hb11),
    bv64_add_ofNat_small ho12 (hLt60 (by decide) ho11') (h40_60 hb12),
    bv64_add_ofNat_small ho13 (hLt60 (by decide) ho12') (h40_60 hb13),
    by rw [h16p8]; exact bv64_add_ofNat_small ho14 (hLt60 (by decide) ho13') (h40_60 hb14),
    bv64_add_ofNat_small ho15 (hLt60 (by decide) ho14') (h40_60 hb15),
    bv64_add_ofNat_small ho16 (hLt60 (by decide) ho15') (h40_60 hb15),
    by rw [hp8]; exact bv64_add_ofNat_small ho17 (hLt60 (by decide) ho16') (h40_60 hb6)⟩

public theorem l0c1StMem_split_cnOk (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      (cell64 (stPtr + 88#64) st.pColNormOk ⋆ l0c1StCnOkRest stPtr st) := by
  unfold BwenL0C1StateMem l0c1StCnOkRest; rw [l0c1StList_eq]
  have h1 := array64_split_at stPtr (l0c1StList st) 11 (by simp [l0c1StList])
  have h2 := array64_split_at (stPtr + 88#64) ((l0c1StList st).drop 11) 1 (by simp [l0c1StList])
  rw [h1, show BitVec.ofNat 64 (8 * 11) = 88#64 from rfl,
    h2, List.drop_drop, bv64_add_ofNat_assoc stPtr 88 8 (by decide),
      show BitVec.ofNat 64 (88 + 8) = 96#64 from rfl]
  have he11 : ((l0c1StList st).drop 11).take 1 = [st.pColNormOk] := rfl
  rw [he11, array64_one]; ac_rfl

public theorem cb_after_replay_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr certPtr workPtr stPtr poolMBV ph3 flagsBit kBit dminBit : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {stR : BwenL0C1StateStruct} {sbR : L0C1Bufs}
    {R RoutSh : Mem 64 → Prop} {mR : Mem 64}
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hDecP : decodeProbWords pws = some P)
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit (cws.getD 6 0#64).toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hcwsGe8 : 8 ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit)
    (hCertSp : ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      True)
    (hWfR : L0C1BufsWf P.n P.p poolMBV.toNat (l0c1MaxDepth flagsBit) sbR)
    (hplPos : 1 ≤ stR.poolLen.toNat) (hplLeM : stR.poolLen.toNat ≤ poolMBV.toNat)
    (hlcPos : l0c1IsSharded flagsBit = false → 0 < stR.leavesChecked.toNat)
    (hmdFin : f64IsFinite stR.minDLo = true)
    (hPoolFinR : PoolWordsFinite P.p stR.poolLen.toNat sbR.poolPHiWs sbR.poolBetaWs)
    (hInvR : L0C1PoolInv P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit kBit.toNat (f64ValRat dminBit)
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0)
      poolMBV.toNat (decodePool P.p sbR.poolPHiWs sbR.poolBetaWs stR.poolLen.toNat)
      (f64ValRat (cws.getD 2 0#64)) [] [] (l0c1FrontierExtra P.n P.p cws))
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64) (hDminEq : dminBit =
      cws.getD 5 0#64)
    (hmRUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array64 stPtr (l0c1StList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mR)
    (hPackOut : ∀ (ows : List (BitVec 64)) (mF : Mem 64), ows.length = 8 →
      (array64 workPtr ows ⋆ array64 stPtr (l0c1StList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (cbAfterReplaySub workPtr poolMBV stPtr) mR := by
  unfold cbAfterReplaySub
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  -- Step 9: `okR = true` & unseen `X` certified! Write 8 output header words, return `1`!
  have hpHiL : sbR.poolPHiWs.length = l0c1PoolM flagsBit := by
    have h := hWfR.1; rwa [hPoolMEq] at h
  have h0LtM : 0 < sbR.poolPHiWs.length := hpHiL ▸ hM1
  rw [l0c1StMem_split_out4] at hmRUnp hPackOut
  sym =>
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGapHi
    fsteps_nogrp; fstep; ftactic =>
      have hJeGap : J () mR := by
        apply hJ () mR; sym => fsteps; tactic =>
          refine (hPackOut [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] _ rfl
            (by framecalc)).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
            hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hBestPF : f64IsFinite (sbR.poolPHiWs.getD 0 0#64) = true := by
            rw [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]
            exact (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hGapF : f64IsFinite gapHi = true :=
            (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
          refine wp_join_same_eb (ts := [f64])
            (fun (gapOut, ()) => f64IsFinite gapOut = true)
            (fun Jg hJg => by
              sym =>
                fsteps_nogrp
                · tactic => exact f64IsFinite_zero
                · tactic => exact hGapF)
            (fun _ (gapOut, ()) hGapOutF => ?_)
          sym =>
            fsteps
            tactic =>
              let owsFin : List (BitVec 64) :=
                [1#64, stR.minDLo, sbR.poolPHiWs.getD 0 0#64, gapOut, 0#64,
                 stR.leavesChecked, stR.poolLen, poolMBV]
              refine (hPackOut owsFin _ rfl ?_).elim
                fun wb' ⟨hwb'L, howsEq, hpHiEq, hpBetaEq, hwb'M⟩ =>
                hQ 1#64 wb' _ hwb'L (Or.inr rfl) hwb'M fun _ => ?_
              · dsimp only [owsFin]
                rw [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]; framecalc
              · refine ⟨pws, cws, owsFin, sbR.poolPHiWs, sbR.poolBetaWs,
                  cws.getD 2 0#64, flagsBit, kBit, dminBit, cws.getD 6 0#64, cws.getD 7 0#64,
                  stR.poolLen.toNat, l0c1PoolM flagsBit, l0c1MaxDepth flagsBit,
                  hpwsB, hcwsB, howsEq, hcwsGe8, hMagic, hVer, rfl, hFlagsEq.symm, hKEq.symm,
                  hDminEq.symm, rfl, rfl, hTolF, hTolNN,
                  ⟨hFlagsMask, P, hDecP⟩, rfl, hM1, hMM, rfl, hd1, hDminOk,
                  rfl, rfl, hmdFin, hBestPF, hGapOutF, rfl, hlcPos,
                  by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; simp,
                  by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; change poolMBV.toNat =
                    (BitVec.ofNat 64 (l0c1PoolM flagsBit)).toNat; rw [hPoolMEq, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMM (by decide))],
                  hplPos, by rw [← hPoolMEq]; exact hplLeM, fun P2 hDec => ?_⟩
                have hPEq : P = P2 := validatedL0C1Prob_eq_decodeProbWords hLayout hValP hDec
                subst hPEq
                have hlamEq : (fun j : Fin P.p =>
                    f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)) =
                      (fun j : Fin P.p => f64ValRat (lam0Ws.getD j.val 0#64)) := funext fun j => by
                  dsimp only [lam0Ws]; unfold l0c1HdrWords
                  rw [hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]
                have hcompEq : (fun j : Fin P.p => if l0c1HasCompDist flagsBit then (cws.getD
                  (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0) =
                    (fun j : Fin P.p => if l0c1HasCompDist flagsBit then (compWs.getD j.val
                      0#64).toNat else 0) := funext fun j => by
                  by_cases hcd : l0c1HasCompDist flagsBit = true
                  · rw [ite_eq_left hcd, ite_eq_left hcd]; dsimp only [compWs]; unfold l0c1HdrWords
                    rw [hCertSp.2.2.2.1 hcd j.val (by rw [← hPp]; exact j.isLt)]
                    exact congrArg (fun k => (cws.getD k 0#64).toNat)
                      (congrArg (fun x => 8 + x + j.val) hPp)
                  · rw [ite_eq_right hcd, ite_eq_right hcd]
                refine ⟨hpHiEq, by rw [hPp]; exact hpBetaEq, hpHiL,
                  by have h := hWfR.2.1; rwa [hPoolMEq] at h,
                  by rw [hPp]; exact hkLeP, by rw [hPp]; exact hdM, hPoolFinR,
                  by rw [hlamEq, hcompEq]; exact hValidP,
                  fun j => by
                    unfold l0c1HdrWords
                    rw [← hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]; exact hLam0Fin j,
                  by rw [hlamEq, hcompEq, ← hPoolMEq]; exact hInvR⟩

@[expose] public def cbBufsEffSh (certPtr workPtr : BitVec 64)
    (o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 : Nat)
    (psEff : BwenL0C1ProbStruct) (pbP : L0C1ProbBufs) (cws : List (BitVec 64))
    (sb0 : L0C1Bufs) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
    array64 certPtr cws ⋆
    array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆ Rtail)

@[expose] public def cbOutEffSh (certPtr workPtr : BitVec 64) (o2 : Nat)
    (psEff : BwenL0C1ProbStruct) (pbR : L0C1ProbBufs)
    (stR : BwenL0C1StateStruct) (sbR : L0C1Bufs)
    (cws : List (BitVec 64)) (Rtail : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbR ⋆
    array64 stR.pPoolBeta sbR.poolBetaWs ⋆ array64 stR.pWork2n sbR.w2nWs ⋆
    array64 stR.pColNormHi sbR.colNormHiWs ⋆ array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆
    array (t := i8) stR.pStackAssign sbR.stackAssignBs ⋆ array64 stR.pStackMm sbR.stackMmWs ⋆
    array (t := i8) stR.pTileAssign sbR.tileAssignBs ⋆ array64 stR.pTileTheta sbR.tileThetaWs ⋆
    array64 stR.pTileF64 sbR.tileF64Ws ⋆ array64 stR.pTileU64 sbR.tileU64Ws ⋆
    array64 stR.pTileClG sbR.tileClGWs ⋆ array64 stR.pTileMpMax sbR.tileMpMaxWs ⋆
    array64 stR.pTileMpCnt sbR.tileMpCntWs ⋆ array64 stR.pCjBuf sbR.cjWs ⋆
    array64 stR.pTmpBeta sbR.tmpBetaWs ⋆ array64 certPtr cws ⋆ Rtail)

@[expose] public def cbBufsInitSh (probPtr certPtr workPtr : BitVec 64)
    (o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 : Nat)
    (pb : List UInt8) (psP : BwenL0C1ProbStruct) (cws : List (BitVec 64))
    (sb0 : L0C1Bufs) (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (bytes probPtr pb ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP ⋆
    array64 certPtr cws ⋆
    array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
    bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R)

@[expose] public def cbOutSh (probPtr certPtr workPtr : BitVec 64) (o2 o18 : Nat)
    (psP : BwenL0C1ProbStruct) (pbP : L0C1ProbBufs)
    (stR : BwenL0C1StateStruct) (sbR : L0C1Bufs)
    (pws cws : List (BitVec 64)) (tailBs : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psP pbP ⋆
    array64 stR.pPoolBeta sbR.poolBetaWs ⋆ array64 stR.pWork2n sbR.w2nWs ⋆
    array64 stR.pColNormHi sbR.colNormHiWs ⋆ array (t := i8) stR.pColNormOk sbR.colNormOkBs ⋆
    array (t := i8) stR.pStackAssign sbR.stackAssignBs ⋆ array64 stR.pStackMm sbR.stackMmWs ⋆
    array (t := i8) stR.pTileAssign sbR.tileAssignBs ⋆ array64 stR.pTileTheta sbR.tileThetaWs ⋆
    array64 stR.pTileF64 sbR.tileF64Ws ⋆ array64 stR.pTileU64 sbR.tileU64Ws ⋆
    array64 stR.pTileClG sbR.tileClGWs ⋆ array64 stR.pTileMpMax sbR.tileMpMaxWs ⋆
    array64 stR.pTileMpCnt sbR.tileMpCntWs ⋆ array64 stR.pCjBuf sbR.cjWs ⋆
    array64 stR.pTmpBeta sbR.tmpBetaWs ⋆ array64 certPtr cws ⋆
    array64 probPtr (pws.take 8) ⋆ bytes (workPtr + BitVec.ofNat 64 o18) tailBs ⋆ R)

@[expose] public def cbWorkRest (workPtr : BitVec 64)
    (o0 o1 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 : Nat)
    (stW0 : List (BitVec 64)) (sb0 : L0C1Bufs) (tailBs : List UInt8) : Mem 64 → Prop :=
  Shield (array64 (workPtr + BitVec.ofNat 64 o0) sb0.poolPHiWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o1) sb0.poolBetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o3) stW0 ⋆
    array64 (workPtr + BitVec.ofNat 64 o4) sb0.w2nWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o5) sb0.colNormHiWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o7) sb0.stackAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o8) sb0.stackMmWs ⋆
    array (t := i8) (workPtr + BitVec.ofNat 64 o9) sb0.tileAssignBs ⋆
    array64 (workPtr + BitVec.ofNat 64 o10) sb0.tileThetaWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o11) sb0.tileF64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o12) sb0.tileU64Ws ⋆
    array64 (workPtr + BitVec.ofNat 64 o13) sb0.tileClGWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o14) sb0.tileMpMaxWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o15) sb0.tileMpCntWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o16) sb0.cjWs ⋆
    array64 (workPtr + BitVec.ofNat 64 o17) sb0.tmpBetaWs ⋆
    bytes (workPtr + BitVec.ofNat 64 o18) tailBs)

public theorem cb_unpack_err {H A3 A6 P0 A2 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17
  A18 R : Mem 64 → Prop} :
    (H ⋆ A3 ⋆ A6 ⋆ (P0 ⋆ A2 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by ac_rfl

public theorem with_j_sep {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {e : Expr Val Cont ts} {J : Cont []} {P : List (BitVec 64) → Mem 64 → Prop} {R : Mem 64 → Prop}
    {xs : List (BitVec 64)} {m : Mem 64}
    (h : (P xs ⋆ R) m) (hlen : xs.length = 39)
    (hmk : ∀ (xs' : List (BitVec 64)) (m' : Mem 64), xs'.length = 39 → (P xs' ⋆ R) m' → J () m')
    (k : J () m → wp Γ Q X e m) : wp Γ Q X e m := k (hmk xs m hlen h)

public theorem cb_cs_rep1 {P0 P1 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 R
  : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    ((P0 ⋆ P1) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_cs_rep2 {Pr P8 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 R
  : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ (C ⋆ (P8 ⋆ H ⋆ A18 ⋆ R))) := by ac_rfl

public theorem cb_cs_pack_out {P0 P1 S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
  A18 R : Mem 64 → Prop} :
    ((P0 ⋆ P1) ⋆ ((S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17) ⋆ C ⋆ H ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ P1 ⋆ S ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by ac_rfl

public theorem cb_cs_rep_eff {H S C6 Pr C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 Rt
    : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ Rt)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ (C ⋆ (H ⋆ Rt))) := by ac_rfl

public theorem cb_cs_pack_eff {Pr S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
    Rt : Mem 64 → Prop} :
    (H ⋆ S ⋆ A6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ Rt)) =
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ C ⋆ H ⋆ Rt) := by ac_rfl

public theorem with_wp_st_mem {Γ : Env} {ts : List Ty} {Q : Post ts} {X : XPost}
    {e : Expr Val Cont ts} {P : Mem 64 → Prop} {m : Mem 64}
    (h : P m) (k : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m := k m h

public theorem cb_after_cs_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      compPtrV : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {stInit : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {R Rtail : Mem 64 → Prop} {mCs : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF000000C0#64) = 0#64)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      array64 certPtr cws =
        (array64 certPtr (cws.take 8) ⋆
         array64 (certPtr + 64#64) ((cws.drop 8).take ph3.toNat) ⋆
         (if l0c1HasCompDist flagsBit then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
           ph3.toNat))) ((cws.drop (8 + ph3.toNat)).take ph3.toNat) else emp) ⋆
         array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
           if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
           (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))))
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hValEff : ValidatedL0C1Prob psEff pbP P)
    (hObbtHyp : l0c1HasObbt flagsBit = true →
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      psEff.pHi = (workPtr + BitVec.ofNat 64 L.o17) + BitVec.ofNat 64 (8 * P.p) ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧ (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j))
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hStFields :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      stInit.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 ∧
      stInit.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 ∧
      stInit.pWork2n = workPtr + BitVec.ofNat 64 L.o4 ∧
      stInit.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 ∧
      stInit.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 ∧
      stInit.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 ∧
      stInit.pStackMm = workPtr + BitVec.ofNat 64 L.o8 ∧
      stInit.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 ∧
      stInit.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 ∧
      stInit.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 ∧
      stInit.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 ∧
      stInit.pTileClG = workPtr + BitVec.ofNat 64 L.o13 ∧
      stInit.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 ∧
      stInit.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 ∧
      stInit.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 ∧
      stInit.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 ∧
      stInit.flags = flagsBit ∧ stInit.cardK = kBit ∧
      stInit.poolM = poolMBV ∧ stInit.maxDepth = maxDBV ∧
      stInit.nComps = nCompsBit ∧ stInit.nEvents = nEventsBit ∧
      stInit.stride = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) ∧
      stInit.poolLen = 0#64 ∧ stInit.sp = 0#64 ∧ stInit.tileCnt = 0#64 ∧
      stInit.curPos = BitVec.ofNat 64 (8 + ph3.toNat +
        if l0c1HasCompDist flagsBit then ph3.toNat else 0) ∧
      stInit.leavesChecked = 0#64 ∧ stInit.deltaMin = dminBit ∧ stInit.minDLo = ivPInfBits)
    (hCsOk : CsConstsOk P.n stInit.nCoeffHi stInit.etaN)
    (hPackCb : ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
      (sbR : L0C1Bufs) (mF : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      ows.length = 8 →
      stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
      stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
      stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
      stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
      stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
      stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
      stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
      stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
      stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
      stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
      stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
      stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
      stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
      stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
      stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
      stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
      pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
      pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
      (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
        array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hmCs :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (cell64 (workPtr + BitVec.ofNat 64 L.o3 + 88#64) stInit.pColNormOk ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          l0c1StCnOkRest (workPtr + BitVec.ofNat 64 L.o3) stInit ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17
            psEff pbP cws sb0 Rtail)) mCs)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbAfterCsSub certPtr workPtr clenW poolMBV ph3
      (workPtr + BitVec.ofNat 64 L.o2) (certPtr + 64#64) compPtrV (workPtr +
        BitVec.ofNat 64 L.o3)) mCs := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3
  let o4 := L.o4; let o5 := L.o5; let o6 := L.o6; let o7 := L.o7
  let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
  let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17
  change wp Γ Q X (cbAfterCsSub certPtr workPtr clenW poolMBV ph3
    (workPtr + BitVec.ofNat 64 o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 o3)) mCs
  rw [cbAfterCsSlice_eq]
  generalize hkRep : cbAfterReplaySub workPtr poolMBV (workPtr + BitVec.ofNat 64 o3) = kRep
  unfold cbAfterCsSlice
  rcases hStFields with
    ⟨hF0, hF1, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14, hF15, hF16, hF17,
     hFfl, hFk, hFm, hFd, hFnc, hFne, hFstr, hFpl, hFsp, hFtc, hFcp, hFlc, hFdm, hFmd⟩
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  have hcws58 : cws.length < 2 ^ 58 := by
    have h8c : 8 * cws.length = cb.length := by rw [← hcwsB, bytes64_length]
    exact Nat.lt_of_mul_lt_mul_left (a := 8) (Nat.lt_trans (h8c.symm ▸ hcb60) (by decide))
  let RbufsEff : Mem 64 → Prop :=
    cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
      psEff pbP cws sb0 Rtail
  let RcnLoopSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      l0c1StCnOkRest (workPtr + BitVec.ofNat 64 o3) stInit ⋆ RbufsEff)
  have hmCs' : (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RcnLoopSh) mCs := hmCs
  clear hmCs
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) mC =>
      ∃ cnOk : List (BitVec 8),
        (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 o6) cnOk ⋆ RcnLoopSh) mC ∧
        cnOk.length = bwenAlign8 ph3.toNat ∧ jBV.toNat ≤ ph3.toNat ∧
        ∀ k < jBV.toNat, cnOk.getD k 0#8 = 0#8)
    (fun (jBV, ()) _ => ph3.toNat - jBV.toNat)
    (fun Jc hJc => by
      sym => fsteps; tactic =>
        exact ⟨sb0.colNormOkBs, hmCs', hsb0Wf.2.2.2.2.1, Nat.zero_le _,
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun Jc (jBV, ()) mC ⟨cnOk, hmC, hcnOkL, hjLe, hcnZero⟩ ihc => ?_)
  by_cases hjDone : ph3.toNat ≤ jBV.toNat
  · let sbInit : L0C1Bufs := { sb0 with colNormOkBs := cnOk }
    have hsbInitWf : L0C1BufsWf P.n P.p stInit.poolM.toNat stInit.maxDepth.toNat sbInit := by
      rw [hPn, hPp, hFm, hFd, hPoolMEq, hMaxDEq]
      exact ⟨hsb0Wf.1, hsb0Wf.2.1, hsb0Wf.2.2.1, hsb0Wf.2.2.2.1, hcnOkL,
        hsb0Wf.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hCnInit : ColNormCacheOk P pbP sbInit.colNormHiWs sbInit.colNormOkBs := fun j hnz =>
      absurd (hcnZero j.val (Nat.lt_of_lt_of_le (hPp ▸ j.isLt) hjDone)) hnz
    let Rrep : Mem 64 → Prop :=
      array64 certPtr cws ⋆
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆ Rtail)
    have hmRep : (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit sbInit ⋆ Rrep) mC := by
      have hmC' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
        0#64] ⋆
          BwenL0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 o6) cnOk ⋆ RbufsEff) mC := by
        rw [l0c1StMem_split_cnOk]; dsimp only [RcnLoopSh] at hmC; unfold Shield at hmC
        exact sep_cast hmC (by ac_rfl)
      dsimp only [RbufsEff] at hmC'; unfold cbBufsEffSh Shield at hmC'
      unfold L0C1StateMem; rw [hF0, hF1, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14,
        hF15, hF16, hF17]
      dsimp only [sbInit, Rrep]; exact cb_cs_rep_eff ▸ hmC'
    have hCertRoRep : L0C1CertRo stInit.flags (certPtr +
      64#64) compPtrV certPtr lam0Ws compWs cws Rrep := by
      rw [hFfl, hCompPtrEq]; dsimp only [lam0Ws, compWs, Rrep]
      exact array64_cert_to_certRo hpM hcwsTail
    have hTailLt64 :
        8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) < 2 ^ 64 := by
      have h1 : (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ ph3.toNat := by
        by_cases h : l0c1HasCompDist flagsBit = true <;> simp [h]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hpM 8) (Nat.le_trans h1 hpM))
        (by decide)
    have hAlignLt64 : bwenAlign8 ph3.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (nat_bwenAlign8_ub hpM) (by decide)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine head_wp_call
          (vs := (workPtr + BitVec.ofNat 64 o2, certPtr + 64#64, compPtrV, certPtr, clenW,
            workPtr + BitVec.ofNat 64 o3, ())) rfl
          (hReplay _ mC _ X
            ⟨psEff, pbP, P, lam0Ws, compWs, cws, stInit, sbInit, Rrep, hmRep,
              hCertRoRep, hValEff, by rw [hPp]; exact hCertSp.1,
              fun hcd => by rw [hFfl] at hcd; rw [hPp]; exact hCertSp.2.1 hcd,
              hclenDiv, hcwsGe8, hcws58,
              by rw [hFfl, hFlagsEq], by rw [hFne, hNeEq],
              by rw [hFcp, hFfl, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64]; rfl,
              by rw [hFcp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64, hclenDiv]
                 exact hcwsTail,
              hTolF, hTolNN, hsbInitWf,
              by rw [hFstr, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlignLt64],
              by rw [hFk, hPp]; exact hkLeP,
              by rw [hFm, hPoolMEq]; exact hM1,
              by rw [hFm, hPoolMEq]; exact hMM,
              by rw [hFd, hMaxDEq]; exact hd1,
              by rw [hFd, hMaxDEq, hPp]; exact hdM,
              hFpl, hFlc, hCsOk, hCnInit,
              fun hob => by rw [hFfl] at hob; rw [hF17]; exact hObbtHyp hob,
              fun hme => by rw [hFfl] at hme; rw [ite_eq_left hme] at hDminOk; rw [hFdm]; exact
                hDminOk,
              ⟨by rw [hFfl, hFnc]; exact hValidP, hLam0Fin⟩,
              fun okR pbR stR sbR mR hPtR hxR hyR hlpR hlnR hrhoR hloR hhiRL hnoObR hWfR hmR
                hRepPost => ?_⟩)
        have hWfR0 : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
            sbR := by
          rw [← hPn, ← hPp, ← hPoolMEq, ← hMaxDEq, ← hFm, ← hFd]; exact hWfR
        have hFailPack : ∀ (stF : BwenL0C1StateStruct) (mF : Mem 64), L0C1PtEq stF stInit →
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
              array64 stF.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF →
            ∀ (ows : List (BitVec 64)) (mF' : Mem 64), ows.length = 8 →
            (array64 workPtr ows ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
              array64 stF.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws Rtail) mF' →
            ∃ wb' : List UInt8, wb'.length = wb.length ∧
              bytes64 ows = wb'.take 64 ∧
              bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
              bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
                (l0c1PoolM flagsBit * ph3.toNat)) ∧
              (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF' := by
          intro stF _ hPtF _ ows mF' howL hmF'
          refine hPackCb ows pbR stF sbR mF' howL
            (hPtF.1.trans hF0) (hPtF.2.1.trans hF1) (hPtF.2.2.1.trans hF4)
            (hPtF.2.2.2.1.trans hF5) (hPtF.2.2.2.2.1.trans hF6) (hPtF.2.2.2.2.2.1.trans hF7)
            (hPtF.2.2.2.2.2.2.1.trans hF8) (hPtF.2.2.2.2.2.2.2.1.trans hF9)
            (hPtF.2.2.2.2.2.2.2.2.1.trans hF10) (hPtF.2.2.2.2.2.2.2.2.2.1.trans hF11)
            (hPtF.2.2.2.2.2.2.2.2.2.2.1.trans hF12) (hPtF.2.2.2.2.2.2.2.2.2.2.2.1.trans hF13)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF14)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF15)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF16)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF17)
            hxR hyR hlpR hlnR hrhoR hloR (by rw [← hPp]; exact hhiRL)
            (fun hno => hnoObR (by rw [hFfl]; exact hno)) hWfR0 ?_
          unfold L0C1StateMem BwenL0C1StateMem; rw [l0c1StList_eq]
          unfold cbOutEffSh Shield at hmF'; exact sep_cast hmF' (by ac_rfl)
        cases okR
        · have hmRUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
              0#64, 0#64] ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stR) ⋆
              array64 stR.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stR sbR cws Rtail) mR := by
            unfold L0C1StateMem BwenL0C1StateMem at hmR; rw [l0c1StList_eq] at hmR
            dsimp only [Rrep] at hmR; unfold cbOutEffSh Shield; exact sep_cast hmR (by ac_rfl)
          have hPackErr := hFailPack stR mR hPtR hmRUnp
          have hmErrPre : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
              0#64, 0#64] ⋆
              cell64 (workPtr + BitVec.ofNat 64 o3 + 32#64) stR.cert.err_code ⋆
              Shield (l0c1StErrRest (workPtr + BitVec.ofNat 64 o3) stR ⋆
                array64 stR.pPoolPHi sbR.poolPHiWs ⋆
                cbOutEffSh certPtr workPtr o2 psEff pbR stR sbR cws Rtail)) mR := by
            rw [l0c1StMem_split_err] at hmRUnp; unfold Shield; exact sep_cast hmRUnp (by ac_rfl)
          clear hmRUnp hmR
          generalize hstPtrR : workPtr + BitVec.ofNat 64 o3 = stPtrR at hmErrPre hPackErr ⊢
          sym => fsteps; tactic =>
            rename_i hmPost
            subst hstPtrR
            refine (hPackErr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, stR.cert.err_code, 0#64,
              0#64, 0#64] _ rfl ?_).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
              hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
            rw [l0c1StMem_split_err]; unfold Shield at hmPost; exact sep_cast hmPost (by ac_rfl)
        obtain ⟨hplPos, hplLeM, hlcPos, hmdFin, hCnR, hPoolFinR, ⟨hiR, hboxR, hValR⟩, hInvR⟩ :=
          hRepPost rfl
        rw [hFm] at hplLeM; rw [hFfl] at hlcPos; rw [hFfl, hFk, hFdm, hFm] at hInvR
        -- Step 8b: call `l0c1_certify_unseen_x(prob, st)` to self-certify all unseen `X` columns!
        sym =>
          fstep; ftactic =>
            refine head_wp_call
              (vs := (workPtr + BitVec.ofNat 64 o2, workPtr + BitVec.ofNat 64 o3, ())) rfl
              (hCertUnseenX _ mR _ X
                ⟨psEff, pbR, unifiedProbWithHi P hiR hboxR, stR, sbR, Rrep, hmR, hValR,
                  by rw [hPtR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hPtR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hWfR,
                  hCnR,
                  fun okU stU mU hPtU hplU _ _ _ hlcU hmdU hmU hPostU => ?_⟩)
            have hPtUR := l0c1PtEq_trans hPtU hPtR
            have hmUUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
                0#64, 0#64] ⋆
                array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stU) ⋆
                array64 stU.pPoolPHi sbR.poolPHiWs ⋆
                cbOutEffSh certPtr workPtr o2 psEff pbR stU sbR cws Rtail) mU := by
              unfold L0C1StateMem BwenL0C1StateMem at hmU; rw [l0c1StList_eq] at hmU
              dsimp only [Rrep] at hmU; unfold cbOutEffSh Shield; exact sep_cast hmU (by fperm)
            have hPackU := hFailPack stU mU hPtUR hmUUnp
            clear hmU
            cases okU
            · have hmErrPre : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64,
                  0#64, 0#64, 0#64] ⋆
                  cell64 (workPtr + BitVec.ofNat 64 o3 + 32#64) stU.cert.err_code ⋆
                  Shield (l0c1StErrRest (workPtr + BitVec.ofNat 64 o3) stU ⋆
                    array64 stU.pPoolPHi sbR.poolPHiWs ⋆
                    cbOutEffSh certPtr workPtr o2 psEff pbR stU sbR cws Rtail)) mU := by
                rw [l0c1StMem_split_err] at hmUUnp; unfold Shield; exact sep_cast hmUUnp (by fperm)
              clear hmUUnp
              generalize hstPtrU : workPtr + BitVec.ofNat 64 o3 = stPtrU at hmErrPre hPackU ⊢
              sym => fsteps; tactic =>
                rename_i hmPost
                subst hstPtrU
                refine (hPackU [0#64, ivNInfBits, ivPInfBits, ivPInfBits, stU.cert.err_code, 0#64,
                  0#64, 0#64] _ rfl ?_).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
                  hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
                rw [l0c1StMem_split_err]; unfold Shield at hmPost; exact sep_cast hmPost (by fperm)
            have hXFinP : ∀ (i : Fin P.n) (j : Fin P.p),
                f64IsFinite (pbP.xWs.getD (j.val * P.n + i.val) 0#64) = true := by
              have h := hPostU rfl; rw [hxR] at h; exact h
            have hDecP : decodeProbWords pws = some P :=
              exists_decodeProbWords_of_validated_allXFin hLayout hValP hXFinP
            have hPostRep := cb_after_replay_wp (X := X) hSubHi hLayout hValP hDecP
              (by rw [← hNcEq]; exact hValidP) hLam0Fin hpwsB hcwsB
              hcwsGe8 hMagic hVer hTolF hTolNN hFlagsMask hM1 hMM hd1 hdM hDminOk hkLeP
              hPp hPoolMEq ⟨hCertSp.1, hCertSp.2.1, hCertSp.2.2.1, hCertSp.2.2.2.1, trivial⟩
              (by rw [hFm, hFd, hMaxDEq] at hWfR; exact hWfR)
              (hplU ▸ hplPos) (hplU ▸ hplLeM) (hlcU ▸ hlcPos) (hmdU ▸ hmdFin)
              (hplU ▸ hPoolFinR) (hplU ▸ hInvR)
              hFlagsEq hKEq hDminEq hmUUnp hPackU hQ
            dsimp only
            sym =>
              fstep; tactic => subst hkRep; exact hPostRep
  · have hjLt : jBV.toNat < ph3.toNat := Nat.lt_of_not_ge hjDone
    have hj1 := bv64_add1_toNat jBV (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    have hStrGe : ph3.toNat ≤ bwenAlign8 ph3.toNat := nat_bwenAlign8_le ph3.toNat
    have hjLtLen : jBV.toNat < cnOk.length := hcnOkL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    rw [hF6] at hmC
    sym =>
      fsteps_nogrp
      · tactic => rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
      · tactic =>
          rename_i pk hpk _ hmPost
          refine ⟨pk, by rw [hF6]; exact sep_cast hmPost (by ac_rfl),
            by rw [hpk, List.length_set, hcnOkL], by rw [hj1]; exact hjLt, fun k hk => ?_⟩
          rw [hj1] at hk; rw [hpk, FrameHelpers.list_set_getD_eq _ _ _ _ _ hjLtLen]
          by_cases hkj : k = jBV.toNat
          · rw [ite_eq_left hkj]
          · rw [ite_eq_right hkj]
            exact hcnZero k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)

/-! ## 9. OBBT Branch Separation-Algebra & Packing Helpers -/

public theorem cb_obbt_pack_err_yes {H S C6 P2 A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17
    PX PY PLP PLN PRH PLO PHI P8 EHI TR C R : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆
      A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R))) =
    ((P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ C ⋆
      (H ⋆ A0 ⋆ A1 ⋆ P2 ⋆ S ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR)) ⋆ R) := by ac_rfl

public theorem cb_obbt_pack_cb_yes {P2 PX PY PLP PLN PRH PLO EHI S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11
    A12 A13 A14 A15 A16 A17 C H PHI P8 TR R : Mem 64 → Prop} :
    ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆
      (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17) ⋆
      C ⋆ H ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R)) =
    ((P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ C ⋆
      (H ⋆ A0 ⋆ A1 ⋆ P2 ⋆ S ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR)) ⋆ R) := by ac_rfl

public theorem cb_obbt_unp_copy {P2 PX PY PLP PLN PRH PLO PHI P8 EHI TR H S C6 C A0 A1 A4 A5 A7
    A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 R : Mem 64 → Prop} :
    (P2 ⋆ PHI ⋆ EHI ⋆ (S ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆
      A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) =
    (S ⋆ (H ⋆ C6 ⋆ ((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ EHI) ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆
      A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ (PHI ⋆ P8 ⋆ TR ⋆ R)))) := by ac_rfl

public theorem cb_obbt_unpack_nonneg {S H C6 P0 P1 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    (S ⋆ (H ⋆ C6 ⋆ (P0 ⋆ P1 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) =
    ((P0 ⋆ P1) ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_obbt_repack_nn_fail {H S C6 Pr P8 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    (H ⋆ ((Pr ⋆ P8) ⋆ (S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) =
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_obbt_repack_no {Pr P8 S H C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 A18 R : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (S ⋆ (H ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ (P8 ⋆ A18 ⋆ R)))) := by ac_rfl

public theorem cb_obbt_pack_err_no {H S C6 Pr C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 P8 A18 R : Mem 64 → Prop} :
    (H ⋆ S ⋆ C6 ⋆ (Pr ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17 ⋆ (P8 ⋆ A18 ⋆ R))) =
    ((Pr ⋆ P8) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_obbt_pack_cb_no {Pr S A0 A1 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 C H
    P8 A18 R : Mem 64 → Prop} :
    (Pr ⋆ (S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆
      A17) ⋆ C ⋆ H ⋆ (P8 ⋆ A18 ⋆ R)) =
    ((Pr ⋆ P8) ⋆ ((S ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
      A16 ⋆ A17) ⋆ C ⋆ H ⋆ A18 ⋆ R)) := by ac_rfl

public theorem cb_obbt_nn_pre {Pr P8 Rest : Mem 64 → Prop} :
    ((Pr ⋆ P8) ⋆ Rest) = (Pr ⋆ (P8 ⋆ Rest)) := by ac_rfl

public theorem cb_obbt_nn_fail_sh {PrP8 S H C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
    A17 A18 R : Mem 64 → Prop} :
    (PrP8 ⋆ (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (H ⋆ (PrP8 ⋆ (S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R))) := by ac_rfl

public theorem cb_obbt_nn_fail_out {P0 P1 H S C6 C A0 A1 A4 A5 A7 A8 A9 A10 A11 A12 A13 A14 A15
    A16 A17 A18 R : Mem 64 → Prop} :
    ((P0 ⋆ P1) ⋆ (H ⋆ S ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18 ⋆ R)) =
    (P0 ⋆ C ⋆ (H ⋆ A0 ⋆ A1 ⋆ P1 ⋆ S ⋆ A4 ⋆ A5 ⋆ C6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆
      A15 ⋆ A16 ⋆ A17 ⋆ A18) ⋆ R) := by ac_rfl

public theorem cb_obbt_to_copy0 {P2 PX PY PLP PLN PRH PLO PHI P8 S H C6 C A0 A1 A4 A5 A7 A8 A9
    A10 A11 A12 A13 A14 A15 A16 A17 EHI TR R : Mem 64 → Prop} :
    (((P2 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ PHI) ⋆ P8) ⋆
      (S ⋆ H ⋆ C6 ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆
        A16 ⋆ A17 ⋆ (EHI ⋆ TR) ⋆ R)) =
    (S ⋆ (P2 ⋆ PHI ⋆ EHI ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) := by ac_rfl

public theorem cb_obbt_to_loop0 {S P2 PHI EHI H C6 P8 PX PY PLP PLN PRH PLO C A0 A1 A4 A5 A7 A8
    A9 A10 A11 A12 A13 A14 A15 A16 A17 TR R : Mem 64 → Prop} :
    (S ⋆ (P2 ⋆ PHI ⋆ EHI ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) =
    (P2 ⋆ PHI ⋆ EHI ⋆ (S ⋆ H ⋆ C6 ⋆ P8 ⋆ PX ⋆ PY ⋆ PLP ⋆ PLN ⋆ PRH ⋆ PLO ⋆ C ⋆ A0 ⋆ A1 ⋆ A4 ⋆ A5 ⋆
      A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ TR ⋆ R)) := by ac_rfl

public abbrev CbPackPred (probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64)
    (pb cb wb : List UInt8) (cws : List (BitVec 64)) (psEff : BwenL0C1ProbStruct)
    (pbP : L0C1ProbBufs) (R Rtail : Mem 64 → Prop) : Prop :=
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  ∀ (ows : List (BitVec 64)) (pbR : L0C1ProbBufs) (stR : BwenL0C1StateStruct)
    (sbR : L0C1Bufs) (mF : Mem 64),
    ows.length = 8 →
    stR.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 →
    stR.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 →
    stR.pWork2n = workPtr + BitVec.ofNat 64 L.o4 →
    stR.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 →
    stR.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 →
    stR.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 →
    stR.pStackMm = workPtr + BitVec.ofNat 64 L.o8 →
    stR.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 →
    stR.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 →
    stR.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 →
    stR.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 →
    stR.pTileClG = workPtr + BitVec.ofNat 64 L.o13 →
    stR.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 →
    stR.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 →
    stR.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 →
    stR.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 →
    pbR.xWs = pbP.xWs → pbR.yWs = pbP.yWs → pbR.lpWs = pbP.lpWs → pbR.lnWs = pbP.lnWs →
    pbR.rhoWs = pbP.rhoWs → pbR.loWs = pbP.loWs → pbR.hiWs.length = ph3.toNat →
    (l0c1HasObbt flagsBit = false → pbR.hiWs = pbP.hiWs) →
    L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sbR →
    (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbR ⋆
      L0C1StateMem (workPtr + BitVec.ofNat 64 L.o3) stR sbR ⋆
      array64 certPtr cws ⋆ array64 workPtr ows ⋆ Rtail) mF →
    ∃ wb' : List UInt8, wb'.length = wb.length ∧
      bytes64 ows = wb'.take 64 ∧
      bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
      bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
        (l0c1PoolM flagsBit * ph3.toNat)) ∧
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF

public theorem cb_obbt_mk_pack_yes {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {sb0 : L0C1Bufs} {R : Mem 64 → Prop}
    (hwb60 : wb.length < 2 ^ 60)
    (htailLen : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18 +
      tailBs.length = wb.length)
    (htailGe : 8 * ph3.toNat ≤ tailBs.length)
    (hPp : P.p = ph3.toNat)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    let psEff : BwenL0C1ProbStruct := { psP with pHi := workPtr + BitVec.ofNat 64 L.o18 }
    let Rtail : Mem 64 → Prop :=
      array64 psP.pHi pbP.hiWs ⋆ array64 probPtr (pws.take 8) ⋆
      bytes (workPtr + BitVec.ofNat 64 L.o18 + BitVec.ofNat 64 (8 * ph3.toNat))
        (tailBs.drop (8 * ph3.toNat)) ⋆ R
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rtail := by
  intro L psEff Rtail
  have hProbBytes := (parsedL0C1Prob_bytes_eq hLayout).2.2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · intro ows stW' m' how hstL' hm'
    let tailBs' := bytes64 pbP.hiWs ++ tailBs.drop (8 * ph3.toNat)
    have hhiLP : pbP.hiWs.length = ph3.toNat := by rw [← hPp]; exact hValP.hhiL
    have ht'L : tailBs'.length = tailBs.length := by
      dsimp only [tailBs']
      rw [List.length_append, bytes64_length, hhiLP, List.length_drop, Nat.add_sub_of_le htailGe]
    have htail60 : tailBs.length < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (htailLen ▸ Nat.le_add_left _ _) hwb60
    have hJTail := join_u64_region (a := workPtr + BitVec.ofNat 64 L.o18)
      (ws := pbP.hiWs) (rest := tailBs.drop (8 * ph3.toNat)) hhiLP
      (by rw [List.length_drop, Nat.add_sub_of_le htailGe]; exact htail60)
    obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ :=
      hWorkRejoin ows psEff.toWords stW' sb0 tailBs' how rfl hstL' hsb0Wf ht'L
    refine hQ 0#64 wb' m' hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
    unfold cbBufsEffSh Shield L0C1ProbMem BwenL0C1ProbMem at hm'
    dsimp only [Rtail] at hm'
    have h1 := cb_obbt_pack_err_yes ▸ hm'
    rw [hJTail, ← hProbBytes, hpwsB, hwb'Eq, ← hCertArr] at h1; exact h1
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      hxR hyR hlpR hlnR hrhoR hloR hhiRL _ hWfR0 hmF
    let tailBs' := bytes64 pbR.hiWs ++ tailBs.drop (8 * ph3.toNat)
    have ht'L : tailBs'.length = tailBs.length := by
      dsimp only [tailBs']
      rw [List.length_append, bytes64_length, hhiRL, List.length_drop, Nat.add_sub_of_le htailGe]
    have htail60 : tailBs.length < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (htailLen ▸ Nat.le_add_left _ _) hwb60
    have hJTail := join_u64_region (a := workPtr + BitVec.ofNat 64 L.o18)
      (ws := pbR.hiWs) (rest := tailBs.drop (8 * ph3.toNat)) hhiRL
      (by rw [List.length_drop, Nat.add_sub_of_le htailGe]; exact htail60)
    obtain ⟨wb', hwb'L, ht1, ht2, ht3, hwb'Eq⟩ :=
      hWorkRejoin ows psEff.toWords (l0c1StList stR) sbR tailBs' how rfl rfl hWfR0 ht'L
    refine ⟨wb', hwb'L, ht1, ht2, ht3, ?_⟩
    unfold L0C1ProbMem BwenL0C1ProbMem L0C1StateMem BwenL0C1StateMem at hmF
    rw [l0c1StList_eq, h0, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      hxR, hyR, hlpR, hlnR, hrhoR, hloR] at hmF
    dsimp only [Rtail] at hmF
    have hm1' := cb_obbt_pack_cb_yes ▸ hmF
    rw [hJTail, ← hProbBytes, hpwsB, hwb'Eq, ← hCertArr] at hm1'; exact hm1'

public theorem cb_obbt_mk_pack_no {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs}
    {sb0 : L0C1Bufs} {R : Mem 64 → Prop}
    (hobF : l0c1HasObbt flagsBit = false)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hProbSpEq :
      (bytes probPtr (bytes64 pws) ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 (64 +
        l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8)) psP) =
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 (64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit *
        ph3.toNat * 8)) psP pbP ⋆ array64 probPtr (pws.take 8)))
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) → Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    let Rtail : Mem 64 → Prop :=
      array64 probPtr (pws.take 8) ⋆ bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs ⋆ R
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psP pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psP pbP R Rtail := by
  intro L Rtail
  have ho2Def : L.o2 = 64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8 := rfl
  refine ⟨?_, ?_⟩
  · intro ows stW' m' how hstL' hm'
    obtain ⟨wb', hwb'L, _, _, _, hwb'Eq⟩ :=
      hWorkRejoin ows psP.toWords stW' sb0 tailBs how rfl hstL' hsb0Wf rfl
    refine hQ 0#64 wb' m' hwb'L (Or.inl rfl) ?_ (fun h => nomatch h)
    unfold cbBufsEffSh Shield at hm'; dsimp only [Rtail] at hm'
    have h1 := cb_obbt_pack_err_no ▸ hm'
    rw [ho2Def, ← hProbSpEq, ← ho2Def, hpwsB] at h1
    rw [← hwb'Eq, hCertArr]; unfold BwenL0C1ProbMem at h1; exact cb_obbt_nn_fail_out ▸ h1
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      hxR hyR hlpR hlnR hrhoR hloR _ hhiNo hWfR0 hmF
    have hpbEq : pbR = pbP := by
      cases pbR; cases pbP
      simp only [L0C1ProbBufs.mk.injEq] at hxR hyR hlpR hlnR hrhoR hloR ⊢
      exact ⟨hxR, hyR, hlpR, hlnR, hrhoR, hloR, hhiNo hobF⟩
    rw [hpbEq] at hmF
    obtain ⟨wb', hwb'L, ht1, ht2, ht3, hwb'Eq⟩ :=
      hWorkRejoin ows psP.toWords (l0c1StList stR) sbR tailBs how rfl rfl hWfR0 rfl
    refine ⟨wb', hwb'L, ht1, ht2, ht3, ?_⟩
    unfold L0C1StateMem BwenL0C1StateMem at hmF; rw [l0c1StList_eq] at hmF
    dsimp only [Rtail] at hmF
    have hm1' := cb_obbt_pack_cb_no ▸ hmF
    rw [ho2Def, ← hProbSpEq, ← ho2Def, hpwsB] at hm1'
    rw [← hwb'Eq, hCertArr]; unfold BwenL0C1ProbMem at hm1'
    rw [h0, h1, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17] at hm1'
    exact cb_cs_pack_out ▸ hm1'

public theorem cb_obbt_copy_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr effPtr pBV : BitVec 64} {psP : BwenL0C1ProbStruct}
    {hiWs effHi0 : List (BitVec 64)} {Rcopy : Mem 64 → Prop} {m1 : Mem 64}
    {Jobbt : Cont []} {hCmp}
    (hpM : pBV.toNat ≤ l0c1MaxP) (hhiL : hiWs.length = pBV.toNat)
    (heffL : effHi0.length = pBV.toNat)
    (hmLoop0 : (array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos,
        psP.pLamNeg, psP.pRho, psP.pLo, psP.pHi] ⋆
      array64 psP.pHi hiWs ⋆ array64 effPtr effHi0 ⋆ Rcopy) m1)
    (hJobbt : ∀ m',
      (array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos, psP.pLamNeg,
          psP.pRho, psP.pLo, effPtr] ⋆
        array64 psP.pHi hiWs ⋆ array64 effPtr hiWs ⋆ Rcopy) m' →
      wp Γ Q X (Expr.jump Jobbt PUnit.unit) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ {
              sig := [Ty.bits 64, Ty.bits 64],
              code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool hCmp,
              args := (Arg.var p.fst, Arg.var pBV, PUnit.unit) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                         args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) } fun p_2 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var effPtr, Arg.var p_2.fst, PUnit.unit) } fun p_3 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var probPtr, Arg.imm 72, PUnit.unit) } fun p_4 =>
            Expr.load (Ty.bits 64) (Arg.var p_4.fst) fun ld =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                        args := (Arg.var p.fst, Arg.imm 8, PUnit.unit) } fun p_5 =>
            Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var ld, Arg.var p_5.fst, PUnit.unit) } fun p_6 =>
            Expr.load (Ty.float Fmt.d) (Arg.var p_6.fst) fun ld =>
            Expr.store (Arg.var ld) (Arg.var p_3.fst)
              (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                           args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
            (Expr.let_ { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                         args := (Arg.var probPtr, Arg.imm 72, PUnit.unit) } fun p =>
            Expr.store (t := i64) (Arg.var effPtr) (Arg.var p.fst)
              (Expr.jump Jobbt PUnit.unit)))
          Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))
      m1 := by
  refine wp_loop_inv (ts := [i64])
    (fun (jjBV, ()) mL =>
      ∃ effHi : List (BitVec 64),
        (array64 probPtr [psP.n, psP.p, psP.nGroups, psP.pX, psP.pY, psP.pLamPos, psP.pLamNeg,
            psP.pRho, psP.pLo, psP.pHi] ⋆
          array64 psP.pHi hiWs ⋆ array64 effPtr effHi ⋆ Rcopy) mL ∧
        effHi.length = pBV.toNat ∧ jjBV.toNat ≤ pBV.toNat ∧
        ∀ k < jjBV.toNat, effHi.getD k 0#64 = hiWs.getD k 0#64)
    (fun (jjBV, ()) _ => pBV.toNat - jjBV.toNat)
    (fun Jcp hJcp =>
      head_wp_jump (vs := (0#64, ())) rfl rfl
        (hJcp (0#64, ()) m1 ⟨effHi0, hmLoop0, heffL, Nat.zero_le _,
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩))
    (fun Jcp (jjBV, ()) mL ⟨effHi, hmL, heffCurL, hjjLe, hjjEq⟩ ihcp => ?_)
  by_cases hjjDone : pBV.toNat ≤ jjBV.toNat
  · have heffEq : effHi = hiWs := by
      apply List.ext_getElem (heffCurL.trans hhiL.symm)
      intro k hk1 hk2
      rw [getElem_eq_getD effHi 0#64 hk1 rfl, getElem_eq_getD hiWs 0#64 hk2 rfl]
      exact hjjEq k (Nat.lt_of_lt_of_le (heffCurL ▸ hk1) hjjDone)
    rw [heffEq] at hmL
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i hmAfterStore
        exact hJobbt _ (sep_cast hmAfterStore (by fperm))
  · have hjjLt : jjBV.toNat < pBV.toNat := Nat.lt_of_not_ge hjjDone
    have hjj1 := bv64_add1_toNat jjBV
      (Nat.lt_of_le_of_lt hjjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    sym =>
      fsteps_nogrp
      · tactic => rw [hjj1]; exact Nat.sub_lt_sub_left hjjLt (Nat.lt_succ_self _)
      · tactic =>
          rename_i pkE hpkE _ hmPost
          refine ⟨pkE, sep_cast hmPost (by fperm),
            by rw [hpkE, List.length_set, heffCurL], by rw [hjj1]; exact hjjLt, fun k hk => ?_⟩
          rw [hjj1] at hk
          rw [hpkE, FrameHelpers.list_set_getD_eq _ _ _ _ _ (heffCurL ▸ hjjLt)]
          by_cases hkj : k = jjBV.toNat
          · rw [ite_eq_left hkj, hkj]; exact getElem_eq_getD hiWs 0#64 (hhiL ▸ hjjLt) rfl
          · rw [ite_eq_right hkj]
            exact hjjEq k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)

public theorem validatedL0C1Prob_with_pHi {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs}
    {P : UnifiedProb} (hValP : ValidatedL0C1Prob psP pbP P) (pHi' : BitVec 64) :
    ValidatedL0C1Prob { psP with pHi := pHi' } pbP P :=
  { hn := hValP.hn, hp := hValP.hp, hng := hValP.hng, hPng := hValP.hPng,
    hPkind := hValP.hPkind, hPgWeight := hValP.hPgWeight,
    hn1 := hValP.hn1, hnM := hValP.hnM, hp1 := hValP.hp1, hpM := hValP.hpM,
    hpXNe := hValP.hpXNe, hpYNe := hValP.hpYNe, hpLpNe := hValP.hpLpNe,
    hpLnNe := hValP.hpLnNe, hpRhoNe := hValP.hpRhoNe, hpLoNe := hValP.hpLoNe,
    hxL := hValP.hxL, hyL := hValP.hyL, hlpL := hValP.hlpL,
    hlnL := hValP.hlnL, hrhoL := hValP.hrhoL, hloL := hValP.hloL,
    hhiL := hValP.hhiL, hxVal := hValP.hxVal, hyFin := hValP.hyFin,
    hlpFin := hValP.hlpFin, hlnFin := hValP.hlnFin, hrhoFin := hValP.hrhoFin,
    hloDec := hValP.hloDec, hhiDec := hValP.hhiDec, hzero := hValP.hzero }

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytesHelpers
