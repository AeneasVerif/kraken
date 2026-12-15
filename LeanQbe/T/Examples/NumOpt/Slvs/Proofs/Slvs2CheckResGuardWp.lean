/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckResGuardWp`: FrameCalc V2.8 WPs for Residuals & GD&T Guards

Verifies `slvs2_check_residuals` (fn 24) and `slvs2_check_guards` (fn 25) with 100% FrameCalc V2.8
(`fsteps`, `fsteps_nogrp`, `floop_inv`, `fperm`, `wp_join_state_pure`, zero `bv_omega`,
zero `sep_ac`, `<= std3`, `0 sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ResGuardWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.Slvs2KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Join, Pointer, Scratch-Memory & Interval Helpers -/

private theorem wp_join1_pure_rg {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem bv32_setWidth64_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_align8_4x (n : Nat) (hn : n ≤ 65536) :
    ((4 * (BitVec.ofNat 32 n).setWidth 64 + 7) &&& ~~~7) =
      BitVec.ofNat 64 (slvs1Align8 (4 * n)) := by
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h4n : ((4 : BitVec 64) * (BitVec.ofNat 32 n).setWidth 64).toNat = 4 * n := by
    rw [bv32_setWidth64_ofNat n (by omega), BitVec.toNat_mul,
      show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h := slvs1Align8_bv_eq ((4 : BitVec 64) * (BitVec.ofNat 32 n).setWidth 64) (by omega)
  rw [h4n] at h; exact h

private theorem flags_bit1_eq_zero {f : Nat} (hf : f < 4) :
    (BitVec.ofNat 64 f &&& 1#64 = 0) ↔ (f % 2 == 1) = false := by
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem flags_bit1_ne_zero {f : Nat} (hf : f < 4)
    (hne : BitVec.ofNat 64 f &&& 1#64 ≠ 0) : (f % 2 == 1) = true := by
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact absurd rfl hne
  · rfl

private theorem bv64_eq_root_off (nn nc : Nat) (r : BitVec 64) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc + 4#64 * r =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc) + 4 * r.toNat) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_guard_off0 (nn nc al8 nv me : Nat) :
    (64 : BitVec 64) + 16 * BitVec.ofNat 64 nn + 8 * BitVec.ofNat 64 nc +
      2 * BitVec.ofNat 64 (al8 * 8) + 8 * BitVec.ofNat 64 nv + 8 * BitVec.ofNat 64 me =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_guard_off1 (nn nc al8 nv me : Nat) :
    (64 : BitVec 64) + 16 * BitVec.ofNat 64 nn + 8 * BitVec.ofNat 64 nc +
      2 * BitVec.ofNat 64 (al8 * 8) + 8 * BitVec.ofNat 64 nv + 8 * BitVec.ofNat 64 me +
      8 * BitVec.ofNat 64 me * BitVec.ofNat 64 me =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me + me * me)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_guard_idx (w0 nv : Nat) (g : BitVec 64) :
    BitVec.ofNat 64 (8 * w0) + 8#64 * BitVec.ofNat 64 nv + 4#64 * g =
      BitVec.ofNat 64 (8 * (w0 + nv) + 4 * g.toNat) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_val_ptr_add (a : Nat) :
    (512 : BitVec 64) + BitVec.ofNat 64 a = BitVec.ofNat 64 (512 + a) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_mul16_comm (k : Nat) :
    BitVec.ofNat 64 k * 16 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_add_mul16_eq (p : BitVec 64) (a b c : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c * 16#64 =
      p + BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 (16 * c) := by
  rw [BitVec.add_assoc p (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)]
  congr 1
  · congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 from rfl]
    rw [Nat.mul_comm, Nat.mul_mod 16 (c % 2 ^ 64), Nat.mod_mod, ← Nat.mul_mod]

private theorem bv64_res_ptr_eq (p : BitVec 64) (a b n : Nat) (r : BitVec 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 n * 16#64 + r * 16#64 =
      p + BitVec.ofNat 64 (a + b + 16 * n) + BitVec.ofNat 64 (16 * r.toNat) := by
  rw [BitVec.add_assoc p (BitVec.ofNat 64 a) (BitVec.ofNat 64 b),
    BitVec.add_assoc p (BitVec.ofNat 64 a + BitVec.ofNat 64 b) (BitVec.ofNat 64 n * 16#64)]
  congr 1
  · congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (16#64 : BitVec 64).toNat = 16 from rfl]
    rw [← Nat.add_mod a b, Nat.mul_comm (n % 2 ^ 64) 16,
      Nat.mul_mod 16 (n % 2 ^ 64), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 from rfl]
    rw [Nat.mul_comm]

private theorem ofInt32_ofBytes_toBytes4 (x : Int) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) = BitVec.ofInt 32 x := by
  have hmod : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofInt 32 x).toInt := by
    have hbyte : ∀ (a b : Int), a % 256 = b % 256 → UInt8.ofInt a = UInt8.ofInt b := by
      intro a b h; unfold UInt8.ofInt; congr 1; omega
    have hdiv : (BitVec.ofInt 32 x).toInt % (2 ^ 32 : Int) = x % (2 ^ 32 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
      have hlt : (x % ((2 ^ 32 : Nat) : Int)).toNat < 2 ^ 32 := by omega
      split <;> omega
    simp only [Int.toBytes, List.cons.injEq, and_true]
    exact ⟨hbyte _ _ (by omega), hbyte _ _ (by omega), hbyte _ _ (by omega), hbyte _ _ (by omega)⟩
  rw [hmod]
  simpa using BitVec.ofInt_ofBytes_toBytes 32 4 rfl (BitVec.ofInt 32 x)

private theorem u32_lo_eq {ws : List (BitVec 64)} {k : Nat} (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt))) =
      BitVec.ofNat 32 (slvs1GetU32 ws 0 (2 * k)) := by
  have htk : List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt) = Int.toBytes 4 (ws[k]'hw).toInt := rfl
  rw [htk, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (0 + 2 * k / 2) 0#64 = ws[k]'hw := by
    have hk : 0 + 2 * k / 2 = k := by omega
    rw [hk]; simp [List.getD, hw]
  unfold slvs1GetU32
  simp only [show 2 * k % 2 = 0 by omega, beq_self_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

private theorem u32_hi_eq {ws : List (BitVec 64)} {k : Nat} (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws 0 (2 * k + 1)) := by
  have hdr : List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)) =
      Int.toBytes 4 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256) := rfl
  rw [hdr, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (0 + (2 * k + 1) / 2) 0#64 = ws[k]'hw := by
    have hk : 0 + (2 * k + 1) / 2 = k := by omega
    rw [hk]; simp [List.getD, hw]
  unfold slvs1GetU32
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (1 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

private theorem u32_load_at_eq {ws : List (BitVec 64)} {w0 j off : Nat}
    (hoff : off = 8 * w0 + 4 * j) (hw : 8 * (off / 8) / 8 < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop (off - 8 * (off / 8))
      (Int.toBytes 8 (ws[8 * (off / 8) / 8]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  subst hoff
  have hw' : w0 + j / 2 < ws.length := by omega
  have hget : ws[8 * ((8 * w0 + 4 * j) / 8) / 8]'hw = ws[w0 + j / 2]'hw' := by congr 1; omega
  rw [hget]
  have hgetD : ws.getD (w0 + j / 2) 0#64 = ws[w0 + j / 2]'hw' := by simp [List.getD, hw']
  rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
  · have hrem : 8 * w0 + 4 * j - 8 * ((8 * w0 + 4 * j) / 8) = 0 := by omega
    rw [hrem, List.drop_zero]
    have htk : List.take 4 (Int.toBytes 8 (ws[w0 + j / 2]'hw').toInt) =
        Int.toBytes 4 (ws[w0 + j / 2]'hw').toInt := rfl
    rw [htk, ofInt32_ofBytes_toBytes4]
    unfold slvs1GetU32; simp only [hev, beq_self_eq_true, ↓reduceIte, hgetD]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
    have hlt := (ws[w0 + j / 2]'hw').isLt; split <;> omega
  · have hrem : 8 * w0 + 4 * j - 8 * ((8 * w0 + 4 * j) / 8) = 4 := by omega
    rw [hrem]
    have hdr : List.take 4 (List.drop 4 (Int.toBytes 8 (ws[w0 + j / 2]'hw').toInt)) =
        Int.toBytes 4 ((ws[w0 + j / 2]'hw').toInt / 256 / 256 / 256 / 256) := rfl
    rw [hdr, ofInt32_ofBytes_toBytes4]
    unfold slvs1GetU32
    simp only [hodd, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hgetD]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
    have hlt := (ws[w0 + j / 2]'hw').isLt; split <;> omega

private theorem validInput_extract {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) :
    slvs2CheckHeader ws = true ∧
    slvs2CheckPayload ws (if P.isV2 then 12 else 8) P.flags P.nVars P.mEqs P.nNodes P.nConsts
      P.nGuards = true ∧
    P.flags = slvs1GetU32 ws 0 2 ∧
    P.nVars = slvs1GetU32 ws 0 3 ∧
    P.mEqs = slvs1GetU32 ws 0 4 ∧
    P.nNodes = slvs1GetU32 ws 0 5 ∧
    P.nConsts = slvs1GetU32 ws 0 6 ∧
    P.nGuards = slvs1GetU32 ws 0 7 ∧
    ws.length * 8 = slvs1ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards ∧
    ws.length < 2 ^ 56 ∧
    P.epsRes = f64BitsToRat (ws.getD 4 0#64) ∧
    P.kappaMax = f64BitsToRat (ws.getD 5 0#64) ∧
    (∀ i : Fin P.nNodes, P.nodes i = slvs2ExtractNode ws i.val) ∧
    (∀ k : Fin P.nConsts, P.consts k = f64BitsToRat (ws.getD (8 + 2 * P.nNodes + k.val) 0#64)) ∧
    (let wEq := 8 + 2 * P.nNodes + P.nConsts
     let mU32 := slvs1Align8 (4 * P.mEqs) / 8
     let wFree := wEq + mU32
     let wXStar := wFree + mU32
     let wBRad := wXStar + P.nVars
     let wRMat := wBRad + P.mEqs
     let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
     let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
     (∀ r : Fin P.mEqs, (P.eqRoots r).val = slvs1GetU32 ws wEq r.val) ∧
     (∀ c : Fin P.mEqs, (P.freeIdx c).val = slvs1GetU32 ws wFree c.val) ∧
     (∀ v : Fin P.nVars, P.xStar v = f64BitsToRat (ws.getD (wXStar + v.val) 0#64) ∧
       f64BitsIsFinite (ws.getD (wXStar + v.val) 0#64) = true) ∧
     (∀ c : Fin P.mEqs, P.boxRad c = f64BitsToRat (ws.getD (wBRad + c.val) 0#64) ∧
       slvs1F64IsNonneg (ws.getD (wBRad + c.val) 0#64) = true) ∧
     (P.resOnly = false → ∀ r c : Fin P.mEqs,
       P.rMat r c = f64BitsToRat (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) ∧
       f64BitsIsFinite (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) = true) ∧
     (P.boxGdt = true → ∀ k : Fin P.nVars,
       P.xRad k = f64BitsToRat (ws.getD (wXRad + k.val) 0#64) ∧
       slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64) = true) ∧
     (P.boxGdt = true → ∀ g : Fin P.nGuards,
       (P.guardRoots g).val = slvs1GetU32 ws wGuard g.val)) := by
  have h := decodeSlvs2Words_valid_and_extract hV
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem validInput_valid {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) : P.Valid :=
  (decodeSlvs2Words_valid_and_extract hV).1

private theorem slvs1_valid_word_bounds {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) :
    let mU32 := slvs1Align8 (4 * P.mEqs) / 8
    let wConsts := 8 + 2 * P.nNodes
    let wEq := wConsts + P.nConsts
    let wFree := wEq + mU32
    let wXStar := wFree + mU32
    let wBRad := wXStar + P.nVars
    let wRMat := wBRad + P.mEqs
    let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
    let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
    wGuard + (if P.boxGdt ∧ P.nGuards > 0 then slvs1Align8 (4 * P.nGuards) / 8 else 0) =
      ws.length := by
  have hE := validInput_extract hV
  have hlen := hE.2.2.2.2.2.2.2.2.1
  have hfl := (validInput_valid hV).hflags
  have hws8 : 8 ≤ ws.length := by
    have hh := hE.1; unfold slvs2CheckHeader at hh
    by_cases h8 : ws.length < 8
    · rw [ite_eq_left h8] at hh; cases hh
    · omega
  have hval : slvs1ValidDims P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = true :=
    Classical.byContradiction fun hnf => by
      have h0 : slvs1ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = 0 := by
        unfold slvs1ExpectedBytes; rw [ite_eq_right hnf]
      omega
  unfold slvs1ExpectedBytes slvs1PayloadBytesRaw slvs1HdrBytes at hlen
  rw [ite_eq_left hval] at hlen
  have ha1 := slvs1Align8_div8_mul8 (4 * P.mEqs)
  have ha2 := slvs1Align8_div8_mul8 (4 * P.nGuards)
  rw [← hfl.2.1, ← hfl.2.2, Nat.mul_assoc 8 P.mEqs P.mEqs] at hlen
  dsimp only
  by_cases hro : P.resOnly = true <;> by_cases hbg : P.boxGdt = true <;>
      by_cases hng0 : 0 < P.nGuards
  · simp only [hro, hbg, hng0, and_self, ↓reduceIte] at hlen ⊢; omega
  · simp only [hro, hbg, hng0, and_false, ↓reduceIte] at hlen ⊢; omega
  · simp only [hro, hbg, Bool.false_eq_true, false_and, ↓reduceIte, gt_iff_lt] at hlen ⊢; omega
  · simp only [hro, hbg, Bool.false_eq_true, false_and, ↓reduceIte, gt_iff_lt] at hlen ⊢; omega
  · simp only [hro, hbg, hng0, Bool.false_eq_true, and_self, ↓reduceIte] at hlen ⊢; omega
  · simp only [hro, hbg, hng0, Bool.false_eq_true, and_false, ↓reduceIte] at hlen ⊢; omega
  · simp only [hro, hbg, Bool.false_eq_true, false_and, ↓reduceIte, gt_iff_lt] at hlen ⊢; omega
  · simp only [hro, hbg, Bool.false_eq_true, false_and, ↓reduceIte, gt_iff_lt] at hlen ⊢; omega

private theorem eps_nonneg_of_header {ws : List (BitVec 64)} (h : slvs2CheckHeader ws = true) :
    slvs1F64IsNonneg (ws.getD 4 0#64) = true := by
  unfold slvs2CheckHeader at h
  by_cases h8 : ws.length < 8
  · rw [ite_eq_left h8] at h; cases h
  · rw [ite_eq_right h8] at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

private theorem eps_finite_of_nonneg {u : BitVec 64} (h : slvs1F64IsNonneg u = true) :
    f64BitsIsFinite u = true := by
  unfold slvs1F64IsNonneg at h; exact (Bool.and_eq_true_iff.mp h).1

private theorem brep_fb64_sgn_pos_lo {wa : Fb64Word}
    (hpos : ∀ x : CReal, wa.Encloses x → (0 : CReal) < x) :
    wa.rad_m ≠ fb64IndetRad ∧ (0 : Rat) < (fb64ToKrawIv wa).lo := by
  have hfin : wa.rad_m ≠ fb64IndetRad := fun hind => by
    have h0 : (0 : CReal) < 0 := hpos 0 (Or.inl hind)
    exact absurd ((CReal.ofRat_lt_iff 0 0).mp h0) (by decide)
  have hlo := hpos (CReal.ofRat (fb64ToKrawIv wa).lo) (fb64_encloses_endpoints wa).1
  exact ⟨hfin, (CReal.ofRat_lt_iff 0 _).mp hlo⟩

private theorem fb64List_getD_set_ne {ws : List Fb64Word} {i j : Nat} {w : Fb64Word}
    (hne : j ≠ i) :
    (ws.set i w).getD j slvs2Fb64IndetWord = ws.getD j slvs2Fb64IndetWord := by
  unfold List.getD; rw [List.getElem?_set_ne (Ne.symm hne)]

private theorem fb64List_getD_set_self {ws : List Fb64Word} {i : Nat} {w : Fb64Word}
    (hi : i < ws.length) :
    (ws.set i w).getD i slvs2Fb64IndetWord = w := by
  unfold List.getD; rw [List.getElem?_set_self hi]; rfl

private theorem scr_read_val {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < valWs.length) (hwf : (valWs.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * j))
      (valWs.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_read_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < tmps.length) (hwf : (tmps.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * j)) (tmps.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt scrPtr tmps ⋆
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_read_res {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < resWs.length) (hwf : (resWs.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes) + BitVec.ofNat 64 (16 * j))
      (resWs.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_focus_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps.set k w') v2fWs
          valWs resWs dWs jWs ⋆ R) m' := by
  unfold Slvs2ScrMem at hm ⊢
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
    (if P.resOnly then emp
     else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
          Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆ R
  have hm1 : (Slvs2Fb64ArrayAt scrPtr tmps ⋆ rest) m := by dsimp only [rest]; fperm hm
  have hm2 := slvs2Fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Slvs2Fb64ArrayAt scrPtr (tmps.take k) ⋆
      Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Slvs2Fb64ArrayAt scrPtr (tmps.set k w') ⋆ rest) m' :=
    slvs2Fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest] at hm3; fperm hm3

private theorem fb64_copy_sep {srcPtr dstPtr : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (Fb64WordAt srcPtr w ⋆ Fb64Slot dstPtr ⋆ R) m) :
    let m1 := storeMem m i64 dstPtr w.mid_m
    let m2 := storeMem m1 i32 (dstPtr + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dstPtr + 12#64) w.exp
    loadVal m i64 srcPtr = some w.mid_m ∧
    storeOk m i64 dstPtr ∧
    loadVal m1 i32 (srcPtr + 8#64) = some w.rad_m ∧
    storeOk m1 i32 (dstPtr + 8#64) ∧
    loadVal m2 i32 (srcPtr + 12#64) = some w.exp ∧
    storeOk m2 i32 (dstPtr + 12#64) ∧
    (Fb64WordAt srcPtr w ⋆ Fb64WordAt dstPtr w ⋆ R) m3 := by
  have hm0 : (Fb64Slot dstPtr ⋆ (Fb64WordAt srcPtr w ⋆ R)) m := by fperm hm
  obtain ⟨mD, mR, hu1, hd1, ⟨dm, dr, de, hDst⟩, hRm⟩ := sep_iff.mp hm0
  have hall : (Fb64WordAt srcPtr w ⋆ (cell64 dstPtr dm ⋆ cell (t := i32) (dstPtr + 8#64) dr ⋆
      cell (t := i32) (dstPtr + 12#64) de) ⋆ R) m := by
    have h1 : ((cell64 dstPtr dm ⋆ cell (t := i32) (dstPtr + 8#64) dr ⋆
        cell (t := i32) (dstPtr + 12#64) de) ⋆ (Fb64WordAt srcPtr w ⋆ R)) m :=
      sep_iff.mpr ⟨mD, mR, hu1, hd1, hDst, hRm⟩
    fperm h1
  have hLd0 : loadVal m i64 srcPtr = some w.mid_m := by
    unfold Fb64WordAt at hall
    exact loadVal_cell64 (by fperm hall : (cell64 srcPtr w.mid_m ⋆ _) m)
  have hf0 : (cell64 dstPtr dm ⋆ (Fb64WordAt srcPtr w ⋆ cell (t := i32) (dstPtr + 8#64) dr ⋆
      cell (t := i32) (dstPtr + 12#64) de ⋆ R)) m := by fperm hall
  obtain ⟨hok0, hm1⟩ := store_cell64 w.mid_m hf0
  have hLd1 : loadVal (storeMem m i64 dstPtr w.mid_m) i32 (srcPtr + 8#64) = some w.rad_m := by
    unfold Fb64WordAt at hm1
    exact loadVal_cell (t := i32) (by decide)
      (by fperm hm1 : (cell (t := i32) (srcPtr + 8#64) w.rad_m ⋆ _) _)
  have hf1 : (cell (t := i32) (dstPtr + 8#64) dr ⋆ (Fb64WordAt srcPtr w ⋆
      cell64 dstPtr w.mid_m ⋆ cell (t := i32) (dstPtr + 12#64) de ⋆ R))
      (storeMem m i64 dstPtr w.mid_m) := by fperm hm1
  obtain ⟨hok1, hm2⟩ := store_cell (t := i32) w.rad_m (by decide) hf1
  have hLd2 : loadVal (storeMem (storeMem m i64 dstPtr w.mid_m) i32 (dstPtr + 8#64) w.rad_m)
      i32 (srcPtr + 12#64) = some w.exp := by
    unfold Fb64WordAt at hm2
    exact loadVal_cell (t := i32) (by decide)
      (by fperm hm2 : (cell (t := i32) (srcPtr + 12#64) w.exp ⋆ _) _)
  have hf2 : (cell (t := i32) (dstPtr + 12#64) de ⋆ (Fb64WordAt srcPtr w ⋆
      cell64 dstPtr w.mid_m ⋆ cell (t := i32) (dstPtr + 8#64) w.rad_m ⋆ R))
      (storeMem (storeMem m i64 dstPtr w.mid_m) i32 (dstPtr + 8#64) w.rad_m) := by fperm hm2
  obtain ⟨hok2, hm3⟩ := store_cell (t := i32) w.exp (by decide) hf2
  refine ⟨hLd0, hok0, hLd1, hok1, hLd2, hok2, ?_⟩
  change (Fb64WordAt srcPtr w ⋆
    (cell64 dstPtr w.mid_m ⋆ cell (t := i32) (dstPtr + 8#64) w.rad_m ⋆
     cell (t := i32) (dstPtr + 12#64) w.exp) ⋆ R) _
  fperm hm3

private theorem scr_copy_val_to_res {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {rt r : Nat}
    (hrt : rt < valWs.length) (hr : r < resWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    let w := valWs.getD rt slvs2Fb64IndetWord
    let sp := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * rt)
    let dp := scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes) + BitVec.ofNat 64 (16 * r)
    let m1 := storeMem m i64 dp w.mid_m
    let m2 := storeMem m1 i32 (dp + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dp + 12#64) w.exp
    loadVal m i64 sp = some w.mid_m ∧
    storeOk m i64 dp ∧
    loadVal m1 i32 (sp + 8#64) = some w.rad_m ∧
    storeOk m1 i32 (dp + 8#64) ∧
    loadVal m2 i32 (sp + 12#64) = some w.exp ∧
    storeOk m2 i32 (dp + 12#64) ∧
    (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs (resWs.set r w) dWs jWs ⋆ R) m3 := by
  have hget : valWs.getD rt slvs2Fb64IndetWord = valWs[rt]'hrt := by simp [List.getD, hrt]
  unfold Slvs2ScrMem at hm ⊢
  let vp := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
  let rp := scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)
  rw [slvs2Fb64ArrayAt_split valWs rt hrt, slvs2Fb64ArrayAt_split resWs r hr] at hm
  let rest : Mem 64 → Prop :=
    Slvs2Fb64ArrayAt vp (valWs.take rt) ⋆
    Slvs2Fb64ArrayAt (vp + BitVec.ofNat 64 (16 * (rt + 1))) (valWs.drop (rt + 1)) ⋆
    Slvs2Fb64ArrayAt rp (resWs.take r) ⋆
    Slvs2Fb64ArrayAt (rp + BitVec.ofNat 64 (16 * (r + 1))) (resWs.drop (r + 1)) ⋆
    array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    (if P.resOnly then emp
     else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
          Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆ R
  have hm1 : (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
      Fb64WordAt (rp + BitVec.ofNat 64 (16 * r)) (resWs[r]'hr) ⋆ rest) m := by
    dsimp only [vp, rp, rest]; fperm hm
  have hm2 : (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
      Fb64Slot (rp + BitVec.ofNat 64 (16 * r)) ⋆ rest) m := by
    have h0 : (Fb64WordAt (rp + BitVec.ofNat 64 (16 * r)) (resWs[r]'hr) ⋆
        (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆ rest)) m := by fperm hm1
    have h1 := fb64WordAt_to_slot h0
    fperm h1
  obtain ⟨h0, h1, h2, h3, h4, h5, hm3⟩ := fb64_copy_sep hm2
  rw [hget]
  refine ⟨h0, h1, h2, h3, h4, h5, ?_⟩
  have hrSet : (Slvs2Fb64ArrayAt rp (resWs.set r (valWs[rt]'hrt)) ⋆
      (Fb64WordAt (vp + BitVec.ofNat 64 (16 * rt)) (valWs[rt]'hrt) ⋆
       Slvs2Fb64ArrayAt vp (valWs.take rt) ⋆
       Slvs2Fb64ArrayAt (vp + BitVec.ofNat 64 (16 * (rt + 1))) (valWs.drop (rt + 1)) ⋆
       array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) (storeMem (storeMem
         (storeMem m i64 (rp + BitVec.ofNat 64 (16 * r)) (valWs[rt]'hrt).mid_m)
         i32 (rp + BitVec.ofNat 64 (16 * r) + 8#64) (valWs[rt]'hrt).rad_m)
         i32 (rp + BitVec.ofNat 64 (16 * r) + 12#64) (valWs[rt]'hrt).exp) := by
    refine slvs2Fb64ArrayAt_set hr (valWs[rt]'hrt) ?_
    dsimp only [rest] at hm3; fperm hm3
  rw [slvs2Fb64ArrayAt_split valWs rt hrt]; dsimp only [vp, rp] at hrSet ⊢; fperm hrSet

private theorem eps_cap_exists {epsBits : BitVec 64} (hnn : slvs1F64IsNonneg epsBits = true) :
    ∃ cap : BitVec 64,
      f64BitsIsFinite cap = true ∧ cap >>> 63 = 0#64 ∧
      f64BitsToRat cap = f64BitsToRat epsBits := by
  unfold slvs1F64IsNonneg at hnn
  have h1 := Bool.and_eq_true_iff.mp hnn
  rcases Bool.or_eq_true_iff.mp h1.2 with hz | hs
  · refine ⟨0#64, by decide, by decide, ?_⟩
    rw [slvs1_f64BitsToRat_zero (u := epsBits) (by unfold slvs1F64IsZero; exact hz)]
    unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits]; exact dyadicVal_zero (-1074)
  · exact ⟨epsBits, h1.1, eq_of_beq hs, rfl⟩

/-! ## 2. `slvs2_check_residuals_wp` (fn 24) -/

public theorem slvs2_check_residuals_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvs2BallAbsHiSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvs2BallAbsHiF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec) :
    ∀ xs m Q X, slvs2CheckResidualsSpec xs m Q X →
      Func.wp Γ slvs2_check_residuals.body xs m Q X := by
  dsimp [slvs2_check_residuals]
  rintro ⟨inPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, houtL, hValOk, hQ⟩
  unfold Func.wp slvs2_check_residuals_body
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnv := (validInput_valid hV).hnVars; have hme := (validInput_valid hV).hmEqs
  have hnn := (validInput_valid hV).hnNodes; have hnc := (validInput_valid hV).hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  have hmIn : (array64 inPtr ws ⋆ (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      array64 outPtr outWs ⋆ R)) m := by fperm hm
  have hNvEq : slvs1GetU32 ws 0 3 = P.nVars := hE.2.2.2.1.symm
  have hMeEq : slvs1GetU32 ws 0 4 = P.mEqs := hE.2.2.2.2.1.symm
  have hNnEq : slvs1GetU32 ws 0 5 = P.nNodes := hE.2.2.2.2.2.1.symm
  have hNcEq : slvs1GetU32 ws 0 6 = P.nConsts := hE.2.2.2.2.2.2.1.symm
  have hEpsEq : P.epsRes = f64BitsToRat (ws.getD 4 0#64) := hE.2.2.2.2.2.2.2.2.2.2.1
  have hEqRt : ∀ r : Fin P.mEqs,
      (P.eqRoots r).val = slvs1GetU32 ws (8 + 2 * P.nNodes + P.nConsts) r.val :=
    hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWsLenGe : 8 + 2 * P.nNodes + P.nConsts + slvs1Align8 (4 * P.mEqs) / 8 ≤ ws.length := by
    dsimp only at hWB; omega
  have hEpsNN := eps_nonneg_of_header hE.1
  have hEpsFin := eps_finite_of_nonneg hEpsNN
  obtain ⟨capBits, hCapF, hCapS, hCapEq⟩ := eps_cap_exists hEpsNN
  clear hE hWB hmIn
  have hNn64 : (BitVec.ofNat 32 P.nNodes).setWidth 64 = BitVec.ofNat 64 P.nNodes :=
    bv32_setWidth64_ofNat P.nNodes (by omega)
  have hNc64 : (BitVec.ofNat 32 P.nConsts).setWidth 64 = BitVec.ofNat 64 P.nConsts :=
    bv32_setWidth64_ofNat P.nConsts (by omega)
  have hAlNv := bv64_align8_4x P.nVars (by omega)
  let valPtr := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
  let resPtr := scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldNc
      have hldNv : ldNv = BitVec.ofNat 32 P.nVars :=
        (u32_hi_eq (k := 8 / 8) (by omega)).trans (by rw [hNvEq])
      have hldMe : ldMe = BitVec.ofNat 32 P.mEqs :=
        (u32_lo_eq (k := 16 / 8) (by omega)).trans (by rw [hMeEq])
      have hldNn : ldNn = BitVec.ofNat 32 P.nNodes :=
        (u32_hi_eq (k := 16 / 8) (by omega)).trans (by rw [hNnEq])
      have hldNc : ldNc = BitVec.ofNat 32 P.nConsts :=
        (u32_lo_eq (k := 24 / 8) (by omega)).trans (by rw [hNcEq])
      rw [hldNv, hldMe, hldNn, hldNc]
      clear ldNv ldMe ldNn ldNc hldNv hldMe hldNn hldNc hNvEq hMeEq hNnEq hNcEq
      obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide)
        (by fperm hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
          (array64 outPtr outWs ⋆ R)) m)
      rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      have hws4 : ws[32 / 8]'(by omega) = ws.getD 4 0#64 := by
        simp [List.getD, show 4 < ws.length by omega]
      rw [hws4]
      refine hFromF64 _ m _ X ⟨F0, hS0, fun wEps m1 hwfEps hwEps _ hm1 => ?_⟩
      have hm1' : (array64 inPtr ws ⋆
          Slvs2ScrMem scrPtr P (tmps.set 0 wEps) v2fWs valWs resWs dWs jWs ⋆
          array64 outPtr outWs ⋆ R) m1 := by
        have h := hU0 wEps m1 hm1; fperm h
      have hwEpsEnc : wEps.Encloses (CReal.ofRat P.epsRes) := by
        rw [hEpsEq]; exact hwEps hEpsFin
      clear hS0 hU0 hm hm1 hwEps hEpsFin hEpsNN hws4
      sym => fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (maxBits, r, ()) ml =>
          ∃ (tmps' resWs' : List Fb64Word),
            r.toNat ≤ P.mEqs ∧
            tmps'.length = slvs2TmpBalls ∧
            resWs'.length = P.mEqs ∧
            tmps'.getD 0 slvs2Fb64IndetWord = wEps ∧
            (array64 inPtr ws ⋆
              Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs' dWs jWs ⋆
              array64 outPtr outWs ⋆ R) ml ∧
            f64BitsIsFinite maxBits = true ∧
            maxBits >>> 63 = 0#64 ∧
            0 ≤ f64BitsToRat maxBits ∧
            f64BitsToRat maxBits ≤ P.epsRes ∧
            ∀ k : Fin P.mEqs, k.val < r.toNat →
              resWs'.getD k.val slvs2Fb64IndetWord =
                valWs.getD (P.eqRoots k).val slvs2Fb64IndetWord ∧
              (fb64ToKrawIv (valWs.getD (P.eqRoots k).val slvs2Fb64IndetWord)).absMax ≤
                f64BitsToRat maxBits)
        (μ := fun (_, r, ()) => P.mEqs - r.toNat)
      · fjump
        have h0rat : f64BitsToRat (0 : BitVec 64) = 0 := by
          unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits]
          exact dyadicVal_zero (-1074)
        refine ⟨tmps.set 0 wEps, resWs, Nat.zero_le _, by rw [List.length_set, hLens.1],
          hLens.2.2.2.1, fb64List_getD_set_self (by rw [hLens.1]; decide), hm1',
          by decide, by decide, by rw [h0rat]; decide,
          by rw [h0rat]; exact (validInput_valid hV).hepsRes,
          fun k hk => by change k.val < 0 at hk; omega⟩
      · rename_i ih tmps' resWs' hrLe htL' hrL' htmp0 hm' hMaxF hMaxS hMaxNN hMaxLe hResPre
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hrLt : r.toNat < P.mEqs := by
                have hlt : r.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
              let wEq := 8 + 2 * P.nNodes + P.nConsts
              have h4m : 4 * P.mEqs ≤ slvs1Align8 (4 * P.mEqs) := by unfold slvs1Align8; omega
              have ha8 := slvs1Align8_div8_mul8 (4 * P.mEqs)
              have hLdRt := inBuf_load_u32_at (w0 := wEq) (j := r.toNat) (by omega)
                (by fperm hm' : (array64 inPtr ws ⋆ _) _)
              have hPRt : inPtr + (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                  8#64 * (BitVec.ofNat 32 P.nConsts).setWidth 64 + 4#64 * r) =
                  inPtr + BitVec.ofNat 64 (8 * wEq + 4 * r.toNat) := by
                rw [hNn64, hNc64, bv64_eq_root_off]
              rw [← hPRt] at hLdRt
              refine ⟨_, by simpa using hLdRt, ?_⟩; sym => fsteps_nogrp; ftactic =>
              let rootFin : Fin P.nNodes := P.eqRoots ⟨r.toNat, hrLt⟩
              have hRtEq : slvs1GetU32 ws wEq r.toNat = rootFin.val :=
                (hEqRt ⟨r.toNat, hrLt⟩).symm
              have hRtLt : rootFin.val < P.nNodes := rootFin.isLt
              have hRt64 : (BitVec.ofNat 32 (slvs1GetU32 ws wEq r.toNat)).setWidth 64 =
                  BitVec.ofNat 64 rootFin.val := by
                rw [hRtEq]; exact bv32_setWidth64_ofNat rootFin.val (by omega)
              have hValRtOk := hValOk rootFin hRtLt
              let wRt := valWs.getD rootFin.val slvs2Fb64IndetWord
              have hPVrt : scrPtr + 512 +
                  (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                  (BitVec.ofNat 32 (slvs1GetU32 ws wEq r.toNat)).setWidth 64 * 16 =
                  valPtr + BitVec.ofNat 64 (16 * rootFin.val) := by
                rw [hAlNv, hRt64]
                exact bv64_add_mul16_eq scrPtr 512 (slvs1Align8 (4 * P.nVars)) rootFin.val
              have hPRr : scrPtr + 512 +
                  (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                  (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 + r * 16 =
                  resPtr + BitVec.ofNat 64 (16 * r.toNat) := by
                rw [hAlNv, hNn64]
                exact bv64_res_ptr_eq scrPtr 512 (slvs1Align8 (4 * P.nVars)) P.nNodes r
              obtain ⟨hL0, hS0c, hL1, hS1c, hL2, hS2c, hmCpy0⟩ :=
                scr_copy_val_to_res (rt := rootFin.val) (r := r.toNat)
                  (by rw [hLens.2.2.1]; exact hRtLt) (by rw [hrL']; exact hrLt)
                  (by fperm hm' : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs
                    resWs' dWs jWs ⋆ (array64 outPtr outWs ⋆ R)) _)
              let resWs1 := resWs'.set r.toNat wRt
              have hrL1 : resWs1.length = P.mEqs := by rw [List.length_set, hrL']
              rw [← hPVrt] at hL0 hL1 hL2; rw [← hPRr] at hS0c hS1c hS2c hL1 hL2
              refine ⟨_, by simpa using hL0, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS0c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨_, by simpa using hL1, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS1c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨_, by simpa using hL2, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨by simpa using hS2c, ?_⟩; sym => fsteps_nogrp; ftactic =>
              have hRdResR := scr_read_res hmCpy0 (j := r.toNat) (by rw [hrL1]; exact hrLt)
                (by rw [fb64List_getD_set_self (by rw [hrL']; exact hrLt)]; exact hValRtOk.1)
              rw [fb64List_getD_set_self (by rw [hrL']; exact hrLt)] at hRdResR
              obtain ⟨Ft1, hSt1, hUt1⟩ := scr_focus_tmp (k := 1) (by rw [htL']; decide) hmCpy0
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPRr]
              refine hAbsHi _ _ _ X ⟨wRt, Ft1, hRdResR, hSt1, fun wAbs mA hwfA _ hAbsOk hmA => ?_⟩
              have hmA0 := hUt1 wAbs mA hmA
              have hmA' : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps'.set 1 wAbs) v2fWs valWs
                  resWs1 dWs jWs ⋆ array64 outPtr outWs ⋆ R) mA := by fperm hmA0
              let tmps1 := tmps'.set 1 wAbs
              have htL1 : tmps1.length = slvs2TmpBalls := by rw [List.length_set, htL']
              have hRdResA := scr_read_res hmA0 (j := r.toNat) (by rw [hrL1]; exact hrLt)
                (by rw [fb64List_getD_set_self (by rw [hrL']; exact hrLt)]; exact hValRtOk.1)
              rw [fb64List_getD_set_self (by rw [hrL']; exact hrLt)] at hRdResA
              clear hmCpy0 hL0 hS0c hL1 hS1c hL2 hS2c hRdResR hSt1 hUt1 hmA
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hPRr]
              refine hAbsBits _ mA _ X ⟨wRt, _, hRdResA, hmA', fun abits _ hAbitsOk => ?_⟩
              obtain ⟨hU0, hAbsLeU, _, hwAbsEnc⟩ := hAbsOk hValRtOk.2.1
              obtain ⟨hAbitsFin, hAbitsCap⟩ := hAbitsOk hValRtOk.2.1
              sym =>
                fsteps_nogrp
                · ftactic => -- finite abits
                    have hAbF : f64BitsIsFinite abits = true := by
                      unfold f64BitsIsFinite f64ExpBits
                      exact decide_eq_true (by
                        have hlt : (abits >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat :=
                          by assumption
                        exact hlt)
                    obtain ⟨hAbS, hAbNN, hULeAb⟩ := hAbitsFin hAbF
                    let naBV : BitVec 64 :=
                      if (maxBits &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else maxBits
                    let nbBV : BitVec 64 :=
                      if (abits &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else abits
                    let newMaxBV : BitVec 64 := if nbBV ≤ naBV then naBV else nbBV
                    have hMaxNew := slvs1_f64_max_nonneg_sound hMaxF hMaxS hAbF hAbS
                    refine wp_join1_pure_rg naBV ?_ (fun Jn1 hJn1 => ?_)
                    · intro _
                      sym => fsteps_nogrp; ftactic =>
                      refine wp_join1_pure_rg nbBV ?_ (fun Jn2 hJn2 => ?_)
                      · intro _
                        sym => fsteps_nogrp; ftactic =>
                        refine wp_join1_pure_rg newMaxBV ?_ (fun Jn3 hJn3 => ?_)
                        · intro _
                          sym => fsteps_nogrp; ftactic =>
                          have hR0 := scr_read_tmp hmA0 (j := 0) (by rw [htL1]; decide)
                            (by rw [fb64List_getD_set_ne (by decide), htmp0]; exact hwfEps)
                          rw [fb64List_getD_set_ne (by decide), htmp0,
                            show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hR0
                          have hR1 := scr_read_tmp hmA0 (j := 1) (by rw [htL1]; decide)
                            (by rw [fb64List_getD_set_self (by rw [htL']; decide)]; exact hwfA)
                          rw [fb64List_getD_set_self (by rw [htL']; decide)] at hR1
                          obtain ⟨Ft2, hSt2, hUt2⟩ := scr_focus_tmp (k := 2) (by rw [htL1]; decide)
                            hmA0
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hSub _ mA _ X ⟨wEps, wAbs, Ft2, hR0, hR1, hSt2,
                            fun wDiff mD hwfD hdiff hmD => ?_⟩
                          have hmD0 := hUt2 wDiff mD hmD
                          have hmD' : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps1.set 2 wDiff)
                              v2fWs valWs resWs1 dWs jWs ⋆ array64 outPtr outWs ⋆ R) mD :=
                            by fperm hmD0
                          let tmps2 := tmps1.set 2 wDiff
                          have htL2 : tmps2.length = slvs2TmpBalls := by rw [List.length_set, htL1]
                          have hR2 := scr_read_tmp hmD0 (j := 2) (by rw [htL2]; decide)
                            (by rw [fb64List_getD_set_self (by rw [htL1]; decide)]; exact hwfD)
                          rw [fb64List_getD_set_self (by rw [htL1]; decide)] at hR2
                          clear hmD0 hmD hSt2 hUt2 hmA0 hmA' hR0 hR1
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hNonneg _ mD _ X ⟨wDiff, _, hR2, hmD', fun nnRc hnnC hnnOk => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => -- nnRc == 0 -> residual check failed
                                clear hm' hm1'
                                sym =>
                                  fsteps
                                  tactic =>
                                    rename_i _ pk1 hpk1 _ pk2 hpk2 _ hmS
                                    rw [hpk1, hpk2] at hmS
                                    exact hQ _ tmps2 resWs1 (outWs.set 2 newMaxBV) _
                                      (by decide) (by decide)
                                      htL2 hrL1 (by rw [List.length_set, houtL])
                                      (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                                      (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                                      (by simp [List.getD, houtL]) (by fperm hmS)
                                      (fun h0 => absurd h0 (by decide))
                            · tactic => -- measure decrease
                                have hr1 : (r + 1).toNat = r.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                rw [hr1]; omega
                            · tactic => -- invariant preservation
                                have hnn1 : nnRc = 1#64 := by
                                  rcases hnnC with h0 | h1
                                  · exact absurd h0 (by assumption)
                                  · exact h1
                                have hDiffNN := (hnnOk hnn1).2.2
                                  (CReal.ofRat P.epsRes - CReal.ofRat
                                    (dyadicVal (Int.ofNat (wRt.mid_m.toInt.natAbs +
                                      wRt.rad_m.toNat)) wRt.exp.toInt))
                                  (hdiff _ _ hwEpsEnc hwAbsEnc)
                                have hULeEps : dyadicVal (Int.ofNat (wRt.mid_m.toInt.natAbs +
                                    wRt.rad_m.toNat)) wRt.exp.toInt ≤ P.epsRes := by
                                  rw [← CReal.ofRat_sub] at hDiffNN
                                  have hr0 := (CReal.ofRat_le_iff 0 _).mp hDiffNN; grind
                                have hAbLeEps : f64BitsToRat abits ≤ P.epsRes := by
                                  have h1 := (hAbitsCap capBits hCapF hCapS
                                    (by rw [hCapEq, ← hEpsEq]; exact hULeEps)).2
                                  rwa [hCapEq, ← hEpsEq] at h1
                                have hNewMaxLeEps : f64BitsToRat newMaxBV ≤ P.epsRes := by
                                  rcases hMaxNew.2.2.2.2 with heq | heq <;> rw [heq]
                                  · exact hMaxLe
                                  · exact hAbLeEps
                                have hr1 : (r + 1).toNat = r.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                exact ⟨tmps2, resWs1, by rw [hr1]; omega, htL2, hrL1,
                                  by rw [fb64List_getD_set_ne (by decide),
                                     fb64List_getD_set_ne (by decide), htmp0],
                                  hmD', hMaxNew.1, hMaxNew.2.1,
                                  Rat.le_trans hMaxNN hMaxNew.2.2.1, hNewMaxLeEps,
                                  fun k hk => by
                                    rw [hr1] at hk
                                    by_cases hke : k.val = r.toNat
                                    · have hkf : k = ⟨r.toNat, hrLt⟩ := Fin.ext hke
                                      rw [hkf]
                                      refine ⟨fb64List_getD_set_self (by rw [hrL']; exact hrLt),
                                        Rat.le_trans (Rat.le_trans hAbsLeU hULeAb)
                                          hMaxNew.2.2.2.1⟩
                                    · have hprev := hResPre k (by omega)
                                      exact ⟨by rw [fb64List_getD_set_ne hke]; exact hprev.1,
                                        Rat.le_trans hprev.2 hMaxNew.2.2.1⟩⟩
                        · sym =>
                            fsteps
                            · tactic =>
                                have hle : nbBV ≤ naBV := BitVec.le_def.mpr (by assumption)
                                have heq : naBV = newMaxBV := (ite_eq_left hle).symm
                                rw [heq]; exact hJn3
                            · tactic =>
                                have hgt : ¬(nbBV ≤ naBV) := by
                                  rw [BitVec.le_def]; exact by assumption
                                have heq : nbBV = newMaxBV := (ite_eq_right hgt).symm
                                rw [heq]; exact hJn3
                      · sym =>
                          fsteps
                          · tactic =>
                              have heq : (0 : BitVec 64) = nbBV :=
                                (ite_eq_left (by assumption)).symm
                              rw [heq]; exact hJn2
                          · tactic =>
                              have heq : abits = nbBV := (ite_eq_right (by assumption)).symm
                              rw [heq]; exact hJn2
                    · sym =>
                        fsteps
                        · tactic =>
                            have heq : (0 : BitVec 64) = naBV := (ite_eq_left (by assumption)).symm
                            rw [heq]; exact hJn1
                        · tactic =>
                            have heq : maxBits = naBV := (ite_eq_right (by assumption)).symm
                            rw [heq]; exact hJn1
                · ftactic => -- !slvs1_f64_is_finite(abits)
                    clear hmA0 hm' hm1'
                    sym =>
                      fsteps
                      tactic =>
                        rename_i _ pk1 hpk1 _ pk2 hpk2 _ hmS
                        rw [hpk1, hpk2] at hmS
                        exact hQ _ tmps1 resWs1 (outWs.set 2 0x7FF0000000000000#64) _
                          (by decide) (by decide)
                          htL1 hrL1 (by rw [List.length_set, houtL])
                          (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                          (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                          (by simp [List.getD, houtL]) (by fperm hmS)
                          (fun h0 => absurd h0 (by decide))
          · ftactic =>
              have hrEq : r.toNat = P.mEqs := by
                have hnot : ¬(r.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64) := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
              clear hm1'
              sym =>
                fsteps
                tactic =>
                  rename_i _ pk hpk _ hmS
                  rw [hpk] at hmS
                  refine hQ 0#64 tmps' resWs' (outWs.set 2 maxBits) _
                    (by decide) (by decide) htL' hrL'
                    (by rw [List.length_set, houtL])
                    (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                    (by simp [List.getD, houtL]) (by simp [List.getD, houtL])
                    (by simp [List.getD, houtL]) (by fperm hmS)
                    (fun _ => ?_)
                  have hg2 : (outWs.set 2 maxBits).getD 2 0#64 = maxBits := by
                    simp [List.getD, houtL]
                  rw [hg2]
                  exact ⟨hMaxF, hMaxS, hMaxNN, hMaxLe, fun k => hResPre k (by omega)⟩

/-! ## 3. `slvs2_check_guards_wp` (fn 25) -/

public theorem slvs2_check_guards_wp (Γ : Env)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec) :
    ∀ xs m Q X, slvs2CheckGuardsSpec xs m Q X → Func.wp Γ slvs2_check_guards.body xs m Q X := by
  dsimp [slvs2_check_guards]
  rintro ⟨inPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨ws, P, useBoxRad, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, hbgT, hValOk, hQ⟩
  unfold Func.wp slvs2_check_guards_body
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hfl := (validInput_valid hV).hflags; have hnv := (validInput_valid hV).hnVars
  have hme := (validInput_valid hV).hmEqs; have hnn := (validInput_valid hV).hnNodes
  have hnc := (validInput_valid hV).hnConsts; have hng := (validInput_valid hV).hnGuards
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts slvs2MaxGuards at *
  have hmIn : (array64 inPtr ws ⋆ (Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R)) m :=
    by fperm hm
  have hLdFl := inBuf_load_u32 (j := 2) (by omega) hmIn
  have hLdNv := inBuf_load_u32 (j := 3) (by omega) hmIn
  have hLdMe := inBuf_load_u32 (j := 4) (by omega) hmIn
  have hLdNn := inBuf_load_u32 (j := 5) (by omega) hmIn
  have hLdNc := inBuf_load_u32 (j := 6) (by omega) hmIn
  have hLdNg := inBuf_load_u32 (j := 7) (by omega) hmIn
  rw [← hE.2.2.1] at hLdFl; rw [← hE.2.2.2.1] at hLdNv
  rw [← hE.2.2.2.2.1] at hLdMe; rw [← hE.2.2.2.2.2.1] at hLdNn
  rw [← hE.2.2.2.2.2.2.1] at hLdNc; rw [← hE.2.2.2.2.2.2.2.1] at hLdNg
  have hFl64 : (BitVec.ofNat 32 P.flags).setWidth 64 = BitVec.ofNat 64 P.flags :=
    bv32_setWidth64_ofNat P.flags (by omega)
  have hNv64 : (BitVec.ofNat 32 P.nVars).setWidth 64 = BitVec.ofNat 64 P.nVars :=
    bv32_setWidth64_ofNat P.nVars (by omega)
  have hMe64 : (BitVec.ofNat 32 P.mEqs).setWidth 64 = BitVec.ofNat 64 P.mEqs :=
    bv32_setWidth64_ofNat P.mEqs (by omega)
  have hNn64 : (BitVec.ofNat 32 P.nNodes).setWidth 64 = BitVec.ofNat 64 P.nNodes :=
    bv32_setWidth64_ofNat P.nNodes (by omega)
  have hNc64 : (BitVec.ofNat 32 P.nConsts).setWidth 64 = BitVec.ofNat 64 P.nConsts :=
    bv32_setWidth64_ofNat P.nConsts (by omega)
  let resOnlyBV : BitVec 64 := if P.resOnly then 1#64 else 0#64
  let wGuard := 8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8) +
    P.nVars + P.mEqs + (if P.resOnly then 0 else P.mEqs * P.mEqs) + P.nVars
  let offG0 : BitVec 64 := BitVec.ofNat 64 (8 * (wGuard - P.nVars))
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, by simpa using hLdFl, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNv, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdMe, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNn, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNc, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨_, by simpa using hLdNg, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine wp_join1_pure_rg resOnlyBV ?_ (fun J1 hJ1 => ?_)
      · intro _
        sym => fsteps_nogrp; ftactic =>
        refine wp_join1_pure_rg offG0 ?_ (fun J2 hJ2 => ?_)
        · intro _
          sym => fsteps_nogrp; ftactic =>
          have hAlNv := bv64_align8_4x P.nVars (by omega)
          let valPtr := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
          have hValPtrEq : scrPtr + 512 +
              (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) = valPtr := by
            rw [hAlNv]; dsimp only [valPtr]; unfold slvs2OffVal slvs2TmpBytes
            rw [BitVec.add_assoc, bv64_val_ptr_add]; rfl
          floop_inv
            (inv := fun (g, ()) ml =>
              ml = m ∧ g.toNat ≤ P.nGuards ∧
              ∀ k : Fin P.nGuards, k.val < g.toNat →
                (0 : Rat) < (slvs2Fb64ListToKrawIv valWs (P.guardRoots k)).lo)
            (μ := fun (g, ()) => P.nGuards - g.toNat)
          · fjump
            exact ⟨rfl, Nat.zero_le _, fun k hk => by change k.val < 0 at hk; omega⟩
          · rename_i ih hgLe hPre
            have hngB : P.nGuards ≤ 2048 := hng.1 hbgT
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgLt : g.toNat < P.nGuards := by
                    have hlt : g.toNat < P.nGuards % 2 ^ 32 % 2 ^ 64 := by assumption
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
                  have hgBnd : 2 * wGuard + g.toNat < 2 * ws.length := by
                    have hngP : 0 < P.nGuards := by omega
                    have haG := slvs1Align8_div8_mul8 (4 * P.nGuards)
                    have haG2 : 4 * P.nGuards ≤ slvs1Align8 (4 * P.nGuards) := by
                      unfold slvs1Align8; omega
                    simp only [hbgT, hngP, and_self, ↓reduceIte] at hWB
                    dsimp only [wGuard]; omega
                  have hLdG := inBuf_load_u32_at (w0 := wGuard) (j := g.toNat) hgBnd hmIn
                  have hPG : inPtr + (offG0 + 8#64 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
                      4#64 * g) = inPtr + BitVec.ofNat 64 (8 * wGuard + 4 * g.toNat) := by
                    rw [hNv64]; dsimp only [offG0]
                    have hw : wGuard - P.nVars + P.nVars = wGuard := by dsimp only [wGuard]; omega
                    rw [bv64_guard_idx, hw]
                  rw [← hPG] at hLdG
                  refine ⟨_, by simpa using hLdG, ?_⟩; sym => fsteps_nogrp; ftactic =>
                  let grFin : Fin P.nNodes := P.guardRoots ⟨g.toNat, hgLt⟩
                  have hGrEq : slvs1GetU32 ws wGuard g.toNat = grFin.val := by
                    have h1 := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hbgT ⟨g.toNat, hgLt⟩
                    dsimp only at h1; rw [ite_eq_left hbgT] at h1
                    have hwg : (8 + 2 * P.nNodes + P.nConsts + slvs1Align8 (4 * P.mEqs) / 8 +
                        slvs1Align8 (4 * P.mEqs) / 8 + P.nVars + P.mEqs +
                        (if P.resOnly = true then 0 else P.mEqs * P.mEqs)) + P.nVars = wGuard := by
                      dsimp only [wGuard]; omega
                    rw [hwg] at h1; exact h1.symm
                  have hGrLt : grFin.val < P.nNodes := grFin.isLt
                  have hGr64 : (BitVec.ofNat 32 (slvs1GetU32 ws wGuard g.toNat)).setWidth 64 =
                      BitVec.ofNat 64 grFin.val := by
                    rw [hGrEq]; exact bv32_setWidth64_ofNat grFin.val (by omega)
                  have hValGrOk := hValOk grFin hGrLt
                  have hRdGr := scr_read_val hm (j := grFin.val) (by rw [hLens.2.2.1]; exact hGrLt)
                    hValGrOk.1
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                  have hPVg : scrPtr + 512 +
                      (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                      (BitVec.ofNat 32 (slvs1GetU32 ws wGuard g.toNat)).setWidth 64 * 16 =
                      valPtr + BitVec.ofNat 64 (16 * grFin.val) := by
                    rw [hValPtrEq, hGr64, bv64_mul16_comm]
                  rw [hPVg]
                  refine hSgn _ m _ X ⟨_, _, hRdGr, hm, fun rc _ hsgnP _ => ?_⟩
                  sym =>
                    fsteps_nogrp
                    · tactic => decide
                    · tactic => decide
                    · tactic => exact fun h0 => absurd h0 (by decide)
                    · tactic =>
                        have hg1 : (g + 1).toNat = g.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [hg1]; omega
                    · tactic =>
                        have hpos := (brep_fb64_sgn_pos_lo (hsgnP hc)).2
                        have hg1 : (g + 1).toNat = g.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        exact ⟨rfl, by rw [hg1]; omega, fun k hk => by
                          rw [hg1] at hk
                          by_cases hke : k.val = g.toNat
                          · have hkf : k = ⟨g.toNat, hgLt⟩ := Fin.ext hke
                            rw [hkf]; exact hpos
                          · exact hPre k (by omega)⟩
              · tactic => decide
              · tactic => decide
              · tactic =>
                  have hgEq : g.toNat = P.nGuards := by
                    have hnot : ¬(g.toNat < P.nGuards % 2 ^ 32 % 2 ^ 64) := by assumption
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
                  exact fun _ k => hPre k (by omega)
        · have hAlMe := bv64_align8_4x P.mEqs (by omega)
          have ha8 := slvs1Align8_div8_mul8 (4 * P.mEqs)
          sym =>
            fsteps
            · tactic =>
                have hroF : P.resOnly = false := by
                  by_cases hro : P.resOnly = true
                  · exfalso; dsimp only [resOnlyBV] at hc; rw [ite_eq_left hro] at hc
                    exact (by decide : (1#64 : BitVec 64) ≠ 0#64) hc
                  · exact Bool.eq_false_iff.mpr hro
                have heq : 64 + 16 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
                    2 * (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) +
                    8 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.mEqs).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.mEqs).setWidth 64 *
                      (BitVec.ofNat 32 P.mEqs).setWidth 64 = offG0 := by
                  rw [hNn64, hNc64, hAlMe, ← ha8, hNv64, hMe64, bv64_guard_off1]
                  dsimp only [offG0, wGuard]; rw [hroF, ite_eq_right (by decide)]
                  congr 1; omega
                rw [heq]; exact hJ2
            · tactic =>
                have hroT : P.resOnly = true := by
                  by_cases hro : P.resOnly = true
                  · exact hro
                  · exfalso; dsimp only [resOnlyBV] at hc; rw [ite_eq_right hro] at hc
                    exact hc rfl
                have heq : 64 + 16 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
                    2 * (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) +
                    8 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
                    8 * (BitVec.ofNat 32 P.mEqs).setWidth 64 = offG0 := by
                  rw [hNn64, hNc64, hAlMe, ← ha8, hNv64, hMe64, bv64_guard_off0]
                  dsimp only [offG0, wGuard]; rw [ite_eq_left hroT]
                  congr 1; omega
                rw [heq]; exact hJ2
      · sym =>
          fsteps
          · tactic =>
              have hroT : P.resOnly = true := by
                rw [hFl64] at hc; rw [hfl.2.1]; exact flags_bit1_ne_zero hfl.1 hc
              have heq : (1 : BitVec 64) = resOnlyBV := (ite_eq_left hroT).symm
              rw [heq]; exact hJ1
          · tactic =>
              have hroF : P.resOnly = false := by
                rw [hFl64] at hc
                rw [hfl.2.1]; exact (flags_bit1_eq_zero hfl.1).mp hc
              have heq : (0 : BitVec 64) = resOnlyBV :=
                (ite_eq_right (by rw [hroF]; decide)).symm
              rw [heq]; exact hJ1

#assert_std3 slvs2_check_residuals_wp
#assert_std3 slvs2_check_guards_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2ResGuardWp
