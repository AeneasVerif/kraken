/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2TrigMath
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
# `NumOpt.Slvs.Proofs.Slvs2CheckEvalWp`: FrameCalc V2.8 WPs for Forward DAG Evaluation

Verifies `slvs2_eval_node` (fn 22) and `slvs2_eval_dag` (fn 23) with 100% FrameCalc V2.8
(`fsteps`, `fsteps_nogrp`, `floop_inv`, `fperm`, `wp_join_state0`, zero `bv_omega`,
zero `sep_ac`, `<= std3`, `0 sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2EvalWp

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

/-! ## 1. Private Join, Pointer, Scratch-Memory & Interval Soundness Helpers -/

private theorem wp_join1_pure_eval {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem wp_join0_jump {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {α : Type _} {Inv : α → Mem 64 → Prop} {Jend : Cont []}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hJend : ∀ st m', Inv st m' → Jend () m')
    (hentry : ∀ J : Cont [], (∀ st m', Inv st m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump Jend ()) Blocks.nil) entry) m :=
  wp_join_state0 (α := α) (Inv := Inv) (fun _ st m' hI => hJend st m' hI) hentry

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

private theorem flags_bit2_eq_zero {f : Nat} (hf : f < 4) :
    (BitVec.ofNat 64 f &&& 2#64 = 0) ↔ (f / 2 % 2 == 1) = false := by
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem flags_bit1_ne_zero {f : Nat} (hf : f < 4)
    (hne : BitVec.ofNat 64 f &&& 1#64 ≠ 0) : (f % 2 == 1) = true := by
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact absurd rfl hne
  · rfl

private theorem flags_bit2_ne_zero {f : Nat} (hf : f < 4)
    (hne : BitVec.ofNat 64 f &&& 2#64 ≠ 0) : (f / 2 % 2 == 1) = true := by
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact absurd rfl hne
  · rfl
  · rfl

private theorem bv64_const_off (nn a : Nat) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 a =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + a)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_v2f_off (a : Nat) :
    512#64 + 4#64 * BitVec.ofNat 64 a = 512#64 + BitVec.ofNat 64 (4 * a) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_xstar_off (nn nc al8 a : Nat) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 a =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + a)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_brad_off (nn nc al8 nv c : Nat) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 nv + 8#64 * BitVec.ofNat 64 c =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + c)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_xrad_off (nn nc al8 nv me rm a : Nat) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 nv +
      8#64 * BitVec.ofNat 64 me + BitVec.ofNat 64 (8 * rm) + 8#64 * BitVec.ofNat 64 a =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me + rm + a)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_rmat_bytes (m : Nat) :
    (8 : BitVec 64) * BitVec.ofNat 64 m * BitVec.ofNat 64 m = BitVec.ofNat 64 (8 * m * m) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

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

private theorem u32_lo_eq_at {ws : List (BitVec 64)} {k w0 j : Nat}
    (hk : k = w0 + j / 2) (hjev : j % 2 = 0) (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  have htk : List.take 4 (Int.toBytes 8 (ws[k]'hw).toInt) = Int.toBytes 4 (ws[k]'hw).toInt := rfl
  rw [htk, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (w0 + j / 2) 0#64 = ws[k]'hw := by subst hk; simp [List.getD, hw]
  unfold slvs1GetU32; simp only [hjev, beq_self_eq_true, ↓reduceIte, hgetD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have hlt := (ws[k]'hw).isLt; split <;> omega

private theorem u32_hi_eq_at {ws : List (BitVec 64)} {k w0 j : Nat}
    (hk : k = w0 + j / 2) (hjod : j % 2 = 1) (hw : k < ws.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)))) =
      BitVec.ofNat 32 (slvs1GetU32 ws w0 j) := by
  have hdr : List.take 4 (List.drop 4 (Int.toBytes 8 (ws[k]'hw).toInt)) =
      Int.toBytes 4 ((ws[k]'hw).toInt / 256 / 256 / 256 / 256) := rfl
  rw [hdr, ofInt32_ofBytes_toBytes4]
  have hgetD : ws.getD (w0 + j / 2) 0#64 = ws[k]'hw := by subst hk; simp [List.getD, hw]
  unfold slvs1GetU32
  simp only [hjod, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hgetD]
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

private theorem brep_fb64_sgn_pos_lo {wa : Fb64Word}
    (hpos : ∀ x : CReal, wa.Encloses x → (0 : CReal) < x) :
    wa.rad_m ≠ fb64IndetRad ∧ (0 : Rat) < (fb64ToKrawIv wa).lo := by
  have hfin : wa.rad_m ≠ fb64IndetRad := fun hind => by
    have h0 : (0 : CReal) < 0 := hpos 0 (Or.inl hind)
    exact absurd ((CReal.ofRat_lt_iff 0 0).mp h0) (by decide)
  have hlo := hpos (CReal.ofRat (fb64ToKrawIv wa).lo) (fb64_encloses_endpoints wa).1
  exact ⟨hfin, (CReal.ofRat_lt_iff 0 _).mp hlo⟩

private theorem brep_fb64_sgn_neg_hi {wa : Fb64Word}
    (hneg : ∀ x : CReal, wa.Encloses x → x < (0 : CReal)) :
    wa.rad_m ≠ fb64IndetRad ∧ (fb64ToKrawIv wa).hi < (0 : Rat) := by
  have hfin : wa.rad_m ≠ fb64IndetRad := fun hind => by
    have h0 : (0 : CReal) < 0 := hneg 0 (Or.inl hind)
    exact absurd ((CReal.ofRat_lt_iff 0 0).mp h0) (by decide)
  have hhi := hneg (CReal.ofRat (fb64ToKrawIv wa).hi) (fb64_encloses_endpoints wa).2
  exact ⟨hfin, (CReal.ofRat_lt_iff _ 0).mp hhi⟩

private theorem fb64List_getD_set_ne {ws : List Fb64Word} {i j : Nat} {w : Fb64Word}
    (hne : j ≠ i) :
    (ws.set i w).getD j slvs2Fb64IndetWord = ws.getD j slvs2Fb64IndetWord := by
  unfold List.getD; rw [List.getElem?_set_ne (Ne.symm hne)]

private theorem fb64List_getD_set_self {ws : List Fb64Word} {i : Nat} {w : Fb64Word}
    (hi : i < ws.length) :
    (ws.set i w).getD i slvs2Fb64IndetWord = w := by
  unfold List.getD; rw [List.getElem?_set_self hi]; rfl

private theorem valPrefixOk_set_at {P : Slvs2Problem} (hPV : P.Valid) {useBoxRad : Bool}
    {valWs : List Fb64Word} {i : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hpre : Slvs2ValPrefixOk P useBoxRad valWs i)
    (hcur : Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩) :
    Slvs2ValPrefixOk P useBoxRad (valWs.set i w) (i + 1) := by
  intro k hkLt
  by_cases heq : k.val = i
  · have hkeq : k = ⟨i, hi⟩ := Fin.ext heq; rw [hkeq]; exact hcur
  · have hkPre : k.val < i := by omega
    have hold := hpre k hkPre
    have hnd := (hPV.hnodes k).2
    have hwk : (valWs.set i w).getD k.val slvs2Fb64IndetWord =
        valWs.getD k.val slvs2Fb64IndetWord :=
      fb64List_getD_set_ne heq
    have hivK : slvs2Fb64ListToKrawIv (valWs.set i w) k = slvs2Fb64ListToKrawIv valWs k := by
      unfold slvs2Fb64ListToKrawIv; rw [hwk]
    unfold Slvs2ValNodeOkAt at hold ⊢; dsimp only at hold ⊢
    rw [hwk, hivK]; refine ⟨hold.1, hold.2.1, ?_⟩
    have hm := hold.2.2
    generalize hndK : P.nodes k = nd at hm hnd ⊢
    cases hop : nd.op <;> rw [hop] at hm hnd
    · exact hm
    · exact hm
    · intro ha hb u v hu hv
      have haNe : nd.a ≠ i := by omega
      have hbNe : nd.b ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      have hib : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.b, hb⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.b, hb⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne hbNe]
      rw [hia] at hu; rw [hib] at hv; exact hm ha hb u v hu hv
    · intro ha hb u v hu hv
      have haNe : nd.a ≠ i := by omega
      have hbNe : nd.b ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      have hib : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.b, hb⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.b, hb⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne hbNe]
      rw [hia] at hu; rw [hib] at hv; exact hm ha hb u v hu hv
    · intro ha hb u v hu hv
      have haNe : nd.a ≠ i := by omega
      have hbNe : nd.b ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      have hib : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.b, hb⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.b, hb⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne hbNe]
      rw [hia] at hu; rw [hib] at hv; exact hm ha hb u v hu hv
    · intro ha hb
      have haNe : nd.a ≠ i := by omega
      have hbNe : nd.b ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      have hib : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.b, hb⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.b, hb⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne hbNe]
      rw [hia, hib]; exact hm ha hb
    · intro ha u hu
      have haNe : nd.a ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      rw [hia] at hu; exact hm ha u hu
    · intro ha
      have haNe : nd.a ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      rw [hia]; exact hm ha
    · intro ha u hu
      have haNe : nd.a ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      rw [hia] at hu; exact hm ha u hu
    · intro ha u hu
      have haNe : nd.a ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      rw [hia] at hu; exact hm ha u hu
    · intro ha u hu
      have haNe : nd.a ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      rw [hia] at hu; exact hm ha u hu
    · intro ha
      have haNe : nd.a ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      rw [hia]; exact hm ha
    · intro ha
      have haNe : nd.a ≠ i := by omega
      have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨nd.a, ha⟩ =
          slvs2Fb64ListToKrawIv valWs ⟨nd.a, ha⟩ := by
        unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_ne haNe]
      rw [hia]; exact hm ha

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

private theorem scr_load_v2f {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {a : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (ha : a < v2fWs.length) :
    loadVal m i32 (scrPtr + 512#64 + BitVec.ofNat 64 (4 * a)) = some (v2fWs.getD a 0#32) := by
  unfold Slvs2ScrMem at hm
  have hm' : (array (t := i32) (scrPtr + 512#64) v2fWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  have hget : v2fWs.getD a 0#32 = v2fWs[a]'ha := by simp [List.getD, ha]
  rw [hget]
  have hld := loadVal_array (t := i32) (i := a) (by decide) ha hm'
  simpa [Ty.bytes, Ty.size, i32] using hld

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

private theorem scr_focus_val {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < valWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) +
          BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs
          (valWs.set k w') resWs dWs jWs ⋆ R) m' := by
  unfold Slvs2ScrMem at hm ⊢
  let vp := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
    (if P.resOnly then emp
     else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
          Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆ R
  have hm1 : (Slvs2Fb64ArrayAt vp valWs ⋆ rest) m := by dsimp only [vp, rest]; fperm hm
  have hm2 := slvs2Fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Slvs2Fb64ArrayAt vp (valWs.take k) ⋆
      Slvs2Fb64ArrayAt (vp + BitVec.ofNat 64 (16 * (k + 1))) (valWs.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Slvs2Fb64ArrayAt vp (valWs.set k w') ⋆ rest) m' :=
    slvs2Fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [vp, rest] at hm3; fperm hm3

private theorem v2f_case_free {P : Slvs2Problem} {v2fWs : List (BitVec 32)}
    (hv2f : Slvs2V2fMatches P v2fWs) {a : Fin P.nVars}
    (hne : v2fWs.getD a.val 0#32 ≠ 0xFFFFFFFF#32) :
    ∃ c : Fin P.mEqs, P.freeIdx c = a ∧ v2fWs.getD a.val 0#32 = BitVec.ofNat 32 c.val := by
  by_cases hex : ∃ c : Fin P.mEqs, P.freeIdx c = a
  · obtain ⟨c, hc⟩ := hex
    have htag := hv2f.2.2 c; rw [hc] at htag
    exact ⟨c, hc, htag⟩
  · exfalso
    have hfix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ a := fun c hc => hex ⟨c, hc⟩
    exact hne (hv2f.2.1 a hfix)

private theorem v2f_case_fixed {P : Slvs2Problem} (hPV : P.Valid) {v2fWs : List (BitVec 32)}
    (hv2f : Slvs2V2fMatches P v2fWs) {a : Fin P.nVars}
    (heq : v2fWs.getD a.val 0#32 = 0xFFFFFFFF#32) :
    ∀ c : Fin P.mEqs, P.freeIdx c ≠ a := by
  intro c hc
  have htag := hv2f.2.2 c; rw [hc, heq] at htag
  have hlt : c.val < 2 ^ 32 := by have := c.isLt; have := hPV.hmEqs; unfold slvs2MaxEqs at *; omega
  have hnat := congrArg BitVec.toNat htag
  rw [show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 by decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat
  have := c.isLt; have := hPV.hmEqs; unfold slvs2MaxEqs at *; omega

private theorem param_sum_encloses {x r : Rat} {v : CReal} {w1 w2 w : Fb64Word}
    (hv : CReal.inIv v ⟨x - r, x + r⟩)
    (hw1 : w1.Encloses (CReal.ofRat x))
    (hw2 : ∀ d : CReal, CReal.ofRat (-r) ≤ d → d ≤ CReal.ofRat r → w2.Encloses d)
    (hadd : ∀ a b : CReal, w1.Encloses a → w2.Encloses b → w.Encloses (a + b)) :
    w.Encloses v := by
  have hlo : CReal.ofRat (-r) ≤ v - CReal.ofRat x := by
    have h1 : CReal.ofRat (x - r) ≤ v := hv.1
    rw [CReal.ofRat_sub] at h1
    have h2 : CReal.ofRat (-r) = -CReal.ofRat r := CReal.ofRat_neg r
    rw [h2]; grind
  have hhi : v - CReal.ofRat x ≤ CReal.ofRat r := by
    have h1 : v ≤ CReal.ofRat (x + r) := hv.2
    rw [CReal.ofRat_add] at h1; grind
  have hsum := hadd (CReal.ofRat x) (v - CReal.ofRat x) hw1 (hw2 _ hlo hhi)
  have heq : CReal.ofRat x + (v - CReal.ofRat x) = v := by grind
  rwa [heq] at hsum

private theorem param_point_eq {x : Rat} {v : CReal} (hv : CReal.inIv v ⟨x - 0, x + 0⟩) :
    v = CReal.ofRat x := by
  have h1 : CReal.ofRat (x - 0) ≤ v := hv.1
  have h2 : v ≤ CReal.ofRat (x + 0) := hv.2
  rw [show x - 0 = x by grind] at h1; rw [show x + 0 = x by grind] at h2
  exact CReal.le_antisymm h2 h1

private theorem eval_node_op_word {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx).toNat / 8 = 8 + 4 * idx.toNat / 2 := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem eval_node_b_word {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx + 8#64).toNat / 8 = 8 + (4 * idx.toNat + 2) / 2 := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem eval_node_a_off {idx : BitVec 64} (hidx : idx.toNat < slvs1MaxNodes) :
    (64#64 + 16#64 * idx + 4#64).toNat = 8 * 8 + 4 * (4 * idx.toNat + 1) := by
  unfold slvs1MaxNodes at hidx
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
    show (64#64 : BitVec 64).toNat = 64 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem eval_node_val_ptr_eq (scrPtr : BitVec 64) (nv : Nat) (hnv : nv ≤ 2048) :
    scrPtr + 512 + (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) =
      scrPtr + BitVec.ofNat 64 (slvs2OffVal nv) := by
  rw [bv64_align8_4x nv (by omega)]
  unfold slvs2OffVal slvs2TmpBytes slvs2Align8 slvs1Align8
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (512 : BitVec 64).toNat = 512 from rfl]
  rw [Nat.add_mod 512, Nat.mod_mod, ← Nat.add_mod]

private theorem eval_node_mul16_eq (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 k * 16 = p + BitVec.ofNat 64 (16 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16 : BitVec 64).toNat = 16 from rfl]
  rw [Nat.mul_comm, Nat.mul_mod 16 (k % 2 ^ 64), Nat.mod_mod, ← Nat.mul_mod]

private theorem eval_node_idx16_eq (p idx : BitVec 64) :
    p + idx * 16 = p + BitVec.ofNat 64 (16 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16 : BitVec 64).toNat = 16 from rfl]
  rw [Nat.mul_comm]

private theorem eval_node_op_le_12 {ws : List (BitVec 64)} {P : Slvs2Problem} {idx : Nat}
    (hV : Slvs2ValidInput ws P) (hidx : idx < P.nNodes) :
    slvs1GetU32 ws 8 (4 * idx) ≤ 12 := by
  have hpay := (validInput_extract hV).2.1
  unfold slvs2CheckPayload slvs2CheckPayloadCore at hpay
  simp only [Bool.and_eq_true] at hpay
  have hchk := slvs1_allFin_sound _ hpay.1.1.1.1.1.1 ⟨idx, hidx⟩
  unfold slvs2CheckNodeWord at hchk; dsimp only at hchk
  by_cases hbad : (slvs2GetU32 ws 8 (4 * idx + 3) != 0 ||
      slvs2GetU32 ws 8 (4 * idx) > (if P.isV2 then 12 else 8)) = true
  · rw [hbad] at hchk; cases hchk
  · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hbad
    cases hp : P.isV2 <;> rw [hp] at hbad <;> simp at hbad <;>
      change slvs2GetU32 ws 8 (4 * idx) ≤ 12 <;> omega

private theorem eval_node_op_of_eq {ws : List (BitVec 64)} {P : Slvs2Problem} {idx : Nat}
    (n : Nat) (hidx : idx < P.nNodes) (hNdEq : P.nodes ⟨idx, hidx⟩ = slvs2ExtractNode ws idx)
    (hOpLt : slvs1GetU32 ws 8 (4 * idx) ≤ 12) (hn : n ≤ 12)
    (heq : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx)) = BitVec.ofNat 32 n) :
    (P.nodes ⟨idx, hidx⟩).op = (Slvs2Op.ofNat? n).getD .const := by
  have hEqN : slvs1GetU32 ws 8 (4 * idx) = n := by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  rw [hNdEq]; unfold slvs2ExtractNode
  change (Slvs2Op.ofNat? (slvs1GetU32 ws 8 (4 * idx))).getD .const = _
  rw [hEqN]

private theorem eval_node_op_trig_cases {u : Nat} (hle : u ≤ 12)
    (h0 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 0) (h1 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 1)
    (h2 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 2) (h3 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 3)
    (h4 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 4) (h5 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 5)
    (h6 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 6) (h7 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 7)
    (h8 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 8) :
    u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨
      u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl h6
  · exact absurd rfl h7
  · exact absurd rfl h8
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem eval_post_const {ws : List (BitVec 64)} {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat : Nat} {w : Fb64Word}
    (hV : Slvs2ValidInput ws P) (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .const) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLtC : aNat < P.nConsts) (hwf : w.Wf)
    (hfinW : f64BitsIsFinite (ws.getD (8 + 2 * P.nNodes + aNat) 0#64) = true →
      w.Encloses (CReal.ofRat (f64BitsToRat (ws.getD (8 + 2 * P.nNodes + aNat) 0#64))))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  have hE := validInput_extract hV
  have hFinC : f64BitsIsFinite (ws.getD (8 + 2 * P.nNodes + aNat) 0#64) = true := by
    have hpay := hE.2.1; unfold slvs2CheckPayload slvs2CheckPayloadCore at hpay
    simp only [Bool.and_eq_true] at hpay
    exact slvs1_allFin_sound _ hpay.1.1.1.1.1.2 ⟨aNat, haLtC⟩
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro hca
  have hce := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨(P.nodes ⟨i, hi⟩).a, hca⟩
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, hca⟩ : Fin P.nConsts).val = aNat := haEq
  rw [haF] at hce
  unfold slvs2Fb64ListToKrawIv
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi), hce]
  exact (fb64_encloses_iff_inIv hne _).mp (hfinW hFinC)

private theorem eval_post_param_free {P : Slvs2Problem} (hPV : P.Valid) {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat : Nat} {cFin : Fin P.mEqs} {w0 w1 w : Fb64Word}
    (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes) (haLtV : aNat < P.nVars)
    (hop : (P.nodes ⟨i, hi⟩).op = .param) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (hUbr : useBoxRad = true) (hcFree : P.freeIdx cFin = ⟨aNat, haLtV⟩)
    (hwf : w.Wf) (hw0 : w0.Encloses (CReal.ofRat (P.xStar ⟨aNat, haLtV⟩)))
    (hw1 : ∀ d : CReal, CReal.ofRat (-P.boxRad cFin) ≤ d → d ≤ CReal.ofRat (P.boxRad cFin) →
      w1.Encloses d)
    (hadd : ∀ a b : CReal, w0.Encloses a → w1.Encloses b → w.Encloses (a + b))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro hva v hv
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, hva⟩ : Fin P.nVars) = P.freeIdx cFin :=
    Fin.ext (by change (P.nodes ⟨i, hi⟩).a = (P.freeIdx cFin).val; rw [haEq, hcFree])
  rw [haF, hUbr, slvs2BoxXIv_free hPV.hfreeInj true cFin] at hv
  simp only [↓reduceIte] at hv; rw [hcFree] at hv
  unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  exact (fb64_encloses_iff_inIv hne v).mp (param_sum_encloses hv hw0 hw1 hadd)

private theorem eval_post_param_fixed {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat : Nat} {w0 w1 w : Fb64Word}
    (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes) (haLtV : aNat < P.nVars)
    (hop : (P.nodes ⟨i, hi⟩).op = .param) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (hcFix : ∀ c : Fin P.mEqs, P.freeIdx c ≠ ⟨aNat, haLtV⟩)
    (hwf : w.Wf) (hw0 : w0.Encloses (CReal.ofRat (P.xStar ⟨aNat, haLtV⟩)))
    (hw1 : ∀ d : CReal, CReal.ofRat (-P.xRad ⟨aNat, haLtV⟩) ≤ d →
      d ≤ CReal.ofRat (P.xRad ⟨aNat, haLtV⟩) → w1.Encloses d)
    (hadd : ∀ a b : CReal, w0.Encloses a → w1.Encloses b → w.Encloses (a + b))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro hva v hv
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, hva⟩ : Fin P.nVars) = ⟨aNat, haLtV⟩ := Fin.ext haEq
  rw [haF, slvs2BoxXIv_fixed P _ ⟨aNat, haLtV⟩ hcFix] at hv
  unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  exact (fb64_encloses_iff_inIv hne v).mp (param_sum_encloses hv hw0 hw1 hadd)

private theorem eval_post_param_point {P : Slvs2Problem} (hPV : P.Valid) {useBoxRad : Bool}
    {valWs : List Fb64Word} {v2fWs : List (BitVec 32)} {i aNat : Nat} {w : Fb64Word}
    (hv2f : Slvs2V2fMatches P v2fWs) (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes)
    (haLtV : aNat < P.nVars) (hop : (P.nodes ⟨i, hi⟩).op = .param)
    (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (hNotFree : ¬(useBoxRad = true ∧ v2fWs.getD aNat 0#32 ≠ 0xFFFFFFFF#32))
    (hNotFix : ¬(P.boxGdt = true ∧ v2fWs.getD aNat 0#32 = 0xFFFFFFFF#32))
    (hwf : w.Wf) (hw : w.Encloses (CReal.ofRat (P.xStar ⟨aNat, haLtV⟩)))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro hva v hv
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, hva⟩ : Fin P.nVars) = ⟨aNat, haLtV⟩ := Fin.ext haEq
  rw [haF] at hv
  have hvEq : v = CReal.ofRat (P.xStar ⟨aNat, haLtV⟩) := by
    by_cases hcf : v2fWs.getD aNat 0#32 = 0xFFFFFFFF#32
    · have hcFix := v2f_case_fixed hPV hv2f (a := ⟨aNat, haLtV⟩) hcf
      rw [slvs2BoxXIv_fixed P _ ⟨aNat, haLtV⟩ hcFix] at hv
      have hbgF : P.boxGdt = false := Bool.eq_false_iff.mpr fun hb => hNotFix ⟨hb, hcf⟩
      rw [hPV.hxRad.2.1 hbgF ⟨aNat, haLtV⟩] at hv
      exact param_point_eq hv
    · obtain ⟨cFin, hcFree, _⟩ := v2f_case_free hv2f (a := ⟨aNat, haLtV⟩) hcf
      rw [← hcFree, slvs2BoxXIv_free hPV.hfreeInj _ cFin] at hv
      have hubrF : useBoxRad = false := Bool.eq_false_iff.mpr fun hu => hNotFree ⟨hu, hcf⟩
      rw [hubrF, ite_eq_right (by decide), hcFree] at hv
      exact CReal.le_antisymm hv.2 hv.1
  unfold slvs2Fb64ListToKrawIv; rw [fb64List_getD_set_self (by rw [hvL]; exact hi), hvEq]
  exact (fb64_encloses_iff_inIv hne _).mp hw

private theorem eval_post_binop {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat bNat : Nat} {w : Fb64Word} {op : Slvs2Op}
    (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = op) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (hbEq : (P.nodes ⟨i, hi⟩).b = bNat) (haLt : aNat < i) (hbLt : bNat < i) (hwf : w.Wf)
    (hne : w.rad_m ≠ fb64IndetRad)
    (hspec : ∀ (f : CReal → CReal → CReal),
      (op = .add → f = (· + ·)) → (op = .sub → f = (· - ·)) → (op = .mul → f = (· * ·)) →
      ∀ u v : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u →
        (valWs.getD bNat slvs2Fb64IndetWord).Encloses v → w.Encloses (f u v))
    (hopCase : op = .add ∨ op = .sub ∨ op = .mul) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  rcases hopCase with rfl | rfl | rfl
  · intro ha hb u v hu hv
    unfold slvs2Fb64ListToKrawIv at hu hv ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
    rw [haF, fb64List_getD_set_ne (by omega)] at hu
    rw [hbF, fb64List_getD_set_ne (by omega)] at hv
    exact (fb64_encloses_iff_inIv hne _).mp
      (hspec (· + ·) (fun _ => rfl) (fun h => by cases h) (fun h => by cases h)
        u v (fb64_encloses_of_inIv hu) (fb64_encloses_of_inIv hv))
  · intro ha hb u v hu hv
    unfold slvs2Fb64ListToKrawIv at hu hv ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
    rw [haF, fb64List_getD_set_ne (by omega)] at hu
    rw [hbF, fb64List_getD_set_ne (by omega)] at hv
    exact (fb64_encloses_iff_inIv hne _).mp
      (hspec (· - ·) (fun h => by cases h) (fun _ => rfl) (fun h => by cases h)
        u v (fb64_encloses_of_inIv hu) (fb64_encloses_of_inIv hv))
  · intro ha hb u v hu hv
    unfold slvs2Fb64ListToKrawIv at hu hv ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
    rw [haF, fb64List_getD_set_ne (by omega)] at hu
    rw [hbF, fb64List_getD_set_ne (by omega)] at hv
    exact (fb64_encloses_iff_inIv hne _).mp
      (hspec (· * ·) (fun h => by cases h) (fun h => by cases h) (fun _ => rfl)
        u v (fb64_encloses_of_inIv hu) (fb64_encloses_of_inIv hv))

private theorem eval_post_div {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat bNat : Nat} {w0 w : Fb64Word}
    (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .div)
    (haEq : (P.nodes ⟨i, hi⟩).a = aNat) (hbEq : (P.nodes ⟨i, hi⟩).b = bNat)
    (haLt : aNat < i) (hbLt : bNat < i) (hwf : w.Wf)
    (hDivBnd : ((0 : Rat) < (fb64ToKrawIv (valWs.getD bNat slvs2Fb64IndetWord)).lo ∨
        (fb64ToKrawIv (valWs.getD bNat slvs2Fb64IndetWord)).hi < 0) ∧
      ∀ v : CReal, (valWs.getD bNat slvs2Fb64IndetWord).Encloses v → v ≠ 0)
    (hinv : ∀ v : CReal, (valWs.getD bNat slvs2Fb64IndetWord).Encloses v → v ≠ 0 → w0.Encloses v⁻¹)
    (hmul : ∀ u v : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u →
      w0.Encloses v → w.Encloses (u * v))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha hb
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  have hbF : (⟨(P.nodes ⟨i, hi⟩).b, hb⟩ : Fin P.nNodes).val = bNat := hbEq
  have hib : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨(P.nodes ⟨i, hi⟩).b, hb⟩ =
      fb64ToKrawIv (valWs.getD bNat slvs2Fb64IndetWord) := by
    unfold slvs2Fb64ListToKrawIv; rw [hbF, fb64List_getD_set_ne (by omega)]
  refine ⟨by rw [hib]; exact hDivBnd.1, fun u v hu hv => ?_⟩
  unfold slvs2Fb64ListToKrawIv at hu hv ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  rw [haF, fb64List_getD_set_ne (by omega)] at hu
  rw [hbF, fb64List_getD_set_ne (by omega)] at hv
  have hvEnc := fb64_encloses_of_inIv hv
  have hprod := hmul u v⁻¹ (fb64_encloses_of_inIv hu) (hinv v hvEnc (hDivBnd.2 v hvEnc))
  rw [← CReal.div_eq_mul_inv] at hprod
  exact (fb64_encloses_iff_inIv hne _).mp hprod

private theorem eval_post_neg {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .neg) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hneg : ∀ u : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u → w.Encloses (-u))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha u hu
  unfold slvs2Fb64ListToKrawIv at hu ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  rw [haF, fb64List_getD_set_ne (by omega)] at hu
  exact (fb64_encloses_iff_inIv hne _).mp (hneg u (fb64_encloses_of_inIv hu))

private theorem eval_post_sqrt {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .sqrt) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hLoNN : (0 : Rat) ≤ (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)).lo)
    (hAllNN : ∀ u : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u → (0 : CReal) ≤ u)
    (hsq : ∀ u : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u → (0 : CReal) ≤ u →
      w.Encloses (cSqrt u))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ =
      fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord) := by
    unfold slvs2Fb64ListToKrawIv; rw [haF, fb64List_getD_set_ne (by omega)]
  refine ⟨by rw [hia]; exact hLoNN, fun u hu => ?_⟩
  unfold slvs2Fb64ListToKrawIv at hu ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  rw [haF, fb64List_getD_set_ne (by omega)] at hu
  have huEnc := fb64_encloses_of_inIv hu
  exact (fb64_encloses_iff_inIv hne _).mp (hsq u huEnc (hAllNN u huEnc))

private theorem eval_post_square {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes)
    (hop : (P.nodes ⟨i, hi⟩).op = .square) (haEq : (P.nodes ⟨i, hi⟩).a = aNat)
    (haLt : aNat < i) (hwf : w.Wf)
    (hsqr : ∀ u : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u → w.Encloses (u * u))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩; rw [hop]
  intro ha u hu
  unfold slvs2Fb64ListToKrawIv at hu ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
  rw [haF, fb64List_getD_set_ne (by omega)] at hu
  exact (fb64_encloses_iff_inIv hne _).mp (hsqr u (fb64_encloses_of_inIv hu))

private theorem div_bnd_of_sgn {w : Fb64Word} {sgnRc : BitVec 64}
    (hcases : sgnRc = 0#64 ∨ sgnRc = 1#64 ∨ sgnRc = BitVec.ofInt 64 (-1))
    (hne0 : sgnRc ≠ 0#64)
    (hP : sgnRc = 1#64 → ∀ x : CReal, w.Encloses x → (0 : CReal) < x)
    (hN : sgnRc = BitVec.ofInt 64 (-1) → ∀ x : CReal, w.Encloses x → x < (0 : CReal)) :
    ((0 : Rat) < (fb64ToKrawIv w).lo ∨ (fb64ToKrawIv w).hi < 0) ∧
    ∀ v : CReal, w.Encloses v → v ≠ 0 := by
  rcases hcases with h0 | h1 | hm1
  · exact absurd h0 hne0
  · refine ⟨Or.inl (brep_fb64_sgn_pos_lo (hP h1)).2, fun v hv h0 => by
      have hlt := hP h1 v hv; rw [h0] at hlt
      exact absurd ((CReal.ofRat_lt_iff 0 0).mp hlt) (by decide)⟩
  · refine ⟨Or.inr (brep_fb64_sgn_neg_hi (hN hm1)).2, fun v hv h0 => by
      have hlt := hN hm1 v hv; rw [h0] at hlt
      exact absurd ((CReal.ofRat_lt_iff 0 0).mp hlt) (by decide)⟩

private theorem scr_read_tmp_set_self {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} {w : Fb64Word} (hk : k < tmps.length) (hwf : w.Wf)
    (hm : (array64 inPtr ws ⋆
      Slvs2ScrMem scrPtr P (tmps.set k w) v2fWs valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * k)) w := by
  have h := scr_read_tmp hm (j := k) (by rw [List.length_set]; exact hk)
    (by rw [fb64List_getD_set_self hk]; exact hwf)
  rwa [fb64List_getD_set_self hk] at h

private theorem scr_read_tmp_set0_after1 {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w0 w1 : Fb64Word} (hL : tmps.length = slvs2TmpBalls)
    (hwf0 : w0.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P ((tmps.set 0 w0).set 1 w1) v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m scrPtr w0 := by
  have h := scr_read_tmp hm (j := 0) (by rw [List.length_set, List.length_set, hL]; decide)
    (by rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide)]
        exact hwf0)
  rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide),
    show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at h
  exact h

private theorem eval_param_xstar_ptr (inPtr : BitVec 64) {P : Slvs2Problem} (hPV : P.Valid)
    {aNat : Nat} (haLtV : aNat < P.nVars) :
    inPtr + (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
      8#64 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
      2#64 * ((4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7) &&& ~~~7) +
      8#64 * (BitVec.ofNat 32 aNat).setWidth 64) =
      inPtr + BitVec.ofNat 64 (8 * (8 + 2 * P.nNodes + P.nConsts +
        2 * (slvs1Align8 (4 * P.mEqs) / 8) + aNat)) := by
  have hnv := hPV.hnVars; have hme := hPV.hmEqs; have hnn := hPV.hnNodes; have hnc := hPV.hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  have h1 := bv64_xstar_off P.nNodes P.nConsts (slvs1Align8 (4 * P.mEqs) / 8) aNat
  rw [slvs1Align8_div8_mul8 (4 * P.mEqs)] at h1
  rw [bv32_setWidth64_ofNat P.nNodes (by omega), bv32_setWidth64_ofNat P.nConsts (by omega),
    bv64_align8_4x P.mEqs (by omega), bv32_setWidth64_ofNat aNat (by omega), h1]

private theorem eval_param_brad_ptr (inPtr : BitVec 64) {P : Slvs2Problem} (hPV : P.Valid)
    {v : BitVec 32} {cFin : Fin P.mEqs} (hcTag : v = BitVec.ofNat 32 cFin.val) :
    inPtr + (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
      8#64 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
      2#64 * ((4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7) &&& ~~~7) +
      8#64 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 8#64 * v.setWidth 64) =
      inPtr + BitVec.ofNat 64 (8 * (8 + 2 * P.nNodes + P.nConsts +
        2 * (slvs1Align8 (4 * P.mEqs) / 8) + P.nVars + cFin.val)) := by
  have hnv := hPV.hnVars; have hme := hPV.hmEqs; have hnn := hPV.hnNodes; have hnc := hPV.hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  have hcLt : cFin.val < 2 ^ 32 := by have := cFin.isLt; omega
  have h1 := bv64_brad_off P.nNodes P.nConsts (slvs1Align8 (4 * P.mEqs) / 8) P.nVars cFin.val
  rw [slvs1Align8_div8_mul8 (4 * P.mEqs)] at h1
  rw [bv32_setWidth64_ofNat P.nNodes (by omega), bv32_setWidth64_ofNat P.nConsts (by omega),
    bv64_align8_4x P.mEqs (by omega), bv32_setWidth64_ofNat P.nVars (by omega), hcTag,
    bv32_setWidth64_ofNat cFin.val hcLt, h1]

private theorem eval_param_xrad_ptr (inPtr : BitVec 64) {P : Slvs2Problem} (hPV : P.Valid)
    {aNat : Nat} (haLtV : aNat < P.nVars) :
    inPtr + (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
      8#64 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
      2#64 * ((4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7) &&& ~~~7) +
      8#64 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
      8#64 * (BitVec.ofNat 32 P.mEqs).setWidth 64 +
      BitVec.ofNat 64 (if P.resOnly then 0 else 8 * P.mEqs * P.mEqs) +
      8#64 * (BitVec.ofNat 32 aNat).setWidth 64) =
      inPtr + BitVec.ofNat 64 (8 * (8 + 2 * P.nNodes + P.nConsts +
        2 * (slvs1Align8 (4 * P.mEqs) / 8) + P.nVars + P.mEqs +
        (if P.resOnly then 0 else P.mEqs * P.mEqs) + aNat)) := by
  have hnv := hPV.hnVars; have hme := hPV.hmEqs; have hnn := hPV.hnNodes; have hnc := hPV.hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  have hrmEq : BitVec.ofNat 64 (if P.resOnly then 0 else 8 * P.mEqs * P.mEqs) =
      BitVec.ofNat 64 (8 * (if P.resOnly then 0 else P.mEqs * P.mEqs)) := by
    split <;> simp [Nat.mul_assoc]
  have h1 := bv64_xrad_off P.nNodes P.nConsts (slvs1Align8 (4 * P.mEqs) / 8) P.nVars P.mEqs
    (if P.resOnly then 0 else P.mEqs * P.mEqs) aNat
  rw [slvs1Align8_div8_mul8 (4 * P.mEqs)] at h1
  rw [bv32_setWidth64_ofNat P.nNodes (by omega), bv32_setWidth64_ofNat P.nConsts (by omega),
    bv64_align8_4x P.mEqs (by omega), bv32_setWidth64_ofNat P.nVars (by omega),
    bv32_setWidth64_ofNat P.mEqs (by omega), hrmEq, bv32_setWidth64_ofNat aNat (by omega), h1]

private theorem eval_rmat_eq_false {P : Slvs2Problem} (hPV : P.Valid)
    (hc : (if P.resOnly = true then (1#64 : BitVec 64) else 0#64) = 0#64) :
    (8 : BitVec 64) * (BitVec.ofNat 32 P.mEqs).setWidth 64 *
      (BitVec.ofNat 32 P.mEqs).setWidth 64 =
      BitVec.ofNat 64 (if P.resOnly then 0 else 8 * P.mEqs * P.mEqs) := by
  have hme := hPV.hmEqs; unfold slvs2MaxEqs at hme
  have hroF : P.resOnly = false := by
    by_cases hro : P.resOnly = true
    · rw [ite_eq_left hro] at hc; exact absurd hc (by decide)
    · exact Bool.eq_false_iff.mpr hro
  rw [hroF, ite_eq_right (by decide), bv32_setWidth64_ofNat P.mEqs (by omega), bv64_rmat_bytes]

private theorem eval_rmat_eq_true {P : Slvs2Problem}
    (hc : (if P.resOnly = true then (1#64 : BitVec 64) else 0#64) ≠ 0#64) :
    (0 : BitVec 64) = BitVec.ofNat 64 (if P.resOnly then 0 else 8 * P.mEqs * P.mEqs) := by
  have hroT : P.resOnly = true := by
    by_cases hro : P.resOnly = true
    · exact hro
    · rw [ite_eq_right hro] at hc; exact absurd rfl hc
  rw [ite_eq_left hroT]; rfl

private theorem eval_flag_bit1 {P : Slvs2Problem} (hPV : P.Valid) :
    ((BitVec.ofNat 32 P.flags).setWidth 64 &&& 1#64 ≠ 0 →
      (1 : BitVec 64) = if P.resOnly = true then 1#64 else 0#64) ∧
    ((BitVec.ofNat 32 P.flags).setWidth 64 &&& 1#64 = 0 →
      (0 : BitVec 64) = if P.resOnly = true then 1#64 else 0#64) := by
  have hfl := hPV.hflags
  have hFl64 := bv32_setWidth64_ofNat P.flags (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hFl64] at hc
    have hroT : P.resOnly = true := by rw [hfl.2.1]; exact flags_bit1_ne_zero hfl.1 hc
    exact (ite_eq_left hroT).symm
  · rw [hFl64] at hc
    have hroF : P.resOnly = false := by rw [hfl.2.1]; exact (flags_bit1_eq_zero hfl.1).mp hc
    exact (ite_eq_right (by rw [hroF]; decide)).symm

private theorem eval_flag_bit2 {P : Slvs2Problem} (hPV : P.Valid) :
    ((BitVec.ofNat 32 P.flags).setWidth 64 &&& 2#64 ≠ 0 →
      (1 : BitVec 64) = if P.boxGdt = true then 1#64 else 0#64) ∧
    ((BitVec.ofNat 32 P.flags).setWidth 64 &&& 2#64 = 0 →
      (0 : BitVec 64) = if P.boxGdt = true then 1#64 else 0#64) := by
  have hfl := hPV.hflags
  have hFl64 := bv32_setWidth64_ofNat P.flags (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hFl64] at hc
    have hbgT : P.boxGdt = true := by rw [hfl.2.2]; exact flags_bit2_ne_zero hfl.1 hc
    exact (ite_eq_left hbgT).symm
  · rw [hFl64] at hc
    have hbgF : P.boxGdt = false := by rw [hfl.2.2]; exact (flags_bit2_eq_zero hfl.1).mp hc
    exact (ite_eq_right (by rw [hbgF]; decide)).symm

private def EvalNodeJoinInv (inPtr scrPtr : BitVec 64) (ws : List (BitVec 64)) (P : Slvs2Problem)
    (useBoxRad : Bool) (v2fWs : List (BitVec 32)) (valWs resWs dWs jWs : List Fb64Word)
    (R : Mem 64 → Prop) (idx : Nat) (hidx : idx < P.nNodes)
    (st : List Fb64Word × Fb64Word) (m' : Mem 64) : Prop :=
  st.1.length = slvs2TmpBalls ∧ st.2.Wf ∧
  (array64 inPtr ws ⋆
    Slvs2ScrMem scrPtr P st.1 v2fWs (valWs.set idx st.2) resWs dWs jWs ⋆ R) m' ∧
  (st.2.rad_m ≠ fb64IndetRad → Slvs2ValNodeOkAt P useBoxRad (valWs.set idx st.2) ⟨idx, hidx⟩)

/-! ## 2. `slvs2_eval_node_wp` (fn 22) -/


private theorem eval_post_trig {ws : List (BitVec 64)} {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} {i aNat opN : Nat} {w : Fb64Word}
    (hi : i < P.nNodes) (hvL : valWs.length = P.nNodes)
    (hNdEq : P.nodes ⟨i, hi⟩ = slvs2ExtractNode ws i)
    (hOpEq : slvs1GetU32 ws 8 (4 * i) = opN)
    (hOpTrig : opN = 9 ∨ opN = 10 ∨ opN = 11 ∨ opN = 12)
    (haEq : (P.nodes ⟨i, hi⟩).a = aNat) (haLt : aNat < i) (hwf : w.Wf)
    (hSin : opN = 9 → ∀ u : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u →
      w.Encloses (cSin u))
    (hCos : opN = 10 → ∀ u : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u →
      w.Encloses (cCos u))
    (hAsin : opN = 11 →
      ((-1 : Rat) < (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)).lo ∧
       (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)).hi < 1) ∧
      ∀ u : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u → w.Encloses (cAsin u))
    (hAcos : opN = 12 →
      ((-1 : Rat) < (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)).lo ∧
       (fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord)).hi < 1) ∧
      ∀ u : CReal, (valWs.getD aNat slvs2Fb64IndetWord).Encloses u → w.Encloses (cAcos u))
    (hne : w.rad_m ≠ fb64IndetRad) :
    Slvs2ValNodeOkAt P useBoxRad (valWs.set i w) ⟨i, hi⟩ := by
  unfold Slvs2ValNodeOkAt; dsimp only
  rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
  refine ⟨hwf, hne, ?_⟩
  have hOp : (P.nodes ⟨i, hi⟩).op = (Slvs2Op.ofNat? opN).getD .const := by
    rw [hNdEq]; unfold slvs2ExtractNode
    change (Slvs2Op.ofNat? (slvs1GetU32 ws 8 (4 * i))).getD .const = _
    rw [hOpEq]
  rcases hOpTrig with rfl | rfl | rfl | rfl
  · rw [hOp]; intro ha u hu
    unfold slvs2Fb64ListToKrawIv at hu ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    rw [haF, fb64List_getD_set_ne (by omega)] at hu
    exact (fb64_encloses_iff_inIv hne _).mp (hSin rfl u (fb64_encloses_of_inIv hu))
  · rw [hOp]; intro ha u hu
    unfold slvs2Fb64ListToKrawIv at hu ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    rw [haF, fb64List_getD_set_ne (by omega)] at hu
    exact (fb64_encloses_iff_inIv hne _).mp (hCos rfl u (fb64_encloses_of_inIv hu))
  · rw [hOp]; intro ha
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ =
        fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord) := by
      unfold slvs2Fb64ListToKrawIv; rw [haF, fb64List_getD_set_ne (by omega)]
    obtain ⟨hDom, hEnc⟩ := hAsin rfl
    refine ⟨by rw [hia]; exact hDom, fun u hu => ?_⟩
    unfold slvs2Fb64ListToKrawIv at hu ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
    rw [haF, fb64List_getD_set_ne (by omega)] at hu
    exact (fb64_encloses_iff_inIv hne _).mp (hEnc u (fb64_encloses_of_inIv hu))
  · rw [hOp]; intro ha
    have haF : (⟨(P.nodes ⟨i, hi⟩).a, ha⟩ : Fin P.nNodes).val = aNat := haEq
    have hia : slvs2Fb64ListToKrawIv (valWs.set i w) ⟨(P.nodes ⟨i, hi⟩).a, ha⟩ =
        fb64ToKrawIv (valWs.getD aNat slvs2Fb64IndetWord) := by
      unfold slvs2Fb64ListToKrawIv; rw [haF, fb64List_getD_set_ne (by omega)]
    obtain ⟨hDom, hEnc⟩ := hAcos rfl
    refine ⟨by rw [hia]; exact hDom, fun u hu => ?_⟩
    unfold slvs2Fb64ListToKrawIv at hu ⊢; rw [fb64List_getD_set_self (by rw [hvL]; exact hi)]
    rw [haF, fb64List_getD_set_ne (by omega)] at hu
    exact (fb64_encloses_iff_inIv hne _).mp (hEnc u (fb64_encloses_of_inIv hu))

private theorem scr_focus_val_two_tmps {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {a idx : Nat}
    (haLt : a < idx) (hi : idx < valWs.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ (F : Mem 64 → Prop),
      (Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * idx))
        (valWs.getD idx slvs2Fb64IndetWord) ⋆
       Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * a))
        (valWs.getD a slvs2Fb64IndetWord) ⋆
       Slvs2Fb64ArrayAt scrPtr tmps ⋆ F) m ∧
      ∀ (w : Fb64Word) (tmps' : List Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * idx))
          w ⋆
         Fb64WordAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * a))
          (valWs.getD a slvs2Fb64IndetWord) ⋆
         Slvs2Fb64ArrayAt scrPtr tmps' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs (valWs.set idx w) resWs dWs jWs ⋆ R)
          m' := by
  unfold Slvs2ScrMem at hm
  let vp := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
  have hSplitI := slvs2Fb64ArrayAt_split valWs idx hi (p := vp)
  have hTakeL : (valWs.take idx).length = idx := List.length_take_of_le (by omega)
  have hSplitA := slvs2Fb64ArrayAt_split (valWs.take idx) a (by omega) (p := vp)
  have hgi : valWs[idx]'hi = valWs.getD idx slvs2Fb64IndetWord := by simp [List.getD, hi]
  have hga : (valWs.take idx)[a]'(by omega) = valWs.getD a slvs2Fb64IndetWord := by
    simp [List.getD, show a < valWs.length by omega]
  rw [hSplitI, hSplitA, hgi, hga] at hm
  refine ⟨_, by fperm hm, fun w tmps' m' hm' => ?_⟩
  have hReA : (Slvs2Fb64ArrayAt vp (valWs.take idx) ⋆
      (Fb64WordAt (vp + BitVec.ofNat 64 (16 * idx)) w ⋆
       Slvs2Fb64ArrayAt (vp + BitVec.ofNat 64 (16 * (idx + 1))) (valWs.drop (idx + 1)) ⋆
       Slvs2Fb64ArrayAt scrPtr tmps' ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       array64 inPtr ws ⋆ R)) m' := by
    rw [hSplitA, hga]; fperm hm'
  have hSet := slvs2Fb64ArrayAt_set hi w (by fperm hReA)
  unfold Slvs2ScrMem; fperm hSet

/-! ## 2a. `slvs2_eval_trig_node_wp` -/

public theorem slvs2_eval_trig_node_wp (Γ : Env)
    (hSinCosCore : Γ.Has "slvs2_ball_sin_cos_core" slvs2BallSinCosCoreSpec)
    (hAbsLt1 : Γ.Has "slvs2_ball_abs_lt_one" slvs2BallAbsLtOneSpec)
    (hAsin : Γ.Has "slvs2_ball_asin" slvs2BallAsinSpec)
    (hAcos : Γ.Has "slvs2_ball_acos" slvs2BallAcosSpec) :
    ∀ xs m Q X, slvs2EvalTrigNodeSpec xs m Q X →
      Func.wp Γ slvs2_eval_trig_node.body xs m Q X := by
  dsimp [slvs2_eval_trig_node]
  rintro ⟨dstPtr, vaPtr, tmpPtr, opBV, ⟨⟩⟩ m Q X ⟨wInit, wa, tmps, R, hWfA, hTL, hOpC, hMem, hQ⟩
  have hTW : tmpPtr + (10 : BitVec 64) * 16 = tmpPtr + 160#64 := rfl
  unfold Func.wp slvs2_eval_trig_node_body
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state0 (α := Fb64Word × List Fb64Word)
    (Inv := fun (w, tmps') m' =>
      tmps'.length = slvs2TmpBalls ∧
      (Fb64WordAt dstPtr w ⋆ Fb64WordAt vaPtr wa ⋆ Slvs2Fb64ArrayAt tmpPtr tmps' ⋆ R) m' ∧
      w.Wf ∧
      (opBV = 9#64 → ∀ u : CReal, wa.Encloses u → w.Encloses (cSin u)) ∧
      (opBV = 10#64 → ∀ u : CReal, wa.Encloses u → w.Encloses (cCos u)) ∧
      (opBV = 11#64 →
        ((-1 : Rat) < (fb64ToKrawIv wa).lo ∧ (fb64ToKrawIv wa).hi < 1) ∧
        ∀ u : CReal, wa.Encloses u → w.Encloses (cAsin u)) ∧
      (opBV = 12#64 →
        ((-1 : Rat) < (fb64ToKrawIv wa).lo ∧ (fb64ToKrawIv wa).hi < 1) ∧
        ∀ u : CReal, wa.Encloses u → w.Encloses (cAcos u)))
    (fun _ ⟨w, tmps'⟩ m' ⟨hL', hm', hPost⟩ =>
      hQ 0#64 w tmps' m' (Or.inl rfl) hL' hm' (fun _ => hPost))
    (fun Jend hJend => ?_)
  sym =>
    fsteps_nogrp
    · ftactic => -- op == 9 (SIN)
        have h9 : opBV = 9#64 := hc
        obtain ⟨hPreL, hMidL, hSufL, hSl⟩ := slvs2Fb64ArrayAt_slice (k := 10) (len := 13)
          (by rw [hTL]; decide) (by fperm hMem : (Slvs2Fb64ArrayAt tmpPtr tmps ⋆ _) m)
        rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl] at hSl
        have hPreSp := slvs2Fb64ArrayAt_split (tmps.take 10) 0 (by omega) (p := tmpPtr)
        rw [hPreSp, show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero] at hSl
        have hS1 : (Fb64Slot dstPtr ⋆ (Fb64WordAt tmpPtr ((tmps.take 10)[0]'(by omega)) ⋆
            Fb64WordAt vaPtr wa ⋆ Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆
            (Slvs2Fb64ArrayAt tmpPtr ((tmps.take 10).take 0) ⋆
             Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (0 + 1))) ((tmps.take 10).drop 1) ⋆
             Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆ R))) m :=
          fb64WordAt_to_slot (by fperm hSl)
        have hS2 : (Fb64Slot tmpPtr ⋆ (Fb64Slot dstPtr ⋆ Fb64WordAt vaPtr wa ⋆
            Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆
            (Slvs2Fb64ArrayAt tmpPtr ((tmps.take 10).take 0) ⋆
             Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (0 + 1))) ((tmps.take 10).drop 1) ⋆
             Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆ R))) m :=
          fb64WordAt_to_slot (by fperm hS1)
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hTW]
        refine hSinCosCore _ m _ X ⟨wa, (tmps.drop 10).take 13, _, hWfA, hMidL, by fperm hS2,
          fun ws wc wks' m1 hwfS _ hwkL hSC hm1 => ?_⟩
        have hPreSet := slvs2Fb64ArrayAt_set (p := tmpPtr) (ws := tmps.take 10) (i := 0)
          (by omega) wc
          (by rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]; fperm hm1)
        have hUn := slvs2Fb64ArrayAt_unslice (p := tmpPtr) (pre := (tmps.take 10).set 0 wc)
          (k := 10) (len := 13) (by rw [List.length_set, hPreL]) hwkL
          (by rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl]; fperm hPreSet)
        refine hJend (ws, (tmps.take 10).set 0 wc ++ wks' ++ tmps.drop 23) m1
          ⟨by rw [hUn.1]; simp [List.length_drop, hTL], by fperm hUn.2.2.2.2,
            hwfS, fun _ u hu => (hSC u hu).1,
            fun h => absurd (h9.symm.trans h) (by decide),
            fun h => absurd (h9.symm.trans h) (by decide),
            fun h => absurd (h9.symm.trans h) (by decide)⟩
    · ftactic => -- op != 9
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 10 (COS)
              have h10 : opBV = 10#64 := hc
              obtain ⟨hPreL, hMidL, hSufL, hSl⟩ := slvs2Fb64ArrayAt_slice (k := 10) (len := 13)
                (by rw [hTL]; decide) (by fperm hMem : (Slvs2Fb64ArrayAt tmpPtr tmps ⋆ _) m)
              rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl] at hSl
              have hPreSp := slvs2Fb64ArrayAt_split (tmps.take 10) 0 (by omega) (p := tmpPtr)
              rw [hPreSp, show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero] at hSl
              let pre := tmps.take 10
              have hPreL' : 0 < pre.length := by dsimp only [pre]; omega
              have hS1 : (Fb64Slot dstPtr ⋆ (Fb64WordAt tmpPtr (pre[0]'hPreL') ⋆
                  Fb64WordAt vaPtr wa ⋆
                  Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆
                  (Slvs2Fb64ArrayAt tmpPtr (pre.take 0) ⋆
                   Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (0 + 1))) (pre.drop 1) ⋆
                   Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆
                   R))) m :=
                fb64WordAt_to_slot (by dsimp only [pre]; fperm hSl)
              have hS2 : (Fb64Slot tmpPtr ⋆ (Fb64Slot dstPtr ⋆ Fb64WordAt vaPtr wa ⋆
                  Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps.drop 10).take 13) ⋆
                  (Slvs2Fb64ArrayAt tmpPtr (pre.take 0) ⋆
                   Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (0 + 1))) (pre.drop 1) ⋆
                   Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 13))) (tmps.drop 23) ⋆
                   R))) m :=
                fb64WordAt_to_slot (by fperm hS1)
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hTW]
              refine hSinCosCore _ m _ X ⟨wa, (tmps.drop 10).take 13, _, hWfA, hMidL, by fperm hS2,
                fun ws wc wks' m1 _ hwfC hwkL hSC hm1 => ?_⟩
              have hPreSet := slvs2Fb64ArrayAt_set (p := tmpPtr) (ws := tmps.take 10) (i := 0)
                (by omega) ws
                (by rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]; fperm hm1)
              have hUn := slvs2Fb64ArrayAt_unslice (p := tmpPtr) (pre := (tmps.take 10).set 0 ws)
                (k := 10) (len := 13) (by rw [List.length_set, hPreL]) hwkL
                (by rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl]; fperm hPreSet)
              refine hJend (wc, (tmps.take 10).set 0 ws ++ wks' ++ tmps.drop 23) m1
                ⟨by rw [hUn.1]; simp [List.length_drop, hTL], by fperm hUn.2.2.2.2,
                  hwfC, fun h => absurd (h10.symm.trans h) (by decide),
                  fun _ u hu => (hSC u hu).2,
                  fun h => absurd (h10.symm.trans h) (by decide),
                  fun h => absurd (h10.symm.trans h) (by decide)⟩
          · ftactic => -- op != 10
              refine wp_join0_jump hJend fun Jend hJend => ?_
              sym =>
                fsteps_nogrp
                · ftactic => -- op == 11 (ASIN)
                    have h11 : opBV = 11#64 := hc
                    obtain ⟨hPreL1, hMidL1, hSufL1, hSl1⟩ := slvs2Fb64ArrayAt_slice (k := 10)
                      (len := 2) (by rw [hTL]; decide)
                      (by fperm hMem : (Slvs2Fb64ArrayAt tmpPtr tmps ⋆ _) m)
                    rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl] at hSl1
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hTW]
                    refine hAbsLt1 _ m _ X ⟨wa, (tmps.drop 10).take 2, _, hWfA, hMidL1,
                      by fperm hSl1, fun ok w2' m1 hOk01 hw2L hm1 hOk1 => ?_⟩
                    have hUn1 := slvs2Fb64ArrayAt_unslice (p := tmpPtr) (k := 10) (len := 2)
                      hPreL1 hw2L
                      (by rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl]; fperm hm1)
                    let tmps1 := tmps.take 10 ++ w2' ++ tmps.drop 12
                    have hTL1 : tmps1.length = slvs2TmpBalls := by
                      dsimp only [tmps1]; rw [hUn1.1]; unfold slvs2TmpBalls; omega
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact hQ _ wInit tmps1 m1 (Or.inr rfl) hTL1 (by fperm hUn1.2.2.2.2)
                            (fun h0 => absurd h0 (by decide))
                      · ftactic =>
                          have hOkEq : ok = 1#64 := hOk01.resolve_left (by assumption)
                          obtain ⟨_, hLo, hHi, hOpen⟩ := hOk1 hOkEq
                          obtain ⟨hPreL2, hMidL2, hSufL2, hSl2⟩ := slvs2Fb64ArrayAt_slice (k := 10)
                            (len := 16) (by rw [hTL1]; decide)
                            (by fperm hUn1.2.2.2.2 : (Slvs2Fb64ArrayAt tmpPtr tmps1 ⋆
                              (Fb64WordAt vaPtr wa ⋆ Fb64WordAt dstPtr wInit ⋆ R)) m1)
                          rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl] at hSl2
                          have hSlot : (Fb64Slot dstPtr ⋆ (Fb64WordAt vaPtr wa ⋆
                              Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps1.drop 10).take 16) ⋆
                              (Slvs2Fb64ArrayAt tmpPtr (tmps1.take 10) ⋆
                               Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 16)))
                                 (tmps1.drop 26) ⋆ R))) m1 :=
                            fb64WordAt_to_slot (by fperm hSl2)
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hAsin _ m1 _ X ⟨wa, (tmps1.drop 10).take 16, _, hWfA, hMidL2,
                            by fperm hSlot, fun w w16' m2 hwf hw16L hAsE hm2 => ?_⟩
                          have hUn2 := slvs2Fb64ArrayAt_unslice (p := tmpPtr) (k := 10) (len := 16)
                            hPreL2 hw16L
                            (by rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl]; fperm hm2)
                          refine hJend (w, tmps1.take 10 ++ w16' ++ tmps1.drop 26) m2
                            ⟨by rw [hUn2.1]; simp [List.length_drop, hTL1],
                              by fperm hUn2.2.2.2.2, hwf,
                              fun h => absurd (h11.symm.trans h) (by decide),
                              fun h => absurd (h11.symm.trans h) (by decide),
                              fun _ => ⟨⟨hLo, hHi⟩, fun u hu =>
                                hAsE u hu (hOpen u hu).1 (hOpen u hu).2⟩,
                              fun h => absurd (h11.symm.trans h) (by decide)⟩
                · ftactic => -- else: op == 12 (ACOS)
                    have h12 : opBV = 12#64 := by
                      rcases hOpC with h | h | h | h
                      · exact absurd h (by assumption)
                      · exact absurd h (by assumption)
                      · exact absurd h (by assumption)
                      · exact h
                    obtain ⟨hPreL1, hMidL1, hSufL1, hSl1⟩ := slvs2Fb64ArrayAt_slice (k := 10)
                      (len := 2) (by rw [hTL]; decide)
                      (by fperm hMem : (Slvs2Fb64ArrayAt tmpPtr tmps ⋆ _) m)
                    rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl] at hSl1
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hTW]
                    refine hAbsLt1 _ m _ X ⟨wa, (tmps.drop 10).take 2, _, hWfA, hMidL1,
                      by fperm hSl1, fun ok w2' m1 hOk01 hw2L hm1 hOk1 => ?_⟩
                    have hUn1 := slvs2Fb64ArrayAt_unslice (p := tmpPtr) (k := 10) (len := 2)
                      hPreL1 hw2L
                      (by rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl]; fperm hm1)
                    let tmps1 := tmps.take 10 ++ w2' ++ tmps.drop 12
                    have hTL1 : tmps1.length = slvs2TmpBalls := by
                      dsimp only [tmps1]; rw [hUn1.1]; unfold slvs2TmpBalls; omega
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact hQ _ wInit tmps1 m1 (Or.inr rfl) hTL1 (by fperm hUn1.2.2.2.2)
                            (fun h0 => absurd h0 (by decide))
                      · ftactic =>
                          have hOkEq : ok = 1#64 := hOk01.resolve_left (by assumption)
                          obtain ⟨_, hLo, hHi, hOpen⟩ := hOk1 hOkEq
                          obtain ⟨hPreL2, hMidL2, hSufL2, hSl2⟩ := slvs2Fb64ArrayAt_slice (k := 10)
                            (len := 18) (by rw [hTL1]; decide)
                            (by fperm hUn1.2.2.2.2 : (Slvs2Fb64ArrayAt tmpPtr tmps1 ⋆
                              (Fb64WordAt vaPtr wa ⋆ Fb64WordAt dstPtr wInit ⋆ R)) m1)
                          rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl] at hSl2
                          have hSlot : (Fb64Slot dstPtr ⋆ (Fb64WordAt vaPtr wa ⋆
                              Slvs2Fb64ArrayAt (tmpPtr + 160#64) ((tmps1.drop 10).take 18) ⋆
                              (Slvs2Fb64ArrayAt tmpPtr (tmps1.take 10) ⋆
                               Slvs2Fb64ArrayAt (tmpPtr + BitVec.ofNat 64 (16 * (10 + 18)))
                                 (tmps1.drop 28) ⋆ R))) m1 :=
                            fb64WordAt_to_slot (by fperm hSl2)
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hAcos _ m1 _ X ⟨wa, (tmps1.drop 10).take 18, _, hWfA, hMidL2,
                            by fperm hSlot, fun w w18' m2 hwf hw18L hAcE hm2 => ?_⟩
                          have hUn2 := slvs2Fb64ArrayAt_unslice (p := tmpPtr) (k := 10) (len := 18)
                            hPreL2 hw18L
                            (by rw [show BitVec.ofNat 64 (16 * 10) = 160#64 from rfl]; fperm hm2)
                          refine hJend (w, tmps1.take 10 ++ w18' ++ tmps1.drop 28) m2
                            ⟨by rw [hUn2.1]; simp [List.length_drop, hTL1],
                              by fperm hUn2.2.2.2.2, hwf,
                              fun h => absurd (h12.symm.trans h) (by decide),
                              fun h => absurd (h12.symm.trans h) (by decide),
                              fun h => absurd (h12.symm.trans h) (by decide),
                              fun _ => ⟨⟨hLo, hHi⟩, fun u hu =>
                                hAcE u hu (hOpen u hu).1 (hOpen u hu).2⟩⟩

private theorem eval_node_trig_a_lt {ws : List (BitVec 64)} {P : Slvs2Problem} {idx aNat : Nat}
    (hidx : idx < P.nNodes) (hNd : (P.nodes ⟨idx, hidx⟩).ValidWireAt P.isV2 P.nVars P.nConsts idx)
    (hNdEq : P.nodes ⟨idx, hidx⟩ = slvs2ExtractNode ws idx)
    (hOpLt : slvs1GetU32 ws 8 (4 * idx) ≤ 12) (haEq : (P.nodes ⟨idx, hidx⟩).a = aNat)
    (hTrigC : slvs1GetU32 ws 8 (4 * idx) = 9 ∨ slvs1GetU32 ws 8 (4 * idx) = 10 ∨
      slvs1GetU32 ws 8 (4 * idx) = 11 ∨ slvs1GetU32 ws 8 (4 * idx) = 12) :
    aNat < idx := by
  have hnd := hNd.2
  rcases hTrigC with h | h | h | h
  · have hop := eval_node_op_of_eq 9 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := eval_node_op_of_eq 10 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := eval_node_op_of_eq 11 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := eval_node_op_of_eq 12 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1

public theorem slvs2_eval_node_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hFromRad : Γ.Has "slvs_ball_from_f64_rad" slvs2BallFromF64RadSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hSqr : Γ.Has "brep_fb64_sqr" brepFb64SqrSpec)
    (hSgn : Γ.Has "brep_fb64_sgn" brepFb64SgnSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec)
    (hInv : Γ.Has "slvs_ball_inv" slvs2BallInvSpec)
    (hSqrt : Γ.Has "slvs_ball_sqrt" slvs2BallSqrtSpec)
    (hTrig : Γ.Has "slvs2_eval_trig_node" slvs2EvalTrigNodeSpec) :
    ∀ xs m Q X, slvs2EvalNodeSpec xs m Q X → Func.wp Γ slvs2_eval_node.body xs m Q X := by
  dsimp [slvs2_eval_node]
  rintro ⟨inPtr, scrPtr, idx, useBoxRadBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, hv2f, hidx, hpre, hQ⟩
  unfold Func.wp slvs2_eval_node_body
  have hPV := validInput_valid hV
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hfl := hPV.hflags; have hnv := hPV.hnVars; have hme := hPV.hmEqs
  have hnn := hPV.hnNodes; have hnc := hPV.hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  have hFlEq := hE.2.2.1.symm; have hNvEq := hE.2.2.2.1.symm; have hMeEq := hE.2.2.2.2.1.symm
  have hNnEq := hE.2.2.2.2.2.1.symm; have hNcEq := hE.2.2.2.2.2.2.1.symm
  have hNd := (hPV.hnodes ⟨idx.toNat, hidx⟩).2
  have hNdEq := hE.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨idx.toNat, hidx⟩
  have hOpLt := eval_node_op_le_12 hV hidx
  have hXStarF := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBRadF := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXRadF := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWsLenNodes : 8 + 2 * P.nNodes ≤ ws.length := by dsimp only at hWB; omega
  have htL := hLens.1; have hvL := hLens.2.2.1; clear hE hWB
  let resOnlyBV : BitVec 64 := if P.resOnly then 1#64 else 0#64
  let boxGdtBV : BitVec 64 := if P.boxGdt then 1#64 else 0#64
  let rMatBytesBV : BitVec 64 := BitVec.ofNat 64 (if P.resOnly then 0 else 8 * P.mEqs * P.mEqs)
  have hNn64 := bv32_setWidth64_ofNat P.nNodes (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldFl ldNv ldMe ldNn ldNc
      rw [show ldFl = BitVec.ofNat 32 P.flags from
            (u32_lo_eq_at (w0 := 0) (j := 2) rfl rfl (by omega)).trans (by rw [hFlEq]),
          show ldNv = BitVec.ofNat 32 P.nVars from
            (u32_hi_eq_at (w0 := 0) (j := 3) rfl rfl (by omega)).trans (by rw [hNvEq]),
          show ldMe = BitVec.ofNat 32 P.mEqs from
            (u32_lo_eq_at (w0 := 0) (j := 4) rfl rfl (by omega)).trans (by rw [hMeEq]),
          show ldNn = BitVec.ofNat 32 P.nNodes from
            (u32_hi_eq_at (w0 := 0) (j := 5) rfl rfl (by omega)).trans (by rw [hNnEq]),
          show ldNc = BitVec.ofNat 32 P.nConsts from
            (u32_lo_eq_at (w0 := 0) (j := 6) rfl rfl (by omega)).trans (by rw [hNcEq])]
      clear ldFl ldNv ldMe ldNn ldNc hFlEq hNvEq hMeEq hNnEq hNcEq
      refine wp_join1_pure_eval resOnlyBV (fun _ => ?_) (fun J1 hJ1 => by
        sym =>
          fsteps
          · tactic => rw [(eval_flag_bit1 hPV).1 hc]; exact hJ1
          · tactic => rw [(eval_flag_bit1 hPV).2 hc]; exact hJ1)
      sym => fsteps_nogrp; ftactic =>
      refine wp_join1_pure_eval boxGdtBV (fun _ => ?_) (fun J2 hJ2 => by
        sym =>
          fsteps
          · tactic => rw [(eval_flag_bit2 hPV).1 hc]; exact hJ2
          · tactic => rw [(eval_flag_bit2 hPV).2 hc]; exact hJ2)
      sym => fsteps_nogrp; ftactic =>
      refine wp_join1_pure_eval rMatBytesBV (fun _ => ?_) (fun J3 hJ3 => by
        sym =>
          fsteps
          · tactic => rw [eval_rmat_eq_false hPV hc]; exact hJ3
          · tactic => rw [eval_rmat_eq_true hc]; exact hJ3)
      sym => fsteps_nogrp; ftactic =>
      rename_i ldOp ldA ldB
      rw [show ldOp = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat)) from
            u32_lo_eq_at (w0 := 8) (j := 4 * idx.toNat)
              (eval_node_op_word (by unfold slvs1MaxNodes; omega)) (by omega)
              (by rw [eval_node_op_word (by unfold slvs1MaxNodes; omega)]; omega),
          show ldA = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat + 1)) from
            u32_load_at_eq (w0 := 8) (j := 4 * idx.toNat + 1)
              (eval_node_a_off (by unfold slvs1MaxNodes; omega))
              (by rw [eval_node_a_off (by unfold slvs1MaxNodes; omega)]; omega),
          show ldB = BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx.toNat + 2)) from
            u32_lo_eq_at (w0 := 8) (j := 4 * idx.toNat + 2)
              (eval_node_b_word (by unfold slvs1MaxNodes; omega)) (by omega)
              (by rw [eval_node_b_word (by unfold slvs1MaxNodes; omega)]; omega)]
      clear ldOp ldA ldB
      let valPtr := scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)
      rw [eval_node_val_ptr_eq scrPtr P.nVars (by omega)]
      have hValI := eval_node_idx16_eq valPtr idx
      let aNat := slvs1GetU32 ws 8 (4 * idx.toNat + 1)
      let bNat := slvs1GetU32 ws 8 (4 * idx.toNat + 2)
      have haEq : (P.nodes ⟨idx.toNat, hidx⟩).a = aNat := by rw [hNdEq]; rfl
      have hbEq : (P.nodes ⟨idx.toNat, hidx⟩).b = bNat := by rw [hNdEq]; rfl
      refine wp_join_state0 (α := List Fb64Word × Fb64Word)
        (Inv := EvalNodeJoinInv inPtr scrPtr ws P (useBoxRadBV != 0#64)
          v2fWs valWs resWs dWs jWs R idx.toNat hidx)
        ?_ (fun Jend hJend => ?_)
      · rintro _ ⟨tmps', w⟩ m' ⟨htL', hwWf, hm', hOkW⟩
        have hRdI := scr_read_val hm' (by rw [List.length_set, hLens.2.2.1]; exact hidx)
          (by rw [fb64List_getD_set_self (by rw [hLens.2.2.1]; exact hidx)]; exact hwWf)
        rw [fb64List_getD_set_self (by rw [hLens.2.2.1]; exact hidx)] at hRdI
        have hLdRad : loadVal m' i32 (valPtr + idx * 16 + 8) = some w.rad_m := by
          rw [hValI]; exact hRdI.2.1
        sym => fsteps_nogrp; ftactic =>
        refine ⟨_, hLdRad, ?_⟩
        clear hm hRdI hLdRad hValI hNd hNdEq hOpLt hWsLenNodes hXStarF hBRadF hXRadF
        sym =>
          fsteps
          · tactic =>
              exact hQ _ tmps' (valWs.set idx.toNat w) m' (by decide) (by decide) htL'
                (by rw [List.length_set, hLens.2.2.1]) hm' (fun h0 => absurd h0 (by decide))
          · tactic =>
              exact hQ 0#64 tmps' (valWs.set idx.toNat w) m' (by decide) (by decide) htL'
                (by rw [List.length_set, hLens.2.2.1]) hm'
                (fun _ => valPrefixOk_set_at hPV hidx hpre (hOkW hc))
      · sym =>
          fsteps_nogrp
          · ftactic => -- op == 0 (CONST)
              have hop : _ = Slvs2Op.const :=
                eval_node_op_of_eq 0 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd
              have hWB := slvs1_valid_word_bounds hV; dsimp only at hWB
              have hLdC := inBuf_load_u64 (k := 8 + 2 * P.nNodes + aNat) (by omega)
                (by fperm hm : (array64 inPtr ws ⋆ _) m)
              have hPC : inPtr + (64#64 + 16#64 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                  8#64 * (BitVec.ofNat 32 aNat).setWidth 64) =
                  inPtr + BitVec.ofNat 64 (8 * (8 + 2 * P.nNodes + aNat)) := by
                rw [hNn64, bv32_setWidth64_ofNat aNat (by omega), bv64_const_off]
              rw [← hPC] at hLdC; clear hWB
              refine ⟨_, by simpa using hLdC, ?_⟩; sym => fsteps_nogrp; ftactic =>
              obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat)
                (by rw [hLens.2.2.1]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hValI]
              refine hFromF64 _ m _ X ⟨Fv, hSv, fun w m' hwf hfinW _ hm' =>
                hJend (tmps, w) m' ⟨hLens.1, hwf, hUv w m' hm',
                  eval_post_const hV hidx hLens.2.2.1 hop haEq hNd.1 hwf hfinW⟩⟩
          ftactic => -- op != 0
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 1 (PARAM)
              have hop : _ = Slvs2Op.param :=
                eval_node_op_of_eq 1 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd; have haLtV : aNat < P.nVars := hNd.1
              have hLdV := scr_load_v2f (a := aNat) hm
                (by rw [hLens.2.1]; unfold slvs2Align8; omega)
              have hPtrV : scrPtr + (512#64 + 4#64 * (BitVec.ofNat 32 aNat).setWidth 64) =
                  scrPtr + 512#64 + BitVec.ofNat 64 (4 * aNat) := by
                rw [bv32_setWidth64_ofNat aNat (by omega), bv64_v2f_off, BitVec.add_assoc]
              rw [← hPtrV] at hLdV
              refine ⟨_, by simpa using hLdV, ?_⟩; sym => fsteps_nogrp; ftactic =>
              let wXStar := 8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8)
              let wBRad := wXStar + P.nVars
              let wXRad := wBRad + P.mEqs + (if P.resOnly then 0 else P.mEqs * P.mEqs)
              have hw2 : 8 + 2 * P.nNodes + P.nConsts + slvs1Align8 (4 * P.mEqs) / 8 +
                  slvs1Align8 (4 * P.mEqs) / 8 = wXStar := by dsimp only [wXStar]; omega
              have hWB := slvs1_valid_word_bounds hV; dsimp only at hWB
              have hLdX := inBuf_load_u64 (k := wXStar + aNat) (by omega)
                (by fperm hm : (array64 inPtr ws ⋆ _) m)
              rw [← eval_param_xstar_ptr inPtr hPV haLtV] at hLdX
              refine ⟨_, by simpa using hLdX, ?_⟩; sym => fsteps_nogrp; ftactic =>
              have hXStarEq := hXStarF ⟨aNat, haLtV⟩; dsimp only at hXStarEq; rw [hw2] at hXStarEq
              refine wp_join0_jump hJend fun Jend hJend => ?_
              refine wp_join_state0 (α := Unit)
                (Inv := fun _ ml => ml = m ∧
                  ¬((useBoxRadBV != 0#64) = true ∧ v2fWs.getD aNat 0#32 ≠ 0xFFFFFFFF#32))
                ?_ (fun Js hJs => ?_)
              · rintro _ _ m ⟨rfl, hc1F⟩
                refine wp_join0_jump hJend fun Jend hJend => ?_
                refine wp_join_state0 (α := Unit)
                  (Inv := fun _ ml => ml = m ∧
                    ¬(P.boxGdt = true ∧ v2fWs.getD aNat 0#32 = 0xFFFFFFFF#32))
                  ?_ (fun Js1 hJs1 => ?_)
                · rintro _ _ m ⟨rfl, hc2F⟩
                  sym => fsteps_nogrp; ftactic =>
                  obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat)
                    (by rw [hLens.2.2.1]; exact hidx) hm
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hValI]
                  refine hFromF64 _ m _ X ⟨Fv, hSv, fun w m1 hwf hw _ hm1 =>
                    hJend (tmps, w) m1 ⟨hLens.1, hwf, hUv w m1 hm1,
                      eval_post_param_point hPV hv2f hidx hLens.2.2.1 haLtV hop haEq hc1F hc2F
                        hwf (by rw [hXStarEq.1]; exact hw hXStarEq.2)⟩⟩
                · sym =>
                    fsteps_nogrp
                    · ftactic => -- box_gdt != 0 && c == FIXED
                        have hbgT : P.boxGdt = true := Classical.byContradiction fun hb => by
                          have hne0 : boxGdtBV ≠ 0#64 := by assumption
                          dsimp only [boxGdtBV] at hne0; rw [ite_eq_right hb] at hne0
                          exact hne0 rfl
                        have hcFix := v2f_case_fixed hPV hv2f (a := ⟨aNat, haLtV⟩) (by assumption)
                        obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0)
                          (by rw [hLens.1]; decide) hm
                        rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine hFromF64 _ m _ X ⟨F0, hS0, fun w0 m1 hwf0 hw0 _ hm1 => ?_⟩
                        have hm1' := hU0 w0 m1 hm1
                        have hXRadEq := hXRadF hbgT ⟨aNat, haLtV⟩
                        dsimp only at hXRadEq; rw [hw2] at hXRadEq
                        have hLdXR := inBuf_load_u64 (k := wXRad + aNat)
                          (by rw [ite_eq_left hbgT] at hWB; omega)
                          (by fperm hm1' : (array64 inPtr ws ⋆ _) m1)
                        rw [← eval_param_xrad_ptr inPtr hPV haLtV] at hLdXR
                        clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
                        refine ⟨_, by simpa using hLdXR, ?_⟩; sym => fsteps_nogrp; ftactic =>
                        obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                          (by rw [List.length_set, hLens.1]; decide) hm1'
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                        refine hFromRad _ m1 _ X ⟨F1, hS1, fun w1 m2 hwf1 hw1 hm2 => ?_⟩
                        have hm2' := hU1 w1 m2 hm2
                        have hR0 := scr_read_tmp_set0_after1 hLens.1 hwf0 hm2'
                        have hR1 := scr_read_tmp_set_self
                          (by rw [List.length_set, hLens.1]; decide) hwf1 hm2'
                        obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat)
                          (by rw [hLens.2.2.1]; exact hidx) hm2'
                        clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hValI]
                        refine hAdd _ m2 _ X ⟨w0, w1, Fv, hR0, hR1, hSv, fun w m3 hwf hadd hm3 =>
                          hJend ((tmps.set 0 w0).set 1 w1, w) m3
                            ⟨by rw [List.length_set, List.length_set, hLens.1], hwf, hUv w m3 hm3,
                             eval_post_param_fixed hidx hLens.2.2.1 haLtV hop haEq hcFix hwf
                               (by rw [hXStarEq.1]; exact hw0 hXStarEq.2)
                               (by rw [hXRadEq.1]; exact hw1 hXRadEq.2) hadd⟩⟩
                    · tactic => exact hJs1 () m ⟨rfl, fun ⟨_, hcf⟩ => hc hcf⟩
                    · tactic =>
                        refine hJs1 () m ⟨rfl, fun ⟨hb, _⟩ => ?_⟩
                        dsimp only [boxGdtBV] at hc; rw [ite_eq_left hb] at hc
                        exact (by decide : (1#64 : BitVec 64) ≠ 0#64) hc
              · sym =>
                  fsteps_nogrp
                  · ftactic => -- use_box_rad != 0 && c != FIXED
                      have hneF : v2fWs.getD aNat 0#32 ≠ 0xFFFFFFFF#32 := by assumption
                      obtain ⟨cFin, hcFree, hcTag⟩ := v2f_case_free hv2f (a := ⟨aNat, haLtV⟩) hneF
                      have hUbr : (useBoxRadBV != 0#64) = true := bne_iff_ne.mpr (by assumption)
                      obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide) hm
                      rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine hFromF64 _ m _ X ⟨F0, hS0, fun w0 m1 hwf0 hw0 _ hm1 => ?_⟩
                      have hm1' := hU0 w0 m1 hm1
                      have hBRadEq := hBRadF cFin; rw [hw2] at hBRadEq
                      have hLdBR := inBuf_load_u64 (k := wBRad + cFin.val) (by omega)
                        (by fperm hm1' : (array64 inPtr ws ⋆ _) m1)
                      rw [← eval_param_brad_ptr inPtr hPV hcTag] at hLdBR
                      clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
                      refine ⟨_, by simpa using hLdBR, ?_⟩; sym => fsteps_nogrp; ftactic =>
                      obtain ⟨F1, hS1, hU1⟩ := scr_focus_tmp (k := 1)
                        (by rw [List.length_set, hLens.1]; decide) hm1'
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                      refine hFromRad _ m1 _ X ⟨F1, hS1, fun w1 m2 hwf1 hw1 hm2 => ?_⟩
                      have hm2' := hU1 w1 m2 hm2
                      have hR0 := scr_read_tmp_set0_after1 hLens.1 hwf0 hm2'
                      have hR1 := scr_read_tmp_set_self
                        (by rw [List.length_set, hLens.1]; decide) hwf1 hm2'
                      obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat)
                        (by rw [hLens.2.2.1]; exact hidx) hm2'
                      clear hm1' hm2 hS1 hU1; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hValI]
                      refine hAdd _ m2 _ X ⟨w0, w1, Fv, hR0, hR1, hSv, fun w m3 hwf hadd hm3 =>
                        hJend ((tmps.set 0 w0).set 1 w1, w) m3
                          ⟨by rw [List.length_set, List.length_set, hLens.1], hwf, hUv w m3 hm3,
                           eval_post_param_free hPV hidx hLens.2.2.1 haLtV hop haEq hUbr hcFree
                             hwf (by rw [hXStarEq.1]; exact hw0 hXStarEq.2)
                             (by rw [hBRadEq.1]; exact hw1 hBRadEq.2) hadd⟩⟩
                  · tactic => exact hJs () m ⟨rfl, fun ⟨_, hne⟩ => hne hc⟩
                  · tactic => exact hJs () m ⟨rfl, fun ⟨hu, _⟩ => bne_iff_ne.mp hu hc⟩
          ftactic => -- op != 1
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 2 (ADD)
              have hop : _ = Slvs2Op.add :=
                eval_node_op_of_eq 2 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq, hbEq] at hNd
              have hRa := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨aNat, by omega⟩ hNd.1).1
              have hRb := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat) (by rw [hvL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hValI, bv32_setWidth64_ofNat aNat (by omega),
                bv32_setWidth64_ofNat bNat (by omega),
                eval_node_mul16_eq valPtr aNat, eval_node_mul16_eq valPtr bNat]
              refine hAdd _ m _ X ⟨_, _, Fv, hRa, hRb, hSv, fun w m1 hwf hadd hm1 =>
                hJend (tmps, w) m1 ⟨htL, hwf, hUv w m1 hm1, fun hne =>
                  eval_post_binop hidx hvL hop haEq hbEq hNd.1 hNd.2 hwf hne
                    (fun _ hf _ _ u v hu hv => by rw [hf rfl]; exact hadd u v hu hv) (Or.inl rfl)⟩⟩
          ftactic => -- op != 2
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 3 (SUB)
              have hop : _ = Slvs2Op.sub :=
                eval_node_op_of_eq 3 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq, hbEq] at hNd
              have hRa := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨aNat, by omega⟩ hNd.1).1
              have hRb := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat) (by rw [hvL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hValI, bv32_setWidth64_ofNat aNat (by omega),
                bv32_setWidth64_ofNat bNat (by omega),
                eval_node_mul16_eq valPtr aNat, eval_node_mul16_eq valPtr bNat]
              refine hSub _ m _ X ⟨_, _, Fv, hRa, hRb, hSv, fun w m1 hwf hsub hm1 =>
                hJend (tmps, w) m1 ⟨htL, hwf, hUv w m1 hm1, fun hne =>
                  eval_post_binop hidx hvL hop haEq hbEq hNd.1 hNd.2 hwf hne
                    (fun _ _ hf _ u v hu hv => by rw [hf rfl]; exact hsub u v hu hv)
                    (Or.inr (Or.inl rfl))⟩⟩
          ftactic => -- op != 3
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 4 (MUL)
              have hop : _ = Slvs2Op.mul :=
                eval_node_op_of_eq 4 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq, hbEq] at hNd
              have hRa := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨aNat, by omega⟩ hNd.1).1
              have hRb := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨bNat, by omega⟩ hNd.2).1
              obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat) (by rw [hvL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hValI, bv32_setWidth64_ofNat aNat (by omega),
                bv32_setWidth64_ofNat bNat (by omega),
                eval_node_mul16_eq valPtr aNat, eval_node_mul16_eq valPtr bNat]
              refine hMul _ m _ X ⟨_, _, Fv, hRa, hRb, hSv, fun w m1 hwf hmul hm1 =>
                hJend (tmps, w) m1 ⟨htL, hwf, hUv w m1 hm1, fun hne =>
                  eval_post_binop hidx hvL hop haEq hbEq hNd.1 hNd.2 hwf hne
                    (fun _ _ _ hf u v hu hv => by rw [hf rfl]; exact hmul u v hu hv)
                    (Or.inr (Or.inr rfl))⟩⟩
          ftactic => -- op != 4
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 5 (DIV)
              have hop : _ = Slvs2Op.div :=
                eval_node_op_of_eq 5 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq, hbEq] at hNd
              have hRb := scr_read_val hm (j := bNat) (by rw [hLens.2.2.1]; omega)
                (hpre ⟨bNat, by omega⟩ hNd.2).1
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat bNat (by omega), eval_node_mul16_eq valPtr bNat]
              refine hSgn _ m _ X ⟨_, _, hRb, hm, fun sgnRc hsgnCases hsgnP hsgnN => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ tmps valWs m (by decide) (by decide) hLens.1 hLens.2.2.1 hm
                      (fun h0 => absurd h0 (by decide))
                · ftactic =>
                    have hDivBnd := div_bnd_of_sgn hsgnCases (by assumption) hsgnP hsgnN
                    obtain ⟨F0, hS0, hU0⟩ := scr_focus_tmp (k := 0) (by rw [hLens.1]; decide) hm
                    rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hU0
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    rw [eval_node_mul16_eq valPtr bNat]
                    refine hInv _ m _ X ⟨_, F0, hRb, hS0, fun w0 m1 hwf0 _ hinv hm1 => ?_⟩
                    have hm1' := hU0 w0 m1 hm1
                    have hRa1 := scr_read_val hm1' (j := aNat) (by rw [hLens.2.2.1]; omega)
                      (hpre ⟨aNat, by omega⟩ hNd.1).1
                    have hR0 := scr_read_tmp_set_self (by rw [hLens.1]; decide) hwf0 hm1'
                    rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hR0
                    obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat)
                      (by rw [hLens.2.2.1]; exact hidx) hm1'
                    clear hm hm1 hS0 hU0; sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    rw [hValI, bv32_setWidth64_ofNat aNat (by omega),
                      eval_node_mul16_eq valPtr aNat]
                    refine hMul _ m1 _ X ⟨_, _, Fv, hRa1, hR0, hSv, fun w m2 hwf hmul hm2 =>
                      hJend (tmps.set 0 w0, w) m2 ⟨by rw [List.length_set, hLens.1], hwf,
                        hUv w m2 hm2, eval_post_div hidx hLens.2.2.1 hop haEq hbEq hNd.1 hNd.2
                          hwf hDivBnd hinv hmul⟩⟩
          ftactic => -- op != 5
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 6 (NEG)
              have hop : _ = Slvs2Op.neg :=
                eval_node_op_of_eq 6 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd
              have hRa := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨aNat, by omega⟩ hNd.1).1
              obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat) (by rw [hvL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hValI, bv32_setWidth64_ofNat aNat (by omega), eval_node_mul16_eq valPtr aNat]
              refine hNeg _ m _ X ⟨_, Fv, hRa, hSv, fun w m1 hwf hneg hm1 =>
                hJend (tmps, w) m1 ⟨htL, hwf, hUv w m1 hm1,
                  eval_post_neg hidx hvL hop haEq hNd.1 hwf hneg⟩⟩
          ftactic => -- op != 6
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 7 (SQRT)
              have hop : _ = Slvs2Op.sqrt :=
                eval_node_op_of_eq 7 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd
              have hRa := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨aNat, by omega⟩ hNd.1).1
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [bv32_setWidth64_ofNat aNat (by omega), eval_node_mul16_eq valPtr aNat]
              refine hNonneg _ m _ X ⟨_, _, hRa, hm, fun nnRc hnnCases hnnOk => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ tmps valWs m (by decide) (by decide) htL hvL hm
                      (fun h0 => absurd h0 (by decide))
                · ftactic =>
                    have hnn1 : nnRc = 1#64 := hnnCases.resolve_left (by assumption)
                    obtain ⟨_, hLoNN, hAllNN⟩ := hnnOk hnn1
                    obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat)
                      (by rw [hvL]; exact hidx) hm
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    rw [hValI, eval_node_mul16_eq valPtr aNat]
                    refine hSqrt _ m _ X ⟨_, Fv, hRa, hSv, fun w m1 hwf _ hsq hm1 =>
                      hJend (tmps, w) m1 ⟨htL, hwf, hUv w m1 hm1,
                        eval_post_sqrt hidx hvL hop haEq hNd.1 hwf hLoNN hAllNN hsq⟩⟩
          ftactic => -- op != 7
        refine wp_join0_jump hJend fun Jend hJend => ?_
        sym =>
          fsteps_nogrp
          · ftactic => -- op == 8 (SQUARE)
              have hop : _ = Slvs2Op.square :=
                eval_node_op_of_eq 8 hidx hNdEq hOpLt (by decide) (by assumption)
              rw [hop, haEq] at hNd
              have hRa := scr_read_val hm (by rw [hvL]; omega) (hpre ⟨aNat, by omega⟩ hNd.1).1
              obtain ⟨Fv, hSv, hUv⟩ := scr_focus_val (k := idx.toNat) (by rw [hvL]; exact hidx) hm
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hValI, bv32_setWidth64_ofNat aNat (by omega), eval_node_mul16_eq valPtr aNat]
              refine hSqr _ m _ X ⟨_, Fv, hRa, hSv, fun w m1 hwf hsqr hm1 =>
                hJend (tmps, w) m1 ⟨htL, hwf, hUv w m1 hm1,
                  eval_post_square hidx hvL hop haEq hNd.1 hwf hsqr⟩⟩
          · ftactic => -- else: trig ops 9..12 via slvs2_eval_trig_node
              have hTrigC := eval_node_op_trig_cases hOpLt (by assumption) (by assumption)
                (by assumption) (by assumption) (by assumption) (by assumption)
                (by assumption) (by assumption) (by assumption)
              have haLtI := eval_node_trig_a_lt hidx (hPV.hnodes ⟨idx.toNat, hidx⟩) hNdEq hOpLt
                haEq hTrigC
              obtain ⟨Ft, hSt, hUt⟩ := scr_focus_val_two_tmps haLtI
                (by rw [hLens.2.2.1]; exact hidx) hm
              have hOp64 := bv32_setWidth64_ofNat (slvs1GetU32 ws 8 (4 * idx.toNat)) (by omega)
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              rw [hValI, bv32_setWidth64_ofNat aNat (by omega),
                eval_node_mul16_eq valPtr aNat, hOp64]
              refine hTrig _ m _ X ⟨_, _, tmps, Ft, (hpre ⟨aNat, by omega⟩ haLtI).1, hLens.1,
                by rcases hTrigC with h | h | h | h <;> rw [h] <;> simp, hSt,
                fun rc w tmps' m1 _ htL' hm1 hOk => ?_⟩
              have hm1' := hUt w tmps' m1 hm1
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ _ tmps' (valWs.set idx.toNat w) m1 (by decide) (by decide) htL'
                      (by rw [List.length_set, hLens.2.2.1]) hm1' (fun h0 => absurd h0 (by decide))
                · tactic =>
                    obtain ⟨hwf, h9, h10, h11, h12⟩ := hOk hc
                    exact hJend (tmps', w) m1 ⟨htL', hwf, hm1',
                      eval_post_trig hidx hLens.2.2.1 hNdEq rfl hTrigC haEq haLtI hwf
                        (fun h => h9 (by rw [h])) (fun h => h10 (by rw [h]))
                        (fun h => h11 (by rw [h])) (fun h => h12 (by rw [h]))⟩

/-! ## 3. `slvs2_eval_dag_wp` (fn 23) -/

public theorem slvs2_eval_dag_wp (Γ : Env)
    (hNode : Γ.Has "slvs2_eval_node" slvs2EvalNodeSpec) :
    ∀ xs m Q X, slvs2EvalDagSpec xs m Q X → Func.wp Γ slvs2_eval_dag.body xs m Q X := by
  dsimp [slvs2_eval_dag]
  rintro ⟨inPtr, scrPtr, useBoxRadBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hLens, hv2f, hQ⟩
  unfold Func.wp slvs2_eval_dag_body
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnn := (validInput_valid hV).hnNodes; unfold slvs2MaxNodes at hnn
  have hNnEq : slvs1GetU32 ws 0 5 = P.nNodes := hE.2.2.2.2.2.1.symm
  have hWsLen8 : 8 ≤ ws.length := by dsimp only at hWB; omega
  clear hE hWB
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNn
      have hldNn : ldNn = BitVec.ofNat 32 P.nNodes :=
        (u32_hi_eq_at (w0 := 0) (j := 5) rfl rfl (by omega)).trans (by rw [hNnEq])
      rw [hldNn]; clear ldNn hldNn hNnEq
      floop_inv
        (inv := fun (i, ()) ml =>
          ∃ (tmps' valWs' : List Fb64Word),
            i.toNat ≤ P.nNodes ∧
            tmps'.length = slvs2TmpBalls ∧
            valWs'.length = P.nNodes ∧
            (array64 inPtr ws ⋆
              Slvs2ScrMem scrPtr P tmps' v2fWs valWs' resWs dWs jWs ⋆ R) ml ∧
            Slvs2ValPrefixOk P (useBoxRadBV != 0#64) valWs' i.toNat)
        (μ := fun (i, ()) => P.nNodes - i.toNat)
      · fjump
        exact ⟨tmps, valWs, Nat.zero_le _, hLens.1, hLens.2.2.1, hm,
          fun k hk => by change k.val < 0 at hk; omega⟩
      · rename_i ih tmps' valWs' hiLe htL' hvL' hm' hpre'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < P.nNodes := by
                have hlt : i.toNat < P.nNodes % 2 ^ 32 % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
              have hLens' : Slvs2ScrLens P tmps' v2fWs valWs' resWs dWs jWs :=
                ⟨htL', hLens.2.1, hvL', hLens.2.2.2.1, hLens.2.2.2.2⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hNode _ _ _ X ⟨ws, P, tmps', valWs', resWs, dWs, jWs, v2fWs, R,
                hm', hV, hLens', hv2f, hiLt, hpre',
                fun rc tmps'' valWs'' m'' hNe1 hNe2 htL'' hvL'' hm'' hOk => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ rc tmps'' valWs'' m'' hNe1 hNe2 htL'' hvL'' hm''
                      (fun h0 => absurd h0 hc)
                · tactic =>
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hi1]; omega
                · tactic =>
                    have hrc0 : rc = 0#64 := hc
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    exact ⟨tmps'', valWs'', by rw [hi1]; omega, htL'', hvL'', hm'',
                      by rw [hi1]; exact hOk hrc0⟩
          · tactic =>
              have hiEq : i.toNat = P.nNodes := by
                have hnot : ¬(i.toNat < P.nNodes % 2 ^ 32 % 2 ^ 64) := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
              rw [hiEq] at hpre'
              exact hQ 0#64 tmps' valWs' _ (by decide) (by decide) htL' hvL' hm'
                (fun _ => ⟨hpre', slvs2ValPrefixOk_full_to_dagValIvOk hpre'⟩)

#assert_std3 slvs2_eval_trig_node_wp
#assert_std3 slvs2_eval_node_wp
#assert_std3 slvs2_eval_dag_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2EvalWp
