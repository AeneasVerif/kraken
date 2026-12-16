/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2KrawczykMath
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
# `NumOpt.Slvs.Proofs.Slvs2CheckKrawWp`: FrameCalc V2.8 WPs for Krawczyk & Neumann Loops

Verifies the `4` Neumann contraction and centered Krawczyk verification functions in
`slvs1_krawczyk_checker.h` (`slvs2_krawczyk_row_w`, `slvs2_krawczyk_rj`,
`slvs2_krawczyk_row_check`, `slvs2_krawczyk_verify`) with 100% FrameCalc V2.8
(`fsteps`, `fsteps_nogrp`, `floop_inv`, `fperm`, `wp_join_state_pure`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2KrawWp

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

/-! ## 1. Private Join, Prefix-Sum, Pointer, Scratch-Memory & Ball Helpers -/

private theorem wp_join1_pure' {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem wp_join0_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m m' : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hentry : ∀ J : Cont [], J () m' → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ J : Cont [], wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m') :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := Unit) (Inv := fun _ ml => ml = m')
    (fun J _ _ hml => hml ▸ hbody J) (fun J hJ => hentry J (hJ () m' rfl))

private theorem wp_join0_state' {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {α : Type _} {Inv : α → Mem 64 → Prop}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hentry : ∀ J : Cont [], (∀ st m', Inv st m' → J () m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ J : Cont [], ∀ st m', Inv st m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m') :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := α) (Inv := Inv) hbody hentry

private def f64MaxNonneg (a b : BitVec 64) : BitVec 64 :=
  let na := if (a &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else a
  let nb := if (b &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else b
  if nb ≤ na then na else nb

private theorem f64MaxNonneg_sound {a b : BitVec 64}
    (haF : f64BitsIsFinite a = true) (haS : a >>> 63 = 0#64)
    (hbF : f64BitsIsFinite b = true) (hbS : b >>> 63 = 0#64) :
    let res := f64MaxNonneg a b
    f64BitsIsFinite res = true ∧ res >>> 63 = 0#64 ∧
    f64BitsToRat a ≤ f64BitsToRat res ∧ f64BitsToRat b ≤ f64BitsToRat res ∧
    (f64BitsToRat res = f64BitsToRat a ∨ f64BitsToRat res = f64BitsToRat b) :=
  slvs1_f64_max_nonneg_sound haF haS hbF hbS

private theorem wp_max_nonneg_wr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {outPtr cur val off : BitVec 64} {m : Mem 64} {cont : Tup Val [] → Expr Val Cont rs}
    (hSt : storeOk m i64 (outPtr + off))
    (hCont : wp Γ Q X (cont ()) (storeMem m i64 (outPtr + off) (f64MaxNonneg cur val))) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p7 =>
      .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p8 =>
        .group (sig := [[i64]]) (fun _ => Blocks.cons (fun p9 =>
          .group (sig := [[]]) (fun _ => Blocks.cons cont Blocks.nil) (fun Js =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (Arg.var outPtr, Arg.imm off, PUnit.unit) } fun p =>
            .let_ { sig := [i64, i64], code := .mul i64,
                    args := (Arg.imm 0, Arg.imm 8, PUnit.unit) } fun p10 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (Arg.var p.fst, Arg.var p10.fst, PUnit.unit) } fun p =>
            .store (Arg.var p9.fst) (Arg.var p.fst) (.jump Js.fst PUnit.unit))) Blocks.nil)
          (fun Js =>
            .let_ { sig := [i64, i64], code := .cmp .uge i64 .bool (by decide),
                    args := (Arg.var p7.fst, Arg.var p8.fst, PUnit.unit) } fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst (Arg.var p7.fst, PUnit.unit))
              (.jump Js.fst (Arg.var p8.fst, PUnit.unit)))) Blocks.nil)
        (fun Js =>
          .let_ { sig := [i64, i64], code := .and i64,
                  args := (Arg.var val, Arg.imm 9223372036854775807, PUnit.unit) } fun p8 =>
          .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                  args := (Arg.var p8.fst, Arg.imm 0, PUnit.unit) } fun p9 =>
          .jnz (Arg.var p9.fst) (.jump Js.fst (Arg.imm 0, PUnit.unit))
            (.jump Js.fst (Arg.var val, PUnit.unit)))) Blocks.nil)
      (fun Js =>
        .let_ { sig := [i64, i64], code := .and i64,
                args := (Arg.var cur, Arg.imm 9223372036854775807, PUnit.unit) } fun p =>
        .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, PUnit.unit))
          (.jump Js.fst (Arg.var cur, PUnit.unit)))) m := by
  let na : BitVec 64 := if (cur &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else cur
  let nb : BitVec 64 := if (val &&& 0x7FFFFFFFFFFFFFFF#64) = 0#64 then 0#64 else val
  let res : BitVec 64 := f64MaxNonneg cur val
  refine wp_join1_pure' na (fun J1 hJ1 => ?_) (fun _ => ?_)
  · sym =>
      fsteps
      · tactic => rw [show (0 : BitVec 64) = na from (ite_eq_left (by assumption)).symm]; exact hJ1
      · tactic => rw [show cur = na from (ite_eq_right (by assumption)).symm]; exact hJ1
  refine wp_join1_pure' nb (fun J2 hJ2 => ?_) (fun _ => ?_)
  · sym =>
      fsteps
      · tactic => rw [show (0 : BitVec 64) = nb from (ite_eq_left (by assumption)).symm]; exact hJ2
      · tactic => rw [show val = nb from (ite_eq_right (by assumption)).symm]; exact hJ2
  refine wp_join1_pure' res (fun J3 hJ3 => ?_) (fun _ => ?_)
  · sym =>
      fsteps
      · tactic =>
          rw [show na = res from (ite_eq_left (BitVec.le_def.mpr (by assumption))).symm]; exact hJ3
      · tactic =>
          rw [show nb = res from (ite_eq_right (show ¬(nb ≤ na) by
            rw [BitVec.le_def]; exact by assumption)).symm]
          exact hJ3
  refine wp_join0_mem (m' := storeMem m i64 (outPtr + off) res)
    (fun J4 hJ4 => ?_) (fun _ => hCont)
  sym => fsteps_nogrp; ftactic => exact ⟨by simpa using hSt, by simpa using hJ4⟩

private abbrev indW : Fb64Word := slvs2Fb64IndetWord
private abbrev indR : BitVec 32 := fb64IndetRad
private abbrev nTmp : Nat := slvs2TmpBalls

private def zeroW : Fb64Word := ⟨0#64, 0#32, 0#32⟩

private theorem zeroW_wf : zeroW.Wf :=
  Or.inr ⟨by decide, by decide, by decide⟩

private theorem zeroW_encloses_zero : zeroW.Encloses (0 : CReal) := by
  refine Or.inr ?_
  have hz : dyadicVal (0 - Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
  have hz' : dyadicVal (0 + Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
  change CReal.ofRat (dyadicVal (0 - Int.ofNat 0) 0) ≤ 0 ∧
    0 ≤ CReal.ofRat (dyadicVal (0 + Int.ofNat 0) 0)
  rw [hz, hz', CReal.ofRat_zero]
  exact ⟨CReal.le_refl _, CReal.le_refl _⟩

private noncomputable def prefixSumC {n : Nat} (f : Fin n → CReal) (k : Nat) : CReal :=
  ((List.finRange n).take k).foldl (fun acc i => acc + f i) 0

private def prefixSumRat {n : Nat} (f : Fin n → Rat) (k : Nat) : Rat :=
  ((List.finRange n).take k).foldl (fun acc i => acc + f i) 0

private theorem prefixSumC_zero {n : Nat} (f : Fin n → CReal) : prefixSumC f 0 = 0 := rfl

private theorem prefixSumC_full {n : Nat} (f : Fin n → CReal) :
    prefixSumC f n = finSumC f := by
  unfold prefixSumC finSumC; rw [List.take_of_length_le (by simp)]

private theorem prefixSumC_succ {n : Nat} (f : Fin n → CReal) {k : Nat} (hk : k < n) :
    prefixSumC f (k + 1) = prefixSumC f k + f ⟨k, hk⟩ := by
  unfold prefixSumC
  have hlen : k < (List.finRange n).length := by simp [hk]
  rw [List.take_succ_eq_append_getElem hlen, List.foldl_append]
  simp only [List.getElem_finRange, List.foldl_cons, List.foldl_nil]; rfl

private theorem prefixSumRat_zero {n : Nat} (f : Fin n → Rat) : prefixSumRat f 0 = 0 := rfl

private theorem prefixSumRat_full {n : Nat} (f : Fin n → Rat) :
    prefixSumRat f n = finSumRat f := by
  unfold prefixSumRat finSumRat; rw [List.take_of_length_le (by simp)]

private theorem prefixSumRat_succ {n : Nat} (f : Fin n → Rat) {k : Nat} (hk : k < n) :
    prefixSumRat f (k + 1) = prefixSumRat f k + f ⟨k, hk⟩ := by
  unfold prefixSumRat
  have hlen : k < (List.finRange n).length := by simp [hk]
  rw [List.take_succ_eq_append_getElem hlen, List.foldl_append]
  simp only [List.getElem_finRange, List.foldl_cons, List.foldl_nil]; rfl

private theorem prefixSumRat_congr {n : Nat} {f g : Fin n → Rat} {k : Nat}
    (hk : k ≤ n) (hfg : ∀ c : Fin n, c.val < k → f c = g c) :
    prefixSumRat f k = prefixSumRat g k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [prefixSumRat_succ f (by omega), prefixSumRat_succ g (by omega),
      ih (by omega) (fun c hc => hfg c (by omega)), hfg ⟨j, by omega⟩ (Nat.lt_succ_self j)]

private theorem prefixSumRat_mono {n : Nat} {f g : Fin n → Rat} {k : Nat}
    (hk : k ≤ n) (hfg : ∀ c : Fin n, c.val < k → f c ≤ g c) :
    prefixSumRat f k ≤ prefixSumRat g k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ j ih =>
    rw [prefixSumRat_succ f (by omega), prefixSumRat_succ g (by omega)]
    have h1 := ih (by omega) (fun c hc => hfg c (by omega))
    have h2 := hfg ⟨j, by omega⟩ (Nat.lt_succ_self j)
    grind

private theorem finSumRat_mono {n : Nat} {f g : Fin n → Rat}
    (hfg : ∀ c : Fin n, f c ≤ g c) : finSumRat f ≤ finSumRat g := by
  rw [← prefixSumRat_full f, ← prefixSumRat_full g]
  exact prefixSumRat_mono (Nat.le_refl n) (fun c _ => hfg c)

private theorem fb64_indet_of_encloses_all {w : Fb64Word}
    (hall : ∀ z : CReal, w.Encloses z) : w.rad_m = indR := by
  by_cases hind : w.rad_m = indR
  · exact hind
  · exfalso
    let hi : Rat := dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt
    have h := (hall (CReal.ofRat (hi + 1))).resolve_left hind
    have hle : hi + 1 ≤ hi := (CReal.ofRat_le_iff _ _).mp h.2
    grind

private theorem fb64_add_indet_left {wa wb w : Fb64Word}
    (ha : wa.rad_m = indR)
    (hadd : ∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x + y)) :
    w.rad_m = indR := by
  apply fb64_indet_of_encloses_all; intro z
  let y0 : CReal := CReal.ofRat (dyadicVal (wb.mid_m.toInt - Int.ofNat wb.rad_m.toNat) wb.exp.toInt)
  have h := hadd (z - y0) y0 (Or.inl ha) (fb64_encloses_endpoints wb).1
  rwa [show z - y0 + y0 = z by grind] at h

private theorem fb64_add_indet_right {wa wb w : Fb64Word}
    (hb : wb.rad_m = indR)
    (hadd : ∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x + y)) :
    w.rad_m = indR := by
  apply fb64_indet_of_encloses_all; intro z
  let x0 : CReal := CReal.ofRat (dyadicVal (wa.mid_m.toInt - Int.ofNat wa.rad_m.toNat) wa.exp.toInt)
  have h := hadd x0 (z - x0) (fb64_encloses_endpoints wa).1 (Or.inl hb)
  rwa [show x0 + (z - x0) = z by grind] at h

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

private theorem bv64_rmat_off (nn nc al8 nv me : Nat) (row k : BitVec 64) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 nv +
      8#64 * BitVec.ofNat 64 me + 8#64 * (row * BitVec.ofNat 64 me + k) =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me +
        (row.toNat * me + k.toNat))) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_brad_off (nn nc al8 nv : Nat) (idx : BitVec 64) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 nv + 8#64 * idx =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + idx.toNat)) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_res_ptr_eq (p : BitVec 64) (a b n : Nat) (r : BitVec 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 n * 16#64 + r * 16#64 =
      p + BitVec.ofNat 64 (a + b + 16 * n) + BitVec.ofNat 64 (16 * r.toNat) := by
  rw [BitVec.add_assoc p (BitVec.ofNat 64 a) (BitVec.ofNat 64 b),
    BitVec.add_assoc p (BitVec.ofNat 64 a + BitVec.ofNat 64 b) (BitVec.ofNat 64 n * 16#64)]
  congr 1
  · congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  · apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_jmat_ptr_eq (p : BitVec 64) (nv me nn : Nat) (k col : BitVec 64) :
    p + 512#64 + BitVec.ofNat 64 (slvs1Align8 (4 * nv)) +
      2#64 * BitVec.ofNat 64 nn * 16#64 + BitVec.ofNat 64 me * 16#64 +
      (k * BitVec.ofNat 64 me + col) * 16#64 =
      p + BitVec.ofNat 64 (slvs2OffJ nv me nn) +
        BitVec.ofNat 64 (16 * (k.toNat * me + col.toNat)) := by
  unfold slvs2OffJ slvs2OffD slvs2OffRes slvs2OffVal slvs2TmpBytes slvs2Align8 slvs1Align8
  rw [BitVec.add_assoc p 512#64 _,
    BitVec.add_assoc p (512#64 + _) _,
    BitVec.add_assoc p (512#64 + _ + _) _]
  congr 1
  · congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  · apply BitVec.eq_of_toNat_eq; c0_grind

private theorem getB_set_ne {ws : List Fb64Word} {i j : Nat} {w : Fb64Word}
    (hne : j ≠ i) :
    (ws.set i w).getD j indW = ws.getD j indW := by
  unfold List.getD; rw [List.getElem?_set_ne (Ne.symm hne)]

private theorem getB_set_eq {ws : List Fb64Word} {i : Nat} {w : Fb64Word}
    (hi : i < ws.length) :
    (ws.set i w).getD i slvs2Fb64IndetWord = w := by
  unfold List.getD; rw [List.getElem?_set_self hi]; rfl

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
  rw [← hfl.2.1, ← hfl.2.2, Nat.mul_assoc 8 P.mEqs P.mEqs] at hlen; dsimp only
  rcases Bool.eq_false_or_eq_true P.resOnly with hro | hro <;>
    rcases Bool.eq_false_or_eq_true P.boxGdt with hbg | hbg <;> by_cases hng0 : 0 < P.nGuards <;>
    simp only [hro, hbg, hng0, Bool.false_eq_true, and_self, and_false, false_and,
      ↓reduceIte] at hlen ⊢ <;> omega

private abbrev scrTail (scrPtr : BitVec 64) (P : Slvs2Problem) (dWs jWs : List Fb64Word) :
    Mem 64 → Prop :=
  if P.resOnly then emp
  else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs

private theorem scr_read_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < tmps.length) (hwf : (tmps.getD j indW).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * j)) (tmps.getD j indW) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt scrPtr tmps ⋆
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs
      ⋆ Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
      Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
      scrTail scrPtr P dWs jWs ⋆ R)) m := by dsimp only [scrTail]; fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_read_res {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < resWs.length) (hwf : (resWs.getD j indW).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes) + BitVec.ofNat 64 (16 * j))
      (resWs.getD j indW) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
      Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
      scrTail scrPtr P dWs jWs ⋆ R)) m := by dsimp only [scrTail]; fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

private theorem scr_read_j {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat} (hroF : P.resOnly = false)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < jWs.length) (hwf : (jWs.getD j indW).Wf) :
    Fb64Reads m
      (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes) + BitVec.ofNat 64 (16 * j))
      (jWs.getD j indW) := by
  unfold Slvs2ScrMem at hm; simp only [hroF, Bool.false_eq_true, ↓reduceIte] at hm
  have hm' : (Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
       R)) m := by
    fperm hm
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
  let rest : Mem 64 → Prop := array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
    scrTail scrPtr P dWs jWs ⋆ R
  have hm1 : (Slvs2Fb64ArrayAt scrPtr tmps ⋆ rest) m := by dsimp only [rest, scrTail]; fperm hm
  refine ⟨(Slvs2Fb64ArrayAt scrPtr (tmps.take k) ⋆
      Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    slvs2Fb64ArrayAt_focus_slot hk hm1, fun w' m' hm' => ?_⟩
  have hm3 : (Slvs2Fb64ArrayAt scrPtr (tmps.set k w') ⋆ rest) m' :=
    slvs2Fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest, scrTail] at hm3; fperm hm3

private theorem scr_store_tmp_zero {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    let p := scrPtr + BitVec.ofNat 64 (16 * k)
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i32 (p + 8#64) 0#32
    let m3 := storeMem m2 i32 (p + 12#64) 0#32
    storeOk m i64 p ∧ storeOk m1 i32 (p + 8#64) ∧ storeOk m2 i32 (p + 12#64) ∧
    (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps.set k zeroW) v2fWs
      valWs resWs dWs jWs ⋆ R) m3 := by
  obtain ⟨F, hS, hU⟩ := scr_focus_tmp hk hm
  obtain ⟨h0, h1, h2, hm3⟩ := fb64Slot_store zeroW hS
  exact ⟨h0, h1, h2, hU zeroW _ hm3⟩

/-! ### Compact Scratch-Slot Call Combinators (`tmp[0..9]`) -/

private theorem wp_scr_from_f64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {inPtr scrPtr pDst bits : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} {cont : Tup Val [] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (htL : tmps.length = nTmp)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hk : k < nTmp := by decide)
    (hp : pDst = scrPtr + BitVec.ofNat 64 (16 * k) := by rfl)
    (hcont : ∀ (w : Fb64Word) (m' : Mem 64),
      (tmps.set k w).length = nTmp → w.Wf →
      (f64BitsIsFinite bits = true → w.Encloses (CReal.ofRat (f64BitsToRat bits))) →
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps.set k w) v2fWs
        valWs resWs dWs jWs ⋆ R) m' → wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) "brep_fb64_from_f64_bits"
      (Arg.var pDst, Arg.var bits, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hp]
  obtain ⟨F, hS, hU⟩ := scr_focus_tmp (k := k) (by omega) hm
  exact hFn _ m _ X ⟨F, hS, fun w m' hwf hF _ hm' =>
    hcont w m' (by rw [List.length_set, htL]) hwf hF (hU w m' hm')⟩

private abbrev fb64BinSpec (op : CReal → CReal → CReal) : Spec [i64, i64, i64] [] :=
  fun (resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (wa wb : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ Fb64Reads m bPtr wb ∧ (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (op x y)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

private theorem wp_scr_binop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {name : Sym} {op : CReal → CReal → CReal}
    {inPtr scrPtr pDst pA pB : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {d a b : Nat} {wa wb : Fb64Word}
    {cont : Tup Val [] → Expr Val Cont rs}
    (hFn : Γ.Has name (fb64BinSpec op)) (htL : tmps.length = nTmp)
    (hGa : tmps.getD a indW = wa) (hGb : tmps.getD b indW = wb)
    (hwa : wa.Wf) (hwb : wb.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hd : d < nTmp := by decide) (ha : a < nTmp := by decide)
    (hb : b < nTmp := by decide)
    (hpD : pDst = scrPtr + BitVec.ofNat 64 (16 * d) := by rfl)
    (hpA : pA = scrPtr + BitVec.ofNat 64 (16 * a) := by rfl)
    (hpB : pB = scrPtr + BitVec.ofNat 64 (16 * b) := by rfl)
    (hcont : ∀ (w : Fb64Word) (m' : Mem 64),
      (tmps.set d w).length = nTmp → w.Wf →
      (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (op x y)) →
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps.set d w) v2fWs
        valWs resWs dWs jWs ⋆ R) m' → wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) name
      (Arg.var pDst, Arg.var pA, Arg.var pB, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hpD, hpA, hpB]
  have hRa := scr_read_tmp hm (j := a) (by omega) (by rw [hGa]; exact hwa)
  have hRb := scr_read_tmp hm (j := b) (by omega) (by rw [hGb]; exact hwb)
  rw [hGa] at hRa; rw [hGb] at hRb
  obtain ⟨F, hS, hU⟩ := scr_focus_tmp (k := d) (by omega) hm
  exact hFn _ m _ X ⟨_, _, F, hRa, hRb, hS, fun w m' hwf hop hm' =>
    hcont w m' (by rw [List.length_set, htL]) hwf hop (hU w m' hm')⟩

private theorem wp_scr_neg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {inPtr scrPtr pDst pA : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {d a : Nat} {cont : Tup Val [] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_fb64_neg" brepFb64NegSpec) (htL : tmps.length = nTmp)
    (hwa : (tmps.getD a indW).Wf)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hd : d < nTmp := by decide) (ha : a < nTmp := by decide)
    (hpD : pDst = scrPtr + BitVec.ofNat 64 (16 * d) := by rfl)
    (hpA : pA = scrPtr + BitVec.ofNat 64 (16 * a) := by rfl)
    (hcont : ∀ (w : Fb64Word) (m' : Mem 64),
      (tmps.set d w).length = nTmp → w.Wf →
      (∀ x : CReal, (tmps.getD a indW).Encloses x → w.Encloses (-x)) →
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps.set d w) v2fWs
        valWs resWs dWs jWs ⋆ R) m' → wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) "brep_fb64_neg"
      (Arg.var pDst, Arg.var pA, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hpD, hpA]
  have hRa := scr_read_tmp hm (j := a) (by omega) hwa
  obtain ⟨F, hS, hU⟩ := scr_focus_tmp (k := d) (by omega) hm
  exact hFn _ m _ X ⟨_, F, hRa, hS, fun w m' hwf hneg hm' =>
    hcont w m' (by rw [List.length_set, htL]) hwf hneg (hU w m' hm')⟩

private theorem wp_scr_abs_hi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {inPtr scrPtr pDst pA : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {d a : Nat} {cont : Tup Val [] → Expr Val Cont rs}
    (hFn : Γ.Has "slvs_ball_abs_hi" slvs2BallAbsHiSpec) (htL : tmps.length = nTmp)
    (hwa : (tmps.getD a indW).Wf)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hd : d < nTmp := by decide) (ha : a < nTmp := by decide)
    (hpD : pDst = scrPtr + BitVec.ofNat 64 (16 * d) := by rfl)
    (hpA : pA = scrPtr + BitVec.ofNat 64 (16 * a) := by rfl)
    (hcont : ∀ (w : Fb64Word) (m' : Mem 64),
      let wa := tmps.getD a indW
      (tmps.set d w).length = nTmp → w.Wf →
      (wa.rad_m = indR → w.rad_m = indR) →
      (wa.rad_m ≠ indR →
        let U := dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat)) wa.exp.toInt
        0 ≤ U ∧ (fb64ToKrawIv wa).absMax ≤ U ∧
        (∀ x : CReal, wa.Encloses x → CReal.ofRat (-U) ≤ x ∧ x ≤ CReal.ofRat U) ∧
        w.Encloses (CReal.ofRat U)) →
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps.set d w) v2fWs
        valWs resWs dWs jWs ⋆ R) m' → wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) "slvs_ball_abs_hi"
      (Arg.var pDst, Arg.var pA, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hpD, hpA]
  have hRa := scr_read_tmp hm (j := a) (by omega) hwa
  obtain ⟨F, hS, hU⟩ := scr_focus_tmp (k := d) (by omega) hm
  exact hFn _ m _ X ⟨_, F, hRa, hS, fun w m' hwf hI hF hm' =>
    hcont w m' (by rw [List.length_set, htL]) hwf hI hF (hU w m' hm')⟩

private theorem wp_scr_nonneg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {inPtr scrPtr pA : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {a : Nat} {wa : Fb64Word}
    {cont : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec) (htL : tmps.length = nTmp)
    (hGa : tmps.getD a indW = wa) (hwa : wa.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (ha : a < nTmp := by decide)
    (hpA : pA = scrPtr + BitVec.ofNat 64 (16 * a) := by rfl)
    (hcont : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ x : CReal, wa.Encloses x → (0 : CReal) ≤ x) →
      wp Γ Q X (cont (rc, ())) m) :
    wp Γ Q X (.call (as := [i64]) "slvs_ball_nonneg" (Arg.var pA, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hpA]
  have hRa := scr_read_tmp hm (j := a) (by omega) (by rw [hGa]; exact hwa)
  rw [hGa] at hRa
  exact hFn _ m _ X ⟨_, _, hRa, hm, fun rc hC hOk => hcont rc hC (fun h1 => (hOk h1).2.2)⟩

private theorem outWs_set43 {outWs : List (BitVec 64)} (hl : outWs.length = 6) (r k : BitVec 64) :
    let w1 := outWs.set 4 r
    let w2 := w1.set 3 k
    w1.getD 0 0#64 = outWs.getD 0 0#64 ∧ w1.getD 1 0#64 = outWs.getD 1 0#64 ∧
    w1.getD 2 0#64 = outWs.getD 2 0#64 ∧ w1.getD 5 0#64 = outWs.getD 5 0#64 ∧
    w2.getD 0 0#64 = outWs.getD 0 0#64 ∧ w2.getD 1 0#64 = outWs.getD 1 0#64 ∧
    w2.getD 2 0#64 = outWs.getD 2 0#64 ∧ w2.getD 5 0#64 = outWs.getD 5 0#64 ∧
    w2.getD 3 0#64 = k ∧ w2.getD 4 0#64 = r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [List.getD, hl]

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

private theorem f64_one_bits :
    f64BitsIsFinite 0x3FF0000000000000#64 = true ∧
    f64BitsToRat 0x3FF0000000000000#64 = 1 := by
  have h := slvs_pack_normal_f64_rat (bexp := 1023) (sig := 2 ^ 52)
    (by decide) (by decide) (by decide) (by decide)
  have heq : BitVec.ofNat 64 (1023 * 2 ^ 52 + (2 ^ 52 - 2 ^ 52)) = 0x3FF0000000000000#64 := by
    decide
  rw [heq] at h
  refine ⟨h.1, ?_⟩
  rw [h.2.2, dyadicVal_eq_zpow]
  have h2 : ((Int.ofNat (2 ^ 52) : Int) : Rat) = (2 : Rat) ^ (52 : Int) := by
    rw [Int.ofNat_eq_natCast, Rat.intCast_natCast, Rat.natCast_pow, ← Rat.zpow_natCast]; rfl
  rw [h2, ← Rat.zpow_add (by decide)]
  have hz : (52 : Int) + (Int.ofNat 1023 - 1075) = 0 := by decide
  rw [hz]; rfl

private theorem kmax_bits_pos {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) (hroF : P.resOnly = false) :
    f64BitsIsFinite (ws.getD 5 0#64) = true ∧ (ws.getD 5 0#64) >>> 63 = 0#64 := by
  have hE := validInput_extract hV
  have hh := hE.1
  unfold slvs2CheckHeader at hh
  by_cases h8 : ws.length < 8
  · rw [ite_eq_left h8] at hh; cases hh
  · rw [ite_eq_right h8] at hh
    simp only [Bool.and_eq_true] at hh
    have hpos := hh.1.2
    have hfl : (slvs2GetU32 ws 0 2 % 2 == 1) = false := by
      change (slvs1GetU32 ws 0 2 % 2 == 1) = false
      rw [← hE.2.2.1, ← (validInput_valid hV).hflags.2.1, hroF]
    rw [hfl, ite_eq_right (by decide)] at hpos
    unfold slvs2F64IsPos at hpos
    simp only [Bool.and_eq_true] at hpos
    exact ⟨hpos.1.1, eq_of_beq hpos.1.2⟩

private theorem boxRad_bits_pos {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) (hroF : P.resOnly = false) :
    let wBRad := 8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8) + P.nVars
    ∀ c : Fin P.mEqs,
      f64BitsIsFinite (ws.getD (wBRad + c.val) 0#64) = true ∧
      (ws.getD (wBRad + c.val) 0#64) >>> 63 = 0#64 := by
  intro wBRad c
  have hE := validInput_extract hV
  have hpay := hE.2.1
  unfold slvs2CheckPayload slvs2CheckPayloadBaseVecs at hpay
  simp only [Bool.and_eq_true] at hpay
  have hfl : (P.flags % 2 == 1) = false := by rw [← (validInput_valid hV).hflags.2.1, hroF]
  have hc := slvs1_allFin_sound _ hpay.1.2.1.2 c
  rw [hfl, ite_eq_right (by decide)] at hc
  have hw : 8 + 2 * P.nNodes + P.nConsts + slvs2Align8 (4 * P.mEqs) / 8 +
      slvs2Align8 (4 * P.mEqs) / 8 + P.nVars = wBRad := by
    dsimp only [wBRad]; change _ = 8 + 2 * P.nNodes + P.nConsts +
      2 * (slvs2Align8 (4 * P.mEqs) / 8) + P.nVars; omega
  rw [hw] at hc
  unfold slvs2F64IsPos at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.1.1, eq_of_beq hc.1.2⟩

private def fb64AbsHiRat (w : Fb64Word) : Rat :=
  dyadicVal (Int.ofNat (w.mid_m.toInt.natAbs + w.rad_m.toNat)) w.exp.toInt

private abbrev mkTmpAddr {rs : List Ty} (scrPtr k : BitVec 64)
    (f : BitVec 64 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := .mul i64, args := (Arg.imm k, Arg.imm 16, PUnit.unit) }
    fun a =>
  .let_ { sig := [i64, i64], code := .add i64,
          args := (Arg.var scrPtr, Arg.var a.fst, PUnit.unit) } fun b => f b.fst

private theorem wp_kraw_box_check {Γ : Env} {Q : Post [i64]} {X : XPost}
    {inPtr scrPtr radBits : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w0 w4 : Fb64Word} {rRat : Rat}
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec)
    (htL : tmps.length = nTmp)
    (hT0 : tmps.getD 0 indW = w0) (hT4 : tmps.getD 4 indW = w4)
    (hw0Wf : w0.Wf) (hw4Wf : w4.Wf)
    (hrFin : f64BitsIsFinite radBits = true) (hrEq : rRat = f64BitsToRat radBits)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hErr : ∀ (ts : List Fb64Word) (m' : Mem 64), ts.length = nTmp →
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P ts v2fWs valWs resWs dWs jWs ⋆ R) m' →
      Q (6#64, ()) m')
    (hOk : ∀ (ts : List Fb64Word) (m' : Mem 64) (w5 w6a w7a w6b w7b : Fb64Word),
      ts.length = nTmp →
      (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P ts v2fWs valWs resWs dWs jWs ⋆ R) m' →
      w5.Encloses (CReal.ofRat rRat) →
      (∀ x y : CReal, w4.Encloses x → w0.Encloses y → w6a.Encloses (x + y)) →
      (∀ x y : CReal, w5.Encloses x → w6a.Encloses y → w7a.Encloses (x - y)) →
      (∀ x : CReal, w7a.Encloses x → (0 : CReal) ≤ x) →
      (∀ x y : CReal, w4.Encloses x → w0.Encloses y → w6b.Encloses (x - y)) →
      (∀ x y : CReal, w5.Encloses x → w6b.Encloses y → w7b.Encloses (x - y)) →
      (∀ x : CReal, w7b.Encloses x → (0 : CReal) ≤ x) → Q (0#64, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := []) "brep_fb64_from_f64_bits"
        (Arg.var (scrPtr + 80#64), Arg.var radBits, PUnit.unit) fun _ =>
      mkTmpAddr scrPtr 6#64 fun p6 => mkTmpAddr scrPtr 4#64 fun p4 =>
      .call (as := [i64, i64, i64]) (bs := []) "brep_fb64_add"
        (Arg.var p6, Arg.var p4, Arg.var scrPtr, PUnit.unit) fun _ =>
      mkTmpAddr scrPtr 7#64 fun p7 => mkTmpAddr scrPtr 5#64 fun p5 =>
      mkTmpAddr scrPtr 6#64 fun p6 =>
      .call (as := [i64, i64, i64]) (bs := []) "brep_fb64_sub"
        (Arg.var p7, Arg.var p5, Arg.var p6, PUnit.unit) fun _ =>
      mkTmpAddr scrPtr 7#64 fun p7 =>
      .call (as := [i64]) (bs := [i64]) "slvs_ball_nonneg" (Arg.var p7, PUnit.unit) fun r1 =>
      .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
              args := (Arg.var r1.fst, Arg.imm 0, PUnit.unit) } fun c1 =>
      .jnz (Arg.var c1.fst) (.ret (Arg.imm 6, PUnit.unit)) (
        mkTmpAddr scrPtr 6#64 fun p6 => mkTmpAddr scrPtr 4#64 fun p4 =>
        .call (as := [i64, i64, i64]) (bs := []) "brep_fb64_sub"
          (Arg.var p6, Arg.var p4, Arg.var scrPtr, PUnit.unit) fun _ =>
        mkTmpAddr scrPtr 7#64 fun p7 => mkTmpAddr scrPtr 5#64 fun p5 =>
        mkTmpAddr scrPtr 6#64 fun p6 =>
        .call (as := [i64, i64, i64]) (bs := []) "brep_fb64_sub"
          (Arg.var p7, Arg.var p5, Arg.var p6, PUnit.unit) fun _ =>
        mkTmpAddr scrPtr 7#64 fun p7 =>
        .call (as := [i64]) (bs := [i64]) "slvs_ball_nonneg" (Arg.var p7, PUnit.unit) fun r2 =>
        .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                args := (Arg.var r2.fst, Arg.imm 0, PUnit.unit) } fun c2 =>
        .jnz (Arg.var c2.fst) (.ret (Arg.imm 6, PUnit.unit)) (.ret (Arg.imm 0, PUnit.unit))))
      m := by
  refine wp_scr_from_f64 hFromF64 htL hm (k := 5)
    (hcont := fun w5 m5 htL5 hwf5 hw5F hm5' => ?_)
  have hw5Enc : w5.Encloses (CReal.ofRat rRat) := by rw [hrEq]; exact hw5F hrFin
  have hG4a : (tmps.set 5 w5).getD 4 indW = w4 := by
    rw [getB_set_ne (by decide), hT4]
  have hG0a : (tmps.set 5 w5).getD 0 indW = w0 := by
    rw [getB_set_ne (by decide), hT0]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_scr_binop hAdd htL5 (d := 6) (a := 4) (b := 0) hG4a hG0a hw4Wf hw0Wf hm5'
        (hpB := (BitVec.add_zero _).symm)
        (hcont := fun w6a m6a htL6a hwf6a hw6aAdd hm6a' => ?_)
      clear hm5'
      have hG5a : ((tmps.set 5 w5).set 6 w6a).getD 5 indW = w5 := by
        rw [getB_set_ne (by decide), getB_set_eq (by rw [htL]; decide)]
    fsteps_nogrp
    ftactic =>
      refine wp_scr_binop hSub htL6a (d := 7) (a := 5) (b := 6) hG5a
        (getB_set_eq (by rw [htL5]; decide)) hwf5 hwf6a hm6a'
        (hcont := fun w7a m7a htL7a hwf7a hw7aSub hm7a' => ?_)
      clear hm6a'
    fsteps_nogrp
    ftactic =>
      refine wp_scr_nonneg hNonneg htL7a (a := 7)
        (getB_set_eq (by rw [htL6a]; decide)) hwf7a hm7a'
        (hcont := fun nn1 hnn1C hnn1Ok => ?_)
    fsteps_nogrp
    · tactic => exact hErr _ _ htL7a hm7a'
    ftactic =>
      have hnn1Eq : nn1 = 1#64 := hnn1C.resolve_left (by assumption)
      refine wp_scr_binop hSub htL7a (d := 6) (a := 4) (b := 0)
        (by rw [getB_set_ne (by decide), getB_set_ne (by decide), hG4a])
        (by rw [getB_set_ne (by decide), getB_set_ne (by decide), hG0a])
        hw4Wf hw0Wf hm7a' (hpB := (BitVec.add_zero _).symm)
        (hcont := fun w6b m6b htL6b hwf6b hw6bSub hm6b' => ?_)
      clear hm7a'
    fsteps_nogrp
    ftactic =>
      refine wp_scr_binop hSub htL6b (d := 7) (a := 5) (b := 6)
        (by rw [getB_set_ne (by decide), getB_set_ne (by decide), hG5a])
        (getB_set_eq (by rw [htL7a]; decide)) hwf5 hwf6b hm6b'
        (hcont := fun w7b m7b htL7b hwf7b hw7bSub hm7b' => ?_)
      clear hm6b'
    fsteps_nogrp
    ftactic =>
      refine wp_scr_nonneg hNonneg htL7b (a := 7)
        (getB_set_eq (by rw [htL6b]; decide)) hwf7b hm7b'
        (hcont := fun nn2 hnn2C hnn2Ok => ?_)
    fsteps_nogrp
    · tactic => exact hErr _ _ htL7b hm7b'
    tactic =>
      have hnn2Eq : nn2 = 1#64 := hnn2C.resolve_left (by assumption)
      exact hOk _ _ w5 w6a w7a w6b w7b htL7b hm7b' hw5Enc hw6aAdd hw7aSub
        (hnn1Ok hnn1Eq) hw6bSub hw7bSub (hnn2Ok hnn2Eq)

private theorem krawRowWitness_mono {P : Slvs2Problem} {resWs jWs : List Fb64Word}
    {row : Fin P.mEqs} {k1 k2 : Rat} (h : Slvs2KrawRowWitness P resWs jWs row k1) (hle : k1 ≤ k2) :
    Slvs2KrawRowWitness P resWs jWs row k2 := by
  obtain ⟨wIv, eRow, hw, he, hk, hhi, hlo, hres⟩ := h
  exact ⟨wIv, eRow, hw, he, Rat.le_trans hk hle, hhi, hlo, hres⟩

private theorem kraw_col_step_inv {P : Slvs2Problem} {rowFin colFin : Fin P.mEqs}
    {jWs : List Fb64Word} {eWs : Fin P.mEqs → Fb64Word}
    {w3 w4 w6 w7 w8 w9 w3' w4' : Fb64Word}
    (hcolLe : colFin.val ≤ P.mEqs)
    (hEPre : ∀ c : Fin P.mEqs, c.val < colFin.val →
      ((eWs c).rad_m = indR → w3.rad_m = indR) ∧
      ∀ (M : MatC P.mEqs P.mEqs),
        (∀ r c' : Fin P.mEqs,
          (jWs.getD (r.val * P.mEqs + c'.val) slvs2Fb64IndetWord).Encloses (M r c')) →
        (eWs c).Encloses
          ((if rowFin = c then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (P.rMat rowFin k) * M k c))
    (hFinPre : w3.rad_m ≠ indR →
      (∀ c : Fin P.mEqs, c.val < colFin.val →
        (eWs c).rad_m ≠ indR ∧ 0 ≤ fb64AbsHiRat (eWs c) ∧
        (fb64ToKrawIv (eWs c)).absMax ≤ fb64AbsHiRat (eWs c)) ∧
      w3.Encloses (CReal.ofRat (prefixSumRat (fun c => fb64AbsHiRat (eWs c)) colFin.val)) ∧
      w4.Encloses (CReal.ofRat
        (prefixSumRat (fun c => fb64AbsHiRat (eWs c) * P.boxRad c) colFin.val)))
    (hW6Enc : ∀ (M : MatC P.mEqs P.mEqs),
      (∀ r c' : Fin P.mEqs,
        (jWs.getD (r.val * P.mEqs + c'.val) slvs2Fb64IndetWord).Encloses (M r c')) →
      w6.Encloses
        ((if rowFin = colFin then (1 : CReal) else 0) -
          finSumC fun k => CReal.ofRat (P.rMat rowFin k) * M k colFin))
    (hInd7 : w6.rad_m = indR → w7.rad_m = indR)
    (hFin7 : w6.rad_m ≠ indR →
      0 ≤ fb64AbsHiRat w6 ∧ (fb64ToKrawIv w6).absMax ≤ fb64AbsHiRat w6 ∧
      (∀ x : CReal, w6.Encloses x →
        CReal.ofRat (-fb64AbsHiRat w6) ≤ x ∧ x ≤ CReal.ofRat (fb64AbsHiRat w6)) ∧
      w7.Encloses (CReal.ofRat (fb64AbsHiRat w6)))
    (hw3Add : ∀ x y : CReal, w3.Encloses x → w7.Encloses y → w3'.Encloses (x + y))
    (hw8Enc : w8.Encloses (CReal.ofRat (P.boxRad colFin)))
    (hw9Mul : ∀ x y : CReal, w7.Encloses x → w8.Encloses y → w9.Encloses (x * y))
    (hw4Add : ∀ x y : CReal, w4.Encloses x → w9.Encloses y → w4'.Encloses (x + y)) :
    let eWs' : Fin P.mEqs → Fb64Word := fun c => if c.val = colFin.val then w6 else eWs c
    (∀ c : Fin P.mEqs, c.val < colFin.val + 1 →
      ((eWs' c).rad_m = indR → w3'.rad_m = indR) ∧
      ∀ (M : MatC P.mEqs P.mEqs),
        (∀ r c' : Fin P.mEqs,
          (jWs.getD (r.val * P.mEqs + c'.val) slvs2Fb64IndetWord).Encloses (M r c')) →
        (eWs' c).Encloses
          ((if rowFin = c then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (P.rMat rowFin k) * M k c)) ∧
    (w3'.rad_m ≠ indR →
      (∀ c : Fin P.mEqs, c.val < colFin.val + 1 →
        (eWs' c).rad_m ≠ indR ∧ 0 ≤ fb64AbsHiRat (eWs' c) ∧
        (fb64ToKrawIv (eWs' c)).absMax ≤ fb64AbsHiRat (eWs' c)) ∧
      w3'.Encloses (CReal.ofRat (prefixSumRat (fun c => fb64AbsHiRat (eWs' c)) (colFin.val + 1))) ∧
      w4'.Encloses (CReal.ofRat
        (prefixSumRat (fun c => fb64AbsHiRat (eWs' c) * P.boxRad c) (colFin.val + 1)))) := by
  intro eWs'
  refine ⟨fun c hc => ?_, fun hw3'Fin => ?_⟩
  · by_cases hce : c.val = colFin.val
    · have hcf : c = colFin := Fin.ext hce; subst hcf
      dsimp only [eWs']; rw [ite_eq_left rfl]
      exact ⟨fun hind => fb64_add_indet_right (hInd7 hind) hw3Add, hW6Enc⟩
    · dsimp only [eWs']; rw [ite_eq_right hce]; have hp := hEPre c (by omega)
      exact ⟨fun hind => fb64_add_indet_left (hp.1 hind) hw3Add, hp.2⟩
  · have hw3Fin : w3.rad_m ≠ indR := fun h => hw3'Fin (fb64_add_indet_left h hw3Add)
    have hw6Fin : w6.rad_m ≠ indR :=
      fun h => hw3'Fin (fb64_add_indet_right (hInd7 h) hw3Add)
    obtain ⟨hPreE, hPre3, hPre4⟩ := hFinPre hw3Fin
    obtain ⟨hU6NN, hAbs6Le, _, hw7Enc⟩ := hFin7 hw6Fin
    have hU'eq : ∀ c : Fin P.mEqs, c.val < colFin.val →
        fb64AbsHiRat (eWs' c) = fb64AbsHiRat (eWs c) := by
      intro c hc; dsimp only [eWs']; rw [ite_eq_right (by omega)]
    have hU'col : fb64AbsHiRat (eWs' colFin) = fb64AbsHiRat w6 := by
      dsimp only [eWs']; rw [ite_eq_left rfl]
    refine ⟨fun c hc => ?_, ?_, ?_⟩
    · by_cases hce : c.val = colFin.val
      · have hcf : c = colFin := Fin.ext hce; subst hcf; dsimp only [eWs']
        rw [ite_eq_left rfl]; exact ⟨hw6Fin, hU6NN, hAbs6Le⟩
      · dsimp only [eWs']; rw [ite_eq_right hce]; exact hPreE c (by omega)
    · rw [prefixSumRat_succ _ colFin.isLt, prefixSumRat_congr hcolLe hU'eq]
      change w3'.Encloses (CReal.ofRat (prefixSumRat _ colFin.val + fb64AbsHiRat (eWs' colFin)))
      rw [hU'col, CReal.ofRat_add]
      exact hw3Add _ _ hPre3 hw7Enc
    · rw [prefixSumRat_succ _ colFin.isLt,
        prefixSumRat_congr (g := fun c => fb64AbsHiRat (eWs c) * P.boxRad c) hcolLe
          (fun c hc => congrArg (· * P.boxRad c) (hU'eq c hc))]
      change w4'.Encloses (CReal.ofRat
        (prefixSumRat (fun c => fb64AbsHiRat (eWs c) * P.boxRad c) colFin.val +
          fb64AbsHiRat (eWs' colFin) * P.boxRad colFin))
      rw [hU'col, CReal.ofRat_add, CReal.ofRat_mul]
      exact hw4Add _ _ hPre4 (hw9Mul _ _ hw7Enc hw8Enc)

private theorem krawRowWitness_of_nonneg {P : Slvs2Problem} (hPV : P.Valid)
    {resWs jWs : List Fb64Word}
    {rowFin : Fin P.mEqs} {w0 w3 w4 w5 w6a w7a w6b w7b : Fb64Word}
    {eWs : Fin P.mEqs → Fb64Word} {kBits : Rat}
    (hResFin : ∀ k : Fin P.mEqs, (resWs.getD k.val indW).rad_m ≠ indR)
    (hw0Fin : w0.rad_m ≠ indR)
    (hw0Enc : ∀ (x : VecC P.nVars), (∀ j : Fin P.nVars, CReal.inIv (x j) (slvs2BoxXIv P false j)) →
      w0.Encloses (finSumC fun k => CReal.ofRat (P.rMat rowFin k) *
        evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k)))
    (hw3Fin : w3.rad_m ≠ indR)
    (hEEncl : ∀ c : Fin P.mEqs,
      ∀ (M : MatC P.mEqs P.mEqs),
        (∀ r c' : Fin P.mEqs,
          (jWs.getD (r.val * P.mEqs + c'.val) slvs2Fb64IndetWord).Encloses (M r c')) →
        (eWs c).Encloses
          ((if rowFin = c then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (P.rMat rowFin k) * M k c))
    (hEFin : ∀ c : Fin P.mEqs,
      (eWs c).rad_m ≠ indR ∧ (fb64ToKrawIv (eWs c)).absMax ≤ fb64AbsHiRat (eWs c))
    (hw3Enc : w3.Encloses (CReal.ofRat (finSumRat fun c => fb64AbsHiRat (eWs c))))
    (hw4Enc : w4.Encloses (CReal.ofRat (finSumRat fun c => fb64AbsHiRat (eWs c) * P.boxRad c)))
    (hU3Le : fb64AbsHiRat w3 ≤ kBits)
    (hw5Enc : w5.Encloses (CReal.ofRat (P.boxRad rowFin)))
    (hw6aAdd : ∀ x y : CReal, w4.Encloses x → w0.Encloses y → w6a.Encloses (x + y))
    (hw7aSub : ∀ x y : CReal, w5.Encloses x → w6a.Encloses y → w7a.Encloses (x - y))
    (hnn1 : ∀ x : CReal, w7a.Encloses x → (0 : CReal) ≤ x)
    (hw6bSub : ∀ x y : CReal, w4.Encloses x → w0.Encloses y → w6b.Encloses (x - y))
    (hw7bSub : ∀ x y : CReal, w5.Encloses x → w6b.Encloses y → w7b.Encloses (x - y))
    (hnn2 : ∀ x : CReal, w7b.Encloses x → (0 : CReal) ≤ x) :
    Slvs2KrawRowWitness P resWs jWs rowFin kBits := by
  let pertU : Rat := finSumRat fun c => fb64AbsHiRat (eWs c) * P.boxRad c
  have hHiC := hnn1 _ (hw7aSub _ _ hw5Enc (hw6aAdd _ _ hw4Enc (fb64_encloses_endpoints w0).2))
  rw [← CReal.ofRat_add, ← CReal.ofRat_sub] at hHiC
  have hHi0 : (0 : Rat) ≤ P.boxRad rowFin - (pertU + (fb64ToKrawIv w0).hi) :=
    (CReal.ofRat_le_iff 0 _).mp hHiC
  have hHiR : (fb64ToKrawIv w0).hi + pertU ≤ P.boxRad rowFin := by
    clear hResFin hw0Fin hw0Enc hw3Fin hEEncl hEFin hw3Enc hw4Enc hU3Le hw5Enc
      hw6aAdd hw7aSub hnn1 hw6bSub hw7bSub hnn2 hHiC; grind
  have hLoC := hnn2 _ (hw7bSub _ _ hw5Enc (hw6bSub _ _ hw4Enc (fb64_encloses_endpoints w0).1))
  rw [← CReal.ofRat_sub, ← CReal.ofRat_sub] at hLoC
  have hLo0 : (0 : Rat) ≤ P.boxRad rowFin - (pertU - (fb64ToKrawIv w0).lo) :=
    (CReal.ofRat_le_iff 0 _).mp hLoC
  have hLoR : -(fb64ToKrawIv w0).lo + pertU ≤ P.boxRad rowFin := by
    clear hResFin hw0Fin hw0Enc hw3Fin hEEncl hEFin hw3Enc hw4Enc hU3Le hw5Enc
      hw6aAdd hw7aSub hnn1 hw6bSub hw7bSub hnn2 hHiC hHi0 hHiR hLoC; grind
  have hSumULeU3 : finSumRat (fun c => fb64AbsHiRat (eWs c)) ≤ fb64AbsHiRat w3 := by
    have hb := (slvs_ball_abs_hi_bounds hw3Fin).2 _ hw3Enc
    exact (CReal.ofRat_le_iff _ _).mp hb.2
  have hKappaLe : finSumRat (fun c => (fb64ToKrawIv (eWs c)).absMax) ≤ kBits :=
    Rat.le_trans (finSumRat_mono fun c => (hEFin c).2) (Rat.le_trans hSumULeU3 hU3Le)
  have hPertLe : finSumRat (fun c => (fb64ToKrawIv (eWs c)).absMax * P.boxRad c) ≤ pertU :=
    finSumRat_mono fun c => Rat.mul_le_mul_of_nonneg_right (hEFin c).2 (hPV.hboxRad c).2
  refine ⟨fb64ToKrawIv w0, fun c => fb64ToKrawIv (eWs c),
    fun x hx => (fb64_encloses_iff_inIv hw0Fin _).mp (hw0Enc x hx),
    fun M hM col => (fb64_encloses_iff_inIv (hEFin col).1 _).mp
      (hEEncl col M fun r c => fb64_encloses_of_inIv (hM r c)),
    hKappaLe, ?_, ?_, hResFin⟩
  · grind
  · grind

private theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem kraw_hdr_setup {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) (hroF : P.resOnly = false) :
    let mU32 := slvs1Align8 (4 * P.mEqs) / 8
    let wBRad := 8 + 2 * P.nNodes + P.nConsts + 2 * mU32 + P.nVars
    let wRMat := wBRad + P.mEqs
    slvs1GetU32 ws 0 3 = P.nVars ∧ slvs1GetU32 ws 0 4 = P.mEqs ∧
    slvs1GetU32 ws 0 5 = P.nNodes ∧ slvs1GetU32 ws 0 6 = P.nConsts ∧
    (BitVec.ofNat 32 P.nVars).setWidth 64 = BitVec.ofNat 64 P.nVars ∧
    (BitVec.ofNat 32 P.mEqs).setWidth 64 = BitVec.ofNat 64 P.mEqs ∧
    (BitVec.ofNat 32 P.nNodes).setWidth 64 = BitVec.ofNat 64 P.nNodes ∧
    (BitVec.ofNat 32 P.nConsts).setWidth 64 = BitVec.ofNat 64 P.nConsts ∧
    ((4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7) &&& ~~~7) =
      BitVec.ofNat 64 (slvs1Align8 (4 * P.nVars)) ∧
    ((4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7) &&& ~~~7) =
      BitVec.ofNat 64 (slvs1Align8 (4 * P.mEqs)) ∧
    P.kappaMax = f64BitsToRat (ws.getD 5 0#64) ∧
    (∀ c : Fin P.mEqs, P.boxRad c = f64BitsToRat (ws.getD (wBRad + c.val) 0#64)) ∧
    (∀ r c : Fin P.mEqs,
      P.rMat r c = f64BitsToRat (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) ∧
      f64BitsIsFinite (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) = true) ∧
    wRMat + P.mEqs * P.mEqs ≤ ws.length := by
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hnv := (validInput_valid hV).hnVars; have hme := (validInput_valid hV).hmEqs
  have hnn := (validInput_valid hV).hnNodes; have hnc := (validInput_valid hV).hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  refine ⟨hE.2.2.2.1.symm, hE.2.2.2.2.1.symm, hE.2.2.2.2.2.1.symm, hE.2.2.2.2.2.2.1.symm,
    bv32_setWidth64_ofNat P.nVars (by omega), bv32_setWidth64_ofNat P.mEqs (by omega),
    bv32_setWidth64_ofNat P.nNodes (by omega), bv32_setWidth64_ofNat P.nConsts (by omega),
    bv64_align8_4x P.nVars (by omega), bv64_align8_4x P.mEqs (by omega),
    hE.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro c; have h1 := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c).1
    have hw : 8 + 2 * P.nNodes + P.nConsts + slvs1Align8 (4 * P.mEqs) / 8 +
        slvs1Align8 (4 * P.mEqs) / 8 + P.nVars =
        8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8) + P.nVars := by omega
    rwa [hw] at h1
  · intro r c; have h1 := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hroF r c
    have hw : 8 + 2 * P.nNodes + P.nConsts + slvs1Align8 (4 * P.mEqs) / 8 +
        slvs1Align8 (4 * P.mEqs) / 8 + P.nVars + P.mEqs =
        8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8) + P.nVars + P.mEqs := by
      omega
    rwa [hw] at h1
  · dsimp only at hWB ⊢; simp only [hroF, Bool.false_eq_true, ↓reduceIte] at hWB; omega

private theorem f64_zero_rat : f64BitsToRat 0#64 = 0 := by
  unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits]; exact dyadicVal_zero (-1074)

private theorem mat_idx_lt {m r c : Nat} (hr : r < m) (hc : c < m) : r * m + c < m * m := by
  have h1 : (r + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

/-! ## 2. `slvs2_krawczyk_row_w_wp` (fn 29) -/

public theorem slvs2_krawczyk_row_w_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) :
    ∀ xs m Q X, slvs2KrawczykRowWSpec xs m Q X →
      Func.wp Γ slvs2_krawczyk_row_w.body xs m Q X := by
  dsimp [slvs2_krawczyk_row_w]
  rintro ⟨inPtr, scrPtr, rowBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hrow, hResOk, hQ⟩
  unfold Func.wp slvs2_krawczyk_row_w_body
  have hnv := (validInput_valid hV).hnVars; have hme := (validInput_valid hV).hmEqs
  have hnn := (validInput_valid hV).hnNodes; have hnc := (validInput_valid hV).hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  obtain ⟨hNvEq, hMeEq, hNnEq, hNcEq, hNv64, hMe64, hNn64, hNc64, hAlNv, hAlMe, _, _, hRMatEq,
    hWsLenRMat⟩ := kraw_hdr_setup hV hroF
  have ha8Me := slvs1Align8_div8_mul8 (4 * P.mEqs)
  let rowFin : Fin P.mEqs := ⟨rowBV.toNat, hrow⟩
  let mU32 := slvs1Align8 (4 * P.mEqs) / 8
  let wRMat := 8 + 2 * P.nNodes + P.nConsts + 2 * mU32 + P.nVars + P.mEqs
  let resPtr := scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)
  obtain ⟨hS0, hS1, hS2, hmZ⟩ := scr_store_tmp_zero (k := 0) (by rw [hLens.1]; decide) hm
  rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hS1 hS2
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldNc
      rw [show ldNv = BitVec.ofNat 32 P.nVars from (u32_hi_eq (k := 8 / 8) (by omega)).trans
            (by rw [hNvEq]),
        show ldMe = BitVec.ofNat 32 P.mEqs from (u32_lo_eq (k := 16 / 8) (by omega)).trans
            (by rw [hMeEq]),
        show ldNn = BitVec.ofNat 32 P.nNodes from (u32_hi_eq (k := 16 / 8) (by omega)).trans
            (by rw [hNnEq]),
        show ldNc = BitVec.ofNat 32 P.nConsts from (u32_lo_eq (k := 24 / 8) (by omega)).trans
            (by rw [hNcEq])]
      clear ldNv ldMe ldNn ldNc hNvEq hMeEq hNnEq hNcEq
      refine ⟨by simpa using hS0, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨by simpa using hS1, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨by simpa using hS2, ?_⟩; sym => fsteps_nogrp; ftactic =>
      clear hS0 hS1 hS2 hm
      floop_inv
        (inv := fun (k, ()) ml =>
          ∃ tmps' : List Fb64Word,
            k.toNat ≤ P.mEqs ∧ tmps'.length = nTmp ∧
            (∀ t : Nat, 3 ≤ t → t < nTmp →
              tmps'.getD t indW = tmps.getD t indW) ∧
            (tmps'.getD 0 indW).Wf ∧
            (∀ (x : VecC P.nVars),
              (∀ j : Fin P.nVars, CReal.inIv (x j) (slvs2BoxXIv P false j)) →
              (tmps'.getD 0 indW).Encloses
                (prefixSumC (fun c => CReal.ofRat (P.rMat rowFin c) *
                  evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots c)) k.toNat)) ∧
            (array64 inPtr ws ⋆
              Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆ R) ml)
        (μ := fun (k, ()) => P.mEqs - k.toNat)
      · fjump
        refine ⟨tmps.set 0 zeroW, Nat.zero_le _, by rw [List.length_set, hLens.1],
          fun t ht _ => getB_set_ne (by omega),
          by rw [getB_set_eq (by rw [hLens.1]; decide)]; exact zeroW_wf,
          fun x _ => by
            rw [getB_set_eq (by rw [hLens.1]; decide)]
            change zeroW.Encloses (prefixSumC _ 0)
            rw [prefixSumC_zero]; exact zeroW_encloses_zero, hmZ⟩
      · rename_i ih tmps' hkLe htL' hPres hW0Wf hW0Enc hm'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < P.mEqs := by
                have hlt : k.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
              let kFin : Fin P.mEqs := ⟨k.toNat, hkLt⟩
              have hIdxLt : rowBV.toNat * P.mEqs + k.toNat < P.mEqs * P.mEqs :=
                mat_idx_lt hrow hkLt
              have hLdR := inBuf_load_u64 (k := wRMat + (rowBV.toNat * P.mEqs + k.toNat))
                (by omega) (by fperm hm' : (array64 inPtr ws ⋆ _) _)
              have hPR : inPtr + (64 + 16 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                  8 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
                  2 * (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) +
                  8 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
                  8 * (BitVec.ofNat 32 P.mEqs).setWidth 64 +
                  8 * (rowBV * (BitVec.ofNat 32 P.mEqs).setWidth 64 + k)) =
                  inPtr + BitVec.ofNat 64 (8 * (wRMat + (rowBV.toNat * P.mEqs + k.toNat))) := by
                rw [hNn64, hNc64, hAlMe, ← ha8Me, hNv64, hMe64]
                congr 1; exact bv64_rmat_off P.nNodes P.nConsts mU32 P.nVars P.mEqs rowBV k
              rw [← hPR] at hLdR
              refine ⟨_, by simpa using hLdR, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine wp_scr_from_f64 hFromF64 htL' hm' (k := 1)
                (hcont := fun w1 m1 htL1 hwf1 hw1F hm1' => ?_)
              let tmps1 := tmps'.set 1 w1
              have hRInfo := hRMatEq rowFin kFin
              have hw1Enc : w1.Encloses (CReal.ofRat (P.rMat rowFin kFin)) := by
                rw [hRInfo.1]; exact hw1F hRInfo.2
              have hRd1 := scr_read_tmp hm1' (j := 1) (by rw [htL1]; decide)
                (by rw [getB_set_eq (by rw [htL']; decide)]; exact hwf1)
              rw [getB_set_eq (by rw [htL']; decide)] at hRd1
              have hRdRes := scr_read_res hm1' (j := k.toNat)
                (by rw [hLens.2.2.2.1]; exact hkLt) (hResOk kFin).1
              obtain ⟨F2, hS2, hU2⟩ := scr_focus_tmp (k := 2) (by rw [htL1]; decide) hm1'
              clear hLdR hw1F
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              have hPRes : scrPtr + 512 +
                  (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                  (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 + k * 16 =
                  resPtr + BitVec.ofNat 64 (16 * k.toNat) := by
                rw [hAlNv, hNn64]
                exact bv64_res_ptr_eq scrPtr 512 (slvs1Align8 (4 * P.nVars)) P.nNodes k
              rw [hPRes]
              refine hMul _ m1 _ X ⟨w1, resWs.getD k.toNat slvs2Fb64IndetWord, F2, hRd1, hRdRes,
                hS2,
                fun w2 m2 hwf2 hw2Mul hm2 => ?_⟩
              have hm2' := hU2 w2 m2 hm2
              let tmps2 := tmps1.set 2 w2
              have htL2 : tmps2.length = nTmp := by rw [List.length_set, htL1]
              clear hRd1 hRdRes hS2 hU2 hm2 hm1'
              sym => fsteps_nogrp; ftactic =>
              refine wp_scr_binop hAdd htL2 (d := 0) (a := 0) (b := 2)
                (by rw [getB_set_ne (by decide), getB_set_ne (by decide)])
                (getB_set_eq (by rw [htL1]; decide)) hW0Wf hwf2 hm2'
                (hpD := (BitVec.add_zero _).symm) (hpA := (BitVec.add_zero _).symm)
                (hcont := fun w0' m3 htL3 hwf0' hw0Add hm3' => ?_)
              let tmps3 := tmps2.set 0 w0'
              sym =>
                fsteps_nogrp
                · tactic => rw [bv64_add1_toNat (by omega)]; omega
                · tactic =>
                    have hk1 := bv64_add1_toNat (x := k) (by omega)
                    refine ⟨tmps3, by rw [hk1]; omega, htL3,
                      fun t ht htl => by
                        rw [getB_set_ne (by omega), getB_set_ne (by omega),
                          getB_set_ne (by omega)]
                        exact hPres t ht htl,
                      by rw [getB_set_eq (by rw [htL2]; decide)]; exact hwf0',
                      fun x hx => by
                        rw [getB_set_eq (by rw [htL2]; decide), hk1,
                          prefixSumC_succ _ hkLt]
                        exact hw0Add _ _ (hW0Enc x hx) (hw2Mul _ _ hw1Enc ((hResOk kFin).2 x hx)),
                      hm3'⟩
          · tactic =>
              have hkEq : k.toNat = P.mEqs := by
                have hnot : ¬(k.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64) := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
              rw [hkEq] at hW0Enc
              refine hQ tmps' _ htL' hPres ⟨hW0Wf, fun x hx => ?_⟩ hm'
              have h := hW0Enc x hx; rwa [prefixSumC_full] at h

/-! ## 3. `slvs2_krawczyk_rj_wp` (fn 30) -/

public theorem slvs2_krawczyk_rj_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) :
    ∀ xs m Q X, slvs2KrawczykRjSpec xs m Q X →
      Func.wp Γ slvs2_krawczyk_rj.body xs m Q X := by
  dsimp [slvs2_krawczyk_rj]
  rintro ⟨inPtr, scrPtr, rowBV, colBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hrow, hcol, hJWf, hQ⟩
  unfold Func.wp slvs2_krawczyk_rj_body
  have hnv := (validInput_valid hV).hnVars; have hme := (validInput_valid hV).hmEqs
  have hnn := (validInput_valid hV).hnNodes; have hnc := (validInput_valid hV).hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  have hjL : jWs.length = P.mEqs * P.mEqs := (hLens.2.2.2.2 hroF).2
  obtain ⟨hNvEq, hMeEq, hNnEq, hNcEq, hNv64, hMe64, hNn64, hNc64, hAlNv, hAlMe, _, _, hRMatEq,
    hWsLenRMat⟩ := kraw_hdr_setup hV hroF
  have ha8Me := slvs1Align8_div8_mul8 (4 * P.mEqs)
  let rowFin : Fin P.mEqs := ⟨rowBV.toNat, hrow⟩
  let colFin : Fin P.mEqs := ⟨colBV.toNat, hcol⟩
  let mU32 := slvs1Align8 (4 * P.mEqs) / 8
  let wRMat := 8 + 2 * P.nNodes + P.nConsts + 2 * mU32 + P.nVars + P.mEqs
  let jPtr := scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)
  obtain ⟨hS0, hS1, hS2, hmZ⟩ := scr_store_tmp_zero (k := 5) (by rw [hLens.1]; decide) hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldNc
      rw [show ldNv = BitVec.ofNat 32 P.nVars from (u32_hi_eq (k := 8 / 8) (by omega)).trans
            (by rw [hNvEq]),
        show ldMe = BitVec.ofNat 32 P.mEqs from (u32_lo_eq (k := 16 / 8) (by omega)).trans
            (by rw [hMeEq]),
        show ldNn = BitVec.ofNat 32 P.nNodes from (u32_hi_eq (k := 16 / 8) (by omega)).trans
            (by rw [hNnEq]),
        show ldNc = BitVec.ofNat 32 P.nConsts from (u32_lo_eq (k := 24 / 8) (by omega)).trans
            (by rw [hNcEq])]
      clear ldNv ldMe ldNn ldNc hNvEq hMeEq hNnEq hNcEq
      refine ⟨by simpa using hS0, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨by simpa using hS1, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨by simpa using hS2, ?_⟩; sym => fsteps_nogrp; ftactic =>
      clear hS0 hS1 hS2 hm
      floop_inv
        (inv := fun (k, ()) ml =>
          ∃ tmps' : List Fb64Word,
            k.toNat ≤ P.mEqs ∧ tmps'.length = nTmp ∧
            (∀ t : Nat, t < 5 →
              tmps'.getD t indW = tmps.getD t indW) ∧
            (tmps'.getD 5 indW).Wf ∧
            (∀ (M : MatC P.mEqs P.mEqs),
              (∀ r c : Fin P.mEqs,
                (jWs.getD (r.val * P.mEqs + c.val) slvs2Fb64IndetWord).Encloses (M r c)) →
              (tmps'.getD 5 indW).Encloses
                (prefixSumC (fun c => CReal.ofRat (P.rMat rowFin c) * M c colFin) k.toNat)) ∧
            (array64 inPtr ws ⋆
              Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆ R) ml)
        (μ := fun (k, ()) => P.mEqs - k.toNat)
      · fjump
        refine ⟨tmps.set 5 zeroW, Nat.zero_le _, by rw [List.length_set, hLens.1],
          fun t ht => getB_set_ne (by omega),
          by rw [getB_set_eq (by rw [hLens.1]; decide)]; exact zeroW_wf,
          fun M _ => by
            rw [getB_set_eq (by rw [hLens.1]; decide)]
            change zeroW.Encloses (prefixSumC _ 0)
            rw [prefixSumC_zero]; exact zeroW_encloses_zero, hmZ⟩
      · rename_i ih tmps' hkLe htL' hPres hW5Wf hW5Enc hm'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < P.mEqs := by
                have hlt : k.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
              let kFin : Fin P.mEqs := ⟨k.toNat, hkLt⟩
              have hIdxR : rowBV.toNat * P.mEqs + k.toNat < P.mEqs * P.mEqs :=
                mat_idx_lt hrow hkLt
              have hIdxJ : k.toNat * P.mEqs + colBV.toNat < P.mEqs * P.mEqs :=
                mat_idx_lt hkLt hcol
              have hLdR := inBuf_load_u64 (k := wRMat + (rowBV.toNat * P.mEqs + k.toNat))
                (by omega) (by fperm hm' : (array64 inPtr ws ⋆ _) _)
              have hPR : inPtr + (64 + 16 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                  8 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
                  2 * (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) +
                  8 * (BitVec.ofNat 32 P.nVars).setWidth 64 +
                  8 * (BitVec.ofNat 32 P.mEqs).setWidth 64 +
                  8 * (rowBV * (BitVec.ofNat 32 P.mEqs).setWidth 64 + k)) =
                  inPtr + BitVec.ofNat 64 (8 * (wRMat + (rowBV.toNat * P.mEqs + k.toNat))) := by
                rw [hNn64, hNc64, hAlMe, ← ha8Me, hNv64, hMe64]
                congr 1; exact bv64_rmat_off P.nNodes P.nConsts mU32 P.nVars P.mEqs rowBV k
              rw [← hPR] at hLdR
              refine ⟨_, by simpa using hLdR, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine wp_scr_from_f64 hFromF64 htL' hm' (k := 6)
                (hcont := fun w6 m1 htL1 hwf6 hw6F hm1' => ?_)
              let tmps1 := tmps'.set 6 w6
              have hRInfo := hRMatEq rowFin kFin
              have hw6Enc : w6.Encloses (CReal.ofRat (P.rMat rowFin kFin)) := by
                rw [hRInfo.1]; exact hw6F hRInfo.2
              have hRd6 := scr_read_tmp hm1' (j := 6) (by rw [htL1]; decide)
                (by rw [getB_set_eq (by rw [htL']; decide)]; exact hwf6)
              rw [getB_set_eq (by rw [htL']; decide)] at hRd6
              have hRdJ := scr_read_j hroF hm1' (j := k.toNat * P.mEqs + colBV.toNat)
                (by rw [hjL]; exact hIdxJ) (hJWf kFin colFin)
              obtain ⟨F7, hS7, hU7⟩ := scr_focus_tmp (k := 7) (by rw [htL1]; decide) hm1'
              clear hLdR hw6F
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              have hPJ : scrPtr + 512 +
                  (4 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 7 &&& ~~~7) +
                  2 * (BitVec.ofNat 32 P.nNodes).setWidth 64 * 16 +
                  (BitVec.ofNat 32 P.mEqs).setWidth 64 * 16 +
                  (k * (BitVec.ofNat 32 P.mEqs).setWidth 64 + colBV) * 16 =
                  jPtr + BitVec.ofNat 64 (16 * (k.toNat * P.mEqs + colBV.toNat)) := by
                rw [hAlNv, hNn64, hMe64]
                exact bv64_jmat_ptr_eq scrPtr P.nVars P.mEqs P.nNodes k colBV
              rw [hPJ]
              refine hMul _ m1 _ X
                ⟨w6, jWs.getD (k.toNat * P.mEqs + colBV.toNat) slvs2Fb64IndetWord, F7, hRd6,
                  hRdJ, hS7,
                fun w7 m2 hwf7 hw7Mul hm2 => ?_⟩
              have hm2' := hU7 w7 m2 hm2
              let tmps2 := tmps1.set 7 w7
              have htL2 : tmps2.length = nTmp := by rw [List.length_set, htL1]
              clear hRd6 hRdJ hS7 hU7 hm2 hm1'
              sym => fsteps_nogrp; ftactic =>
              refine wp_scr_binop hAdd htL2 (d := 5) (a := 5) (b := 7)
                (by rw [getB_set_ne (by decide), getB_set_ne (by decide)])
                (getB_set_eq (by rw [htL1]; decide)) hW5Wf hwf7 hm2'
                (hcont := fun w5' m3 htL3 hwf5' hw5Add hm3' => ?_)
              let tmps3 := tmps2.set 5 w5'
              sym =>
                fsteps_nogrp
                · tactic => rw [bv64_add1_toNat (by omega)]; omega
                · tactic =>
                    have hk1 := bv64_add1_toNat (x := k) (by omega)
                    refine ⟨tmps3, by rw [hk1]; omega, htL3,
                      fun t ht => by
                        rw [getB_set_ne (by omega), getB_set_ne (by omega),
                          getB_set_ne (by omega)]
                        exact hPres t ht,
                      by rw [getB_set_eq (by rw [htL2]; decide)]; exact hwf5',
                      fun M hM => by
                        rw [getB_set_eq (by rw [htL2]; decide), hk1,
                          prefixSumC_succ _ hkLt]
                        exact hw5Add _ _ (hW5Enc M hM) (hw7Mul _ _ hw6Enc (hM kFin colFin)),
                      hm3'⟩
          · tactic =>
              have hkEq : k.toNat = P.mEqs := by
                have hnot : ¬(k.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64) := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
              rw [hkEq] at hW5Enc
              refine hQ tmps' _ htL' hPres ⟨hW5Wf, fun M hM => ?_⟩ hm'
              have h := hW5Enc M hM; rwa [prefixSumC_full] at h

/-! ## 4. `slvs2_krawczyk_row_check_wp` (fn 31) -/

public theorem slvs2_krawczyk_row_check_wp (Γ : Env)
    (hRowW : Γ.Has "slvs2_krawczyk_row_w" slvs2KrawczykRowWSpec)
    (hRj : Γ.Has "slvs2_krawczyk_rj" slvs2KrawczykRjSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvs2BallAbsHiSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvs2BallAbsHiF64BitsSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvs2BallNonnegSpec) :
    ∀ xs m Q X, slvs2KrawczykRowCheckSpec xs m Q X →
      Func.wp Γ slvs2_krawczyk_row_check.body xs m Q X := by
  dsimp [slvs2_krawczyk_row_check]
  rintro ⟨inPtr, scrPtr, rowBV, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, houtL,
      hK3F, hK3S, hK3Le, hR4F, hR4S, hResOk, hJOk, hrow, hQ⟩
  unfold Func.wp slvs2_krawczyk_row_check_body
  have hnv := (validInput_valid hV).hnVars; have hme := (validInput_valid hV).hmEqs
  have hnn := (validInput_valid hV).hnNodes; have hnc := (validInput_valid hV).hnConsts
  unfold slvs2MaxVars slvs2MaxEqs slvs2MaxNodes slvs2MaxConsts at *
  obtain ⟨hNvEq, hMeEq, hNnEq, hNcEq, hNv64, _, hNn64, hNc64, _, hAlMe, hKmaxEq, hBRadEq, _,
    hWsLenRMat⟩ := kraw_hdr_setup hV hroF
  have hKmaxPos := kmax_bits_pos hV hroF
  have hBRadPos := boxRad_bits_pos hV hroF
  have ha8Me := slvs1Align8_div8_mul8 (4 * P.mEqs)
  let rowFin : Fin P.mEqs := ⟨rowBV.toNat, hrow⟩
  let mU32 := slvs1Align8 (4 * P.mEqs) / 8
  let wBRad := 8 + 2 * P.nNodes + P.nConsts + 2 * mU32 + P.nVars
  have hWsLenBRad : wBRad + P.mEqs ≤ ws.length := by dsimp only [wBRad, mU32] at *; omega
  let rowRadBits : BitVec 64 := ws.getD (wBRad + rowBV.toNat) 0#64
  let curRad : BitVec 64 := outWs.getD 4 0#64
  let newRadBV : BitVec 64 := f64MaxNonneg curRad rowRadBits
  have hNewRad := f64MaxNonneg_sound hR4F hR4S (hBRadPos rowFin).1 (hBRadPos rowFin).2
  have hLdRowRad := inBuf_load_u64 (k := wBRad + rowBV.toNat) (by omega)
    (by fperm hm : (array64 inPtr ws ⋆ _) m)
  have hStRad := store_array64 newRadBV (i := 4) (by omega)
    (by fperm hm : (array64 outPtr outWs ⋆ _) m)
  let outWs1 := outWs.set 4 newRadBV
  have houtL1 : outWs1.length = 6 := by rw [List.length_set, houtL]
  have hmOut1 : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆
      (array64 outPtr outWs1 ⋆ R)) (storeMem m i64 (outPtr + 32#64) newRadBV) := by
    have h := hStRad.2; fperm h
  sym => fsteps_nogrp; ftactic =>
  rename_i ldNv ldMe ldNn ldNc
  rw [show ldNv = BitVec.ofNat 32 P.nVars from (u32_hi_eq (k := 8 / 8) (by omega)).trans
        (by rw [hNvEq]),
    show ldMe = BitVec.ofNat 32 P.mEqs from (u32_lo_eq (k := 16 / 8) (by omega)).trans
        (by rw [hMeEq]),
    show ldNn = BitVec.ofNat 32 P.nNodes from (u32_hi_eq (k := 16 / 8) (by omega)).trans
        (by rw [hNnEq]),
    show ldNc = BitVec.ofNat 32 P.nConsts from (u32_lo_eq (k := 24 / 8) (by omega)).trans
        (by rw [hNcEq]),
    show ws[40 / 8]'(by omega) = ws.getD 5 0#64 by simp [List.getD, show 5 < ws.length by omega]]
  clear ldNv ldMe ldNn ldNc hNvEq hMeEq hNnEq hNcEq
  have hPRR : inPtr + (64 + 16 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
      8 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
      2 * (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) +
      8 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 8 * rowBV) =
      inPtr + BitVec.ofNat 64 (8 * (wBRad + rowBV.toNat)) := by
    rw [hNn64, hNc64, hAlMe, ← ha8Me, hNv64]
    congr 1; exact bv64_brad_off P.nNodes P.nConsts mU32 P.nVars rowBV
  rw [← hPRR] at hLdRowRad
  refine ⟨_, by simpa using hLdRowRad, ?_⟩; sym => fsteps_nogrp; ftactic =>
  rw [show outWs[32 / 8]'(by omega) = curRad by simp [curRad, houtL]]; clear hLdRowRad hPRR
  refine wp_max_nonneg_wr (off := 32#64) (by simpa using hStRad.1) ?_
  clear hm hStRad; sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hRowW _ _ _ X ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs,
    array64 outPtr outWs1 ⋆ R, hmOut1, hV, hroF, hLens, hrow,
    fun k => ⟨(hResOk k).1, (hResOk k).2.2⟩, fun tmpsW mW htLW _ hW0Ok hmW => ?_⟩
  let w0 := tmpsW.getD 0 indW
  obtain ⟨hZ30, hZ31, hZ32, hmZ3⟩ := scr_store_tmp_zero (k := 3) (by rw [htLW]; decide) hmW
  have htLZ3 : (tmpsW.set 3 zeroW).length = nTmp := by rw [List.length_set, htLW]
  obtain ⟨hZ40, hZ41, hZ42, hmZ4⟩ := scr_store_tmp_zero (k := 4) (by rw [htLZ3]; decide) hmZ3
  have htLZ4 : ((tmpsW.set 3 zeroW).set 4 zeroW).length = nTmp := by
    rw [List.length_set, htLZ3]
  clear hmW hmZ3 hmOut1; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ30, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ31, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ32, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ40, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ41, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ42, ?_⟩; sym => fsteps_nogrp; ftactic =>
  clear hZ30 hZ31 hZ32 hZ40 hZ41 hZ42
  floop_inv
    (inv := fun (col, ()) ml =>
      ∃ (tmps' : List Fb64Word) (eWs : Fin P.mEqs → Fb64Word),
        col.toNat ≤ P.mEqs ∧ tmps'.length = nTmp ∧
        tmps'.getD 0 indW = w0 ∧
        (tmps'.getD 3 indW).Wf ∧ (tmps'.getD 4 indW).Wf ∧
        (∀ c : Fin P.mEqs, c.val < col.toNat →
          ((eWs c).rad_m = indR →
            (tmps'.getD 3 indW).rad_m = indR) ∧
          ∀ (M : MatC P.mEqs P.mEqs),
            (∀ r c' : Fin P.mEqs,
              (jWs.getD (r.val * P.mEqs + c'.val) slvs2Fb64IndetWord).Encloses (M r c')) →
            (eWs c).Encloses
              ((if rowFin = c then (1 : CReal) else 0) -
                finSumC fun k => CReal.ofRat (P.rMat rowFin k) * M k c)) ∧
        ((tmps'.getD 3 indW).rad_m ≠ indR →
          (∀ c : Fin P.mEqs, c.val < col.toNat →
            (eWs c).rad_m ≠ indR ∧ 0 ≤ fb64AbsHiRat (eWs c) ∧
            (fb64ToKrawIv (eWs c)).absMax ≤ fb64AbsHiRat (eWs c)) ∧
          (tmps'.getD 3 indW).Encloses
            (CReal.ofRat (prefixSumRat (fun c => fb64AbsHiRat (eWs c)) col.toNat)) ∧
          (tmps'.getD 4 indW).Encloses
            (CReal.ofRat (prefixSumRat (fun c => fb64AbsHiRat (eWs c) * P.boxRad c) col.toNat))) ∧
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆
          (array64 outPtr outWs1 ⋆ R)) ml)
    (μ := fun (col, ()) => P.mEqs - col.toNat)
  · fjump
    refine ⟨_, fun _ => zeroW, Nat.zero_le _, htLZ4,
      by rw [getB_set_ne (by decide), getB_set_ne (by decide)],
      by rw [getB_set_ne (by decide),
         getB_set_eq (by rw [htLW]; decide)]; exact zeroW_wf,
      by rw [getB_set_eq (by rw [htLZ3]; decide)]; exact zeroW_wf,
      fun c hc => by change c.val < 0 at hc; omega,
      fun _ => ⟨fun c hc => by change c.val < 0 at hc; omega,
        by
          rw [getB_set_ne (by decide), getB_set_eq (by rw [htLW]; decide)]
          change zeroW.Encloses (CReal.ofRat (prefixSumRat _ 0))
          rw [prefixSumRat_zero, CReal.ofRat_zero]; exact zeroW_encloses_zero,
        by
          rw [getB_set_eq (by rw [htLZ3]; decide)]
          change zeroW.Encloses (CReal.ofRat (prefixSumRat _ 0))
          rw [prefixSumRat_zero, CReal.ofRat_zero]; exact zeroW_encloses_zero⟩, hmZ4⟩
  · rename_i ml ih tmps' eWs hcolLe htL' hT0 hW3Wf hW4Wf hEPre hFinPre hm'
    clear hmZ4
    sym =>
      fsteps_nogrp
      · ftactic => -- loop body: col < m_eqs
          have hcolLt : col.toNat < P.mEqs := by
            have hlt : col.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64 := by assumption
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
          let colFin : Fin P.mEqs := ⟨col.toNat, hcolLt⟩
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hRj _ _ _ X ⟨ws, P, tmps', valWs, resWs, dWs, jWs, v2fWs,
            array64 outPtr outWs1 ⋆ R, hm', hV, hroF, ⟨htL', hLens.2⟩, hrow, hcolLt,
            fun r c => (hJOk r c).1, fun tmpsR mR htLR hPresR hW5Ok hmR => ?_⟩
          clear hm'
          sym => fsteps_nogrp; ftactic =>
          refine wp_join0_state' (α := List Fb64Word)
            (Inv := fun tmpsB mB =>
              tmpsB.length = nTmp ∧
              (∀ t : Nat, t < 5 → tmpsB.getD t indW = tmps'.getD t indW) ∧
              (tmpsB.getD 6 indW).Wf ∧
              (∀ (M : MatC P.mEqs P.mEqs),
                (∀ r c' : Fin P.mEqs,
                  (jWs.getD (r.val * P.mEqs + c'.val) slvs2Fb64IndetWord).Encloses (M r c')) →
                (tmpsB.getD 6 indW).Encloses
                  ((if rowFin = colFin then (1 : CReal) else 0) -
                    finSumC fun k => CReal.ofRat (P.rMat rowFin k) * M k colFin)) ∧
              (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmpsB v2fWs valWs resWs dWs jWs ⋆
                (array64 outPtr outWs1 ⋆ R)) mB)
            (fun Jb hJb => ?_) (fun _ tmpsB mB ⟨htLB, hPresB, hW6Wf, hW6Enc, hmB⟩ => ?_)
          · sym =>
              fsteps_nogrp
              · ftactic => -- row == col
                  have hEqFin : rowFin = colFin := Fin.ext (congrArg BitVec.toNat (by assumption))
                  refine wp_scr_from_f64 hFromF64 htLR hmR (k := 7)
                    (hcont := fun w7 m7 htL7 hwf7 hw7F hm7' => ?_)
                  clear hmR
                  have hw7One : w7.Encloses (1 : CReal) := by
                    have h := hw7F f64_one_bits.1
                    change w7.Encloses (CReal.ofRat (f64BitsToRat 0x3FF0000000000000#64)) at h
                    rwa [f64_one_bits.2] at h
                  sym => fsteps_nogrp; ftactic =>
                  refine wp_scr_binop hSub htL7 (d := 6) (a := 7) (b := 5)
                    (getB_set_eq (by rw [htLR]; decide))
                    (getB_set_ne (by decide)) hwf7 hW5Ok.1 hm7'
                    (hcont := fun w6 m6 htL6 hwf6 hw6Sub hm6' => ?_)
                  clear hm7'; sym => fsteps_nogrp; ftactic =>
                  exact hJb _ m6 ⟨htL6,
                    fun t ht => by
                      rw [getB_set_ne (by omega), getB_set_ne (by omega)]
                      exact hPresR t ht,
                    by rw [getB_set_eq (by rw [htL7]; decide)]; exact hwf6,
                    fun M hM => by
                      rw [getB_set_eq (by rw [htL7]; decide), ite_eq_left hEqFin]
                      exact hw6Sub _ _ hw7One (hW5Ok.2 M hM), hm6'⟩
              · ftactic => -- row != col
                  have hNeFin : rowFin ≠ colFin := fun h => by
                    have hn : rowBV.toNat = col.toNat := congrArg (Fin.val (n := P.mEqs)) h
                    exact (by assumption : rowBV ≠ col) (BitVec.eq_of_toNat_eq hn)
                  refine wp_scr_neg hNeg htLR (d := 6) (a := 5) hW5Ok.1 hmR
                    (hcont := fun w6 m6 htL6 hwf6 hw6Neg hm6' => ?_)
                  clear hmR; sym => fsteps_nogrp; ftactic =>
                  exact hJb _ m6 ⟨htL6,
                    fun t ht => by rw [getB_set_ne (by omega)]; exact hPresR t ht,
                    by rw [getB_set_eq (by rw [htLR]; decide)]; exact hwf6,
                    fun M hM => by
                      rw [getB_set_eq (by rw [htLR]; decide), ite_eq_right hNeFin,
                        CReal.zero_sub]
                      exact hw6Neg _ (hW5Ok.2 M hM), hm6'⟩
          clear hmR
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_scr_abs_hi hAbsHi htLB (d := 7) (a := 6) hW6Wf hmB
                (hcont := fun w7 m7 htL7 hwf7 hInd7 hFin7 hm7' => ?_)
              clear hmB
              have hG7 : (tmpsB.set 7 w7).getD 7 indW = w7 :=
                getB_set_eq (by rw [htLB]; decide)
            fsteps_nogrp
            ftactic =>
              refine wp_scr_binop hAdd htL7 (d := 3) (a := 3) (b := 7)
                (by rw [getB_set_ne (by decide), hPresB 3 (by decide)]) hG7 hW3Wf hwf7
                hm7' (hcont := fun w3' m3 htL3 hwf3' hw3Add hm3' => ?_)
              clear hm7'
            fsteps_nogrp
            ftactic =>
              refine wp_scr_from_f64 hFromF64 htL3 hm3' (k := 8)
                (hcont := fun w8 m8 htL8 hwf8 hw8F hm8' => ?_)
              clear hm3'
              let colOff := 64 + 16 * (BitVec.ofNat 32 P.nNodes).setWidth 64 +
                8 * (BitVec.ofNat 32 P.nConsts).setWidth 64 +
                2 * (4 * (BitVec.ofNat 32 P.mEqs).setWidth 64 + 7 &&& ~~~7) +
                8 * (BitVec.ofNat 32 P.nVars).setWidth 64 + 8 * col
              have hColIdx : colOff.toNat / 8 = wBRad + col.toNat := by
                have hmU : mU32 ≤ 2048 := by dsimp only [mU32]; unfold slvs1Align8; omega
                have h1 : colOff = BitVec.ofNat 64 (8 * (wBRad + col.toNat)) := by
                  dsimp only [colOff]; rw [hNn64, hNc64, hAlMe, ← ha8Me, hNv64]
                  exact bv64_brad_off P.nNodes P.nConsts mU32 P.nVars col
                rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              have hw8Enc : w8.Encloses (CReal.ofRat (P.boxRad colFin)) := by
                have hWsCol : ws[colOff.toNat / 8]'(by omega) =
                    ws.getD (wBRad + col.toNat) 0#64 := by
                  simp only [hColIdx, List.getD, List.getElem?_eq_getElem
                    (show wBRad + col.toNat < ws.length by omega), Option.getD_some]
                change f64BitsIsFinite (ws[colOff.toNat / 8]'(by omega)) = true →
                  w8.Encloses (CReal.ofRat (f64BitsToRat (ws[colOff.toNat / 8]'(by omega))))
                  at hw8F
                rw [hWsCol] at hw8F; rw [hBRadEq colFin]; exact hw8F (hBRadPos colFin).1
            fsteps_nogrp
            ftactic =>
              refine wp_scr_binop hMul htL8 (d := 9) (a := 7) (b := 8)
                (by rw [getB_set_ne (by decide), getB_set_ne (by decide), hG7])
                (getB_set_eq (by rw [htL3]; decide)) hwf7 hwf8 hm8'
                (hcont := fun w9 m9 htL9 hwf9 hw9Mul hm9' => ?_)
              clear hm8'
            fsteps_nogrp
            ftactic =>
              refine wp_scr_binop hAdd htL9 (d := 4) (a := 4) (b := 9)
                (by rw [getB_set_ne (by decide), getB_set_ne (by decide),
                  getB_set_ne (by decide), getB_set_ne (by decide),
                  hPresB 4 (by decide)])
                (getB_set_eq (by rw [htL8]; decide)) hW4Wf hwf9 hm9'
                (hcont := fun w4' m4 htL4 hwf4' hw4Add hm4' => ?_)
              clear hm9'
            fsteps_nogrp
            · tactic => rw [bv64_add1_toNat (by omega)]; omega
            · tactic =>
                have hc1 := bv64_add1_toNat (x := col) (by omega)
                have hG0' : (((((tmpsB.set 7 w7).set 3 w3').set 8 w8).set 9 w9).set 4 w4').getD
                    0 slvs2Fb64IndetWord = w0 := by
                  rw [getB_set_ne (by decide), getB_set_ne (by decide),
                    getB_set_ne (by decide), getB_set_ne (by decide),
                    getB_set_ne (by decide), hPresB 0 (by decide), hT0]
                have hG3' : (((((tmpsB.set 7 w7).set 3 w3').set 8 w8).set 9 w9).set 4 w4').getD
                    3 slvs2Fb64IndetWord = w3' := by
                  rw [getB_set_ne (by decide), getB_set_ne (by decide),
                    getB_set_ne (by decide), getB_set_eq (by rw [htL7]; decide)]
                have hG4' : (((((tmpsB.set 7 w7).set 3 w3').set 8 w8).set 9 w9).set 4 w4').getD
                    4 slvs2Fb64IndetWord = w4' := getB_set_eq (by rw [htL9]; decide)
                have hStep := kraw_col_step_inv (rowFin := rowFin) (colFin := colFin)
                  hcolLe hEPre hFinPre hW6Enc hInd7 hFin7 hw3Add hw8Enc hw9Mul hw4Add
                refine ⟨_, _, by rw [hc1]; omega, htL4, hG0',
                  by rw [hG3']; exact hwf3', by rw [hG4']; exact hwf4',
                  by rw [hG3', hc1]; exact hStep.1,
                  by rw [hG3', hG4', hc1]; exact hStep.2, hm4'⟩
      · ftactic => -- loop exit: col == m_eqs
          have hcolEq : col.toNat = P.mEqs := by
            have hnot : ¬(col.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64) := by assumption
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
          let w3 := tmps'.getD 3 indW
          let w4 := tmps'.getD 4 indW
          have hErr1 : ∀ rc : BitVec 64, rc ≠ slvs1OkKrawczyk → rc ≠ slvs1OkResidual → rc ≠ 0#64 →
              Q (rc, ()) ml := fun rc h1 h2 h0 =>
            hQ rc tmps' outWs1 ml h1 h2 htL' houtL1
              (by simp [outWs1, List.getD, houtL]) (by simp [outWs1, List.getD, houtL])
              (by simp [outWs1, List.getD, houtL]) (by simp [outWs1, List.getD, houtL])
              (by fperm hm') (fun hz => absurd hz h0)
          have hRd3 := scr_read_tmp hm' (j := 3) (by rw [htL']; decide) hW3Wf
          sym =>
            fsteps_nogrp
            ftactic => refine ⟨_, by simpa using hRd3.2.1, ?_⟩
            fsteps_nogrp
            · tactic => exact hErr1 _ (by decide) (by decide) (by decide)
            ftactic =>
              have hw3Fin : w3.rad_m ≠ indR := by assumption
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hAbsBits _ _ _ X ⟨w3, _, hRd3, hm', fun krowBits _ hKrowOk => ?_⟩
              obtain ⟨hKrowFinOk, _⟩ := hKrowOk hw3Fin
            fsteps_nogrp
            · ftactic =>
                have hKrowF : f64BitsIsFinite krowBits = true := by
                  unfold f64BitsIsFinite f64ExpBits
                  exact decide_eq_true (by
                    have hlt : (krowBits >>> 52 &&& 2047).toNat < (2047 : BitVec 64).toNat :=
                      by assumption
                    exact hlt)
                obtain ⟨hKrowS, _, hU3LeKrow⟩ := hKrowFinOk hKrowF
                let curK : BitVec 64 := outWs.getD 3 0#64
                let newKBV : BitVec 64 := f64MaxNonneg curK krowBits
                have hNewK := f64MaxNonneg_sound hK3F hK3S hKrowF hKrowS
                have hStK := store_array64 newKBV (i := 3) (by omega)
                  (by fperm hm' : (array64 outPtr outWs1 ⋆ _) ml)
                let outWs2 := outWs1.set 3 newKBV
                have houtL2 : outWs2.length = 6 := by rw [List.length_set, houtL1]
                have hmOut2 : (array64 inPtr ws ⋆
                    Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆
                    (array64 outPtr outWs2 ⋆ R)) (storeMem ml i64 (outPtr + 24#64) newKBV) := by
                  have h := hStK.2; fperm h
                have hO := outWs_set43 houtL newRadBV newKBV
                have hErr2 : ∀ (rc : BitVec 64) (ts : List Fb64Word) (m2 : Mem 64),
                    rc ≠ slvs1OkKrawczyk → rc ≠ slvs1OkResidual → rc ≠ 0#64 →
                    ts.length = nTmp →
                    (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P ts v2fWs valWs resWs dWs jWs ⋆
                      (array64 outPtr outWs2 ⋆ R)) m2 → Q (rc, ()) m2 :=
                  fun rc ts m2 h1 h2 h0 htl hm2 =>
                    hQ rc ts outWs2 m2 h1 h2 htl houtL2 hO.2.2.2.2.1 hO.2.2.2.2.2.1
                      hO.2.2.2.2.2.2.1 hO.2.2.2.2.2.2.2.1 (by fperm hm2) (fun hz => absurd hz h0)
                rw [show outWs1[24 / 8]'(by omega) = curK by simp [outWs1, curK, houtL]]
                refine wp_max_nonneg_wr (off := 24#64) (by simpa using hStK.1) ?_
                have hPV := validInput_valid hV
                clear hm' hStK hErr1 hRd3 hV hLens hK3F hK3S hR4F hR4S hJOk hNv64 hNn64 hNc64
                  hAlMe ha8Me hWsLenRMat hWsLenBRad
                revert hmOut2
                generalize storeMem ml i64 (outPtr + 24#64) newKBV = mOut2
                intro hmOut2
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      exact hErr2 _ tmps' _ (by decide) (by decide) (by decide) htL' hmOut2
                  · tactic =>
                      exact hErr2 _ tmps' _ (by decide) (by decide) (by decide) htL' hmOut2
                  ftactic =>
                    have hNewKLeMax : f64BitsToRat newKBV ≤ P.kappaMax := by
                      have hKLe : f64BitsToRat krowBits ≤ P.kappaMax := by
                        rw [hKmaxEq]
                        exact (slvs_f64_nonneg_le_iff hKrowF hKrowS hKmaxPos.1 hKmaxPos.2).mp
                          (BitVec.le_def.mpr (Nat.le_of_not_lt (by assumption)))
                      rcases hNewK.2.2.2.2 with heq | heq
                      · exact heq.symm ▸ hK3Le
                      · exact heq.symm ▸ hKLe
                    have hRd0 := scr_read_tmp hmOut2 (j := 0) (by rw [htL']; decide)
                      (by rw [hT0]; exact hW0Ok.1)
                    rw [hT0, show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hRd0
                    have hRd4 := scr_read_tmp hmOut2 (j := 4) (by rw [htL']; decide) hW4Wf
                    refine ⟨_, by simpa using hRd0.2.1, ?_⟩
                  fsteps_nogrp
                  · tactic =>
                      exact hErr2 _ tmps' _ (by decide) (by decide) (by decide) htL' hmOut2
                  ftactic =>
                    have hw0Fin : w0.rad_m ≠ indR := by assumption
                    refine ⟨_, by simpa using hRd4.2.1, ?_⟩
                  fsteps_nogrp
                  · tactic =>
                      exact hErr2 _ tmps' _ (by decide) (by decide) (by decide) htL' hmOut2
                  ftactic =>
                    clear hRd0 hRd4
                    refine wp_kraw_box_check hFromF64 hAdd hSub hNonneg htL' hT0 rfl hW0Ok.1 hW4Wf
                      (hBRadPos rowFin).1 (hBRadEq rowFin) hmOut2
                      (fun ts m' htl hm' => hErr2 _ ts m' (by decide) (by decide) (by decide) htl
                        hm')
                      (fun ts m' w5 w6a w7a w6b w7b htl hm' hw5Enc hw6aAdd hw7aSub hnn1
                        hw6bSub hw7bSub hnn2 => ?_)
                    obtain ⟨hFinE, hFin3, hFin4⟩ := hFinPre hw3Fin
                    rw [hcolEq, prefixSumRat_full] at hFin3 hFin4
                    refine hQ 0#64 ts outWs2 m' (by decide) (by decide) htl houtL2 hO.2.2.2.2.1
                      hO.2.2.2.2.2.1 hO.2.2.2.2.2.2.1 hO.2.2.2.2.2.2.2.1 (by fperm hm')
                      (fun _ => ?_)
                    rw [hO.2.2.2.2.2.2.2.2.1, hO.2.2.2.2.2.2.2.2.2]
                    exact ⟨hNewK.1, hNewK.2.1, hNewK.2.2.1, hNewKLeMax,
                      hNewRad.1, hNewRad.2.1, hNewRad.2.2.1,
                      by rw [hBRadEq rowFin]; exact hNewRad.2.2.2.1,
                      krawRowWitness_of_nonneg hPV (fun k => (hResOk k).2.1) hw0Fin hW0Ok.2 hw3Fin
                        (fun c => (hEPre c (by omega)).2)
                        (fun c => ⟨(hFinE c (by omega)).1, (hFinE c (by omega)).2.2⟩)
                        hFin3 hFin4 (Rat.le_trans hU3LeKrow hNewK.2.2.2.1)
                        hw5Enc hw6aAdd hw7aSub hnn1 hw6bSub hw7bSub hnn2⟩
            · tactic => exact hErr1 _ (by decide) (by decide) (by decide)

/-! ## 5. `slvs2_krawczyk_verify_wp` (fn 32) -/

public theorem slvs2_krawczyk_verify_wp (Γ : Env)
    (hRowCheck : Γ.Has "slvs2_krawczyk_row_check" slvs2KrawczykRowCheckSpec) :
    ∀ xs m Q X, slvs2KrawczykVerifySpec xs m Q X →
      Func.wp Γ slvs2_krawczyk_verify.body xs m Q X := by
  dsimp [slvs2_krawczyk_verify]
  rintro ⟨inPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, houtL,
      hout3, hout4, hResOk, hJOk, hQ⟩
  unfold Func.wp slvs2_krawczyk_verify_body
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  have hme := (validInput_valid hV).hmEqs; unfold slvs2MaxEqs at hme
  have hMeEq : slvs1GetU32 ws 0 4 = P.mEqs := hE.2.2.2.2.1.symm
  have hWsLen8 : 8 ≤ ws.length := by dsimp only at hWB; omega
  clear hE hWB
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldMe
      have hldMe : ldMe = BitVec.ofNat 32 P.mEqs :=
        (u32_lo_eq (k := 16 / 8) (by omega)).trans (by rw [hMeEq])
      rw [hldMe]; clear ldMe hldMe hMeEq
      floop_inv
        (inv := fun (row, ()) ml =>
          ∃ (tmps' : List Fb64Word) (outWs' : List (BitVec 64)),
            row.toNat ≤ P.mEqs ∧ tmps'.length = nTmp ∧ outWs'.length = 6 ∧
            outWs'.getD 0 0#64 = outWs.getD 0 0#64 ∧
            outWs'.getD 1 0#64 = outWs.getD 1 0#64 ∧
            outWs'.getD 2 0#64 = outWs.getD 2 0#64 ∧
            outWs'.getD 5 0#64 = outWs.getD 5 0#64 ∧
            f64BitsIsFinite (outWs'.getD 3 0#64) = true ∧
            (outWs'.getD 3 0#64) >>> 63 = 0#64 ∧
            0 ≤ f64BitsToRat (outWs'.getD 3 0#64) ∧
            f64BitsToRat (outWs'.getD 3 0#64) ≤ P.kappaMax ∧
            f64BitsIsFinite (outWs'.getD 4 0#64) = true ∧
            (outWs'.getD 4 0#64) >>> 63 = 0#64 ∧
            (∀ r : Fin P.mEqs, r.val < row.toNat →
              P.boxRad r ≤ f64BitsToRat (outWs'.getD 4 0#64)) ∧
            (∀ r : Fin P.mEqs, r.val < row.toNat →
              Slvs2KrawRowWitness P resWs jWs r (f64BitsToRat (outWs'.getD 3 0#64))) ∧
            (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆
              array64 outPtr outWs' ⋆ R) ml)
        (μ := fun (row, ()) => P.mEqs - row.toNat)
      · fjump
        refine ⟨tmps, outWs, Nat.zero_le _, hLens.1, houtL, rfl, rfl, rfl, rfl,
          by rw [hout3]; decide, by rw [hout3]; decide,
          by rw [hout3, f64_zero_rat]; decide,
          by rw [hout3, f64_zero_rat]; exact (validInput_valid hV).hkappaMax.2.1,
          by rw [hout4]; decide, by rw [hout4]; decide,
          fun r hr => by change r.val < 0 at hr; omega,
          fun r hr => by change r.val < 0 at hr; omega, hm⟩
      · rename_i ih tmps' outWs' hrowLe htL' houtL' ho0 ho1 ho2 ho5 hKF hKS hKNN hKLe
          hRF hRS hRadPre hWitPre hm'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hrowLt : row.toNat < P.mEqs := by
                have hlt : row.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt; exact hlt
              have hLens' : Slvs2ScrLens P tmps' v2fWs valWs resWs dWs jWs := ⟨htL', hLens.2⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hRowCheck _ _ _ X ⟨ws, outWs', P, tmps', valWs, resWs, dWs, jWs, v2fWs, R,
                hm', hV, hroF, hLens', houtL', hKF, hKS, hKLe, hRF, hRS, hResOk, hJOk, hrowLt,
                fun rc tmps'' outWs'' m'' hrcNe1 hrcNe2 htL'' houtL''
                  ho0' ho1' ho2' ho5' hm'' hOk => ?_⟩
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ rc tmps'' outWs'' m'' hrcNe2 htL'' houtL''
                      (ho0'.trans ho0) (ho1'.trans ho1) (ho2'.trans ho2) (ho5'.trans ho5) hm''
                      (fun h1 => absurd h1 hrcNe1)
                · tactic => rw [bv64_add1_toNat (by omega)]; omega
                · tactic =>
                    have hrc0 : rc = 0#64 := by assumption
                    obtain ⟨hKF', hKS', hKMono, hKLe', hRF', hRS', hRMono, hRRow, hWitRow⟩ :=
                      hOk hrc0
                    have hr1 := bv64_add1_toNat (x := row) (by omega)
                    refine ⟨tmps'', outWs'', by rw [hr1]; omega, htL'', houtL'',
                      ho0'.trans ho0, ho1'.trans ho1, ho2'.trans ho2, ho5'.trans ho5,
                      hKF', hKS', Rat.le_trans hKNN hKMono, hKLe', hRF', hRS',
                      fun r hr => ?_, fun r hr => ?_, hm''⟩
                    · rw [hr1] at hr
                      by_cases hre : r.val = row.toNat
                      · have hrf : r = ⟨row.toNat, hrowLt⟩ := Fin.ext hre
                        rw [hrf]; exact hRRow
                      · exact Rat.le_trans (hRadPre r (by omega)) hRMono
                    · rw [hr1] at hr
                      by_cases hre : r.val = row.toNat
                      · have hrf : r = ⟨row.toNat, hrowLt⟩ := Fin.ext hre
                        rw [hrf]; exact hWitRow
                      · exact krawRowWitness_mono (hWitPre r (by omega)) hKMono
          · tactic =>
              have hrowEq : row.toNat = P.mEqs := by
                have hnot : ¬(row.toNat < P.mEqs % 2 ^ 32 % 2 ^ 64) := by assumption
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnot; omega
              exact hQ slvs1OkKrawczyk tmps' outWs' _ (by decide) htL' houtL' ho0 ho1 ho2 ho5 hm'
                (fun _ => ⟨hKF, hKS, hKNN, hKLe, hRF, hRS,
                  fun r => hRadPre r (by omega), fun r => hWitPre r (by omega)⟩)

#assert_std3 slvs2_krawczyk_row_w_wp
#assert_std3 slvs2_krawczyk_rj_wp
#assert_std3 slvs2_krawczyk_row_check_wp
#assert_std3 slvs2_krawczyk_verify_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2KrawWp
