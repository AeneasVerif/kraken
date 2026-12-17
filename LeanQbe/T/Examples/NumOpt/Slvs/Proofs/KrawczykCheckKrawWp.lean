/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2CheckHelpers
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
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
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckKrawWp`: Unified `SLVS1`/`SLVS2` Krawczyk & Neumann Loop WPs

Verifies all `4` Neumann contraction and centered Krawczyk verification functions for both
`SLVS1` and `SLVS2` (`krawczyk_row_w`, `krawczyk_rj`, `krawczyk_row_check`, `krawczyk_verify`)
from a single parametric proof (`0` `wp`-unfold, `0` `cutsat`, `0` legacy-ac, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers.Kit (bv64_align8_4x f64_one_bits
  fb64List_getD_set_self ofInt32_ofBytes_toBytes4 slvs1_valid_word_bounds u32_hi_eq u32_lo_eq)

/-! ## 1. Parametric Body Generation (`0` `.olean` bytes) & Private Join/Prefix/Scratch Helpers -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let rec substE (tmpFVar symFlagFVar : Lean.Expr) (e : Lean.Expr) : Lean.Expr :=
    if e.isAppOfArity ``OfNat.ofNat 3 then
      let args := e.getAppArgs
      if args[1]!.rawNatLit? == some 160 then tmpFVar else e
    else if e.isAppOfArity ``BitVec.ofNat 2 then
      let args := e.getAppArgs
      if args[0]!.rawNatLit? == some 64 && args[1]!.rawNatLit? == some 160 then tmpFVar else e
    else match e with
    | .lit (.strVal s) =>
      if s == "slvs1_krawczyk_row_w" || s == "slvs1_krawczyk_rj" ||
         s == "slvs1_krawczyk_row_check" then
        let s2 := "slvs2_" ++ (s.drop 6).toString
        mkApp4 (Lean.mkConst ``cond [.one]) (Lean.mkConst ``String)
          symFlagFVar (mkStrLit s2) (mkStrLit s)
      else e
    | .app f a => .app (substE tmpFVar symFlagFVar f) (substE tmpFVar symFlagFVar a)
    | .lam n t b bi =>
      .lam n (substE tmpFVar symFlagFVar t) (substE tmpFVar symFlagFVar b) bi
    | .letE n t v b nd =>
      .letE n (substE tmpFVar symFlagFVar t) (substE tmpFVar symFlagFVar v)
              (substE tmpFVar symFlagFVar b) nd
    | .mdata md b => .mdata md (substE tmpFVar symFlagFVar b)
    | .proj tn idx b => .proj tn idx (substE tmpFVar symFlagFVar b)
    | _ => e
  let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkRawNatLit 64)
  let boolTy := Lean.mkConst ``Bool
  let ns ← getCurrNamespace
  for (dstBase, srcName) in #[
    (`krawczyk_row_w_pbody, ``slvs1_krawczyk_row_w_body),
    (`krawczyk_rj_pbody, ``slvs1_krawczyk_rj_body),
    (`krawczyk_row_check_pbody, ``slvs1_krawczyk_row_check_body),
    (`krawczyk_verify_pbody, ``slvs1_krawczyk_verify_body)
  ] do
    let env ← getEnv
    let some ci := env.find? srcName | throwError "missing {srcName}"
    let some val := ci.value? | throwError "{srcName} has no value"
    let dstName := mkPrivateName env (ns ++ dstBase)
    let (ty, lam) ← liftTermElabM do
      Meta.withLocalDeclD `tmpBV bv64Ty fun tmpFVar =>
      Meta.withLocalDeclD `isV2Sym boolTy fun symFVar => do
        let body' := substE tmpFVar symFVar val
        let lam ← Meta.mkLambdaFVars #[tmpFVar, symFVar] body'
        let ty ← Meta.mkForallFVars #[tmpFVar, symFVar] ci.type
        c0ShareCommon (ty, lam)
    liftCoreM <| withoutExporting <| addDecl <| .defnDecl {
      name := dstName
      levelParams := ci.levelParams
      type := ty
      value := lam
      hints := ci.hints
      safety := .safe
    }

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
    have hj : j < n := Nat.lt_of_succ_le hk
    rw [prefixSumRat_succ f hj, prefixSumRat_succ g hj,
      ih (Nat.le_of_lt hj) (fun c hc => hfg c (Nat.lt_succ_of_lt hc)),
      hfg ⟨j, hj⟩ (Nat.lt_succ_self j)]

private theorem prefixSumRat_mono {n : Nat} {f g : Fin n → Rat} {k : Nat}
    (hk : k ≤ n) (hfg : ∀ c : Fin n, c.val < k → f c ≤ g c) :
    prefixSumRat f k ≤ prefixSumRat g k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ j ih =>
    have hj : j < n := Nat.lt_of_succ_le hk
    rw [prefixSumRat_succ f hj, prefixSumRat_succ g hj]
    have h1 := ih (Nat.le_of_lt hj) (fun c hc => hfg c (Nat.lt_succ_of_lt hc))
    have h2 := hfg ⟨j, hj⟩ (Nat.lt_succ_self j)
    grind

private theorem finSumRat_mono {n : Nat} {f g : Fin n → Rat}
    (hfg : ∀ c : Fin n, f c ≤ g c) : finSumRat f ≤ finSumRat g := by
  rw [← prefixSumRat_full f, ← prefixSumRat_full g]
  exact prefixSumRat_mono (Nat.le_refl n) (fun c _ => hfg c)

private theorem fb64_indet_of_encloses_all {w : Fb64Word}
    (hall : ∀ z : CReal, w.Encloses z) : w.rad_m = fb64IndetRad := by
  by_cases hind : w.rad_m = fb64IndetRad
  · exact hind
  · exfalso
    let hi : Rat := dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt
    have h := (hall (CReal.ofRat (hi + 1))).resolve_left hind
    have hle : hi + 1 ≤ hi := (CReal.ofRat_le_iff _ _).mp h.2
    grind

private theorem fb64_add_indet_left {wa wb w : Fb64Word}
    (ha : wa.rad_m = fb64IndetRad)
    (hadd : ∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x + y)) :
    w.rad_m = fb64IndetRad := by
  apply fb64_indet_of_encloses_all; intro z
  let y0 : CReal := CReal.ofRat (dyadicVal (wb.mid_m.toInt - Int.ofNat wb.rad_m.toNat) wb.exp.toInt)
  have h := hadd (z - y0) y0 (Or.inl ha) (fb64_encloses_endpoints wb).1
  rwa [show z - y0 + y0 = z by grind] at h

private theorem fb64_add_indet_right {wa wb w : Fb64Word}
    (hb : wb.rad_m = fb64IndetRad)
    (hadd : ∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x + y)) :
    w.rad_m = fb64IndetRad := by
  apply fb64_indet_of_encloses_all; intro z
  let x0 : CReal := CReal.ofRat (dyadicVal (wa.mid_m.toInt - Int.ofNat wa.rad_m.toNat) wa.exp.toInt)
  have h := hadd x0 (z - x0) (fb64_encloses_endpoints wa).1 (Or.inl hb)
  rwa [show x0 + (z - x0) = z by grind] at h

private def pOffVal (nTmp nv : Nat) : Nat := 16 * nTmp + slvs1Align8 (4 * nv)
private def pOffRes (nTmp nv nn : Nat) : Nat := pOffVal nTmp nv + 16 * nn
private def pOffD (nTmp nv me nn : Nat) : Nat := pOffRes nTmp nv nn + 16 * me
private def pOffJ (nTmp nv me nn : Nat) : Nat := pOffD nTmp nv me nn + 16 * nn

private def PScrMem (nTmp : Nat) (scrPtr : BitVec 64) (nv me nn : Nat) (ro : Bool)
    (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) : Mem 64 → Prop :=
  Fb64ArrayAt scrPtr tmps ⋆
  array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
  Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
  Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
  (if ro then emp
   else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
        Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs)

private theorem pScrMem_10_eq (scrPtr : BitVec 64) (P : Slvs1Problem)
    (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) :
    Slvs1ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs =
      PScrMem 10 scrPtr P.nVars P.mEqs P.nNodes P.resOnly tmps v2fWs valWs resWs dWs jWs := rfl

private theorem pScrMem_32_eq (scrPtr : BitVec 64) (P : Slvs2Problem)
    (tmps : List Fb64Word) (v2fWs : List (BitVec 32))
    (valWs resWs dWs jWs : List Fb64Word) :
    Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs =
      PScrMem 32 scrPtr P.nVars P.mEqs P.nNodes P.resOnly tmps v2fWs valWs resWs dWs jWs := by
  unfold Slvs2ScrMem PScrMem pOffJ pOffD pOffRes pOffVal
  simp only [slvs2Fb64ArrayAt_eq]; rfl

private theorem bv64_jmat_ptr_eq (nTmp : Nat) (p : BitVec 64) (nv me nn : Nat) (k col : BitVec 64) :
    p + BitVec.ofNat 64 (16 * nTmp) + BitVec.ofNat 64 (slvs1Align8 (4 * nv)) +
      2#64 * BitVec.ofNat 64 nn * 16#64 + BitVec.ofNat 64 me * 16#64 +
      (k * BitVec.ofNat 64 me + col) * 16#64 =
      p + BitVec.ofNat 64 (pOffJ nTmp nv me nn) +
        BitVec.ofNat 64 (16 * (k.toNat * me + col.toNat)) := by
  unfold pOffJ pOffD pOffRes pOffVal
  rw [BitVec.add_assoc p (BitVec.ofNat 64 (16 * nTmp)) _,
    BitVec.add_assoc p (BitVec.ofNat 64 (16 * nTmp) + _) _,
    BitVec.add_assoc p (BitVec.ofNat 64 (16 * nTmp) + _ + _) _]
  congr 1
  · congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  · apply BitVec.eq_of_toNat_eq; c0_grind

private theorem getB_set_ne {ws : List Fb64Word} {i j : Nat} {w : Fb64Word}
    (hne : j ≠ i) :
    (ws.set i w).getD j fb64IndetWord = ws.getD j fb64IndetWord := by
  unfold List.getD; rw [List.getElem?_set_ne (Ne.symm hne)]

private def pScrTail (nTmp : Nat) (scrPtr : BitVec 64) (nv me nn : Nat) (ro : Bool)
    (dWs jWs : List Fb64Word) : Mem 64 → Prop :=
  if ro then emp
  else Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs

private theorem p_scr_focus_tmp {nTmp : Nat} {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool} {tmps valWs resWs dWs jWs : List Fb64Word}
    {v2fWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro (tmps.set k w') v2fWs
          valWs resWs dWs jWs ⋆ R) m' := by
  unfold PScrMem at hm ⊢
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
    Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
    pScrTail nTmp scrPtr nv me nn ro dWs jWs ⋆ R
  have hm1 : (Fb64ArrayAt scrPtr tmps ⋆ rest) m := by dsimp only [rest, pScrTail]; fperm hm
  have hm2 := fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Fb64ArrayAt scrPtr (tmps.take k) ⋆
      Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Fb64ArrayAt scrPtr (tmps.set k w') ⋆ rest) m' := fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest, pScrTail] at hm3; fperm hm3

private theorem p_scr_read_tmp {nTmp : Nat} {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool} {tmps valWs resWs dWs jWs : List Fb64Word}
    {v2fWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m)
    (hj : j < tmps.length) (hwf : (tmps.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * j)) (tmps.getD j fb64IndetWord) := by
  unfold PScrMem at hm
  have hm' : (Fb64ArrayAt scrPtr tmps ⋆
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
       pScrTail nTmp scrPtr nv me nn ro dWs jWs ⋆ R)) m := by
    dsimp only [pScrTail]; fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

private theorem p_scr_read_res {nTmp : Nat} {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool} {tmps valWs resWs dWs jWs : List Fb64Word}
    {v2fWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m)
    (hj : j < resWs.length) (hwf : (resWs.getD j fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn) + BitVec.ofNat 64 (16 * j))
      (resWs.getD j fb64IndetWord) := by
  unfold PScrMem at hm
  have hm' : (Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
      (array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆
       array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
       pScrTail nTmp scrPtr nv me nn ro dWs jWs ⋆ R)) m := by
    dsimp only [pScrTail]; fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

private theorem p_scr_read_j {nTmp : Nat} {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool} {tmps valWs resWs dWs jWs : List Fb64Word}
    {v2fWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {j : Nat} (hroF : ro = false)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m)
    (hj : j < jWs.length) (hwf : (jWs.getD j fb64IndetWord).Wf) :
    Fb64Reads m
      (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn) + BitVec.ofNat 64 (16 * j))
      (jWs.getD j fb64IndetWord) := by
  unfold PScrMem at hm; simp only [hroF, Bool.false_eq_true, ↓reduceIte] at hm
  have hm' : (Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)) jWs ⋆
      (array64 inPtr ws ⋆ Fb64ArrayAt scrPtr tmps ⋆
       array (t := i32) (scrPtr + BitVec.ofNat 64 (16 * nTmp)) v2fWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffVal nTmp nv)) valWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)) resWs ⋆
       Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (pOffD nTmp nv me nn)) dWs ⋆ R)) m := by
    fperm hm
  exact fb64ArrayAt_reads hj hm' hwf

private theorem p_scr_store_tmp_zero {nTmp : Nat} {inPtr scrPtr : BitVec 64}
    {ws : List (BitVec 64)} {nv me nn : Nat} {ro : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    let p := scrPtr + BitVec.ofNat 64 (16 * k)
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i32 (p + 8#64) 0#32
    let m3 := storeMem m2 i32 (p + 12#64) 0#32
    storeOk m i64 p ∧ storeOk m1 i32 (p + 8#64) ∧ storeOk m2 i32 (p + 12#64) ∧
    (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro (tmps.set k zeroW) v2fWs
      valWs resWs dWs jWs ⋆ R) m3 := by
  obtain ⟨F, hS, hU⟩ := p_scr_focus_tmp hk hm
  obtain ⟨h0, h1, h2, hm3⟩ := fb64Slot_store zeroW hS
  exact ⟨h0, h1, h2, hU zeroW _ hm3⟩

/-! ### Parametric Compact Scratch-Slot Call Combinators (`tmp[0..9]`, `10 ≤ nTmp`) -/

private theorem wp_scr_from_f64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {nTmp : Nat} {inPtr scrPtr pDst bits : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} {cont : Tup Val [] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (htL : tmps.length = nTmp) (hk : k < nTmp)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hp : pDst = scrPtr + BitVec.ofNat 64 (16 * k) := by rfl)
    (hcont : ∀ (w : Fb64Word) (m' : Mem 64),
      (tmps.set k w).length = nTmp → w.Wf →
      (f64BitsIsFinite bits = true → w.Encloses (CReal.ofRat (f64BitsToRat bits))) →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro (tmps.set k w) v2fWs
        valWs resWs dWs jWs ⋆ R) m' → wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) "brep_fb64_from_f64_bits"
      (Arg.var pDst, Arg.var bits, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hp]
  obtain ⟨F, hS, hU⟩ := p_scr_focus_tmp (k := k) (htL ▸ hk) hm
  exact hFn _ m _ X ⟨F, hS, fun w m' hwf hF _ hm' =>
    hcont w m' (by rw [List.length_set, htL]) hwf hF (hU w m' hm')⟩

private def fb64BinSpec (op : CReal → CReal → CReal) : Spec [i64, i64, i64] [] :=
  fun (resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (wa wb : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ Fb64Reads m bPtr wb ∧ (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (op x y)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

private theorem wp_scr_binop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {name : Sym} {op : CReal → CReal → CReal}
    {nTmp : Nat} {inPtr scrPtr pDst pA pB : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {d a b : Nat} {wa wb : Fb64Word}
    {cont : Tup Val [] → Expr Val Cont rs}
    (hFn : Γ.Has name (fb64BinSpec op)) (htL : tmps.length = nTmp)
    (hd : d < nTmp) (ha : a < nTmp) (hb : b < nTmp)
    (hGa : tmps.getD a fb64IndetWord = wa) (hGb : tmps.getD b fb64IndetWord = wb)
    (hwa : wa.Wf) (hwb : wb.Wf)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hpD : pDst = scrPtr + BitVec.ofNat 64 (16 * d) := by rfl)
    (hpA : pA = scrPtr + BitVec.ofNat 64 (16 * a) := by rfl)
    (hpB : pB = scrPtr + BitVec.ofNat 64 (16 * b) := by rfl)
    (hcont : ∀ (w : Fb64Word) (m' : Mem 64),
      (tmps.set d w).length = nTmp → w.Wf →
      (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (op x y)) →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro (tmps.set d w) v2fWs
        valWs resWs dWs jWs ⋆ R) m' → wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) name
      (Arg.var pDst, Arg.var pA, Arg.var pB, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hpD, hpA, hpB]
  have hRa := p_scr_read_tmp hm (j := a) (htL ▸ ha) (by rw [hGa]; exact hwa)
  have hRb := p_scr_read_tmp hm (j := b) (htL ▸ hb) (by rw [hGb]; exact hwb)
  rw [hGa] at hRa; rw [hGb] at hRb
  obtain ⟨F, hS, hU⟩ := p_scr_focus_tmp (k := d) (htL ▸ hd) hm
  exact hFn _ m _ X ⟨_, _, F, hRa, hRb, hS, fun w m' hwf hop hm' =>
    hcont w m' (by rw [List.length_set, htL]) hwf hop (hU w m' hm')⟩

private theorem wp_scr_neg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {nTmp : Nat} {inPtr scrPtr pDst pA : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {d a : Nat} {cont : Tup Val [] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_fb64_neg" brepFb64NegSpec) (htL : tmps.length = nTmp)
    (hd : d < nTmp) (ha : a < nTmp) (hwa : (tmps.getD a fb64IndetWord).Wf)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hpD : pDst = scrPtr + BitVec.ofNat 64 (16 * d) := by rfl)
    (hpA : pA = scrPtr + BitVec.ofNat 64 (16 * a) := by rfl)
    (hcont : ∀ (w : Fb64Word) (m' : Mem 64),
      (tmps.set d w).length = nTmp → w.Wf →
      (∀ x : CReal, (tmps.getD a fb64IndetWord).Encloses x → w.Encloses (-x)) →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro (tmps.set d w) v2fWs
        valWs resWs dWs jWs ⋆ R) m' → wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) "brep_fb64_neg"
      (Arg.var pDst, Arg.var pA, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hpD, hpA]
  have hRa := p_scr_read_tmp hm (j := a) (htL ▸ ha) hwa
  obtain ⟨F, hS, hU⟩ := p_scr_focus_tmp (k := d) (htL ▸ hd) hm
  exact hFn _ m _ X ⟨_, F, hRa, hS, fun w m' hwf hneg hm' =>
    hcont w m' (by rw [List.length_set, htL]) hwf hneg (hU w m' hm')⟩

private theorem wp_scr_abs_hi {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {nTmp : Nat} {inPtr scrPtr pDst pA : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {d a : Nat} {cont : Tup Val [] → Expr Val Cont rs}
    (hFn : Γ.Has "slvs_ball_abs_hi" slvsBallAbsHiSpec) (htL : tmps.length = nTmp)
    (hd : d < nTmp) (ha : a < nTmp) (hwa : (tmps.getD a fb64IndetWord).Wf)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hpD : pDst = scrPtr + BitVec.ofNat 64 (16 * d) := by rfl)
    (hpA : pA = scrPtr + BitVec.ofNat 64 (16 * a) := by rfl)
    (hcont : ∀ (w : Fb64Word) (m' : Mem 64),
      let wa := tmps.getD a fb64IndetWord
      (tmps.set d w).length = nTmp → w.Wf →
      (wa.rad_m = fb64IndetRad → w.rad_m = fb64IndetRad) →
      (wa.rad_m ≠ fb64IndetRad →
        let U := dyadicVal (Int.ofNat (wa.mid_m.toInt.natAbs + wa.rad_m.toNat)) wa.exp.toInt
        0 ≤ U ∧ (fb64ToKrawIv wa).absMax ≤ U ∧
        (∀ x : CReal, wa.Encloses x → CReal.ofRat (-U) ≤ x ∧ x ≤ CReal.ofRat U) ∧
        w.Encloses (CReal.ofRat U)) →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro (tmps.set d w) v2fWs
        valWs resWs dWs jWs ⋆ R) m' → wp Γ Q X (cont ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) "slvs_ball_abs_hi"
      (Arg.var pDst, Arg.var pA, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hpD, hpA]
  have hRa := p_scr_read_tmp hm (j := a) (htL ▸ ha) hwa
  obtain ⟨F, hS, hU⟩ := p_scr_focus_tmp (k := d) (htL ▸ hd) hm
  exact hFn _ m _ X ⟨_, F, hRa, hS, fun w m' hwf hI hF hm' =>
    hcont w m' (by rw [List.length_set, htL]) hwf hI hF (hU w m' hm')⟩

private theorem wp_scr_nonneg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {nTmp : Nat} {inPtr scrPtr pA : BitVec 64} {ws : List (BitVec 64)}
    {nv me nn : Nat} {ro : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {a : Nat} {wa : Fb64Word}
    {cont : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "slvs_ball_nonneg" slvsBallNonnegSpec) (htL : tmps.length = nTmp)
    (ha : a < nTmp) (hGa : tmps.getD a fb64IndetWord = wa) (hwa : wa.Wf)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hpA : pA = scrPtr + BitVec.ofNat 64 (16 * a) := by rfl)
    (hcont : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ x : CReal, wa.Encloses x → (0 : CReal) ≤ x) →
      wp Γ Q X (cont (rc, ())) m) :
    wp Γ Q X (.call (as := [i64]) "slvs_ball_nonneg" (Arg.var pA, PUnit.unit) cont) m := by
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hpA]
  have hRa := p_scr_read_tmp hm (j := a) (htL ▸ ha) (by rw [hGa]; exact hwa)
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

private def fb64AbsHiRat (w : Fb64Word) : Rat :=
  dyadicVal (Int.ofNat (w.mid_m.toInt.natAbs + w.rad_m.toNat)) w.exp.toInt

private def mkTmpAddr {rs : List Ty} (scrPtr k : BitVec 64)
    (f : BitVec 64 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := .mul i64, args := (Arg.imm k, Arg.imm 16, PUnit.unit) }
    fun a =>
  .let_ { sig := [i64, i64], code := .add i64,
          args := (Arg.var scrPtr, Arg.var a.fst, PUnit.unit) } fun b => f b.fst

private theorem lt10_of_le {k nTmp : Nat} (hk : k < 10) (h10 : 10 ≤ nTmp) : k < nTmp :=
  Nat.lt_of_lt_of_le hk h10

private theorem lt_of_le_ne {a b : Nat} (hle : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hle) hne

private theorem wp_kraw_box_check {Γ : Env} {Q : Post [i64]} {X : XPost}
    {nTmp : Nat} (hnTmp10 : 10 ≤ nTmp)
    {inPtr scrPtr radBits : BitVec 64} {ws : List (BitVec 64)} {nv me nn : Nat} {ro : Bool}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w0 w4 : Fb64Word} {rRat : Rat}
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvsBallNonnegSpec)
    (htL : tmps.length = nTmp)
    (hT0 : tmps.getD 0 fb64IndetWord = w0) (hT4 : tmps.getD 4 fb64IndetWord = w4)
    (hw0Wf : w0.Wf) (hw4Wf : w4.Wf)
    (hrFin : f64BitsIsFinite radBits = true) (hrEq : rRat = f64BitsToRat radBits)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hErr : ∀ (ts : List Fb64Word) (m' : Mem 64), ts.length = nTmp →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro ts v2fWs valWs resWs dWs jWs ⋆ R) m' →
      Q (6#64, ()) m')
    (hOk : ∀ (ts : List Fb64Word) (m' : Mem 64) (w5 w6a w7a w6b w7b : Fb64Word),
      ts.length = nTmp →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn ro ts v2fWs valWs resWs dWs jWs ⋆ R) m' →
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
  have ht0 := lt10_of_le (by decide : 0 < 10) hnTmp10
  have ht4 := lt10_of_le (by decide : 4 < 10) hnTmp10
  have ht5 := lt10_of_le (by decide : 5 < 10) hnTmp10
  have ht6 := lt10_of_le (by decide : 6 < 10) hnTmp10
  have ht7 := lt10_of_le (by decide : 7 < 10) hnTmp10
  refine wp_scr_from_f64 hFromF64 htL ht5 hm
    (hcont := fun w5 m5 htL5 hwf5 hw5F hm5' => ?_)
  have hw5Enc : w5.Encloses (CReal.ofRat rRat) := by rw [hrEq]; exact hw5F hrFin
  have hG4a : (tmps.set 5 w5).getD 4 fb64IndetWord = w4 := by rw [getB_set_ne (by decide), hT4]
  have hG0a : (tmps.set 5 w5).getD 0 fb64IndetWord = w0 := by rw [getB_set_ne (by decide), hT0]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_scr_binop hAdd htL5 ht6 ht4 ht0 hG4a hG0a hw4Wf hw0Wf hm5'
        (hpB := (BitVec.add_zero _).symm)
        (hcont := fun w6a m6a htL6a hwf6a hw6aAdd hm6a' => ?_)
      clear hm5'
      have hG5a : ((tmps.set 5 w5).set 6 w6a).getD 5 fb64IndetWord = w5 := by
        rw [getB_set_ne (by decide), fb64List_getD_set_self (htL ▸ ht5)]
    fsteps_nogrp
    ftactic =>
      refine wp_scr_binop hSub htL6a ht7 ht5 ht6 hG5a
        (fb64List_getD_set_self (htL5 ▸ ht6)) hwf5 hwf6a hm6a'
        (hcont := fun w7a m7a htL7a hwf7a hw7aSub hm7a' => ?_)
      clear hm6a'
    fsteps_nogrp
    ftactic =>
      refine wp_scr_nonneg hNonneg htL7a ht7
        (fb64List_getD_set_self (htL6a ▸ ht7)) hwf7a hm7a'
        (hcont := fun nn1 hnn1C hnn1Ok => ?_)
    fsteps_nogrp
    · tactic => exact hErr _ _ htL7a hm7a'
    ftactic =>
      have hnn1Eq : nn1 = 1#64 := hnn1C.resolve_left (by assumption)
      refine wp_scr_binop hSub htL7a ht6 ht4 ht0
        (by rw [getB_set_ne (by decide), getB_set_ne (by decide), hG4a])
        (by rw [getB_set_ne (by decide), getB_set_ne (by decide), hG0a])
        hw4Wf hw0Wf hm7a' (hpB := (BitVec.add_zero _).symm)
        (hcont := fun w6b m6b htL6b hwf6b hw6bSub hm6b' => ?_)
      clear hm7a'
    fsteps_nogrp
    ftactic =>
      refine wp_scr_binop hSub htL6b ht7 ht5 ht6
        (by rw [getB_set_ne (by decide), getB_set_ne (by decide), hG5a])
        (fb64List_getD_set_self (htL7a ▸ ht6)) hwf5 hwf6b hm6b'
        (hcont := fun w7b m7b htL7b hwf7b hw7bSub hm7b' => ?_)
      clear hm6b'
    fsteps_nogrp
    ftactic =>
      refine wp_scr_nonneg hNonneg htL7b ht7
        (fb64List_getD_set_self (htL6b ▸ ht7)) hwf7b hm7b'
        (hcont := fun nn2 hnn2C hnn2Ok => ?_)
    fsteps_nogrp
    · tactic => exact hErr _ _ htL7b hm7b'
    tactic =>
      have hnn2Eq : nn2 = 1#64 := hnn2C.resolve_left (by assumption)
      exact hOk _ _ w5 w6a w7a w6b w7b htL7b hm7b' hw5Enc hw6aAdd hw7aSub
        (hnn1Ok hnn1Eq) hw6bSub hw7bSub (hnn2Ok hnn2Eq)

private def PKrawRowWitness (nv me : Nat) (boxIv0 : Fin nv → KrawIv)
    (fEq : VecC nv → Fin me → CReal) (rMat : Fin me → Fin me → Rat)
    (boxRad : Fin me → Rat) (resWs jWs : List Fb64Word)
    (row : Fin me) (kappaCap : Rat) : Prop :=
  ∃ (wIv : KrawIv) (eRow : Fin me → KrawIv),
    (∀ (x : VecC nv), (∀ k : Fin nv, CReal.inIv (x k) (boxIv0 k)) →
      CReal.inIv (finSumC fun k => CReal.ofRat (rMat row k) * fEq x k) wIv) ∧
    (∀ (M : MatC me me),
      (∀ r c : Fin me,
        CReal.inIv (M r c) (fb64ToKrawIv (jWs.getD (r.val * me + c.val) fb64IndetWord))) →
      ∀ col : Fin me,
        CReal.inIv
          ((if row = col then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (rMat row k) * M k col)
          (eRow col)) ∧
    finSumRat (fun col => (eRow col).absMax) ≤ kappaCap ∧
    wIv.hi + finSumRat (fun col => (eRow col).absMax * boxRad col) ≤ boxRad row ∧
    -wIv.lo + finSumRat (fun col => (eRow col).absMax * boxRad col) ≤ boxRad row ∧
    (∀ k : Fin me, (resWs.getD k.val fb64IndetWord).rad_m ≠ fb64IndetRad)

private theorem pKrawRowWitness_mono {nv me : Nat} {boxIv0 : Fin nv → KrawIv}
    {fEq : VecC nv → Fin me → CReal} {rMat : Fin me → Fin me → Rat}
    {boxRad : Fin me → Rat} {resWs jWs : List Fb64Word}
    {row : Fin me} {k1 k2 : Rat}
    (h : PKrawRowWitness nv me boxIv0 fEq rMat boxRad resWs jWs row k1) (hle : k1 ≤ k2) :
    PKrawRowWitness nv me boxIv0 fEq rMat boxRad resWs jWs row k2 := by
  obtain ⟨wIv, eRow, hw, he, hk, hhi, hlo, hres⟩ := h
  exact ⟨wIv, eRow, hw, he, Rat.le_trans hk hle, hhi, hlo, hres⟩

private theorem kraw_col_step_inv {me : Nat} {rMat : Fin me → Fin me → Rat}
    {boxRad : Fin me → Rat} {rowFin colFin : Fin me}
    {jWs : List Fb64Word} {eWs : Fin me → Fb64Word}
    {w3 w4 w6 w7 w8 w9 w3' w4' : Fb64Word}
    (hcolLe : colFin.val ≤ me)
    (hEPre : ∀ c : Fin me, c.val < colFin.val →
      ((eWs c).rad_m = fb64IndetRad → w3.rad_m = fb64IndetRad) ∧
      ∀ (M : MatC me me),
        (∀ r c' : Fin me,
          (jWs.getD (r.val * me + c'.val) fb64IndetWord).Encloses (M r c')) →
        (eWs c).Encloses
          ((if rowFin = c then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (rMat rowFin k) * M k c))
    (hFinPre : w3.rad_m ≠ fb64IndetRad →
      (∀ c : Fin me, c.val < colFin.val →
        (eWs c).rad_m ≠ fb64IndetRad ∧ 0 ≤ fb64AbsHiRat (eWs c) ∧
        (fb64ToKrawIv (eWs c)).absMax ≤ fb64AbsHiRat (eWs c)) ∧
      w3.Encloses (CReal.ofRat (prefixSumRat (fun c => fb64AbsHiRat (eWs c)) colFin.val)) ∧
      w4.Encloses (CReal.ofRat
        (prefixSumRat (fun c => fb64AbsHiRat (eWs c) * boxRad c) colFin.val)))
    (hW6Enc : ∀ (M : MatC me me),
      (∀ r c' : Fin me,
        (jWs.getD (r.val * me + c'.val) fb64IndetWord).Encloses (M r c')) →
      w6.Encloses
        ((if rowFin = colFin then (1 : CReal) else 0) -
          finSumC fun k => CReal.ofRat (rMat rowFin k) * M k colFin))
    (hInd7 : w6.rad_m = fb64IndetRad → w7.rad_m = fb64IndetRad)
    (hFin7 : w6.rad_m ≠ fb64IndetRad →
      0 ≤ fb64AbsHiRat w6 ∧ (fb64ToKrawIv w6).absMax ≤ fb64AbsHiRat w6 ∧
      (∀ x : CReal, w6.Encloses x →
        CReal.ofRat (-fb64AbsHiRat w6) ≤ x ∧ x ≤ CReal.ofRat (fb64AbsHiRat w6)) ∧
      w7.Encloses (CReal.ofRat (fb64AbsHiRat w6)))
    (hw3Add : ∀ x y : CReal, w3.Encloses x → w7.Encloses y → w3'.Encloses (x + y))
    (hw8Enc : w8.Encloses (CReal.ofRat (boxRad colFin)))
    (hw9Mul : ∀ x y : CReal, w7.Encloses x → w8.Encloses y → w9.Encloses (x * y))
    (hw4Add : ∀ x y : CReal, w4.Encloses x → w9.Encloses y → w4'.Encloses (x + y)) :
    let eWs' : Fin me → Fb64Word := fun c => if c.val = colFin.val then w6 else eWs c
    (∀ c : Fin me, c.val < colFin.val + 1 →
      ((eWs' c).rad_m = fb64IndetRad → w3'.rad_m = fb64IndetRad) ∧
      ∀ (M : MatC me me),
        (∀ r c' : Fin me,
          (jWs.getD (r.val * me + c'.val) fb64IndetWord).Encloses (M r c')) →
        (eWs' c).Encloses
          ((if rowFin = c then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (rMat rowFin k) * M k c)) ∧
    (w3'.rad_m ≠ fb64IndetRad →
      (∀ c : Fin me, c.val < colFin.val + 1 →
        (eWs' c).rad_m ≠ fb64IndetRad ∧ 0 ≤ fb64AbsHiRat (eWs' c) ∧
        (fb64ToKrawIv (eWs' c)).absMax ≤ fb64AbsHiRat (eWs' c)) ∧
      w3'.Encloses (CReal.ofRat (prefixSumRat (fun c => fb64AbsHiRat (eWs' c)) (colFin.val + 1))) ∧
      w4'.Encloses (CReal.ofRat
        (prefixSumRat (fun c => fb64AbsHiRat (eWs' c) * boxRad c) (colFin.val + 1)))) := by
  intro eWs'
  refine ⟨fun c hc => ?_, fun hw3'Fin => ?_⟩
  · by_cases hce : c.val = colFin.val
    · have hcf : c = colFin := Fin.ext hce; subst hcf
      dsimp only [eWs']; rw [ite_eq_left rfl]
      exact ⟨fun hind => fb64_add_indet_right (hInd7 hind) hw3Add, hW6Enc⟩
    · dsimp only [eWs']; rw [ite_eq_right hce]; have hp := hEPre c (lt_of_le_ne hc hce)
      exact ⟨fun hind => fb64_add_indet_left (hp.1 hind) hw3Add, hp.2⟩
  · have hw3Fin : w3.rad_m ≠ fb64IndetRad := fun h => hw3'Fin (fb64_add_indet_left h hw3Add)
    have hw6Fin : w6.rad_m ≠ fb64IndetRad :=
      fun h => hw3'Fin (fb64_add_indet_right (hInd7 h) hw3Add)
    obtain ⟨hPreE, hPre3, hPre4⟩ := hFinPre hw3Fin
    obtain ⟨hU6NN, hAbs6Le, _, hw7Enc⟩ := hFin7 hw6Fin
    have hU'eq : ∀ c : Fin me, c.val < colFin.val →
        fb64AbsHiRat (eWs' c) = fb64AbsHiRat (eWs c) := by
      intro c hc; dsimp only [eWs']; rw [ite_eq_right (Nat.ne_of_lt hc)]
    have hU'col : fb64AbsHiRat (eWs' colFin) = fb64AbsHiRat w6 := by
      dsimp only [eWs']; rw [ite_eq_left rfl]
    refine ⟨fun c hc => ?_, ?_, ?_⟩
    · by_cases hce : c.val = colFin.val
      · have hcf : c = colFin := Fin.ext hce; subst hcf; dsimp only [eWs']
        rw [ite_eq_left rfl]; exact ⟨hw6Fin, hU6NN, hAbs6Le⟩
      · dsimp only [eWs']; rw [ite_eq_right hce]; exact hPreE c (lt_of_le_ne hc hce)
    · rw [prefixSumRat_succ _ colFin.isLt, prefixSumRat_congr hcolLe hU'eq]
      change w3'.Encloses (CReal.ofRat (prefixSumRat _ colFin.val + fb64AbsHiRat (eWs' colFin)))
      rw [hU'col, CReal.ofRat_add]
      exact hw3Add _ _ hPre3 hw7Enc
    · rw [prefixSumRat_succ _ colFin.isLt,
        prefixSumRat_congr (g := fun c => fb64AbsHiRat (eWs c) * boxRad c) hcolLe
          (fun c hc => congrArg (· * boxRad c) (hU'eq c hc))]
      change w4'.Encloses (CReal.ofRat
        (prefixSumRat (fun c => fb64AbsHiRat (eWs c) * boxRad c) colFin.val +
          fb64AbsHiRat (eWs' colFin) * boxRad colFin))
      rw [hU'col, CReal.ofRat_add, CReal.ofRat_mul]
      exact hw4Add _ _ hPre4 (hw9Mul _ _ hw7Enc hw8Enc)

private theorem krawRowWitness_of_nonneg {nv me : Nat} {boxIv0 : Fin nv → KrawIv}
    {fEq : VecC nv → Fin me → CReal} {rMat : Fin me → Fin me → Rat}
    {boxRad : Fin me → Rat} (hboxRadNN : ∀ c : Fin me, 0 ≤ boxRad c)
    {resWs jWs : List Fb64Word} {rowFin : Fin me}
    {w0 w3 w4 w5 w6a w7a w6b w7b : Fb64Word}
    {eWs : Fin me → Fb64Word} {kBits : Rat}
    (hResFin : ∀ k : Fin me, (resWs.getD k.val fb64IndetWord).rad_m ≠ fb64IndetRad)
    (hw0Fin : w0.rad_m ≠ fb64IndetRad)
    (hw0Enc : ∀ (x : VecC nv), (∀ j : Fin nv, CReal.inIv (x j) (boxIv0 j)) →
      w0.Encloses (finSumC fun k => CReal.ofRat (rMat rowFin k) * fEq x k))
    (hw3Fin : w3.rad_m ≠ fb64IndetRad)
    (hEEncl : ∀ c : Fin me,
      ∀ (M : MatC me me),
        (∀ r c' : Fin me,
          (jWs.getD (r.val * me + c'.val) fb64IndetWord).Encloses (M r c')) →
        (eWs c).Encloses
          ((if rowFin = c then (1 : CReal) else 0) -
            finSumC fun k => CReal.ofRat (rMat rowFin k) * M k c))
    (hEFin : ∀ c : Fin me,
      (eWs c).rad_m ≠ fb64IndetRad ∧ (fb64ToKrawIv (eWs c)).absMax ≤ fb64AbsHiRat (eWs c))
    (hw3Enc : w3.Encloses (CReal.ofRat (finSumRat fun c => fb64AbsHiRat (eWs c))))
    (hw4Enc : w4.Encloses (CReal.ofRat (finSumRat fun c => fb64AbsHiRat (eWs c) * boxRad c)))
    (hU3Le : fb64AbsHiRat w3 ≤ kBits)
    (hw5Enc : w5.Encloses (CReal.ofRat (boxRad rowFin)))
    (hw6aAdd : ∀ x y : CReal, w4.Encloses x → w0.Encloses y → w6a.Encloses (x + y))
    (hw7aSub : ∀ x y : CReal, w5.Encloses x → w6a.Encloses y → w7a.Encloses (x - y))
    (hnn1 : ∀ x : CReal, w7a.Encloses x → (0 : CReal) ≤ x)
    (hw6bSub : ∀ x y : CReal, w4.Encloses x → w0.Encloses y → w6b.Encloses (x - y))
    (hw7bSub : ∀ x y : CReal, w5.Encloses x → w6b.Encloses y → w7b.Encloses (x - y))
    (hnn2 : ∀ x : CReal, w7b.Encloses x → (0 : CReal) ≤ x) :
    PKrawRowWitness nv me boxIv0 fEq rMat boxRad resWs jWs rowFin kBits := by
  let pertU : Rat := finSumRat fun c => fb64AbsHiRat (eWs c) * boxRad c
  have hHiC := hnn1 _ (hw7aSub _ _ hw5Enc (hw6aAdd _ _ hw4Enc (fb64_encloses_endpoints w0).2))
  rw [← CReal.ofRat_add, ← CReal.ofRat_sub] at hHiC
  have hHi0 : (0 : Rat) ≤ boxRad rowFin - (pertU + (fb64ToKrawIv w0).hi) :=
    (CReal.ofRat_le_iff 0 _).mp hHiC
  have hHiR : (fb64ToKrawIv w0).hi + pertU ≤ boxRad rowFin := by
    clear hResFin hw0Fin hw0Enc hw3Fin hEEncl hEFin hw3Enc hw4Enc hU3Le hw5Enc
      hw6aAdd hw7aSub hnn1 hw6bSub hw7bSub hnn2 hHiC; grind
  have hLoC := hnn2 _ (hw7bSub _ _ hw5Enc (hw6bSub _ _ hw4Enc (fb64_encloses_endpoints w0).1))
  rw [← CReal.ofRat_sub, ← CReal.ofRat_sub] at hLoC
  have hLo0 : (0 : Rat) ≤ boxRad rowFin - (pertU - (fb64ToKrawIv w0).lo) :=
    (CReal.ofRat_le_iff 0 _).mp hLoC
  have hLoR : -(fb64ToKrawIv w0).lo + pertU ≤ boxRad rowFin := by
    clear hResFin hw0Fin hw0Enc hw3Fin hEEncl hEFin hw3Enc hw4Enc hU3Le hw5Enc
      hw6aAdd hw7aSub hnn1 hw6bSub hw7bSub hnn2 hHiC hHi0 hHiR hLoC; grind
  have hSumULeU3 : finSumRat (fun c => fb64AbsHiRat (eWs c)) ≤ fb64AbsHiRat w3 := by
    have hb := (slvs_ball_abs_hi_bounds hw3Fin).2 _ hw3Enc
    exact (CReal.ofRat_le_iff _ _).mp hb.2
  have hKappaLe : finSumRat (fun c => (fb64ToKrawIv (eWs c)).absMax) ≤ kBits :=
    Rat.le_trans (finSumRat_mono fun c => (hEFin c).2) (Rat.le_trans hSumULeU3 hU3Le)
  have hPertLe : finSumRat (fun c => (fb64ToKrawIv (eWs c)).absMax * boxRad c) ≤ pertU :=
    finSumRat_mono fun c => Rat.mul_le_mul_of_nonneg_right (hEFin c).2 (hboxRadNN c)
  refine ⟨fb64ToKrawIv w0, fun c => fb64ToKrawIv (eWs c),
    fun x hx => (fb64_encloses_iff_inIv hw0Fin _).mp (hw0Enc x hx),
    fun M hM col => (fb64_encloses_iff_inIv (hEFin col).1 _).mp
      (hEEncl col M fun r c => fb64_encloses_of_inIv (hM r c)),
    hKappaLe, ?_, ?_, hResFin⟩
  · grind
  · grind

private theorem f64_zero_rat : f64BitsToRat 0#64 = 0 := by
  unfold f64BitsToRat; simp [f64SignBit, f64ExpBits, f64FracBits]; exact dyadicVal_zero (-1074)

private def KrawHdrInfo (ws : List (BitVec 64)) (nv me nn nc : Nat) (kappaMax : Rat)
    (boxRad : Fin me → Rat) (rMat : Fin me → Fin me → Rat) : Prop :=
  nv ≤ 2048 ∧ me ≤ 2048 ∧ nn ≤ 65536 ∧ nc ≤ 65536 ∧ 8 ≤ ws.length ∧
  slvs1GetU32 ws 0 3 = nv ∧ slvs1GetU32 ws 0 4 = me ∧
  slvs1GetU32 ws 0 5 = nn ∧ slvs1GetU32 ws 0 6 = nc ∧
  kappaMax = f64BitsToRat (ws.getD 5 0#64) ∧
  (f64BitsIsFinite (ws.getD 5 0#64) = true ∧ (ws.getD 5 0#64) >>> 63 = 0#64) ∧
  0 ≤ kappaMax ∧ (∀ c : Fin me, 0 ≤ boxRad c) ∧
  (∀ c : Fin me,
    boxRad c = f64BitsToRat (ws.getD (8 + 2 * nn + nc + 2 * (slvs1Align8 (4 * me) / 8) + nv +
      c.val) 0#64)) ∧
  (∀ c : Fin me,
    let w := ws.getD (8 + 2 * nn + nc + 2 * (slvs1Align8 (4 * me) / 8) + nv + c.val) 0#64
    f64BitsIsFinite w = true ∧ w >>> 63 = 0#64) ∧
  (∀ r c : Fin me,
    let idx := 8 + 2 * nn + nc + 2 * (slvs1Align8 (4 * me) / 8) + nv + me + (r.val * me + c.val)
    rMat r c = f64BitsToRat (ws.getD idx 0#64) ∧ f64BitsIsFinite (ws.getD idx 0#64) = true) ∧
  8 + 2 * nn + nc + 2 * (slvs1Align8 (4 * me) / 8) + nv + me + me * me ≤ ws.length

private theorem wb_rMat_bounds {nn nc mU32 nv me gx gg wsLen : Nat}
    (h : 8 + 2 * nn + nc + mU32 + mU32 + nv + me + me * me + gx + gg = wsLen) :
    8 ≤ wsLen ∧ 8 + 2 * nn + nc + 2 * mU32 + nv + me + me * me ≤ wsLen := by
  rw [← h]; exact ⟨by c0_grind, by c0_grind⟩

private theorem add_two_mU32 (a mU32 b : Nat) : a + mU32 + mU32 + b = a + 2 * mU32 + b := by
  c0_grind

private theorem krawHdrInfo_of_slvs1 {ws : List (BitVec 64)} {P : Slvs1Problem}
    (hV : Slvs1ValidInput ws P) (hroF : P.resOnly = false) :
    KrawHdrInfo ws P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax P.boxRad P.rMat := by
  have hE := validInput_extract hV
  have hWB := slvs1_valid_word_bounds hV
  dsimp only at hWB; simp only [hroF, Bool.false_eq_true, ↓reduceIte] at hWB
  have hB := wb_rMat_bounds hWB
  have hKmaxPos : f64BitsIsFinite (ws.getD 5 0#64) = true ∧ (ws.getD 5 0#64) >>> 63 = 0#64 := by
    have hh := hE.1; unfold slvs1CheckHeader at hh
    by_cases h8 : ws.length < 8
    · rw [ite_eq_left h8] at hh; cases hh
    · rw [ite_eq_right h8] at hh; simp only [Bool.and_eq_true] at hh
      have hpos := hh.1.2
      have hfl : (slvs1GetU32 ws 0 2 % 2 == 1) = false := by
        rw [← hE.2.2.1, ← P.hflags.2.1, hroF]
      rw [hfl, ite_eq_right (by decide)] at hpos
      unfold slvs1F64IsPos at hpos; simp only [Bool.and_eq_true] at hpos
      exact ⟨hpos.1.1, eq_of_beq hpos.1.2⟩
  have hBRadPos : ∀ c : Fin P.mEqs,
      let w := ws.getD (8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8) +
        P.nVars + c.val) 0#64
      f64BitsIsFinite w = true ∧ w >>> 63 = 0#64 := fun c => by
    have hpay := hE.2.1; unfold slvs1CheckPayload slvs1CheckPayloadBaseVecs at hpay
    simp only [Bool.and_eq_true] at hpay
    have hfl : (P.flags % 2 == 1) = false := by rw [← P.hflags.2.1, hroF]
    have hc := slvs1_allFin_sound _ hpay.1.2.1.2 c
    rw [hfl, ite_eq_right (by decide), add_two_mU32] at hc
    unfold slvs1F64IsPos at hc; simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.1, eq_of_beq hc.1.2⟩
  exact ⟨P.hnVars.2, P.hmEqs.2.1, P.hnNodes.2, P.hnConsts, hB.1,
    hE.2.2.2.1.symm, hE.2.2.2.2.1.symm, hE.2.2.2.2.2.1.symm, hE.2.2.2.2.2.2.1.symm,
    hE.2.2.2.2.2.2.2.2.2.2.2.1, hKmaxPos, P.hkappaMax.2.1, fun c => (P.hboxRad c).2,
    fun c => by have h1 := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c).1; rwa [add_two_mU32] at h1,
    hBRadPos,
    fun r c => by
      have h1 := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hroF r c
      rwa [add_two_mU32 (8 + 2 * P.nNodes + P.nConsts) _ P.nVars] at h1,
    hB.2⟩

private theorem krawHdrInfo_of_slvs2 {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) (hroF : P.resOnly = false) :
    KrawHdrInfo ws P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax P.boxRad P.rMat := by
  have hE := Slvs2Helpers.Kit.slvs2_validInput_extract hV
  have hPV := Slvs2Helpers.Kit.validInput_valid hV
  have hWB := Slvs2Helpers.Kit.slvs1_valid_word_bounds hV
  dsimp only at hWB; simp only [hroF, Bool.false_eq_true, ↓reduceIte] at hWB
  have hB := wb_rMat_bounds hWB
  have hKmaxPos : f64BitsIsFinite (ws.getD 5 0#64) = true ∧ (ws.getD 5 0#64) >>> 63 = 0#64 := by
    have hh := hE.1; unfold slvs2CheckHeader at hh
    by_cases h8 : ws.length < 8
    · rw [ite_eq_left h8] at hh; cases hh
    · rw [ite_eq_right h8] at hh; simp only [Bool.and_eq_true] at hh
      have hpos := hh.1.2
      have hfl : (slvs2GetU32 ws 0 2 % 2 == 1) = false := by
        change (slvs1GetU32 ws 0 2 % 2 == 1) = false
        rw [← hE.2.2.1, ← hPV.hflags.2.1, hroF]
      rw [hfl, ite_eq_right (by decide)] at hpos
      unfold slvs2F64IsPos at hpos; simp only [Bool.and_eq_true] at hpos
      exact ⟨hpos.1.1, eq_of_beq hpos.1.2⟩
  have hBRadPos : ∀ c : Fin P.mEqs,
      let w := ws.getD (8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8) +
        P.nVars + c.val) 0#64
      f64BitsIsFinite w = true ∧ w >>> 63 = 0#64 := fun c => by
    have hpay := hE.2.1; unfold slvs2CheckPayload slvs2CheckPayloadBaseVecs at hpay
    simp only [Bool.and_eq_true] at hpay
    have hfl : (P.flags % 2 == 1) = false := by rw [← hPV.hflags.2.1, hroF]
    have hc := slvs1_allFin_sound _ hpay.1.2.1.2 c
    rw [hfl, ite_eq_right (by decide)] at hc
    have hw : 8 + 2 * P.nNodes + P.nConsts + slvs2Align8 (4 * P.mEqs) / 8 +
        slvs2Align8 (4 * P.mEqs) / 8 + P.nVars =
        8 + 2 * P.nNodes + P.nConsts + 2 * (slvs1Align8 (4 * P.mEqs) / 8) + P.nVars :=
      add_two_mU32 _ (slvs1Align8 (4 * P.mEqs) / 8) _
    rw [hw] at hc
    unfold slvs2F64IsPos at hc; simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.1, eq_of_beq hc.1.2⟩
  exact ⟨hPV.hnVars.2, hPV.hmEqs.2.1, hPV.hnNodes.2, hPV.hnConsts, hB.1,
    hE.2.2.2.1.symm, hE.2.2.2.2.1.symm, hE.2.2.2.2.2.1.symm, hE.2.2.2.2.2.2.1.symm,
    hE.2.2.2.2.2.2.2.2.2.2.2.1, hKmaxPos, hPV.hkappaMax.2.1, fun c => (hPV.hboxRad c).2,
    fun c => by have h1 := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c).1; rwa [add_two_mU32] at h1,
    hBRadPos,
    fun r c => by
      have h1 := hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hroF r c
      rwa [add_two_mU32 (8 + 2 * P.nNodes + P.nConsts) _ P.nVars] at h1,
    hB.2⟩

/-! ## 2. Unified Parametric `krawczyk_row_w` WP (fn 29) -/

private theorem krawczyk_row_w_core_wp (Γ : Env) (nTmp : Nat) (isV2 : Bool)
    (hnTmp10 : 10 ≤ nTmp)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (inPtr scrPtr rowBV : BitVec 64) (m : Mem 64) (Q : Post []) (X : XPost)
    (ws : List (BitVec 64)) (nv me nn nc : Nat) (kappaMax : Rat)
    (boxIv0 : Fin nv → KrawIv) (fEq : VecC nv → Fin me → CReal)
    (boxRad : Fin me → Rat) (rMat : Fin me → Fin me → Rat)
    (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
    (R : Mem 64 → Prop)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m)
    (hH : KrawHdrInfo ws nv me nn nc kappaMax boxRad rMat)
    (htL : tmps.length = nTmp) (hrL : resWs.length = me)
    (hrow : rowBV.toNat < me)
    (hResOk : ∀ k : Fin me,
      let w := resWs.getD k.val fb64IndetWord
      w.Wf ∧ ∀ (x : VecC nv), (∀ j : Fin nv, CReal.inIv (x j) (boxIv0 j)) → w.Encloses (fEq x k))
    (hQ : ∀ (tmps' : List Fb64Word) (m' : Mem 64),
      tmps'.length = nTmp →
      (∀ t : Nat, 3 ≤ t → t < nTmp → tmps'.getD t fb64IndetWord = tmps.getD t fb64IndetWord) →
      (let w0 := tmps'.getD 0 fb64IndetWord
       w0.Wf ∧ ∀ (x : VecC nv), (∀ j : Fin nv, CReal.inIv (x j) (boxIv0 j)) →
         w0.Encloses (finSumC fun k => CReal.ofRat (rMat ⟨rowBV.toNat, hrow⟩ k) * fEq x k)) →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
        valWs resWs dWs jWs ⋆ R) m' → Q () m') :
    Func.wp Γ (krawczyk_row_w_pbody (BitVec.ofNat 64 (16 * nTmp)) isV2)
      (inPtr, scrPtr, rowBV, ()) m Q X := by
  dsimp only [Func.wp, krawczyk_row_w_pbody]
  obtain ⟨hH_nvLe, hH_meLe, hH_nnLe, hH_ncLe, hH_ws8, hH_nvEq, hH_meEq, hH_nnEq, hH_ncEq,
    hH_kmaxEq, hH_kmaxPos, hH_kmaxNN, hH_bRadNN, hH_bRadEq, hH_bRadPos, hH_rMatEq,
      hH_wsLenRMat⟩ := hH
  have ht0 := lt10_of_le (by decide : 0 < 10) hnTmp10
  have ht1 := lt10_of_le (by decide : 1 < 10) hnTmp10
  have ht2 := lt10_of_le (by decide : 2 < 10) hnTmp10
  have hme65 : me ≤ 65536 := Nat.le_trans hH_meLe (by decide)
  have hNv64 := slvsKraw_zext32_64_of_le (Nat.le_trans hH_nvLe (by decide))
  have hMe64 := slvsKraw_zext32_64_of_le hme65
  have hNn64 := slvsKraw_zext32_64_of_le hH_nnLe
  have hNc64 := slvsKraw_zext32_64_of_le hH_ncLe
  have hAlNv := bv64_align8_4x nv (Nat.le_trans hH_nvLe (by decide))
  have hAlMe := bv64_align8_4x me hme65
  have ha8Me := slvs1Align8_div8_mul8 (4 * me)
  let rowFin : Fin me := ⟨rowBV.toNat, hrow⟩
  let mU32 := slvs1Align8 (4 * me) / 8
  let wRMat := 8 + 2 * nn + nc + 2 * mU32 + nv + me
  let resPtr := scrPtr + BitVec.ofNat 64 (pOffRes nTmp nv nn)
  obtain ⟨hS0, hS1, hS2, hmZ⟩ := p_scr_store_tmp_zero (k := 0) (htL ▸ ht0) hm
  rw [show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hS0 hS1 hS2
  have hws8 := hH_ws8
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldNc
      rw [show ldNv = BitVec.ofNat 32 nv from
            (u32_hi_eq (k := 8 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw
              [hH_nvEq]),
        show ldMe = BitVec.ofNat 32 me from
            (u32_lo_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw
              [hH_meEq]),
        show ldNn = BitVec.ofNat 32 nn from
            (u32_hi_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw
              [hH_nnEq]),
        show ldNc = BitVec.ofNat 32 nc from
            (u32_lo_eq (k := 24 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw
              [hH_ncEq])]
      clear ldNv ldMe ldNn ldNc
      refine ⟨by simpa using hS0, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨by simpa using hS1, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨by simpa using hS2, ?_⟩; sym => fsteps_nogrp; ftactic =>
      clear hS0 hS1 hS2 hm
      floop_inv
        (inv := fun (k, ()) ml =>
          ∃ tmps' : List Fb64Word,
            k.toNat ≤ me ∧ tmps'.length = nTmp ∧
            (∀ t : Nat, 3 ≤ t → t < nTmp → tmps'.getD t fb64IndetWord = tmps.getD t fb64IndetWord) ∧
            (tmps'.getD 0 fb64IndetWord).Wf ∧
            (∀ (x : VecC nv), (∀ j : Fin nv, CReal.inIv (x j) (boxIv0 j)) →
              (tmps'.getD 0 fb64IndetWord).Encloses
                (prefixSumC (fun c => CReal.ofRat (rMat rowFin c) * fEq x c) k.toNat)) ∧
            (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
              valWs resWs dWs jWs ⋆ R) ml)
        (μ := fun (k, ()) => me - k.toNat)
      · fjump
        refine ⟨tmps.set 0 zeroW, Nat.zero_le _, by rw [List.length_set, htL],
          fun t ht _ => getB_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) ht)),
          by rw [fb64List_getD_set_self (htL ▸ ht0)]; exact zeroW_wf,
          fun x _ => by
            rw [fb64List_getD_set_self (htL ▸ ht0)]
            change zeroW.Encloses (prefixSumC _ 0)
            rw [prefixSumC_zero]; exact zeroW_encloses_zero, hmZ⟩
      · rename_i ih tmps' hkLe htL' hPres hW0Wf hW0Enc hm'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < me := slvsKraw_lt_of_mod32_64 hme65 (by assumption)
              let kFin : Fin me := ⟨k.toNat, hkLt⟩
              have hIdxLt : rowBV.toNat * me + k.toNat < me * me := mat_idx_lt hrow hkLt
              have hLdR := inBuf_load_u64 (k := wRMat + (rowBV.toNat * me + k.toNat))
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hIdxLt wRMat) hH_wsLenRMat)
                (by fperm hm' : (array64 inPtr ws ⋆ _) _)
              have hPR : inPtr + (64 + 16 * (BitVec.ofNat 32 nn).setWidth 64 +
                  8 * (BitVec.ofNat 32 nc).setWidth 64 +
                  2 * (4 * (BitVec.ofNat 32 me).setWidth 64 + 7 &&& ~~~7) +
                  8 * (BitVec.ofNat 32 nv).setWidth 64 +
                  8 * (BitVec.ofNat 32 me).setWidth 64 +
                  8 * (rowBV * (BitVec.ofNat 32 me).setWidth 64 + k)) =
                  inPtr + BitVec.ofNat 64 (8 * (wRMat + (rowBV.toNat * me + k.toNat))) := by
                rw [hNn64, hNc64, hAlMe, ← ha8Me, hNv64, hMe64]
                congr 1; exact bv64_rmat_off nn nc mU32 nv me rowBV k
              rw [← hPR] at hLdR
              refine ⟨_, by simpa using hLdR, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine wp_scr_from_f64 hFromF64 htL' ht1 hm'
                (hcont := fun w1 m1 htL1 hwf1 hw1F hm1' => ?_)
              let tmps1 := tmps'.set 1 w1
              have hRInfo := hH_rMatEq rowFin kFin
              have hw1Enc : w1.Encloses (CReal.ofRat (rMat rowFin kFin)) := by
                rw [hRInfo.1]; exact hw1F hRInfo.2
              have hRd1 := p_scr_read_tmp hm1' (j := 1) (htL1 ▸ ht1)
                (by rw [fb64List_getD_set_self (htL' ▸ ht1)]; exact hwf1)
              rw [fb64List_getD_set_self (htL' ▸ ht1)] at hRd1
              have hRdRes := p_scr_read_res hm1' (j := k.toNat) (hrL ▸ hkLt) (hResOk kFin).1
              obtain ⟨F2, hS2, hU2⟩ := p_scr_focus_tmp (k := 2) (htL1 ▸ ht2) hm1'
              clear hLdR hw1F
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              have hPRes : scrPtr + BitVec.ofNat 64 (16 * nTmp) +
                  (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
                  (BitVec.ofNat 32 nn).setWidth 64 * 16 + k * 16 =
                  resPtr + BitVec.ofNat 64 (16 * k.toNat) := by
                rw [hAlNv, hNn64]; dsimp only [resPtr]; unfold pOffRes pOffVal
                exact bv64_res_ptr_eq scrPtr (16 * nTmp) (slvs1Align8 (4 * nv)) nn k
              rw [hPRes]
              refine hMul _ m1 _ X ⟨w1, resWs.getD k.toNat fb64IndetWord, F2, hRd1, hRdRes, hS2,
                fun w2 m2 hwf2 hw2Mul hm2 => ?_⟩
              have hm2' := hU2 w2 m2 hm2
              let tmps2 := tmps1.set 2 w2
              have htL2 : tmps2.length = nTmp := by rw [List.length_set, htL1]
              clear hRd1 hRdRes hS2 hU2 hm2 hm1'
              sym => fsteps_nogrp; ftactic =>
              refine wp_scr_binop hAdd htL2 ht0 ht0 ht2
                (by rw [getB_set_ne (by decide), getB_set_ne (by decide)])
                (fb64List_getD_set_self (htL1 ▸ ht2)) hW0Wf hwf2 hm2'
                (hpD := (BitVec.add_zero _).symm) (hpA := (BitVec.add_zero _).symm)
                (hcont := fun w0' m3 htL3 hwf0' hw0Add hm3' => ?_)
              let tmps3 := tmps2.set 0 w0'
              have hStep := slvsKraw_bv64_step hkLt hme65
              sym =>
                fsteps_nogrp
                · tactic => exact hStep.2.1
                · tactic =>
                    refine ⟨tmps3, hStep.2.2, htL3,
                      fun t ht htl => by
                        rw [getB_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) ht)),
                          getB_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 3) ht)),
                          getB_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 3) ht))]
                        exact hPres t ht htl,
                      by rw [fb64List_getD_set_self (htL2 ▸ ht0)]; exact hwf0',
                      fun x hx => by
                        rw [fb64List_getD_set_self (htL2 ▸ ht0), hStep.1,
                          prefixSumC_succ _ hkLt]
                        exact hw0Add _ _ (hW0Enc x hx) (hw2Mul _ _ hw1Enc ((hResOk kFin).2 x hx)),
                      hm3'⟩
          · tactic =>
              have hkEq : k.toNat = me :=
                slvsKraw_eq_of_le_not_mod32_64 hme65 hkLe (by assumption)
              rw [hkEq] at hW0Enc
              refine hQ tmps' _ htL' hPres ⟨hW0Wf, fun x hx => ?_⟩ hm'
              have h := hW0Enc x hx; rwa [prefixSumC_full] at h

public theorem slvs1_krawczyk_row_w_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) :
    ∀ xs m Q X, slvs1KrawczykRowWSpec xs m Q X →
      Func.wp Γ slvs1_krawczyk_row_w.body xs m Q X := by
  have hbody : slvs1_krawczyk_row_w.body = krawczyk_row_w_pbody 160#64 false := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, rowBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hrow, hResOk, hQ⟩
  rw [pScrMem_10_eq, hroF] at hm
  exact krawczyk_row_w_core_wp Γ 10 false (by decide) hFromF64 hMul hAdd
    inPtr scrPtr rowBV m Q X ws P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax
    (P.boxXIv false) (fun (x : VecC P.nVars) k => evalDag P.toSlvsDag x (P.eqRoots k)) P.boxRad
      P.rMat
    tmps valWs resWs dWs jWs v2fWs R hm (krawHdrInfo_of_slvs1 hV hroF)
    hLens.1 hLens.2.2.2.1 hrow hResOk
    (fun tmps' m' h1 h2 h3 hm' =>
      hQ tmps' m' h1 h2 h3 (by rw [pScrMem_10_eq, hroF]; exact hm'))

public theorem slvsKraw_krawczyk_row_w_v2_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) :
    ∀ xs m Q X, slvs2KrawczykRowWSpec xs m Q X →
      Func.wp Γ Src.Slvs2KrawczykCheck.slvs2_krawczyk_row_w.body xs m Q X := by
  have hbody : Src.Slvs2KrawczykCheck.slvs2_krawczyk_row_w.body =
      krawczyk_row_w_pbody 512#64 true := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, rowBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hrow, hResOk, hQ⟩
  rw [pScrMem_32_eq, hroF] at hm
  exact krawczyk_row_w_core_wp Γ 32 true (by decide) hFromF64 hMul hAdd
    inPtr scrPtr rowBV m Q X ws P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax
    (slvs2BoxXIv P false) (fun (x : VecC P.nVars) k => evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))
      P.boxRad P.rMat
    tmps valWs resWs dWs jWs v2fWs R hm (krawHdrInfo_of_slvs2 hV hroF)
    hLens.1 hLens.2.2.2.1 hrow hResOk
    (fun tmps' m' h1 h2 h3 hm' => by
      have hm2 : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆ R) m' :=
        by rw [pScrMem_32_eq, hroF]; exact hm'
      exact hQ tmps' m' h1 h2 h3 hm2)

/-! ## 3. Unified Parametric `krawczyk_rj` WP (fn 30) -/

private theorem krawczyk_rj_core_wp (Γ : Env) (nTmp : Nat) (isV2 : Bool)
    (hnTmp10 : 10 ≤ nTmp)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (inPtr scrPtr rowBV colBV : BitVec 64) (m : Mem 64) (Q : Post []) (X : XPost)
    (ws : List (BitVec 64)) (nv me nn nc : Nat) (kappaMax : Rat)
    (boxRad : Fin me → Rat) (rMat : Fin me → Fin me → Rat)
    (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
    (R : Mem 64 → Prop)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps v2fWs
      valWs resWs dWs jWs ⋆ R) m)
    (hH : KrawHdrInfo ws nv me nn nc kappaMax boxRad rMat)
    (htL : tmps.length = nTmp) (hjL : jWs.length = me * me)
    (hrow : rowBV.toNat < me) (hcol : colBV.toNat < me)
    (hJWf : ∀ r c : Fin me, (jWs.getD (r.val * me + c.val) fb64IndetWord).Wf)
    (hQ : ∀ (tmps' : List Fb64Word) (m' : Mem 64),
      tmps'.length = nTmp →
      (∀ t : Nat, t < 5 → tmps'.getD t fb64IndetWord = tmps.getD t fb64IndetWord) →
      (let w5 := tmps'.getD 5 fb64IndetWord
       w5.Wf ∧ ∀ (M : MatC me me),
         (∀ r c : Fin me, (jWs.getD (r.val * me + c.val) fb64IndetWord).Encloses (M r c)) →
         w5.Encloses (finSumC fun k => CReal.ofRat (rMat ⟨rowBV.toNat, hrow⟩ k) *
           M k ⟨colBV.toNat, hcol⟩)) →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
        valWs resWs dWs jWs ⋆ R) m' → Q () m') :
    Func.wp Γ (krawczyk_rj_pbody (BitVec.ofNat 64 (16 * nTmp)) isV2)
      (inPtr, scrPtr, rowBV, colBV, ()) m Q X := by
  dsimp only [Func.wp, krawczyk_rj_pbody]
  obtain ⟨hH_nvLe, hH_meLe, hH_nnLe, hH_ncLe, hH_ws8, hH_nvEq, hH_meEq, hH_nnEq, hH_ncEq,
    hH_kmaxEq, hH_kmaxPos, hH_kmaxNN, hH_bRadNN, hH_bRadEq, hH_bRadPos, hH_rMatEq,
      hH_wsLenRMat⟩ := hH
  have ht5 := lt10_of_le (by decide : 5 < 10) hnTmp10
  have ht6 := lt10_of_le (by decide : 6 < 10) hnTmp10
  have ht7 := lt10_of_le (by decide : 7 < 10) hnTmp10
  have hme65 : me ≤ 65536 := Nat.le_trans hH_meLe (by decide)
  have hNv64 := slvsKraw_zext32_64_of_le (Nat.le_trans hH_nvLe (by decide))
  have hMe64 := slvsKraw_zext32_64_of_le hme65
  have hNn64 := slvsKraw_zext32_64_of_le hH_nnLe
  have hNc64 := slvsKraw_zext32_64_of_le hH_ncLe
  have hAlNv := bv64_align8_4x nv (Nat.le_trans hH_nvLe (by decide))
  have hAlMe := bv64_align8_4x me hme65
  have ha8Me := slvs1Align8_div8_mul8 (4 * me)
  let rowFin : Fin me := ⟨rowBV.toNat, hrow⟩
  let colFin : Fin me := ⟨colBV.toNat, hcol⟩
  let mU32 := slvs1Align8 (4 * me) / 8
  let wRMat := 8 + 2 * nn + nc + 2 * mU32 + nv + me
  let jPtr := scrPtr + BitVec.ofNat 64 (pOffJ nTmp nv me nn)
  obtain ⟨hS0, hS1, hS2, hmZ⟩ := p_scr_store_tmp_zero (k := 5) (htL ▸ ht5) hm
  have hws8 := hH_ws8
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldNv ldMe ldNn ldNc
      rw [show ldNv = BitVec.ofNat 32 nv from
            (u32_hi_eq (k := 8 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw
              [hH_nvEq]),
        show ldMe = BitVec.ofNat 32 me from
            (u32_lo_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw
              [hH_meEq]),
        show ldNn = BitVec.ofNat 32 nn from
            (u32_hi_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw
              [hH_nnEq]),
        show ldNc = BitVec.ofNat 32 nc from
            (u32_lo_eq (k := 24 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw
              [hH_ncEq])]
      clear ldNv ldMe ldNn ldNc
      refine ⟨by simpa using hS0, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨by simpa using hS1, ?_⟩; sym => fsteps_nogrp; ftactic =>
      refine ⟨by simpa using hS2, ?_⟩; sym => fsteps_nogrp; ftactic =>
      clear hS0 hS1 hS2 hm
      floop_inv
        (inv := fun (k, ()) ml =>
          ∃ tmps' : List Fb64Word,
            k.toNat ≤ me ∧ tmps'.length = nTmp ∧
            (∀ t : Nat, t < 5 → tmps'.getD t fb64IndetWord = tmps.getD t fb64IndetWord) ∧
            (tmps'.getD 5 fb64IndetWord).Wf ∧
            (∀ (M : MatC me me),
              (∀ r c : Fin me, (jWs.getD (r.val * me + c.val) fb64IndetWord).Encloses (M r c)) →
              (tmps'.getD 5 fb64IndetWord).Encloses
                (prefixSumC (fun c => CReal.ofRat (rMat rowFin c) * M c colFin) k.toNat)) ∧
            (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
              valWs resWs dWs jWs ⋆ R) ml)
        (μ := fun (k, ()) => me - k.toNat)
      · fjump
        refine ⟨tmps.set 5 zeroW, Nat.zero_le _, by rw [List.length_set, htL],
          fun t ht => getB_set_ne (Nat.ne_of_lt ht),
          by rw [fb64List_getD_set_self (htL ▸ ht5)]; exact zeroW_wf,
          fun M _ => by
            rw [fb64List_getD_set_self (htL ▸ ht5)]
            change zeroW.Encloses (prefixSumC _ 0)
            rw [prefixSumC_zero]; exact zeroW_encloses_zero, hmZ⟩
      · rename_i ih tmps' hkLe htL' hPres hW5Wf hW5Enc hm'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < me := slvsKraw_lt_of_mod32_64 hme65 (by assumption)
              let kFin : Fin me := ⟨k.toNat, hkLt⟩
              have hIdxR : rowBV.toNat * me + k.toNat < me * me := mat_idx_lt hrow hkLt
              have hIdxJ : k.toNat * me + colBV.toNat < me * me := mat_idx_lt hkLt hcol
              have hLdR := inBuf_load_u64 (k := wRMat + (rowBV.toNat * me + k.toNat))
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hIdxR wRMat) hH_wsLenRMat)
                (by fperm hm' : (array64 inPtr ws ⋆ _) _)
              have hPR : inPtr + (64 + 16 * (BitVec.ofNat 32 nn).setWidth 64 +
                  8 * (BitVec.ofNat 32 nc).setWidth 64 +
                  2 * (4 * (BitVec.ofNat 32 me).setWidth 64 + 7 &&& ~~~7) +
                  8 * (BitVec.ofNat 32 nv).setWidth 64 +
                  8 * (BitVec.ofNat 32 me).setWidth 64 +
                  8 * (rowBV * (BitVec.ofNat 32 me).setWidth 64 + k)) =
                  inPtr + BitVec.ofNat 64 (8 * (wRMat + (rowBV.toNat * me + k.toNat))) := by
                rw [hNn64, hNc64, hAlMe, ← ha8Me, hNv64, hMe64]
                congr 1; exact bv64_rmat_off nn nc mU32 nv me rowBV k
              rw [← hPR] at hLdR
              refine ⟨_, by simpa using hLdR, ?_⟩; sym => fsteps_nogrp; ftactic =>
              refine wp_scr_from_f64 hFromF64 htL' ht6 hm'
                (hcont := fun w6 m1 htL1 hwf6 hw6F hm1' => ?_)
              let tmps1 := tmps'.set 6 w6
              have hRInfo := hH_rMatEq rowFin kFin
              have hw6Enc : w6.Encloses (CReal.ofRat (rMat rowFin kFin)) := by
                rw [hRInfo.1]; exact hw6F hRInfo.2
              have hRd6 := p_scr_read_tmp hm1' (j := 6) (htL1 ▸ ht6)
                (by rw [fb64List_getD_set_self (htL' ▸ ht6)]; exact hwf6)
              rw [fb64List_getD_set_self (htL' ▸ ht6)] at hRd6
              have hRdJ := p_scr_read_j rfl hm1' (j := k.toNat * me + colBV.toNat)
                (hjL ▸ hIdxJ) (hJWf kFin colFin)
              obtain ⟨F7, hS7, hU7⟩ := p_scr_focus_tmp (k := 7) (htL1 ▸ ht7) hm1'
              clear hLdR hw6F
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              have hPJ : scrPtr + BitVec.ofNat 64 (16 * nTmp) +
                  (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) +
                  2 * (BitVec.ofNat 32 nn).setWidth 64 * 16 +
                  (BitVec.ofNat 32 me).setWidth 64 * 16 +
                  (k * (BitVec.ofNat 32 me).setWidth 64 + colBV) * 16 =
                  jPtr + BitVec.ofNat 64 (16 * (k.toNat * me + colBV.toNat)) := by
                rw [hAlNv, hNn64, hMe64]
                exact bv64_jmat_ptr_eq nTmp scrPtr nv me nn k colBV
              rw [hPJ]
              refine hMul _ m1 _ X
                ⟨w6, jWs.getD (k.toNat * me + colBV.toNat) fb64IndetWord, F7, hRd6, hRdJ, hS7,
                fun w7 m2 hwf7 hw7Mul hm2 => ?_⟩
              have hm2' := hU7 w7 m2 hm2
              let tmps2 := tmps1.set 7 w7
              have htL2 : tmps2.length = nTmp := by rw [List.length_set, htL1]
              clear hRd6 hRdJ hS7 hU7 hm2 hm1'
              sym => fsteps_nogrp; ftactic =>
              refine wp_scr_binop hAdd htL2 ht5 ht5 ht7
                (by rw [getB_set_ne (by decide), getB_set_ne (by decide)])
                (fb64List_getD_set_self (htL1 ▸ ht7)) hW5Wf hwf7 hm2'
                (hcont := fun w5' m3 htL3 hwf5' hw5Add hm3' => ?_)
              let tmps3 := tmps2.set 5 w5'
              have hStep := slvsKraw_bv64_step hkLt hme65
              sym =>
                fsteps_nogrp
                · tactic => exact hStep.2.1
                · tactic =>
                    refine ⟨tmps3, hStep.2.2, htL3,
                      fun t ht => by
                        rw [getB_set_ne (Nat.ne_of_lt ht),
                          getB_set_ne (Nat.ne_of_lt (Nat.lt_trans ht (by decide : 5 < 7))),
                          getB_set_ne (Nat.ne_of_lt (Nat.lt_trans ht (by decide : 5 < 6)))]
                        exact hPres t ht,
                      by rw [fb64List_getD_set_self (htL2 ▸ ht5)]; exact hwf5',
                      fun M hM => by
                        rw [fb64List_getD_set_self (htL2 ▸ ht5), hStep.1,
                          prefixSumC_succ _ hkLt]
                        exact hw5Add _ _ (hW5Enc M hM) (hw7Mul _ _ hw6Enc (hM kFin colFin)),
                      hm3'⟩
          · tactic =>
              have hkEq : k.toNat = me :=
                slvsKraw_eq_of_le_not_mod32_64 hme65 hkLe (by assumption)
              rw [hkEq] at hW5Enc
              refine hQ tmps' _ htL' hPres ⟨hW5Wf, fun M hM => ?_⟩ hm'
              have h := hW5Enc M hM; rwa [prefixSumC_full] at h

public theorem slvs1_krawczyk_rj_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) :
    ∀ xs m Q X, slvs1KrawczykRjSpec xs m Q X →
      Func.wp Γ slvs1_krawczyk_rj.body xs m Q X := by
  have hbody : slvs1_krawczyk_rj.body = krawczyk_rj_pbody 160#64 false := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, rowBV, colBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hrow, hcol, hJWf, hQ⟩
  rw [pScrMem_10_eq, hroF] at hm
  exact krawczyk_rj_core_wp Γ 10 false (by decide) hFromF64 hMul hAdd
    inPtr scrPtr rowBV colBV m Q X ws P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax P.boxRad P.rMat
    tmps valWs resWs dWs jWs v2fWs R hm (krawHdrInfo_of_slvs1 hV hroF)
    hLens.1 (hLens.2.2.2.2 hroF).2 hrow hcol hJWf
    (fun tmps' m' h1 h2 h3 hm' =>
      hQ tmps' m' h1 h2 h3 (by rw [pScrMem_10_eq, hroF]; exact hm'))

public theorem slvsKraw_krawczyk_rj_v2_wp (Γ : Env)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) :
    ∀ xs m Q X, slvs2KrawczykRjSpec xs m Q X →
      Func.wp Γ Src.Slvs2KrawczykCheck.slvs2_krawczyk_rj.body xs m Q X := by
  have hbody : Src.Slvs2KrawczykCheck.slvs2_krawczyk_rj.body =
      krawczyk_rj_pbody 512#64 true := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, rowBV, colBV, ⟨⟩⟩ m Q X
    ⟨ws, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, hrow, hcol, hJWf, hQ⟩
  rw [pScrMem_32_eq, hroF] at hm
  exact krawczyk_rj_core_wp Γ 32 true (by decide) hFromF64 hMul hAdd
    inPtr scrPtr rowBV colBV m Q X ws P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax P.boxRad P.rMat
    tmps valWs resWs dWs jWs v2fWs R hm (krawHdrInfo_of_slvs2 hV hroF)
    hLens.1 (hLens.2.2.2.2 hroF).2 hrow hcol hJWf
    (fun tmps' m' h1 h2 h3 hm' => by
      have hm2 : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps' v2fWs valWs resWs dWs jWs ⋆ R) m' :=
        by rw [pScrMem_32_eq, hroF]; exact hm'
      exact hQ tmps' m' h1 h2 h3 hm2)

/-! ## 4. Unified Parametric `krawczyk_row_check` WP (fn 31) -/

private theorem colOff_div8_eq {nn nc mU32 nv : Nat} {col : BitVec 64}
    (hnn : nn ≤ 65536) (hnc : nc ≤ 65536) (hmU : mU32 ≤ 2048) (hnv : nv ≤ 2048)
    (hcol : col.toNat < 2048) :
    (BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * mU32 + nv + col.toNat))).toNat / 8 =
      8 + 2 * nn + nc + 2 * mU32 + nv + col.toNat := by
  rw [BitVec.toNat_ofNat]
  c0_grind

private theorem mU32_le_2048 {me : Nat} (hme : me ≤ 2048) : slvs1Align8 (4 * me) / 8 ≤ 2048 := by
  unfold slvs1Align8; c0_grind

private theorem krawczyk_row_check_core_wp (Γ : Env) (nTmp : Nat) (isV2 : Bool)
    (hnTmp10 : 10 ≤ nTmp)
    (inPtr scrPtr rowBV outPtr : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (ws outWs : List (BitVec 64)) (nv me nn nc : Nat) (kappaMax : Rat)
    (boxIv0 : Fin nv → KrawIv) (fEq : VecC nv → Fin me → CReal)
    (boxRad : Fin me → Rat) (rMat : Fin me → Fin me → Rat)
    (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
    (R : Mem 64 → Prop)
    (hH : KrawHdrInfo ws nv me nn nc kappaMax boxRad rMat)
    (hrow : rowBV.toNat < me)
    (hResOk : ∀ k : Fin me,
      let w := resWs.getD k.val fb64IndetWord
      w.Wf ∧ w.rad_m ≠ fb64IndetRad ∧
      ∀ (x : VecC nv), (∀ j : Fin nv, CReal.inIv (x j) (boxIv0 j)) → w.Encloses (fEq x k))
    (hCallRowW : ∀ (tmps0 : List Fb64Word) (R0 : Mem 64 → Prop) (m0 : Mem 64) (Q0 : Post []),
      tmps0.length = nTmp →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps0 v2fWs
        valWs resWs dWs jWs ⋆ R0) m0 →
      (∀ (tmps' : List Fb64Word) (m' : Mem 64),
        tmps'.length = nTmp →
        (let w0 := tmps'.getD 0 fb64IndetWord
         w0.Wf ∧ ∀ (x : VecC nv), (∀ j : Fin nv, CReal.inIv (x j) (boxIv0 j)) →
           w0.Encloses (finSumC fun k => CReal.ofRat (rMat ⟨rowBV.toNat, hrow⟩ k) * fEq x k)) →
        (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
          valWs resWs dWs jWs ⋆ R0) m' → Q0 () m') →
      Γ (cond isV2 "slvs2_krawczyk_row_w" "slvs1_krawczyk_row_w") [i64, i64, i64] []
        (inPtr, scrPtr, rowBV, ()) m0 Q0 X)
    (hCallRj : ∀ (col : BitVec 64) (hcol : col.toNat < me)
      (tmps0 : List Fb64Word) (R0 : Mem 64 → Prop) (m0 : Mem 64) (Q0 : Post []),
      tmps0.length = nTmp →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps0 v2fWs
        valWs resWs dWs jWs ⋆ R0) m0 →
      (∀ (tmps' : List Fb64Word) (m' : Mem 64),
        tmps'.length = nTmp →
        (∀ t : Nat, t < 5 → tmps'.getD t fb64IndetWord = tmps0.getD t fb64IndetWord) →
        (let w5 := tmps'.getD 5 fb64IndetWord
         w5.Wf ∧ ∀ (M : MatC me me),
           (∀ r c : Fin me, (jWs.getD (r.val * me + c.val) fb64IndetWord).Encloses (M r c)) →
           w5.Encloses (finSumC fun k => CReal.ofRat (rMat ⟨rowBV.toNat, hrow⟩ k) *
             M k ⟨col.toNat, hcol⟩)) →
        (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
          valWs resWs dWs jWs ⋆ R0) m' → Q0 () m') →
      Γ (cond isV2 "slvs2_krawczyk_rj" "slvs1_krawczyk_rj") [i64, i64, i64, i64] []
        (inPtr, scrPtr, rowBV, col, ()) m0 Q0 X)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec) (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvsBallAbsHiSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec) (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvsBallAbsHiF64BitsSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvsBallNonnegSpec)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps v2fWs
      valWs resWs dWs jWs ⋆ array64 outPtr outWs ⋆ R) m)
    (htL : tmps.length = nTmp) (houtL : outWs.length = 6)
    (hK3F : f64BitsIsFinite (outWs.getD 3 0#64) = true) (hK3S : (outWs.getD 3 0#64) >>> 63 = 0#64)
    (hK3Le : f64BitsToRat (outWs.getD 3 0#64) ≤ kappaMax)
    (hR4F : f64BitsIsFinite (outWs.getD 4 0#64) = true) (hR4S : (outWs.getD 4 0#64) >>> 63 = 0#64)
    (hQ : ∀ (rc : BitVec 64) (tmps' : List Fb64Word) (outWs' : List (BitVec 64)) (m' : Mem 64),
      rc ≠ slvs1OkKrawczyk → rc ≠ slvs1OkResidual →
      tmps'.length = nTmp → outWs'.length = 6 →
      outWs'.getD 0 0#64 = outWs.getD 0 0#64 → outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
      outWs'.getD 2 0#64 = outWs.getD 2 0#64 → outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
        valWs resWs dWs jWs ⋆ array64 outPtr outWs' ⋆ R) m' →
      (rc = 0#64 →
        let kBits' := outWs'.getD 3 0#64; let rBits' := outWs'.getD 4 0#64
        f64BitsIsFinite kBits' = true ∧ kBits' >>> 63 = 0#64 ∧
        f64BitsToRat (outWs.getD 3 0#64) ≤ f64BitsToRat kBits' ∧
        f64BitsToRat kBits' ≤ kappaMax ∧
        f64BitsIsFinite rBits' = true ∧ rBits' >>> 63 = 0#64 ∧
        f64BitsToRat (outWs.getD 4 0#64) ≤ f64BitsToRat rBits' ∧
        boxRad ⟨rowBV.toNat, hrow⟩ ≤ f64BitsToRat rBits' ∧
        PKrawRowWitness nv me boxIv0 fEq rMat boxRad resWs jWs ⟨rowBV.toNat, hrow⟩
          (f64BitsToRat kBits')) →
      Q (rc, ()) m') :
    Func.wp Γ (krawczyk_row_check_pbody (BitVec.ofNat 64 (16 * nTmp)) isV2)
      (inPtr, scrPtr, rowBV, outPtr, ()) m Q X := by
  dsimp only [Func.wp, krawczyk_row_check_pbody]
  obtain ⟨hH_nvLe, hH_meLe, hH_nnLe, hH_ncLe, hH_ws8, hH_nvEq, hH_meEq, hH_nnEq, hH_ncEq,
    hH_kmaxEq, hH_kmaxPos, hH_kmaxNN, hH_bRadNN, hH_bRadEq, hH_bRadPos, hH_rMatEq,
    hH_wsLenRMat⟩ := hH
  obtain ⟨ht0, ht3, ht4, ht5, ht6, ht7, ht8, ht9⟩ :
      0 < nTmp ∧ 3 < nTmp ∧ 4 < nTmp ∧ 5 < nTmp ∧ 6 < nTmp ∧ 7 < nTmp ∧ 8 < nTmp ∧ 9 < nTmp := by
    c0_grind
  have hme65 : me ≤ 65536 := Nat.le_trans hH_meLe (by decide)
  have hNv64 := slvsKraw_zext32_64_of_le (Nat.le_trans hH_nvLe (by decide))
  have hNn64 := slvsKraw_zext32_64_of_le hH_nnLe; have hNc64 := slvsKraw_zext32_64_of_le hH_ncLe
  have hAlMe := bv64_align8_4x me hme65; have ha8Me := slvs1Align8_div8_mul8 (4 * me)
  let rowFin : Fin me := ⟨rowBV.toNat, hrow⟩; let mU32 := slvs1Align8 (4 * me) / 8
  let wBRad := 8 + 2 * nn + nc + 2 * mU32 + nv
  have hWsLenBRad : wBRad + me ≤ ws.length :=
    Nat.le_trans (Nat.le_add_right (wBRad + me) (me * me)) hH_wsLenRMat
  let rowRadBits : BitVec 64 := ws.getD (wBRad + rowBV.toNat) 0#64
  let curRad : BitVec 64 := outWs.getD 4 0#64
  let newRadBV : BitVec 64 := f64MaxNonneg curRad rowRadBits
  have hNewRad := f64MaxNonneg_sound hR4F hR4S (hH_bRadPos rowFin).1 (hH_bRadPos rowFin).2
  have hLdRowRad := inBuf_load_u64 (k := wBRad + rowBV.toNat)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrow wBRad) hWsLenBRad)
    (by fperm hm : (array64 inPtr ws ⋆ _) m)
  have hStRad := store_array64 newRadBV (i := 4) (houtL ▸ (by decide : 4 < 6))
    (by fperm hm : (array64 outPtr outWs ⋆ _) m)
  let outWs1 := outWs.set 4 newRadBV
  have houtL1 : outWs1.length = 6 := by rw [List.length_set, houtL]
  have hmOut1 : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps v2fWs
      valWs resWs dWs jWs ⋆ (array64 outPtr outWs1 ⋆ R))
      (storeMem m i64 (outPtr + 32#64) newRadBV) := by
    have h := hStRad.2; fperm h
  sym => fsteps_nogrp; ftactic =>
  rename_i ldNv ldMe ldNn ldNc
  have hws5 : 5 < ws.length := Nat.lt_of_lt_of_le (by decide : 5 < 8) hH_ws8
  rw [show ldNv = BitVec.ofNat 32 nv from
        (u32_hi_eq (k := 8 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw [hH_nvEq]),
    show ldMe = BitVec.ofNat 32 me from
        (u32_lo_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw [hH_meEq]),
    show ldNn = BitVec.ofNat 32 nn from
        (u32_hi_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw [hH_nnEq]),
    show ldNc = BitVec.ofNat 32 nc from
        (u32_lo_eq (k := 24 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw [hH_ncEq]),
    show ws[40 / 8]'hws5 = ws.getD 5 0#64 by simp [List.getD, hws5]]
  clear ldNv ldMe ldNn ldNc hws5
  have hPRR : inPtr + (64 + 16 * (BitVec.ofNat 32 nn).setWidth 64 +
      8 * (BitVec.ofNat 32 nc).setWidth 64 +
      2 * (4 * (BitVec.ofNat 32 me).setWidth 64 + 7 &&& ~~~7) +
      8 * (BitVec.ofNat 32 nv).setWidth 64 + 8 * rowBV) =
      inPtr + BitVec.ofNat 64 (8 * (wBRad + rowBV.toNat)) := by
    rw [hNn64, hNc64, hAlMe, ← ha8Me, hNv64]
    congr 1; exact bv64_brad_off_bv nn nc mU32 nv rowBV
  rw [← hPRR] at hLdRowRad
  refine ⟨_, by simpa using hLdRowRad, ?_⟩; sym => fsteps_nogrp; ftactic =>
  rw [show outWs[32 / 8]'(houtL ▸ (by decide : 4 < 6)) = curRad by simp [curRad, houtL]]
  clear hLdRowRad hPRR
  refine wp_max_nonneg_wr (off := 32#64) (by simpa using hStRad.1) ?_
  clear hm hStRad; sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hCallRowW tmps (array64 outPtr outWs1 ⋆ R) _ _ htL hmOut1
    (fun tmpsW mW htLW hW0Ok hmW => ?_)
  let w0 := tmpsW.getD 0 fb64IndetWord
  obtain ⟨hZ30, hZ31, hZ32, hmZ3⟩ := p_scr_store_tmp_zero (k := 3) (htLW ▸ ht3) hmW
  have htLZ3 : (tmpsW.set 3 zeroW).length = nTmp := by rw [List.length_set, htLW]
  obtain ⟨hZ40, hZ41, hZ42, hmZ4⟩ := p_scr_store_tmp_zero (k := 4) (htLZ3 ▸ ht4) hmZ3
  have htLZ4 : ((tmpsW.set 3 zeroW).set 4 zeroW).length = nTmp := by rw [List.length_set, htLZ3]
  clear hmW hmZ3 hmOut1; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ30, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ31, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ32, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ40, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ41, ?_⟩; sym => fsteps_nogrp; ftactic =>
  refine ⟨by simpa using hZ42, ?_⟩; sym => fsteps_nogrp; ftactic =>
  clear hZ30 hZ31 hZ32 hZ40 hZ41 hZ42 hCallRowW
  floop_inv
    (inv := fun (col, ()) ml =>
      ∃ (tmps' : List Fb64Word) (eWs : Fin me → Fb64Word),
        col.toNat ≤ me ∧ tmps'.length = nTmp ∧
        tmps'.getD 0 fb64IndetWord = w0 ∧
        (tmps'.getD 3 fb64IndetWord).Wf ∧ (tmps'.getD 4 fb64IndetWord).Wf ∧
        (∀ c : Fin me, c.val < col.toNat →
          ((eWs c).rad_m = fb64IndetRad → (tmps'.getD 3 fb64IndetWord).rad_m = fb64IndetRad) ∧
          ∀ (M : MatC me me),
            (∀ r c' : Fin me,
              (jWs.getD (r.val * me + c'.val) fb64IndetWord).Encloses (M r c')) →
            (eWs c).Encloses
              ((if rowFin = c then (1 : CReal) else 0) -
                finSumC fun k => CReal.ofRat (rMat rowFin k) * M k c)) ∧
        ((tmps'.getD 3 fb64IndetWord).rad_m ≠ fb64IndetRad →
          (∀ c : Fin me, c.val < col.toNat →
            (eWs c).rad_m ≠ fb64IndetRad ∧ 0 ≤ fb64AbsHiRat (eWs c) ∧
            (fb64ToKrawIv (eWs c)).absMax ≤ fb64AbsHiRat (eWs c)) ∧
          (tmps'.getD 3 fb64IndetWord).Encloses
            (CReal.ofRat (prefixSumRat (fun c => fb64AbsHiRat (eWs c)) col.toNat)) ∧
          (tmps'.getD 4 fb64IndetWord).Encloses
            (CReal.ofRat (prefixSumRat (fun c => fb64AbsHiRat (eWs c) * boxRad c) col.toNat))) ∧
        (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
          valWs resWs dWs jWs ⋆ (array64 outPtr outWs1 ⋆ R)) ml)
    (μ := fun (col, ()) => me - col.toNat)
  · fjump
    refine ⟨_, fun _ => zeroW, Nat.zero_le _, htLZ4,
      by rw [getB_set_ne (by decide), getB_set_ne (by decide)],
      by rw [getB_set_ne (by decide), fb64List_getD_set_self (htLW ▸ ht3)]; exact zeroW_wf,
      by rw [fb64List_getD_set_self (htLZ3 ▸ ht4)]; exact zeroW_wf,
      fun c hc => absurd hc (Nat.not_lt_zero _),
      fun _ => ⟨fun c hc => absurd hc (Nat.not_lt_zero _),
        by
          rw [getB_set_ne (by decide), fb64List_getD_set_self (htLW ▸ ht3)]
          change zeroW.Encloses (CReal.ofRat (prefixSumRat _ 0))
          rw [prefixSumRat_zero, CReal.ofRat_zero]; exact zeroW_encloses_zero,
        by
          rw [fb64List_getD_set_self (htLZ3 ▸ ht4)]
          change zeroW.Encloses (CReal.ofRat (prefixSumRat _ 0))
          rw [prefixSumRat_zero, CReal.ofRat_zero]; exact zeroW_encloses_zero⟩, hmZ4⟩
  · rename_i ml ih tmps' eWs hcolLe htL' hT0 hW3Wf hW4Wf hEPre hFinPre hm'; clear hmZ4
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcolLt : col.toNat < me := slvsKraw_lt_of_mod32_64 hme65 (by assumption)
          have hStepC := slvsKraw_bv64_step hcolLt hme65
          let colFin : Fin me := ⟨col.toNat, hcolLt⟩
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hCallRj col hcolLt tmps' (array64 outPtr outWs1 ⋆ R) ml _ htL' hm'
            (fun tmpsR mR htLR hPresR hW5Ok hmR => ?_)
          clear hm'; sym => fsteps_nogrp; ftactic =>
          refine wp_join0_state' (α := List Fb64Word)
            (Inv := fun tmpsB mB =>
              tmpsB.length = nTmp ∧
              (∀ t : Nat, t < 5 → tmpsB.getD t fb64IndetWord = tmps'.getD t fb64IndetWord) ∧
              (tmpsB.getD 6 fb64IndetWord).Wf ∧
              (∀ (M : MatC me me),
                (∀ r c' : Fin me,
                  (jWs.getD (r.val * me + c'.val) fb64IndetWord).Encloses (M r c')) →
                (tmpsB.getD 6 fb64IndetWord).Encloses
                  ((if rowFin = colFin then (1 : CReal) else 0) -
                    finSumC fun k => CReal.ofRat (rMat rowFin k) * M k colFin)) ∧
              (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmpsB v2fWs
                valWs resWs dWs jWs ⋆ (array64 outPtr outWs1 ⋆ R)) mB)
            (fun Jb hJb => ?_) (fun _ tmpsB mB ⟨htLB, hPresB, hW6Wf, hW6Enc, hmB⟩ => ?_)
          · sym =>
              fsteps_nogrp
              · ftactic =>
                  have hEqFin : rowFin = colFin := Fin.ext (congrArg BitVec.toNat (by assumption))
                  refine wp_scr_from_f64 hFromF64 htLR ht7 hmR
                    (hcont := fun w7 m7 htL7 hwf7 hw7F hm7' => ?_)
                  clear hmR; have hw7One : w7.Encloses (1 : CReal) := by
                    have h := hw7F f64_one_bits.1
                    change w7.Encloses (CReal.ofRat (f64BitsToRat 0x3FF0000000000000#64)) at h
                    rwa [f64_one_bits.2] at h
                  sym => fsteps_nogrp; ftactic =>
                  refine wp_scr_binop hSub htL7 ht6 ht7 ht5
                    (fb64List_getD_set_self (htLR ▸ ht7))
                    (getB_set_ne (by decide)) hwf7 hW5Ok.1 hm7'
                    (hcont := fun w6 m6 htL6 hwf6 hw6Sub hm6' => ?_)
                  clear hm7'; sym => fsteps_nogrp; ftactic =>
                  exact hJb _ m6 ⟨htL6,
                    fun t ht => by
                      rw [getB_set_ne (Nat.ne_of_lt (Nat.lt_trans ht (by decide : 5 < 6))),
                        getB_set_ne (Nat.ne_of_lt (Nat.lt_trans ht (by decide : 5 < 7)))]
                      exact hPresR t ht,
                    by rw [fb64List_getD_set_self (htL7 ▸ ht6)]; exact hwf6,
                    fun M hM => by
                      rw [fb64List_getD_set_self (htL7 ▸ ht6), ite_eq_left hEqFin]
                      exact hw6Sub _ _ hw7One (hW5Ok.2 M hM), hm6'⟩
              · ftactic =>
                  have hNeFin : rowFin ≠ colFin := fun h => by
                    have hn : rowBV.toNat = col.toNat := congrArg (Fin.val (n := me)) h
                    exact (by assumption : rowBV ≠ col) (BitVec.eq_of_toNat_eq hn)
                  refine wp_scr_neg hNeg htLR ht6 ht5 hW5Ok.1 hmR
                    (hcont := fun w6 m6 htL6 hwf6 hw6Neg hm6' => ?_)
                  clear hmR; sym => fsteps_nogrp; ftactic =>
                  exact hJb _ m6 ⟨htL6,
                    fun t ht => by
                      rw [getB_set_ne (Nat.ne_of_lt (Nat.lt_trans ht (by decide : 5 < 6)))]
                      exact hPresR t ht,
                    by rw [fb64List_getD_set_self (htLR ▸ ht6)]; exact hwf6,
                    fun M hM => by
                      rw [fb64List_getD_set_self (htLR ▸ ht6), ite_eq_right hNeFin,
                        CReal.zero_sub]
                      exact hw6Neg _ (hW5Ok.2 M hM), hm6'⟩
          clear hmR; sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_scr_abs_hi hAbsHi htLB ht7 ht6 hW6Wf hmB
                (hcont := fun w7 m7 htL7 hwf7 hInd7 hFin7 hm7' => ?_)
              clear hmB; have hG7 : (tmpsB.set 7 w7).getD 7 fb64IndetWord = w7 :=
                fb64List_getD_set_self (htLB ▸ ht7)
            fsteps_nogrp
            ftactic =>
              refine wp_scr_binop hAdd htL7 ht3 ht3 ht7
                (by rw [getB_set_ne (by decide), hPresB 3 (by decide)]) hG7 hW3Wf hwf7
                hm7' (hcont := fun w3' m3 htL3 hwf3' hw3Add hm3' => ?_)
              clear hm7'
            fsteps_nogrp
            ftactic =>
              refine wp_scr_from_f64 hFromF64 htL3 ht8 hm3'
                (hcont := fun w8 m8 htL8 hwf8 hw8F hm8' => ?_)
              clear hm3'
              let colOff := 64 + 16 * (BitVec.ofNat 32 nn).setWidth 64 +
                8 * (BitVec.ofNat 32 nc).setWidth 64 +
                2 * (4 * (BitVec.ofNat 32 me).setWidth 64 + 7 &&& ~~~7) +
                8 * (BitVec.ofNat 32 nv).setWidth 64 + 8 * col
              have hColIdx : colOff.toNat / 8 = wBRad + col.toNat := by
                have h1 : colOff = BitVec.ofNat 64 (8 * (wBRad + col.toNat)) := by
                  dsimp only [colOff]; rw [hNn64, hNc64, hAlMe, ← ha8Me, hNv64]
                  exact bv64_brad_off_bv nn nc mU32 nv col
                rw [h1]
                exact colOff_div8_eq hH_nnLe hH_ncLe (mU32_le_2048 hH_meLe) hH_nvLe
                  (Nat.lt_of_lt_of_le hcolLt hH_meLe)
              have hwBRadLt : wBRad + col.toNat < ws.length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcolLt wBRad) hWsLenBRad
              have hColLtWs : colOff.toNat / 8 < ws.length := hColIdx.symm ▸ hwBRadLt
              have hw8Enc : w8.Encloses (CReal.ofRat (boxRad colFin)) := by
                have hWsCol : ws[colOff.toNat / 8]'hColLtWs =
                    ws.getD (wBRad + col.toNat) 0#64 := by
                  simp only [hColIdx, List.getD, List.getElem?_eq_getElem hwBRadLt,
                    Option.getD_some]
                change f64BitsIsFinite (ws[colOff.toNat / 8]'hColLtWs) = true →
                  w8.Encloses (CReal.ofRat (f64BitsToRat (ws[colOff.toNat / 8]'hColLtWs)))
                  at hw8F
                rw [hWsCol] at hw8F; rw [hH_bRadEq colFin]; exact hw8F (hH_bRadPos colFin).1
            fsteps_nogrp
            ftactic =>
              refine wp_scr_binop hMul htL8 ht9 ht7 ht8
                (by rw [getB_set_ne (by decide), getB_set_ne (by decide), hG7])
                (fb64List_getD_set_self (htL3 ▸ ht8)) hwf7 hwf8 hm8'
                (hcont := fun w9 m9 htL9 hwf9 hw9Mul hm9' => ?_)
              clear hm8'
            fsteps_nogrp
            ftactic =>
              refine wp_scr_binop hAdd htL9 ht4 ht4 ht9
                (by rw [getB_set_ne (by decide), getB_set_ne (by decide),
                  getB_set_ne (by decide), getB_set_ne (by decide),
                  hPresB 4 (by decide)])
                (fb64List_getD_set_self (htL8 ▸ ht9)) hW4Wf hwf9 hm9'
                (hcont := fun w4' m4 htL4 hwf4' hw4Add hm4' => ?_)
              clear hm9'
            fsteps_nogrp
            · tactic => exact hStepC.2.1
            · tactic =>
                have hG0' : (((((tmpsB.set 7 w7).set 3 w3').set 8 w8).set 9 w9).set 4 w4').getD
                    0 fb64IndetWord = w0 := by
                  rw [getB_set_ne (by decide), getB_set_ne (by decide),
                    getB_set_ne (by decide), getB_set_ne (by decide),
                    getB_set_ne (by decide), hPresB 0 (by decide), hT0]
                have hG3' : (((((tmpsB.set 7 w7).set 3 w3').set 8 w8).set 9 w9).set 4 w4').getD
                    3 fb64IndetWord = w3' := by
                  rw [getB_set_ne (by decide), getB_set_ne (by decide),
                    getB_set_ne (by decide), fb64List_getD_set_self (htL7 ▸ ht3)]
                have hG4' : (((((tmpsB.set 7 w7).set 3 w3').set 8 w8).set 9 w9).set 4 w4').getD
                    4 fb64IndetWord = w4' := fb64List_getD_set_self (htL9 ▸ ht4)
                have hStep := kraw_col_step_inv (rMat := rMat) (boxRad := boxRad)
                  (rowFin := rowFin) (colFin := colFin)
                  hcolLe hEPre hFinPre hW6Enc hInd7 hFin7 hw3Add hw8Enc hw9Mul hw4Add
                refine ⟨_, _, hStepC.2.2, htL4, hG0',
                  by rw [hG3']; exact hwf3', by rw [hG4']; exact hwf4',
                  by rw [hG3', hStepC.1]; exact hStep.1,
                  by rw [hG3', hG4', hStepC.1]; exact hStep.2, hm4'⟩
      · ftactic =>
          have hcolEq : col.toNat = me :=
            slvsKraw_eq_of_le_not_mod32_64 hme65 hcolLe (by assumption)
          clear hCallRj
          let w3 := tmps'.getD 3 fb64IndetWord
          let w4 := tmps'.getD 4 fb64IndetWord
          have hErr1 : ∀ rc : BitVec 64, rc ≠ slvs1OkKrawczyk → rc ≠ slvs1OkResidual → rc ≠ 0#64 →
              Q (rc, ()) ml := fun rc h1 h2 h0 =>
            hQ rc tmps' outWs1 ml h1 h2 htL' houtL1
              (by simp [outWs1, List.getD, houtL]) (by simp [outWs1, List.getD, houtL])
              (by simp [outWs1, List.getD, houtL]) (by simp [outWs1, List.getD, houtL])
              (by fperm hm') (fun hz => absurd hz h0)
          have hRd3 := p_scr_read_tmp hm' (j := 3) (htL' ▸ ht3) hW3Wf
          sym =>
            fsteps_nogrp
            ftactic => refine ⟨_, by simpa using hRd3.2.1, ?_⟩
            fsteps_nogrp
            · tactic => exact hErr1 _ (by decide) (by decide) (by decide)
            ftactic =>
              have hw3Fin : w3.rad_m ≠ fb64IndetRad := by assumption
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
                have hStK := store_array64 newKBV (i := 3) (houtL1 ▸ (by decide : 3 < 6))
                  (by fperm hm' : (array64 outPtr outWs1 ⋆ _) ml)
                let outWs2 := outWs1.set 3 newKBV
                have houtL2 : outWs2.length = 6 := by rw [List.length_set, houtL1]
                have hmOut2 : (array64 inPtr ws ⋆
                    PScrMem nTmp scrPtr nv me nn false tmps' v2fWs valWs resWs dWs jWs ⋆
                    (array64 outPtr outWs2 ⋆ R)) (storeMem ml i64 (outPtr + 24#64) newKBV) := by
                  have h := hStK.2; fperm h
                have hO := outWs_set43 houtL newRadBV newKBV
                have hErr2 : ∀ (rc : BitVec 64) (ts : List Fb64Word) (m2 : Mem 64),
                    rc ≠ slvs1OkKrawczyk → rc ≠ slvs1OkResidual → rc ≠ 0#64 →
                    ts.length = nTmp →
                    (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false ts v2fWs
                      valWs resWs dWs jWs ⋆ (array64 outPtr outWs2 ⋆ R)) m2 → Q (rc, ()) m2 :=
                  fun rc ts m2 h1 h2 h0 htl hm2 =>
                    hQ rc ts outWs2 m2 h1 h2 htl houtL2 hO.2.2.2.2.1 hO.2.2.2.2.2.1
                      hO.2.2.2.2.2.2.1 hO.2.2.2.2.2.2.2.1 (by fperm hm2) (fun hz => absurd hz h0)
                rw [show outWs1[24 / 8]'(houtL1 ▸ (by decide : 3 < 6)) = curK by
                  simp [outWs1, curK, houtL]]
                refine wp_max_nonneg_wr (off := 24#64) (by simpa using hStK.1) ?_
                clear hm' hStK hErr1 hRd3 hK3F hK3S hR4F hR4S hNv64 hNn64 hNc64
                  hAlMe ha8Me hWsLenBRad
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
                    have hNewKLeMax : f64BitsToRat newKBV ≤ kappaMax := by
                      have hKLe : f64BitsToRat krowBits ≤ kappaMax := by
                        rw [hH_kmaxEq]
                        exact (slvs_f64_nonneg_le_iff hKrowF hKrowS hH_kmaxPos.1 hH_kmaxPos.2).mp
                          (BitVec.le_def.mpr (Nat.le_of_not_lt (by assumption)))
                      rcases hNewK.2.2.2.2 with heq | heq
                      · exact heq.symm ▸ hK3Le
                      · exact heq.symm ▸ hKLe
                    have hRd0 := p_scr_read_tmp hmOut2 (j := 0) (htL' ▸ ht0)
                      (by rw [hT0]; exact hW0Ok.1)
                    rw [hT0, show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at hRd0
                    have hRd4 := p_scr_read_tmp hmOut2 (j := 4) (htL' ▸ ht4) hW4Wf
                    refine ⟨_, by simpa using hRd0.2.1, ?_⟩
                  fsteps_nogrp
                  · tactic =>
                      exact hErr2 _ tmps' _ (by decide) (by decide) (by decide) htL' hmOut2
                  ftactic =>
                    have hw0Fin : w0.rad_m ≠ fb64IndetRad := by assumption
                    refine ⟨_, by simpa using hRd4.2.1, ?_⟩
                  fsteps_nogrp
                  · tactic =>
                      exact hErr2 _ tmps' _ (by decide) (by decide) (by decide) htL' hmOut2
                  ftactic =>
                    clear hRd0 hRd4
                    refine wp_kraw_box_check hnTmp10 hFromF64 hAdd hSub hNonneg htL' hT0 rfl
                      hW0Ok.1 hW4Wf (hH_bRadPos rowFin).1 (hH_bRadEq rowFin) hmOut2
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
                      by rw [hH_bRadEq rowFin]; exact hNewRad.2.2.2.1,
                      krawRowWitness_of_nonneg hH_bRadNN (fun k => (hResOk k).2.1) hw0Fin hW0Ok.2
                        hw3Fin (fun c => (hEPre c (hcolEq ▸ c.isLt)).2)
                        (fun c => ⟨(hFinE c (hcolEq ▸ c.isLt)).1, (hFinE c (hcolEq ▸ c.isLt)).2.2⟩)
                        hFin3 hFin4 (Rat.le_trans hU3LeKrow hNewK.2.2.2.1)
                        hw5Enc hw6aAdd hw7aSub hnn1 hw6bSub hw7bSub hnn2⟩
            · tactic => exact hErr1 _ (by decide) (by decide) (by decide)

public theorem slvs1_krawczyk_row_check_wp (Γ : Env)
    (hRowW : Γ.Has "slvs1_krawczyk_row_w" slvs1KrawczykRowWSpec)
    (hRj : Γ.Has "slvs1_krawczyk_rj" slvs1KrawczykRjSpec)
    (hFromF64 : Γ.Has "brep_fb64_from_f64_bits" brepFb64FromF64BitsSpec)
    (hSub : Γ.Has "brep_fb64_sub" brepFb64SubSpec)
    (hNeg : Γ.Has "brep_fb64_neg" brepFb64NegSpec)
    (hAbsHi : Γ.Has "slvs_ball_abs_hi" slvsBallAbsHiSpec)
    (hAdd : Γ.Has "brep_fb64_add" brepFb64AddSpec)
    (hMul : Γ.Has "brep_fb64_mul" brepFb64MulSpec)
    (hAbsBits : Γ.Has "slvs_ball_abs_hi_f64_bits" slvsBallAbsHiF64BitsSpec)
    (hNonneg : Γ.Has "slvs_ball_nonneg" slvsBallNonnegSpec) :
    ∀ xs m Q X, slvs1KrawczykRowCheckSpec xs m Q X →
      Func.wp Γ slvs1_krawczyk_row_check.body xs m Q X := by
  have hbody : slvs1_krawczyk_row_check.body = krawczyk_row_check_pbody 160#64 false := by
    c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, rowBV, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, houtL,
      hK3F, hK3S, hK3Le, hR4F, hR4S, hResOk, hJOk, hrow, hQ⟩
  have hm0 : (array64 inPtr ws ⋆ PScrMem 10 scrPtr P.nVars P.mEqs P.nNodes false tmps v2fWs
      valWs resWs dWs jWs ⋆ array64 outPtr outWs ⋆ R) m := by
    rw [← hroF, ← pScrMem_10_eq]; exact hm
  exact krawczyk_row_check_core_wp Γ 10 false (by decide) inPtr scrPtr rowBV outPtr m Q X
    ws outWs P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax
    (P.boxXIv false) (fun (x : VecC P.nVars) k => evalDag P.toSlvsDag x (P.eqRoots k)) P.boxRad
      P.rMat
    tmps valWs resWs dWs jWs v2fWs R (krawHdrInfo_of_slvs1 hV hroF) hrow hResOk
    (fun tmps0 R0 m0 Q0 ht0 hm0' hk =>
      hRowW _ m0 Q0 X ⟨ws, P, tmps0, valWs, resWs, dWs, jWs, v2fWs, R0,
        by rw [pScrMem_10_eq, hroF]; exact hm0', hV, hroF, ⟨ht0, hLens.2⟩, hrow,
        fun k => ⟨(hResOk k).1, (hResOk k).2.2⟩,
        fun tmps' m' ht' _ hw0 hm' => hk tmps' m' ht' hw0 (by
            rw [← hroF, ← pScrMem_10_eq]; exact hm')⟩)
    (fun col hcol tmps0 R0 m0 Q0 ht0 hm0' hk =>
      hRj _ m0 Q0 X ⟨ws, P, tmps0, valWs, resWs, dWs, jWs, v2fWs, R0,
        by rw [pScrMem_10_eq, hroF]; exact hm0', hV, hroF, ⟨ht0, hLens.2⟩, hrow, hcol,
        fun r c => (hJOk r c).1,
        fun tmps' m' ht' hp hw5 hm' =>
          hk tmps' m' ht' hp hw5 (by rw [← hroF, ← pScrMem_10_eq]; exact hm')⟩)
    hFromF64 hSub hNeg hAbsHi hAdd hMul hAbsBits hNonneg hm0 hLens.1 houtL
    hK3F hK3S hK3Le hR4F hR4S
    (fun rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' hok =>
      hQ rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8
        (by rw [pScrMem_10_eq, hroF]; exact hm') hok)

public theorem slvsKraw_krawczyk_row_check_v2_wp (Γ : Env)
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
      Func.wp Γ Src.Slvs2KrawczykCheck.slvs2_krawczyk_row_check.body xs m Q X := by
  have hbody : Src.Slvs2KrawczykCheck.slvs2_krawczyk_row_check.body =
      krawczyk_row_check_pbody 512#64 true := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, rowBV, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, houtL,
      hK3F, hK3S, hK3Le, hR4F, hR4S, hResOk, hJOk, hrow, hQ⟩
  have hm0 : (array64 inPtr ws ⋆ PScrMem 32 scrPtr P.nVars P.mEqs P.nNodes false tmps v2fWs
      valWs resWs dWs jWs ⋆ array64 outPtr outWs ⋆ R) m := by
    rw [← hroF, ← pScrMem_32_eq]; exact hm
  exact krawczyk_row_check_core_wp Γ 32 true (by decide) inPtr scrPtr rowBV outPtr m Q X
    ws outWs P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax
    (slvs2BoxXIv P false) (fun (x : VecC P.nVars) k => evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))
      P.boxRad P.rMat
    tmps valWs resWs dWs jWs v2fWs R (krawHdrInfo_of_slvs2 hV hroF) hrow hResOk
    (fun tmps0 R0 m0 Q0 ht0 hm0' hk =>
      hRowW _ m0 Q0 X ⟨ws, P, tmps0, valWs, resWs, dWs, jWs, v2fWs, R0,
        by rw [pScrMem_32_eq, hroF]; exact hm0', hV, hroF, ⟨ht0, hLens.2⟩, hrow,
        fun k => ⟨(hResOk k).1, (hResOk k).2.2⟩,
        fun tmps' m' ht' _ hw0 hm' => hk tmps' m' ht' hw0 (by
            rw [← hroF, ← pScrMem_32_eq]; exact hm')⟩)
    (fun col hcol tmps0 R0 m0 Q0 ht0 hm0' hk =>
      hRj _ m0 Q0 X ⟨ws, P, tmps0, valWs, resWs, dWs, jWs, v2fWs, R0,
        by rw [pScrMem_32_eq, hroF]; exact hm0', hV, hroF, ⟨ht0, hLens.2⟩, hrow, hcol,
        fun r c => (hJOk r c).1,
        fun tmps' m' ht' hp hw5 hm' =>
          hk tmps' m' ht' hp hw5 (by rw [← hroF, ← pScrMem_32_eq]; exact hm')⟩)
    hFromF64 hSub hNeg hAbsHi hAdd hMul hAbsBits hNonneg hm0 hLens.1 houtL
    hK3F hK3S hK3Le hR4F hR4S
    (fun rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' hok =>
      hQ rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8
        (by rw [pScrMem_32_eq, hroF]; exact hm') hok)

/-! ## 5. Unified Parametric `krawczyk_verify` WP (fn 32) -/

private theorem krawczyk_verify_core_wp (Γ : Env) (nTmp : Nat) (isV2 : Bool)
    (inPtr scrPtr outPtr : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (ws outWs : List (BitVec 64)) (nv me nn nc : Nat) (kappaMax : Rat)
    (boxIv0 : Fin nv → KrawIv) (fEq : VecC nv → Fin me → CReal)
    (boxRad : Fin me → Rat) (rMat : Fin me → Fin me → Rat)
    (tmps valWs resWs dWs jWs : List Fb64Word) (v2fWs : List (BitVec 32))
    (R : Mem 64 → Prop)
    (hH : KrawHdrInfo ws nv me nn nc kappaMax boxRad rMat)
    (hCallRowCheck : ∀ (row : BitVec 64) (hrow : row.toNat < me)
      (tmps0 : List Fb64Word) (outWs0 : List (BitVec 64)) (m0 : Mem 64) (Q0 : Post [i64]),
      tmps0.length = nTmp → outWs0.length = 6 →
      f64BitsIsFinite (outWs0.getD 3 0#64) = true →
      (outWs0.getD 3 0#64) >>> 63 = 0#64 →
      f64BitsToRat (outWs0.getD 3 0#64) ≤ kappaMax →
      f64BitsIsFinite (outWs0.getD 4 0#64) = true →
      (outWs0.getD 4 0#64) >>> 63 = 0#64 →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps0 v2fWs
        valWs resWs dWs jWs ⋆ array64 outPtr outWs0 ⋆ R) m0 →
      (∀ (rc : BitVec 64) (tmps' : List Fb64Word) (outWs' : List (BitVec 64)) (m' : Mem 64),
        rc ≠ slvs1OkKrawczyk → rc ≠ slvs1OkResidual →
        tmps'.length = nTmp → outWs'.length = 6 →
        outWs'.getD 0 0#64 = outWs0.getD 0 0#64 →
        outWs'.getD 1 0#64 = outWs0.getD 1 0#64 →
        outWs'.getD 2 0#64 = outWs0.getD 2 0#64 →
        outWs'.getD 5 0#64 = outWs0.getD 5 0#64 →
        (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
          valWs resWs dWs jWs ⋆ array64 outPtr outWs' ⋆ R) m' →
        (rc = 0#64 →
          let kBits' := outWs'.getD 3 0#64
          let rBits' := outWs'.getD 4 0#64
          f64BitsIsFinite kBits' = true ∧ kBits' >>> 63 = 0#64 ∧
          f64BitsToRat (outWs0.getD 3 0#64) ≤ f64BitsToRat kBits' ∧
          f64BitsToRat kBits' ≤ kappaMax ∧
          f64BitsIsFinite rBits' = true ∧ rBits' >>> 63 = 0#64 ∧
          f64BitsToRat (outWs0.getD 4 0#64) ≤ f64BitsToRat rBits' ∧
          boxRad ⟨row.toNat, hrow⟩ ≤ f64BitsToRat rBits' ∧
          PKrawRowWitness nv me boxIv0 fEq rMat boxRad resWs jWs ⟨row.toNat, hrow⟩
            (f64BitsToRat kBits')) →
        Q0 (rc, ()) m') →
      Γ (cond isV2 "slvs2_krawczyk_row_check" "slvs1_krawczyk_row_check")
        [i64, i64, i64, i64] [i64] (inPtr, scrPtr, row, outPtr, ()) m0 Q0 X)
    (hm : (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps v2fWs
      valWs resWs dWs jWs ⋆ array64 outPtr outWs ⋆ R) m)
    (htL : tmps.length = nTmp) (houtL : outWs.length = 6)
    (hout3 : outWs.getD 3 0#64 = 0#64) (hout4 : outWs.getD 4 0#64 = 0#64)
    (hQ : ∀ (rc : BitVec 64) (tmps' : List Fb64Word) (outWs' : List (BitVec 64)) (m' : Mem 64),
      rc ≠ slvs1OkResidual → tmps'.length = nTmp → outWs'.length = 6 →
      outWs'.getD 0 0#64 = outWs.getD 0 0#64 →
      outWs'.getD 1 0#64 = outWs.getD 1 0#64 →
      outWs'.getD 2 0#64 = outWs.getD 2 0#64 →
      outWs'.getD 5 0#64 = outWs.getD 5 0#64 →
      (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
        valWs resWs dWs jWs ⋆ array64 outPtr outWs' ⋆ R) m' →
      (rc = slvs1OkKrawczyk →
        let kBits' := outWs'.getD 3 0#64
        let rBits' := outWs'.getD 4 0#64
        f64BitsIsFinite kBits' = true ∧ kBits' >>> 63 = 0#64 ∧
        0 ≤ f64BitsToRat kBits' ∧ f64BitsToRat kBits' ≤ kappaMax ∧
        f64BitsIsFinite rBits' = true ∧ rBits' >>> 63 = 0#64 ∧
        (∀ row : Fin me, boxRad row ≤ f64BitsToRat rBits') ∧
        (∀ row : Fin me,
          PKrawRowWitness nv me boxIv0 fEq rMat boxRad resWs jWs row (f64BitsToRat kBits'))) →
      Q (rc, ()) m') :
    Func.wp Γ (krawczyk_verify_pbody (BitVec.ofNat 64 (16 * nTmp)) isV2)
      (inPtr, scrPtr, outPtr, ()) m Q X := by
  dsimp only [Func.wp, krawczyk_verify_pbody]
  obtain ⟨hH_nvLe, hH_meLe, hH_nnLe, hH_ncLe, hH_ws8, hH_nvEq, hH_meEq, hH_nnEq, hH_ncEq,
    hH_kmaxEq, hH_kmaxPos, hH_kmaxNN, hH_bRadNN, hH_bRadEq, hH_bRadPos, hH_rMatEq,
      hH_wsLenRMat⟩ := hH
  have hme65 : me ≤ 65536 := Nat.le_trans hH_meLe (by decide)
  have hws8 := hH_ws8
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ldMe
      have hldMe : ldMe = BitVec.ofNat 32 me :=
        (u32_lo_eq (k := 16 / 8) (Nat.lt_of_lt_of_le (by decide) hH_ws8)).trans (by rw [hH_meEq])
      rw [hldMe]; clear ldMe hldMe
      floop_inv
        (inv := fun (row, ()) ml =>
          ∃ (tmps' : List Fb64Word) (outWs' : List (BitVec 64)),
            row.toNat ≤ me ∧ tmps'.length = nTmp ∧ outWs'.length = 6 ∧
            outWs'.getD 0 0#64 = outWs.getD 0 0#64 ∧
            outWs'.getD 1 0#64 = outWs.getD 1 0#64 ∧
            outWs'.getD 2 0#64 = outWs.getD 2 0#64 ∧
            outWs'.getD 5 0#64 = outWs.getD 5 0#64 ∧
            f64BitsIsFinite (outWs'.getD 3 0#64) = true ∧
            (outWs'.getD 3 0#64) >>> 63 = 0#64 ∧
            0 ≤ f64BitsToRat (outWs'.getD 3 0#64) ∧
            f64BitsToRat (outWs'.getD 3 0#64) ≤ kappaMax ∧
            f64BitsIsFinite (outWs'.getD 4 0#64) = true ∧
            (outWs'.getD 4 0#64) >>> 63 = 0#64 ∧
            (∀ r : Fin me, r.val < row.toNat → boxRad r ≤ f64BitsToRat (outWs'.getD 4 0#64)) ∧
            (∀ r : Fin me, r.val < row.toNat →
              PKrawRowWitness nv me boxIv0 fEq rMat boxRad resWs jWs r
                (f64BitsToRat (outWs'.getD 3 0#64))) ∧
            (array64 inPtr ws ⋆ PScrMem nTmp scrPtr nv me nn false tmps' v2fWs
              valWs resWs dWs jWs ⋆ array64 outPtr outWs' ⋆ R) ml)
        (μ := fun (row, ()) => me - row.toNat)
      · fjump
        refine ⟨tmps, outWs, Nat.zero_le _, htL, houtL, rfl, rfl, rfl, rfl,
          by rw [hout3]; decide, by rw [hout3]; decide,
          by rw [hout3, f64_zero_rat]; decide,
          by rw [hout3, f64_zero_rat]; exact hH_kmaxNN,
          by rw [hout4]; decide, by rw [hout4]; decide,
          fun r hr => absurd hr (Nat.not_lt_zero _),
          fun r hr => absurd hr (Nat.not_lt_zero _), hm⟩
      · rename_i ih tmps' outWs' hrowLe htL' houtL' ho0 ho1 ho2 ho5 hKF hKS hKNN hKLe
          hRF hRS hRadPre hWitPre hm'
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hrowLt : row.toNat < me := slvsKraw_lt_of_mod32_64 hme65 (by assumption)
              apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hCallRowCheck row hrowLt tmps' outWs' _ _ htL' houtL' hKF hKS hKLe hRF hRS hm'
                (fun rc tmps'' outWs'' m'' hrcNe1 hrcNe2 htL'' houtL''
                  ho0' ho1' ho2' ho5' hm'' hOk => ?_)
              have hStep := slvsKraw_bv64_step hrowLt hme65
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ rc tmps'' outWs'' m'' hrcNe2 htL'' houtL''
                      (ho0'.trans ho0) (ho1'.trans ho1) (ho2'.trans ho2) (ho5'.trans ho5) hm''
                      (fun h1 => absurd h1 hrcNe1)
                · tactic => exact hStep.2.1
                · tactic =>
                    have hrc0 : rc = 0#64 := by assumption
                    obtain ⟨hKF', hKS', hKMono, hKLe', hRF', hRS', hRMono, hRRow, hWitRow⟩ :=
                      hOk hrc0
                    refine ⟨tmps'', outWs'', hStep.2.2, htL'', houtL'',
                      ho0'.trans ho0, ho1'.trans ho1, ho2'.trans ho2, ho5'.trans ho5,
                      hKF', hKS', Rat.le_trans hKNN hKMono, hKLe', hRF', hRS',
                      fun r hr => ?_, fun r hr => ?_, hm''⟩
                    · rw [hStep.1] at hr
                      by_cases hre : r.val = row.toNat
                      · have hrf : r = ⟨row.toNat, hrowLt⟩ := Fin.ext hre
                        rw [hrf]; exact hRRow
                      · exact Rat.le_trans (hRadPre r (lt_of_le_ne hr hre)) hRMono
                    · rw [hStep.1] at hr
                      by_cases hre : r.val = row.toNat
                      · have hrf : r = ⟨row.toNat, hrowLt⟩ := Fin.ext hre
                        rw [hrf]; exact hWitRow
                      · exact pKrawRowWitness_mono (hWitPre r (lt_of_le_ne hr hre)) hKMono
          · tactic =>
              have hrowEq : row.toNat = me :=
                slvsKraw_eq_of_le_not_mod32_64 hme65 hrowLe (by assumption)
              exact hQ slvs1OkKrawczyk tmps' outWs' _ (by decide) htL' houtL' ho0 ho1 ho2 ho5 hm'
                (fun _ => ⟨hKF, hKS, hKNN, hKLe, hRF, hRS,
                  fun r => hRadPre r (hrowEq ▸ r.isLt),
                  fun r => hWitPre r (hrowEq ▸ r.isLt)⟩)

public theorem slvs1_krawczyk_verify_wp (Γ : Env)
    (hRowCheck : Γ.Has "slvs1_krawczyk_row_check" slvs1KrawczykRowCheckSpec) :
    ∀ xs m Q X, slvs1KrawczykVerifySpec xs m Q X →
      Func.wp Γ slvs1_krawczyk_verify.body xs m Q X := by
  have hbody : slvs1_krawczyk_verify.body = krawczyk_verify_pbody 160#64 false := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, houtL,
      hout3, hout4, hResOk, hJOk, hQ⟩
  have hm0 : (array64 inPtr ws ⋆ PScrMem 10 scrPtr P.nVars P.mEqs P.nNodes false tmps v2fWs
      valWs resWs dWs jWs ⋆ array64 outPtr outWs ⋆ R) m := by
    rw [← hroF, ← pScrMem_10_eq]; exact hm
  exact krawczyk_verify_core_wp Γ 10 false inPtr scrPtr outPtr m Q X
    ws outWs P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax
    (P.boxXIv false) (fun (x : VecC P.nVars) k => evalDag P.toSlvsDag x (P.eqRoots k)) P.boxRad
      P.rMat
    tmps valWs resWs dWs jWs v2fWs R (krawHdrInfo_of_slvs1 hV hroF)
    (fun row hrow tmps0 outWs0 m0 Q0 ht0 ho0 hKF hKS hKL hRF hRS hm0' hk =>
      hRowCheck _ m0 Q0 X ⟨ws, outWs0, P, tmps0, valWs, resWs, dWs, jWs, v2fWs, R,
        by rw [pScrMem_10_eq, hroF]; exact hm0', hV, hroF, ⟨ht0, hLens.2⟩, ho0,
        hKF, hKS, hKL, hRF, hRS, hResOk, hJOk, hrow,
        fun rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' hok =>
          hk rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8
            (by rw [← hroF, ← pScrMem_10_eq]; exact hm') hok⟩)
    hm0 hLens.1 houtL hout3 hout4
    (fun rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 hm' hok =>
      hQ rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7
        (by rw [pScrMem_10_eq, hroF]; exact hm') hok)

public theorem slvsKraw_krawczyk_verify_v2_wp (Γ : Env)
    (hRowCheck : Γ.Has "slvs2_krawczyk_row_check" slvs2KrawczykRowCheckSpec) :
    ∀ xs m Q X, slvs2KrawczykVerifySpec xs m Q X →
      Func.wp Γ Src.Slvs2KrawczykCheck.slvs2_krawczyk_verify.body xs m Q X := by
  have hbody : Src.Slvs2KrawczykCheck.slvs2_krawczyk_verify.body =
      krawczyk_verify_pbody 512#64 true := by c0_kernel_rfl
  rw [hbody]
  rintro ⟨inPtr, scrPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨ws, outWs, P, tmps, valWs, resWs, dWs, jWs, v2fWs, R, hm, hV, hroF, hLens, houtL,
      hout3, hout4, hResOk, hJOk, hQ⟩
  have hm0 : (array64 inPtr ws ⋆ PScrMem 32 scrPtr P.nVars P.mEqs P.nNodes false tmps v2fWs
      valWs resWs dWs jWs ⋆ array64 outPtr outWs ⋆ R) m := by
    rw [← hroF, ← pScrMem_32_eq]; exact hm
  exact krawczyk_verify_core_wp Γ 32 true inPtr scrPtr outPtr m Q X
    ws outWs P.nVars P.mEqs P.nNodes P.nConsts P.kappaMax
    (slvs2BoxXIv P false) (fun (x : VecC P.nVars) k => evalSlvs2Dag P.toSlvs2Dag x (P.eqRoots k))
      P.boxRad P.rMat
    tmps valWs resWs dWs jWs v2fWs R (krawHdrInfo_of_slvs2 hV hroF)
    (fun row hrow tmps0 outWs0 m0 Q0 ht0 ho0 hKF hKS hKL hRF hRS hm0' hk =>
      hRowCheck _ m0 Q0 X ⟨ws, outWs0, P, tmps0, valWs, resWs, dWs, jWs, v2fWs, R,
        by rw [pScrMem_32_eq, hroF]; exact hm0', hV, hroF, ⟨ht0, hLens.2⟩, ho0,
        hKF, hKS, hKL, hRF, hRS, hResOk, hJOk, hrow,
        fun rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' hok =>
          hk rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 h8
            (by rw [← hroF, ← pScrMem_32_eq]; exact hm') hok⟩)
    hm0 hLens.1 houtL hout3 hout4
    (fun rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7 hm' hok =>
      hQ rc tmps' outWs' m' h1 h2 h3 h4 h5 h6 h7
        (by rw [pScrMem_32_eq, hroF]; exact hm') hok)

#assert_std3 slvs1_krawczyk_row_w_wp
#assert_std3 slvsKraw_krawczyk_row_w_v2_wp
#assert_std3 slvs1_krawczyk_rj_wp
#assert_std3 slvsKraw_krawczyk_rj_v2_wp
#assert_std3 slvs1_krawczyk_row_check_wp
#assert_std3 slvsKraw_krawczyk_row_check_v2_wp
#assert_std3 slvs1_krawczyk_verify_wp
#assert_std3 slvsKraw_krawczyk_verify_v2_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawWp
