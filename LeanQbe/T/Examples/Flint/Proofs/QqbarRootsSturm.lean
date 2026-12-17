/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmCore
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmBody
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind

/-!
# FrameCalc WP Proof for `qqbar_roots_fmpq_poly_real_cert` (Fn 12) (`Proofs/QqbarRootsSturm.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 12: `qqbar_roots_fmpq_poly_real_cert` (`qqbarRootsFmpqPolyRealCertFullSpec`)

Proves full optional-NULL (`roots_out` / `ivals_out`) safety, full `RealRootCert` mathematical
soundness (strictly ascending disjoint IVT intervals + certified `QqbarIsoAt` unique real roots
exhausting all real roots of `P`), and complete arena/scratch frame reclamation.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarRootsDeps
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem rs_wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩
private theorem rs_wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
private theorem rs_bv64_lt56 {n : Nat} (h : n < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
private theorem rs_bv64_lt54 {n : Nat} (h : n < 2 ^ 54) : (BitVec.ofNat 64 n).toNat = n :=
  rs_bv64_lt56 (Nat.lt_trans h (by decide))
private theorem rs_lt56_add2 {n : Nat} (h : n < 2 ^ 54) : n + 2 < 2 ^ 56 :=
  Nat.lt_trans (Nat.add_lt_add_right h 2) (by decide)
private theorem rs_mul_lt64 {c n : Nat} (hc : c < 2 ^ 8) (hn : n < 2 ^ 56) : c * n < 2 ^ 64 :=
  Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' hc hn) (by decide)
private theorem rs_mul_le64 {c n : Nat} (hc : c < 2 ^ 8) (hn : n < 2 ^ 56) : c * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (rs_mul_lt64 hc hn)
private theorem rs_ge2_of_ne01 {n : Nat} (h0 : BitVec.ofNat 64 n ≠ 0#64)
    (h1 : BitVec.ofNat 64 n ≠ 1#64) : 2 ≤ n := by
  rcases n with _ | _ | n
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact Nat.le_add_left 2 n
private theorem rs_list_len2 {α : Type _} : ∀ {l : List α}, l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
private theorem rs_list_len2_of_sub1 {α : Type _} :
    ∀ {l : List α}, l.length - 1 = 1 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
private theorem rs_arena_align8 {k m : Nat} (hk : 0 < k) (hm : 0 < m) (hm7 : m < 16)
    (hk56 : k < 2 ^ 56) :
    (((if (BitVec.ofNat 64 k * BitVec.ofNat 64 (8 * m)).toNat = 0 then 8
      else (BitVec.ofNat 64 k * BitVec.ofNat 64 (8 * m)).toNat) + 7) / 8) * 8 =
      (8 * m) * k := by
  have hcLt : 8 * m < 2 ^ 8 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hm7 (by decide)) (by decide)
  have hmulLt : k * (8 * m) < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' hk56 hcLt) (by decide)
  have hto : (BitVec.ofNat 64 k * BitVec.ofNat 64 (8 * m)).toNat = (8 * m) * k := by
    rw [BitVec.toNat_mul, rs_bv64_lt56 hk56, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hcLt (by decide)), Nat.mod_eq_of_lt hmulLt, Nat.mul_comm]
  have hpos : 0 < (8 * m) * k := Nat.mul_pos (Nat.mul_pos (by decide) hm) hk
  simp only [hto, Nat.ne_of_gt hpos, ↓reduceIte]
  rw [Nat.mul_assoc, show 8 * (m * k) + 7 = 7 + 8 * (m * k) from Nat.add_comm _ _,
    Nat.add_mul_div_left 7 (m * k) (by decide : 0 < 8),
    show 7 / 8 = 0 from rfl, Nat.zero_add, Nat.mul_comm (m * k) 8, ← Nat.mul_assoc]

public section

private theorem rc_qqbarEmptySlot_to_withDom {rootsPtr : BitVec 64} {dH0 : BitVec 64 → Prop}
    {mS : Mem 64} (hHdr0 : QqbarHdrSlot rootsPtr mS)
    (hdom0 : ∀ k0, k0 ∈ mS ↔ dH0 k0) :
    ∀ mE, QqbarEmptySlot rootsPtr mE → WithDom (QqbarSlot rootsPtr) dH0 mE := by
  intro mE hE
  refine ⟨by
    unfold QqbarEmptySlot at hE
    obtain ⟨mP, mA, huPA, hdPA, ⟨c0', hcP⟩, hAcb⟩ := sep_iff.mp hE
    exact sep_iff.mpr ⟨mP, mA, huPA, hdPA,
      ⟨0, 0, [], rfl, c0', Nat.zero_le _, by decide, by simp only [array64]; fperm hcP⟩, hAcb⟩,
    fun k0 => by
      obtain ⟨ma, mb, hua, _, ⟨w0, w1, w2, hH⟩, hAcb0⟩ := sep_iff.mp hHdr0
      have hHr0 : region rootsPtr 24 ma := by
        have ha : array64 rootsPtr [w0, w1, w2] ma := by
          simp only [array64]
          rw [show rootsPtr + 8 + 8 = rootsPtr + 16#64 from by rw [BitVec.add_assoc]; rfl]
          fperm hH
        simpa using array64_to_region (by simp) ha
      have hAr0 : region (rootsPtr + 24#64) 80 mb := q_acbSlot_to_region80 hAcb0
      unfold QqbarEmptySlot at hE
      obtain ⟨mP, mA, huPA, _, ⟨c0', hcP⟩, hAcb1⟩ := sep_iff.mp hE
      have hHr1 : region rootsPtr 24 mP := by
        have ha : array64 rootsPtr [c0', 0#64, 0#64] mP := by
          simp only [array64]
          rw [show rootsPtr + 8 + 8 = rootsPtr + 16#64 from by rw [BitVec.add_assoc]; rfl]
          fperm hcP
        simpa using array64_to_region (by simp) ha
      have hAr1 : region (rootsPtr + 24#64) 80 mA := q_acbSlot_to_region80 hAcb1
      rw [← hdom0 k0, ← hua, ← huPA, union_eq, union_eq, mem_union_iff, mem_union_iff,
        region_to_memDom (by decide) hHr0 k0, region_to_memDom (by decide) hHr1 k0,
        region_to_memDom (by decide) hAr0 k0, region_to_memDom (by decide) hAr1 k0]⟩

private theorem rc_opt_region_to_memDom {ptr : BitVec 64} {n : Nat}
    {d : BitVec 64 → Prop} {P R : Mem 64 → Prop} {m : Mem 64}
    (hn : n ≤ 2 ^ 64)
    (hT : ptr ≠ 0#64 → P = region ptr n ∧ d = inRange ptr n)
    (hF : ptr = 0#64 → P = emp ∧ d = fun _ => False)
    (hm : (P ⋆ R) m) : (MemDom d ⋆ R) m := by
  by_cases hb : ptr = 0#64
  · rw [(hF hb).1] at hm; rw [(hF hb).2, memDom_empty]; exact hm
  · rw [(hT hb).1] at hm; rw [(hT hb).2]
    exact sep_mono (fun _ hr => region_to_memDom hn hr) hm

private theorem rc_arena_alloc_opt_wp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    {arenaPtr szBv : BitVec 64} {al : Nat} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (har : ar.Wf)
    (hal : (((if szBv.toNat = 0 then 8 else szBv.toNat) + 7) / 8) * 8 = al)
    (hm : (FlintArenaAt arenaPtr ar ⋆ R) m)
    (hk : ∀ ptr ar' (d : BitVec 64 → Prop) (P : Mem 64 → Prop) m',
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' (fun _ => False) d →
      (ptr ≠ 0#64 → P = region ptr al ∧ d = inRange ptr al) →
      (ptr = 0#64 → P = emp ∧ d = fun _ => False) →
      (FlintArenaAt arenaPtr ar' ⋆ P ⋆ R) m' → wp Γ Q X (k (ptr, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
      (Arg.var arenaPtr, Arg.var szBv, ()) k) m := by
  refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, R, har, hm, fun ptr m' hRes => ?_⟩
  dsimp only; rw [hal] at hRes
  rcases hRes with ⟨h0, hm'⟩ | ⟨hEq, hNe, _, har', hExt', hm'⟩
  · exact hk ptr ar (fun _ => False) emp m' har (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar _) (fun h => absurd h0 h) (fun _ => ⟨rfl, rfl⟩)
      (by fperm hm')
  · exact hk ptr (ar.bump al) (inRange ptr al) (region ptr al) m' har' hExt'
      (rc_conserves_bump (fun k0 => by rw [hEq])) (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h hNe) (by fperm hm')

local fc_recipe! rc_mono_poly (hExt hm out) :=
  "have $out := sep_mono (fun _ h => FmpqPolyAt.mono $hExt h) (by fperm $hm)"

local fc_recipe! rc_rat_slot (hm out) :=
  "have $out := sep_mono (fun _ h => q_bigRatAtRat_to_slot h) (by fperm $hm)"

local fc_recipe! rc_pack_ctx (hc1 hc2 hc3 hm out) :=
  "have $out := qqbarCtxPtrs_pack $hc1 $hc2 $hc3 (by fperm $hm)"



private def rcLinearOptOutExpr {rs : List Ty}
    (ctxPtr rootsPtr ivalsPtr rw : BitVec 64)
    (J2 : Cont [i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[]]) (fun _Js_1 => Blocks.cons (fun _p_33 =>
    Expr.group (sig := [[i64]]) (fun _Js_2 => Blocks.cons (fun p =>
    Expr.jump J2 (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var rootsPtr, Arg.imm 0, ()) } fun p_34 =>
    Expr.jnz (Arg.var p_34.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 104,
      ()) } fun p_35 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_35.fst,
      ()) } fun p_36 =>
    Expr.call (as := [i64]) (bs := []) "qqbar_init" (Arg.var p_36.fst, ()) fun _p_37 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 104,
      ()) } fun p_38 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_38.fst,
      ()) } fun p_39 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_set_fmpq" (Arg.var ctxPtr,
    Arg.var p_39.fst, Arg.var rw, ()) fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))
    (Expr.jump Js.fst (Arg.imm 1, ()))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var ivalsPtr, Arg.imm 0, ()) } fun p_33 =>
    Expr.jnz (Arg.var p_33.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_34 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_34.fst,
      ()) } fun p_35 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.imm 16,
      ()) } fun p_36 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_36.fst,
      ()) } fun p_37 => Expr.load i64 (Arg.var p_37.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_35.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_38 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_38.fst,
      ()) } fun p_39 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.imm 16,
      ()) } fun p_40 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_40.fst,
      ()) } fun p_41 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_41.fst, Arg.imm 8,
      ()) } fun p_42 => Expr.load i64 (Arg.var p_42.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_39.fst, Arg.imm 8,
      ()) } fun p_43 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_43.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_44 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_44.fst,
      ()) } fun p_45 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 16,
      ()) } fun p_46 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_46.fst,
      ()) } fun p_47 => Expr.load i64 (Arg.var p_47.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_45.fst, Arg.imm 16,
      ()) } fun p_48 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_48.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_49 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_49.fst,
      ()) } fun p_50 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 16,
      ()) } fun p_51 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_51.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_50.fst, Arg.imm 24,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.jump Js.fst ())))))
    (Expr.jump Js.fst ())

private theorem rc_linear_opt_out_wp {rs : List Ty} {Γ : Env}
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hSetFmpq : Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr rw : BitVec 64}
    {scrCap cap : Nat} {st stAdd : PoolState} {ar : ArenaState}
    {P : FmpqPoly} {rVal : Rat}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {mAdd : Mem 64}
    {Q : Post rs} {X : XPost} {J2 : Cont [i64]}
    (hPge2 : 2 ≤ P.length) (hdegCap : P.length - 1 ≤ cap) (_hcapLt : cap < 2 ^ 54)
    (hwfAdd : stAdd.Wf) (hExt0Add : st.Extends stAdd) (har : ar.Wf)
    (hCollapseR4 : ∀ {mX : Mem 64} {PX : Mem 64 → Prop},
      (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ PX) mX → (region scrPtr 64 ⋆ PX) mX)
    (hAdd2 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stAdd ar
      (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆
      BigRat.AtRat stAdd rw rVal ⋆ BigRat.AtRat stAdd (rw + 16#64) 1 ⋆
      BigRat.AtRat stAdd (rw + 32#64) (rVal - 1) ⋆ BigRat.AtRat stAdd (rw + 48#64) (rVal + 1) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt stAdd pPtr P ⋆ R) mAdd)
    (hJ2 : ∀ ok mF,
      (∃ (stF : PoolState) (arF : ArenaState) (dRootsF : BitVec 64 → Prop),
        (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
        arF.Wf ∧ ar.Extends arF ∧
        ar.Conserves arF (optDom rootsPtr dRoots) (optDom rootsPtr dRootsF) ∧
        (ok = 1#64 → ∃ Pr : FmpzPoly,
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
            (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ region scrPtr 64 ⋆
           OptQqbarIsoTailAt stF rootsPtr [(Pr, (CReal.ofRat rVal, 0))] cap dRootsF ⋆
           OptQqbarIsoIntervalTailAt stF ivalsPtr [(rVal - 1, rVal + 1)] cap ⋆
           FmpqPolyAt stF pPtr P ⋆ R) mF) ∧
        (ok = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
            (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ region scrPtr 64 ⋆
           OptQqbarAnySlotsAt rootsPtr cap dRootsF ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stF pPtr P ⋆ R) mF)) → J2 (ok, ()) mF) :
    wp Γ Q X (rcLinearOptOutExpr ctxPtr rootsPtr ivalsPtr rw J2) mAdd := by
  have hcap1 : 1 ≤ cap := Nat.le_trans (Nat.le_sub_of_add_le hPge2) hdegCap
  unfold rcLinearOptOutExpr
  refine wp_join0 (fun mIv =>
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stAdd ar
      (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆
     BigRat.AtRat stAdd rw rVal ⋆ BigRat.Slot (rw + 16#64) ⋆
     BigRat.Slot (rw + 32#64) ⋆ BigRat.Slot (rw + 48#64) ⋆
     OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
     OptQqbarIsoIntervalTailAt stAdd ivalsPtr [(rVal - 1, rVal + 1)] cap ⋆
     FmpqPolyAt stAdd pPtr P ⋆ R) mIv) ?_ ?_
  · -- `J8(1)`: optional `roots_out` init + `qqbar_set_fmpq`!
    intro _ mIv hmIv
    refine wp_join_vars1 (fun ok mR =>
      ∃ (stR : PoolState) (arR : ArenaState) (dRootsR : BitVec 64 → Prop),
        (ok = 0#64 ∨ ok = 1#64) ∧ stR.Wf ∧ st.Extends stR ∧
        arR.Wf ∧ ar.Extends arR ∧
        ar.Conserves arR (optDom rootsPtr dRoots) (optDom rootsPtr dRootsR) ∧
        (ok = 1#64 → ∃ Pr : FmpzPoly,
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stR arR
            (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ region scrPtr 64 ⋆
           OptQqbarIsoTailAt stR rootsPtr [(Pr, (CReal.ofRat rVal, 0))] cap dRootsR ⋆
           OptQqbarIsoIntervalTailAt stR ivalsPtr [(rVal - 1, rVal + 1)] cap ⋆
           FmpqPolyAt stR pPtr P ⋆ R) mR) ∧
        (ok = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stR arR
            (scrPtr + BitVec.ofNat 64 64) (scrCap - 64) ⋆ region scrPtr 64 ⋆
           OptQqbarAnySlotsAt rootsPtr cap dRootsR ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stR pPtr P ⋆ R) mR)) ?_ ?_
    · rintro _ ok mR hInv; exact hJ2 ok mR hInv
    · intro _ hJ8
      fguard_split hrtNz hrtZ
      · -- `roots_out != 0`: `qqbar_init` + `qqbar_set_fmpq(ctx, &roots_out[0], rw)`!
        unfold OptQqbarHdrSlotsAt at hmIv
        simp only [show rootsPtr ≠ 0#64 from hrtNz, ↓reduceIte] at hmIv
        obtain ⟨dH0, dTail0, hdRt0, hmSp⟩ :=
          rc_qqbarHdrSlotsAt_split_one (n := cap) hcap1 (by fperm hmIv)
        obtain ⟨mS, mRestS, huS, hdS, ⟨hHdr0, hdom0⟩, hRestS⟩ :=
          sep_iff.mp (by fperm hmSp : (WithDom (QqbarHdrSlot rootsPtr) dH0 ⋆ _) mIv)
        fsteps_straight
        rw [show rootsPtr + (0 : BitVec 64) * 104 = rootsPtr from by simp]
        have hmInit0 : (QqbarHdrSlot rootsPtr ⋆ _) mIv :=
          sep_iff.mpr ⟨mS, mRestS, huS, hdS, hHdr0, hRestS⟩
        fcall! hQqbarInit using hmInit0; rename_i mIn
        have hSlot0 := sep_mono (rc_qqbarEmptySlot_to_withDom hHdr0 hdom0)
          (by fperm : (QqbarEmptySlot rootsPtr ⋆ _) mIn)
        fsteps_straight
        rw [show rootsPtr + (0 : BitVec 64) * 104 = rootsPtr from by simp]
        fcall! hSetFmpq using hSlot0
        · rename_i stSf arSf dH0' mSf hwfSf hExtAddSf harSf hExtArSf hConsSf Pr hmSf _
          have hExt0Sf := PoolState.Extends.trans hExt0Add hExtAddSf
          have hSfa := sep_mono (fun _ h => OptQqbarIsoIntervalTailAt.mono hExtAddSf h)
            (by fperm hmSf)
          frecipe rc_mono_poly hExtAddSf hSfa hSfb
          frecipe rc_rat_slot hSfb hrw0S
          have hReg64 := hCollapseR4 (mX := mSf) (by fperm hrw0S)
          have hRtPack := rc_withDom_sep_pack (by fperm hReg64 :
            (WithDom (QqbarIsoAt stSf rootsPtr Pr (CReal.ofRat rVal, 0)) dH0' ⋆
             WithDom (QqbarHdrSlotsAt (rootsPtr + 104#64) (cap - 1)) dTail0 ⋆ _) mSf)
          have hOptTail := sep_mono (P := WithDom _ (fun k0 => dH0' k0 ∨ dTail0 k0))
            (P' := OptQqbarIsoTailAt stSf rootsPtr [(Pr, (CReal.ofRat rVal, 0))] cap
              (fun k0 => dH0' k0 ∨ dTail0 k0))
            (fun _ ⟨h1, h2⟩ => by
              unfold OptQqbarIsoTailAt; simp only [show rootsPtr ≠ 0#64 from hrtNz, ↓reduceIte]
              exact ⟨by simp only [QqbarIsoArrayAt, List.length_singleton,
                Nat.mul_one]; fperm h1, h2⟩) hRtPack
          have hConsFinal : ar.Conserves arSf (optDom rootsPtr dRoots)
              (optDom rootsPtr (fun k0 => dH0' k0 ∨ dTail0 k0)) := by
            intro k0; unfold optDom
            have h1 := hConsSf k0; have h2 := hdRt0 k0; grind
          fsteps_straight
          exact hJ8 1#64 mSf ⟨stSf, arSf, fun k0 => dH0' k0 ∨ dTail0 k0,
            Or.inr rfl, hwfSf, hExt0Sf, harSf, hExtArSf, hConsFinal,
            fun _ => ⟨Pr, by fperm hOptTail⟩, fun h => absurd h (by decide)⟩
        · rename_i stSf arSf dH0' mSf hwfSf hExtAddSf harSf hExtArSf hConsSf hmSf _
          have hExt0Sf := PoolState.Extends.trans hExt0Add hExtAddSf
          frecipe rc_mono_poly hExtAddSf hmSf hSfb
          frecipe rc_rat_slot hSfb hrw0S
          have hReg64 := hCollapseR4 (mX := mSf) (by fperm hrw0S)
          have hIvSl := rc_optIvTail_to_slots (ivals := [(rVal - 1, rVal + 1)]) (cap := cap)
            (by simpa using hcap1) (by fperm hReg64)
          have hAnyPack := rc_withDom_sep_pack (by fperm hIvSl :
            (WithDom (QqbarSlot rootsPtr) dH0' ⋆
             WithDom (QqbarHdrSlotsAt (rootsPtr + 104#64) (cap - 1)) dTail0 ⋆ _) mSf)
          have hOptAny := sep_mono (P := WithDom _ (fun k0 => dH0' k0 ∨ dTail0 k0))
            (P' := OptQqbarAnySlotsAt rootsPtr cap (fun k0 => dH0' k0 ∨ dTail0 k0))
            (fun _ ⟨h1, h2⟩ => by
              unfold OptQqbarAnySlotsAt; simp only [show rootsPtr ≠ 0#64 from hrtNz, ↓reduceIte]
              refine ⟨?_, h2⟩
              obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
              rw [(Nat.sub_add_cancel hcap1).symm]
              exact sep_iff.mpr ⟨ma, mb, hu1, hd1, Or.inl ha,
                qqbarHdrSlotsAt_to_anySlots hb⟩) hAnyPack
          have hConsFinal : ar.Conserves arSf (optDom rootsPtr dRoots)
              (optDom rootsPtr (fun k0 => dH0' k0 ∨ dTail0 k0)) := by
            intro k0; unfold optDom
            have h1 := hConsSf k0; have h2 := hdRt0 k0; grind
          fsteps_straight
          exact hJ8 0#64 mSf ⟨stSf, arSf, fun k0 => dH0' k0 ∨ dTail0 k0,
            Or.inl rfl, hwfSf, hExt0Sf, harSf, hExtArSf, hConsFinal,
            fun h => absurd h (by decide), fun _ => by fperm hOptAny⟩
      · -- `roots_out == 0`: `ok = 1`, pure witness `[c0, c1]`!
        frecipe rc_rat_slot hmIv hrw0S
        have hReg64 := hCollapseR4 (mX := mIv) (by fperm hrw0S)
        unfold OptQqbarHdrSlotsAt at hReg64
        simp only [show rootsPtr = 0#64 from hrtZ, ↓reduceIte] at hReg64
        fsteps_straight
        exact hJ8 1#64 mIv ⟨stAdd, ar, dRoots, Or.inr rfl, hwfAdd, hExt0Add,
          har, ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar _,
          fun _ => ⟨[], by
            unfold OptQqbarIsoTailAt; simp only [show rootsPtr = 0#64 from hrtZ, ↓reduceIte]
            fperm hReg64⟩,
          fun h => absurd h (by decide)⟩
  · -- Body of `if (ivals_out != 0)` copying `rw[2..3]` -> `ivals_out[0]`
    intro _ hJ4
    have hrw1S := sep_mono (P := BigRat.AtRat stAdd (rw + 16#64) 1) (P' := BigRat.Slot (rw + 16#64))
      (fun _ h => q_bigRatAtRat_to_slot h) (by fperm hAdd2)
    fguard_split hivNz hivZ
    · unfold OptQqbarIsoIntervalSlotsAt at hrw1S
      simp only [show ivalsPtr ≠ 0#64 from hivNz, ↓reduceIte] at hrw1S
      rw [(Nat.sub_add_cancel hcap1).symm] at hrw1S
      unfold QqbarIsoIntervalSlotsAt at hrw1S
      obtain ⟨hnLo, hdLo, hlLn, hsL1, hlLd, hsL2, hmC1⟩ := rc_copy_bigRat_slot
        (by fperm hrw1S : (BigRat.Slot ivalsPtr ⋆
          BigRat.AtRat stAdd (rw + 32#64) (rVal - 1) ⋆ _) mAdd)
      have hi0 : ivalsPtr + (0 : BitVec 64) * 32 = ivalsPtr := by simp
      have h2_16 : (2 : BitVec 64) * 16 = 32#64 := by decide
      have h3_16 : (3 : BitVec 64) * 16 = 48#64 := by decide
      fsteps_straight; rw [hi0, h2_16]
      refine rs_wp_ld hlLn ?_; fsteps_straight; refine rs_wp_st hsL1 ?_
      fsteps_straight; rw [hi0, h2_16]
      refine rs_wp_ld hlLd ?_; fsteps_straight; refine rs_wp_st hsL2 ?_
      generalize storeMem (storeMem mAdd i64 ivalsPtr hnLo) i64 (ivalsPtr + 8#64) hdLo =
        mIv1 at hmC1 ⊢
      obtain ⟨hnHi, hdHi, hlHn, hsH1, hlHd, hsH2, hmC2⟩ := rc_copy_bigRat_slot
        (by fperm hmC1 : (BigRat.Slot (ivalsPtr + 16#64) ⋆
          BigRat.AtRat stAdd (rw + 48#64) (rVal + 1) ⋆ _) mIv1)
      rw [show ivalsPtr + 16#64 + 8#64 = ivalsPtr + 24#64 from by
        rw [BitVec.add_assoc]; rfl] at hsH2 hmC2
      fsteps_straight; rw [hi0, h3_16]
      refine rs_wp_ld hlHn ?_; fsteps_straight; refine rs_wp_st hsH1 ?_
      fsteps_straight; rw [hi0, h3_16]
      refine rs_wp_ld hlHd ?_; fsteps_straight; refine rs_wp_st hsH2 ?_
      generalize storeMem (storeMem mIv1 i64 (ivalsPtr + 16#64) hnHi) i64 (ivalsPtr + 24#64) hdHi =
        mIv2 at hmC2 ⊢
      fsep_apply [q_bigRatAtRat_to_slot (p := rw + 32#64),
        q_bigRatAtRat_to_slot (p := rw + 48#64)] at hmC2
      fsteps_straight
      exact hJ4 mIv2 (by
        unfold OptQqbarIsoIntervalTailAt; simp only [show ivalsPtr ≠ 0#64 from hivNz, ↓reduceIte]
        simp only [QqbarIsoIntervalArrayAt, QqbarIsoIntervalAt, List.length_singleton, Nat.mul_one]
        rw [Nat.sub_add_cancel hcap1] at hmC2
        fperm hmC2)
    · fsep_apply [q_bigRatAtRat_to_slot (q := rVal - 1),
        q_bigRatAtRat_to_slot (q := rVal + 1)] at hrw1S
      unfold OptQqbarIsoIntervalSlotsAt at hrw1S
      simp only [show ivalsPtr = 0#64 from hivZ, ↓reduceIte] at hrw1S
      fsteps_straight
      exact hJ4 mAdd (by
        unfold OptQqbarIsoIntervalTailAt; simp only [show ivalsPtr = 0#64 from hivZ, ↓reduceIte]
        fperm hrw1S)

private def rcLinearBranchExpr (ctxPtr arbPtr poolPtr arenaPtr rootsPtr ivalsPtr pSf
    scrPtr scrCapBv arTopBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc" (Arg.var arbPtr,
    Arg.var (4#64 * 16#64), ()) fun p => Expr.load i64 (Arg.var pSf) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 8,
      ()) } fun p_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_1.fst,
      ()) } fun p_2 => Expr.load i64 (Arg.var p_2.fst) fun ld =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "bi_neg" (Arg.var poolPtr, Arg.var ld,
    ()) fun p_3 => Expr.load i64 (Arg.var pSf) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_4.fst,
      ()) } fun p_5 => Expr.load i64 (Arg.var p_5.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p_6 =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p_6.fst)
    (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p_7 => Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p_7.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p_8 =>
    Expr.store (t := i64) (Arg.var scrCapBv) (Arg.var p_8.fst)
    (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.ret (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
    (Expr.jump Js.fst (Arg.imm 18446744073709551615, ()))))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_7 => Expr.jnz (Arg.var p_7.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_3.fst,
      Arg.imm 0, ()) } fun p_8 =>
    Expr.jnz (Arg.var p_8.fst)
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize" (Arg.var poolPtr,
    Arg.var p.fst, Arg.var p_3.fst, Arg.var ld, ()) fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_9.fst,
      Arg.imm 0, ()) } fun p_10 => Expr.jnz (Arg.var p_10.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_11.fst, Arg.imm 16,
      ()) } fun p_12 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_12.fst,
      ()) } fun p_13 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_14 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "br_from_i64" (Arg.var poolPtr,
    Arg.var p_13.fst, Arg.var p_14.fst, ()) fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_15.fst, Arg.imm 0, ()) } fun p_16 =>
    Expr.jnz (Arg.var p_16.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_17 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_17.fst, Arg.imm 16,
      ()) } fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_18.fst,
      ()) } fun p_19 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_20.fst, Arg.imm 16,
      ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_21.fst,
      ()) } fun p_22 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub" (Arg.var poolPtr,
    Arg.var p_19.fst, Arg.var p.fst, Arg.var p_22.fst, ()) fun p_23 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_23.fst, Arg.imm 0, ()) } fun p_24 =>
    Expr.jnz (Arg.var p_24.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_25 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_25.fst, Arg.imm 16,
      ()) } fun p_26 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_26.fst,
      ()) } fun p_27 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_28 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_28.fst, Arg.imm 16,
      ()) } fun p_29 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_29.fst,
      ()) } fun p_30 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add" (Arg.var poolPtr,
    Arg.var p_27.fst, Arg.var p.fst, Arg.var p_30.fst, ()) fun p_31 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_31.fst, Arg.imm 0, ()) } fun p_32 =>
    Expr.jnz (Arg.var p_32.fst) (rcLinearOptOutExpr ctxPtr rootsPtr ivalsPtr p.fst Js.fst)
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))

private theorem rc_linear_branch_wp {Γ : Env}
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBrFromI64 : Γ.Has "br_from_i64" brFromI64OomSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hSetFmpq : Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pSf
      h0 h1 : BitVec 64}
    {scrCap cap : Nat} {st st2 : PoolState} {ar ar1 : ArenaState}
    {P : FmpqPoly} {c0 c1 : Int}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPge2 : 2 ≤ P.length) (hPne : P ≠ []) (hdegCap : P.length - 1 ≤ cap)
    (hcapLt : cap < 2 ^ 54) (hc1Pos : 0 < c1) (_hc1Ne0 : c1 ≠ 0)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC [c0, c1] z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (_hd0 : BigInt.Denotes st2 h0 c0) (_hd1 : BigInt.Denotes st2 h1 c1)
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2) (har : ar.Wf) (har1 : ar1.Wf)
    (hExtAr1 : ar.clearRetired.Extends ar1)
    (hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False) (inRange pSf (24 + 8 * P.length)))
    (hctx2 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 scrPtr scrCap ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st2 pSf [c0, c1] P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt st2 pPtr P ⋆ R) m2)
    (hQ : RcRealCertPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (rcLinearBranchExpr ctxPtr arbPtr poolPtr arenaPtr rootsPtr ivalsPtr pSf
      scrPtr (BitVec.ofNat 64 scrCap) (BitVec.ofNat 64 ar.top)) m2 := by
  have hal64 : (((if (4#64 * 16#64 : BitVec 64).toNat = 0 then 8
      else (4#64 * 16#64 : BitVec 64).toNat) + 7) / 8) * 8 = 64 := by decide
  unfold rcLinearBranchExpr
  obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (by fperm hctx2)
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by fperm hu2,
    fun rw m3 hrwRes => ?_⟩
  dsimp only; rw [hal64] at hrwRes
  have hRwU : ∃ u1 : Nat, u1 ≤ scrCap ∧ (rw ≠ 0#64 → u1 = 64 ∧ rw = scrPtr) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1
        (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ region scrPtr u1 ⋆
       MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st2 pSf [c0, c1] P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
       FmpqPolyAt st2 pPtr P ⋆ R) m3 := by
    rcases hrwRes with ⟨h0', hm3⟩ | ⟨hEq, _, hle, hm3⟩
    · refine ⟨0, Nat.zero_le _, fun h => absurd h0' h, ?_⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
      have hctx := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by fperm hm3)
      fperm hctx
    · refine ⟨64, hle, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
      have hctx := qqbarCtxPtrs_pack (scr := scrPtr + BitVec.ofNat 64 64)
        (cap := scrCap - 64) hsub.1 hsub.2.1 hsub.2.2 (by fperm hm3)
      fperm hctx
  obtain ⟨u1, hu1Le, hRwT, hm3⟩ := hRwU
  obtain ⟨cP3, hs3, tail3, _, hhs3L, _, _, hden3, hFlat3⟩ :=
    fmpzPolyAtCap_unpack (withDom_elim (by fperm hm3))
  obtain ⟨hh0, hh1, rfl⟩ := rs_list_len2 hhs3L
  obtain ⟨hhd0, hhd1, _⟩ := hden3
  simp only [List.cons_append, List.nil_append] at hFlat3
  have hldCP3 : loadVal m3 i64 pSf = some cP3 := loadVal_cell64 (by fperm hFlat3)
  have hldH0 : loadVal m3 i64 cP3 = some hh0 := by
    have := loadVal_array64 (i := 0) (by simp)
      (by fperm hFlat3 : (array64 cP3 (hh0 :: hh1 :: tail3) ⋆ _) m3)
    simpa using this
  fsteps_straight; refine rs_wp_ld hldCP3 ?_
  fsteps_straight; rw [show cP3 + (0 : BitVec 64) * 8 = cP3 from by simp]
  refine rs_wp_ld hldH0 ?_
  obtain ⟨h1_3, h2_3, h3_3, hu3⟩ := qqbarCtxPtrs_unpack (by fperm hm3)
  fcall! hBiNeg using hu3
  rename_i n0 st3 m4 hwf3 hExt23 hn0Res
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  frecipe rc_pack_ctx h1_3 h2_3 h3_3 hm hctx4
  obtain ⟨cP4, hs4, tail4, _, hhs4L, _, _, hden4, hFlat4⟩ :=
    fmpzPolyAtCap_unpack (withDom_elim (by fperm hctx4))
  obtain ⟨hh0', hh1', rfl⟩ := rs_list_len2 hhs4L
  obtain ⟨_, hhd1', _⟩ := hden4
  simp only [List.cons_append, List.nil_append] at hFlat4
  have hhhd1' : BigInt.Denotes st3 hh1' c1 := BigInt.Denotes.mono hExt23 hhd1'
  have hldCP4 : loadVal m4 i64 pSf = some cP4 := loadVal_cell64 (by fperm hFlat4)
  have hldH1' : loadVal m4 i64 (cP4 + 8#64) = some hh1' := by
    have := loadVal_array64 (i := 1) (by simp)
      (by fperm hFlat4 : (array64 cP4 (hh0' :: hh1' :: tail4) ⋆ _) m4)
    simpa using this
  have hDead1 := withDom_toMemDom (by fperm hctx4)
  obtain ⟨hsRelL, hmRelL⟩ := rc_qqbarCtx_release_frame har1 hExtAr1 hCons1 (by fperm hDead1)
  fsteps_straight; refine rs_wp_ld hldCP4 ?_
  fsteps_straight; rw [show (1 : BitVec 64) * 8 = 8#64 from by decide]
  refine rs_wp_ld hldH1' ?_; fsteps_straight; refine rs_wp_st hsRelL ?_
  generalize storeMem m4 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = m5 at hmRelL ⊢
  frecipe rc_mono_poly hExt23 hmRelL hm5P
  let rVal : Rat := (-c0 : Rat) / (c1 : Rat)
  refine wp_join_vars1 (fun ok mF =>
    ∃ (stF : PoolState) (arF : ArenaState) (dRootsF : BitVec 64 → Prop),
      (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
      arF.Wf ∧ ar.Extends arF ∧
        ar.Conserves arF (optDom rootsPtr dRoots) (optDom rootsPtr dRootsF) ∧
      (ok = 1#64 → ∃ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
          (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ region scrPtr u1 ⋆
         OptQqbarIsoTailAt stF rootsPtr [(Pr, (CReal.ofRat rVal, 0))] cap dRootsF ⋆
         OptQqbarIsoIntervalTailAt stF ivalsPtr [(rVal - 1, rVal + 1)] cap ⋆
         FmpqPolyAt stF pPtr P ⋆ R) mF) ∧
      (ok = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
          (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ region scrPtr u1 ⋆
         OptQqbarAnySlotsAt rootsPtr cap dRootsF ⋆
         OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
         FmpqPolyAt stF pPtr P ⋆ R) mF)) ?_ ?_
  · rintro _ ok mF ⟨stF, arF, dRootsF, hok01, hwfF, hExt0F, harF, hExtAr0F, hCons0F, hOkF, hFlF⟩
    rcases hok01 with rfl | rfl
    · have hArbF := qqbarCtxPtrs_to_arbCtx (by fperm (hFlF rfl))
      obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu1Le
        (by fperm hArbF)
      fsteps_straight; refine rs_wp_st hs1 ?_; fsteps_straight; refine rs_wp_st hs2 ?_
      generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mR0 at hmR ⊢
      have hctxR := qqbarCtxPtrs_of_arbCtx (by fperm hmR)
      refine wp_join_vars1 (fun ret mRet => ret = qqbarErrCount ∧ mR0 = mRet)
        (fun _ _ _ ⟨hEq, hM⟩ => by
          subst hEq; subst hM; fsteps_straight
          exact (hQ qqbarErrCount stF arF dRootsF mR0
            hwfF hExt0F harF hExtAr0F hCons0F).2 rfl (by fperm hctxR))
        (fun _ hJ6 => by fguard; fsteps_straight; exact hJ6 qqbarErrCount mR0 ⟨rfl, rfl⟩)
    · obtain ⟨Pr, hmF1⟩ := hOkF rfl
      have hArbF := qqbarCtxPtrs_to_arbCtx (by fperm hmF1)
      obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu1Le
        (by fperm hArbF)
      fsteps_straight; refine rs_wp_st hs1 ?_; fsteps_straight; refine rs_wp_st hs2 ?_
      generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mR0 at hmR ⊢
      have hctxR := qqbarCtxPtrs_of_arbCtx (by fperm hmR)
      refine wp_join_vars1 (fun ret mRet => ret = 1#64 ∧ mR0 = mRet)
        (fun _ _ _ ⟨hEq, hM⟩ => by
          subst hEq; subst hM; fsteps_straight
          exact (hQ 1#64 stF arF dRootsF mR0 hwfF hExt0F harF hExtAr0F hCons0F).1
            (by decide) [(Pr, (CReal.ofRat rVal, 0))] [(rVal - 1, rVal + 1)]
            hPne rfl rfl (Nat.le_trans (Nat.le_sub_of_add_le hPge2) hdegCap)
            (linear_realRootCert hc1Pos hPge2 hEquivPsf) (by fperm hctxR))
        (fun _ hJ6 => by fguard; fsteps_straight; exact hJ6 1#64 mR0 ⟨rfl, rfl⟩)
  · intro J2 hJ2
    have hFailRw0 : ∀ {stX : PoolState} {mX : Mem 64}, stX.Wf → st.Extends stX →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar
          (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ region scrPtr u1 ⋆
         OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
         FmpqPolyAt stX pPtr P ⋆ R) mX →
        J2 (0#64, ()) mX := fun {stX mX} hwfX hExtX hmX => by
      have hAny := rc_optHdrSlots_to_anySlots (by fperm hmX)
      exact hJ2 0#64 mX ⟨stX, ar, dRoots, Or.inl rfl, hwfX, hExtX, har,
        ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar _,
        fun h => absurd h (by decide), fun _ => by fperm hAny⟩
    have h16_1 : (1#64 : BitVec 64) * 16 = 16#64 := by decide
    have h16_2 : (2#64 : BitVec 64) * 16 = 32#64 := by decide
    have h16_3 : (3#64 : BitVec 64) * 16 = 48#64 := by decide
    fguard_split hrwNz _
    · fguard_split hn0Ok _
      · obtain ⟨rfl, hrwEq⟩ := hRwT hrwNz
        rcases hn0Res with hoom | hn0Den
        · exact absurd hoom hn0Ok
        · have hR4 := rc_region64_to_bigRatSlots4 (p := rw) (by rw [hrwEq]; fperm hm5P)
          have hCollapseR4 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
              (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
               BigRat.Slot (rw + 48#64) ⋆ PX) mX → (region scrPtr 64 ⋆ PX) mX :=
            fun {PX mX} h => by
              have hr := rc_bigRatSlots4_to_region64 (by fperm h)
              rw [hrwEq] at hr; exact hr
          obtain ⟨hc1, hc2, hc3, hu5⟩ := qqbarCtxPtrs_unpack (by fperm hR4)
          fsteps_straight
          fcall! hBrNorm using hu5 (on_fail :=
            rename_i stN mN hwfN hExt3N hmN _
            frecipe rc_pack_ctx hc1 hc2 hc3 hmN hctxN
            frecipe rc_mono_poly hExt3N hctxN hmN1
            have hReg := hCollapseR4 (mX := mN) (by fperm hmN1)
            fsteps_straight
            exact hFailRw0 hwfN (PoolState.Extends.trans hExt03 hExt3N) (by fperm hReg))
          rename_i stN mN hwfN hExt3N hzd hmN _
          have hExt0N := PoolState.Extends.trans hExt03 hExt3N
          frecipe rc_pack_ctx hc1 hc2 hc3 hmN hctxN
          frecipe rc_mono_poly hExt3N hctxN hmN1
          have hAtRat0 := sep_mono (P := BigRat.At stN rw (BigRat.mkNorm (-c0) c1 hzd))
            (P' := BigRat.AtRat stN rw rVal)
            (fun _ h => by
              have hr : (BigRat.mkNorm (-c0) c1 hzd).toRat = rVal := by
                dsimp only [rVal]; rw [rc_mkNorm_val hzd]; grind
              unfold BigRat.AtRat; rw [← hr, BigRat.ofRat_toRat]; exact h) (by fperm hmN1)
          obtain ⟨_, _, _, huN⟩ := qqbarCtxPtrs_unpack (by fperm hAtRat0)
          fsteps_straight
          have huN' := huN
          rw [← show 1#64 * 16#64 = 16#64 from by decide] at huN'
          fcall! hBrFromI64 using huN' (on_fail :=
            rename_i st1' m1' hwf1' hExtN1 hm1' _
            rw [show 1#64 * 16#64 = 16#64 from by decide] at hm1'
            frecipe rc_pack_ctx hc1 hc2 hc3 hm1' hctx1'
            frecipe rc_mono_poly hExtN1 hctx1' h1'b
            frecipe rc_rat_slot h1'b hr0S
            have hReg := hCollapseR4 (mX := m1') (by fperm hr0S)
            fsteps_straight
            exact hFailRw0 hwf1' (PoolState.Extends.trans hExt0N hExtN1) (by fperm hReg))
          rename_i st1' m1' hwf1' hExtN1 hm1' _
          rw [show 1#64 * 16#64 = 16#64 from by decide] at hm1'
          have hExt01' := PoolState.Extends.trans hExt0N hExtN1
          frecipe rc_pack_ctx hc1 hc2 hc3 hm1' hctx1'
          have h1'a := sep_mono (P' := BigRat.AtRat st1' rw rVal)
            (fun _ h => BigRat.At.mono hExtN1 h)
            (by fperm hctx1' : (BigRat.AtRat stN rw rVal ⋆ _) m1')
          frecipe rc_mono_poly hExtN1 h1'a h1'b
          fsteps_straight; rw [h16_2, h16_1]
          refine rc_br_bin_disj_call hBrSub (ctxPtr := ctxPtr) (polyPtr := polyPtr)
            (arbPtr := arbPtr) (arenaPtr := arenaPtr) (ar := ar)
            (scrPtr := scrPtr + 64#64) (scrCap := scrCap - 64) (qa := rVal) (qb := 1)
            (R := BigRat.Slot (rw + 48#64) ⋆ OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
              OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ FmpqPolyAt st1' pPtr P ⋆ R) hwf1'
            (by
              rw [show ((1#64 : BitVec 64).toInt : Rat) = 1 from by decide] at h1'b
              fperm h1'b)
            (fun rcSub stSub mSub _ hwfSub hExt1Sub => ⟨?_, ?_⟩)
          · rintro rfl hmSub
            have hExt0Sub := PoolState.Extends.trans hExt01' hExt1Sub
            frecipe rc_mono_poly hExt1Sub hmSub hSub1
            fguard; fsteps_straight; rw [h16_3, h16_1]
            refine rc_br_bin_disj_call hBrAdd (ctxPtr := ctxPtr) (polyPtr := polyPtr)
              (arbPtr := arbPtr) (arenaPtr := arenaPtr) (ar := ar)
              (scrPtr := scrPtr + 64#64) (scrCap := scrCap - 64) (qa := rVal) (qb := 1)
              (R := BigRat.AtRat stSub (rw + 32#64) (rVal - 1) ⋆
                OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
                OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ FmpqPolyAt stSub pPtr P ⋆ R)
              hwfSub (by fperm hSub1)
              (fun rcAdd stAdd mAdd _ hwfAdd hExtSubAdd => ⟨?_, ?_⟩)
            · rintro rfl hmAdd
              have hExt0Add := PoolState.Extends.trans hExt0Sub hExtSubAdd
              have hAdd1 := sep_mono (P' := BigRat.AtRat stAdd (rw + 32#64) (rVal - 1))
                (fun _ h => BigRat.At.mono hExtSubAdd h)
                (by fperm hmAdd : (BigRat.AtRat stSub (rw + 32#64) (rVal - 1) ⋆ _) mAdd)
              frecipe rc_mono_poly hExtSubAdd hAdd1 hAdd2
              fguard
              exact rc_linear_opt_out_wp hQqbarInit hSetFmpq hPge2 hdegCap hcapLt
                hwfAdd hExt0Add har hCollapseR4 (by fperm hAdd2) hJ2
            · rintro rfl hmAdd
              frecipe rc_mono_poly hExtSubAdd hmAdd hAdd2
              fsep_apply [q_bigRatAtRat_to_slot (q := rVal), q_bigRatAtRat_to_slot (q := 1),
                q_bigRatAtRat_to_slot (q := rVal - 1)] at hAdd2
              have hReg := hCollapseR4 (mX := mAdd) (by fperm hAdd2)
              fguard; fsteps_straight
              exact hFailRw0 hwfAdd (PoolState.Extends.trans hExt0Sub hExtSubAdd)
                (by fperm hReg)
          · rintro rfl hmSub
            frecipe rc_mono_poly hExt1Sub hmSub hSub1
            fsep_apply [q_bigRatAtRat_to_slot (q := rVal), q_bigRatAtRat_to_slot (q := 1)] at hSub1
            have hReg := hCollapseR4 (mX := mSub) (by fperm hSub1)
            fguard; fsteps_straight
            exact hFailRw0 hwfSub (PoolState.Extends.trans hExt01' hExt1Sub) (by fperm hReg)
      · fsteps_straight; exact hFailRw0 hwf3 hExt03 (by fperm hm5P)
    · fsteps_straight; exact hFailRw0 hwf3 hExt03 (by fperm hm5P)

private def rcDeg2SturmBuildExpr {rs : List Ty} (ctxPtr pSf sturm tmpIv tmpEnc : BitVec 64)
    (J2 : Cont [i64]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var sturm, Arg.imm 0, ()) } fun p_5 =>
    Expr.jnz (Arg.var p_5.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
          args := (Arg.var tmpIv, Arg.imm 0, ()) } fun p_6 =>
        Expr.jnz (Arg.var p_6.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
              args := (Arg.var tmpEnc, Arg.imm 0, ()) } fun p_7 =>
            Expr.jnz (Arg.var p_7.fst)
              (Expr.load i64 (Arg.var ctxPtr) fun ld =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_sturm_build"
                  (Arg.var ld, Arg.var sturm, Arg.var pSf, ()) fun p =>
                  Expr.jump J2 (Arg.var p.fst, ()))
              (Expr.jump J2 (Arg.imm 0, ())))
          (Expr.jump J2 (Arg.imm 0, ())))
      (Expr.jump J2 (Arg.imm 0, ()))

private theorem rc_deg2_sturm_build_wp {rs : List Ty} {Γ : Env}
    (hSturmBuild : Γ.Has "qqbar_sturm_build" qqbarSturmBuildSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pSf
      sturm tmpIv tmpEnc : BitVec 64}
    {scrCap cap plen deg : Nat} {st st2 : PoolState} {ar ar5 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly}
    {dRoots dSt dIv dEn : BitVec 64 → Prop} {PSt PIv PEn R : Mem 64 → Prop}
    {m5 : Mem 64} {Q : Post rs} {X : XPost} {J2 : Cont [i64]}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPlenLt : P.length < 2 ^ 54) (hPsfGe2 : 2 ≤ Psf.length) (hPsfLeP : Psf.length ≤ P.length)
    (hplenEq : plen = Psf.length) (hdegEq : deg = plen - 1) (_hdeg2 : 2 ≤ deg)
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2)
    (har5 : ar5.Wf) (hExt05 : ar.clearRetired.Extends ar5)
    (hC05 : ar.clearRetired.Conserves ar5 (fun _ => False)
      (fun k0 => ((inRange pSf (24 + 8 * P.length) k0 ∨ dSt k0) ∨ dIv k0) ∨ dEn k0))
    (hStT : sturm ≠ 0#64 →
      PSt = region sturm (24 * (deg + 2)) ∧ dSt = inRange sturm (24 * (deg + 2)))
    (hStF : sturm = 0#64 → PSt = emp ∧ dSt = fun _ => False)
    (hIvT : tmpIv ≠ 0#64 → PIv = region tmpIv (32 * deg) ∧ dIv = inRange tmpIv (32 * deg))
    (hIvF : tmpIv = 0#64 → PIv = emp ∧ dIv = fun _ => False)
    (hEnT : tmpEnc ≠ 0#64 → PEn = region tmpEnc (80 * deg) ∧ dEn = inRange tmpEnc (80 * deg))
    (hEnF : tmpEnc = 0#64 → PEn = emp ∧ dEn = fun _ => False)
    (hm5 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 scrPtr scrCap ⋆
      PSt ⋆ PIv ⋆ PEn ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt st2 pPtr P ⋆ R) m5)
    (hJ2 : ∀ scnt m6,
      (∃ (st6 : PoolState) (ar6 : ArenaState) (dDead6 : BitVec 64 → Prop),
        st6.Wf ∧ st.Extends st6 ∧ ar6.Wf ∧ ar.clearRetired.Extends ar6 ∧
        (scnt = 0#64 →
          ar.clearRetired.Conserves ar6 (fun _ => False) dDead6 ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6 scrPtr scrCap ⋆
           MemDom dDead6 ⋆ MemDom ar.retired ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt st6 pPtr P ⋆ R) m6) ∧
        (scnt ≠ 0#64 → ∃ (sturmPolys : List FmpzPoly) (dSturm6 dTail6 : BitVec 64 → Prop),
          sturmPolys.length = scnt.toNat ∧ scnt.toNat ≤ plen ∧ IsSturmChain sturmPolys Psf ∧
          ar.clearRetired.Conserves ar6 (fun _ => False)
            (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSturm6 k0 ∨ dTail6 k0) ∨
              inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6 scrPtr scrCap ⋆
           WithDom (FmpzPolyArrayAt st6 sturm sturmPolys) dSturm6 ⋆
           MemDom dTail6 ⋆
           QqbarIsoIntervalSlotsAt tmpIv deg ⋆ AcbSlotsAt tmpEnc deg ⋆
           MemDom ar.retired ⋆
           WithDom (FmpzPolyAtCap st6 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt st6 pPtr P ⋆ R) m6)) → J2 (scnt, ()) m6) :
    wp Γ Q X (rcDeg2SturmBuildExpr ctxPtr pSf sturm tmpIv tmpEnc J2) m5 := by
  have hPsf54 : Psf.length < 2 ^ 54 := Nat.lt_of_le_of_lt hPsfLeP hPlenLt
  have hplen54 : plen < 2 ^ 54 := hplenEq ▸ hPsf54
  have hdeg54 : deg < 2 ^ 54 := hdegEq ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hplen54
  have hdeg56 : deg < 2 ^ 56 := Nat.lt_trans hdeg54 (by decide)
  have hdegP2Eq : plen + 1 = deg + 2 := by
    rw [hdegEq, ← Nat.sub_add_comm (Nat.le_trans (by decide) (hplenEq ▸ hPsfGe2))]; rfl
  have hdegP2_56 : deg + 2 < 2 ^ 56 := rs_lt56_add2 hdeg54
  unfold rcDeg2SturmBuildExpr
  have hFailAlloc : J2 (0#64, ()) m5 := by
    have hPsfM := withDom_toMemDom (by fperm hm5)
    have ha1 := rc_opt_region_to_memDom (rs_mul_le64 (by decide) hdegP2_56) hStT hStF
      (by fperm hPsfM)
    have ha2 := rc_opt_region_to_memDom (rs_mul_le64 (by decide) hdeg56) hIvT hIvF (by fperm ha1)
    have ha3 := rc_opt_region_to_memDom (rs_mul_le64 (by decide) hdeg56) hEnT hEnF (by fperm ha2)
    have hmA := memDom_merge (by
      fperm ha3 : (MemDom (inRange pSf (24 + 8 * P.length)) ⋆ MemDom dSt ⋆ _) m5)
    have hmB := memDom_merge (by
      fperm hmA : (MemDom (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dSt k0) ⋆
        MemDom dIv ⋆ _) m5)
    have hmC := memDom_merge (by
      fperm hmB : (MemDom (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSt k0) ∨ dIv k0) ⋆
        MemDom dEn ⋆ _) m5)
    exact hJ2 0#64 m5 ⟨st2, ar5, _, hwf2, hExt02, har5, hExt05,
      fun _ => ⟨hC05, by fperm hmC⟩, fun h => absurd rfl h⟩
  fguard_split hstNz _
  · fguard_split hivNz _
    · fguard_split henNz _
      · rw [(hStT hstNz).1, (hIvT hivNz).1, (hEnT henNz).1] at hm5
        have hdStEq := (hStT hstNz).2; have hdIvEq := (hIvT hivNz).2; have hdEnEq := (hEnT henNz).2
        have hStHdr := rc_region_to_fmpzPolyHdrSlotsAt_withDom (plen + 1) sturm
          (rs_mul_le64 (by decide) (hdegP2Eq ▸ hdegP2_56))
          (by rw [hdegP2Eq]; fperm hm5)
        rw [hdegP2Eq] at hStHdr
        have hStHdr' : (WithDom (FmpzPolyHdrSlotsAt sturm (plen + 1))
            (inRange sturm (24 * (deg + 2))) ⋆
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 scrPtr scrCap ⋆
             region tmpIv (32 * deg) ⋆ region tmpEnc (80 * deg) ⋆
             WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
             MemDom ar.retired ⋆ OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
             OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ FmpqPolyAt st2 pPtr P ⋆ R)) m5 := by
          rw [hdegP2Eq]; fperm hStHdr
        have hIvSl := region_to_qqbarIsoIntervalSlotsAt deg tmpIv
          (rs_mul_le64 (by decide) hdeg56) (by fperm hStHdr')
        have hEnSl := region_to_acbSlotsAt deg tmpEnc
          (rs_mul_le64 (by decide) hdeg56) (by fperm hIvSl)
        obtain ⟨_, _, _, hu5⟩ := qqbarCtxPtrs_unpack (by fperm hEnSl)
        have hldPoly5 : loadVal m5 i64 ctxPtr = some polyPtr := loadVal_cell64 (by fperm hu5)
        fsteps_straight; refine rs_wp_ld hldPoly5 ?_
        refine wp_call_spec hSturmBuild ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, st2, ar5, Psf, P.length,
          inRange sturm (24 * (deg + 2)), inRange pSf (24 + 8 * P.length), _,
          hwf2, har5, hPsfGe2, hPsf54, by rw [← hplenEq]; fperm [FlintPolyCtxPtrs] hu5,
          fun scnt st6 ar6 dSturm' m6 hwf6 hExt26 har6 hExt56 hCons56 => ⟨?_, ?_⟩⟩
        · rintro rfl hm6
          have hExt06 := PoolState.Extends.trans hExt02 hExt26
          have hExtAr06 := ArenaState.Extends.trans hExt05 hExt56
          have hctx6 := qqbarCtxPtrs_pack (m := m6) hcap58 hscrPos hscrFit
            (by fperm [FlintPolyCtxPtrs] hm6)
          frecipe rc_mono_poly hExt26 hctx6 hm6a
          have hStM := withDom_toMemDom (by
            rw [hplenEq]; fperm hm6a :
              (WithDom (FmpzPolyHdrSlotsAt sturm (plen + 1)) dSturm' ⋆ _) m6)
          have hPsfM := withDom_toMemDom (by fperm hStM)
          have hIvM := sep_mono (fun _ hr => region_to_memDom (rs_mul_le64 (by decide) hdeg56) hr)
            (qqbarIsoIntervalSlotsAt_to_region deg tmpIv (rs_mul_le64 (by decide) hdeg56)
              (m := m6) (by fperm hPsfM))
          have hEnM := sep_mono (fun _ hr => region_to_memDom (rs_mul_le64 (by decide) hdeg56) hr)
            (acbSlotsAt_to_region deg tmpEnc (rs_mul_le64 (by decide) hdeg56)
              (m := m6) (by fperm hIvM))
          have hM1 := memDom_merge (by
            fperm hEnM : (MemDom (inRange pSf (24 + 8 * P.length)) ⋆ MemDom dSturm' ⋆ _) m6)
          have hM2 := memDom_merge (by
            fperm hM1 : (MemDom (inRange tmpIv (32 * deg)) ⋆
              MemDom (inRange tmpEnc (80 * deg)) ⋆ _) m6)
          have hM3 := memDom_merge (by
            fperm hM2 : (MemDom (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dSturm' k0) ⋆
              MemDom (fun k0 => inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆
              _) m6)
          have hCons06 : ar.clearRetired.Conserves ar6 (fun _ => False)
              (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSturm' k0) ∨
                inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) :=
            rc_conserves_rhs_iff
              (rc_conserves_sub_step
                (dRest := fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨
                  inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0)
                hExt05 hExt56 har6
                (rc_conserves_rhs_iff hC05 fun k0 => by rw [hdStEq, hdIvEq, hdEnEq]; grind)
                hCons56)
              (fun k0 => by grind)
          fsteps_straight
          exact hJ2 0#64 m6 ⟨st6, ar6, _, hwf6, hExt06, har6, hExtAr06,
            fun _ => ⟨hCons06, by fperm hM3⟩, fun h => absurd rfl h⟩
        · intro hscNz sturmPolys hspLen hscLe hChain hm6
          have hExt06 := PoolState.Extends.trans hExt02 hExt26
          have hExtAr06 := ArenaState.Extends.trans hExt05 hExt56
          have hctx6 := qqbarCtxPtrs_pack (m := m6) hcap58 hscrPos hscrFit
            (by fperm [FlintPolyCtxPtrs] hm6)
          frecipe rc_mono_poly hExt26 hctx6 hm6a
          obtain ⟨dSturm6, dTail6, hmSp6, hdSp6⟩ := rc_withDom_sep_split (by fperm hm6a)
          have hTailM := withDom_toMemDom (by
            rw [hplenEq]; fperm hmSp6 : (WithDom (FmpzPolyHdrSlotsAt
              (sturm + BitVec.ofNat 64 (24 * scnt.toNat)) (plen + 1 - scnt.toNat)) dTail6 ⋆ _) m6)
          have hCons06 : ar.clearRetired.Conserves ar6 (fun _ => False)
              (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSturm6 k0 ∨ dTail6 k0) ∨
                inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) :=
            rc_conserves_rhs_iff
              (rc_conserves_sub_step
                (dRest := fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨
                  inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0)
                hExt05 hExt56 har6
                (rc_conserves_rhs_iff hC05 fun k0 => by rw [hdStEq, hdIvEq, hdEnEq]; grind)
                hCons56)
              (fun k0 => by have := hdSp6 k0; grind)
          fsteps_straight
          exact hJ2 scnt m6 ⟨st6, ar6, fun _ => False, hwf6, hExt06, har6, hExtAr06,
            fun h0 => absurd h0 hscNz,
            fun _ => ⟨sturmPolys, dSturm6, dTail6, hspLen, hplenEq ▸ hscLe, hChain, hCons06,
              by fperm hTailM⟩⟩
      · fsteps_straight; exact hFailAlloc
    · fsteps_straight; exact hFailAlloc
  · fsteps_straight; exact hFailAlloc

private def rcDeg2BranchExpr (ctxPtr arbPtr arenaPtr rootsPtr ivalsPtr pSf
    degBv arTopBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc" (Arg.var arenaPtr,
    Arg.var ((degBv + 2) * 24), ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var degBv, Arg.imm 32,
      ()) } fun p_1 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc" (Arg.var arenaPtr,
    Arg.var p_1.fst, ()) fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var degBv, Arg.imm 80,
      ()) } fun p_3 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc" (Arg.var arenaPtr,
    Arg.var p_3.fst, ()) fun p_4 => Expr.group (sig := [[i64]]) (fun _Js =>
    Blocks.cons (fun p_5 => Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 18446744073709551615, ()) } fun p_6 => Expr.jnz (Arg.var p_6.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p.fst)
    (Expr.ret (Arg.imm 18446744073709551615,
    ()))) (rcFoundPostExpr ctxPtr arbPtr arenaPtr rootsPtr ivalsPtr pSf p_2.fst p_4.fst p.fst
    arTopBv)) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_5.fst,
      Arg.imm 0, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_sturm_isolate_dfs" (Arg.var ctxPtr, Arg.var p_2.fst,
    Arg.var p_4.fst, Arg.var p.fst, Arg.var p_5.fst, ()) fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))
    (Expr.jump Js.fst (Arg.imm 18446744073709551615, ()))) Blocks.nil) fun Js =>
    rcDeg2SturmBuildExpr ctxPtr pSf p.fst p_2.fst p_4.fst Js.fst

private theorem rc_deg2_branch_wp {Γ : Env}
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSturmBuild : Γ.Has "qqbar_sturm_build" qqbarSturmBuildSpec)
    (hSturmDfs : Γ.Has "qqbar_sturm_isolate_dfs" qqbarSturmIsolateDfsSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pSf : BitVec 64}
    {scrCap cap plen deg : Nat} {st st2 : PoolState} {ar ar1 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPne : P ≠ []) (hcapLt : cap < 2 ^ 54) (hdegCap : P.length - 1 ≤ cap)
    (hPlenLt : P.length < 2 ^ 54) (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (hPsfGe2 : 2 ≤ Psf.length) (hPsfLeP : Psf.length ≤ P.length) (hPsfLead : 0 < zPolyLead Psf)
    (hSimpPsf : ZPolySimpleRoots Psf)
    (hplenEq : plen = Psf.length) (hdegEq : deg = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hdegBv : (BitVec.ofNat 64 deg).toNat = deg)
    (hdegNz : BitVec.ofNat 64 deg ≠ 0#64) (hdegGe2 : BitVec.ofNat 64 deg ≠ 1#64)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2) (har : ar.Wf) (har1 : ar1.Wf)
    (hExtAr1 : ar.clearRetired.Extends ar1)
    (hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False) (inRange pSf (24 + 8 * P.length)))
    (hctx2 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 scrPtr scrCap ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st2 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt st2 pPtr P ⋆ R) m2)
    (hQ : RcRealCertPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (rcDeg2BranchExpr ctxPtr arbPtr arenaPtr rootsPtr ivalsPtr pSf
      (BitVec.ofNat 64 deg) (BitVec.ofNat 64 ar.top)) m2 := by
  unfold rcDeg2BranchExpr
  have hPsf54 : Psf.length < 2 ^ 54 := Nat.lt_of_le_of_lt hPsfLeP hPlenLt
  have hdeg54 : deg < 2 ^ 54 := hdegEq ▸ hplenEq ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hPsf54
  have hdeg56 : deg < 2 ^ 56 := Nat.lt_trans hdeg54 (by decide)
  have hdegP2_56 : deg + 2 < 2 ^ 56 := rs_lt56_add2 hdeg54
  have hdeg2 : 2 ≤ deg := rs_ge2_of_ne01 hdegNz hdegGe2
  have hdegPos : 0 < deg := Nat.lt_of_lt_of_le (by decide) hdeg2
  have hdegP2 : BitVec.ofNat 64 deg + 2 = BitVec.ofNat 64 (deg + 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdegBv, show (2 : BitVec 64).toNat = 2 from rfl,
      rs_bv64_lt56 hdegP2_56, Nat.mod_eq_of_lt (Nat.lt_trans hdegP2_56 (by decide))]
  have halSt : (((if (BitVec.ofNat 64 (deg + 2) * 24).toNat = 0 then 8
      else (BitVec.ofNat 64 (deg + 2) * 24).toNat) + 7) / 8) * 8 = 24 * (deg + 2) :=
    rs_arena_align8 (m := 3) (Nat.succ_pos _) (by decide) (by decide) hdegP2_56
  have halIv : (((if (BitVec.ofNat 64 deg * 32).toNat = 0 then 8
      else (BitVec.ofNat 64 deg * 32).toNat) + 7) / 8) * 8 = 32 * deg :=
    rs_arena_align8 (m := 4) hdegPos (by decide) (by decide) hdeg56
  have halEn : (((if (BitVec.ofNat 64 deg * 80).toNat = 0 then 8
      else (BitVec.ofNat 64 deg * 80).toNat) + 7) / 8) * 8 = 80 * deg :=
    rs_arena_align8 (m := 10) hdegPos (by decide) (by decide) hdeg56
  -- 3 arena allocations: `sturm`, `tmp_iv`, `tmp_enc`
  obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (by fperm hctx2)
  rw [hdegP2]
  refine rc_arena_alloc_opt_wp hArenaAlloc har1 halSt (by fperm hu2)
    fun sturm ar3 dSt PSt m3 har3 hExt13 hCons13 hStT hStF hm3 => ?_
  fsteps_straight
  refine rc_arena_alloc_opt_wp hArenaAlloc har3 halIv (by fperm hm3)
    fun tmpIv ar4 dIv PIv m4 har4 hExt34 hCons34 hIvT hIvF hm4 => ?_
  fsteps_straight
  refine rc_arena_alloc_opt_wp hArenaAlloc har4 halEn (by fperm hm4)
    fun tmpEnc ar5 dEn PEn m5 har5 hExt45 hCons45 hEnT hEnF hm5 => ?_
  have hm5 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by fperm hm5)
  have hExt03 := ArenaState.Extends.trans hExtAr1 hExt13
  have hExt04 := ArenaState.Extends.trans hExt03 hExt34
  have hExt05 := ArenaState.Extends.trans hExt04 hExt45
  have hC03 := rc_conserves_merge har3 hExtAr1 hExt13 hCons1 hCons13
  have hC04 := rc_conserves_merge har4 hExt03 hExt34 hC03 hCons34
  have hC05 := rc_conserves_merge har5 hExt04 hExt45 hC04 hCons45
  -- Join `J2(1)`: `scnt = (sturm != 0 && tmp_iv != 0 && tmp_enc != 0) ? qqbar_sturm_build : 0`
  refine wp_join_vars1 (fun scnt m6 =>
    ∃ (st6 : PoolState) (ar6 : ArenaState) (dDead6 : BitVec 64 → Prop),
      st6.Wf ∧ st.Extends st6 ∧ ar6.Wf ∧ ar.clearRetired.Extends ar6 ∧
      (scnt = 0#64 → ar.clearRetired.Conserves ar6 (fun _ => False) dDead6 ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6 scrPtr scrCap ⋆
         MemDom dDead6 ⋆ MemDom ar.retired ⋆
         OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
         FmpqPolyAt st6 pPtr P ⋆ R) m6) ∧
      (scnt ≠ 0#64 → ∃ (sturmPolys : List FmpzPoly) (dSturm6 dTail6 : BitVec 64 → Prop),
        sturmPolys.length = scnt.toNat ∧ scnt.toNat ≤ plen ∧ IsSturmChain sturmPolys Psf ∧
        ar.clearRetired.Conserves ar6 (fun _ => False)
          (fun k0 => (inRange pSf (24 + 8 * P.length) k0 ∨ dSturm6 k0 ∨ dTail6 k0) ∨
            inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar6 scrPtr scrCap ⋆
         WithDom (FmpzPolyArrayAt st6 sturm sturmPolys) dSturm6 ⋆
         MemDom dTail6 ⋆
         QqbarIsoIntervalSlotsAt tmpIv deg ⋆ AcbSlotsAt tmpEnc deg ⋆
         MemDom ar.retired ⋆
         WithDom (FmpzPolyAtCap st6 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
         OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
         FmpqPolyAt st6 pPtr P ⋆ R) m6)) ?_ ?_
  · -- `J6(1)`: `found = (scnt != 0) ? qqbar_sturm_isolate_dfs : ERR`
    rintro _ scnt m6 ⟨st6, ar6, dDead6, hwf6, hExt06, har6, hExtAr06, hScZ, hScNz⟩
    refine wp_join_vars1 (fun found m7 =>
      ∃ (st7 : PoolState), st7.Wf ∧ st.Extends st7 ∧
        (found = qqbarErrCount → ∃ dDead7 : BitVec 64 → Prop,
          ar.clearRetired.Conserves ar6 (fun _ => False) dDead7 ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
           MemDom dDead7 ⋆ MemDom ar.retired ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt st7 pPtr P ⋆ R) m7) ∧
        (found ≠ qqbarErrCount →
          ∃ (ivals : List (Rat × Rat)) (encs : List AcbVal) (rs : List CReal)
            (dDead7 : BitVec 64 → Prop)
            (_ : ivals.length = found.toNat) (_ : encs.length = found.toNat)
            (_ : rs.length = found.toNat), found.toNat ≤ deg ∧
            (∀ (i : Nat) (hi : i < found.toNat),
              let iv := ivals[i]'(‹ivals.length = found.toNat›.symm ▸ hi)
              let r := rs[i]'(‹rs.length = found.toNat›.symm ▸ hi)
              let enc := encs[i]'(‹encs.length = found.toNat›.symm ▸ hi)
              iv.1 < iv.2 ∧ evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
              CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC Psf (r, 0) = (0, 0) ∧
              (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
                evalZPolyC Psf (r2, 0) = (0, 0) → r2 = r) ∧
              enc.contains (r, 0) ∧
                (∀ w : CComplex, enc.contains w → evalZPolyC Psf w = (0, 0) → w = (r, 0))) ∧
            (∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
              i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1) ∧
            (∀ r : CReal, evalZPolyC Psf (r, 0) = (0, 0) →
              ∃ (i : Nat) (hi : i < rs.length), rs[i]'hi = r) ∧
            ar.clearRetired.Conserves ar6 (fun _ => False)
              (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dDead7 k0 ∨
                inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
             MemDom dDead7 ⋆
             QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
             QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg -
               found.toNat) ⋆
             AcbArrayAt st7 tmpEnc encs ⋆
             AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
             MemDom ar.retired ⋆
             WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
             OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
             FmpqPolyAt st7 pPtr P ⋆ R) m7)) ?_ ?_
    · rintro _ found m7 ⟨st7, hwf7, hExt07, hFErr, hFOk⟩
      fguard_split hfErr hfOk
      · obtain ⟨dDead7, hCons7, hm7⟩ := hFErr hfErr
        obtain ⟨hsRel, hmRel⟩ := rc_qqbarCtx_release_frame har6 hExtAr06 hCons7 (by fperm hm7)
        fsteps_straight; refine rs_wp_st hsRel ?_; fsteps_straight
        have hAny := rc_optHdrSlots_to_anySlots (by fperm hmRel)
        exact (hQ qqbarErrCount st7 ar dRoots _ hwf7 hExt07 har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl (by fperm hAny)
      · obtain ⟨ivals, encs, rs, dDead7, hivL, henL, hrsL, hfLeDeg, hEach, hAsc, hComp, hCons7,
          hm7⟩ := hFOk hfOk
        exact rc_found_post_wp hScrAlloc hQqbarInit hAcbSet hFitLen hSimplify hcap58
          hscrPos hscrFit hPne hcapLt hdegCap hPlenLt hPsfNorm hPsfNe hSimpPsf hPsfLeP hplenEq
          hdegEq hplenBv hEquivPsf hfOk hfLeDeg hivL henL hrsL hEach hAsc hComp hwf7
          hExt07 har har6 hExtAr06 hCons7 (by fperm hm7) hQ
    · intro _ hJ6
      fguard_split hscNz hscZ
      · obtain ⟨sturmPolys, dSturm6, dTail6, hspLen, hscLe, hChain, hCons6, hm6⟩ := hScNz hscNz
        refine wp_call_spec hSturmDfs ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st6, ar6,
          Psf, sturmPolys, dSturm6, _, hwf6, har6, hPsfGe2, hPsf54, hPsfLead, hSimpPsf,
          hspLen.symm, hspLen ▸ Nat.lt_of_le_of_lt hscLe (hplenEq ▸ hPsf54), hChain,
          by rw [← hplenEq, ← hdegEq]; fperm hm6,
          fun found st7 m7 hwf7 hExt67 => ⟨?_, ?_⟩⟩
        · rintro rfl hm7
          have hExt07 := PoolState.Extends.trans hExt06 hExt67
          have hm7a := sep_mono (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt67 h) (by fperm hm7)
          frecipe rc_mono_poly hExt67 hm7a hm7b
          have hStM := withDom_toMemDom (by
            fperm hm7b : (WithDom (FmpzPolyArrayAt st7 sturm sturmPolys) dSturm6 ⋆ _) m7)
          have hPsfM := withDom_toMemDom (by fperm hStM)
          have hIvM := sep_mono (fun _ hr => region_to_memDom (rs_mul_le64 (by decide) hdeg56) hr)
            (qqbarIsoIntervalSlotsAt_to_region deg tmpIv (rs_mul_le64 (by decide) hdeg56)
              (by rw [hdegEq, hplenEq]; fperm hPsfM))
          have hEnM := sep_mono (fun _ hr => region_to_memDom (rs_mul_le64 (by decide) hdeg56) hr)
            (acbSlotsAt_to_region deg tmpEnc (rs_mul_le64 (by decide) hdeg56)
              (by rw [hdegEq, hplenEq]; fperm hIvM))
          have hM1 := memDom_merge (by fperm hEnM : (MemDom dSturm6 ⋆ MemDom dTail6 ⋆ _) m7)
          have hM2 := memDom_merge (by
            fperm hM1 : (MemDom (inRange pSf (24 + 8 * P.length)) ⋆
              MemDom (fun k0 => dSturm6 k0 ∨ dTail6 k0) ⋆ _) m7)
          have hM3 := memDom_merge (by
            fperm hM2 : (MemDom (inRange tmpIv (32 * deg)) ⋆
              MemDom (inRange tmpEnc (80 * deg)) ⋆ _) m7)
          have hM4 := memDom_merge (by
            fperm hM3 : (MemDom (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨
              dSturm6 k0 ∨ dTail6 k0) ⋆
              MemDom (fun k0 => inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆ _) m7)
          fsteps_straight
          exact hJ6 qqbarErrCount m7 ⟨st7, hwf7, hExt07,
            fun _ => ⟨_, hCons6, by fperm hM4⟩, fun h => absurd rfl h⟩
        · intro hfNe ivals encs rs hivL henL hrsL hfLeDeg hEach hAsc hComp hm7
          have hExt07 := PoolState.Extends.trans hExt06 hExt67
          have hm7a := sep_mono (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt67 h) (by fperm hm7)
          frecipe rc_mono_poly hExt67 hm7a hm7b
          have hStM := withDom_toMemDom (by
            fperm hm7b : (WithDom (FmpzPolyArrayAt st7 sturm sturmPolys) dSturm6 ⋆ _) m7)
          have hM1 := memDom_merge (by fperm hStM : (MemDom dSturm6 ⋆ MemDom dTail6 ⋆ _) m7)
          fsteps_straight
          exact hJ6 found m7 ⟨st7, hwf7, hExt07, fun h => absurd h hfNe,
            fun _ => ⟨ivals, encs, rs, fun k0 => dSturm6 k0 ∨ dTail6 k0,
              hivL, henL, hrsL, hdegEq ▸ hplenEq ▸ hfLeDeg, hEach, hAsc, hComp,
              rc_conserves_rhs_iff hCons6 (fun k0 => by grind),
              by rw [hdegEq, hplenEq]; fperm hM1⟩⟩
      · obtain ⟨hCons6, hm6⟩ := hScZ hscZ
        fsteps_straight
        exact hJ6 qqbarErrCount m6 ⟨st6, hwf6, hExt06,
          fun _ => ⟨dDead6, hCons6, hm6⟩, fun h => absurd rfl h⟩
  · intro J2 hJ2
    exact rc_deg2_sturm_build_wp hSturmBuild hcap58 hscrPos hscrFit hPlenLt hPsfGe2
      hPsfLeP hplenEq hdegEq hdeg2 hwf2 hExt02 har5 hExt05 hC05 hStT hStF hIvT hIvF
      hEnT hEnF (by fperm hm5) hJ2

/-! ## Fn 12: `qqbar_roots_fmpq_poly_real_cert` -/

theorem qqbar_roots_fmpq_poly_real_cert_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpSpec)
    (hToSqfree : Γ.Has "qqbar_fmpq_poly_to_sqfree_z" qqbarFmpqPolyToSqfreeZSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hBrFromI64 : Γ.Has "br_from_i64" brFromI64OomSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hSetFmpq : Γ.Has "qqbar_set_fmpq" qqbarSetFmpqFullSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hSturmBuild : Γ.Has "qqbar_sturm_build" qqbarSturmBuildSpec)
    (hSturmDfs : Γ.Has "qqbar_sturm_isolate_dfs" qqbarSturmIsolateDfsSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec) :
    ∀ xs m Q X, qqbarRootsFmpqPolyRealCertFullSpec xs m Q X →
      Func.wp Γ qqbar_roots_fmpq_poly_real_cert.body xs m Q X := by
  rintro ⟨ctxPtr, rootsPtr, ivalsPtr, pPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, cap, dRoots, R,
      hwf, har, hPlenLt, hdegCap, hcapLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_roots_fmpq_poly_real_cert, qqbar_roots_fmpq_poly_real_cert_body]
  obtain ⟨csP, denP, cP, hdP, hsP, tailP, hdenPpos, hcsPnorm, _, _, hPeq, _, _, _, _, hPflat⟩ :=
    fmpqPolyAt_unpackR (by fperm hm)
  have hPlenEq : P.length = csP.length := by rw [hPeq, qPolyOfZPoly_length hcsPnorm hdenPpos]
  have hPnorm : qPolyIsNormal P := by rw [hPeq]; exact qPolyOfZPoly_isNormal csP denP
  have hldPlen : loadVal m i64 (pPtr + 16#64) = some (BitVec.ofNat 64 P.length) := by
    rw [hPlenEq]; exact loadVal_cell64 (by fperm hPflat)
  have hPlenBv : (BitVec.ofNat 64 P.length).toNat = P.length := rs_bv64_lt54 hPlenLt
  fsteps_straight; refine rs_wp_ld hldPlen ?_
  fguard_split _ hpNz
  · have hAny := rc_optHdrSlots_to_anySlots (by fperm hm)
    fsteps_straight
    exact (hQ qqbarErrCount st ar dRoots m hwf (PoolState.Extends.refl st) har
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl (by fperm hAny)
  · fsteps_straight; refine rs_wp_ld hldPlen ?_
    fguard_split hp1 hpNe1
    · have hP1 : P.length = 1 := by
        have := congrArg BitVec.toNat hp1
        rw [hPlenBv, show (1#64 : BitVec 64).toNat = 1 from rfl] at this; exact this
      have hPne : P ≠ [] := List.ne_nil_of_length_pos (hP1 ▸ Nat.succ_pos 0)
      have hRt := rc_optHdrSlots_to_nilTail (st := st) (by fperm hm)
      have hIv := rc_optIvSlots_to_nilTail (st := st) (by fperm hRt)
      fsteps_straight
      exact (hQ 0#64 st ar dRoots m hwf (PoolState.Extends.refl st) har
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).1
        (by decide) [] [] hPne rfl rfl (Nat.zero_le _) (rc_const_realRootCert hPnorm hP1)
        (by fperm hIv)
    · have hPge2 : 2 ≤ P.length := rs_ge2_of_ne01 hpNz hpNe1
      have hPpos : 0 < P.length := Nat.lt_of_lt_of_le (by decide) hPge2
      have hPne : P ≠ [] := List.ne_nil_of_length_pos hPpos
      have hldPoly : loadVal m i64 ctxPtr = some polyPtr := qqbarCtxPtrs_load_poly (by fperm hm)
      have hldAr : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
        qqbarCtxPtrs_load_arena (by fperm hm)
      have hldPool : loadVal m i64 polyPtr = some poolPtr :=
        (qqbarCtxPtrs_load_pool (by fperm hm)).1
      have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
        qqbarCtxPtrs_load_arb (by fperm hm)
      have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        qqbarCtxPtrs_load_arena_top (by fperm hm)
      have hEnt := rc_qqbarCtx_enter_frame (by fperm hm)
      obtain ⟨hcap58, hscrPos, hscrFit, huEnt⟩ := qqbarCtxPtrs_unpack (by fperm hEnt)
      fsteps_straight; refine rs_wp_ld hldPoly ?_
      fsteps_straight; refine rs_wp_ld hldAr ?_
      fsteps_straight; refine rs_wp_ld hldPoly ?_
      fsteps_straight; refine rs_wp_ld hldPool ?_
      fsteps_straight; refine rs_wp_ld hldArb ?_
      fsteps_straight; refine rs_wp_ld hldTop ?_
      fsteps_straight; refine rs_wp_ld hldPlen ?_; fsteps_straight
      refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, har, hPlenBv.symm ▸ hPlenLt, by fperm huEnt,
        fun pSf ar1 m1 har1 hExtAr1 hpSfRes => ?_⟩
      refine wp_join0 (fun mF =>
        ∃ (stF : PoolState) (arF : ArenaState) (dDead : BitVec 64 → Prop),
          stF.Wf ∧ st.Extends stF ∧ arF.Wf ∧ ar.clearRetired.Extends arF ∧
          ar.clearRetired.Conserves arF (fun _ => False) dDead ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF scrPtr scrCap ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆
           OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stF pPtr P ⋆ R) mF) ?_ ?_
      · rintro _ mF ⟨stF, arF, dDead, hwfF, hExtF, harF, hExtArF, hConsF, hmF⟩
        obtain ⟨hsRel, hmRel⟩ := rc_qqbarCtx_release_frame harF hExtArF hConsF (by fperm hmF)
        fsteps_straight; refine rs_wp_st hsRel ?_; fsteps_straight
        have hAny := rc_optHdrSlots_to_anySlots (by fperm hmRel)
        exact (hQ qqbarErrCount stF ar dRoots _ hwfF hExtF har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl (by fperm hAny)
      · intro _ hJ0
        fguard_split hpSf0 hpSfNz
        · rcases hpSfRes with ⟨_, hcons, hm1⟩ | ⟨_, hne, _⟩
          · frecipe rc_pack_ctx hcap58 hscrPos hscrFit hm1 hctx1
            fsteps_straight
            exact hJ0 m1 ⟨st, ar1, fun _ => False, hwf, PoolState.Extends.refl st,
              har1, hExtAr1, hcons, by rw [memDom_empty]; fperm hctx1⟩
          · exact absurd hpSf0 hne
        · rcases hpSfRes with ⟨h0, _⟩ | ⟨hpSfEq, _, har1Eq, wsPsf, hwsLen, hm1⟩
          · exact absurd h0 hpSfNz
          · have hPnz : P.length ≠ 0 := Nat.ne_of_gt hPpos
            rw [hPlenBv] at har1Eq hwsLen hm1
            simp only [hPnz, ↓reduceIte] at har1Eq hwsLen hm1
            have hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False)
                (inRange pSf (24 + 8 * P.length)) := by
              rw [har1Eq]; exact rc_conserves_bump (fun k => by rw [hpSfEq])
            have hSlot :=
              sep_mono (P := WithDom (FmpzPolyBufAt pSf 0 wsPsf) (inRange pSf (24 + 8 * P.length)))
              (P' := WithDom (FmpzPolySlotCap pSf P.length) (inRange pSf (24 + 8 * P.length)))
              (fun _ ⟨h1, h2⟩ => ⟨⟨0, wsPsf, hwsLen, h1⟩, h2⟩) (by fperm hm1)
            have hldPoly1 : loadVal m1 i64 ctxPtr = some polyPtr := loadVal_cell64 (by fperm hSlot)
            have hSlotP : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆
                WithDom (FmpzPolySlotCap pSf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
                FmpqPolyAt st pPtr P ⋆
                (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                 cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
                 cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
                 region scrPtr scrCap ⋆ MemDom ar.retired ⋆
                 OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
                 OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ R)) m1 := by
              fperm [FlintPolyCtxPtrs] hSlot
            fsteps_straight; refine rs_wp_ld hldPoly1 ?_
            fcall! hToSqfree using hSlotP (on_fail :=
              rename_i st2 ar2 alloc2 d2 m2 hwf2 hExt02 har2 hExtAr12 hCons12 hNo2 hm2 _
              obtain ⟨har2Eq, hd2Eq, ha2Eq⟩ := hNo2 (Nat.le_refl _)
              rw [har2Eq, hd2Eq, ha2Eq] at hm2
              have hctx2 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit
                (by fperm [FlintPolyCtxPtrs] hm2)
              have hDead := withDom_toMemDom (by fperm hctx2)
              fsteps_straight
              exact hJ0 m2 ⟨st2, ar1, inRange pSf (24 + 8 * P.length), hwf2, hExt02, har1,
                hExtAr1, hCons1, by fperm hDead⟩)
            rename_i st2 ar2 alloc2 d2 m2 hwf2 hExt02 har2 hExtAr12 hCons12 hNo2
              Psf _ hPsfNe hPsfLeP _ hGe2Sq hSimpPsf hEquivPsf hm2 _
            obtain ⟨har2Eq, hd2Eq, ha2Eq⟩ := hNo2 (Nat.le_refl _)
            rw [har2Eq, hd2Eq, ha2Eq] at hm2
            obtain ⟨hPsfGe2, _, hPsfLead⟩ := hGe2Sq hPge2
            have hctx2 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit
              (by fperm [FlintPolyCtxPtrs] hm2)
            obtain ⟨cPsf, hsPsf, tailPsf, hPsfNorm, hhsPsfLen, _, _, hdenPsf, hPsfFlat⟩ :=
              fmpzPolyAtCap_unpack (withDom_elim (by fperm hctx2))
            let plen : Nat := Psf.length
            let deg : Nat := plen - 1
            have hplen54 : plen < 2 ^ 54 := Nat.lt_of_le_of_lt hPsfLeP hPlenLt
            have hplenBv : (BitVec.ofNat 64 plen).toNat = plen := rs_bv64_lt54 hplen54
            have hdegBv : (BitVec.ofNat 64 deg).toNat = deg :=
              rs_bv64_lt54 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hplen54)
            have hdegSub : BitVec.ofNat 64 plen - 1 = BitVec.ofNat 64 deg := by
              apply BitVec.eq_of_toNat_eq
              have h1le : (1 : BitVec 64) ≤ BitVec.ofNat 64 plen := by
                rw [BitVec.le_def, hplenBv]; exact Nat.le_trans (by decide) hPsfGe2
              rw [BitVec.toNat_sub_of_le h1le, hplenBv, hdegBv]; rfl
            have hldPlen2 : loadVal m2 i64 (pSf + 8#64) = some (BitVec.ofNat 64 plen) :=
              loadVal_cell64 (by fperm hPsfFlat)
            fsteps_straight; refine rs_wp_ld hldPlen2 ?_; fsteps_straight; rw [hdegSub]
            fguard => _ hdegNz
            fguard_split hdeg1 hdegGe2
            · have hdegEq1 : deg = 1 := by
                have := congrArg BitVec.toNat hdeg1
                rw [hdegBv, show (1#64 : BitVec 64).toNat = 1 from rfl] at this; exact this
              obtain ⟨c0, c1, rfl⟩ := rs_list_len2_of_sub1 hdegEq1
              have hc1Pos : 0 < c1 := by
                unfold zPolyLead at hPsfLead; rw [← hPsfNorm] at hPsfLead
                simpa [polyLastD] using hPsfLead
              obtain ⟨h0, h1, rfl⟩ := rs_list_len2 hhsPsfLen
              obtain ⟨hd0, hd1, _⟩ := hdenPsf
              obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hctx2
              have hldS0 : loadVal m2 i64 (arbPtr + 8#64) = some scrPtr :=
                loadVal_cell64 (by fperm hu)
              have hldC0 : loadVal m2 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
                loadVal_cell64 (by fperm hu)
              fsteps_straight; refine rs_wp_ld hldS0 ?_
              fsteps_straight; refine rs_wp_ld hldC0 ?_; fsteps_straight
              exact rc_linear_branch_wp (polyPtr := polyPtr) (dRoots := dRoots) (R := R)
                hScrAlloc hBiNeg hBrNorm hBrFromI64 hBrSub hBrAdd hQqbarInit hSetFmpq
                hcap58 hscrPos hscrFit hPge2 hPne hdegCap hcapLt hc1Pos (Int.ne_of_gt hc1Pos)
                hEquivPsf hd0 hd1 hwf2 hExt02 har har1 hExtAr1 hCons1 (by fperm hctx2) hQ
            · fsteps_straight
              exact rc_deg2_branch_wp (polyPtr := polyPtr) (poolPtr := poolPtr)
                (dRoots := dRoots) (R := R) hScrAlloc hQqbarInit hArenaAlloc hSturmBuild
                hSturmDfs hAcbSet hFitLen hSimplify hcap58 hscrPos hscrFit hPne
                hcapLt hdegCap hPlenLt hPsfNorm hPsfNe hPsfGe2 hPsfLeP hPsfLead
                hSimpPsf rfl rfl hplenBv hdegBv hdegNz hdegGe2 hEquivPsf hwf2
                hExt02 har har1 hExtAr1 hCons1 (by fperm hctx2) hQ

end

end LeanQbe.T.Examples.Flint.Proofs
