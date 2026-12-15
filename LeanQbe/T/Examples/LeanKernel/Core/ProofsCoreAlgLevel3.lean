/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: `Core/Level.lean` Part 3 (`ProofsCoreAlgLevel3.lean`)
`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` WP proofs for `lk_level_add_offset`,
`lk_level_mk_max`, `lk_level_mk_imax`, `lk_level_mk_imax_aux`, `lk_level_lparams_to_levels`,
`lk_level_get_undef_param`, and `lk_level_is_geq_core`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsLeanObjDecOom Runtime.ProofsMpzBridge
open Name Level Spec ProofsData ProofsNameLevel ProofsNameLevelCtors
open ProofsCoreAlgName ProofsCoreAlgLevel ProofsCoreAlgLevel2 ProofsCoreAlgCommon
open scoped LeanQbe.T.FC

local fc_simp_set! wpS := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq,
  wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq, wp_let_zext_eq,
  wp_let_trunc_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret, OpCode.eq, OpCode.ne, OpCode.ult,
  OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
  Blocks.get_here, Blocks.get_there, Ty.hasFloat, Ty.isFloatTree, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]

public section

/-! ## 1. `lk_level_add_offset`, `lk_level_mk_max`, `lk_level_mk_imax`, `lk_level_mk_imax_aux` -/
private theorem jnzBT {b : Bool} {P Q : Prop} (hb : b = true) (h : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => h, fun hn => by rw [hb] at hn; cases hn⟩
private theorem jnzBF {b : Bool} {P Q : Prop} (hb : b = false) (h : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun hn => (by rw [hb] at hn; cases hn), fun _ => h⟩
private theorem wpCall {Γ : Env} {as bs cs : List Ty} {nm : Sym} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont cs} {m : Mem 64} {Q : Post cs}
    {X : XPost} (h : Γ.Has nm S) (hs : S (vals xs) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call nm xs k) m := wp_call_of_spec xs k (h _ _ _ _ hs)
private theorem bv64_add_nat {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h]
private theorem bv64_ult_iff {a b : BitVec 64} :
    (a.ult b = true ↔ a.toNat < b.toNat) ∧ (a.ult b = false ↔ ¬ a.toNat < b.toNat) := by
  unfold BitVec.ult; exact ⟨decide_eq_true_iff, decide_eq_false_iff_not⟩
private theorem bv64_ule_of_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = true ↔ b ≤ a) ∧
    ((BitVec.ofNat 64 b).ule (BitVec.ofNat 64 a) = false ↔ ¬ b ≤ a) := by
  unfold BitVec.ule
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact ⟨decide_eq_true_iff, decide_eq_false_iff_not⟩
private abbrev eBin64 (op : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    {rs : List Ty} (k : BitVec 64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := op, args := (a, b, ()) } fun p => k p.1
private abbrev eCmp64 (c : CmpOp) (a b : Arg Val i64)
    {rs : List Ty} (k : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp c i64 Ty.bool (by decide), args := (a, b, ()) }
    fun p => k p.1
private abbrev eCmp32 (c : CmpOp) (a b : Arg Val i32)
    {rs : List Ty} (k : Val Ty.bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp c i32 Ty.bool (by decide), args := (a, b, ()) }
    fun p => k p.1
private abbrev eIdx8 (stk idx : BitVec 64) {rs : List Ty} (k : BitVec 64 → Expr Val Cont rs) :=
  eBin64 (OpCode.mul i64) (Arg.var idx) (Arg.imm 8) fun off =>
    eBin64 (OpCode.add i64) (Arg.var stk) (Arg.var off) k
private abbrev eIdx8Off (stk base d : BitVec 64) {rs : List Ty}
    (k : BitVec 64 → Expr Val Cont rs) :=
  eBin64 (OpCode.add i64) (Arg.var base) (Arg.imm d) fun idx => eIdx8 stk idx k
private theorem lkBoolOrOom_wp {Γ : Env} {rt pool : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s0 : σ} {ext : AllocMap} {lout : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {r : BitVec 32} {b : Bool}
    {onT onF : Expr Val Cont [i64]}
    (hr : r = (if b then 1#32 else 0#32) ∨ r = 2#32) (hm : (W.Inv s0 ext ⋆ F) m)
    (hQ : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' lout r)) → Q (r, ()) m')
    (hT : b = true → wp Γ Q X onT m) (hF : b = false → wp Γ Q X onF m) :
    wp Γ Q X (eCmp32 CmpOp.eq (Arg.var r) (Arg.imm 2) fun c1 =>
      Expr.jnz (Arg.var c1) (Expr.ret (Arg.imm 0, ()))
        (eCmp32 CmpOp.ne (Arg.var r) (Arg.imm 0) fun c2 => Expr.jnz (Arg.var c2) onT onF)) m := by
  rcases hr with rfl | rfl
  · cases hb : b <;> fsimp [wpS]
    · exact ⟨fun h => absurd h (by decide), fun _ => ⟨fun h => absurd rfl h, fun _ => hF hb⟩⟩
    · exact ⟨fun h => absurd h (by decide),
        fun _ => ⟨fun _ => hT hb, fun h => absurd h (by decide)⟩⟩
  · fsimp [wpS]; exact ⟨fun _ => hQ 0#64 s0 m (W.step_refl s0) hm (Or.inl rfl),
      fun h => absurd rfl h⟩
private theorem lkIncRet_wp {Γ : Env} {rt pool p : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s0 : σ} {ext : AllocMap} {l1 l2 : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hm : (W.Inv s0 ext ⋆ F) m) (hp : W.RealL s0 l1 p)
    (heq : l2 = l1) (hQ : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' l2 r)) → Q (r, ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var p, ())
      fun _ => Expr.ret (Arg.var p, ())) m := by
  subst heq; exact wpCall hInc <| W.inc_ok (W.valid_of_realL hp) hm fun s1 m1 hst1 hm1 =>
    hQ p s1 m1 hst1 hm1 (if h0 : p = 0#64 then Or.inl h0 else Or.inr ⟨h0, W.realL_mono hst1 hp⟩)
private theorem lkInc2Mk_wp {Γ : Env} {rt pool u v : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s0 : σ} {ext : AllocMap} {lu lv lout : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {nm : Sym}
    {S : Spec [i64, i64, i64] [i64]} (hInc : Γ.Has "lk_inc" lkIncSpec) (hMk : Γ.Has nm S)
    (hm : (W.Inv s0 ext ⋆ F) m) (hu : W.RealL s0 lu u) (hv : W.RealL s0 lv v)
    (hMkOk : ∀ {s' m' Q' X'}, W.RealL s' lu u → W.RealL s' lv v → (W.Inv s' ext ⋆ F) m' →
      (∀ r s'' m'', W.Step s' s'' → (W.Inv s'' ext ⋆ F) m'' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s'' lout r)) → Q' (r, ()) m'') →
      S (rt, u, v, ()) m' Q' X')
    (hQ : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' lout r)) → Q (r, ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var u, ()) fun _ =>
      Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var v, ()) fun _ =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) nm (Arg.var rt, Arg.var u, Arg.var v, ())
        fun r => Expr.ret (Arg.var r.1, ())) m :=
  wpCall hInc <| W.inc_ok (W.valid_of_realL hu) hm fun _ _ hst1 hm1 =>
    wpCall hInc <| W.inc_ok (W.valid_mono hst1 (W.valid_of_realL hv)) hm1 fun _ _ hst2 hm2 =>
  let h12 := W.step_trans hst1 hst2
  wpCall hMk <| hMkOk (W.realL_mono h12 hu) (W.realL_mono h12 hv) hm2 fun r s3 m3 h3 hm3 hr =>
    hQ r s3 m3 (W.step_trans h12 h3) hm3 hr

@[expose] def lkLevelAddOffsetSpec : Spec [i64, i64, i64] [i64] := fun (rt, u, k, ()) m Q _ =>
  ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (s : σ)
    (ext : AllocMap) (lu : LkLevel) (F : Mem 64 → Prop), (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧
    ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lu.addOffset k.toNat) r)) → Q (r, ()) m'

theorem lk_level_add_offset_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccSpec) :
    ∀ xs m Q X, lkLevelAddOffsetSpec xs m Q X → Func.wp Γ lk_level_add_offset.body xs m Q X := by
  dsimp [lk_level_add_offset]
  rintro ⟨rt, u0, k, ⟨⟩⟩ m0 Q X ⟨pool, σ, W, ops, s0, ext, lu0, F, hm0, hu0, hQ0⟩
  unfold Func.wp lk_level_add_offset_body
  refine wpCall hInc <| W.inc_ok (W.valid_of_realL hu0) hm0 fun s1 m1 hst1 hm1 => ?_
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × σ)
    (fun st => (st.1, st.2.1, ())) (fun st => k.toNat - st.2.1.toNat)
    (fun st => st.2.1.toNat ≤ k.toNat ∧ W.Step s0 st.2.2 ∧
      W.RealL st.2.2 (lu0.addOffset st.2.1.toNat) st.1) (fun st => W.Inv st.2.2 ext ⋆ F) emp
    (fun _L hL => hL (u0, 0#64, s1) m1
      ⟨Nat.zero_le _, hst1, W.realL_mono hst1 hu0⟩ (by rw [sep_emp]; exact hm1))
    fun _L ⟨acc, i, s⟩ m2 ⟨hile, hst, hacc⟩ hm2 ih => ?_
  rw [sep_emp] at hm2; dsimp only [Blocks.get] at hile hst hacc ⊢
  by_cases hlt : i.toNat < k.toNat
  · have hlt' := bv64_ult_iff.1.mpr hlt
    fsimp [wpS]; refine ⟨fun _ => wpCall hMkSucc <| ops.level_mk_succ_ok hacc hm2
      fun r s' m3 hst' hm3 hres => ?_, fun h => (by rw [hlt'] at h; cases h)⟩
    rcases hres with rfl | ⟨hr0, hrReal⟩
    · fsimp [wpS]; exact ⟨fun _ => hQ0 0#64 s' m3 (W.step_trans hst hst') hm3 (Or.inl rfl),
        fun h => absurd rfl h⟩
    · have hi1 := bv64_add_nat (a := i) (n := 1) (by have := k.isLt; omega)
      fsimp [wpS]; refine ⟨fun h => absurd h hr0, fun _ => ih (r, i + 1#64, s') m3
        (by dsimp only; rw [hi1]; omega) ⟨by dsimp only; rw [hi1]; omega, W.step_trans hst hst',
          by dsimp only; rw [hi1]; exact hrReal⟩ (by rw [sep_emp]; exact hm3)⟩
  · have hlt' := bv64_ult_iff.2.mpr hlt
    rw [show i.toNat = k.toNat by omega] at hacc; clear ih; fsimp [wpS]
    exact ⟨fun h => (by rw [hlt'] at h; cases h), fun _ => hQ0 acc s m2 hst hm2
      (if h0 : acc = 0#64 then Or.inl h0 else Or.inr ⟨h0, hacc⟩)⟩

@[expose] def lkLevelMkMaxSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, pool, u, v, ()) m Q _ => ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W)
    (s : σ) (ext : AllocMap) (lu lv : LkLevel) (F : Mem 64 → Prop), lu.getOffset < 2 ^ 64 ∧
    lv.getOffset < 2 ^ 64 ∧ (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧ W.RealL s lv v ∧
    ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (LkLevel.mkMax lu lv) r)) → Q (r, ()) m'

theorem lk_level_mk_max_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hSub : Γ.Has "lk_level_subsumes" lkLevelSubsumesSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawSpec) :
    ∀ xs m Q X, lkLevelMkMaxSpec xs m Q X → Func.wp Γ lk_level_mk_max.body xs m Q X := by
  dsimp [lk_level_mk_max]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X ⟨σ, W, ops, s0, ext, lu, lv, F, hfu, hfv, hm0, hu, hv, hQ0⟩
  unfold Func.wp lk_level_mk_max_body
  refine wpCall hEq <| ops.level_eq_ok hu hv hm0 fun _ m1 hm1 heq =>
    lkBoolOrOom_wp heq hm1 hQ0
      (fun h1 => lkIncRet_wp hInc hm1 hu (by unfold LkLevel.mkMax; simp [h1]) hQ0) fun h1 => ?_
  by_cases huZ : u = 1#64
  · have hluZ := (ops.level_zero_iff hu).1.mp huZ; subst huZ; fsimp [wpS]
    exact ⟨fun _ => lkIncRet_wp hInc hm1 hv (by unfold LkLevel.mkMax; simp [hluZ]) hQ0,
      fun h => absurd rfl h⟩
  · have hluNZ : (lu == .zero) = false :=
      beq_false_of_ne fun h => huZ ((ops.level_zero_iff hu).1.mpr h)
    fsimp [wpS]; refine ⟨fun h => absurd h huZ, fun _ => ?_⟩
    by_cases hvZ : v = 1#64
    · have hlvZ := (ops.level_zero_iff hv).1.mp hvZ; subst hvZ
      exact ⟨fun _ => lkIncRet_wp hInc hm1 hu (by unfold LkLevel.mkMax; simp [hluNZ, hlvZ]) hQ0,
        fun h => absurd rfl h⟩
    · have hlvNZ : (lv == .zero) = false :=
        beq_false_of_ne fun h => hvZ ((ops.level_zero_iff hv).1.mpr h)
      refine ⟨fun h => absurd h hvZ, fun _ => ?_⟩
      refine wpCall hSub <| ops.level_subsumes_ok hu hv hm1 fun _ m2 hm2 hs1r =>
        lkBoolOrOom_wp hs1r hm2 hQ0 (fun hs1 => lkIncRet_wp hInc hm2 hu
          (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1]) hQ0) fun hs1 => ?_
      refine wpCall hSub <| ops.level_subsumes_ok hv hu hm2 fun _ m3 hm3 hs2r =>
        lkBoolOrOom_wp hs2r hm3 hQ0 (fun hs2 => lkIncRet_wp hInc hm3 hv
          (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2]) hQ0) fun hs2 => ?_
      refine wpCall hGLOff <| ops.level_get_level_offset_ok hu hm3 fun _ hbu =>
        wpCall hGLOff <| ops.level_get_level_offset_ok hv hm3 fun _ hbv =>
        wpCall hEq <| ops.level_eq_ok hbu hbv hm3 fun _ m4 hm4 hbeq =>
        lkBoolOrOom_wp hbeq hm4 hQ0 (fun hb => ?_) fun hb =>
          lkInc2Mk_wp hInc hMkMax hm4 hu hv
            (fun hu' hv' hm' => ops.level_mk_max_raw_ok hu' hv' hm')
            ((by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb] :
              LkLevel.mkMax lu lv = .max lu lv) ▸ hQ0)
      refine wpCall hGOff <| ops.level_get_offset_ok hu hm4 hfu <|
        wpCall hGOff <| ops.level_get_offset_ok hv hm4 hfv ?_
      by_cases hge : lv.getOffset ≤ lu.getOffset
      · have hule := (bv64_ule_of_nat hfu hfv).1.mpr hge; fsimp [wpS]
        exact ⟨fun _ => lkIncRet_wp hInc hm4 hu
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb, hge]) hQ0,
          fun h => (by rw [hule] at h; cases h)⟩
      · have hule := (bv64_ule_of_nat hfu hfv).2.mpr hge; fsimp [wpS]
        exact ⟨fun h => (by rw [hule] at h; cases h), fun _ => lkIncRet_wp hInc hm4 hv
            (by unfold LkLevel.mkMax; simp [h1, hluNZ, hlvNZ, hs1, hs2, hb, hge]) hQ0⟩

@[expose] def lkLevelMkIMaxSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, pool, u, v, ()) m Q _ => ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W)
    (s : σ) (ext : AllocMap) (lu lv : LkLevel) (F : Mem 64 → Prop), lu.getOffset < 2 ^ 64 ∧
    lv.getOffset < 2 ^ 64 ∧ (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧ W.RealL s lv v ∧
    ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (LkLevel.mkIMax lu lv) r)) → Q (r, ()) m'

theorem lk_level_mk_imax_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hIsOne : Γ.Has "lk_level_is_one" lkLevelIsOneSpec)
    (hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax_raw" lkLevelMkIMaxRawSpec) :
    ∀ xs m Q X, lkLevelMkIMaxSpec xs m Q X → Func.wp Γ lk_level_mk_imax.body xs m Q X := by
  dsimp [lk_level_mk_imax]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X ⟨σ, W, ops, s0, ext, lu, lv, F, hfu, hfv, hm0, hu, hv, hQ0⟩
  unfold Func.wp lk_level_mk_imax_body
  refine wpCall hNZ <| ops.level_is_never_zero_ok hv hm0 fun _ m1 hm1 hnz =>
    lkBoolOrOom_wp hnz hm1 hQ0 (fun hnzv => wpCall hMkMax
      ⟨σ, W, ops, s0, ext, lu, lv, F, hfu, hfv, hm1, hu, hv,
        ((by unfold LkLevel.mkIMax; simp [hnzv] : LkLevel.mkIMax lu lv = LkLevel.mkMax lu lv) ▸
          hQ0)⟩) fun hnzv => ?_
  by_cases hvZ : v = 1#64
  · have hlvZ := (ops.level_zero_iff hv).1.mp hvZ; subst hvZ; fsimp [wpS]
    exact ⟨fun _ => ((by rw [hlvZ]; unfold LkLevel.mkIMax; simp [LkLevel.isNeverZero] :
      LkLevel.mkIMax lu lv = LkLevel.zero) ▸ hQ0) 1#64 s0 m1 (W.step_refl s0) hm1
      (Or.inr ⟨by decide, ops.level_zero_ok s0⟩), fun h => absurd rfl h⟩
  · have hlvNZ : (lv == .zero) = false :=
      beq_false_of_ne fun h => hvZ ((ops.level_zero_iff hv).1.mpr h)
    fsimp [wpS]; refine ⟨fun h => absurd h hvZ, fun _ => ?_⟩
    refine wp_join_state0 (α := Unit)
      (fun _ m' => m' = m1 ∧ (lu == .zero || lu == .succ .zero) = true)
      (fun _ _ _ ⟨hmEq, hu01⟩ => by
        subst hmEq
        exact lkIncRet_wp hInc hm1 hv (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hu01]) hQ0)
      fun Jret hJret => ?_
    by_cases huZ : u = 1#64
    · have hluZ := (ops.level_zero_iff hu).1.mp huZ; subst huZ
      fsimp [wpS]
      exact ⟨fun _ => hJret () m1 ⟨rfl, by simp [hluZ]⟩, fun h => absurd rfl h⟩
    · have hluNZ : (lu == .zero) = false :=
        beq_false_of_ne fun h => huZ ((ops.level_zero_iff hu).1.mpr h)
      fsimp [wpS]; refine ⟨fun h => absurd h huZ, fun _ => ?_⟩
      refine wpCall hIsOne <| ops.level_is_one_ok hu hm1 ?_
      cases h1u : (lu == .succ .zero) with
      | true =>
        simp only [↓reduceIte]; fsimp [wpS]
        exact ⟨fun _ => hJret () m1 ⟨rfl, by simp [h1u]⟩, fun h => absurd h (by decide)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpS]
        refine ⟨fun h => absurd h (by decide), fun _ => wpCall hEq <| ops.level_eq_ok hu hv hm1
          fun _ m2 hm2 heq => lkBoolOrOom_wp heq hm2 hQ0
            (fun h1 => lkIncRet_wp hInc hm2 hu
              (by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hluNZ, h1u, h1]) hQ0)
            fun h1 => lkInc2Mk_wp hInc hMkIMax hm2 hu hv
              (fun hu' hv' hm' => ops.level_mk_imax_raw_ok hu' hv' hm')
              ((by unfold LkLevel.mkIMax; simp [hnzv, hlvNZ, hluNZ, h1u, h1] :
                LkLevel.mkIMax lu lv = .imax lu lv) ▸ hQ0)⟩

@[expose] def lkLevelMkIMaxAuxSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, pool, u1, u2, ()) m Q _ => ∃ (σ : Type) (W : LkBaseWorld rt pool σ)
    (_ : LkLevelWorldOps W) (s : σ) (ext : AllocMap) (lu1 lu2 : LkLevel) (F : Mem 64 → Prop),
    (W.Inv s ext ⋆ F) m ∧ W.RealL s lu1 u1 ∧ W.RealL s lu2 u2 ∧
    ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lkMkIMaxAux lu1 lu2) r)) → Q (r, ()) m'

theorem lk_level_mk_imax_aux_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax_raw" lkLevelMkIMaxRawSpec) :
    ∀ xs m Q X, lkLevelMkIMaxAuxSpec xs m Q X → Func.wp Γ lk_level_mk_imax_aux.body xs m Q X := by
  dsimp [lk_level_mk_imax_aux]
  rintro ⟨rt, pool, u1, u2, ⟨⟩⟩ m0 Q X ⟨σ, W, ops, s0, ext, lu1, lu2, F, hm0, hu1, hu2, hQ0⟩
  unfold Func.wp lk_level_mk_imax_aux_body; by_cases hu2Z : u2 = 1#64
  · have hlu2Z := (ops.level_zero_iff hu2).1.mp hu2Z; subst hu2Z; fsimp [wpS]
    exact ⟨fun _ => ((by unfold lkMkIMaxAux; simp [hlu2Z] :
      lkMkIMaxAux lu1 lu2 = LkLevel.zero) ▸ hQ0) 1#64 s0 m0 (W.step_refl s0) hm0
      (Or.inr ⟨by decide, ops.level_zero_ok s0⟩), fun h => absurd rfl h⟩
  · have hlu2NZ : (lu2 == .zero) = false :=
      beq_false_of_ne fun h => hu2Z ((ops.level_zero_iff hu2).1.mpr h)
    fsimp [wpS]; refine ⟨fun h => absurd h hu2Z, fun _ => ?_⟩; by_cases hu1Z : u1 = 1#64
    · have hlu1Z := (ops.level_zero_iff hu1).1.mp hu1Z; subst hu1Z
      exact ⟨fun _ => lkIncRet_wp hInc hm0 hu2 (by unfold lkMkIMaxAux; simp [hlu2NZ, hlu1Z]) hQ0,
        fun h => absurd rfl h⟩
    · have hlu1NZ : lu1 ≠ .zero := fun h => hu1Z ((ops.level_zero_iff hu1).1.mpr h)
      have hlu1NZb : (lu1 == .zero) = false := beq_false_of_ne hlu1NZ
      have hand1 := (isTaggedScalar_false_iff_and1_eq u1).mp
        (Bool.eq_false_iff.mpr fun h => hlu1NZ ((ops.level_zero_iff hu1).2.mp h))
      refine ⟨fun h => absurd h hu1Z, fun _ => ?_⟩
      refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m' ∧ (lu1 == .succ .zero) = false) ?_ ?_
      · rintro _J _ _ ⟨rfl, hnot1⟩
        exact wpCall hEq <| ops.level_eq_ok hu1 hu2 hm0 fun _ m1 hm1 heq =>
          lkBoolOrOom_wp heq hm1 hQ0
            (fun h1 => lkIncRet_wp hInc hm1 hu1
              (by unfold lkMkIMaxAux; simp [hlu2NZ, hlu1NZb, hnot1, h1]) hQ0)
            fun h1 => lkInc2Mk_wp hInc hMkIMax hm1 hu1 hu2
              (fun hu' hv' hm' => ops.level_mk_imax_raw_ok hu' hv' hm')
              ((by unfold lkMkIMaxAux; simp [hlu2NZ, hlu1NZb, hnot1, h1] :
                lkMkIMaxAux lu1 lu2 = .imax lu1 lu2) ▸ hQ0)
      · intro J hJ; fsimp [wpS]; refine ⟨fun _ => wpCall hTag <| ops.level_tag_ok hu1 hm0 ?_,
          fun h => absurd hand1 h⟩; cases lu1 with
        | zero => exact absurd rfl hlu1NZ
        | succ u1' =>
          fsimp [wpS]; refine ⟨fun _ => wpCall hGet <| ops.level_succ_arg_ok hu1 hm0
            fun up1 hup1 => ?_, fun h => absurd rfl h⟩
          by_cases hup1Z : up1 = 1#64
          · have hu1'Z := (ops.level_zero_iff hup1).1.mp hup1Z; subst hup1Z; fsimp [wpS]
            exact ⟨fun _ => lkIncRet_wp hInc hm0 hu2
              (by unfold lkMkIMaxAux; simp [hlu2NZ, hu1'Z]) hQ0, fun h => absurd rfl h⟩
          · have hnot1 : (LkLevel.succ u1' == .succ .zero) = false := beq_false_of_ne fun h => by
              injection h with h'; exact hup1Z ((ops.level_zero_iff hup1).1.mpr h')
            fsimp [wpS]; exact ⟨fun h => absurd h hup1Z, fun _ => hJ () m0 ⟨rfl, hnot1⟩⟩
        | _ => fsimp [wpS]; dsimp only [lkLevelTag]; exact ⟨fun h => absurd h (by decide),
            fun _ => hJ () m0 ⟨rfl, beq_false_of_ne (by intro h; cases h)⟩⟩

/-! ## 2. `lk_level_lparams_to_levels` -/
private theorem allocMap_erase_insert {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    (hnone : ext p = none) : AllocMap.erase (AllocMap.insert ext p cap) p = ext := by
  funext q; unfold AllocMap.erase AllocMap.insert
  by_cases hq : q = p; · subst hq; simp [hnone]
  · simp [hq]
private theorem lkBaseFreeBytes {rt pool p : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s : σ} {ext : AllocMap} {cap : Nat} {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost} (hp0 : p ≠ 0#64) (hnone : ext p = none) (hlen : bs.length = cap)
    (hm : (W.Inv s (AllocMap.insert ext p cap) ⋆ bytes p bs ⋆ F) m)
    (hQ : ∀ m', (W.Inv s ext ⋆ F) m' → Q () m') : c0MheapFreeSpec (rt, p, ()) m Q X :=
  W.free_ok hp0 (by simp [AllocMap.insert]) (bytes_to_region_sep hlen hm) fun m' hm' =>
    hQ m' (by rwa [allocMap_erase_insert hnone] at hm')
private theorem lkBaseFreeBytes_r {rt pool p : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s : σ} {ext : AllocMap} {cap : Nat} {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost} (hp0 : p ≠ 0#64) (hnone : ext p = none) (hlen : bs.length = cap)
    (hm : (W.Inv s (AllocMap.insert ext p cap) ⋆ (bytes p bs ⋆ F)) m)
    (hQ : ∀ m', (W.Inv s ext ⋆ F) m' → Q () m') : c0MheapFreeSpec (rt, p, ()) m Q X :=
  lkBaseFreeBytes hp0 hnone hlen (by fperm hm) hQ

@[expose] def lkLevelLParamsToLevelsSpec : Spec [i64, i64] [i64] := fun (rt, lparams, ()) m Q _ =>
  ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (s : σ)
    (ext : AllocMap) (ns : List LkName) (F : Mem 64 → Prop), (W.Inv s ext ⋆ F) m ∧
    W.RealNList s ns lparams ∧ ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealLList s' (ns.map LkLevel.param) r)) → Q (r, ()) m'

theorem lk_level_lparams_to_levels_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec) :
    ∀ xs m Q X, lkLevelLParamsToLevelsSpec xs m Q X →
      Func.wp Γ lk_level_lparams_to_levels.body xs m Q X := by
  dsimp [lk_level_lparams_to_levels]
  rintro ⟨rt, lp0, ⟨⟩⟩ m0 Q X ⟨pool, σ, W, ops, s0, ext, ns0, F, hm0, hns0, hQ0⟩
  unfold Func.wp lk_level_lparams_to_levels_body; cases ns0 with
  | nil =>
    have hand := (isTaggedScalar_iff_and1_ne lp0).mp ((ops.list_name_nil_iff hns0).mpr rfl)
    fsimp [wpS]; exact ⟨fun _ => hQ0 1#64 s0 m0 (W.step_refl s0) hm0
      (Or.inr ⟨by decide, ops.list_level_nil_ok s0⟩), fun h => absurd h hand⟩
  | cons nHead nTail =>
    let ns0 : List LkName := nHead :: nTail
    have hand0 := (isTaggedScalar_false_iff_and1_eq lp0).mp
      (Bool.eq_false_iff.mpr fun h => by have := (ops.list_name_nil_iff hns0).mp h; cases this)
    fsimp [wpS]; refine ⟨fun h => absurd hand0 h, fun _ => ?_⟩
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List LkName)
      (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.length)
      (fun st => W.RealNList s0 st.2.2 st.2.1 ∧ st.1.toNat + st.2.2.length = ns0.length ∧
        st.1.toNat ≤ 0x0FFFFFFF) (fun _ => Eq m0) emp
      (fun _L hL => hL (0#64, lp0, ns0) m0 ⟨hns0, by dsimp; simp, by dsimp; decide⟩
        (by rw [sep_emp]))
      fun _L ⟨len, cur, rem⟩ m1 ⟨hrem, hsum, hle⟩ hm1 ih1 => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ⊢; dsimp only at hrem hsum hle
    cases rem with
    | cons hd tl =>
      have hand := (isTaggedScalar_false_iff_and1_eq cur).mp
        (Bool.eq_false_iff.mpr fun h => by have := (ops.list_name_nil_iff hrem).mp h; cases this)
      fsimp [wpS]; refine ⟨fun _ => ?_, fun h => absurd hand h⟩
      by_cases hbig : 0x0FFFFFFF ≤ len.toNat
      · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = true := by unfold BitVec.ule; simp [hbig]
        clear ih1; exact jnzBT huge (hQ0 0#64 s0 m0 (W.step_refl s0) hm0 (Or.inl rfl))
      · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = false := by unfold BitVec.ule; simp [hbig]
        refine jnzBF huge (wpCall hGet <| ops.list_name_tl_ok hrem hm0 fun tp htp => ?_)
        have hl1 := bv64_add_nat (a := len) (n := 1) (by omega)
        exact ih1 (len + 1#64, tp, tl) m0 (by simp)
          ⟨htp, by dsimp only; simp at hsum; rw [hl1]; omega, by dsimp only; rw [hl1]; omega⟩
          (by rw [sep_emp])
    | nil =>
      have hand := (isTaggedScalar_iff_and1_ne cur).mp ((ops.list_name_nil_iff hrem).mpr rfl)
      have hlenEq : len.toNat = ns0.length := by simp at hsum; exact hsum
      clear ih1; fsimp [wpS]; refine ⟨fun h => absurd h hand, fun _ =>
        wpCall hMalloc <| W.malloc_ok hm0 fun raw m1 hres => ?_⟩
      rcases hres with ⟨rfl, hm1⟩ | ⟨cap, hraw0, hszLe, hcapLt, _, hnone, hm1⟩
      · fsimp [wpS]; exact ⟨fun _ => hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl),
          fun h => absurd rfl h⟩
      · have hcapGe : 8 * ns0.length ≤ cap := by
          dsimp only [Arg.val] at hszLe
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlenEq] at hszLe; exact hszLe
        obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
          (region raw cap ⋆ (W.Inv s0 (AllocMap.insert ext raw cap) ⋆ F)) m1)
        fsimp [wpS]; refine ⟨fun h => absurd h hraw0, fun _ => wp_while_record (ts := [i64, i64])
          (α := BitVec 64 × BitVec 64 × List (BitVec 64 × LkName) × List LkName × List UInt8)
          (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.2.1.length)
          (fun st => let (cur, i, filled, rem, tail) := st
            filled.length = i.toNat ∧ i.toNat ≤ ns0.length ∧ filled.map Prod.snd ++ rem = ns0 ∧
            W.RealNList s0 rem cur ∧ (∀ e ∈ filled, W.RealN s0 e.2 e.1) ∧
            8 * filled.length + tail.length = cap)
          (fun st => W.Inv s0 (AllocMap.insert ext raw cap) ⋆
            (bytes raw (bytes64 (st.2.2.1.map Prod.fst) ++ st.2.2.2.2) ⋆ F)) emp
          (fun _L2 hL2 => hL2 (lp0, 0#64, [], ns0, bs1) m1
            ⟨rfl, Nat.zero_le _, rfl, hns0, fun _ h => by simp at h, by simp [hbs1Len]⟩
            (by rw [sep_emp]; fperm hm1r))
          fun _L2 ⟨cur2, i, filled, rem2, tail⟩ m2 ⟨hflen, hile, hsplit, hrem2, hfReal, htot⟩
            hm2 ih2 => ?_⟩
        rw [sep_emp] at hm2; dsimp only [Blocks.get]; cases rem2 with
        | cons hd tl =>
          have hiLt : i.toNat < ns0.length := by
            have := congrArg List.length hsplit; simp at this; omega
          have hult := bv64_ult_iff.1.mpr (by rw [hlenEq]; exact hiLt : i.toNat < len.toNat)
          fsimp [wpS]; refine ⟨fun _ => wpCall hGet <| ops.list_name_hd_ok hrem2 hm2 fun np hnp =>
            ?_, fun h => (by rw [hult] at h; cases h)⟩
          obtain ⟨_, hsp⟩ := bytes_u64_push_split (stk := raw) (xs := filled.map Prod.fst)
            (tail := tail) (F := W.Inv s0 (AllocMap.insert ext raw cap) ⋆ F)
            (by omega) (by rw [List.length_map]; omega) (by fperm hm2)
          fsimp [wpS]; rw [bv64_mul8_eq i (by omega), ← hflen, ← List.length_map Prod.fst]
          refine store_cell64_step _ np hsp rfl fun m3 hm3 => ?_
          have hm3' : (W.Inv s0 (AllocMap.insert ext raw cap) ⋆ (bytes raw
              (bytes64 ((filled ++ [(np, hd)]).map Prod.fst) ++ tail.drop 8) ⋆ F)) m3 := by
            have h := bytes_u64_push_merge (stk := raw) (x := np) (xs := filled.map Prod.fst)
              (tail' := tail.drop 8) (F := W.Inv s0 (AllocMap.insert ext raw cap) ⋆ F)
              (by rw [List.length_map, List.length_drop]; omega) hm3
            simpa [List.map_append] using (by fperm h :
              (W.Inv s0 (AllocMap.insert ext raw cap) ⋆
                (bytes raw (bytes64 (filled.map Prod.fst ++ [np]) ++ tail.drop 8) ⋆ F)) m3)
          refine wpCall hGet <| ops.list_name_tl_ok hrem2 hm3' fun tp htp => ?_
          have hi1 := bv64_add_nat (a := i) (n := 1) (by omega)
          exact ih2 (tp, i + 1#64, filled ++ [(np, hd)], tl, tail.drop 8) m3 (by simp)
            ⟨by simp [hflen, hi1], by rw [hi1]; omega,
              by rw [List.map_append]; simpa [List.append_assoc] using hsplit, htp,
              fun e he => by rcases List.mem_append.mp he with h1 | h2
                             · exact hfReal e h1
                             · simp at h2; subst h2; exact hnp,
              by simp [List.length_drop]; omega⟩ (by rw [sep_emp]; exact hm3')
        | nil =>
          have hfi : filled.length = ns0.length := by
            have := congrArg List.length hsplit; simp at this; omega
          have hult := bv64_ult_iff.2.mpr (by omega : ¬i.toNat < len.toNat)
          clear ih2; fsimp [wpS]; refine ⟨fun h => (by rw [hult] at h; cases h), fun _ => ?_⟩
          refine wp_while_record (ts := [i64, i64])
            (α := BitVec 64 × BitVec 64 × List (BitVec 64 × LkName) × List LkName × σ × List UInt8)
            (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.1.length)
            (fun st => let (remLen, acc, pref, built, s, tail3) := st
              W.Step s0 s ∧ pref.length = remLen.toNat ∧ pref.map Prod.snd ++ built = ns0 ∧
              (∀ e ∈ pref, W.RealN s e.2 e.1) ∧ W.RealLList s (built.map LkLevel.param) acc ∧
              8 * pref.length + tail3.length = cap)
            (fun st => W.Inv st.2.2.2.2.1 (AllocMap.insert ext raw cap) ⋆
              (bytes raw (bytes64 (st.2.2.1.map Prod.fst) ++ st.2.2.2.2.2) ⋆ F)) emp
            (fun _L3 hL3 => hL3 (len, 1#64, filled, [], s0, tail) m2
              ⟨W.step_refl s0, by omega, hsplit, hfReal, ops.list_level_nil_ok s0, htot⟩
              (by rw [sep_emp]; exact hm2))
            fun _L3 ⟨remLen, acc, pref, built, s, tail3⟩ m3
              ⟨hst, hplen, hpsplit, hpReal, hacc, htot3⟩ hm3 ih3 => ?_
          rw [sep_emp] at hm3; dsimp only [Blocks.get]; by_cases hremZ : remLen = 0#64
          · subst hremZ; have hpNil := List.eq_nil_of_length_eq_zero hplen; subst hpNil
            have hbuiltEq : built = ns0 := by simpa using hpsplit
            subst hbuiltEq; clear ih3; fsimp [wpS]
            exact ⟨fun h => absurd h (by decide), fun _ => wpCall hFree <| lkBaseFreeBytes_r hraw0
              hnone (by simpa [bytes64] using htot3) hm3 fun m4 hm4 => hQ0 acc s m4 hst hm4
                (if h0 : acc = 0#64 then Or.inl h0 else Or.inr ⟨h0, hacc⟩)⟩
          · have hpos : 0 < remLen.toNat :=
              Nat.pos_of_ne_zero fun h => hremZ (BitVec.eq_of_toNat_eq h)
            have hugt : (0#64 : BitVec 64).ult remLen = true := by unfold BitVec.ult; simp [hpos]
            obtain ⟨pInit, ⟨nm, nLast⟩, rfl⟩ :=
              list_exists_snoc (xs := pref) (fun h => by simp [h] at hplen; omega)
            have hsub : (remLen - 1#64).toNat = pInit.length := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]; simp at hplen; omega
            have hfit3 : 8 * ((pInit.map Prod.fst).length + 1) + tail3.length ≤ 2 ^ 64 := by
              rw [List.length_map]; simp at htot3; omega
            have hm3_pop := bytes_u64_pop_split (stk := raw) (x := nm) (xs := pInit.map Prod.fst)
              (tail := tail3) (F := W.Inv s (AllocMap.insert ext raw cap) ⋆ F) hfit3 (by
                simpa [List.map_append] using (by fperm hm3 :
                  (bytes raw (bytes64 ((pInit ++ [(nm, nLast)]).map Prod.fst) ++ tail3) ⋆
                    (W.Inv s (AllocMap.insert ext raw cap) ⋆ F)) m3))
            have hmerge3 : (W.Inv s (AllocMap.insert ext raw cap) ⋆
                (bytes raw (bytes64 (pInit.map Prod.fst) ++
                  (Int.toBytes 8 nm.toInt ++ tail3)) ⋆ F)) m3 := by
              have h := bytes_u64_pop_merge (stk := raw) (x := nm) (xs := pInit.map Prod.fst)
                (tail := tail3) (F := W.Inv s (AllocMap.insert ext raw cap) ⋆ F) hfit3 hm3_pop
              fperm h
            have htailLen' : 8 * pInit.length + (Int.toBytes 8 nm.toInt ++ tail3).length = cap := by
              rw [List.length_append, Int.toBytes_length]; simp at htot3; omega
            have hlenBs3' : (bytes64 (pInit.map Prod.fst) ++
                (Int.toBytes 8 nm.toInt ++ tail3)).length = cap := by
              rw [List.length_append, bytes64_length, List.length_map]; omega
            fsimp [wpS]; refine jnzBT hugt ?_
            refine load_cell64_step _ hm3_pop (by
              have := congrArg List.length hpsplit; simp at this
              change raw + (remLen - 1#64) * (8 : BitVec 64) = _
              rw [bv64_mul8_eq (remLen - 1#64) (by rw [hsub]; omega), hsub, List.length_map]) ?_
            refine wpCall hInc <| W.inc_ok (W.valid_of_realN (hpReal (nm, nLast) (by simp)))
              hmerge3 fun s1 m4 hst1 hm4 => wpCall hMkParam <| ops.level_mk_param_ok
                (W.realN_mono hst1 (hpReal (nm, nLast) (by simp))) hm4
                fun p s2 m5 hst2 hm5 hpres => ?_
            rcases hpres with rfl | ⟨hp0, hpReal'⟩
            · clear ih3; fsimp [wpS]; exact ⟨fun _ => wpCall hDec <| W.dec_ok
                (W.valid_mono (W.step_trans hst1 hst2) (W.valid_of_realLList hacc)) hm5
                fun _ s3 m6 hst3 hm6 => wpCall hFree <| lkBaseFreeBytes_r hraw0 hnone hlenBs3' hm6
                  fun m7 hm7 => hQ0 0#64 s3 m7 (W.step_trans (W.step_trans hst
                    (W.step_trans hst1 hst2)) hst3) hm7 (Or.inl rfl), fun h => absurd rfl h⟩
            · fsimp [wpS]; refine ⟨fun h => absurd h hp0, fun _ => wpCall hCons <|
                ops.list_cons_level_ok hpReal' (W.realLList_mono (W.step_trans hst1 hst2) hacc) hm5
                  fun node s3 m6 hst3 hm6 hnres => ?_⟩
              have hst13 := W.step_trans hst1 (W.step_trans hst2 hst3)
              rcases hnres with rfl | ⟨hn0, hnodeReal⟩
              · clear ih3; fsimp [wpS]; exact ⟨fun _ => wpCall hFree <| lkBaseFreeBytes_r hraw0
                  hnone hlenBs3' hm6 fun m7 hm7 => hQ0 0#64 s3 m7 (W.step_trans hst hst13) hm7
                    (Or.inl rfl), fun h => absurd rfl h⟩
              · fsimp [wpS]; exact ⟨fun h => absurd h hn0, fun _ => ih3 (remLen - 1#64, node,
                    pInit, nLast :: built, s3, Int.toBytes 8 nm.toInt ++ tail3) m6 (by dsimp; simp)
                  ⟨W.step_trans hst hst13, hsub.symm,
                    by rw [List.map_append] at hpsplit; simpa [List.append_assoc] using hpsplit,
                    fun e he => W.realN_mono hst13 (hpReal e (List.mem_append_left _ he)),
                    by simpa [List.map_cons] using hnodeReal, htailLen'⟩
                  (by rw [sep_emp]; exact hm6)⟩

/-! ## 3. `lk_level_get_undef_param` -/
private def lkStackUndefParam (ps : List LkName) : List (BitVec 64 × LkLevel) → Option LkName
  | [] => none | (_, u) :: r => (lkStackUndefParam ps r).orElse (fun _ => u.getUndefParam ps)
private theorem lkStackUndefParam_append (ps : List LkName) (s1 s2 : List (BitVec 64 × LkLevel)) :
    lkStackUndefParam ps (s1 ++ s2) =
      (lkStackUndefParam ps s2).orElse (fun _ => lkStackUndefParam ps s1) := by
  induction s1 with
  | nil => simp only [List.nil_append, lkStackUndefParam]; cases lkStackUndefParam ps s2 <;> rfl
  | cons _ xs ih =>
    simp only [List.cons_append, lkStackUndefParam, ih]
    cases lkStackUndefParam ps s2 <;> cases lkStackUndefParam ps xs <;> rfl
private theorem lkStackUndefParam_snoc (ps : List LkName) (st : List (BitVec 64 × LkLevel))
    (p : BitVec 64) (u : LkLevel) : lkStackUndefParam ps (st ++ [(p, u)]) =
      (u.getUndefParam ps).orElse (fun _ => lkStackUndefParam ps st) := by
  rw [lkStackUndefParam_append]; simp [lkStackUndefParam, Option.orElse]
private theorem lkLevel_getUndefParam_noParam {u : LkLevel} {ps : List LkName}
    (h : u.structHasParam = false) : u.getUndefParam ps = none := by
  unfold LkLevel.getUndefParam; simp [h]
private theorem lkLevelMemAt_hasParam_lift {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {u : LkLevel} {p : BitVec 64}
    (hu : lkLevelMemAt NatAt mR u p) {Q : Post [i32]} {X : XPost}
    (hQ : Q (if u.structHasParam then 1#32 else 0#32, ()) m') :
    lkLevelHasParamSpec (p, ()) m' Q X := by
  dsimp only [lkLevelHasParamSpec]; refine lkLevelMemAt_data_lift hF hu ?_
  rwa [(lkLevel_data_hasMVar_hasParam u).2]
private theorem bv64_shl1_add2 {cap : BitVec 64} (h : cap.toNat ≤ 0x01000000) :
    ((cap <<< (1 : Nat)) + (2 : BitVec 64)).toNat = 2 * cap.toNat + 2 := by
  have hsh : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have := bv64_add_nat (a := cap <<< (1 : Nat)) (n := 2) (by rw [hsh]; omega); rwa [hsh] at this
private theorem lkNameListMemLoop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop} {mR m : Mem 64}
    {pool nmp lp0 : BitVec 64} {nm : LkName} {lps0 : List LkName}
    {onHit onMiss : BitVec 64 → Expr Val Cont rs}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hF : (F ⋆ Eq mR) m) (hC : LkNatPairCompat NatAt mR) (hnm : lkNameMemAt NatAt mR nm nmp)
    (hlp0 : lkListMemAt (fun p n => lkNameMemAt NatAt mR n p) mR lps0 lp0)
    (hHit : lps0.contains nm = true → ∀ ps, wp Γ Q X (onHit ps) m)
    (hMiss : lps0.contains nm = false → wp Γ Q X (onMiss 1#64) m) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
      eBin64 (OpCode.and i64) (Arg.var p.1) (Arg.imm 1) fun p1 =>
      eCmp64 CmpOp.eq (Arg.var p1) (Arg.imm 0) fun p2 =>
      Expr.jnz (Arg.var p2)
        (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p.1, Arg.imm 0, ())
          fun p3 => Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
            (Arg.var pool, Arg.var nmp, Arg.var p3.1, ()) fun p4 =>
            eCmp32 CmpOp.ne (Arg.var p4.1) (Arg.imm 0) fun p5 =>
            Expr.jnz (Arg.var p5) (onHit p.1)
              (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p.1, Arg.imm 1, ())
                fun p6 => Expr.jump Js.1 (Arg.var p6.1, ())))
        (onMiss p.1)) Blocks.nil) (fun Js => Expr.jump Js.1 (Arg.var lp0, ()))) m := by
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
    (fun s => (s.1, ())) (fun s => s.2.length)
    (fun s => lkListMemAt (fun p n => lkNameMemAt NatAt mR n p) mR s.2 s.1 ∧
      s.2.contains nm = lps0.contains nm) (fun _ => Eq m) emp
    (fun _Lp hLp => hLp (lp0, lps0) m ⟨hlp0, rfl⟩ (by rw [sep_emp]))
    fun _Lp ⟨ps, rem⟩ m1 ⟨hps, hcont⟩ hm1 ihp => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hps hcont ⊢; cases rem with
  | nil =>
    subst hps; clear ihp; fsimp [wpS]
    exact ⟨fun h => absurd h (by decide), fun _ => hMiss (by rw [← hcont]; rfl)⟩
  | cons pHd pTl =>
    rcases hps with ⟨hnsp, hdrP, hpp, tpp, RP, _, hmP, hpm, hpt⟩
    have handp := (isTaggedScalar_false_iff_and1_eq ps).mp hnsp
    have hmP0 : (cell64 (ps + 8#64) hpp ⋆
        (LeanObjHdr.bytesRep.atPtr ps hdrP ⋆ cell64 (ps + 16#64) tpp ⋆ RP)) mR := by fperm hmP
    have hmP1 : (cell64 (ps + 16#64) tpp ⋆
        (LeanObjHdr.bytesRep.atPtr ps hdrP ⋆ cell64 (ps + 8#64) hpp ⋆ RP)) mR := by fperm hmP
    fsimp [wpS]; refine ⟨fun _ => wpCall hGet ⟨hpp, _,
      (by dsimp only [vals, Arg.val]; rw [bv64_add_off0_l]; exact sep_eq_lift hmP0 hF),
      wpCall hNEq ⟨NatAt, nm, pHd, lkNatPairCompat_lift_m hF hC, lkNameMemDet_of_nat_det hC.2,
        lkNameMemAt_lift_m hF hnm, lkNameMemAt_lift_m hF hpm, ?_⟩⟩, fun h => absurd handp h⟩
    cases hneq : (nm == pHd) with
    | true =>
      simp only [List.elem_cons, hneq] at hcont; clear ihp; fsimp [wpS]
      exact ⟨fun _ => hHit hcont.symm ps, fun h => absurd h (by decide)⟩
    | false =>
      simp only [List.elem_cons, hneq] at hcont; fsimp [wpS]
      refine ⟨fun h => absurd rfl h, fun _ => wpCall hGet
        ⟨tpp, _, by dsimp only [vals, Arg.val]; rw [bv64_add_off1_l]; exact sep_eq_lift hmP1 hF,
          ihp (tpp, pTl) m (by simp) ⟨hpt, hcont⟩ (by rw [sep_emp])⟩⟩
private structure UndefSt where
  cap : BitVec 64
  stk : BitVec 64
  top : BitVec 64
  st : List (BitVec 64 × LkLevel)
  regs : List RegionEntry
  rawCap : Nat
  tail : List UInt8
private abbrev UndefSt.Inv (NatAt : BitVec 64 → Nat → Prop) (mR : Mem 64) (lu0 : LkLevel)
    (lps0 : List LkName) (regs0 : List RegionEntry) (live0 : AllocMap) (u : UndefSt) : Prop :=
  SameRegionsGeom regs0 u.regs ∧ u.stk ≠ 0#64 ∧ live0 u.stk = none ∧ u.st.length = u.top.toNat ∧
  u.top.toNat ≤ u.cap.toNat ∧ 0 < u.cap.toNat ∧ u.cap.toNat ≤ 0x01000000 ∧
  8 * u.cap.toNat ≤ u.rawCap ∧ 8 * u.st.length + u.tail.length = u.rawCap ∧
  u.stk.toNat + u.rawCap < 2 ^ 64 ∧ (∀ e ∈ u.st, lkLevelMemAt NatAt mR e.2 e.1) ∧
  lkStackUndefParam lps0 u.st = lu0.getUndefParam lps0
private abbrev UndefSt.Mem (rt : BitVec 64) (live0 : AllocMap) (mR : Mem 64) (u : UndefSt) :
    Mem 64 → Prop :=
  MultiHeapInv rt u.regs (AllocMap.insert live0 u.stk u.rawCap) ⋆
    bytes u.stk (bytes64 (u.st.map Prod.fst) ++ u.tail) ⋆ Eq mR
private theorem lkUndefPush1 {rt stk top p : BitVec 64} {b : LkLevel}
    {regs : List RegionEntry} {live0 : AllocMap} {rawCap : Nat}
    {st : List (BitVec 64 × LkLevel)} {tail : List UInt8} {mR m : Mem 64} {Q : Mem 64 → Prop}
    (hlen : st.length = top.toNat) (h8 : 8 ≤ tail.length)
    (htot : 8 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ Eq mR) m)
    (hk : ∀ m', (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 ((st ++ [(p, b)]).map Prod.fst) ++ tail.drop 8) ⋆ Eq mR) m' → Q m') :
    storeOk m i64 (stk + top * 8) ∧ Q (storeMem m i64 (stk + top * 8) p) := by
  obtain ⟨_, ha, hsp⟩ := lkStackPushPrep hlen (by omega) h8 htot hfit hm
  exact store_cell64_step _ p hsp (by exact ha) fun m' hm' =>
    hk m' (lkStackPushFinish (b := b) h8 htot hfit hm')

@[expose] def lkLevelGetUndefParamSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, l, lparams, ()) m Q _ => ∃ (NatAt : BitVec 64 → Nat → Prop) (lu : LkLevel)
    (lps : List LkName) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
    (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ LkNatPairCompat NatAt mR ∧ lkLevelMemAt NatAt mR lu l ∧
    lkListMemAt (fun p n => lkNameMemAt NatAt mR n p) mR lps lparams ∧
    ∀ (res : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64), SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ Eq mR) m' → (res = 2#64 ∨ match lu.getUndefParam lps with
        | none => res = 0#64 | some nm => lkNameMemAt NatAt mR nm res) → Q (res, ()) m'

theorem lk_level_get_undef_param_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkLevelGetUndefParamSpec xs m Q X →
      Func.wp Γ lk_level_get_undef_param.body xs m Q X := by
  dsimp [lk_level_get_undef_param]
  rintro ⟨rt, pool, l0, lp0, ⟨⟩⟩ m0 Q X ⟨NatAt, lu0, lps0, regs0, live0, mR, hm0, hC, hl0, hlp0,
    hQ0⟩
  unfold Func.wp lk_level_get_undef_param_body
  have hQ0_same : ∀ res, (res = 2#64 ∨ match lu0.getUndefParam lps0 with
      | none => res = 0#64 | some nm => lkNameMemAt NatAt mR nm res) → Q (res, ()) m0 :=
    fun res hr => hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0 hr
  refine wpCall hHP <| lkLevelMemAt_hasParam_lift hm0 hl0 ?_
  cases hhp0 : lu0.structHasParam with
  | false =>
    fsimp [wpS]; exact ⟨fun _ => hQ0_same 0#64
      (Or.inr (by rw [lkLevel_getUndefParam_noParam hhp0])), fun h => absurd rfl h⟩
  | true =>
    fsimp [wpS]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m') ?_ ?_
    · rintro _Js _ _ rfl; fsimp [wpS]; refine wpCall hMalloc ⟨regs0, live0, Eq mR, hm0, ?_⟩
      rintro raw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, ac1, hgeom1, hraw0, _, hac1, _, _, _, hfit1,
        hlive1, hm1⟩)
      · fsimp [wpS]; exact ⟨fun _ => hQ0 2#64 regs0 m1 (SameRegionsGeom.refl regs0) hm1
          (Or.inl rfl), fun h => absurd rfl h⟩
      · obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
          (region raw ac1 ⋆ (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1)
        have hcap1_le : 128 ≤ ac1 := hac1
        fsimp [wpS]; refine ⟨fun h => absurd h hraw0, fun _ => lkUndefPush1 (top := 0#64)
          (st := ([] : List (BitVec 64 × LkLevel))) (tail := bs1) (b := lu0) rfl (by omega)
          (by simp [hbs1Len]) hfit1 (by fperm hm1r) fun m2 hm2' => ?_⟩
        clear hm1 hm1r; refine wp_join_state (ts := [i64, i64, i64, i64, i32])
          (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 ×
            List RegionEntry × Nat × List UInt8)
          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
          (fun s m' => let (_, stk, _, found, oom, regs, rawCap, bs) := s
            SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ live0 stk = none ∧ bs.length = rawCap ∧
            (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ bytes stk bs ⋆ Eq mR) m' ∧
            (oom ≠ 0#32 ∨ match lu0.getUndefParam lps0 with
              | none => found = 0#64 | some nm => lkNameMemAt NatAt mR nm found)) ?_ ?_
        · rintro _Je ⟨_, stk, _, found, oom, regs, rawCap, bs⟩ m3
            ⟨hgeom, hstk0, hlive, hbsLen, hm3, hres⟩
          dsimp only [Blocks.get]; refine wpCall hFree <| lkStackFreeSpec hstk0 hlive hbsLen hm3
            fun regs' m4 hgeom' hm4 => wp_join_state1 (t := i64) (α := BitVec 64) (fun r => r)
              (fun r m' => m4 = m' ∧ (r = 2#64 ∨ match lu0.getUndefParam lps0 with
                | none => r = 0#64 | some nm => lkNameMemAt NatAt mR nm r))
              (fun _ r _ ⟨rfl, hr⟩ => hQ0 r regs' m4 (SameRegionsGeom.trans hgeom hgeom') hm4 hr)
              (fun _ hJr => by
                by_cases hoom : oom = 0#32
                · subst hoom; fsimp [wpS]; exact ⟨fun h => absurd rfl h,
                    fun _ => hJr found m4 ⟨rfl, Or.inr (hres.resolve_left (· rfl))⟩⟩
                · fsimp [wpS]; exact ⟨fun _ => hJr 2#64 m4 ⟨rfl, Or.inl rfl⟩,
                    fun h => absurd h hoom⟩)
        · intro Je hJe; refine wp_while_record (ts := [i64, i64, i64]) (α := UndefSt)
            (fun u => (u.cap, u.stk, u.top, ())) (fun u => lkListSizeSum u.st)
            (UndefSt.Inv NatAt mR lu0 lps0 regs0 live0) (UndefSt.Mem rt live0 mR) emp
            (fun _L hL => hL ⟨16#64, raw, 1#64, [(l0, lu0)], regs1, ac1, bs1.drop 8⟩ m2
              (by dsimp only [UndefSt.Inv]
                  exact ⟨hgeom1, hraw0, hlive1, rfl, by decide, by decide, by decide, hcap1_le,
                    by simp [List.length_drop, hbs1Len]; omega, hfit1,
                    fun e he => by simp at he; subst he; exact hl0,
                    by simp [lkStackUndefParam, Option.orElse]⟩) (by rw [sep_emp]; exact hm2'))
            fun _L ⟨cap, stk, top, st, regs, rawCap, tail⟩ m3 hUI hm3 ih => ?_
          dsimp only [UndefSt.Inv] at hUI
          rcases hUI with ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe, hrawCap, htotLen,
            hfit, hstMem, hinv⟩
          rw [sep_emp] at hm3; dsimp only [Blocks.get, UndefSt.Mem] at hm3 ⊢
          by_cases htopZ : top = 0#64
          · subst htopZ; have hstNil := List.eq_nil_of_length_eq_zero hstlen; subst hstNil
            clear ih; fsimp [wpS]; exact ⟨fun h => absurd h (by decide), fun _ =>
              hJe (cap, stk, 0#64, 0#64, 0#32, regs, rawCap,
                bytes64 (([] : List (BitVec 64 × LkLevel)).map Prod.fst) ++ tail) m3
                ⟨hgeom, hstk0, hlive, by simpa [bytes64] using htotLen, hm3,
                  Or.inr (by rw [← hinv]; rfl)⟩⟩
          · have hugt := bv64_ult_iff.1.mpr (by
              have : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
              change 0 < top.toNat; exact this : (0#64 : BitVec 64).toNat < top.toNat)
            obtain ⟨stInit, cur, lc, rfl, htopSub, haddr, htailLen', hm3_pop, hpopMem⟩ :=
              lkStackPopPrep htopZ hstlen (by omega) htotLen hfit hm3
            have hlc := hstMem (cur, lc) (by simp)
            have hstInitMem : ∀ e ∈ stInit, lkLevelMemAt NatAt mR e.2 e.1 :=
              fun e he => hstMem e (List.mem_append_left _ he)
            have hlenBs' : (bytes64 (stInit.map Prod.fst) ++
                (Int.toBytes 8 cur.toInt ++ tail)).length = rawCap := by
              rw [List.length_append, bytes64_length, List.length_map]; omega
            have hpopR : ((MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
                bytes stk (bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 cur.toInt ++ tail))) ⋆
                Eq mR) m3 := by fperm hpopMem
            have hinvS : (lc.getUndefParam lps0).orElse (fun _ => lkStackUndefParam lps0 stInit) =
                lu0.getUndefParam lps0 := by rwa [lkStackUndefParam_snoc] at hinv
            have hmeasBase : lkListSizeSum stInit < lkListSizeSum (stInit ++ [(cur, lc)]) := by
              rw [lkListSizeSum_append]; simp only [lkListSizeSum]; have := lkLevelSize_pos lc
              omega
            have htopSubLt : (top - 1#64).toNat < cap.toNat := by
              rw [htopSub]; simp at hstlen; omega
            let uPop : UndefSt :=
              ⟨cap, stk, top - 1#64, stInit, regs, rawCap, Int.toBytes 8 cur.toInt ++ tail⟩
            clear hm3; fsimp [wpS]; refine jnzBT hugt (load_cell64_step _ hm3_pop haddr
              (wpCall hHP <| lkLevelMemAt_hasParam_lift hpopR hlc ?_))
            cases hhp : lc.structHasParam with
            | false =>
              fsimp [wpS]; exact ⟨fun _ => ih uPop m3 hmeasBase (by
                dsimp only [uPop, UndefSt.Inv]
                exact ⟨hgeom, hstk0, hlive, htopSub.symm, by omega, hcapPos, hcapLe, hrawCap,
                  htailLen', hfit, hstInitMem,
                  by simpa [lkLevel_getUndefParam_noParam hhp, Option.orElse] using hinvS⟩)
                (by rw [sep_emp]; exact hpopMem), fun h => absurd rfl h⟩
            | true =>
              fsimp [wpS]; refine ⟨fun h => absurd h (by decide), fun _ => wpCall hTag <|
                lkLevelMemAt_lift hpopR hlc ?_⟩
              let StepI (u : UndefSt) (m' : Mem 64) : Prop :=
                lkListSizeSum u.st < lkListSizeSum (stInit ++ [(cur, lc)]) ∧
                u.Inv NatAt mR lu0 lps0 regs0 live0 ∧ u.Mem rt live0 mR m'
              refine wp_join_state (ts := [i64, i64, i64, i64, i32]) (α := UndefSt)
                (fun u => (u.cap, u.stk, u.top, 0#64, 0#32, ())) StepI
                (fun _ u m' ⟨hm, hi, hmem⟩ => ih u m' hm hi (by rw [sep_emp]; exact hmem))
                (fun J2 hJ2 => ?_)
              cases htag4 : (lkLevelTag lc == 4#32) with
              | true =>
                have h4 := eq_of_beq htag4
                cases lc with
                | param nm =>
                  rcases hlc with ⟨_, hdr, nmp, R, _, _, hcell, hnm⟩
                  fsimp [wpS]; refine ⟨fun _ => wpCall hGet <| lkCtorGet0_un_lift hcell hpopR ?_,
                    fun h => absurd rfl h⟩
                  refine wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
                    (fun s => (s.1, s.2, ()))
                    (fun s m' => m3 = m' ∧ s.2 = if lps0.contains nm then 1#32 else 0#32) ?_ ?_
                  · rintro _Jok ⟨_, ok⟩ _ ⟨rfl, rfl⟩; cases hcont : lps0.contains nm with
                    | false =>
                      fsimp [wpS]; exact ⟨fun _ => hJe (cap, stk, top - 1#64, nmp, 0#32, regs,
                        rawCap, bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 cur.toInt ++ tail))
                        m3 ⟨hgeom, hstk0, hlive, hlenBs', hpopMem, Or.inr (by
                          rw [← hinvS]; dsimp only [LkLevel.getUndefParam, LkLevel.structHasParam]
                          rw [hcont]; exact hnm)⟩, fun h => absurd rfl h⟩
                    | true =>
                      fsimp [wpS]; exact ⟨fun h => absurd h (by decide), fun _ => hJ2 uPop m3 (by
                        dsimp only [StepI, uPop, UndefSt.Inv, UndefSt.Mem]
                        exact ⟨hmeasBase, ⟨hgeom, hstk0, hlive, htopSub.symm, by omega, hcapPos,
                          hcapLe, hrawCap, htailLen', hfit, hstInitMem,
                          by rw [← hinvS]; dsimp only [LkLevel.getUndefParam,
                               LkLevel.structHasParam]; rw [hcont]; rfl⟩, hpopMem⟩)⟩
                  · intro Jok hJok; exact lkNameListMemLoop_wp (rs := [i64])
                      (onHit := fun ps => Expr.jump Jok (Arg.var ps, Arg.imm (t := i32) 1, ()))
                      (onMiss := fun ps => Expr.jump Jok (Arg.var ps, Arg.imm (t := i32) 0, ()))
                      hGet hNEq hpopR hC hnm hlp0
                      (fun hT ps => hJok (ps, 1#32) m3 ⟨rfl, by dsimp; rw [hT]; rfl⟩)
                      (fun hF => hJok (1#64, 0#32) m3 ⟨rfl, by dsimp; rw [hF]; rfl⟩)
                | _ => simp [lkLevelTag] at h4
              | false =>
                have hne4 : lkLevelTag lc ≠ 4#32 := fun h => by simp [h] at htag4
                fsimp [wpS]; refine ⟨fun h => absurd h hne4, fun _ => ?_⟩
                refine wp_join_state (ts := [i64, i64, i64, i32]) (α := UndefSt)
                  (fun u => (u.cap, u.stk, u.top, 0#32, ())) StepI (fun _ u m' h => hJ2 u m' h)
                  (fun J3 hJ3 => ?_)
                cases htag1 : (lkLevelTag lc == 1#32) with
                | true =>
                  have h1 := eq_of_beq htag1; cases lc with
                  | succ u' =>
                    rcases hlc with ⟨_, hdr, up, R, _, _, hcell, hu'⟩
                    have hnotFull : top - 1#64 ≠ cap := fun h => by
                      have := congrArg BitVec.toNat h; omega
                    fsimp [wpS]; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                    refine wp_join_state (ts := [i64, i64, i32]) (α := Unit)
                      (fun _ => (cap, stk, 0#32, ())) (fun _ m' => m3 = m') ?_ ?_
                    · rintro _J4 _ _ rfl
                      fsimp [wpS]; refine wpCall hGet <| lkCtorGet0_un_lift hcell hpopR <|
                        lkUndefPush1 (top := top - 1#64) (b := u') htopSub.symm
                          (by rw [List.length_append, Int.toBytes_length]; omega) htailLen' hfit
                          hpopMem fun m4 hm4' => ?_
                      have htB : ((top - 1#64) + 1#64).toNat = stInit.length + 1 := by
                        have := bv64_add_nat (a := top - 1#64) (n := 1) (by omega); omega
                      exact hJ3 ⟨cap, stk, (top - 1#64) + 1#64, stInit ++ [(up, u')], regs, rawCap,
                          (Int.toBytes 8 cur.toInt ++ tail).drop 8⟩ m4 (by
                        dsimp only [StepI, UndefSt.Inv, UndefSt.Mem]
                        exact ⟨by simp only [lkListSizeSum_append, lkListSizeSum, lkLevelSize]
                                  omega,
                          ⟨hgeom, hstk0, hlive, by simp [htB], by rw [htB]; omega, hcapPos, hcapLe,
                            hrawCap, by simp at htotLen ⊢; omega, hfit, fun e he => by
                              rcases List.mem_append.mp he with h1 | h2
                              · exact hstInitMem e h1
                              · simp at h2; subst h2; exact hu',
                            by rw [lkStackUndefParam_snoc, ← hinvS]
                               (conv => rhs; unfold LkLevel.getUndefParam); simp [hhp]⟩, hm4'⟩)
                    · intro J4 hJ4; fsimp [wpS]
                      exact ⟨fun h => absurd h hnotFull, fun _ => hJ4 () m3 rfl⟩
                  | _ => simp [lkLevelTag] at h1
                | false =>
                  have hne1 : lkLevelTag lc ≠ 1#32 := fun h => by simp [h] at htag1
                  have hbin : lkLevelTag lc = 2#32 ∨ lkLevelTag lc = 3#32 := by
                    cases lc with
                    | zero | mvar _ => simp [LkLevel.structHasParam] at hhp
                    | param _ => exact absurd rfl hne4 | succ _ => exact absurd rfl hne1
                    | max _ _ => exact Or.inl rfl | imax _ _ => exact Or.inr rfl
                  fsimp [wpS]; refine ⟨fun h => absurd h hne1, fun _ => ?_⟩
                  refine wp_join_state (ts := [i64, i64, i64, i32]) (α := UndefSt)
                    (fun u => (u.cap, u.stk, u.top, 0#32, ())) StepI (fun _ u m' h => hJ3 u m' h)
                    (fun J4 hJ4 => ?_)
                  refine wp_join_state0 (α := Unit) (fun _ m' => m3 = m') ?_ ?_
                  · rintro _J5 _ _ rfl
                    have hunp : ∃ (a b : LkLevel) (hdr : LeanObjHdr) (ap bp : BitVec 64)
                        (R : Mem 64 → Prop), (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
                          cell64 (cur + 8#64) ap ⋆ cell64 (cur + 16#64) bp ⋆
                          cell64 (cur + 24#64) lc.data ⋆ R) mR ∧ lkLevelMemAt NatAt mR a ap ∧
                        lkLevelMemAt NatAt mR b bp ∧
                        lc.getUndefParam lps0 = (a.getUndefParam lps0).orElse
                          (fun _ => b.getUndefParam lps0) ∧
                        lkLevelSize a + lkLevelSize b < lkLevelSize lc := by
                      cases lc with
                      | max a b | imax a b =>
                        rcases hlc with ⟨_, hdr, ap, bp, R, _, _, hcell, ha, hb⟩
                        refine ⟨a, b, hdr, ap, bp, R, hcell, ha, hb, ?_, by simp [lkLevelSize]⟩
                        (conv => lhs; unfold LkLevel.getUndefParam)
                        cases haP : a.structHasParam <;> cases hbP : b.structHasParam <;>
                          simp [LkLevel.structHasParam, haP, hbP, Option.orElse,
                            lkLevel_getUndefParam_noParam]
                      | _ => simp [lkLevelTag] at hbin
                    obtain ⟨a, b, hdr, ap, bp, R, hcell, ha, hb, hundef, hsz⟩ := hunp
                    refine wp_join_state (ts := [i64, i64, i32])
                      (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
                      (fun s => (s.1, s.2.1, 0#32, ()))
                      (fun s m' => let (c', s', rg', rc', tl') := s
                        SameRegionsGeom regs0 rg' ∧ s' ≠ 0#64 ∧ live0 s' = none ∧
                        stInit.length + 2 ≤ c'.toNat ∧ 0 < c'.toNat ∧ c'.toNat ≤ 0x01000000 ∧
                        8 * c'.toNat ≤ rc' ∧ 8 * stInit.length + tl'.length = rc' ∧
                        s'.toNat + rc' < 2 ^ 64 ∧ (MultiHeapInv rt rg' (AllocMap.insert live0 s'
                          rc') ⋆ bytes s' (bytes64 (stInit.map Prod.fst) ++ tl') ⋆ Eq mR) m') ?_ ?_
                    · rintro _J6 ⟨cap', stk', regs', rawCap', tail'⟩ m4 ⟨hgeom', hstk0', hlive',
                        hfit2, hcapPos', hcapLe', hrawCap', htot', hfit', hm4⟩
                      dsimp only [Blocks.get]
                      have ht1 : ((top - 1#64) + 1#64).toNat = stInit.length + 1 := by
                        have := bv64_add_nat (a := top - 1#64) (n := 1) (by omega); omega
                      have ht2 : (((top - 1#64) + 1#64) + 1#64).toNat = stInit.length + 2 := by
                        have := bv64_add_nat (a := (top - 1#64) + 1#64) (n := 1) (by omega); omega
                      fsimp [wpS]
                      refine wpCall hGet <| lkCtorGet1_bin_lift hcell
                        (F := MultiHeapInv rt regs' (AllocMap.insert live0 stk' rawCap') ⋆
                          bytes stk' (bytes64 (stInit.map Prod.fst) ++ tail')) (by fperm hm4) <|
                        lkUndefPush1 (top := top - 1#64) (b := b) htopSub.symm (by omega) htot'
                          hfit' hm4 fun m5 hm5' => ?_
                      fsimp [wpS]
                      refine wpCall hGet <| lkCtorGet0_bin_lift hcell
                        (F := MultiHeapInv rt regs' (AllocMap.insert live0 stk' rawCap') ⋆
                          bytes stk' (bytes64 ((stInit ++ [(bp, b)]).map Prod.fst) ++
                            tail'.drop 8)) (by fperm hm5') <|
                        lkUndefPush1 (top := (top - 1#64) + 1#64) (b := a) (by simp [ht1])
                          (by rw [List.length_drop]; omega) (by simp [List.length_drop]; omega)
                          hfit' hm5' fun m6 hm6' => hJ4 ⟨cap', stk', ((top - 1#64) + 1#64) + 1#64,
                            (stInit ++ [(bp, b)]) ++ [(ap, a)], regs', rawCap',
                            (tail'.drop 8).drop 8⟩ m6 (by
                        dsimp only [StepI, UndefSt.Inv, UndefSt.Mem]
                        exact ⟨by simp only [lkListSizeSum_append, lkListSizeSum]; omega,
                          ⟨hgeom', hstk0', hlive', by simp [ht2], by rw [ht2]; omega, hcapPos',
                            hcapLe', hrawCap', by simp [List.length_drop]; omega, hfit',
                            fun e he => by
                              rcases List.mem_append.mp he with h1 | h2
                              · rcases List.mem_append.mp h1 with h11 | h12
                                · exact hstInitMem e h11
                                · simp at h12; subst h12; exact hb
                              · simp at h2; subst h2; exact ha,
                            by rw [lkStackUndefParam_snoc, lkStackUndefParam_snoc, ← hinvS, hundef]
                               cases a.getUndefParam lps0 <;> cases b.getUndefParam lps0 <;> rfl⟩,
                          hm6'⟩)
                    · intro J6 hJ6
                      have hadd2 : ((top - 1#64) + 2#64).toNat = stInit.length + 2 := by
                        have := bv64_add_nat (a := top - 1#64) (n := 2) (by omega); omega
                      have hOom : ∀ m', (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
                          bytes stk (bytes64 (stInit.map Prod.fst) ++
                            (Int.toBytes 8 cur.toInt ++ tail)) ⋆ Eq mR) m' →
                          Je (cap, stk, top - 1#64, 0#64, 1#32, ()) m' := fun m' hm' =>
                        hJe (cap, stk, top - 1#64, 0#64, 1#32, regs, rawCap,
                          bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 cur.toInt ++ tail)) m'
                          ⟨hgeom, hstk0, hlive, hlenBs', hm', Or.inl (by decide)⟩
                      by_cases hneed : cap.toNat < stInit.length + 2
                      · have hgt := bv64_ult_iff.1.mpr (by rw [hadd2]; exact hneed :
                          cap.toNat < ((top - 1#64) + 2#64).toNat)
                        have hnc1 := bv64_shl1_add2 hcapLe
                        have hule1 : ((cap <<< (1 : Nat)) + (2 : BitVec 64)).ule cap = false := by
                          unfold BitVec.ule; rw [hnc1]; simp; omega
                        fsimp [wpS]; refine jnzBT hgt (jnzBF hule1 ?_)
                        by_cases htooBig :
                            0x01000000 < ((cap <<< (1 : Nat)) + (2 : BitVec 64)).toNat
                        · have hbig := bv64_ult_iff.1.mpr (by exact htooBig :
                            (0x01000000#64 : BitVec 64).toNat < _)
                          exact jnzBT hbig (hOom m3 hpopMem)
                        · have hbig := bv64_ult_iff.2.mpr (by exact htooBig :
                            ¬(0x01000000#64 : BitVec 64).toNat < _)
                          refine jnzBF hbig ?_
                          apply wp_call_of_spec; apply hRealloc
                          dsimp only [vals, Arg.val, c0MheapReallocSpec]; rw [ite_eq_right hstk0]
                          refine ⟨regs, AllocMap.insert live0 stk rawCap, Eq mR, rawCap,
                            bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 cur.toInt ++ tail),
                            by simp [AllocMap.insert], hlenBs', hpopMem, ?_⟩
                          have hszNat : (BitVec.ofNat 64
                              (8 * ((cap <<< (1 : Nat)) + (2 : BitVec 64)).toNat)).toNat =
                              8 * (2 * cap.toNat + 2) := by
                            rw [BitVec.toNat_ofNat, hnc1, Nat.mod_eq_of_lt (by omega)]
                          split
                          · rename_i hz; have := congrArg BitVec.toNat hz; rw [hszNat] at this
                            change 8 * (2 * cap.toNat + 2) = 0 at this; omega
                          rintro np m4 (⟨rfl, _, hm4⟩ | ⟨regs', newCap, bs', hgeom', hnp0, _,
                            hnewLe, _, _, _, hfit', hlive', hbsLen', hpre', hm4⟩)
                          · fsimp [wpS]; exact ⟨fun _ => hOom m4 hm4, fun h => absurd rfl h⟩
                          · rw [allocMap_erase_insert hlive] at hlive' hm4
                            rw [hszNat] at hnewLe hpre'
                            have hbsEq : bs' = bytes64 (stInit.map Prod.fst) ++
                                bs'.drop (8 * stInit.length) := by
                              have h1 := bytes_u64_realloc_eq hpre'
                                (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
                              simpa [List.length_map] using h1
                            fsimp [wpS]; exact ⟨fun h => absurd h hnp0, fun _ =>
                              hJ6 ((cap <<< (1 : Nat)) + (2 : BitVec 64), np, regs', newCap,
                                  bs'.drop (8 * stInit.length)) m4
                                ⟨SameRegionsGeom.trans hgeom hgeom', hnp0, hlive',
                                  by rw [hnc1]; omega, by rw [hnc1]; omega, by omega,
                                  by rw [hnc1]; omega, by rw [List.length_drop, hbsLen']; omega,
                                  hfit', by rwa [← hbsEq]⟩⟩
                      · have hgt := bv64_ult_iff.2.mpr (by rw [hadd2]; exact hneed :
                          ¬cap.toNat < ((top - 1#64) + 2#64).toNat)
                        fsimp [wpS]; exact jnzBF hgt (hJ6 (cap, stk, regs, rawCap,
                          Int.toBytes 8 cur.toInt ++ tail) m3
                            ⟨hgeom, hstk0, hlive, by omega, hcapPos, hcapLe, hrawCap, htailLen',
                              hfit, hpopMem⟩)
                  · intro J5 hJ5; rcases hbin with ht2 | ht3
                    · rw [ht2]; fsimp [wpS]; exact ⟨fun _ => hJ5 () m3 rfl, fun h => absurd rfl h⟩
                    · rw [ht3]; fsimp [wpS]; exact ⟨fun h => absurd h (by decide),
                        fun _ => ⟨fun _ => hJ5 () m3 rfl, fun h => absurd rfl h⟩⟩
    · intro Js hJs; have hand0 := (isTaggedScalar_false_iff_and1_eq l0).mp (by
        cases lu0 with | zero => simp [LkLevel.structHasParam] at hhp0 | _ => exact hl0.1)
      fsimp [wpS]; refine ⟨fun _ => wpCall hTag <| lkLevelMemAt_lift hm0 hl0 ?_,
        fun h => absurd hand0 h⟩; cases lu0 with
      | zero | mvar _ => simp [LkLevel.structHasParam] at hhp0
      | succ _ | max _ _ | imax _ _ =>
        fsimp [wpS]; dsimp only [lkLevelTag]
        exact ⟨fun h => absurd h (by decide), fun _ => hJs () m0 rfl⟩
      | param nm =>
        rcases hl0 with ⟨_, hdr, nmp, R, _, _, hcell, hnm⟩
        fsimp [wpS]; refine ⟨fun _ => wpCall hGet <| lkCtorGet0_un_lift hcell hm0 <|
          lkNameListMemLoop_wp (rs := [i64]) (onHit := fun _ => Expr.ret (Arg.imm (t := i64) 0, ()))
            (onMiss := fun _ => Expr.ret (Arg.var (t := i64) nmp, ())) hGet hNEq hm0 hC hnm hlp0
            (fun hT _ => hQ0_same 0#64 (Or.inr (by
              dsimp only [LkLevel.getUndefParam, LkLevel.structHasParam]; rw [hT]; rfl)))
            (fun hF => hQ0_same nmp (Or.inr (by
              dsimp only [LkLevel.getUndefParam, LkLevel.structHasParam]; rw [hF]; exact hnm))),
          fun h => absurd rfl h⟩

/-! ## 4. `lk_level_is_geq_core` (3-Word Growable Stack over `LkBaseWorld`) -/
private def lkGeqMode1 (u v : LkLevel) : Bool :=
  match v with
  | .imax v1 v2 => LkLevel.geqCore u v1 && LkLevel.geqCore u v2
  | _ => (u.getLevelOffset == v.getLevelOffset || v.getLevelOffset == .zero) &&
      decide (u.getOffset ≥ v.getOffset)
private def lkGeqWork0 (u v : LkLevel) : Nat :=
  match u, v with
  | _, .zero => 1 | u, .max v1 v2 => 2 + lkGeqWork0 u v1 + lkGeqWork0 u v2
  | .max u1 u2, .imax v1 v2 => 5 + lkGeqWork0 u1 (.imax v1 v2) + lkGeqWork0 u2 (.imax v1 v2) +
      lkGeqWork0 (.max u1 u2) v1 + lkGeqWork0 (.max u1 u2) v2
  | .max u1 u2, v => 4 + lkGeqWork0 u1 v + lkGeqWork0 u2 v
  | .imax _ u2, v => 1 + lkGeqWork0 u2 v | .succ u', .succ v' => 1 + lkGeqWork0 u' v'
  | u, .imax v1 v2 => 3 + lkGeqWork0 u v1 + lkGeqWork0 u v2 | _, _ => 2
termination_by sizeOf u + sizeOf v
private def lkGeqWork1 (u v : LkLevel) : Nat :=
  match v with | .imax v1 v2 => 2 + lkGeqWork0 u v1 + lkGeqWork0 u v2 | _ => 1
private abbrev LkGeqFrame := BitVec 64 × BitVec 64 × BitVec 64 × LkLevel × LkLevel
private def lkTriWords : List LkGeqFrame → List (BitVec 64)
  | [] => [] | (k, u, v, _, _) :: r => k :: u :: v :: lkTriWords r
private def lkGeqFrameApply (b : Bool) (k : BitVec 64) (u v : LkLevel) : Bool :=
  if k = 0#64 then b && LkLevel.geqCore u v
  else if k = 1#64 then b || LkLevel.geqCore u v else b || lkGeqMode1 u v
private def lkGeqContEval (b : Bool) : List LkGeqFrame → Bool
  | [] => b | (k, _, _, u, v) :: r => lkGeqFrameApply (lkGeqContEval b r) k u v
private def lkGeqFrameWork (f : LkGeqFrame) : Nat :=
  if f.1 = 2#64 then 1 + lkGeqWork1 f.2.2.2.1 f.2.2.2.2 else 1 + lkGeqWork0 f.2.2.2.1 f.2.2.2.2
private def lkGeqStackWork : List LkGeqFrame → Nat
  | [] => 0 | f :: r => lkGeqFrameWork f + lkGeqStackWork r
private def lkGeqStateEval (mode val : BitVec 32) (lu lv : LkLevel) (st : List LkGeqFrame) : Bool :=
  lkGeqContEval (if mode = 0#32 then LkLevel.geqCore lu lv
    else if mode = 1#32 then lkGeqMode1 lu lv else val != 0#32) st
private def lkGeqStateWork (mode : BitVec 32) (lu lv : LkLevel) (st : List LkGeqFrame) : Nat :=
  (if mode = 0#32 then lkGeqWork0 lu lv else if mode = 1#32 then lkGeqWork1 lu lv else 0) +
    lkGeqStackWork st
private theorem lkTriWords_length (st : List LkGeqFrame) :
    (lkTriWords st).length = 3 * st.length := by
  induction st with
  | nil => rfl | cons f _ ih => rcases f with ⟨_,_,_,_,_⟩; simp [lkTriWords, ih]; omega
private theorem lkTriWords_append (s1 s2 : List LkGeqFrame) :
    lkTriWords (s1 ++ s2) = lkTriWords s1 ++ lkTriWords s2 := by
  induction s1 with | nil => rfl | cons f _ ih => rcases f with ⟨_,_,_,_,_⟩; simp [lkTriWords, ih]
private theorem lkGeqContEval_append (b : Bool) (s1 s2 : List LkGeqFrame) :
    lkGeqContEval b (s1 ++ s2) = lkGeqContEval (lkGeqContEval b s2) s1 := by
  induction s1 with
  | nil => rfl | cons f _ ih => rcases f with ⟨_,_,_,_,_⟩; simp [lkGeqContEval, ih]
private theorem lkGeqStackWork_append (s1 s2 : List LkGeqFrame) :
    lkGeqStackWork (s1 ++ s2) = lkGeqStackWork s1 + lkGeqStackWork s2 := by
  induction s1 with
  | nil => simp [lkGeqStackWork] | cons _ _ ih => simp [lkGeqStackWork, ih, Nat.add_assoc]
private theorem lkLevel_getOffset_le_structDepth (u : LkLevel) : u.getOffset ≤ u.structDepth := by
  induction u with
  | succ _ ih => simp only [LkLevel.getOffset, LkLevel.structDepth]; omega
  | _ => simp [LkLevel.getOffset]
private theorem lkGeqWork0_pos (u v : LkLevel) : 0 < lkGeqWork0 u v := by
  unfold lkGeqWork0; cases u <;> cases v <;> simp <;> omega
private theorem lkGeqCore_zero_r (u : LkLevel) : LkLevel.geqCore u .zero = true := by
  unfold LkLevel.geqCore; cases u <;> simp
private theorem lkGeqCore_self (u : LkLevel) : LkLevel.geqCore u u = true := by
  unfold LkLevel.geqCore; simp
private theorem lkLevel_max_depth_lt {a b : LkLevel} (h : (LkLevel.max a b).structDepth < 2 ^ 64) :
    a.structDepth < 2 ^ 64 ∧ b.structDepth < 2 ^ 64 := by
  simp only [LkLevel.structDepth] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt h),
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt h)⟩
private theorem lkLevel_imax_depth_lt {a b : LkLevel}
    (h : (LkLevel.imax a b).structDepth < 2 ^ 64) :
    a.structDepth < 2 ^ 64 ∧ b.structDepth < 2 ^ 64 := by
  simp only [LkLevel.structDepth] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_succ_lt h),
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_succ_lt h)⟩
private theorem lkGeq_step_max_r {u v1 v2 : LkLevel} (hne : (u == .max v1 v2) = false) :
    LkLevel.geqCore u (.max v1 v2) = (LkLevel.geqCore u v1 && LkLevel.geqCore u v2) ∧
    lkGeqWork0 u v1 + (1 + lkGeqWork0 u v2) < lkGeqWork0 u (.max v1 v2) :=
  ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
   by (conv => rhs; unfold lkGeqWork0); cases u <;> omega⟩
private theorem lkGeq_step_max_l {u1 u2 v : LkLevel} (hne : (.max u1 u2 == v) = false)
    (hnz : v ≠ .zero) (hnm : ∀ v1 v2, v ≠ .max v1 v2) :
    LkLevel.geqCore (.max u1 u2) v =
      ((LkLevel.geqCore u1 v || LkLevel.geqCore u2 v) || lkGeqMode1 (.max u1 u2) v) ∧
    lkGeqWork0 u1 v + (1 + lkGeqWork1 (.max u1 u2) v + (1 + lkGeqWork0 u2 v)) <
      lkGeqWork0 (.max u1 u2) v := by
  cases v with | zero => exact absurd rfl hnz | max v1 v2 => exact absurd rfl (hnm v1 v2) | _ =>
    exact ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
      by (conv => rhs; unfold lkGeqWork0); dsimp only [lkGeqWork1]; omega⟩
private theorem lkGeq_step_imax_l {u1 u2 v : LkLevel} (hne : (.imax u1 u2 == v) = false)
    (hnz : v ≠ .zero) (hnm : ∀ v1 v2, v ≠ .max v1 v2) :
    LkLevel.geqCore (.imax u1 u2) v = LkLevel.geqCore u2 v ∧
    lkGeqWork0 u2 v < lkGeqWork0 (.imax u1 u2) v := by
  cases v with | zero => exact absurd rfl hnz | max v1 v2 => exact absurd rfl (hnm v1 v2) | _ =>
    exact ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
      by (conv => rhs; unfold lkGeqWork0); omega⟩
private theorem lkGeq_step_succ_succ {u' v' : LkLevel}
    (hne : (LkLevel.succ u' == LkLevel.succ v') = false) :
    LkLevel.geqCore (.succ u') (.succ v') = LkLevel.geqCore u' v' ∧
    lkGeqWork0 u' v' < lkGeqWork0 (.succ u') (.succ v') :=
  ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
   by (conv => rhs; unfold lkGeqWork0); omega⟩
private theorem lkGeq_step_fallback {u v : LkLevel} (hne : (u == v) = false)
    (hnz : v ≠ .zero) (hnmv : ∀ v1 v2, v ≠ .max v1 v2) (hnmu : ∀ u1 u2, u ≠ .max u1 u2)
    (hniu : ∀ u1 u2, u ≠ .imax u1 u2) (hns : ∀ u' v', u = .succ u' → v ≠ .succ v') :
    LkLevel.geqCore u v = lkGeqMode1 u v ∧ lkGeqWork1 u v < lkGeqWork0 u v := by
  cases u with
  | max a b => exact absurd rfl (hnmu a b) | imax a b => exact absurd rfl (hniu a b)
  | succ u' =>
    cases v with
    | zero => exact absurd rfl hnz | max a b => exact absurd rfl (hnmv a b)
    | succ v' => exact absurd rfl (hns u' v' rfl)
    | _ =>
      exact ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
        by (conv => rhs; unfold lkGeqWork0); dsimp only [lkGeqWork1]; omega⟩
  | _ =>
    cases v with | zero => exact absurd rfl hnz | max a b => exact absurd rfl (hnmv a b) | _ =>
      exact ⟨by (conv => lhs; unfold LkLevel.geqCore); rw [hne]; rfl,
        by (conv => rhs; unfold lkGeqWork0); dsimp only [lkGeqWork1]; omega⟩
private theorem lkTriAddr (stk k : BitVec 64) (hk : k.toNat < 2 ^ 59) :
    stk + (k * (3 : BitVec 64)) * (8 : BitVec 64) = stk + BitVec.ofNat 64 (24 * k.toNat) ∧
    stk + (k * (3 : BitVec 64) + 1#64) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (24 * k.toNat + 8) ∧
    stk + (k * (3 : BitVec 64) + 2#64) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (24 * k.toNat + 16) := by
  have h3 : (k * (3 : BitVec 64)).toNat = 3 * k.toNat := by
    rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  have h31 := bv64_add_nat (a := k * (3 : BitVec 64)) (n := 1) (by rw [h3]; omega); rw [h3] at h31
  have h32 := bv64_add_nat (a := k * (3 : BitVec 64)) (n := 2) (by rw [h3]; omega); rw [h3] at h32
  exact ⟨by rw [bv64_mul8_eq _ (by rw [h3]; omega), h3]; congr 1; congr 1; omega,
    by rw [bv64_mul8_eq _ (by rw [h31]; omega), h31]; congr 1; congr 1; omega,
    by rw [bv64_mul8_eq _ (by rw [h32]; omega), h32]; congr 1; congr 1; omega⟩
private theorem lkTriSlotEq (stk k pu pv : BitVec 64) (lu lv : LkLevel)
    (st : List LkGeqFrame) (tl : List UInt8) (hfit : 24 * (st.length + 1) + tl.length ≤ 2 ^ 64) :
    bytes stk (bytes64 (lkTriWords (st ++ [(k, pu, pv, lu, lv)])) ++ tl) =
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) k ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) pu ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) pv ⋆
       (bytes stk (bytes64 (lkTriWords st)) ⋆
        bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) tl)) := by
  have hw := lkTriWords_length st
  have h1 : bytes64 (lkTriWords (st ++ [(k, pu, pv, lu, lv)])) ++ tl =
      bytes64 (lkTriWords st) ++ (Int.toBytes 8 k.toInt ++ (Int.toBytes 8 pu.toInt ++
        (Int.toBytes 8 pv.toInt ++ tl))) := by
    rw [lkTriWords_append]; simp [lkTriWords, bytes64, List.append_assoc]
  rw [h1, bytes_append_split stk _ _ (24 * st.length) (by rw [bytes64_length, hw]; omega)
      (by simp [bytes64_length, hw, Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length]; omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 24 * st.length + 8 + 8 = 24 * st.length + 16 by omega,
    show 24 * st.length + 16 + 8 = 24 * (st.length + 1) by omega]
  change (bytes stk _ ⋆ (cell64 _ k ⋆ (cell64 _ pu ⋆ (cell64 _ pv ⋆ bytes _ tl)))) = _; sep_perm
private theorem bytes_pop8 {a : BitVec 64} {tl : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (h8 : 8 ≤ tl.length) (hfit : tl.length ≤ 2 ^ 64) (hm : (bytes a tl ⋆ F) m) :
    ∃ v, (bytes (a + BitVec.ofNat 64 8) (tl.drop 8) ⋆ (cell64 a v ⋆ F)) m := by
  rw [bytes_prefix a tl 8 h8 hfit, sep_assoc] at hm
  obtain ⟨v, h⟩ := sep_ex_l.mp (sep_mono (fun _ => bytes8_to_cell64 (by simp; omega)) hm)
  change (cell64 a v ⋆ _) m at h; exact ⟨v, (by fperm h)⟩
private theorem lkTriPushPrep {stk : BitVec 64} {st : List LkGeqFrame} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (htail24 : 24 ≤ tail.length) (hfit : 24 * st.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ F) m) :
    ∃ v0 v1 v2 : BitVec 64,
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) v0 ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
        (bytes stk (bytes64 (lkTriWords st)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ F)) m := by
  have hw := lkTriWords_length st
  rw [bytes_append_split stk _ _ (24 * st.length) (by rw [bytes64_length, hw]; omega)
      (by rw [List.length_append, bytes64_length, hw]; omega)] at hm
  obtain ⟨v0, h1⟩ := bytes_pop8 (by omega) (by omega)
    (by fperm hm : (bytes (stk + BitVec.ofNat 64 (24 * st.length)) tail ⋆
      (bytes stk (bytes64 (lkTriWords st)) ⋆ F)) m)
  obtain ⟨v1, h2⟩ := bytes_pop8 (by simp; omega) (by simp; omega) h1
  obtain ⟨v2, h3⟩ := bytes_pop8 (by simp; omega) (by simp; omega) h2; refine ⟨v0, v1, v2, ?_⟩
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 24 * st.length + 8 + 8 = 24 * st.length + 16 by omega,
    show 24 * st.length + 16 + 8 = 24 * (st.length + 1) by omega] at h3; fperm h3
private theorem lkTriPushFinish {stk k pu pv : BitVec 64} {lu lv : LkLevel}
    {st : List LkGeqFrame} {tl : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : 24 * (st.length + 1) + tl.length ≤ 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) k ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) pu ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) pv ⋆
      (bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) tl ⋆ F)) m) :
    (bytes stk (bytes64 (lkTriWords (st ++ [(k, pu, pv, lu, lv)])) ++ tl) ⋆ F) m := by
  rw [lkTriSlotEq stk k pu pv lu lv st tl hfit]; fperm hm
private theorem lkTriPushFinish_w {stk k pu pv : BitVec 64} {lu lv : LkLevel}
    {st : List LkGeqFrame} {tl : List UInt8} {Wp F : Mem 64 → Prop} {m : Mem 64}
    (hfit : 24 * (st.length + 1) + tl.length ≤ 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) k ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) pu ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) pv ⋆
      (bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) tl ⋆ (Wp ⋆ F))) m) :
    (Wp ⋆ (bytes stk (bytes64 (lkTriWords (st ++ [(k, pu, pv, lu, lv)])) ++ tl) ⋆ F)) m := by
  have h := lkTriPushFinish (lu := lu) (lv := lv) hfit hm; fperm h
private theorem lkGeq_not_max {u : LkLevel} (h : u = .zero ∨ lkLevelTag u ≠ 2#32) :
    ∀ a b, u ≠ .max a b := fun _ _ e => by subst e; rcases h with h1 | h2; cases h1; exact h2 rfl
private theorem lkGeq_not_imax {u : LkLevel} (h : u = .zero ∨ lkLevelTag u ≠ 3#32) :
    ∀ a b, u ≠ .imax a b := fun _ _ e => by subst e; rcases h with h1 | h2; cases h1; exact h2 rfl
private theorem lkTriPopPrep {stk top : BitVec 64} {st : List LkGeqFrame} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (htopZ : top ≠ 0#64) (hlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 59)
    (hfit : 24 * st.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ F) m) :
    ∃ (stInit : List LkGeqFrame) (k pu pv : BitVec 64) (lu lv : LkLevel),
      st = stInit ++ [(k, pu, pv, lu, lv)] ∧ (top - 1#64).toNat = stInit.length ∧
      24 * stInit.length + (Int.toBytes 8 k.toInt ++ Int.toBytes 8 pu.toInt ++
        Int.toBytes 8 pv.toInt ++ tail).length = 24 * st.length + tail.length ∧
      (cell64 (stk + BitVec.ofNat 64 (24 * stInit.length)) k ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 8)) pu ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 16)) pv ⋆
        (bytes stk (bytes64 (lkTriWords stInit)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (stInit.length + 1))) tail ⋆ F)) m ∧
      (bytes stk (bytes64 (lkTriWords stInit) ++ (Int.toBytes 8 k.toInt ++
        Int.toBytes 8 pu.toInt ++ Int.toBytes 8 pv.toInt ++ tail)) ⋆ F) m := by
  have hpos : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
  obtain ⟨stInit, ⟨k, pu, pv, lu, lv⟩, rfl⟩ :=
    list_exists_snoc (xs := st) (fun h => by simp [h] at hlen; omega)
  have hsub : (top - 1#64).toNat = stInit.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; simp at hlen; omega
  have hcells := hm
  rw [lkTriSlotEq stk k pu pv lu lv stInit tail (by simp at hfit; omega)] at hcells
  refine ⟨stInit, k, pu, pv, lu, lv, rfl, hsub, by simp [Int.toBytes_length]; omega,
    by fperm hcells, ?_⟩
  rw [lkTriWords_append] at hm; simpa [lkTriWords, bytes64, List.append_assoc] using hm
private theorem lkTriStore0 {a0 a1 a2 v0 v1 v2 a : BitVec 64} (w : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m) (ha : a = a0) :
    storeOk m i64 a ∧ (cell64 a0 w ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (R := cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) w (by fperm hm)
  exact ⟨h1, by fperm h2⟩
private theorem lkTriStore1 {a0 a1 a2 v0 v1 v2 a : BitVec 64} (w : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m) (ha : a = a1) :
    storeOk m i64 a ∧ (cell64 a0 v0 ⋆ cell64 a1 w ⋆ cell64 a2 v2 ⋆ R) (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (R := cell64 a0 v0 ⋆ cell64 a2 v2 ⋆ R) w (by fperm hm)
  exact ⟨h1, by fperm h2⟩
private theorem lkTriStore2 {a0 a1 a2 v0 v1 v2 a : BitVec 64} (w : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m) (ha : a = a2) :
    storeOk m i64 a ∧ (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 w ⋆ R) (storeMem m i64 a w) := by
  rw [ha]; obtain ⟨h1, h2⟩ := store_cell64 (R := cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ R) w (by fperm hm)
  exact ⟨h1, by fperm h2⟩
private theorem lkTriLoad0 {a0 a1 a2 v0 v1 v2 a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {P : BitVec 64 → Prop} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m)
    (ha : a = a0) (hk : P v0) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) _ (by fperm hm) ha hk
private theorem lkTriLoad1 {a0 a1 a2 v0 v1 v2 a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {P : BitVec 64 → Prop} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m)
    (ha : a = a1) (hk : P v1) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a0 v0 ⋆ cell64 a2 v2 ⋆ R) _ (by fperm hm) ha hk
private theorem lkTriLoad2 {a0 a1 a2 v0 v1 v2 a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {P : BitVec 64 → Prop} (hm : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m)
    (ha : a = a2) (hk : P v2) : ∃ v, loadVal m i64 a = some v ∧ P v :=
  load_cell64_step (R := cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ R) _ (by fperm hm) ha hk
private theorem lkTriCells_to_W {P0 P1 P2 B1 B2 Wp F : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ (B1 ⋆ B2 ⋆ (Wp ⋆ F))) m) :
    (Wp ⋆ (P0 ⋆ P1 ⋆ P2 ⋆ B1 ⋆ B2 ⋆ F)) m := by fperm hm

@[expose] def lkLevelIsGeqCoreSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, pool, u, v, ()) m Q _ => ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W)
    (s : σ) (ext : AllocMap) (lu lv : LkLevel) (F : Mem 64 → Prop), lu.structDepth < 2 ^ 64 ∧
    lv.structDepth < 2 ^ 64 ∧ (u = v → lu = lv) ∧ (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧
    W.RealL s lv v ∧ ∀ (res : BitVec 32) (m' : Mem 64), (W.Inv s ext ⋆ F) m' →
      (res = (if LkLevel.geqCore lu lv then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m'
private structure LkGeqSt where
  cap : BitVec 64
  stk : BitVec 64
  top : BitVec 64
  cu : BitVec 64
  cv : BitVec 64
  mode : BitVec 32
  val : BitVec 32
  lu : LkLevel
  lv : LkLevel
  frames : List LkGeqFrame
  rawCap : Nat
  tail : List UInt8
private abbrev LkGeqSt.args (st : LkGeqSt) : Tup Val [i64, i64, i64, i64, i64, i32, i32] :=
  (st.cap, st.stk, st.top, st.cu, st.cv, st.mode, st.val, ())
private abbrev LkGeqSt.work (st : LkGeqSt) : Nat := lkGeqStateWork st.mode st.lu st.lv st.frames
private abbrev LkGeqSt.Mem {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (s0 : σ) (ext : AllocMap) (F : Mem 64 → Prop) (st : LkGeqSt) : Mem 64 → Prop :=
  W.Inv s0 (AllocMap.insert ext st.stk st.rawCap) ⋆
    (bytes st.stk (bytes64 (lkTriWords st.frames) ++ st.tail) ⋆ F)
private abbrev LkGeqSt.Inv {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (s0 : σ) (ext : AllocMap) (lu0 lv0 : LkLevel) (st : LkGeqSt) : Prop :=
  st.stk ≠ 0#64 ∧ ext st.stk = none ∧ st.frames.length = st.top.toNat ∧
  st.top.toNat ≤ st.cap.toNat ∧ 0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  24 * st.cap.toNat ≤ st.rawCap ∧ st.rawCap < 2 ^ 64 ∧
  24 * st.frames.length + st.tail.length = st.rawCap ∧
  W.RealL s0 st.lu st.cu ∧ W.RealL s0 st.lv st.cv ∧
  st.lu.structDepth < 2 ^ 64 ∧ st.lv.structDepth < 2 ^ 64 ∧
  (∀ f ∈ st.frames, W.RealL s0 f.2.2.2.1 f.2.1 ∧ W.RealL s0 f.2.2.2.2 f.2.2.1 ∧
    f.2.2.2.1.structDepth < 2 ^ 64 ∧ f.2.2.2.2.structDepth < 2 ^ 64 ∧
    (f.1 = 0#64 ∨ f.1 = 1#64 ∨ f.1 = 2#64)) ∧
  (st.mode = 0#32 ∨ st.mode = 1#32 ∨ st.mode = 2#32) ∧
  (st.mode = 2#32 → st.val = 0#32 ∨ st.val = 1#32) ∧
  lkGeqStateEval st.mode st.val st.lu st.lv st.frames = LkLevel.geqCore lu0 lv0
private abbrev LkGeqGrowInv {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (s0 : σ) (ext : AllocMap) (F : Mem 64 → Prop) (st : LkGeqSt) (need : Nat)
    (s : BitVec 64 × BitVec 64 × Nat × List UInt8) (m' : Mem 64) : Prop :=
  let (c', s', rc', tl') := s
  s' ≠ 0#64 ∧ ext s' = none ∧ st.top.toNat + need ≤ c'.toNat ∧ 0 < c'.toNat ∧
  c'.toNat ≤ 0x01000000 ∧ 24 * c'.toNat ≤ rc' ∧ rc' < 2 ^ 64 ∧
  24 * st.frames.length + tl'.length = rc' ∧
  (W.Inv s0 (AllocMap.insert ext s' rc') ⋆
    (bytes s' (bytes64 (lkTriWords st.frames) ++ tl') ⋆ F)) m'
private theorem lkGeqSt_upd {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s0 : σ} {ext : AllocMap} {lu0 lv0 : LkLevel} {st : LkGeqSt} (hI : st.Inv W s0 ext lu0 lv0)
    {cu' cv' : BitVec 64} {mode' val' : BitVec 32} {lu' lv' : LkLevel}
    (hcu : W.RealL s0 lu' cu') (hcv : W.RealL s0 lv' cv')
    (hdu : lu'.structDepth < 2 ^ 64) (hdv : lv'.structDepth < 2 ^ 64)
    (hm : mode' = 0#32 ∨ mode' = 1#32 ∨ mode' = 2#32)
    (hv : mode' = 2#32 → val' = 0#32 ∨ val' = 1#32)
    (hev : lkGeqStateEval mode' val' lu' lv' st.frames = LkLevel.geqCore lu0 lv0) :
    ({ st with cu := cu', cv := cv', mode := mode', val := val', lu := lu', lv := lv' } :
      LkGeqSt).Inv W s0 ext lu0 lv0 := by
  rcases hI with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, h14, _, _, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hcu, hcv, hdu, hdv, h14, hm, hv, hev⟩
private abbrev eTriRealloc (rt cap ncap stk : BitVec 64) (Jg : Cont [i64, i64]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var stk, ())
      fun _ => Expr.ret (Arg.imm (t := i32) 2, ())) Blocks.nil) fun Jo =>
  eCmp64 CmpOp.ule (Arg.var ncap) (Arg.var cap) fun c1 =>
  Expr.jnz (Arg.var c1) (Expr.jump Jo.1 ())
    (eCmp64 CmpOp.ugt (Arg.var ncap) (Arg.imm 16777216) fun c2 =>
    Expr.jnz (Arg.var c2) (Expr.jump Jo.1 ())
      (eBin64 (OpCode.mul i64) (Arg.var ncap) (Arg.imm 24) fun sz =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
        (Arg.var rt, Arg.var stk, Arg.var sz, ()) fun np =>
      eCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun c3 =>
      Expr.jnz (Arg.var c3)
        (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var stk, ())
          fun _ => Expr.ret (Arg.imm (t := i32) 2, ()))
        (Expr.jump Jg (Arg.var ncap, Arg.var np.1, ()))))
private theorem lkTriReallocBody_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool ncap : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap}
    {lu0 lv0 : LkLevel} {st : LkGeqSt} {F : Mem 64 → Prop} {m : Mem 64} {Jg : Cont [i64, i64]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hI : st.Inv W s ext lu0 lv0)
    (hncapGt : st.cap.toNat < ncap.toNat) (hncapLt : ncap.toNat ≤ 0x02000002)
    (hm : st.Mem W s ext F m) (hOom : ∀ m', (W.Inv s ext ⋆ F) m' → Q (2#32, ()) m')
    (hOk : ∀ np newCap tail' m', np ≠ 0#64 → ext np = none → ncap.toNat ≤ 0x01000000 →
      24 * ncap.toNat ≤ newCap → newCap < 2 ^ 64 → 24 * st.frames.length + tail'.length = newCap →
      (W.Inv s (AllocMap.insert ext np newCap) ⋆
        (bytes np (bytes64 (lkTriWords st.frames) ++ tail') ⋆ F)) m' → Jg (ncap, np, ()) m') :
    wp Γ Q X (eTriRealloc rt st.cap ncap st.stk Jg) m := by
  rcases hI with ⟨hstk0, hnone, hflen, htopLe, hcapPos, hcapLe, hrawCap, _, htot, _⟩
  have hlenBs : (bytes64 (lkTriWords st.frames) ++ st.tail).length = st.rawCap := by
    rw [List.length_append, bytes64_length, lkTriWords_length]; omega
  refine wp_join_state0 (α := Unit) (fun _ m' => m = m') (fun _ _ _ heq => by
    subst heq; exact wpCall hFree (lkBaseFreeBytes_r hstk0 hnone hlenBs hm hOom)) (fun _ hJo => ?_)
  have huleF : ncap.ule st.cap = false := by unfold BitVec.ule; rw [decide_eq_false_iff_not]; omega
  fsimp [wpS]; refine jnzBF huleF ?_
  by_cases htooBig : 0x01000000 < ncap.toNat
  · have hbig := bv64_ult_iff.1.mpr (by exact htooBig : (0x01000000#64 : BitVec 64).toNat < _)
    exact jnzBT hbig (hJo () m rfl)
  · have hbig := bv64_ult_iff.2.mpr (by exact htooBig : ¬(0x01000000#64 : BitVec 64).toNat < _)
    have hnsz : (ncap * (24 : BitVec 64)).toNat = 24 * ncap.toNat := by
      rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)]
    have hnszNe : ncap * (24 : BitVec 64) ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [hnsz] at this; change 24 * ncap.toNat = 0 at this; omega
    refine jnzBF hbig ?_
    apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
    dsimp only [LkGeqSt.Mem] at hm
    refine W.realloc_ok (s := s) (ext := AllocMap.insert ext st.stk st.rawCap) (F := F)
      (by simp [AllocMap.insert]) hlenBs hnszNe (by fperm hm) fun np m' hres => ?_
    rcases hres with ⟨rfl, hm'⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, _, hnone', hbsLen', hpre',
      hm'⟩
    · fsimp [wpS]; exact ⟨fun _ => wpCall hFree (lkBaseFreeBytes hstk0 hnone hlenBs hm' hOom),
        fun h => absurd rfl h⟩
    · rw [allocMap_erase_insert hnone] at hnone' hm'
      have hbsEq : bs' = bytes64 (lkTriWords st.frames) ++ bs'.drop (24 * st.frames.length) := by
        have hw : 8 * (lkTriWords st.frames).length = 24 * st.frames.length := by
          rw [lkTriWords_length]; omega
        rw [← hw]; exact bytes_u64_realloc_eq hpre' (by omega) (by rw [hnsz]; omega)
      rw [hbsEq] at hm'; fsimp [wpS]; exact ⟨fun h => absurd h hnp0, fun _ =>
        hOk np newCap (bs'.drop (24 * st.frames.length)) m' hnp0 hnone' (by omega)
          (by rw [← hnsz]; exact hnewLe) hnewLt (by rw [List.length_drop, hbsLen']; omega)
          (by fperm hm')⟩
private theorem lkGeqTagCheck_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool p : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ} {ops : LkLevelWorldOps W}
    {s : σ} {ext : AllocMap} {u : LkLevel} {F : Mem 64 → Prop} {m : Mem 64} {tag : BitVec 32}
    {onHit onMiss : Expr Val Cont [i32]} (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hu : W.RealL s u p) (hm : (W.Inv s ext ⋆ F) m)
    (hHit : u ≠ .zero → lkLevelTag u = tag → wp Γ Q X onHit m)
    (hMiss : (u = .zero ∨ lkLevelTag u ≠ tag) → wp Γ Q X onMiss m) :
    wp Γ Q X (eBin64 (OpCode.and i64) (Arg.var p) (Arg.imm 1) fun a =>
      eCmp64 CmpOp.eq (Arg.var a) (Arg.imm 0) fun c =>
      Expr.jnz (Arg.var c) (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ())
        fun t => eCmp32 CmpOp.eq (Arg.var t.1) (Arg.imm tag) fun c2 =>
        Expr.jnz (Arg.var c2) onHit onMiss) onMiss) m := by
  by_cases hz : u = .zero
  · have h1 := (isTaggedScalar_iff_and1_ne p).mp ((ops.level_zero_iff hu).2.mpr hz)
    fsimp [wpS]; exact ⟨fun h => absurd h h1, fun _ => hMiss (Or.inl hz)⟩
  · have h0 := (isTaggedScalar_false_iff_and1_eq p).mp
      (Bool.eq_false_iff.mpr fun h => hz ((ops.level_zero_iff hu).2.mp h))
    fsimp [wpS]; refine ⟨fun _ => wpCall hTag <| ops.level_tag_ok hu hm ?_, fun h => absurd h0 h⟩
    by_cases ht : lkLevelTag u = tag
    · fsimp [wpS]; exact ⟨fun _ => hHit hz ht, fun h => absurd ht h⟩
    · fsimp [wpS]; exact ⟨fun h => absurd h ht, fun _ => hMiss (Or.inr ht)⟩
private theorem lkGeqGrowPush1_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ} {s0 : σ} {ext : AllocMap}
    {lu0 lv0 v1 v2 : LkLevel} {st : LkGeqSt} {F : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetRhs : ∀ {stk' rawCap' F' m' Q' X'}, (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F') m' →
      (∀ vp2, W.RealL s0 v2 vp2 → Q' (vp2, ()) m') → lkCtorGetSpec (st.cv, 1#32, ()) m' Q' X')
    (hGetLhs : ∀ {stk' rawCap' F' m' Q' X'}, (W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F') m' →
      (∀ vp1, W.RealL s0 v1 vp1 → Q' (vp1, ()) m') → lkCtorGetSpec (st.cv, 0#32, ()) m' Q' X')
    (hI : st.Inv W s0 ext lu0 lv0) (hdv1 : v1.structDepth < 2 ^ 64) (hdv2 : v2.structDepth < 2 ^ 64)
    (hwk : lkGeqWork0 st.lu v1 + (1 + lkGeqWork0 st.lu v2) <
      (if st.mode = 0#32 then lkGeqWork0 st.lu st.lv
       else if st.mode = 1#32 then lkGeqWork1 st.lu st.lv else 0))
    (hev : lkGeqContEval (LkLevel.geqCore st.lu v1 && LkLevel.geqCore st.lu v2) st.frames =
      LkLevel.geqCore lu0 lv0)
    (hm : st.Mem W s0 ext F m) (hOom : ∀ m', (W.Inv s0 ext ⋆ F) m' → Q (2#32, ()) m')
    (hCont : ∀ cap' stk' vp1 vp2 rawCap' (tail' : List UInt8) m',
      let st' : LkGeqSt := ⟨cap', stk', st.top + 1#64, st.cu, vp1, 0#32, st.val, st.lu, v1,
        st.frames ++ [(0#64, st.cu, vp2, st.lu, v2)], rawCap', tail'.drop 24⟩
      st'.work < st.work → st'.Inv W s0 ext lu0 lv0 → st'.Mem W s0 ext F m' →
      wp Γ Q X (cont cap' stk' (st.top + 1#64) vp1) m') :
    wp Γ Q X (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
      eBin64 (OpCode.mul i64) (Arg.var st.top) (Arg.imm 3) fun pb =>
      eIdx8 p.2.1 pb fun p0 => Expr.store (t := i64) (Arg.imm 0) (Arg.var p0)
      (eIdx8Off p.2.1 pb 1 fun p1 => Expr.store (t := i64) (Arg.var st.cu) (Arg.var p1)
      (eIdx8Off p.2.1 pb 2 fun p2 =>
        Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var st.cv, Arg.imm 1, ())
          fun r1 => Expr.store (t := i64) (Arg.var r1.1) (Arg.var p2)
      (eBin64 (OpCode.add i64) (Arg.var st.top) (Arg.imm 1) fun t1 =>
        Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var st.cv, Arg.imm 0, ())
          fun r2 => cont p.1 p.2.1 t1 r2.1)))) Blocks.nil) fun Jg =>
      eCmp64 CmpOp.eq (Arg.var st.top) (Arg.var st.cap) fun c =>
      Expr.jnz (Arg.var c) (eBin64 (OpCode.shl i64) (Arg.var st.cap) (Arg.imm 1) fun nc =>
        eTriRealloc rt st.cap nc st.stk Jg.1)
        (Expr.jump Jg.1 (Arg.var st.cap, Arg.var st.stk, ()))) m := by
  have hI0 := hI; rcases hI with ⟨hstk0, hnone, hflen, htopLe, hcapPos, hcapLe, hrawCap, hrawLt,
    htot, hcu, _, hdu, _, hfrMem, _, _, _⟩
  refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
    (fun s => (s.1, s.2.1, ())) (LkGeqGrowInv W s0 ext F st 1) ?_ ?_
  · rintro _Jg ⟨cap', stk', rawCap', tail'⟩ m4
      ⟨hstk0', hnone', htopLt', hcapPos', hcapLe', hrawCap', hrawLt', htot', hm4⟩
    dsimp only [Blocks.get]; obtain ⟨ha0, ha1, ha2⟩ := lkTriAddr stk' st.top (by omega)
    obtain ⟨_, _, _, hsp0⟩ := lkTriPushPrep (stk := stk') (st := st.frames) (tail := tail')
      (F := W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F) (by omega) (by omega) (by fperm hm4)
    obtain ⟨hok0, hm5⟩ := lkTriStore0 (a := stk' + st.top * 3 * 8) 0#64 hsp0 (by rw [ha0, hflen])
    obtain ⟨hok1, hm6⟩ := lkTriStore1 (a := stk' + (st.top * 3 + 1#64) * 8) st.cu hm5
      (by rw [ha1, hflen])
    fsimp [wpS]; refine ⟨hok0, hok1, wpCall hGet <| hGetRhs (lkTriCells_to_W hm6)
      fun vp2 hvp2 => ?_⟩
    obtain ⟨hok2, hm7⟩ := lkTriStore2 (a := stk' + (st.top * 3 + 2#64) * 8) vp2 hm6
      (by rw [ha2, hflen])
    have hm7_w := lkTriPushFinish_w (lu := st.lu) (lv := v2) (by simp; omega) hm7
    fsimp [wpS]; refine ⟨hok2, wpCall hGet <| hGetLhs hm7_w fun vp1 hvp1 => ?_⟩
    have ht1 := bv64_add_nat (a := st.top) (n := 1) (by omega)
    refine hCont cap' stk' vp1 vp2 rawCap' tail' _
      (by dsimp only [LkGeqSt.work, lkGeqStateWork]
          simp only [lkGeqStackWork_append, lkGeqStackWork, lkGeqFrameWork, ite_true,
            show (0#64 : BitVec 64) ≠ 2#64 by decide, ite_false]; omega)
      (by dsimp only [LkGeqSt.Inv]
          exact ⟨hstk0', hnone', by simp [hflen, ht1], by rw [ht1]; omega, hcapPos', hcapLe',
            hrawCap', hrawLt', by simp [List.length_drop]; omega, hcu, hvp1, hdu, hdv1,
            fun f hf => by
              rcases List.mem_append.mp hf with h1 | h2
              · exact hfrMem f h1
              · simp at h2; subst h2; exact ⟨hcu, hvp2, hdu, hdv2, Or.inl rfl⟩,
            Or.inl rfl, fun h => absurd h (by decide),
            by dsimp only [lkGeqStateEval]; rw [lkGeqContEval_append]
               simpa [lkGeqContEval, lkGeqFrameApply] using hev⟩) hm7_w
  · intro Jg hJg; by_cases hfull : st.top = st.cap
    · have hncap : (st.cap <<< (1 : Nat)).toNat = 2 * st.cap.toNat := by
        simpa [BitVec.shiftLeft_eq'] using (lkStackReallocArith hcapPos (by omega)).1
      fsimp [wpS]; refine ⟨fun _ => ?_, fun h => absurd hfull h⟩
      exact lkTriReallocBody_wp hFree hRealloc hI0 (by rw [hncap]; omega) (by rw [hncap]; omega)
        hm hOom fun np newCap tail' m' hnp0 hnpNone hle' h24' hlt' htot' hm' =>
        hJg (st.cap <<< (1 : Nat), np, newCap, tail') m' ⟨hnp0, hnpNone,
          by rw [hncap, hfull]; omega, by rw [hncap]; omega, hle', h24', hlt', htot', hm'⟩
    · have htopLt : st.top.toNat + 1 ≤ st.cap.toNat :=
        Nat.lt_of_le_of_ne htopLe fun h => hfull (BitVec.eq_of_toNat_eq h)
      fsimp [wpS]; exact ⟨fun h => absurd h hfull, fun _ =>
        hJg (st.cap, st.stk, st.rawCap, st.tail) m
          ⟨hstk0, hnone, htopLt, hcapPos, hcapLe, hrawCap, hrawLt, htot, hm⟩⟩
private abbrev eGeqPopBranch (stk base cu cv : BitVec 64) (mode val : BitVec 32)
    (cmp : CmpOp) (nextMode : BitVec 32) (Jp : Cont [i64, i64, i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Jp (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun J =>
  eCmp32 cmp (Arg.var val) (Arg.imm 0) fun c =>
  Expr.jnz (Arg.var c)
    (eIdx8Off stk base 1 fun p1 => Expr.load i64 (Arg.var p1) fun u =>
     eIdx8Off stk base 2 fun p2 => Expr.load i64 (Arg.var p2) fun v =>
     Expr.jump J.1 (Arg.var u, Arg.var v, Arg.imm nextMode, ()))
    (Expr.jump J.1 (Arg.var cu, Arg.var cv, Arg.var mode, ()))
private theorem lkGeqPopBranch_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {stk base cu cv a0 a1 a2 v0 v1 v2 : BitVec 64} {mode val nextMode : BitVec 32} {cmp : CmpOp}
    {R : Mem 64 → Prop} {m : Mem 64} {Jp : Cont [i64, i64, i32]}
    (hcells : (cell64 a0 v0 ⋆ cell64 a1 v1 ⋆ cell64 a2 v2 ⋆ R) m)
    (ha1 : stk + (base + 1#64) * 8 = a1) (ha2 : stk + (base + 2#64) * 8 = a2)
    (hcmp : cmp = CmpOp.ne ∨ cmp = CmpOp.eq)
    (hT : (if cmp == CmpOp.ne then val ≠ 0#32 else val = 0#32) → Jp (v1, v2, nextMode, ()) m)
    (hF : ¬(if cmp == CmpOp.ne then val ≠ 0#32 else val = 0#32) → Jp (cu, cv, mode, ()) m) :
    wp Γ Q X (eGeqPopBranch stk base cu cv mode val cmp nextMode Jp) m := by
  refine wp_join_state (ts := [i64, i64, i32]) (α := BitVec 64 × BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2, ())) (fun s m' => m = m' ∧ Jp (s.1, s.2.1, s.2.2, ()) m')
    (fun _ _ _ ⟨rfl, h⟩ => h) (fun J hJ => ?_)
  rcases hcmp with rfl | rfl <;> by_cases hv : val = 0#32
  · subst hv; fsimp [wpS]
    exact ⟨fun h => absurd rfl h, fun _ => hJ (cu, cv, mode) m ⟨rfl, hF (by simp)⟩⟩
  · fsimp [wpS]; exact ⟨fun _ => lkTriLoad1 hcells ha1 (lkTriLoad2 hcells ha2
      (hJ (v1, v2, nextMode) m ⟨rfl, hT (by simp [hv])⟩)), fun h => absurd h hv⟩
  · subst hv; fsimp [wpS]; exact ⟨fun _ => lkTriLoad1 hcells ha1 (lkTriLoad2 hcells ha2
      (hJ (v1, v2, nextMode) m ⟨rfl, hT (by simp)⟩)), fun h => absurd rfl h⟩
  · fsimp [wpS]; exact ⟨fun h => absurd h hv, fun _ => hJ (cu, cv, mode) m ⟨rfl, hF (by simp [hv])⟩⟩
private theorem lkGeqMode2Pop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ} {s0 : σ} {ext : AllocMap}
    {lu0 lv0 : LkLevel} {st : LkGeqSt} {F : Mem 64 → Prop} {m2 : Mem 64}
    {Jm2 : Cont [i64, i64, i64, i64, i64, i32, i32]}
    (hI : st.Inv W s0 ext lu0 lv0) (hmode : st.mode = 2#32) (htopZ : st.top ≠ 0#64)
    (hm2 : st.Mem W s0 ext F m2)
    (hJm2 : ∀ st' : LkGeqSt, st'.work < st.work → st'.Inv W s0 ext lu0 lv0 →
      st'.Mem W s0 ext F m2 → Jm2 st'.args m2) :
    wp Γ Q X (eBin64 (OpCode.sub i64) (Arg.var st.top) (Arg.imm 1) fun t' =>
      eBin64 (OpCode.mul i64) (Arg.var t') (Arg.imm 3) fun b =>
      eIdx8 st.stk b fun p0 => Expr.load i64 (Arg.var p0) fun kv =>
      Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump Jm2 (Arg.var st.cap, Arg.var st.stk, Arg.var t', Arg.var p.1, Arg.var p.2.1,
          Arg.var p.2.2.1, Arg.var st.val, ())) Blocks.nil) fun Jp =>
      eCmp64 CmpOp.eq (Arg.var kv) (Arg.imm 0) fun c0 =>
      Expr.jnz (Arg.var c0) (eGeqPopBranch st.stk b st.cu st.cv 2#32 st.val CmpOp.ne 0 Jp.1)
      (Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump Jp.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun Jp1 =>
      eCmp64 CmpOp.eq (Arg.var kv) (Arg.imm 1) fun c1 =>
      Expr.jnz (Arg.var c1) (eGeqPopBranch st.stk b st.cu st.cv 2#32 st.val CmpOp.eq 0 Jp1.1)
      (eGeqPopBranch st.stk b st.cu st.cv 2#32 st.val CmpOp.eq 1 Jp1.1))) m2 := by
  rcases hI with ⟨hstk0, hnone, hflen, htopLe, hcapPos, hcapLe, hrawCap, hrawLt, htot, hcu, hcv,
    hdu, hdv, hfrMem, _, hvalB, hinv⟩
  have hval01 := hvalB hmode; dsimp only [LkGeqSt.Mem] at hm2
  obtain ⟨frInit, k, pu, pv, fu, fv, hfrEq, htopSub, htot', hcells, hmerged⟩ :=
    lkTriPopPrep (stk := st.stk) (tail := st.tail)
      (F := W.Inv s0 (AllocMap.insert ext st.stk st.rawCap) ⋆ F)
      htopZ hflen (by omega) (by omega) (by fperm hm2)
  obtain ⟨ha0, ha1, ha2⟩ := lkTriAddr st.stk (st.top - 1#64)
    (by rw [htopSub]; rw [hfrEq] at hflen; simp at hflen; omega)
  obtain ⟨hfu, hfv, hdfu, hdfv, hk012⟩ := hfrMem (k, pu, pv, fu, fv) (by rw [hfrEq]; simp)
  have hInvEq : lkGeqContEval (lkGeqFrameApply (st.val != 0#32) k fu fv) frInit =
      LkLevel.geqCore lu0 lv0 := by
    dsimp only [lkGeqStateEval] at hinv; rw [hmode, hfrEq, lkGeqContEval_append] at hinv
    simpa [lkGeqContEval] using hinv
  have hWBase : st.work = lkGeqStackWork frInit + lkGeqFrameWork (k, pu, pv, fu, fv) := by
    dsimp only [LkGeqSt.work, lkGeqStateWork]; rw [hmode, hfrEq, lkGeqStackWork_append]
    simp [lkGeqStackWork]
  let PopSt := BitVec 64 × BitVec 64 × BitVec 32 × LkLevel × LkLevel
  fsimp [wpS]; refine lkTriLoad0 hcells (by exact ha0.trans (by rw [htopSub])) ?_
  refine wp_join_state (ts := [i64, i64, i32]) (α := PopSt) (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun ⟨nu, nv, nm, nlu, nlv⟩ m' => m2 = m' ∧ W.RealL s0 nlu nu ∧ W.RealL s0 nlv nv ∧
      nlu.structDepth < 2 ^ 64 ∧ nlv.structDepth < 2 ^ 64 ∧ (nm = 0#32 ∨ nm = 1#32 ∨ nm = 2#32) ∧
      lkGeqStateWork nm nlu nlv frInit < st.work ∧
      lkGeqStateEval nm st.val nlu nlv frInit = LkLevel.geqCore lu0 lv0)
    (fun _ ⟨nu, nv, nm, nlu, nlv⟩ _ ⟨rfl, hnu, hnv, hdnu, hdnv, hnm, hwk, hev⟩ =>
      hJm2 ⟨st.cap, st.stk, st.top - 1#64, nu, nv, nm, st.val, nlu, nlv, frInit, st.rawCap,
        Int.toBytes 8 k.toInt ++ Int.toBytes 8 pu.toInt ++ Int.toBytes 8 pv.toInt ++ st.tail⟩
        hwk (by dsimp only [LkGeqSt.Inv]; exact ⟨hstk0, hnone, htopSub.symm,
          by rw [htopSub]; rw [hfrEq] at hflen; simp at hflen; omega, hcapPos, hcapLe, hrawCap,
          hrawLt, htot'.trans htot, hnu, hnv, hdnu, hdnv,
          fun f hf => hfrMem f (by rw [hfrEq]; exact List.mem_append_left _ hf),
          hnm, fun _ => hval01, hev⟩) (by dsimp only [LkGeqSt.Mem]; fperm hmerged))
    (fun Jp hJp => ?_)
  have hStep : ∀ (nm : BitVec 32) (nlu nlv : LkLevel) (nu nv : BitVec 64),
      W.RealL s0 nlu nu → W.RealL s0 nlv nv → nlu.structDepth < 2 ^ 64 → nlv.structDepth < 2 ^ 64 →
      (nm = 0#32 ∨ nm = 1#32 ∨ nm = 2#32) →
      (if nm = 0#32 then lkGeqWork0 nlu nlv else if nm = 1#32 then lkGeqWork1 nlu nlv else 0) <
        lkGeqFrameWork (k, pu, pv, fu, fv) →
      (if nm = 0#32 then LkLevel.geqCore nlu nlv else if nm = 1#32 then lkGeqMode1 nlu nlv
        else st.val != 0#32) = lkGeqFrameApply (st.val != 0#32) k fu fv →
      Jp (nu, nv, nm, ()) m2 := fun nm nlu nlv nu nv h1 h2 h3 h4 h5 h6 h7 =>
    hJp (nu, nv, nm, nlu, nlv) m2 ⟨rfl, h1, h2, h3, h4, h5,
      by rw [hWBase]; dsimp only [lkGeqStateWork]; omega,
      by dsimp only [lkGeqStateEval]; rw [h7]; exact hInvEq⟩
  have h1 := ha1.trans (by rw [htopSub]); have h2 := ha2.trans (by rw [htopSub])
  rcases hk012 with rfl | hk12
  · fsimp [wpS]; refine ⟨fun _ => lkGeqPopBranch_wp hcells h1 h2 (Or.inl rfl)
      (fun hv => hStep 0#32 fu fv pu pv hfu hfv hdfu hdfv (Or.inl rfl) (by simp [lkGeqFrameWork])
        (by rcases hval01 with h | h <;> simp [h, lkGeqFrameApply] at hv ⊢))
      (fun hv => hStep 2#32 st.lu st.lv st.cu st.cv hcu hcv hdu hdv (Or.inr (Or.inr rfl))
        (by simp [lkGeqFrameWork]; omega)
        (by rcases hval01 with h | h <;> simp [h, lkGeqFrameApply] at hv ⊢)),
      fun h => absurd rfl h⟩
  · have hne0 : k ≠ 0#64 := by rcases hk12 with rfl | rfl <;> decide
    fsimp [wpS]; refine ⟨fun h => absurd h hne0, fun _ => wp_join_state (ts := [i64, i64, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 32) (fun s => (s.1, s.2.1, s.2.2, ()))
      (fun s m' => m2 = m' ∧ Jp (s.1, s.2.1, s.2.2, ()) m') (fun _ _ _ ⟨rfl, h⟩ => h)
      (fun Jp1 hJp1 => ?_)⟩
    have hShort : (k = 1#64 ∨ k = 2#64) → ¬st.val = 0#32 → Jp1 (st.cu, st.cv, 2#32, ()) m2 :=
      fun hk hv => hJp1 (st.cu, st.cv, 2#32) m2 ⟨rfl, hStep 2#32 st.lu st.lv st.cu st.cv hcu hcv
        hdu hdv (Or.inr (Or.inr rfl))
        (by rcases hk with rfl | rfl <;> simp [lkGeqFrameWork] <;> omega)
        (by rcases hk with rfl | rfl <;> rcases hval01 with h | h <;>
              simp [h, lkGeqFrameApply] at hv ⊢)⟩
    rcases hk12 with rfl | rfl
    · fsimp [wpS]; exact ⟨fun _ => lkGeqPopBranch_wp hcells h1 h2 (Or.inr rfl)
        (fun hv => hJp1 (pu, pv, 0#32) m2 ⟨rfl, hStep 0#32 fu fv pu pv hfu hfv hdfu hdfv
          (Or.inl rfl) (by simp [lkGeqFrameWork])
          (by rcases hval01 with h | h <;> simp [h, lkGeqFrameApply] at hv ⊢)⟩)
        (fun hv => hShort (Or.inl rfl) (by simpa using hv)), fun h => absurd rfl h⟩
    · fsimp [wpS]; exact ⟨fun h => absurd h (by decide), fun _ => lkGeqPopBranch_wp hcells h1 h2
        (Or.inr rfl)
        (fun hv => hJp1 (pu, pv, 1#32) m2 ⟨rfl, hStep 1#32 fu fv pu pv hfu hfv hdfu hdfv
          (Or.inr (Or.inl rfl)) (by simp [lkGeqFrameWork])
          (by rcases hval01 with h | h <;> simp [h, lkGeqFrameApply] at hv ⊢)⟩)
        (fun hv => hShort (Or.inr rfl) (by simpa using hv))⟩

theorem lk_level_is_geq_core_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec) :
    ∀ xs m Q X, lkLevelIsGeqCoreSpec xs m Q X → Func.wp Γ lk_level_is_geq_core.body xs m Q X := by
  dsimp [lk_level_is_geq_core]
  rintro ⟨rt, pool, u0, v0, ⟨⟩⟩ m0 Q X ⟨σ, W, ops, s0, ext, lu0, lv0, F, hdu0, hdv0, hdet0, hm0,
    hu0, hv0, hQ0⟩
  unfold Func.wp lk_level_is_geq_core_body; by_cases huv : u0 = v0
  · have heq := hdet0 huv; subst heq; subst huv; fsimp [wpS]
    exact hQ0 1#32 m0 hm0 (Or.inl (by rw [lkGeqCore_self]; rfl))
  · fsimp [wpS]; refine ⟨fun h => absurd h huv, fun _ => ?_⟩; by_cases hvZ : v0 = 1#64
    · have hlvZ := (ops.level_zero_iff hv0).1.mp hvZ; subst hvZ
      exact ⟨fun _ => hQ0 1#32 m0 hm0 (Or.inl (by rw [hlvZ, lkGeqCore_zero_r]; rfl)),
        fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h hvZ, fun _ =>
        wpCall hMalloc <| W.malloc_ok hm0 fun raw m1 hres => ?_⟩
      rcases hres with ⟨rfl, hm1⟩ | ⟨ac1, hraw0, hac1, hac1Lt, _, hnone1, hm1⟩
      · fsimp [wpS]; exact ⟨fun _ => hQ0 2#32 m1 hm1 (Or.inr rfl), fun h => absurd rfl h⟩
      · obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
          (region raw ac1 ⋆ (W.Inv s0 (AllocMap.insert ext raw ac1) ⋆ F)) m1)
        have hcap1_le : 384 ≤ ac1 := hac1; fsimp [wpS]; refine ⟨fun h => absurd h hraw0, fun _ =>
          wp_while_record (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqSt)
            LkGeqSt.args LkGeqSt.work (LkGeqSt.Inv W s0 ext lu0 lv0) (LkGeqSt.Mem W s0 ext F) emp
            (fun _L hL => hL ⟨16#64, raw, 0#64, u0, v0, 0#32, 0#32, lu0, lv0, [], ac1, bs1⟩ m1
              (by dsimp only [LkGeqSt.Inv]
                  exact ⟨hraw0, hnone1, rfl, by decide, by decide, by decide, hcap1_le, hac1Lt,
                    by simp [hbs1Len], hu0, hv0, hdu0, hdv0, fun _ h => by simp at h, Or.inl rfl,
                    fun h => absurd h (by decide), by simp [lkGeqStateEval, lkGeqContEval]⟩)
              (by dsimp only [LkGeqSt.Mem]; rw [sep_emp]; fperm hm1r))
            fun _L st m2 hI hm2 ih => ?_⟩
        have hI0 := hI
        rcases st with ⟨cap, stk, top, cu, cv, mode, val, lu, lv, frames, rawCap, tail⟩
        let st : LkGeqSt := ⟨cap, stk, top, cu, cv, mode, val, lu, lv, frames, rawCap, tail⟩
        dsimp only [LkGeqSt.Inv] at hI
        rcases hI with ⟨hstk0, hnone, hflen, htopLe, hcapPos, hcapLe, hrawCap, hrawLt, htot, hcu,
          hcv, hdu, hdv, hfrMem, hmode, hvalB, hinv⟩
        rw [sep_emp] at hm2; dsimp only [Blocks.get, LkGeqSt.args, LkGeqSt.Mem] at hm2 ⊢
        have hlenBs : (bytes64 (lkTriWords frames) ++ tail).length = rawCap := by
          rw [List.length_append, bytes64_length, lkTriWords_length]; omega
        fsimp [wpS]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        let Next (st' : LkGeqSt) (m' : Mem 64) : Prop :=
          st'.work < st.work ∧ st'.Inv W s0 ext lu0 lv0 ∧ st'.Mem W s0 ext F m'
        refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqSt)
          LkGeqSt.args Next (fun _ st' m' ⟨hm, hi, hmem⟩ =>
            ih st' m' hm hi (by rw [sep_emp]; exact hmem)) (fun J1 hJ1 => ?_)
        rcases hmode with rfl | rfl | rfl
        · fsimp [wpS]; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hRet1 : ∀ m' (he : LkLevel.geqCore lu lv = true), st.Mem W s0 ext F m' →
              Next { st with mode := 2#32, val := 1#32 } m' := fun m' he hm' =>
            ⟨by dsimp only [st, LkGeqSt.work, lkGeqStateWork]
                simp only [ite_true, show (2#32 : BitVec 32) ≠ 0#32 by decide,
                  show (2#32 : BitVec 32) ≠ 1#32 by decide, ite_false]
                have := lkGeqWork0_pos lu lv; omega,
             lkGeqSt_upd hI0 hcu hcv hdu hdv (Or.inr (Or.inr rfl)) (fun _ => Or.inr rfl)
               (by simpa [st, lkGeqStateEval, he] using hinv), hm'⟩
          by_cases hcvZ : cv = 1#64
          · have hlvZ := (ops.level_zero_iff hcv).1.mp hcvZ
            have h := hRet1 m2 (by rw [hlvZ, lkGeqCore_zero_r]) hm2; subst hcvZ
            exact ⟨fun _ => ih _ m2 h.1 h.2.1 (by rw [sep_emp]; exact h.2.2), fun h => absurd rfl h⟩
          · have hlvNZ : lv ≠ .zero := fun h => hcvZ ((ops.level_zero_iff hcv).1.mpr h)
            refine ⟨fun h => absurd h hcvZ, fun _ =>
              wpCall hEq <| ops.level_eq_ok hcu hcv hm2 fun _ m3 hm3 heq => ?_⟩
            rcases heq with rfl | rfl
            · cases heqb : (lu == lv) with
              | true =>
                simp only [↓reduceIte]; have hlueq := eq_of_beq heqb
                fsimp [wpS]; refine ⟨fun h => absurd h (by decide), fun _ =>
                  wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqSt)
                    LkGeqSt.args Next (fun _ s m' h => hJ1 s m' h) (fun _ hJ => by
                      have h := hJ _ m3 (hRet1 m3 (by rw [hlueq, lkGeqCore_self]) hm3)
                      fsimp [wpS]; exact ⟨fun _ => h, fun h => absurd h (by decide)⟩)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpS]
                let f6 (s : LkGeqSt) := (s.cap, s.stk, s.top, s.cu, s.cv, s.mode, ())
                let f3 (s : LkGeqSt) := (s.cu, s.cv, s.mode, ())
                let NextV (s : LkGeqSt) (m' : Mem 64) := s.val = val ∧ Next s m'
                let NextP (s : LkGeqSt) (m' : Mem 64) :=
                  s.cap = cap ∧ s.stk = stk ∧ s.top = top ∧ s.val = val ∧ Next s m'
                refine ⟨fun h => absurd h (by decide), fun _ =>
                  wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqSt)
                    LkGeqSt.args Next (fun _ s m' h => hJ1 s m' h) (fun _ hJm0 => ?_)⟩
                fsimp [wpS]; refine ⟨fun h => absurd rfl h, fun _ =>
                  wp_join_state (ts := [i64, i64, i64, i64, i64, i32]) (α := LkGeqSt) f6 NextV
                    (fun _ s m' ⟨hv, hN⟩ => by rw [← hv]; exact hJm0 s m' hN)
                    (fun Jm0a hJm0a => wp_join_state0 (α := Unit)
                      (fun _ m' => m3 = m' ∧ ∀ v1 v2, lv ≠ .max v1 v2) ?_ ?_)⟩
                · rintro _Jnv _ _ ⟨rfl, hnmv⟩
                  refine wp_join_state (ts := [i64, i64, i64, i64, i64, i32]) (α := LkGeqSt) f6
                    NextV (fun _ s m' h => hJm0a s m' h) (fun Jm0b hJm0b => wp_join_state0
                      (α := Unit) (fun _ m' => m3 = m' ∧ ∀ u1 u2, lu ≠ .max u1 u2) ?_ ?_)
                  · rintro _Jnu _ _ ⟨rfl, hnmu⟩
                    refine wp_join_state (ts := [i64, i64, i32]) (α := LkGeqSt) f3 NextP
                      (fun _ s m' ⟨hc, hs, ht, hv, hN⟩ => by
                        rw [← hc, ← hs, ← ht]; exact hJm0b s m' ⟨hv, hN⟩)
                      (fun Jm0c hJm0c => wp_join_state0 (α := Unit)
                        (fun _ m' => m3 = m' ∧ ∀ u1 u2, lu ≠ .imax u1 u2) ?_ ?_)
                    · rintro _Jni _ _ ⟨rfl, hniu⟩
                      refine wp_join_state (ts := [i64, i64, i32]) (α := LkGeqSt) f3 NextP
                        (fun _ s m' h => hJm0c s m' h) (fun Jm0d hJm0d => ?_)
                      have hFall : (∀ u' v', lu = .succ u' → lv ≠ .succ v') →
                          Jm0d (cu, cv, 1#32, ()) m3 := fun hns =>
                        let ⟨heqF, hwkF⟩ := lkGeq_step_fallback heqb hlvNZ hnmv hnmu hniu hns
                        hJm0d { st with mode := 1#32 } m3 ⟨rfl, rfl, rfl, rfl,
                          by dsimp only [st, LkGeqSt.work, lkGeqStateWork]
                             simp only [ite_true, show (1#32 : BitVec 32) ≠ 0#32 by decide,
                               ite_false]; omega,
                          lkGeqSt_upd hI0 hcu hcv hdu hdv (Or.inr (Or.inl rfl))
                            (fun h => absurd h (by decide))
                            (by simpa [st, lkGeqStateEval, heqF] using hinv), hm3⟩
                      by_cases huZ : lu = .zero
                      · have h1 := (isTaggedScalar_iff_and1_ne cu).mp
                          ((ops.level_zero_iff hcu).2.mpr huZ)
                        fsimp [wpS]; exact ⟨fun h => absurd h h1,
                          fun _ => hFall (fun _ _ h => by rw [huZ] at h; cases h)⟩
                      · have handU := (isTaggedScalar_false_iff_and1_eq cu).mp
                          (Bool.eq_false_iff.mpr fun h => huZ ((ops.level_zero_iff hcu).2.mp h))
                        have handV := (isTaggedScalar_false_iff_and1_eq cv).mp
                          (Bool.eq_false_iff.mpr fun h => hlvNZ ((ops.level_zero_iff hcv).2.mp h))
                        fsimp [wpS]; refine ⟨fun _ => ?_, fun h => absurd handU h⟩
                        refine ⟨fun _ => wpCall hTag <| ops.level_tag_ok hcu hm3 ?_,
                          fun h => absurd handV h⟩; cases lu with
                        | succ u' =>
                          fsimp [wpS]; refine ⟨fun _ => wpCall hTag <| ops.level_tag_ok hcv hm3 ?_,
                            fun h => absurd rfl h⟩; cases lv with
                          | succ v' =>
                            obtain ⟨heqS, hwkS⟩ := lkGeq_step_succ_succ heqb
                            fsimp [wpS]; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                            refine wpCall hGet <| ops.level_succ_arg_ok hcu hm3 fun up hup =>
                              wpCall hGet <| ops.level_succ_arg_ok hcv hm3 fun vp hvp => ?_
                            exact hJm0d { st with cu := up, cv := vp, lu := u', lv := v' } m3
                              ⟨rfl, rfl, rfl, rfl,
                                by dsimp only [st, LkGeqSt.work, lkGeqStateWork]; simp; omega,
                                lkGeqSt_upd (mode' := 0#32) hI0 hup hvp
                                  (by simp [LkLevel.structDepth] at hdu; omega)
                                  (by simp [LkLevel.structDepth] at hdv; omega) (Or.inl rfl)
                                  (fun h => absurd h (by decide))
                                  (by simpa [st, lkGeqStateEval, heqS] using hinv), hm3⟩
                          | zero => exact absurd rfl hlvNZ | max a b => exact absurd rfl (hnmv a b)
                          | _ =>
                            fsimp [wpS]; dsimp only [lkLevelTag]
                            exact ⟨fun h => absurd h (by decide),
                              fun _ => hFall (fun _ _ _ h => by cases h)⟩
                        | zero => exact absurd rfl huZ | max a b => exact absurd rfl (hnmu a b)
                        | imax a b => exact absurd rfl (hniu a b)
                        | _ =>
                          fsimp [wpS]; dsimp only [lkLevelTag]
                          exact ⟨fun h => absurd h (by decide),
                            fun _ => hFall (fun _ _ h => by cases h)⟩
                    · intro Jni hJni
                      refine lkGeqTagCheck_wp (ops := ops) hTag hcu hm3 (fun _ ht => ?_)
                        (fun hm => hJni () m3 ⟨rfl, lkGeq_not_imax hm⟩); cases lu with
                      | imax u1 u2 =>
                        obtain ⟨heqI, hwkI⟩ := lkGeq_step_imax_l heqb hlvNZ hnmv
                        refine wpCall hGet <| ops.level_imax_rhs_ok hcu hm3 fun up2 hup2 => ?_
                        exact hJm0c { st with cu := up2, lu := u2 } m3 ⟨rfl, rfl, rfl, rfl,
                          by dsimp only [st, LkGeqSt.work, lkGeqStateWork]; simp; omega,
                          lkGeqSt_upd (mode' := 0#32) hI0 hup2 hcv (lkLevel_imax_depth_lt hdu).2
                            hdv (Or.inl rfl) (fun h => absurd h (by decide))
                            (by simpa [st, lkGeqStateEval, heqI] using hinv), hm3⟩
                      | _ => simp [lkLevelTag] at ht
                  · intro Jnu hJnu
                    refine lkGeqTagCheck_wp (ops := ops) hTag hcu hm3 (fun _ ht => ?_)
                      (fun hm => hJnu () m3 ⟨rfl, lkGeq_not_max hm⟩); cases lu with
                    | max u1 u2 =>
                      obtain ⟨heqM, hwkM⟩ := lkGeq_step_max_l heqb hlvNZ hnmv
                      refine wp_join_state (ts := [i64, i64])
                        (α := BitVec 64 × BitVec 64 × Nat × List UInt8) (fun s => (s.1, s.2.1, ()))
                        (LkGeqGrowInv W s0 ext F st 2) ?_ ?_
                      · rintro _Jg ⟨cap', stk', rawCap', tail'⟩ m4 hG
                        dsimp only [Blocks.get, LkGeqGrowInv, st] at hG ⊢
                        rcases hG with ⟨hstk0', hnone', hfit2, hcapPos', hcapLe', hrawCap',
                          hrawLt', htot', hm4⟩
                        obtain ⟨ha0, ha1, ha2⟩ := lkTriAddr stk' top (by omega)
                        obtain ⟨_, _, _, hsp0⟩ := lkTriPushPrep (stk := stk') (st := frames)
                          (tail := tail') (F := W.Inv s0 (AllocMap.insert ext stk' rawCap') ⋆ F)
                          (by omega) (by omega) (by fperm hm4)
                        obtain ⟨hok0, hm5⟩ := lkTriStore0 (a := stk' + top * 3 * 8) 2#64 hsp0
                          (by rw [ha0, hflen])
                        obtain ⟨hok1, hm6⟩ := lkTriStore1 (a := stk' + (top * 3 + 1#64) * 8) cu hm5
                          (by rw [ha1, hflen])
                        obtain ⟨hok2, hm7⟩ := lkTriStore2 (a := stk' + (top * 3 + 2#64) * 8) cv hm6
                          (by rw [ha2, hflen])
                        have ht1 := bv64_add_nat (a := top) (n := 1) (by omega)
                        have ht2 := bv64_add_nat (a := top + 1#64) (n := 1) (by rw [ht1]; omega)
                        rw [ht1] at ht2; let fr1 := frames ++ [(2#64, cu, cv, .max u1 u2, lv)]
                        have hfr1Len : fr1.length = (top + 1#64).toNat := by simp [fr1, hflen, ht1]
                        obtain ⟨hb0, hb1, hb2⟩ := lkTriAddr stk' (top + 1#64) (by rw [ht1]; omega)
                        obtain ⟨_, _, _, hsp1⟩ := lkTriPushPrep (st := fr1) (tail := tail'.drop 24)
                          (by simp; omega) (by simp [fr1, List.length_drop]; omega)
                          (lkTriPushFinish (lu := .max u1 u2) (lv := lv) (by simp; omega) hm7)
                        obtain ⟨hok3, hm8⟩ := lkTriStore0 (a := stk' + (top + 1#64) * 3 * 8) 1#64
                          hsp1 (by rw [hb0, hfr1Len])
                        fsimp [wpS]; refine ⟨hok0, hok1, hok2, hok3, wpCall hGet <|
                          ops.level_max_rhs_ok hcu (lkTriCells_to_W hm8) fun up2 hup2 => ?_⟩
                        obtain ⟨hok4, hm9⟩ := lkTriStore1
                          (a := stk' + ((top + 1#64) * 3 + 1#64) * 8) up2 hm8 (by rw [hb1, hfr1Len])
                        obtain ⟨hok5, hm10⟩ := lkTriStore2
                          (a := stk' + ((top + 1#64) * 3 + 2#64) * 8) cv hm9 (by rw [hb2, hfr1Len])
                        have hm10_w := lkTriPushFinish_w (lu := u2) (lv := lv)
                          (by simp [fr1, List.length_drop]; omega) hm10
                        fsimp [wpS]; refine ⟨hok4, hok5, wpCall hGet <|
                          ops.level_max_lhs_ok hcu hm10_w fun up1 hup1 => ?_⟩
                        obtain ⟨hdu1, hdu2⟩ := lkLevel_max_depth_lt hdu
                        exact hJm0b ⟨cap', stk', (top + 1#64) + 1#64, up1, cv, 0#32, val, u1, lv,
                            fr1 ++ [(1#64, up2, cv, u2, lv)], rawCap', (tail'.drop 24).drop 24⟩ _
                          ⟨rfl, by dsimp only [st, LkGeqSt.work, lkGeqStateWork]
                                   simp only [fr1, lkGeqStackWork_append, lkGeqStackWork,
                                     lkGeqFrameWork, ite_true,
                                     show (1#64 : BitVec 64) ≠ 2#64 by decide, ite_false]; omega,
                            by dsimp only [LkGeqSt.Inv]; refine ⟨hstk0', hnone',
                              by simp [fr1, hflen, ht2], by rw [ht2]; omega, hcapPos', hcapLe',
                              hrawCap', hrawLt', by simp [fr1, List.length_drop]; omega, hup1, hcv,
                              hdu1, hdv, fun f hf => by
                                rcases List.mem_append.mp hf with h1 | h2
                                · rcases List.mem_append.mp h1 with h11 | h12
                                  · exact hfrMem f h11
                                  · simp at h12; subst h12
                                    exact ⟨hcu, hcv, hdu, hdv, Or.inr (Or.inr rfl)⟩
                                · simp at h2; subst h2
                                  exact ⟨hup2, hcv, hdu2, hdv, Or.inr (Or.inl rfl)⟩,
                              Or.inl rfl, fun h => absurd h (by decide), by
                                dsimp only [lkGeqStateEval]
                                rw [lkGeqContEval_append, lkGeqContEval_append]
                                simpa [fr1, lkGeqStateEval, lkGeqContEval, lkGeqFrameApply,
                                  heqM] using hinv⟩, hm10_w⟩
                      · intro Jg hJg; have hadd2 := bv64_add_nat (a := top) (n := 2) (by omega)
                        by_cases hneed : cap.toNat < top.toNat + 2
                        · have hgt := bv64_ult_iff.1.mpr (by rw [hadd2]; exact hneed :
                            cap.toNat < (top + 2#64).toNat)
                          have hncap := bv64_shl1_add2 hcapLe
                          fsimp [wpS]; refine jnzBT hgt (lkTriReallocBody_wp hFree hRealloc hI0
                            (by dsimp only [st]; rw [hncap]; omega) (by rw [hncap]; omega) hm3
                            (fun m' hm' => hQ0 2#32 m' hm' (Or.inr rfl))
                            fun np newCap tail' m' hnp0 hnpNone hle' h24' hlt' htot' hm' =>
                            hJg ((cap <<< (1 : Nat)) + (2 : BitVec 64), np, newCap, tail') m' (by
                              dsimp only [LkGeqGrowInv, st]; exact ⟨hnp0, hnpNone,
                                by rw [hncap]; omega, by rw [hncap]; omega, hle', h24', hlt',
                                htot', hm'⟩))
                        · have hgt := bv64_ult_iff.2.mpr (by rw [hadd2]; exact hneed :
                            ¬cap.toNat < (top + 2#64).toNat)
                          fsimp [wpS]; exact jnzBF hgt (hJg (cap, stk, rawCap, tail) m3 (by
                            dsimp only [LkGeqGrowInv, st]; exact ⟨hstk0, hnone, by omega, hcapPos,
                              hcapLe, hrawCap, hrawLt, htot, hm3⟩))
                    | _ => simp [lkLevelTag] at ht
                · intro Jnv hJnv; refine lkGeqTagCheck_wp (ops := ops) hTag hcv hm3 (fun _ ht => ?_)
                    (fun hm => hJnv () m3 ⟨rfl, lkGeq_not_max hm⟩); cases lv with
                  | max v1 v2 =>
                    obtain ⟨heqR, hwkR⟩ := lkGeq_step_max_r heqb
                    exact lkGeqGrowPush1_wp (st := st) (lu0 := lu0) (lv0 := lv0)
                      (cont := fun c' s' t' v' => Expr.jump Jm0a
                        (Arg.var c', Arg.var s', Arg.var t', Arg.var cu, Arg.var v',
                          Arg.var (0#32 : BitVec 32), ()))
                      hFree hRealloc hGet (ops.level_max_rhs_ok hcv) (ops.level_max_lhs_ok hcv)
                      hI0 (lkLevel_max_depth_lt hdv).1 (lkLevel_max_depth_lt hdv).2
                      (by simpa [st] using hwkR) (by simpa [st, lkGeqStateEval, heqR] using hinv)
                      hm3 (fun m' hm' => hQ0 2#32 m' hm' (Or.inr rfl))
                      (fun _ _ _ _ _ _ _ hw hi hm => hJm0a _ _ ⟨rfl, hw, hi, hm⟩)
                  | _ => simp [lkLevelTag] at ht
            · clear ih; fsimp [wpS]; exact ⟨fun _ => wpCall hFree <| lkBaseFreeBytes_r hstk0 hnone
                hlenBs hm3 fun m4 hm4 => hQ0 2#32 m4 hm4 (Or.inr rfl), fun h => absurd rfl h⟩
        · fsimp [wpS]; refine ⟨fun h => absurd h (by decide), fun _ =>
            wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqSt) LkGeqSt.args
              Next (fun _ s m' h => hJ1 s m' h) (fun _ hJm1 => ?_)⟩
          fsimp [wpS]; refine ⟨fun _ => wp_join_state (ts := [i64, i64, i64, i64, i32, i32])
            (α := LkGeqSt) (fun s => (s.cap, s.stk, s.top, s.cv, s.mode, s.val, ()))
            (fun s m' => s.cu = cu ∧ Next s m')
            (fun _ s m' ⟨hcue, hN⟩ => by rw [← hcue]; exact hJm1 s m' hN) (fun Jm1a hJm1a =>
              wp_join_state0 (α := Unit) (fun _ m' => m2 = m' ∧ ∀ v1 v2, lv ≠ .imax v1 v2) ?_ ?_),
            fun h => absurd rfl h⟩
          · rintro _Jni _ _ ⟨rfl, hniv⟩
            have hwk1 : lkGeqWork1 lu lv = 1 := by
              cases lv with | imax a b => exact absurd rfl (hniv a b) | _ => rfl
            have hm1Val : lkGeqMode1 lu lv = ((lu.getLevelOffset == lv.getLevelOffset ||
                lv.getLevelOffset == .zero) && decide (lu.getOffset ≥ lv.getOffset)) := by
              cases lv with | imax a b => exact absurd rfl (hniv a b) | _ => rfl
            refine wpCall hGLOff <| ops.level_get_level_offset_ok hcu hm2 fun bu hbu =>
              wpCall hGLOff <| ops.level_get_level_offset_ok hcv hm2 fun bv hbv =>
              wp_join_state1 (t := i32) (α := BitVec 32) (fun b => b)
                (fun b m' => b = (if (lu.getLevelOffset == lv.getLevelOffset ||
                  lv.getLevelOffset == .zero) then 1#32 else 0#32) ∧ st.Mem W s0 ext F m') ?_ ?_
            · rintro _Jb _ m3 ⟨rfl, hm3⟩
              refine wp_join_state1 (t := i32) (α := BitVec 32) (fun v => v)
                (fun v m' => m3 = m' ∧ v = if lkGeqMode1 lu lv then 1#32 else 0#32) ?_ ?_
              · rintro _Jv _ _ ⟨rfl, rfl⟩
                exact hJm1a { st with mode := 2#32, val := if lkGeqMode1 lu lv then 1#32 else 0#32 }
                  m3 ⟨rfl, by dsimp only [st, LkGeqSt.work, lkGeqStateWork]
                              simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide,
                                show (2#32 : BitVec 32) ≠ 0#32 by decide,
                                show (2#32 : BitVec 32) ≠ 1#32 by decide, ite_true, ite_false]
                              rw [hwk1]; omega,
                    lkGeqSt_upd hI0 hcu hcv hdu hdv (Or.inr (Or.inr rfl))
                      (fun _ => by cases lkGeqMode1 lu lv <;> simp)
                      (by cases h1 : lkGeqMode1 lu lv <;>
                            simpa [st, lkGeqStateEval, h1] using hinv), hm3⟩
              · intro _ hJv
                cases hbo : (lu.getLevelOffset == lv.getLevelOffset || lv.getLevelOffset == .zero)
                · fsimp [wpS]; exact ⟨fun h => absurd rfl h,
                    fun _ => hJv 0#32 m3 ⟨rfl, by rw [hm1Val, hbo]; rfl⟩⟩
                · have hfu := Nat.lt_of_le_of_lt (lkLevel_getOffset_le_structDepth lu) hdu
                  have hfv := Nat.lt_of_le_of_lt (lkLevel_getOffset_le_structDepth lv) hdv
                  fsimp [wpS]; refine ⟨fun _ => wpCall hGOff <| ops.level_get_offset_ok hcu hm3 hfu
                    <| wpCall hGOff <| ops.level_get_offset_ok hcv hm3 hfv ?_,
                    fun h => absurd h (by decide)⟩
                  by_cases hge : lv.getOffset ≤ lu.getOffset
                  · have hule := (bv64_ule_of_nat hfu hfv).1.mpr hge; fsimp [wpS]
                    exact jnzBT hule (hJv 1#32 m3 ⟨rfl, by rw [hm1Val, hbo]; simp [hge]⟩)
                  · have hule := (bv64_ule_of_nat hfu hfv).2.mpr hge; fsimp [wpS]
                    exact jnzBF hule (hJv 0#32 m3 ⟨rfl, by rw [hm1Val, hbo]; simp [hge]⟩)
            · intro Jb hJb; by_cases hbvZ : bv = 1#64
              · have hlvZ := (ops.level_zero_iff hbv).1.mp hbvZ; subst hbvZ; fsimp [wpS]
                exact ⟨fun _ => hJb 1#32 m2 ⟨by simp [hlvZ], hm2⟩, fun h => absurd rfl h⟩
              · have hlvNZ : (lv.getLevelOffset == .zero) = false :=
                  beq_false_of_ne fun h => hbvZ ((ops.level_zero_iff hbv).1.mpr h)
                fsimp [wpS]; refine ⟨fun h => absurd h hbvZ, fun _ =>
                  wpCall hEq <| ops.level_eq_ok hbu hbv hm2 fun _ m3 hm3 hbeq => ?_⟩
                rcases hbeq with rfl | rfl
                · fsimp [wpS]; exact ⟨fun h => (by split at h <;> exact absurd h (by decide)),
                    fun _ => hJb _ m3 ⟨by simp [hlvNZ], hm3⟩⟩
                · fsimp [wpS]; exact ⟨fun _ => wpCall hFree <| lkBaseFreeBytes_r hstk0 hnone
                    hlenBs hm3 fun m4 hm4 => hQ0 2#32 m4 hm4 (Or.inr rfl), fun h => absurd rfl h⟩
          · intro Jni hJni; refine lkGeqTagCheck_wp (ops := ops) hTag hcv hm2 (fun _ ht => ?_)
              (fun hm => hJni () m2 ⟨rfl, lkGeq_not_imax hm⟩); cases lv with
            | imax v1 v2 =>
              exact lkGeqGrowPush1_wp (st := st) (lu0 := lu0) (lv0 := lv0)
                (cont := fun c' s' t' v' => Expr.jump Jm1a (Arg.var c', Arg.var s', Arg.var t',
                  Arg.var v', Arg.imm (t := i32) 0, Arg.var val, ()))
                hFree hRealloc hGet (ops.level_imax_rhs_ok hcv) (ops.level_imax_lhs_ok hcv)
                hI0 (lkLevel_imax_depth_lt hdv).1 (lkLevel_imax_depth_lt hdv).2
                (by dsimp only [st, lkGeqWork1]; simp only [ite_true,
                      show (1#32 : BitVec 32) ≠ 0#32 by decide, ite_false]; omega)
                (by simpa [st, lkGeqStateEval, lkGeqMode1] using hinv) hm2
                (fun m' hm' => hQ0 2#32 m' hm' (Or.inr rfl))
                (fun _ _ _ _ _ _ _ hw hi hm => hJm1a _ _ ⟨rfl, hw, hi, hm⟩)
            | _ => simp [lkLevelTag] at ht
        · have hval01 := hvalB rfl; fsimp [wpS]; refine ⟨fun h => absurd h (by decide), fun _ =>
            wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32]) (α := LkGeqSt) LkGeqSt.args
              Next (fun _ s m' h => hJ1 s m' h) (fun _ hJm2 => ?_)⟩
          fsimp [wpS]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          by_cases htopZ : top = 0#64
          · subst htopZ; have hfrNil := List.eq_nil_of_length_eq_zero hflen; subst hfrNil
            clear ih; exact ⟨fun _ => wpCall hFree <| lkBaseFreeBytes_r hstk0 hnone hlenBs hm2
              fun m3 hm3 => hQ0 val m3 hm3 (Or.inl (by
                rcases hval01 with rfl | rfl <;>
                  simpa [lkGeqStateEval, lkGeqContEval] using hinv.symm)),
              fun h => absurd rfl h⟩
          · exact ⟨fun h => absurd h htopZ, fun _ => lkGeqMode2Pop_wp (st := st) hI0 rfl htopZ hm2
              (fun st' hw hi hm => hJm2 st' m2 ⟨hw, hi, hm⟩)⟩

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
