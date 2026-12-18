/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Exact-RC Shift & Instantiation Compiled C0 WPs (`SingleFile/UnivAlgExprWpInst`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) real compiled C0 WP soundness proofs on
`LkTwoZoneExtInv` + `LkAlgRcState` (reusing `UnivAlgExprWpInstCore`'s shared 5-word DFS engine):
- `lk_expr_shift_loose_bvars_core` & `lk_expr_lift_loose_bvars` (exact fixed `M`!)
- `lk_expr_instantiate_from` & `lk_expr_instantiate_core`
- `lk_expr_instantiate` (Target #9), `lk_expr_instantiate_rev` (Target #8), and
  `lk_expr_instantiate1` (Target #10).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInst

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgExprWpInst leaked arch imports: {arch.toList}"

local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk,
  wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq, wp_let_or_eq,
  wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_zext_eq, wp_let_trunc_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne, evalBool_ult_eq, evalBool_ule_eq,
  evalBool_ugt_eq, evalBool_uge_eq, lift1, lift2, liftCmp, shl_three, cast_eq,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩
private theorem wp_fwd_join_d {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private theorem lkMDataDepth_lift_eq (e : LkExpr) (s d : Nat) :
    lkMDataDepth (e.liftLooseBVarsPure s d) = lkMDataDepth e := by
  induction e generalizing s with
  | bvar _ => unfold LkExpr.liftLooseBVarsPure; split; rfl; dsimp only; split <;> rfl
  | mdata _ _ ih =>
    unfold LkExpr.liftLooseBVarsPure; split; rfl; dsimp only; simp only [lkMDataDepth, ih]
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | proj _ _ _
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    unfold LkExpr.liftLooseBVarsPure; split <;> rfl

private theorem lkMDataDepth_lower_eq (e : LkExpr) (s d : Nat) :
    lkMDataDepth (e.lowerLooseBVarsPure s d) = lkMDataDepth e := by
  induction e generalizing s with
  | bvar _ => unfold LkExpr.lowerLooseBVarsPure; split; rfl; dsimp only; split <;> rfl
  | mdata _ _ ih =>
    unfold LkExpr.lowerLooseBVarsPure; split; rfl; dsimp only; simp only [lkMDataDepth, ih]
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | proj _ _ _
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    unfold LkExpr.lowerLooseBVarsPure; split <;> rfl

private theorem lkListMaxMDataDepth_get_le :
    ∀ {ss : List LkExpr} {i : Nat} (hi : i < ss.length),
      lkMDataDepth ss[i] ≤ lkListMaxMDataDepth ss
  | _ :: _, 0, _ => Nat.le_max_left _ _
  | _ :: _, _ + 1, hi =>
    Nat.le_trans (lkListMaxMDataDepth_get_le (Nat.lt_of_succ_lt_succ hi)) (Nat.le_max_right _ _)

public section

theorem lkMDataDepth_shift_le (s d : BitVec 64) (isL : BitVec 32) (off : Nat) (e : LkExpr) :
    lkMDataDepth (lkShiftBVarFn s d isL off e) ≤ lkMDataDepth e + 0 := by
  unfold lkShiftBVarFn; split
  · rw [lkMDataDepth_lift_eq]; omega
  · rw [lkMDataDepth_lower_eq]; omega

theorem lkMDataDepth_inst_le (start : BitVec 64) (ss : List LkExpr) (rev : BitVec 32) :
    ∀ (off : Nat) (e : LkExpr),
      lkMDataDepth (lkInstFromFn start ss rev off e) ≤ lkMDataDepth e + lkListMaxMDataDepth ss := by
  intro off e; unfold lkInstFromFn
  induction e generalizing off with
  | bvar i =>
    unfold LkExpr.instantiateFromPure; split
    · exact Nat.zero_le _
    · dsimp only; split
      · exact Nat.zero_le _
      · split
        · rename_i hne _ hrel
          have hidxLt : (if (rev != 0#32) = true then ss.length - 1 - (i - (start.toNat + off))
              else i - (start.toNat + off)) < ss.length := by split <;> omega
          rw [list_getD_eq_getElem ss (.bvar 0) hidxLt]
          split
          · exact Nat.le_trans (lkListMaxMDataDepth_get_le hidxLt) (Nat.le_add_left _ _)
          · rw [lkMDataDepth_lift_eq]
            exact Nat.le_trans (lkListMaxMDataDepth_get_le hidxLt) (Nat.le_add_left _ _)
        · exact Nat.zero_le _
  | mdata _ _ ih =>
    unfold LkExpr.instantiateFromPure; split
    · exact Nat.le_add_right _ _
    · dsimp only; simp only [lkMDataDepth]; have := ih off; omega
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | proj _ _ _
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    unfold LkExpr.instantiateFromPure; split <;> exact Nat.zero_le _

theorem lkExprListLiveBvr_len {H : LkHeapMap} {R : BitVec 64 → Nat} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)}, LkExprListLiveBvr H R es ps →
      es.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, _, h⟩ => congrArg Nat.succ (lkExprListLiveBvr_len h)

theorem lkExprListLiveBvr_get {H : LkHeapMap} {R : BitVec 64 → Nat} :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)} {i : Nat},
      LkExprListLiveBvr H R es ps → (hi : i < es.length) → (hp : i < ps.length) →
      LiveExprIn H ps[i] es[i] ∧ es[i].BVarRangeBounded ∧ HeapReach H (rcSupp R) ps[i]
  | _ :: _, _ :: _, 0, ⟨h1, h2, h3, _⟩, _, _ => ⟨h1, h2, h3⟩
  | _ :: _, _ :: _, _ + 1, ⟨_, _, _, hr⟩, hi, hp =>
    lkExprListLiveBvr_get hr (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hp)

theorem lkShiftBVarFn_d0_d (s : BitVec 64) (isL : BitVec 32) (e : LkExpr) :
    lkShiftBVarFn s 0#64 isL 0 e = e := by
  unfold lkShiftBVarFn; by_cases hl : isL = 0#32
  · rw [ite_eq_left hl]; exact liftLooseBVarsPure_shortCircuit e _ 0 (Or.inr rfl)
  · rw [ite_eq_right hl]; exact lowerLooseBVarsPure_shortCircuit e _ 0 (Or.inr (Or.inl rfl))

theorem lkShiftBVarFn_range_sc_d {s d : BitVec 64} {isL : BitVec 32} {off : Nat}
    {e : LkExpr} (hb : e.BVarRangeBounded) (hle : lkDataLooseBVarRange e.data ≤ s.toNat + off) :
    lkShiftBVarFn s d isL off e = e := by
  unfold lkShiftBVarFn; by_cases hl : isL = 0#32
  · rw [ite_eq_left hl]; exact liftLooseBVarsPure_data_shortCircuit e hb _ _ (Or.inl hle)
  · rw [ite_eq_right hl]; exact lowerLooseBVarsPure_data_shortCircuit e hb _ _ (Or.inl hle)

theorem lkShiftBVarFn_bvar_d {s d : BitVec 64} {isL : BitVec 32} {off i : Nat}
    (hd : d.toNat ≠ 0) (hsd : isL ≠ 0#32 → d.toNat ≤ s.toNat) (hle : s.toNat + off ≤ i) :
    lkShiftBVarFn s d isL off (.bvar i) =
      .bvar (if isL = 0#32 then i + d.toNat else i - d.toNat) := by
  unfold lkShiftBVarFn; by_cases hl : isL = 0#32
  · simp [hl, LkExpr.liftLooseBVarsPure, hd, hle]
  · have := hsd hl; simp only [hl, ↓reduceIte]
    conv => lhs; unfold LkExpr.lowerLooseBVarsPure
    rw [ite_eq_right (by omega)]; dsimp only; rw [ite_eq_left hle]

theorem lkShiftBVarFn_ctors_d {s d : BitVec 64} {isL : BitVec 32} {off : Nat}
    (hd : d.toNat ≠ 0) (hsd : isL ≠ 0#32 → d.toNat ≤ s.toNat) :
    let f := lkShiftBVarFn s d isL
    (∀ fn a, f off (.app fn a) = .app (f off fn) (f off a)) ∧
    (∀ nm t b bi, f off (.lam nm t b bi) = .lam nm (f off t) (f (off + 1) b) bi) ∧
    (∀ nm t b bi, f off (.forallE nm t b bi) = .forallE nm (f off t) (f (off + 1) b) bi) ∧
    (∀ nm t v b nd, f off (.letE nm t v b nd) =
      .letE nm (f off t) (f off v) (f (off + 1) b) nd) ∧
    (∀ md e', f off (.mdata md e') = .mdata md (f off e')) ∧
    (∀ sn i e', f off (.proj sn i e') = .proj sn i (f off e')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    (unfold lkShiftBVarFn; by_cases hl : isL = 0#32
     · simp [hl, LkExpr.liftLooseBVarsPure, hd, Nat.add_assoc]
     · have := hsd hl; simp only [hl, ↓reduceIte]
       conv => lhs; unfold LkExpr.lowerLooseBVarsPure
       rw [ite_eq_right (by omega)]; try simp only [Nat.add_assoc])

theorem lkInstFromFn_ctors_d {start : BitVec 64} {ss : List LkExpr} {rev : BitVec 32}
    {off : Nat} (hne : ss ≠ []) :
    let f := lkInstFromFn start ss rev
    (∀ fn a, f off (.app fn a) = .app (f off fn) (f off a)) ∧
    (∀ nm t b bi, f off (.lam nm t b bi) = .lam nm (f off t) (f (off + 1) b) bi) ∧
    (∀ nm t b bi, f off (.forallE nm t b bi) = .forallE nm (f off t) (f (off + 1) b) bi) ∧
    (∀ nm t v b nd, f off (.letE nm t v b nd) =
      .letE nm (f off t) (f off v) (f (off + 1) b) nd) ∧
    (∀ md e', f off (.mdata md e') = .mdata md (f off e')) ∧
    (∀ sn i e', f off (.proj sn i e') = .proj sn i (f off e')) := by
  have hem : ss.isEmpty = false := by cases ss with | nil => exact absurd rfl hne | cons _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    (unfold lkInstFromFn; conv => lhs; unfold LkExpr.instantiateFromPure
     simp only [hem, Bool.false_eq_true, ↓reduceIte])

theorem lkInstFromFn_bvar_lt_d {start : BitVec 64} {ss : List LkExpr} {rev : BitVec 32}
    {off i idx : Nat} (hne : ss ≠ []) (hle : start.toNat + off ≤ i)
    (hrel : i - (start.toNat + off) < ss.length)
    (hidx : idx = if rev != 0#32 then ss.length - 1 - (i - (start.toNat + off))
                  else i - (start.toNat + off))
    (hidxLt : idx < ss.length) :
    lkInstFromFn start ss rev off (.bvar i) =
      if off = 0 then ss[idx] else ss[idx].liftLooseBVarsPure 0 off := by
  have hem : ss.isEmpty = false := by cases ss with | nil => exact absurd rfl hne | cons _ _ => rfl
  unfold lkInstFromFn LkExpr.instantiateFromPure
  simp only [hem, Bool.false_eq_true, ↓reduceIte, show ¬(i < start.toNat + off) by omega, hrel,
    ← hidx, list_getD_eq_getElem ss (.bvar 0) hidxLt]

theorem lkInstFromFn_bvar_ge_d {start : BitVec 64} {ss : List LkExpr} {rev : BitVec 32}
    {off i : Nat} (hne : ss ≠ []) (hle : start.toNat + off ≤ i)
    (hge : ss.length ≤ i - (start.toNat + off)) :
    lkInstFromFn start ss rev off (.bvar i) = .bvar (i - ss.length) := by
  have hem : ss.isEmpty = false := by cases ss with | nil => exact absurd rfl hne | cons _ _ => rfl
  unfold lkInstFromFn LkExpr.instantiateFromPure
  simp only [hem, Bool.false_eq_true, ↓reduceIte, show ¬(i < start.toNat + off) by omega,
    show ¬(i - (start.toNat + off) < ss.length) by omega]

end

/-! ## 3. Exact-RC Shift & Instantiation Compiled C0 WP Proofs -/

private theorem dfs_mk_bvar_box_ok {M' : Nat} {rt v : BitVec 64} {idx : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F1 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hSt : LkAlgRcState M' H R) (hv : v = BitVec.ofNat 64 idx)
    (hi : idx < lkExprMaxBvr) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F1) m)
    (hQ : ∀ r H' m', H ⊆_heap H' → LkAlgRcState M' H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F1) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar idx)) → Q (r, ()) m') :
    lkExprMkBVarExtSpec (rt, lkBox v, ()) m Q X := by
  subst hv
  have hsm : idx ≤ lkMaxSmallNat := Nat.le_trans (Nat.le_of_lt hi) (by decide)
  have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 idx)) = true := by
    unfold isTaggedScalar lkBox
    have h0 : ((BitVec.ofNat 64 idx <<< (1 : Nat)) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
        show (1#64 : BitVec 64).toNat = 1 from rfl, show (0#64 : BitVec 64).toNat = 0 from rfl,
        Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]; omega
    rw [BitVec.and_or_distrib_right, h0]; decide
  exact lkAlgRc_expr_mk_bvar hSt (Or.inl (Or.inl ⟨hsm, rfl⟩)) hsc hm hQ

private theorem tz_expr_bvar_idx_ok {M' : Nat} {rt p : BitVec 64} {i : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F1 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hSt : LkAlgRcState M' H R) (he : LiveExprIn H p (.bvar i))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F1) m)
    (hQ : ∀ ip, (lkUnbox ip).toNat = i → i < lkExprMaxBvr → Q (ip, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨ip, hc, hnat, hiLt⟩
  have hunb : (lkUnbox ip).toNat = i := by
    rcases hnat with (⟨hsm, rfl⟩ | ⟨hgt, _⟩) | ⟨_, _, _, _, hp, _⟩
    · unfold lkMaxSmallNat at hsm; unfold lkUnbox lkBox
      have h1 : ((BitVec.ofNat 64 i <<< 1) ||| 1#64) = BitVec.ofNat 64 (2 * i + 1) := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk; cases k with
        | zero =>
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
          simp [show (2 * i + 1) % 2 = 1 by omega]
        | succ j =>
          have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false :=
            (by decide : ∀ k : Fin 63, (1#64 : BitVec 64).getLsbD (k.val + 1) = false) ⟨j, by omega⟩
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            hj, Bool.or_false, hk, show j < 64 by omega, show ¬(j + 1 < 1) by omega,
            show j + 1 - 1 = j by omega, decide_true, decide_false, Bool.not_false, Bool.true_and]
          rw [Nat.testBit_succ, show (2 * i + 1) / 2 = i by omega]
      rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    · unfold lkExprMaxBvr at hiLt; unfold lkMaxSmallNat at hgt; omega
    · cases hp
  exact tz_ctor_get_ok hSt hc (idx := 0#32) (by simp) hm (hQ ip hunb hiLt)

private theorem dfs_shift_bvar_leaf_wp {Γ : Env} {rt e0p s d craw sraw : BitVec 64}
    {isL : BitVec 32} {M : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap}
    {crawCap i : Nat} {e0 : LkExpr} {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {B L Jc : Cont DfsLoopTs} {Jd3 : Cont DfsDescTs} {st : LkRcDfsSt craw} {m : Mem 64}
    (env : LkRcDfsEnv Γ) (hd : d.toNat ≠ 0) (hsd : isL ≠ 0#32 → d.toNat ≤ s.toNat)
    (hinv : LkRcDfsLoopInv M H0 R0 ext0 crawCap e0 (lkShiftBVarFn s d isL) st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (he : st.topE = .bvar i)
    (hleI : s.toNat + st.off.toNat ≤ i)
    (hm : LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJd3 : DfsDescContOk M H0 R0 ext0 crawCap e0 (lkShiftBVarFn s d isL) rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jd3) :
    wp Γ Q X (shiftLoopRootD rt e0p s d isL craw sraw |> kGrpED B |> kGrpB0D L st.proj
      |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jc
      |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD
      |> kGrpB0D (ts := [i64]) (fun _ _ => True) (0#64, ())
      |> kGrpED (ts := DfsDescTs) (fun _ _ => True) |> kCallD (bs := [i64]) (0#64, ()) |> kFD
      |> kGrpB0D (ts := [i64]) (fun _ _ => True) (0#64, ())
      |> kGrpED (ts := DfsDescTs) (fun _ _ => True) |> kFD
      |> kCallD (bs := [i32]) (lkExprTag st.topE, ()) |> kGrpED Jd3
      |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  let f := lkShiftBVarFn s d isL
  obtain ⟨hcur0, hcurR0, hoffEq⟩ := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).2.2.1 hhr0
  have hcurH := liveExprIn_mono_on hinv.1 (heapClosed_reach H0 _) hcurR0 hcur0
  rw [he] at hcurH
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆ F1))
      m := by
    unfold LkRcDfsLoopMem at hm; dsimp only [F1]; fperm hm
  dsimp only [shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED, kGrpB0D, kGrpED,
    lk_expr_shift_loose_bvars_core_body, Blocks.get, LkRcDfsSt.proj]
  apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
  refine tz_expr_bvar_idx_ok hinv.2.1 hcurH hm_w fun ip hunb hiLt => ?_; fsimp [wpU]
  refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap) Prod.fst
    (fun p m1 => st.H ⊆_heap p.2 ∧
      LkAlgRcState M p.2 (if p.1 = 0#64 then dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res
        else rcAdd1 (dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res) p.1) ∧
      (LkTwoZoneExtInv rt p.2 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆ F1) m1 ∧
      (p.1 ≠ 0#64 → LiveExprIn p.2 p.1 (f st.topOff (.bvar i)))) ?_ ?_
  · rintro _ ⟨r, H'⟩ m1 ⟨hle1, hSt1, hm1, hr⟩
    refine wp_fwd_join_d fun Jb2 hJb2 => ?_
    simp only [wp_let_cmp_eq, wp_jnz, wp_jump, Arg.val_var, Arg.val_imm, vals_cons, vals_nil,
      cast_eq, liftCmp, evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, ne_eq]
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hSt1
      have hinv1 : LkRcDfsLoopInv M H0 R0 ext0 crawCap e0 f
          { st with res := r, oom := 1#32, H := H' } := by
        rcases hinv with ⟨h0, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
          _, hle2, _⟩
        have hRcO : dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res =
            dfsTotalRc R0 st.cb st.frames 1#32 st.hasRes r := by
          funext q; unfold dfsTotalRc
          simp only [hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
            show (1#32 : BitVec 32) ≠ 0#32 by decide, and_false, ↓reduceIte]
        have hcb' : lkRepCacheWfOn st.cb st.ext H' f := by
          rcases h5 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
          exact ⟨a1, a2, a3, a4, a5, a6, a7, fun ent hE hk =>
            let ⟨e, hK, hV⟩ := a8 ent hE hk; ⟨e, liveExprIn_mono hle1 hK, liveExprIn_mono hle1 hV⟩⟩
        exact ⟨h0.trans hle1.to_on, hRcO ▸ hSt1, h1, h2, h3, h4, hcb', h6, h7, h8, h9, h10, h11,
          h12, h13, h14, Or.inr rfl, hle2, fun h => by cases h⟩
      exact jnz_p hr0 (hJb2 (st.hasRes, 1#32, ()) m1 (by
        dsimp only [wp, vals, Arg.val]
        exact hJd3 { st with res := r, oom := 1#32, H := H' } m1
          (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]; simp) hinv1
          (by unfold LkRcDfsLoopMem; dsimp only [F1] at hm1; fperm hm1) rfl))
    · rw [ite_eq_right hr0] at hSt1; refine jnz_np hr0 ?_
      exact hJb2 (1#32, st.oom, ()) m1 (by
        dsimp only [wp, vals, Arg.val]
        exact hJd3 { st with hasRes := 1#32, res := r, H := H' } m1
          (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]
              have := lkExprDfsWork_ge2 st.topE; simp; omega)
          (dfs_inv_set_res hinv hoom0 hhr0 hle1 hSt1 (by rw [he]; exact hr hr0))
          (by unfold LkRcDfsLoopMem; dsimp only [F1] at hm1; fperm hm1) rfl)
  · intro Jb hJb
    have hiv : (ip >>> (1 : BitVec 64)).toNat = i := by change (lkUnbox ip).toNat = i; exact hunb
    have hbvarEq := lkShiftBVarFn_bvar_d hd hsd hleI
    have hoomJ := hJb (0#64, st.H) m
      ⟨LkHeapLe.refl st.H, by rw [ite_eq_left rfl]; exact hinv.2.1,
        by unfold LkRcDfsLoopMem at hm; dsimp only [F1]; fperm hm, fun h => absurd rfl h⟩
    have hmk : ∀ (Jr : Cont [i64]) (v : BitVec 64) (idx : Nat),
        (∀ x ml, Jb x ml → Jr x ml) → v = BitVec.ofNat 64 idx → idx < lkExprMaxBvr →
        .bvar idx = f st.topOff (.bvar i) →
        wp Γ Q X (.call "lk_box" (as := [i64]) (bs := [i64]) (.var v, ()) fun pb =>
          .call "lk_expr_mk_bvar" (as := [i64, i64]) (bs := [i64]) (.var rt, .var pb.fst, ())
            fun pr => .jump Jr (.var pr.fst, ())) m := by
      intro Jr v idx hJr hv hidx hfeq
      apply wp_call_of_spec; apply env.hBox; dsimp only [vals, Arg.val, lkBoxSpec]
      apply wp_call_of_spec; apply env.hMkBVar; dsimp only [vals, Arg.val]
      refine dfs_mk_bvar_box_ok hinv.2.1 hv hidx hm_w fun r H' m1 hle1 hSt1 hm1 hr => ?_
      exact hJr _ m1 (hJb (r, H') m1 ⟨hle1, hSt1, by fperm hm1, fun h => hfeq ▸ hr h⟩)
    simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm, cast_eq, liftCmp, evalBits_ne_bne,
      bne_iff_ne, bne_eq_false_iff_eq, ne_eq]
    by_cases hl : isL = 0#32
    · refine ⟨fun h => absurd hl h, fun _ => wp_fwd_join_d fun Jr hJr => ?_⟩
      simp only [wp_let_cmp_eq, wp_let_sub_eq, wp_let_add_eq, wp_jnz, wp_jump, Arg.val_var,
        Arg.val_imm, lift2]
      by_cases hdBig : (1048575#64 : BitVec 64).ule d = true
      · exact jnz_t hdBig (hJr _ m (by dsimp only [wp, vals, Arg.val]; exact hoomJ))
      · have hdSm := Bool.eq_false_iff.mpr hdBig
        have hdLt : d.toNat < lkExprMaxBvr := by
          unfold BitVec.ule at hdSm; unfold lkExprMaxBvr; simp at hdSm; omega
        refine jnz_f hdSm ?_
        have hsubN : (1048575#64 - d).toNat = lkExprMaxBvr - d.toNat := by
          rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def]; unfold lkExprMaxBvr at hdLt; change d.toNat ≤ 1048575; omega)]; rfl
        by_cases hiBig : (1048575#64 - d).ule (ip >>> (1 : BitVec 64)) = true
        · exact jnz_t hiBig (hJr _ m (by dsimp only [wp, vals, Arg.val]; exact hoomJ))
        · have hiOk := Bool.eq_false_iff.mpr hiBig
          have hsumLt : i + d.toNat < lkExprMaxBvr := by
            unfold BitVec.ule at hiOk; rw [hsubN, hiv] at hiOk; simp at hiOk; omega
          exact jnz_f hiOk (hmk Jr _ (i + d.toNat)
            (fun _ ml h => hJr _ ml (by dsimp only [wp, vals, Arg.val]; exact h)) (by
            apply BitVec.eq_of_toNat_eq; change ((ip >>> (1 : BitVec 64)) + d).toNat = _
            rw [BitVec.toNat_add, hiv, BitVec.toNat_ofNat]) hsumLt
            (by dsimp only [f]; rw [← hoffEq, hbvarEq, ite_eq_left hl]))
    · refine ⟨fun _ => wp_fwd_join_d fun Jr hJr => ?_, fun h => absurd h hl⟩
      simp only [wp_let_cmp_eq, wp_let_sub_eq, wp_jnz, wp_jump, Arg.val_var, Arg.val_imm, lift2]
      by_cases hlt : (ip >>> (1 : BitVec 64)).ult d = true
      · exact jnz_t hlt (hJr _ m (by dsimp only [wp, vals, Arg.val]; exact hoomJ))
      · have hge := Bool.eq_false_iff.mpr hlt
        have hdLeI : d.toNat ≤ i := by unfold BitVec.ult at hge; rw [hiv] at hge; simp at hge; omega
        refine jnz_f hge ?_
        by_cases hbig : (1048575#64 : BitVec 64).ule ((ip >>> (1 : BitVec 64)) - d) = true
        · exact jnz_t hbig (hJr _ m (by dsimp only [wp, vals, Arg.val]; exact hoomJ))
        · exact jnz_f (Bool.eq_false_iff.mpr hbig) (hmk Jr _ (i - d.toNat)
            (fun _ ml h => hJr _ ml (by dsimp only [wp, vals, Arg.val]; exact h))
            (by apply BitVec.eq_of_toNat_eq; change ((ip >>> (1 : BitVec 64)) - d).toNat = _
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hiv]; exact hdLeI), hiv,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hiLt; omega)])
            (by omega) (by dsimp only [f]; rw [← hoffEq, hbvarEq, ite_eq_right hl]))

private theorem dfsFramesWords_len_i (frames : List LkRcDfsFrame) :
    (dfsFramesWords frames).length = 5 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    simp only [dfsFramesWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkRcDfsFrame.words, List.length_nil] at ih ⊢; omega

private theorem dfs_inst_bvar_leaf_wp {Γ : Env} {rt e0p start n subst craw sraw : BitVec 64}
    {rev : BitVec 32} {M M' : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap}
    {crawCap i : Nat} {e0 : LkExpr} {ss : List LkExpr} {ps : List (BitVec 64)}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {B L Jc : Cont DfsLoopTs} {Jd3 : Cont DfsDescTs} {st : LkRcDfsSt craw} {s1 : BitVec 64}
    {m : Mem 64} (env : LkRcDfsEnv Γ)
    (hLift : Γ.Has "lk_expr_lift_loose_bvars" lkExprLiftLooseBVarsRcSpec)
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 (array64 subst ps ⋆ F))
    (hsubR : LkExprListLiveBvr H0 R0 ss ps) (hnLen : ss.length = n.toNat)
    (hfit8 : 8 * ps.length < 2 ^ 64) (hsubNe : ss ≠ [])
    (hinv : LkRcDfsLoopInv M' H0 R0 ext0 crawCap e0 (lkInstFromFn start ss rev) st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (he : st.topE = .bvar i)
    (hs1Eq : s1.toNat = start.toNat + st.off.toNat) (hleI : start.toNat + st.off.toNat ≤ i)
    (hm : LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ (array64 subst ps ⋆ F)) st m)
    (hJd3 : DfsDescContOk M' H0 R0 ext0 crawCap e0 (lkInstFromFn start ss rev) rt
      (region (craw + 408#64) (crawCap - 408) ⋆ (array64 subst ps ⋆ F)) st Jd3) :
    wp Γ Q X (instLoopRootD rt e0p start n subst rev craw sraw |> kGrpED B |> kGrpB0D L st.proj
      |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jc
      |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD
      |> kGrpB0D (ts := [i64]) (fun _ _ => True) (s1, ())
      |> kGrpED (ts := DfsDescTs) (fun _ _ => True) |> kCallD (bs := [i64]) (0#64, ()) |> kFD
      |> kGrpB0D (ts := [i64]) (fun _ _ => True) (0#64, ())
      |> kGrpED (ts := DfsDescTs) (fun _ _ => True) |> kFD
      |> kCallD (bs := [i32]) (lkExprTag st.topE, ()) |> kGrpED Jd3
      |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD) m := by
  let Fa := array64 subst ps ⋆ F
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ Fa
  let f := lkInstFromFn start ss rev
  have hinvFull := hinv
  rcases hinv with ⟨hle0, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hle2, hok⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0; obtain ⟨hcur0, hcurR0, hoffEq⟩ := hhr0Ok hhr0
  have hcurH := liveExprIn_mono_on hle0 (heapClosed_reach H0 _) hcurR0 hcur0
  rw [he] at hcurH
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆ F1))
      m := by
    unfold LkRcDfsLoopMem at hm; dsimp only [F1, Fa]; fperm hm
  have hbsLen : (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail).length = st.stkCap := by
    rw [List.length_append, bytes64_length, dfsFramesWords_len_i, List.length_reverse]; omega
  have hFrFull : LkExtFramed st.ext (st.cb.mem ⋆
      bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆ F1) :=
    fun p c hp m' hm' => lkExtFramed_dfs_full hFr0 (by omega) hbsLen hstkCraw hbase hcbWf p c hp
      m' (by dsimp only [F1, Fa] at hm'; fperm hm')
  dsimp only [instLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED, kGrpB0D, kGrpED,
    lk_expr_instantiate_from_body, Blocks.get, LkRcDfsSt.proj]
  apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
  refine tz_expr_bvar_idx_ok hSt hcurH hm_w fun ip hunb hiLt => ?_; fsimp [wpU]
  let Rcur := dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res
  refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap) Prod.fst
    (fun p m1 => LkHeapLeOn (HeapReach st.H (rcSupp Rcur)) st.H p.2 ∧
      LkAlgRcState M' p.2 (if p.1 = 0#64 then Rcur else rcAdd1 Rcur p.1) ∧
      (LkTwoZoneExtInv rt p.2 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆ F1) m1 ∧
      (p.1 ≠ 0#64 → LiveExprIn p.2 p.1 (f st.topOff (.bvar i)))) ?_ ?_
  · rintro _ ⟨r, H'⟩ m1 ⟨hle1, hSt1, hm1, hr⟩
    have hle01 := dfs_trans_le0 hSt0 hle0 (fun q => by dsimp only [Rcur, dfsTotalRc]; omega) hle1
    have hcb' : lkRepCacheWfOn st.cb st.ext H' f :=
      lkRepCacheWfOn_mono_on (R := R0)
        (hle1.anti (heapReach_mono_root fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [Rcur, dfsTotalRc] at hq ⊢; omega))
        (fun ent hE hk => heapReach_of_heapLeOn (dfs_fpR0 hSt0) hle0
          (fun _ h => TwoZoneReach.root h) ent.key (hcbKeys ent hE hk)) hcbWf
    refine wp_fwd_join_d fun Jb2 hJb2 => ?_
    simp only [wp_let_cmp_eq, wp_jnz, wp_jump, Arg.val_var, Arg.val_imm, vals_cons, vals_nil,
      cast_eq, liftCmp, evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, ne_eq]
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hSt1
      have hRcO : Rcur = dfsTotalRc R0 st.cb st.frames 1#32 st.hasRes r := by
        funext q; dsimp only [Rcur]; unfold dfsTotalRc
        simp only [hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
          show (1#32 : BitVec 32) ≠ 0#32 by decide, and_false, ↓reduceIte]
      exact jnz_p hr0 (hJb2 (st.hasRes, 1#32, ()) m1 (by
        dsimp only [wp, vals, Arg.val]
        exact hJd3 { st with res := r, oom := 1#32, H := H' } m1
          (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]; simp)
          ⟨hle01, hRcO ▸ hSt1, hstk0, hstkCraw, hstkNone, hbase, hcb', hcbKeys, hflen, htopLe,
            hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, Or.inr rfl, hle2,
            fun h => by cases h⟩
          (by unfold LkRcDfsLoopMem; dsimp only [F1, Fa] at hm1; fperm hm1) rfl))
    · rw [ite_eq_right hr0] at hSt1; refine jnz_np hr0 ?_
      have hRc1 : rcAdd1 Rcur r = dfsTotalRc R0 st.cb st.frames st.oom 1#32 r := by
        funext q; dsimp only [Rcur]; unfold dfsTotalRc
        simp only [hoom0, hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide, and_false, and_true,
          ↓reduceIte, rcAdd1, rcUnit]; omega
      have hfrs' := dfsFramesOk_mono (Rbase := fun q => R0 q + lkRepSlotRc st.cb.slots q)
        (hle1.anti (heapReach_mono_root fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [Rcur, dfsTotalRc] at hq ⊢; omega)) hfrs
      exact hJb2 (1#32, st.oom, ()) m1 (by
        dsimp only [wp, vals, Arg.val]
        exact hJd3 { st with hasRes := 1#32, res := r, H := H' } m1
          (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]
              have := lkExprDfsWork_ge2 st.topE; simp; omega)
          ⟨hle01, hRc1 ▸ hSt1, hstk0, hstkCraw, hstkNone, hbase, hcb', hcbKeys, hflen, htopLe,
            hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, Or.inl hoom0, hle2,
            fun _ => ⟨Or.inr rfl, hfrs', (fun h => by cases h), fun _ => by rw [he]; exact hr hr0⟩⟩
          (by unfold LkRcDfsLoopMem; dsimp only [F1, Fa] at hm1; fperm hm1) rfl)
  · intro Jb hJb
    have hiv : (ip >>> (1 : BitVec 64)).toNat = i := by change (lkUnbox ip).toNat = i; exact hunb
    have hrelTN : ((ip >>> (1 : BitVec 64)) - s1).toNat = i - (start.toNat + st.off.toNat) := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hiv, hs1Eq]; exact hleI), hiv, hs1Eq]
    have hpsLen : ps.length = n.toNat := (lkExprListLiveBvr_len hsubR).symm.trans hnLen
    simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var]
    by_cases hltN : ((ip >>> (1 : BitVec 64)) - s1).ult n = true
    · refine jnz_t hltN ?_
      have hrelLt : i - (start.toNat + st.off.toNat) < ss.length := by
        unfold BitVec.ult at hltN; rw [hrelTN] at hltN; simp at hltN; omega
      refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun idxBv ml => m = ml ∧
        idxBv.toNat = (if rev != 0#32 then ss.length - 1 - (i - (start.toNat + st.off.toNat))
          else i - (start.toNat + st.off.toNat)) ∧ idxBv.toNat < ss.length) ?_ ?_
      · rintro _ idxBv _ ⟨rfl, hidxEq, hidxLt⟩; dsimp only [Blocks.get, id]
        apply FC.Head.head_wp_mul rfl rfl; apply FC.Head.head_wp_add rfl rfl
        rw [wp_load]; dsimp only [Arg.val]
        have hld : loadVal m i64 (subst + idxBv * 8#64) = some (ps[idxBv.toNat]'(by omega)) := by
          rw [bv64_mul8_d]
          exact loadVal_array64_at_d (p := subst) (xs := ps) (by omega) hfit8
            (by unfold LkRcDfsLoopMem at hm; fperm hm)
        refine ⟨_, hld, wp_fwd_join_d fun JbL hJbL => ?_⟩
        apply FC.Head.head_wp_cmp_ugt rfl rfl
        obtain ⟨hsv0, hsvB, hsvR0⟩ := lkExprListLiveBvr_get hsubR hidxLt (by omega)
        have hsvH := liveExprIn_mono_on hle0 (heapClosed_reach H0 _) hsvR0 hsv0
        have hsvR : HeapReach st.H (rcSupp Rcur) (ps[idxBv.toNat]'(by omega)) :=
          heapReach_mono_root (fun q hq => by
            unfold rcSupp at hq ⊢; dsimp only [Rcur, dfsTotalRc]; omega)
            _ (heapReach_of_heapLeOn (dfs_fpR0 hSt0) hle0 (fun _ h => TwoZoneReach.root h) _ hsvR0)
        have hfEq := lkInstFromFn_bvar_lt_d (rev := rev) hsubNe hleI hrelLt hidxEq hidxLt
        by_cases hoffPos : (0#64 : BitVec 64).ult st.off = true
        · refine jnz_t hoffPos ?_
          have hoffNe0 : st.off.toNat ≠ 0 := by unfold BitVec.ult at hoffPos; simp at hoffPos; omega
          apply wp_call_of_spec; apply hLift; dsimp only [vals, Arg.val, lkExprLiftLooseBVarsRcSpec]
          refine ⟨M', st.H, Rcur, st.ext, ss[idxBv.toNat]'hidxLt, _, hFrFull, hSt, hsvH, hsvB,
            hsvR, hm_w, fun r H' m1 hle1 hSt1 hm1 hr => ?_⟩
          refine hJbL (r, ()) m1 (by
            dsimp only [wp, vals, Arg.val]
            refine hJb (r, H') m1 ⟨hle1, hSt1, by fperm hm1, fun hr0 => ?_⟩
            dsimp only [f]; rw [← hoffEq, hfEq, ite_eq_right hoffNe0]; exact hr hr0)
        · refine jnz_f (Bool.eq_false_iff.mpr hoffPos) ?_
          have hoff0 : st.off.toNat = 0 := by
            have := Bool.eq_false_iff.mpr hoffPos; unfold BitVec.ult at this; simp at this; omega
          apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
          refine lkAlgRc_inc hSt (liveExprIn_liveObjAt hsvH) hm_w fun m1 hle1 hSt1 hm1 => ?_
          have hsvNe0 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hsvH).1
          refine hJbL (ps[idxBv.toNat]'(by omega), ()) m1 (by
            dsimp only [wp, vals, Arg.val]
            refine hJb (ps[idxBv.toNat]'(by omega), st.H.incAtN _ 1) m1
              ⟨hle1.to_on, by rw [ite_eq_right hsvNe0]; exact hSt1, by fperm hm1, fun _ => ?_⟩
            dsimp only [f]; rw [← hoffEq, hfEq, ite_eq_left hoff0]; exact liveExprIn_mono hle1 hsvH)
      · intro Jidx hJidx
        simp only [wp_let_cmp_eq, wp_jnz, wp_let_sub_eq, wp_jump, Arg.val_var, Arg.val_imm,
          vals_cons, vals_nil, lift2, cast_eq, liftCmp, evalBits_ne_bne, bne_iff_ne,
          bne_eq_false_iff_eq, ne_eq]
        by_cases hrev : rev = 0#32
        · refine ⟨fun h => absurd hrev h, fun _ =>
            hJidx ((ip >>> (1 : BitVec 64)) - s1) m ⟨rfl, ?_, by rw [hrelTN]; exact hrelLt⟩⟩
          rw [hrelTN, show (rev != 0#32) = false by simp [hrev]]; simp
        · refine ⟨fun _ => hJidx ((n - 1#64) - ((ip >>> (1 : BitVec 64)) - s1)) m
            ⟨rfl, ?_, ?_⟩, fun h => absurd h hrev⟩
          · have h1 : (n - 1#64).toNat = ss.length - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ n.toNat; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, hrelTN]; omega), h1, hrelTN,
              show (rev != 0#32) = true by simp [hrev]]; simp
          · have h1 : (n - 1#64).toNat = ss.length - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ n.toNat; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1, hrelTN]; omega), h1, hrelTN]
            omega
    · have hgeN := Bool.eq_false_iff.mpr hltN
      have hrelGe : ss.length ≤ i - (start.toNat + st.off.toNat) := by
        unfold BitVec.ult at hgeN; rw [hrelTN] at hgeN; simp at hgeN; omega
      refine jnz_f hgeN (wp_fwd_join_d fun Jb3 hJb3 => ?_)
      simp only [wp_let_cmp_eq, wp_let_sub_eq, wp_jnz, wp_jump, Arg.val_var, Arg.val_imm, lift2]
      have hoomJ := hJb3 (0#64, ()) m (by
        dsimp only [wp, vals, Arg.val]
        exact hJb (0#64, st.H) m
          ⟨LkHeapLeOn.refl _ st.H, by rw [ite_eq_left rfl]; exact hSt,
            by unfold LkRcDfsLoopMem at hm; dsimp only [F1, Fa]; fperm hm, fun h => absurd rfl h⟩)
      by_cases hltI : (ip >>> (1 : BitVec 64)).ult n = true
      · exact jnz_t hltI hoomJ
      · have hgeI := Bool.eq_false_iff.mpr hltI
        have hnLeI : n.toNat ≤ i := by
          unfold BitVec.ult at hgeI; rw [hiv] at hgeI; simp at hgeI; omega
        refine jnz_f hgeI ?_
        by_cases hbig : (1048575#64 : BitVec 64).ule ((ip >>> (1 : BitVec 64)) - n) = true
        · exact jnz_t hbig hoomJ
        · refine jnz_f (Bool.eq_false_iff.mpr hbig) ?_
          apply wp_call_of_spec; apply env.hBox; dsimp only [vals, Arg.val, lkBoxSpec]
          apply wp_call_of_spec; apply env.hMkBVar; dsimp only [vals, Arg.val]
          have hsubEq : (ip >>> (1 : BitVec 64)) - n = BitVec.ofNat 64 (i - ss.length) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hiv]; exact hnLeI), hiv,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hiLt; omega), hnLen]
          refine dfs_mk_bvar_box_ok hSt hsubEq (by omega) hm_w fun r H' m1 hle1 hSt1 hm1 hr => ?_
          have hfGe := lkInstFromFn_bvar_ge_d (rev := rev) hsubNe hleI hrelGe
          exact hJb3 (r, ()) m1 (by
            dsimp only [wp, vals, Arg.val]
            exact hJb (r, H') m1 ⟨hle1.to_on, hSt1, by fperm hm1,
              fun hr0 => by dsimp only [f]; rw [← hoffEq, hfGe]; exact hr hr0⟩)

public section

theorem lk_expr_shift_loose_bvars_core_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec) :
    ∀ xs m Q X, lkExprShiftLooseBVarsCoreRcSpec xs m Q X →
      Func.wp Γ lk_expr_shift_loose_bvars_core.body xs m Q X := by
  have env : LkRcDfsEnv Γ := ⟨hRealloc, hFree, hBox, hTag, hInc, hDec, hGet, hBvr, hMkBVar,
    hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor, hUpdLet, hUpdMd, hUpdProj⟩
  dsimp [lk_expr_shift_loose_bvars_core]; rintro ⟨rt, e0p, s, d, isL, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext0, e0, F, hFr0, hSt0, he0, hb0, hRe0, hm0, hQ0⟩
  unfold Func.wp lk_expr_shift_loose_bvars_core_body; let f := lkShiftBVarFn s d isL
  have hscRet : f 0 e0 = e0 → wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var e0p, ())
      fun _ => .ret (.var e0p, ())) m0 := fun heq => by
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkAlgRc_inc hSt0 (liveExprIn_liveObjAt he0) hm0 fun m1 hle1 hSt1 hm1 => ?_
    have he0Ne := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he0).1
    exact hQ0 e0p _ m1 hle1.to_on (by rw [ite_eq_right he0Ne]; exact hSt1) hm1
      fun _ => by dsimp only [f] at heq; rw [heq]; exact liveExprIn_mono hle1 he0
  fsimp [wpU]; by_cases hd0 : d = 0#64
  · exact jnz_p hd0 (hscRet (by subst hd0; exact lkShiftBVarFn_d0_d s isL e0))
  · have hdNe : d.toNat ≠ 0 := fun h => hd0 (BitVec.eq_of_toNat_eq h)
    refine jnz_np hd0 (wp_join_state0 (α := Unit)
      (fun _ ml => m0 = ml ∧ (isL ≠ 0#32 → d.toNat ≤ s.toNat)) ?_ ?_)
    · rintro _ _ _ ⟨rfl, hsd⟩
      apply wp_call_of_spec; apply hBvr; dsimp only [vals, Arg.val]
      refine tz_expr_bvr_ok hSt0 he0 hm0 ?_; fsimp [wpU]; rw [bv64_bvr_ule_d]
      by_cases hle : lkDataLooseBVarRange e0.data ≤ s.toNat
      · exact jnz_t (decide_eq_true hle)
          (hscRet (lkShiftBVarFn_range_sc_d hb0 (by simpa using hle)))
      · refine jnz_f (decide_eq_false hle) ?_
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_malloc_buf hm0 fun craw m1 hresC => ?_
        rcases hresC with ⟨rfl, hm1⟩ |
          ⟨crawCap, hcraw0, _, hcrawLe, _, _, _, hcrawFit, hcrawNone, _, hm1⟩
        · fsimp [wpU]
          exact jnz_p rfl (hQ0 0#64 H0 m1 (LkHeapLeOn.refl _ H0)
            (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h)
        · fsimp [wpU]; refine jnz_np hcraw0 ?_
          have hcrawLe' : 408 ≤ crawCap := by simpa using hcrawLe
          have hcrawLt : crawCap < 2 ^ 64 := by omega
          rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)] at hm1
          let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
          apply wp_call_of_spec; apply hRepInit; dsimp only [vals, Arg.val]
          refine lkRepCacheBuf_rc_init (ext := ext0.insert craw crawCap) (H := H0) (f := f)
            hcraw0 (by fperm hm1) fun cb0 hcb0Es hcb0Rc hcb0K0 hcb0Wf m2 hm2 => ?_
          apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_malloc_buf (F := cb0.mem ⋆ F1) (by fperm hm2) fun sraw m3 hresS => ?_
          rcases hresS with ⟨rfl, hm3⟩ |
            ⟨stkCap, hsraw0, _, hstkLe, _, _, _, hstkFit, hstkNone1, _, hm3⟩
          · fsimp [wpU]; refine jnz_p rfl ?_
            have hStCb0 : LkAlgRcState M H0 (fun q => R0 q + lkRepSlotRc cb0.slots q) := by
              have : (fun q => R0 q + lkRepSlotRc cb0.slots q) = R0 := by
                funext q; rw [hcb0Rc q]; omega
              exact this.symm ▸ hSt0
            have hFrDes0 : LkExtFramed (if cb0.es = craw then ext0.insert craw crawCap
                else (ext0.insert craw crawCap).erase cb0.es) (region craw 408 ⋆ F1) := by
              rw [ite_eq_left hcb0Es]
              exact fun p c hp m' hm' => lkExtFramed_dfs_craw_only hFr0 p c hp m'
                (by dsimp only [F1] at hm'; fperm hm')
            apply wp_call_of_spec; apply hRepDes; dsimp only [vals, Arg.val]
            refine lkRepCacheBuf_rc_destroy hFrDes0 hStCb0 hcb0Wf (by fperm hm3)
              fun H4 m4 hle04 hSt4 hm4 => ?_
            rw [ite_eq_left hcb0Es] at hm4
            have hregC : (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext0.insert craw crawCap) ⋆
                region craw crawCap ⋆ F) m4 := by
              rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)]
              dsimp only [F1] at hm4; fperm hm4
            have hFrC : LkExtFramed ((ext0.insert craw crawCap).erase craw) F := by
              rw [allocMap_er_ins_d hcrawNone]; exact hFr0
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
            refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self _ _ _) hFrC hregC
              fun m5 hm5 => ?_
            rw [allocMap_er_ins_d hcrawNone] at hm5
            exact hQ0 0#64 H4 m5 hle04 (by rw [ite_eq_left rfl]; exact hSt4) hm5
              fun h => absurd rfl h
          · fsimp [wpU]; refine jnz_np hsraw0 ?_
            have hsrawCraw : sraw ≠ craw := fun h => by
              subst h; unfold AllocMap.insert at hstkNone1; simp at hstkNone1
            have hsrawNone0 : ext0 sraw = none := by
              unfold AllocMap.insert at hstkNone1; rwa [ite_eq_right hsrawCraw] at hstkNone1
            obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack (by fperm hm3 :
              (region sraw stkCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty _ ⋆ cb0.mem ⋆ F1)) m3)
            let st0 : LkRcDfsSt craw :=
              ⟨32#64, sraw, 0#64, e0p, 0#64, 0#32, 0#64, 0#32, H0,
                (ext0.insert craw crawCap).insert sraw stkCap, cb0, stkCap, [], bs0, e0, 0⟩
            refine wp_while_record_break (brkTs := DfsLoopTs) (lpTs := DfsLoopTs)
              (β := LkRcDfsSt craw) (α := LkRcDfsSt craw)
              LkRcDfsSt.proj (LkRcDfsBrkInv M H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1)
              LkRcDfsSt.proj LkRcDfsSt.meas
              (LkRcDfsLoopInv M H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1) emp
              (fun B bst ml hbrk hml => by
                rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
                have h := dfs_after_loop_wp (B := B) (X := X) env hSt0 hFr0 hcraw0 hcrawNone
                  hcrawLe' hcrawLt hQ0 hbrk hml
                dsimp only [dfsAfterExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                  kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                  LkRcDfsSt.proj] at h
                exact h)
              (fun B L stL ml hB ih hinvL hml => by
                rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
                apply FC.Head.head_wp_cmp_eq rfl rfl
                rcases hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
                · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_join_state (ts := DfsLoopTs)
                    (α := LkRcDfsSt craw) LkRcDfsSt.proj
                    (fun st' m' => st'.meas < stL.meas ∧
                      LkRcDfsLoopInv M H0 R0 ext0 crawCap e0 f st' ∧ LkRcDfsLoopMem rt F1 st' m')
                    (fun _ st' m' ⟨hmt, hi', hm'⟩ => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                    fun Jc hJc => ?_)
                  apply FC.Head.head_wp_cmp_eq rfl rfl
                  rcases (hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).1 with hhr0 | hhr1
                  · refine jnz_t (beq_iff_eq.mpr hhr0) ?_
                    obtain ⟨_, hfrs, hhr0Ok, _⟩ :=
                      hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
                    obtain ⟨hcur0, hcurR0, hoffEq⟩ := hhr0Ok hhr0
                    have hcurH := liveExprIn_mono_on hinvL.1 (heapClosed_reach H0 _) hcurR0 hcur0
                    have htopB := dfsFramesOk_topE_bvr hb0 hfrs
                    have hoffLe : stL.off.toNat ≤ stL.frames.length :=
                      hoffEq ▸ dfsFramesOk_off_le hfrs
                    have hoff32 : (stL.off.setWidth 32).toNat = stL.off.toNat :=
                      bv64_sw32_d (by have := hinvL.2.2.2.2.2.2.2.2.1
                                      have := hinvL.2.2.2.2.2.2.2.2.2.1
                                      have := hinvL.2.2.2.2.2.2.2.2.2.2.2.1; omega)
                    have hml_w : (LkTwoZoneExtInv rt stL.H LkPersistMap.empty stL.ext ⋆
                        (stL.cb.mem ⋆ bytes stL.stk
                          (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆ F1)) ml := by
                      unfold LkRcDfsLoopMem at hml; fperm hml
                    refine wp_join_state1 (t := i64) (α := BitVec 64) id
                      (fun curS m1 => ml = m1 ∧
                        (lkDataLooseBVarRange stL.topE.data ≤ curS.toNat →
                          lkDataLooseBVarRange stL.topE.data ≤ s.toNat + stL.off.toNat) ∧
                        (curS.toNat < lkDataLooseBVarRange stL.topE.data →
                          curS.toNat = s.toNat + stL.off.toNat)) ?_ ?_
                    · rintro _ curS _ ⟨rfl, hscImp, hltEq⟩; dsimp only [Blocks.get]
                      refine wp_fwd_join_d fun Jd hJd => ?_
                      have hJd' : DfsDescContOk M H0 R0 ext0 crawCap e0 f rt F1 stL Jd :=
                        fun st' m' hmt hi' hm' hoff' => hJd _ m' (by
                          dsimp only [wp, vals, Arg.val]; rw [← hoff']
                          exact hJc st' m' ⟨hmt, hi', hm'⟩)
                      apply wp_call_of_spec; apply hBvr; dsimp only [vals, Arg.val]
                      refine tz_expr_bvr_ok hinvL.2.1 hcurH hml_w ?_
                      fsimp [wpU]; rw [bv64_bvr_ule_d]
                      by_cases hsc : lkDataLooseBVarRange stL.topE.data ≤ curS.toNat
                      · refine jnz_t (decide_eq_true hsc) ?_
                        have heq : f stL.topOff stL.topE = stL.topE := by
                          rw [← hoffEq]; exact lkShiftBVarFn_range_sc_d htopB (hscImp hsc)
                        exact dfs_inc_res_wp env hinvL hoom0 hhr0
                          (by rw [heq]; exact hcurH) hml_w hJd'
                      · have hltBvr : s.toNat + stL.off.toNat <
                            lkDataLooseBVarRange stL.topE.data := by
                          have h1 : curS.toNat < lkDataLooseBVarRange stL.topE.data := by omega
                          rwa [← hltEq h1]
                        refine jnz_f (decide_eq_false hsc) (wp_join_state1 (t := i64)
                          (α := BitVec 64) id (fun hit m1 => ml = m1 ∧
                            (hit = 0#64 ∨ (hit ≠ 0#64 ∧ LiveExprIn stL.H hit
                              (f stL.topOff stL.topE)))) ?_ ?_)
                        · rintro _ hit _ ⟨rfl, hhit⟩
                          refine wp_fwd_join_d fun Jd2 hJd2 => ?_; fsimp [wpU]
                          by_cases hhit0 : hit = 0#64
                          · refine ⟨fun h => absurd hhit0 h, fun _ => ?_⟩
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine tz_expr_tag_ok hinvL.2.1 hcurH hml_w
                              (wp_fwd_join_d fun Jd3 hJd3 => ?_)
                            have hJd3' : DfsDescContOk M H0 R0 ext0 crawCap e0 f rt F1 stL Jd3 :=
                              fun st' m' hmt hi' hm' ho =>
                                hJd3 _ m' (hJd2 _ m' (hJd' st' m' hmt hi' hm' ho))
                            rw [(lkExpr_data_invariant stL.topE htopB).1] at hltBvr
                            have hcases : (∃ i, stL.topE = .bvar i ∧ lkExprTag stL.topE = 0#32 ∧
                                s.toNat + stL.off.toNat ≤ i) ∨
                              (lkExprTag stL.topE ≠ 0#32 ∧ match stL.topE with
                                | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
                                | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
                              cases he : stL.topE <;> rw [he] at hltBvr
                              · exact Or.inl ⟨_, rfl, rfl, by
                                  simp [LkExpr.structLooseBVarRange] at hltBvr; omega⟩
                              all_goals first
                                | (simp [LkExpr.structLooseBVarRange] at hltBvr; done)
                                | exact Or.inr ⟨by dsimp [lkExprTag]; decide, trivial⟩
                            apply FC.Head.head_wp_cmp_eq rfl rfl
                            rcases hcases with ⟨i, he, htag0, hleI⟩ | ⟨htagNe0, hcomp⟩
                            · refine jnz_t (beq_iff_eq.mpr htag0) ?_
                              have h := dfs_shift_bvar_leaf_wp (e0p := e0p) (sraw := sraw)
                                (Q := Q) (X := X) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3) env
                                hdNe hsd hinvL hoom0 hhr0 he hleI hml hJd3'
                              dsimp only [shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                                kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                                LkRcDfsSt.proj] at h
                              exact h
                            · refine jnz_f (beq_false_of_ne htagNe0) ?_
                              have h := dfs_push_wp (Q := Q) (X := X) (B := B) (L := L) (Jc := Jc)
                                (Jd3 := Jd3) env hb0 hinvL hoom0 hhr0 hcomp hml
                                (fun st' m' hmt hi' hm' => ih st' m' hmt hi'
                                  (by rw [sep_emp]; exact hm')) hJd3'
                              dsimp only [dfsPushExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD,
                                kJnzED, kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body,
                                Blocks.get, LkRcDfsSt.proj] at h
                              exact h
                          · exact ⟨fun _ => dfs_inc_res_wp env hinvL hoom0 hhr0
                              (by rcases hhit with h0 | ⟨_, hr⟩; exact absurd h0 hhit0; exact hr)
                              hml_w fun st' m' hmt hi' hm' ho =>
                                hJd2 _ m' (hJd' st' m' hmt hi' hm' ho),
                              fun h => absurd h hhit0⟩
                        · intro Jh hJh; apply wp_call_of_spec; apply hUnsh
                          dsimp only [vals, Arg.val]
                          refine tz_expr_unsh_ok hinvL.2.1 hcurH hml_w fun b hb => ?_; fsimp [wpU]
                          rcases hb with rfl | rfl
                          · refine jnz_p rfl ?_; apply wp_call_of_spec; apply hRepLk
                            dsimp only [vals, Arg.val]
                            refine lkRepCacheBuf_rc_lookup hinvL.2.1.1 hinvL.2.2.2.2.2.2.1 hcurH
                              (by unfold LkRcDfsLoopMem at hml; fperm hml) fun r hr => ?_
                            rw [hoff32, hoffEq] at hr; exact hJh r ml ⟨rfl, hr⟩
                          · exact jnz_np (by decide) (hJh 0#64 ml ⟨rfl, Or.inl rfl⟩)
                    · intro Jcs hJcs; fsimp [wpU]
                      have hmaxSub : (0xFFFFFFFFFFFFFFFF#64 - s).toNat = 2 ^ 64 - 1 - s.toNat := by
                        have := s.isLt
                        rw [BitVec.toNat_sub_of_le (by
                          rw [BitVec.le_def]; change s.toNat ≤ 2^64-1; omega)]
                        rfl
                      by_cases hovf : (0xFFFFFFFFFFFFFFFF#64 - s).ult stL.off = true
                      · have hgt : 2 ^ 64 - 1 - s.toNat < stL.off.toNat := by
                          unfold BitVec.ult at hovf; rw [hmaxSub] at hovf; simpa using hovf
                        have := lkDataLooseBVarRange_lt_d stL.topE.data
                        exact jnz_t hovf (hJcs 0xFFFFFFFFFFFFFFFF#64 ml ⟨rfl, fun _ => by omega,
                          fun hlt => by change 2 ^ 64 - 1 < _ at hlt; omega⟩)
                      · have hno := Bool.eq_false_iff.mpr hovf
                        have hleS : s.toNat + stL.off.toNat < 2 ^ 64 := by
                          unfold BitVec.ult at hno; rw [hmaxSub] at hno; simp at hno; omega
                        have hsum : (s + stL.off).toNat = s.toNat + stL.off.toNat := by
                          rw [BitVec.toNat_add, Nat.mod_eq_of_lt hleS]
                        exact jnz_f hno (hJcs (s + stL.off) ml ⟨rfl, by omega, fun _ => hsum⟩)
                  · refine jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hhr1]; decide) ?_
                    have h := dfs_ascent_wp (Q := Q) (X := X) (B := B) (L := L) (Jc := Jc) (K := 0)
                      env hSt0 hFr0 (Nat.le_refl M) (lkMDataDepth_shift_le s d isL)
                      (fun _ => lkShiftBVarFn_ctors_d hdNe hsd) hinvL hoom0 hhr1 hml
                      (fun bst m' hbk hmb => hB bst m' hbk (by rw [sep_emp]; exact hmb))
                      fun st' m' hmt hi' hm' => hJc st' m' ⟨hmt, hi', hm'⟩
                    dsimp only [dfsAscentExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                      kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                      LkRcDfsSt.proj] at h
                    exact h
                · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hoom1]; decide)
                    (hB stL ml ⟨hinvL, fun h => absurd (hoom1.symm.trans h) (by decide)⟩
                      (by rw [sep_emp]; exact hml)))
              fun _ _ _ hL => hL st0 m3
                ⟨LkHeapLeOn.refl _ H0,
                  by have hRc0 : dfsTotalRc R0 cb0 [] 0#32 0#32 0#64 = R0 := by
                       funext q; unfold dfsTotalRc dfsStackRc; rw [hcb0Rc q]
                       rw [ite_eq_right (fun h => absurd h.2 (by decide))]; omega
                     exact hRc0.symm ▸ hSt0,
                  hsraw0, hsrawCraw, hsrawNone0, by simp [cacheBaseExtD, st0, hcb0Es],
                  by rcases hcb0Wf with ⟨a1, a2, a3, a4, a5, a6, _, a8⟩
                     exact ⟨a1, a2, a3, a4, a5, a6, fun h => absurd hcb0Es h, a8⟩,
                  fun ent hE hk => absurd (hcb0K0 ent hE) hk, rfl,
                  by dsimp only [st0]; decide, by dsimp only [st0]; decide,
                  by dsimp only [st0]; decide,
                  by change 1280 ≤ stkCap at hstkLe; dsimp [st0]; omega,
                  by dsimp only [st0]; omega, hstkFit, by simp [st0, hbs0Len], Or.inl rfl,
                  (fun _ h => by cases h),
                  fun _ => ⟨Or.inl rfl, ⟨rfl, rfl⟩, fun _ => ⟨he0, hRe0, rfl⟩,
                    fun h => by cases h⟩⟩
                (by rw [sep_emp]; unfold LkRcDfsLoopMem; dsimp only [st0, List.reverse_nil,
                  dfsFramesWords, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u)
    · intro J0 hJ0; fsimp [wpU]; by_cases hl : isL = 0#32
      · exact ⟨fun h => absurd hl h, fun _ => hJ0 () m0 ⟨rfl, fun h => absurd hl h⟩⟩
      · refine ⟨fun _ => ?_, fun h => absurd h hl⟩; by_cases hlt : s.ult d = true
        · exact jnz_t hlt (hscRet (by
            dsimp only [f]; unfold lkShiftBVarFn; rw [ite_eq_right hl]
            exact lowerLooseBVarsPure_shortCircuit e0 s.toNat d.toNat
              (Or.inr (Or.inr (by unfold BitVec.ult at hlt; simpa using hlt)))))
        · have hge := Bool.eq_false_iff.mpr hlt
          exact jnz_f hge (hJ0 () m0 ⟨rfl, fun _ => by
            unfold BitVec.ult at hge; simp at hge; omega⟩)

theorem lk_expr_lift_loose_bvars_rc_wp (Γ : Env)
    (hCore : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreRcSpec) :
    ∀ xs m Q X, lkExprLiftLooseBVarsRcSpec xs m Q X →
      Func.wp Γ lk_expr_lift_loose_bvars.body xs m Q X := by
  dsimp [lk_expr_lift_loose_bvars]; rintro ⟨rt, ep, s, d, ⟨⟩⟩ m Q X
    ⟨M, H, R, ext, e, F, hFr, hSt, he, hb, hRe, hm, hQ⟩
  unfold Func.wp lk_expr_lift_loose_bvars_body
  apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkExprShiftLooseBVarsCoreRcSpec]
  exact ⟨M, H, R, ext, e, F, hFr, hSt, he, hb, hRe, hm, fun r H' m' hle hSt' hm' hr =>
    hQ r H' m' hle hSt' hm'
      (by simpa [lkShiftBVarFn, show (0 : BitVec 32) = 0#32 from rfl] using hr)⟩

theorem lk_expr_instantiate_from_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hLift : Γ.Has "lk_expr_lift_loose_bvars" lkExprLiftLooseBVarsRcSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec) :
    ∀ xs m Q X, lkExprInstantiateFromRcSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_from.body xs m Q X := by
  have env : LkRcDfsEnv Γ := ⟨hRealloc, hFree, hBox, hTag, hInc, hDec, hGet, hBvr, hMkBVar,
    hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor, hUpdLet, hUpdMd, hUpdProj⟩
  dsimp [lk_expr_instantiate_from]; rintro ⟨rt, e0p, start, n, subst, rev, ⟨⟩⟩ m0 Q X
    ⟨M, M', H0, R0, ext0, e0, ss, ps, F, hM', hFr0, hSt0, he0, hb0, hRe0, hsubR, hnLen, hfit8,
     hm0, hQ0⟩
  unfold Func.wp lk_expr_instantiate_from_body
  let f := lkInstFromFn start ss rev; let Fa := array64 subst ps ⋆ F
  have hSt0' : LkAlgRcState M' H0 R0 := lkAlgRcState_mono_M (by omega) hSt0
  have hQ0' : ∀ r H' m', LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      LkAlgRcState M' H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ Fa) m' →
      (r ≠ 0#64 → LiveExprIn H' r (f 0 e0)) → Q (r, ()) m' := fun r H' m' hle hSt' hm' hr =>
    hQ0 r H' m' hle hSt' (by dsimp only [Fa] at hm'; fperm hm') hr
  refine wp_join_state0 (α := Unit) (fun _ ml => m0 = ml ∧ f 0 e0 = e0) (fun _ _ _ ⟨hEq, hfeq⟩ => by
    subst hEq; apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkAlgRc_inc hSt0' (liveExprIn_liveObjAt he0) (by fperm hm0)
      fun m1 hle1 hSt1 hm1 => ?_
    have he0Ne := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he0).1
    exact hQ0' e0p _ m1 hle1.to_on (by rw [ite_eq_right he0Ne]; exact hSt1) hm1
      fun _ => by rw [hfeq]; exact liveExprIn_mono hle1 he0) fun Jsc hJsc => ?_
  fsimp [wpU]; by_cases hn0 : n = 0#64
  · refine jnz_p hn0 (hJsc () m0 ⟨rfl, ?_⟩)
    have hnil : ss = [] := List.eq_nil_of_length_eq_zero (by rw [hnLen, hn0]; rfl)
    exact instantiateFromPure_shortCircuit e0 start.toNat 0 ss (rev != 0#32) (Or.inr hnil)
  · have hsubNe : ss ≠ [] := fun h => by
      subst h; simp only [List.length_nil] at hnLen; exact hn0 (BitVec.eq_of_toNat_eq hnLen.symm)
    refine jnz_np hn0 ?_; apply wp_call_of_spec; apply hBvr; dsimp only [vals, Arg.val]
    refine tz_expr_bvr_ok hSt0' he0 (by fperm hm0) ?_
    fsimp [wpU]; rw [bv64_bvr_ule_d]
    by_cases hle : lkDataLooseBVarRange e0.data ≤ start.toNat
    · exact jnz_t (decide_eq_true hle) (hJsc () m0 ⟨rfl,
        instantiateFromPure_data_shortCircuit e0 hb0 start.toNat 0 ss (rev != 0#32)
          (Or.inl (by simpa using hle))⟩)
    · refine jnz_f (decide_eq_false hle) ?_
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_malloc_buf (F := Fa) (by fperm hm0) fun craw m1 hresC => ?_
      rcases hresC with ⟨rfl, hm1⟩ |
        ⟨crawCap, hcraw0, _, hcrawLe, _, _, _, hcrawFit, hcrawNone, _, hm1⟩
      · fsimp [wpU]
        exact jnz_p rfl (hQ0' 0#64 H0 m1 (LkHeapLeOn.refl _ H0)
          (by rw [ite_eq_left rfl]; exact hSt0') hm1 fun h => absurd rfl h)
      · fsimp [wpU]; refine jnz_np hcraw0 ?_
        have hcrawLe' : 408 ≤ crawCap := by simpa using hcrawLe
        have hcrawLt : crawCap < 2 ^ 64 := by omega
        rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)] at hm1
        let F1 := region (craw + 408#64) (crawCap - 408) ⋆ Fa
        apply wp_call_of_spec; apply hRepInit; dsimp only [vals, Arg.val]
        refine lkRepCacheBuf_rc_init (ext := ext0.insert craw crawCap) (H := H0) (f := f)
          hcraw0 (by fperm hm1) fun cb0 hcb0Es hcb0Rc hcb0K0 hcb0Wf m2 hm2 => ?_
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_malloc_buf (F := cb0.mem ⋆ F1) (by fperm hm2) fun sraw m3 hresS => ?_
        rcases hresS with ⟨rfl, hm3⟩ |
          ⟨stkCap, hsraw0, _, hstkLe, _, _, _, hstkFit, hstkNone1, _, hm3⟩
        · fsimp [wpU]; refine jnz_p rfl ?_
          have hStCb0 : LkAlgRcState M' H0 (fun q => R0 q + lkRepSlotRc cb0.slots q) := by
            have : (fun q => R0 q + lkRepSlotRc cb0.slots q) = R0 := by
              funext q; rw [hcb0Rc q]; omega
            exact this.symm ▸ hSt0'
          have hFrDes0 : LkExtFramed (if cb0.es = craw then ext0.insert craw crawCap
              else (ext0.insert craw crawCap).erase cb0.es) (region craw 408 ⋆ F1) := by
            rw [ite_eq_left hcb0Es]
            exact fun p c hp m' hm' => lkExtFramed_dfs_craw_only hFr0 p c hp m'
              (by dsimp only [F1] at hm'; fperm hm')
          apply wp_call_of_spec; apply hRepDes; dsimp only [vals, Arg.val]
          refine lkRepCacheBuf_rc_destroy hFrDes0 hStCb0 hcb0Wf (by fperm hm3)
            fun H4 m4 hle04 hSt4 hm4 => ?_
          rw [ite_eq_left hcb0Es] at hm4
          have hregC : (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext0.insert craw crawCap) ⋆
              region craw crawCap ⋆ Fa) m4 := by
            rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)]
            dsimp only [F1] at hm4; fperm hm4
          have hFrC : LkExtFramed ((ext0.insert craw crawCap).erase craw) Fa := by
            rw [allocMap_er_ins_d hcrawNone]; exact hFr0
          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self _ _ _) hFrC hregC
            fun m5 hm5 => ?_
          rw [allocMap_er_ins_d hcrawNone] at hm5
          exact hQ0' 0#64 H4 m5 hle04 (by rw [ite_eq_left rfl]; exact hSt4) hm5
            fun h => absurd rfl h
        · fsimp [wpU]; refine jnz_np hsraw0 ?_
          have hsrawCraw : sraw ≠ craw := fun h => by
            subst h; unfold AllocMap.insert at hstkNone1; simp at hstkNone1
          have hsrawNone0 : ext0 sraw = none := by
            unfold AllocMap.insert at hstkNone1; rwa [ite_eq_right hsrawCraw] at hstkNone1
          obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack (by fperm hm3 :
            (region sraw stkCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty _ ⋆ cb0.mem ⋆ F1)) m3)
          let st0 : LkRcDfsSt craw :=
            ⟨32#64, sraw, 0#64, e0p, 0#64, 0#32, 0#64, 0#32, H0,
              (ext0.insert craw crawCap).insert sraw stkCap, cb0, stkCap, [], bs0, e0, 0⟩
          refine wp_while_record_break (brkTs := DfsLoopTs) (lpTs := DfsLoopTs)
            (β := LkRcDfsSt craw) (α := LkRcDfsSt craw)
            LkRcDfsSt.proj (LkRcDfsBrkInv M' H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1)
            LkRcDfsSt.proj LkRcDfsSt.meas
            (LkRcDfsLoopInv M' H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1) emp
            (fun B bst ml hbrk hml => by
              rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
              have h := dfs_after_loop_wp (F := Fa) (B := B) (X := X) env hSt0 hFr0 hcraw0 hcrawNone
                hcrawLe' hcrawLt hQ0' hbrk hml
              dsimp only [dfsAfterExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                LkRcDfsSt.proj] at h
              exact h)
            (fun B L stL ml hB ih hinvL hml => by
              rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
              apply FC.Head.head_wp_cmp_eq rfl rfl
              rcases hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
              · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_join_state (ts := DfsLoopTs)
                  (α := LkRcDfsSt craw) LkRcDfsSt.proj
                  (fun st' m' => st'.meas < stL.meas ∧
                    LkRcDfsLoopInv M' H0 R0 ext0 crawCap e0 f st' ∧ LkRcDfsLoopMem rt F1 st' m')
                  (fun _ st' m' ⟨hmt, hi', hm'⟩ => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                  fun Jc hJc => ?_)
                apply FC.Head.head_wp_cmp_eq rfl rfl
                rcases (hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).1 with hhr0 | hhr1
                · refine jnz_t (beq_iff_eq.mpr hhr0) ?_
                  obtain ⟨_, hfrs, hhr0Ok, _⟩ :=
                    hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
                  obtain ⟨hcur0, hcurR0, hoffEq⟩ := hhr0Ok hhr0
                  have hcurH := liveExprIn_mono_on hinvL.1 (heapClosed_reach H0 _) hcurR0 hcur0
                  have htopB := dfsFramesOk_topE_bvr hb0 hfrs
                  have hoffLe : stL.off.toNat ≤ stL.frames.length :=
                    hoffEq ▸ dfsFramesOk_off_le hfrs
                  have hoff32 : (stL.off.setWidth 32).toNat = stL.off.toNat :=
                    bv64_sw32_d (by have := hinvL.2.2.2.2.2.2.2.2.1
                                    have := hinvL.2.2.2.2.2.2.2.2.2.1
                                    have := hinvL.2.2.2.2.2.2.2.2.2.2.2.1; omega)
                  have hml_w : (LkTwoZoneExtInv rt stL.H LkPersistMap.empty stL.ext ⋆
                      (stL.cb.mem ⋆ bytes stL.stk
                        (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆ F1)) ml := by
                    unfold LkRcDfsLoopMem at hml; fperm hml
                  refine wp_join_state1 (t := i64) (α := BitVec 64) id
                    (fun s1 m1 => ml = m1 ∧
                      (lkDataLooseBVarRange stL.topE.data ≤ s1.toNat →
                        lkDataLooseBVarRange stL.topE.data ≤ start.toNat + stL.off.toNat) ∧
                      (s1.toNat < lkDataLooseBVarRange stL.topE.data →
                        s1.toNat = start.toNat + stL.off.toNat)) ?_ ?_
                  · rintro _ s1 _ ⟨rfl, hscImp, hltEq⟩; dsimp only [Blocks.get]
                    refine wp_fwd_join_d fun Jd hJd => ?_
                    have hJd' : DfsDescContOk M' H0 R0 ext0 crawCap e0 f rt F1 stL Jd :=
                      fun st' m' hmt hi' hm' hoff' => hJd _ m' (by
                        dsimp only [wp, vals, Arg.val]; rw [← hoff']
                        exact hJc st' m' ⟨hmt, hi', hm'⟩)
                    apply wp_call_of_spec; apply hBvr; dsimp only [vals, Arg.val]
                    refine tz_expr_bvr_ok hinvL.2.1 hcurH hml_w ?_
                    fsimp [wpU]; rw [bv64_bvr_ule_d]
                    by_cases hsc : lkDataLooseBVarRange stL.topE.data ≤ s1.toNat
                    · refine jnz_t (decide_eq_true hsc) ?_
                      have heq : f stL.topOff stL.topE = stL.topE := by
                        rw [← hoffEq]
                        exact instantiateFromPure_data_shortCircuit stL.topE htopB
                          start.toNat stL.off.toNat ss (rev != 0#32) (Or.inl (hscImp hsc))
                      exact dfs_inc_res_wp env hinvL hoom0 hhr0
                        (by rw [heq]; exact hcurH) hml_w hJd'
                    · have hs1Eq := hltEq (by omega)
                      have hltBvr : start.toNat + stL.off.toNat <
                          lkDataLooseBVarRange stL.topE.data := by omega
                      refine jnz_f (decide_eq_false hsc) (wp_join_state1 (t := i64)
                        (α := BitVec 64) id (fun hit m1 => ml = m1 ∧
                          (hit = 0#64 ∨ (hit ≠ 0#64 ∧ LiveExprIn stL.H hit
                            (f stL.topOff stL.topE)))) ?_ ?_)
                      · rintro _ hit _ ⟨rfl, hhit⟩
                        refine wp_fwd_join_d fun Jd2 hJd2 => ?_; fsimp [wpU]
                        by_cases hhit0 : hit = 0#64
                        · refine ⟨fun h => absurd hhit0 h, fun _ => ?_⟩
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine tz_expr_tag_ok hinvL.2.1 hcurH hml_w
                            (wp_fwd_join_d fun Jd3 hJd3 => ?_)
                          have hJd3' : DfsDescContOk M' H0 R0 ext0 crawCap e0 f rt F1 stL Jd3 :=
                            fun st' m' hmt hi' hm' ho =>
                              hJd3 _ m' (hJd2 _ m' (hJd' st' m' hmt hi' hm' ho))
                          rw [(lkExpr_data_invariant stL.topE htopB).1] at hltBvr
                          have hcases : (∃ i, stL.topE = .bvar i ∧ lkExprTag stL.topE = 0#32 ∧
                              start.toNat + stL.off.toNat ≤ i) ∨
                            (lkExprTag stL.topE ≠ 0#32 ∧ match stL.topE with
                              | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
                              | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
                            cases he : stL.topE <;> rw [he] at hltBvr
                            · exact Or.inl ⟨_, rfl, rfl, by
                                simp [LkExpr.structLooseBVarRange] at hltBvr; omega⟩
                            all_goals first
                              | (simp [LkExpr.structLooseBVarRange] at hltBvr; done)
                              | exact Or.inr ⟨by dsimp [lkExprTag]; decide, trivial⟩
                          apply FC.Head.head_wp_cmp_eq rfl rfl
                          rcases hcases with ⟨i, he, htag0, hleI⟩ | ⟨htagNe0, hcomp⟩
                          · refine jnz_t (beq_iff_eq.mpr htag0) ?_
                            have h := dfs_inst_bvar_leaf_wp (e0p := e0p) (sraw := sraw) (Q := Q)
                              (X := X) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3) (s1 := s1) env
                              hLift hSt0 hFr0 hsubR hnLen hfit8 hsubNe hinvL hoom0 hhr0 he hs1Eq
                              hleI hml hJd3'
                            dsimp only [instLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                              kGrpB0D, kGrpED, lk_expr_instantiate_from_body, Blocks.get,
                              LkRcDfsSt.proj] at h
                            exact h
                          · refine jnz_f (beq_false_of_ne htagNe0) ?_
                            have h := dfs_push_wp (F := Fa) (Q := Q) (X := X) (B := B) (L := L)
                              (Jc := Jc) (Jd3 := Jd3) env hb0 hinvL hoom0 hhr0 hcomp hml
                              (fun st' m' hmt hi' hm' => ih st' m' hmt hi'
                                (by rw [sep_emp]; exact hm')) hJd3'
                            dsimp only [dfsPushExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD,
                              kJnzED, kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body,
                              Blocks.get, LkRcDfsSt.proj] at h
                            exact h
                        · exact ⟨fun _ => dfs_inc_res_wp env hinvL hoom0 hhr0
                            (by rcases hhit with h0 | ⟨_, hr⟩; exact absurd h0 hhit0; exact hr)
                            hml_w fun st' m' hmt hi' hm' ho =>
                              hJd2 _ m' (hJd' st' m' hmt hi' hm' ho),
                            fun h => absurd h hhit0⟩
                      · intro Jh hJh; apply wp_call_of_spec; apply hUnsh; dsimp only [vals, Arg.val]
                        refine tz_expr_unsh_ok hinvL.2.1 hcurH hml_w fun b hb => ?_; fsimp [wpU]
                        rcases hb with rfl | rfl
                        · refine jnz_p rfl ?_; apply wp_call_of_spec; apply hRepLk
                          dsimp only [vals, Arg.val]
                          refine lkRepCacheBuf_rc_lookup hinvL.2.1.1 hinvL.2.2.2.2.2.2.1 hcurH
                            (by unfold LkRcDfsLoopMem at hml; fperm hml) fun r hr => ?_
                          rw [hoff32, hoffEq] at hr; exact hJh r ml ⟨rfl, hr⟩
                        · exact jnz_np (by decide) (hJh 0#64 ml ⟨rfl, Or.inl rfl⟩)
                  · intro Jcs hJcs; fsimp [wpU]
                    have hmaxSub : (0xFFFFFFFFFFFFFFFF#64 - start).toNat =
                        2 ^ 64 - 1 - start.toNat := by
                      have := start.isLt
                      rw [BitVec.toNat_sub_of_le (by
                        rw [BitVec.le_def]; change start.toNat ≤ 2^64-1; omega)]
                      rfl
                    by_cases hovf : (0xFFFFFFFFFFFFFFFF#64 - start).ult stL.off = true
                    · have hgt : 2 ^ 64 - 1 - start.toNat < stL.off.toNat := by
                        unfold BitVec.ult at hovf; rw [hmaxSub] at hovf; simpa using hovf
                      have := lkDataLooseBVarRange_lt_d stL.topE.data
                      exact jnz_t hovf (hJcs 0xFFFFFFFFFFFFFFFF#64 ml ⟨rfl, fun _ => by omega,
                        fun hlt => by change 2 ^ 64 - 1 < _ at hlt; omega⟩)
                    · have hno := Bool.eq_false_iff.mpr hovf
                      have hleS : start.toNat + stL.off.toNat < 2 ^ 64 := by
                        unfold BitVec.ult at hno; rw [hmaxSub] at hno; simp at hno; omega
                      have hsum : (start + stL.off).toNat = start.toNat + stL.off.toNat := by
                        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hleS]
                      exact jnz_f hno (hJcs (start + stL.off) ml ⟨rfl, by omega, fun _ => hsum⟩)
                · refine jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hhr1]; decide) ?_
                  have h := dfs_ascent_wp (F := Fa) (Q := Q) (X := X) (B := B) (L := L) (Jc := Jc)
                    (K := lkListMaxMDataDepth ss) env hSt0 hFr0 hM'
                    (lkMDataDepth_inst_le start ss rev) (fun _ => lkInstFromFn_ctors_d hsubNe)
                    hinvL hoom0 hhr1 hml
                    (fun bst m' hbk hmb => hB bst m' hbk (by rw [sep_emp]; exact hmb))
                    fun st' m' hmt hi' hm' => hJc st' m' ⟨hmt, hi', hm'⟩
                  dsimp only [dfsAscentExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                    kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                    LkRcDfsSt.proj] at h
                  exact h
              · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hoom1]; decide)
                  (hB stL ml ⟨hinvL, fun h => absurd (hoom1.symm.trans h) (by decide)⟩
                    (by rw [sep_emp]; exact hml)))
            fun _ _ _ hL => hL st0 m3
              ⟨LkHeapLeOn.refl _ H0,
                by have hRc0 : dfsTotalRc R0 cb0 [] 0#32 0#32 0#64 = R0 := by
                     funext q; unfold dfsTotalRc dfsStackRc; rw [hcb0Rc q]
                     rw [ite_eq_right (fun h => absurd h.2 (by decide))]; omega
                   exact hRc0.symm ▸ hSt0',
                hsraw0, hsrawCraw, hsrawNone0, by simp [cacheBaseExtD, st0, hcb0Es],
                by rcases hcb0Wf with ⟨a1, a2, a3, a4, a5, a6, _, a8⟩
                   exact ⟨a1, a2, a3, a4, a5, a6, fun h => absurd hcb0Es h, a8⟩,
                fun ent hE hk => absurd (hcb0K0 ent hE) hk, rfl,
                by dsimp only [st0]; decide, by dsimp only [st0]; decide,
                by dsimp only [st0]; decide, by change 1280 ≤ stkCap at hstkLe; dsimp [st0]; omega,
                by dsimp only [st0]; omega, hstkFit, by simp [st0, hbs0Len], Or.inl rfl,
                (fun _ h => by cases h),
                fun _ => ⟨Or.inl rfl, ⟨rfl, rfl⟩, fun _ => ⟨he0, hRe0, rfl⟩,
                  fun h => by cases h⟩⟩
              (by rw [sep_emp]; unfold LkRcDfsLoopMem; dsimp only [st0, List.reverse_nil,
                dfsFramesWords, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u)

theorem lk_expr_instantiate_core_rc_wp (Γ : Env)
    (hFrom : Γ.Has "lk_expr_instantiate_from" lkExprInstantiateFromRcSpec) :
    ∀ xs m Q X, lkExprInstantiateCoreRcSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_core.body xs m Q X := by
  dsimp [lk_expr_instantiate_core]; rintro ⟨rt, ep, n, subst, rev, ⟨⟩⟩ m Q X
    ⟨M, M', H, R, ext, e, ss, ps, F, hM', hFr, hSt, he, hb, hRe, hsubR, hnLen, hfit8, hm, hQ⟩
  unfold Func.wp lk_expr_instantiate_core_body
  apply wp_call_of_spec; apply hFrom
  dsimp only [vals, Arg.val, lkExprInstantiateFromRcSpec, LkInstArrRcSpec]
  exact ⟨M, M', H, R, ext, e, ss, ps, F, hM', hFr, hSt, he, hb, hRe, hsubR, hnLen, hfit8, hm,
    fun r H' m' hle hSt' hm' hr => hQ r H' m' hle hSt' hm'
      (by rwa [show (0 : BitVec 64).toNat = 0 from rfl, instantiateFromPure_zero_eq] at hr)⟩

/-- Target #9 (`lk_expr_instantiate`): real compiled C0 WP on `LkTwoZoneExtInv` + `LkAlgRcState`. -/
theorem lk_expr_instantiate_rc_wp (Γ : Env)
    (hCore : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreRcSpec) :
    ∀ xs m Q X, lkExprInstantiateRcSpec xs m Q X → Func.wp Γ lk_expr_instantiate.body xs m Q X := by
  dsimp [lk_expr_instantiate]; rintro ⟨rt, ep, n, subst, ⟨⟩⟩ m Q X
    ⟨M, M', H, R, ext, e, ss, ps, F, hM', hFr, hSt, he, hb, hRe, hsubR, hnLen, hfit8, hm, hQ⟩
  unfold Func.wp lk_expr_instantiate_body
  apply wp_call_of_spec; apply hCore
  dsimp only [vals, Arg.val, lkExprInstantiateCoreRcSpec, LkInstArrRcSpec]
  exact ⟨M, M', H, R, ext, e, ss, ps, F, hM', hFr, hSt, he, hb, hRe, hsubR, hnLen, hfit8, hm,
    fun r H' m' hle hSt' hm' hr => hQ r H' m' hle hSt' hm'
      (by simpa [show ((0 : BitVec 32) != 0#32) = false by decide] using hr)⟩

/-- Target #8 (`lk_expr_instantiate_rev`): real compiled C0 WP on `LkTwoZoneExtInv` +
`LkAlgRcState`. -/
theorem lk_expr_instantiate_rev_rc_wp (Γ : Env)
    (hCore : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreRcSpec) :
    ∀ xs m Q X, lkExprInstantiateRevRcSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_rev.body xs m Q X := by
  dsimp [lk_expr_instantiate_rev]; rintro ⟨rt, ep, n, subst, ⟨⟩⟩ m Q X
    ⟨M, M', H, R, ext, e, ss, ps, F, hM', hFr, hSt, he, hb, hRe, hsubR, hnLen, hfit8, hm, hQ⟩
  unfold Func.wp lk_expr_instantiate_rev_body
  apply wp_call_of_spec; apply hCore
  dsimp only [vals, Arg.val, lkExprInstantiateCoreRcSpec, LkInstArrRcSpec]
  exact ⟨M, M', H, R, ext, e, ss, ps, F, hM', hFr, hSt, he, hb, hRe, hsubR, hnLen, hfit8, hm,
    fun r H' m' hle hSt' hm' hr => hQ r H' m' hle hSt' hm'
      (by simpa [show ((1 : BitVec 32) != 0#32) = true by decide] using hr)⟩

/-- Target #10 (`lk_expr_instantiate1`): real compiled C0 WP on `LkTwoZoneExtInv` +
`LkAlgRcState`. -/
theorem lk_expr_instantiate1_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hCore : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreRcSpec) :
    ∀ xs m Q X, lkExprInstantiate1RcSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate1.body xs m Q X := by
  dsimp [lk_expr_instantiate1]; rintro ⟨rt, ep, vp, ⟨⟩⟩ m0 Q X
    ⟨M, M', H0, R0, ext0, e0, v0, F, hM', hFr0, hSt0, he0, hbe0, hRe0, hv0, hbv0, hRv0, hm0, hQ0⟩
  unfold Func.wp lk_expr_instantiate1_body
  have hSt0' : LkAlgRcState M' H0 R0 := lkAlgRcState_mono_M (by omega) hSt0
  apply wp_call_of_spec; apply hBvr; dsimp only [vals, Arg.val]
  refine tz_expr_bvr_ok hSt0' he0 hm0 ?_; fsimp [wpU]
  have hbvrLt := lkDataLooseBVarRange_lt_d e0.data
  by_cases hbvr0 : BitVec.ofNat 64 (lkDataLooseBVarRange e0.data) = 0#64
  · refine jnz_p hbvr0 ?_
    have hzero : lkDataLooseBVarRange e0.data = 0 := by
      have ht := congrArg BitVec.toNat hbvr0
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkAlgRc_inc hSt0' (liveExprIn_liveObjAt he0) hm0 fun m1 hle1 hSt1 hm1 => ?_
    have he0Ne := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he0).1
    exact hQ0 ep _ m1 hle1.to_on (by rw [ite_eq_right he0Ne]; exact hSt1) hm1 fun _ => by
      rw [instantiatePure_data_shortCircuit e0 hbe0 0 [v0] false (Or.inl (by omega))]
      exact liveExprIn_mono hle1 he0
  · refine jnz_np hbvr0 ?_; apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_malloc_buf hm0 fun raw m1 hres => ?_
    rcases hres with ⟨rfl, hm1⟩ | ⟨cap, hraw0, _, hcapLe, _, h16, _, hfit, hrawNone, _, hm1⟩
    · fsimp [wpU]
      exact jnz_p rfl (hQ0 0#64 H0 m1 (LkHeapLeOn.refl _ H0)
        (by rw [ite_eq_left rfl]; exact hSt0') hm1 fun h => absurd rfl h)
    · have hsp := region_split_at (p := raw) (a := 8) (b := cap) (by omega) (by omega)
      rw [hsp] at hm1
      obtain ⟨w0, hw0⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
        (by fperm hm1 : (region raw 8 ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty
          (ext0.insert raw cap) ⋆ region (raw + 8#64) (cap - 8) ⋆ F)) m1))
      fsimp [wpU]; refine jnz_np hraw0 ?_
      rw [show raw + (0 : BitVec 64) * (8 : BitVec 64) = raw by
        change raw + 0#64 = raw; rw [BitVec.add_zero]]
      obtain ⟨hok, hm2⟩ := store_cell64 vp hw0; refine ⟨hok, ?_⟩
      have hFr1 : LkExtFramed (ext0.insert raw cap)
          (array64 raw [vp] ⋆ (region (raw + 8#64) (cap - 8) ⋆ F)) := by
        intro p c hp m' hm'; by_cases hp0 : p = raw
        · rw [hp0]
          have h1 : (region raw 8 ⋆ (region (raw + 8#64) (cap - 8) ⋆ F)) m' :=
            sep_mono (P := cell64 raw vp)
              (fun _ hc => ⟨Int.toBytes 8 vp.toInt, Int.toBytes_length 8 vp.toInt, hc.symm⟩)
              (by rw [show array64 raw [vp] = cell64 raw vp by simp [array64, sep_emp]] at hm'
                  fperm hm')
          exact sep_mem_of_left h1 (fun _ => region_mem_base (by decide))
        · rw [AllocMap.insert_ne _ hp0] at hp
          exact sep_mem_of_left (by fperm hm' : (F ⋆ _) m') (fun _ hF => hFr0 p c hp _ hF)
      apply wp_call_of_spec; apply hCore
      dsimp only [vals, Arg.val, lkExprInstantiateCoreRcSpec, LkInstArrRcSpec]
      refine ⟨M, M', H0, R0, ext0.insert raw cap, e0, [v0], [vp], region (raw + 8#64) (cap - 8) ⋆ F,
        by simp [lkListMaxMDataDepth]; exact hM', hFr1, hSt0, he0, hbe0, hRe0,
        ⟨hv0, hbv0, hRv0, trivial⟩, rfl, by simp,
        by rw [show array64 raw [vp] = cell64 raw vp by simp [array64, sep_emp]]; fperm hm2,
        fun r H1 m3 hle1 hSt1 hm3 hr => ?_⟩
      have hm3_reg : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert raw cap) ⋆
          region raw cap ⋆ F) m3 := by
        have h1 : (region raw 8 ⋆ (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert raw cap) ⋆
            region (raw + 8#64) (cap - 8) ⋆ F)) m3 :=
          sep_mono (P := cell64 raw vp)
            (fun _ hc => ⟨Int.toBytes 8 vp.toInt, Int.toBytes_length 8 vp.toInt, hc.symm⟩)
            (by rw [show array64 raw [vp] = cell64 raw vp by simp [array64, sep_emp]] at hm3
                fperm hm3)
        rw [hsp]; fperm h1
      have hFrFree : LkExtFramed ((ext0.insert raw cap).erase raw) F := by
        rw [allocMap_er_ins_d hrawNone]; exact hFr0
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_free_buf hraw0 (by omega) (AllocMap.insert_self _ _ _) hFrFree hm3_reg
        fun m4 hm4 => ?_
      rw [allocMap_er_ins_d hrawNone] at hm4
      exact hQ0 r H1 m4 hle1 hSt1 hm4
        (by simpa [show ((0 : BitVec 32) != 0#32) = false by decide] using hr)

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkMDataDepth_shift_le
#assert_std3 lkMDataDepth_inst_le
#assert_std3 lkExprListLiveBvr_len
#assert_std3 lkExprListLiveBvr_get
#assert_std3 lkShiftBVarFn_d0_d
#assert_std3 lkShiftBVarFn_range_sc_d
#assert_std3 lkShiftBVarFn_bvar_d
#assert_std3 lkShiftBVarFn_ctors_d
#assert_std3 lkInstFromFn_ctors_d
#assert_std3 lkInstFromFn_bvar_lt_d
#assert_std3 lkInstFromFn_bvar_ge_d
#assert_std3 lk_expr_shift_loose_bvars_core_rc_wp
#assert_std3 lk_expr_lift_loose_bvars_rc_wp
#assert_std3 lk_expr_instantiate_from_rc_wp
#assert_std3 lk_expr_instantiate_core_rc_wp
#assert_std3 lk_expr_instantiate_rc_wp
#assert_std3 lk_expr_instantiate_rev_rc_wp
#assert_std3 lk_expr_instantiate1_rc_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInst
