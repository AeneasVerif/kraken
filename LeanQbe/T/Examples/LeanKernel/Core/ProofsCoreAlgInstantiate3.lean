/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4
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
# FrameCalc WP Proofs: `Core/Instantiate.lean` Part 3 (`ProofsCoreAlgInstantiate3.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for the
final 2 universe-parameter instantiation functions in `Core/Instantiate.lean`:
- `lk_expr_instantiate_lparams` (`lkExprInstantiateLParamsSpec`, `lk_expr_instantiate_lparams_wp`)
- `lk_expr_instantiate_lparams_checked` (`lkExprInstantiateLParamsCheckedSpec`,
  `lk_expr_instantiate_lparams_checked_wp`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime LeanQbe.T.Examples.LeanKernel.Core
open LeanObj ProofsLeanObj ProofsLeanObjDecOom Level Expr Replace Instantiate Spec ProofsData
open ProofsExpr ProofsExprCtors ProofsReplaceUpdaters ProofsCoreAlgReplace ProofsCoreAlgLevel
open ProofsCoreAlgLevel4 ProofsCoreAlgCommon
open scoped LeanQbe.T.FC

public section

/-! ## 1. Level-Depth Bound, `LkListLenOk`, & Public Specifications -/

/-- Upper bound on `LkLevel.structDepth` for every universe level occurring inside an `LkExpr`. -/
@[expose] def lkExprLevelsDepthLt (e : LkExpr) (bound : Nat) : Prop :=
  match e with
  | .sort u => u.structDepth < bound
  | .const _ us => ∀ u ∈ us, u.structDepth < bound
  | .app f a => lkExprLevelsDepthLt f bound ∧ lkExprLevelsDepthLt a bound
  | .lam _ t b _ => lkExprLevelsDepthLt t bound ∧ lkExprLevelsDepthLt b bound
  | .forallE _ t b _ => lkExprLevelsDepthLt t bound ∧ lkExprLevelsDepthLt b bound
  | .letE _ t v b _ =>
    lkExprLevelsDepthLt t bound ∧ lkExprLevelsDepthLt v bound ∧ lkExprLevelsDepthLt b bound
  | .mdata _ e' => lkExprLevelsDepthLt e' bound
  | .proj _ _ e' => lkExprLevelsDepthLt e' bound
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => True

/-- `BVarRangeBounded` implies every contained universe level has `structDepth < 2 ^ 63`. -/
theorem lkExpr_bVarRangeBounded_levelsDepthLt {e : LkExpr} (hb : e.BVarRangeBounded) :
    lkExprLevelsDepthLt e (2 ^ 63) := by
  induction e with
  | sort u =>
    unfold LkExpr.BVarRangeBounded LkLevel.DepthBounded lkLevelMaxDepth at hb
    simp only [lkExprLevelsDepthLt]; omega
  | const _ us =>
    intro u hu
    have hd := hb u hu
    unfold LkLevel.DepthBounded lkLevelMaxDepth at hd; omega
  | app _ _ ihf iha => exact ⟨ihf hb.1, iha hb.2⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb => exact ⟨iht hb.1, ihb hb.2⟩
  | letE _ _ _ _ _ iht ihv ihb => exact ⟨iht hb.1, ihv hb.2.1, ihb hb.2.2⟩
  | mdata _ _ ih | proj _ _ _ ih => exact ih hb
  | bvar _ | fvar _ | mvar _ | lit _ => trivial

/-- Every universe level occurring inside `e` satisfies `LkLevel.IsReduced`. -/
@[expose] def lkExprLevelsReduced (e : LkExpr) : Prop :=
  match e with
  | .sort u => u.IsReduced
  | .const _ us => ∀ u ∈ us, u.IsReduced
  | .app f a => lkExprLevelsReduced f ∧ lkExprLevelsReduced a
  | .lam _ t b _ => lkExprLevelsReduced t ∧ lkExprLevelsReduced b
  | .forallE _ t b _ => lkExprLevelsReduced t ∧ lkExprLevelsReduced b
  | .letE _ t v b _ =>
    lkExprLevelsReduced t ∧ lkExprLevelsReduced v ∧ lkExprLevelsReduced b
  | .mdata _ e' => lkExprLevelsReduced e'
  | .proj _ _ e' => lkExprLevelsReduced e'
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => True

/-- Capability predicate certifying `lk_list_len` on `W.RealNList` and `W.RealLList`. -/
@[expose] def LkListLenOk {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) : Prop :=
  (∀ {s ext ns p F m Q X},
    W.RealNList s ns p → (W.Inv s ext ⋆ F) m → ns.length < 2 ^ 64 →
    Q (BitVec.ofNat 64 ns.length, ()) m → lkListLenSpec (p, ()) m Q X) ∧
  (∀ {s ext us p F m Q X},
    W.RealLList s us p → (W.Inv s ext ⋆ F) m → us.length < 2 ^ 64 →
    Q (BitVec.ofNat 64 us.length, ()) m → lkListLenSpec (p, ()) m Q X)

/-- FrameCalc WP specification of `lk_expr_instantiate_lparams`. -/
@[expose] def lkExprInstantiateLParamsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, pool, ep, psp, vsp, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_L : LkLevelWorldOps W) (_E : LkExprWorldOps W)
      (s0 : σ) (ext : AllocMap) (e : LkExpr) (lps : List LkName) (lvs : List LkLevel)
      (F : Mem 64 → Prop),
      (∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2) ∧
      (∀ s' p us1 us2, W.RealLList s' us1 p → W.RealLList s' us2 p → us1 = us2) ∧
      lkExprLevelsReduced e ∧
      lkExprLevelsDepthLt e (2 ^ 63) ∧ (∀ v ∈ lvs, v.getOffset < 2 ^ 63) ∧
      W.RealE s0 e ep ∧ W.RealNList s0 lps psp ∧ W.RealLList s0 lvs vsp ∧
      (W.Inv s0 ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64),
        W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (e.instantiateLParamsPure lps lvs) r)) →
        Q (r, ()) m'

/-- FrameCalc WP specification of `lk_expr_instantiate_lparams_checked`. -/
@[expose] def lkExprInstantiateLParamsCheckedSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, pool, ep, psp, vsp, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_L : LkLevelWorldOps W) (_E : LkExprWorldOps W)
      (_hLen : LkListLenOk W) (s0 : σ) (ext : AllocMap) (e : LkExpr)
      (lps : List LkName) (lvs : List LkLevel) (F : Mem 64 → Prop),
      (∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2) ∧
      (∀ s' p us1 us2, W.RealLList s' us1 p → W.RealLList s' us2 p → us1 = us2) ∧
      lkExprLevelsReduced e ∧
      lkExprLevelsDepthLt e (2 ^ 63) ∧ (∀ v ∈ lvs, v.getOffset < 2 ^ 63) ∧
      lps.length < 2 ^ 64 ∧ lvs.length < 2 ^ 64 ∧
      W.RealE s0 e ep ∧ W.RealNList s0 lps psp ∧ W.RealLList s0 lvs vsp ∧
      (W.Inv s0 ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64),
        W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ lps.length = lvs.length ∧
          W.RealE s' (e.instantiateLParamsPure lps lvs) r)) →
        Q (r, ()) m'

end

/-! ## 2. Pure `instantiateLParamsPure`, BitVec, `AllocMap`, & 4-Word Stack Helpers -/

private theorem opEq_eq (t : Ty) : OpCode.eq t = .cmp .eq t t.mask rfl := rfl
private theorem opNe_eq (t : Ty) : OpCode.ne t = .cmp .ne t t.mask rfl := rfl
private theorem opUlt_eq (t : Ty) : OpCode.ult t = .cmp .ult t t.mask rfl := rfl
private theorem opUle_eq (t : Ty) : OpCode.ule t = .cmp .ule t t.mask rfl := rfl
private theorem opUgt_eq (t : Ty) : OpCode.ugt t = .cmp .ugt t t.mask rfl := rfl
private theorem opUge_eq (t : Ty) : OpCode.uge t = .cmp .uge t t.mask rfl := rfl
private theorem lift1_bits {f : ∀ {n}, BitVec n → BitVec n} {g} {n} (a : BitVec n) :
    lift1 f g (.bits n) a = f a := rfl
private theorem lift2_bits {f : ∀ {n}, BitVec n → BitVec n → BitVec n} {g} {n} (a b : BitVec n) :
    lift2 f g (.bits n) a b = f a b := rfl
private theorem liftCmp_bits {f : ∀ {n}, BitVec n → BitVec n → Bool} {g} {n} (a b : BitVec n) :
    liftCmp f g (.bits n) a b = f a b := rfl
private theorem liftCmp_bool {f : ∀ {n}, BitVec n → BitVec n → Bool} {g} (a b : Bool) :
    liftCmp f g .bool a b = g a b := rfl

private theorem wpu_dec_f (p : Prop) [Decidable p] :
    (decide p = false) = ¬p := propext decide_eq_false_iff_not
private theorem wpu_beq_t {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = true) = (a = b) := propext beq_iff_eq
private theorem wpu_bne_t {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = true) = (a ≠ b) := propext bne_iff_ne
private theorem wpu_beq_f {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = false) = (a ≠ b) := propext beq_eq_false_iff_ne
private theorem wpu_bne_f {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = false) = (a = b) := propext bne_eq_false_iff_eq
private theorem wpu_not_t (b : Bool) :
    ((!b) = true) = (b = false) := by cases b <;> simp
private theorem wpu_ex_l {α : Sort _} {a' : α} {p : α → Prop} :
    (∃ a, a' = a ∧ p a) = p a' := propext exists_eq_left'

local fc_simp_set! wpu := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq,
  wp_let_select_eq, wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  opEq_eq, opNe_eq, opUlt_eq, opUle_eq, opUgt_eq, opUge_eq,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq,
  evalBits_ugt_eq, evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne,
  lift1_bits, lift2_bits, liftCmp_bits, liftCmp_bool, shl_three,
  cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, wpu_ex_l,
  decide_eq_true_eq, wpu_dec_f, wpu_beq_t, wpu_bne_t, ne_eq,
  wpu_not_t, wpu_beq_f, wpu_bne_f, beq_self_eq_true,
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
private theorem jnz_ne_t {α : Type} {a b : α} {A B : Prop} (h : a ≠ b) (ha : A) :
    (¬a = b → A) ∧ (a = b → B) := ⟨fun _ => ha, fun heq => absurd heq h⟩
private theorem jnz_ne_f {α : Type} {a b : α} {A B : Prop} (h : a = b) (hb : B) :
    (¬a = b → A) ∧ (a = b → B) := ⟨fun hne => absurd h hne, fun _ => hb⟩
private theorem wpCall {Γ : Env} {as bs cs : List Ty} {nm : Sym} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont cs} {m : Mem 64} {Q : Post cs}
    {X : XPost} (h : Γ.Has nm S) (hs : S (vals xs) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call nm xs k) m := wp_call_of_spec xs k (h _ _ _ _ hs)
private theorem wp_fwd_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private abbrev lkInstLPFn (lps : List LkName) (lvs : List LkLevel) : Nat → LkExpr → LkExpr :=
  fun _ e => e.instantiateLParamsPure lps lvs

private theorem lkInstLP_ctors {lps : List LkName} {lvs : List LkLevel}
    (hps : lps ≠ []) (hvs : lvs ≠ []) :
    (∀ u, (LkExpr.sort u).instantiateLParamsPure lps lvs = .sort (u.substParams lps lvs)) ∧
    (∀ nm us, (LkExpr.const nm us).instantiateLParamsPure lps lvs =
      .const nm (us.map (fun u => u.substParams lps lvs))) ∧
    (∀ fn a, (LkExpr.app fn a).instantiateLParamsPure lps lvs =
      .app (fn.instantiateLParamsPure lps lvs) (a.instantiateLParamsPure lps lvs)) ∧
    (∀ nm t b bi, (LkExpr.lam nm t b bi).instantiateLParamsPure lps lvs =
      .lam nm (t.instantiateLParamsPure lps lvs) (b.instantiateLParamsPure lps lvs) bi) ∧
    (∀ nm t b bi, (LkExpr.forallE nm t b bi).instantiateLParamsPure lps lvs =
      .forallE nm (t.instantiateLParamsPure lps lvs) (b.instantiateLParamsPure lps lvs) bi) ∧
    (∀ nm t v b nd, (LkExpr.letE nm t v b nd).instantiateLParamsPure lps lvs =
      .letE nm (t.instantiateLParamsPure lps lvs) (v.instantiateLParamsPure lps lvs)
        (b.instantiateLParamsPure lps lvs) nd) ∧
    (∀ md e', (LkExpr.mdata md e').instantiateLParamsPure lps lvs =
      .mdata md (e'.instantiateLParamsPure lps lvs)) ∧
    (∀ sn i e', (LkExpr.proj sn i e').instantiateLParamsPure lps lvs =
      .proj sn i (e'.instantiateLParamsPure lps lvs)) := by
  have hpv : ¬ (lps.isEmpty = true ∨ lvs.isEmpty = true) := by
    rintro (h | h)
    · exact hps (List.isEmpty_iff.mp h)
    · exact hvs (List.isEmpty_iff.mp h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    (conv => lhs; unfold LkExpr.instantiateLParamsPure; rw [ite_eq_right hpv])

private theorem bv64_stk4_realloc_arith {cap : BitVec 64}
    (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧ (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) * (32 : BitVec 64)).toNat = 32 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) * (32 : BitVec 64) ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsz : ((cap <<< (1 : BitVec 64)) * (32 : BitVec 64)).toNat = 32 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hncap, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mul_comm _ 32, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hncap, Bool.eq_false_iff.mpr (by unfold BitVec.ule; rw [hncap]; simp; omega), hsz,
    fun h => by have ht := congrArg BitVec.toNat h; rw [hsz] at ht; simp at ht; omega⟩

private theorem bv64_word4_off (stk k : BitVec 64) (j : Nat) :
    stk + (((k <<< (2 : BitVec 64)) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (4 * k.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq']
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.shiftLeft_eq]
  omega

private theorem bv64_word4_off0 (stk k : BitVec 64) :
    stk + ((k <<< (2 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (4 * k.toNat)) := by simpa using bv64_word4_off stk k 0

private def cacheBaseExt (craw : BitVec 64) (cb : LkRepCacheBuf craw) (ext : AllocMap) :
    AllocMap := if cb.es = craw then ext else AllocMap.erase ext cb.es
private theorem allocMap_erase_insert_self {m : AllocMap} {p : BitVec 64} {v : Nat}
    (hnone : m p = none) : AllocMap.erase (AllocMap.insert m p v) p = m := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]
private theorem cacheBaseExt_insert_pres {craw : BitVec 64} {cb cb' : LkRepCacheBuf craw}
    {ext ext' : AllocMap}
    (h : (cb'.es = cb.es ∧ ext' = ext) ∨ (cb'.es ≠ craw ∧ ext cb'.es = none ∧
      ext' = AllocMap.insert (if cb.es = craw then ext else AllocMap.erase ext cb.es)
        cb'.es cb'.spilledCap)) : cacheBaseExt craw cb' ext' = cacheBaseExt craw cb ext := by
  rcases h with ⟨hes, hext⟩ | ⟨hne, hnone, hext⟩
  · unfold cacheBaseExt; rw [hes, hext]
  · unfold cacheBaseExt; rw [ite_eq_right hne, hext]; refine allocMap_erase_insert_self ?_
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc]; exact hnone
    · rw [ite_eq_right hc]; unfold AllocMap.erase
      by_cases he : cb'.es = cb.es <;> simp [he, hnone]
private theorem cacheBaseExt_stk_some {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw)
    (hbase : cacheBaseExt craw cb ext =
      AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk stkCap) :
    ext stk = some stkCap ∧ cb.es ≠ stk := by
  have hB : (cacheBaseExt craw cb ext) stk = some stkCap := by rw [hbase]; simp [AllocMap.insert]
  unfold cacheBaseExt at hB; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hB; exact ⟨hB, by rw [hc]; exact hne.symm⟩
  · rw [ite_eq_right hc] at hB; unfold AllocMap.erase at hB
    by_cases he : stk = cb.es <;> simp [he] at hB; exact ⟨hB, Ne.symm he⟩
private theorem cacheBaseExt_erase_stk {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw) (hnone0 : ext0 stk = none)
    (hbase : cacheBaseExt craw cb ext =
      AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk stkCap) :
    (cb.es ≠ craw → (AllocMap.erase ext stk) cb.es = ext cb.es) ∧
    cacheBaseExt craw cb (AllocMap.erase ext stk) = AllocMap.insert ext0 craw crawCap := by
  obtain ⟨_, hcbNe⟩ := cacheBaseExt_stk_some hne hbase
  have heraseB := allocMap_erase_insert_self (m := AllocMap.insert ext0 craw crawCap)
    (p := stk) (v := stkCap) (by unfold AllocMap.insert; simp [hne, hnone0])
  refine ⟨fun _ => by unfold AllocMap.erase; simp [hcbNe], ?_⟩; unfold cacheBaseExt at hbase ⊢
  by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hbase ⊢; rw [hbase, heraseB]
  · rw [ite_eq_right hc] at hbase ⊢; rw [← heraseB, ← hbase]; funext q; unfold AllocMap.erase
    by_cases h1 : q = cb.es <;> by_cases h2 : q = stk <;> simp [h1, h2]
private theorem cacheBaseExt_realloc_stk {rt pool craw stk np : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {f : Nat → LkExpr → LkExpr} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap newCap : Nat}
    (hne : stk ≠ craw) (hnone0 : ext0 stk = none) (hwf : cb.Wf ext (W.RealE s) f)
    (hbase : cacheBaseExt craw cb ext =
      AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk stkCap)
    (hnpNone : (AllocMap.erase ext stk) np = none) :
    np ≠ craw ∧ ext0 np = none ∧
    (cb.es ≠ craw → (AllocMap.insert (AllocMap.erase ext stk) np newCap) cb.es = ext cb.es) ∧
    cacheBaseExt craw cb (AllocMap.insert (AllocMap.erase ext stk) np newCap) =
      AllocMap.insert (AllocMap.insert ext0 craw crawCap) np newCap := by
  obtain ⟨hpres, herase⟩ := cacheBaseExt_erase_stk hne hnone0 hbase
  have hcrawSome : (AllocMap.erase ext stk) craw = some crawCap := by
    have h1 : (cacheBaseExt craw cb (AllocMap.erase ext stk)) craw = some crawCap := by
      rw [herase]; simp [AllocMap.insert]
    unfold cacheBaseExt at h1; by_cases hc : cb.es = craw
    · rwa [ite_eq_left hc] at h1
    · rw [ite_eq_right hc] at h1; unfold AllocMap.erase at h1; rwa [ite_eq_right (Ne.symm hc)] at h1
  have hnpCraw : np ≠ craw := fun h => by subst h; rw [hcrawSome] at hnpNone; cases hnpNone
  have hnpCb : cb.es ≠ craw → np ≠ cb.es := fun hneC hEq => by
    subst hEq; have := (hwf.2.2.2.2.2.2.1 hneC).2.2; rw [hpres hneC, this] at hnpNone; cases hnpNone
  have hnpExt0 : ext0 np = none := by
    have h1 : (cacheBaseExt craw cb (AllocMap.erase ext stk)) np = none := by
      unfold cacheBaseExt; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc]; exact hnpNone
      · rw [ite_eq_right hc]; unfold AllocMap.erase; rw [ite_eq_right (hnpCb hc)]; exact hnpNone
    rw [herase] at h1; unfold AllocMap.insert at h1; rwa [ite_eq_right hnpCraw] at h1
  refine ⟨hnpCraw, hnpExt0,
    fun hneC => by unfold AllocMap.insert; rw [ite_eq_right (Ne.symm (hnpCb hneC)), hpres hneC], ?_⟩
  unfold cacheBaseExt at herase ⊢; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at herase ⊢; rw [herase]
  · rw [ite_eq_right hc] at herase ⊢; rw [← herase]; funext q
    unfold AllocMap.erase AllocMap.insert
    by_cases h1 : q = cb.es <;> by_cases h2 : q = np <;> simp_all [Ne.symm (hnpCb hc)]

private structure LkLInstFrame where
  mk :: (orig : LkExpr) (origp : BitVec 64) (st : Nat) (slot2 slot3 : BitVec 64)

private def LkLInstFrame.words (fr : LkLInstFrame) : List (BitVec 64) :=
  [fr.origp, BitVec.ofNat 64 fr.st, fr.slot2, fr.slot3]
private def linstFramesWords (frames : List LkLInstFrame) : List (BitVec 64) :=
  frames.flatMap LkLInstFrame.words
private theorem linstFramesWords_length (frames : List LkLInstFrame) :
    (linstFramesWords frames).length = 4 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    simp only [linstFramesWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkLInstFrame.words, List.length_nil] at ih ⊢; omega
private theorem linstFramesWords_rev_cons (fr : LkLInstFrame) (rest : List LkLInstFrame) :
    linstFramesWords (fr :: rest).reverse = linstFramesWords rest.reverse ++ fr.words := by
  rw [List.reverse_cons]; simp [linstFramesWords, List.flatMap_append]
private theorem bytes64_linst_pop {stk : BitVec 64} {fr : LkLInstFrame}
    {rest : List LkLInstFrame} {tail : List UInt8} :
    bytes stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ tail) =
      bytes stk (bytes64 (linstFramesWords rest.reverse) ++ (bytes64 fr.words ++ tail)) := by
  rw [linstFramesWords_rev_cons, bytes64_append, List.append_assoc]
private theorem list_set_append_right_l {α : Type} :
    ∀ (a b : List α) (j : Nat) (v : α), (a ++ b).set (a.length + j) v = a ++ b.set j v
  | [], _, _, _ => by simp
  | x :: xs, b, j, v => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.set_cons_succ]
    exact congrArg (x :: ·) (list_set_append_right_l xs b j v)
private theorem stk4_split_top {stk : BitVec 64} {fr : LkLInstFrame} {rest : List LkLInstFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (j : Nat) (hj : j < 4)
    (hfit : 32 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m) :
    let ws := linstFramesWords (fr :: rest).reverse; let k := 4 * rest.length + j
    (cell64 (stk + BitVec.ofNat 64 (8 * k)) (fr.words[j]'(by simp [LkLInstFrame.words]; omega)) ⋆
      (bytes stk (bytes64 (ws.take k)) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * (k + 1))) (bytes64 (ws.drop (k + 1)) ++ tail) ⋆ F)) m := by
  have hl : (linstFramesWords (fr :: rest).reverse).length = 4 * (rest.length + 1) := by
    rw [linstFramesWords_length, List.length_reverse, List.length_cons]
  have hsp := bytes64_split_word (base := stk) (ws := linstFramesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 4 * rest.length + j) (by omega) (by omega) hm
  have hval : (linstFramesWords (fr :: rest).reverse)[4 * rest.length + j]'(by omega) =
      fr.words[j]'(by simp [LkLInstFrame.words]; omega) := by
    simp only [linstFramesWords_rev_cons]
    rw [List.getElem_append_right (by rw [linstFramesWords_length, List.length_reverse]; omega)]
    simp [linstFramesWords_length, List.length_reverse]
  rw [hval] at hsp; dsimp only; fperm hsp
private theorem stk4_load_word {stk p : BitVec 64} {fr : LkLInstFrame} {rest : List LkLInstFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 64 → Prop}
    (j : Nat) (v : BitVec 64) (hj : j < 4)
    (hv : fr.words[j]'(by simp [LkLInstFrame.words]; omega) = v)
    (hfit : 32 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (4 * rest.length + j))) (hk : Q v) :
    ∃ x, loadVal m i64 p = some x ∧ Q x := by
  have hsp := stk4_split_top j hj hfit hm; rw [hv] at hsp; exact load_cell64_step _ hsp haddr hk
private theorem stk4_store_top {stk p v : BitVec 64} {fr fr' : LkLInstFrame}
    {rest : List LkLInstFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (j : Nat) (hj : j < 4) (hupd : fr.words.set j v = fr'.words)
    (hfit : 32 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (4 * rest.length + j)))
    (hk : ∀ m', (bytes stk (bytes64 (linstFramesWords (fr' :: rest).reverse) ++ tail) ⋆ F) m' →
      Q m') : storeOk m i64 p ∧ Q (storeMem m i64 p v) := by
  have hl : (linstFramesWords (fr :: rest).reverse).length = 4 * (rest.length + 1) := by
    rw [linstFramesWords_length, List.length_reverse, List.length_cons]
  refine store_cell64_step _ v (stk4_split_top j hj hfit hm) haddr fun m' hm' => ?_
  have hmg := bytes64_merge_word (base := stk) (ws := linstFramesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 4 * rest.length + j) (v := v) (by omega) (by omega)
    (by fperm hm')
  rw [show (linstFramesWords (fr :: rest).reverse).set (4 * rest.length + j) v =
      linstFramesWords (fr' :: rest).reverse from by
    rw [linstFramesWords_rev_cons, linstFramesWords_rev_cons,
      show 4 * rest.length = (linstFramesWords rest.reverse).length by
        rw [linstFramesWords_length, List.length_reverse], list_set_append_right_l, hupd]] at hmg
  exact hk m' hmg
private theorem stk4_adv_store2 {stk tm1 v1 v2 : BitVec 64} {fr fr1 fr2 : LkLInstFrame}
    {rest : List LkLInstFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (j2 : Nat) (hj2 : j2 < 4) (hu1 : fr.words.set 1 v1 = fr1.words)
    (hu2 : fr1.words.set j2 v2 = fr2.words) (hfit : 32 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : ∀ j < 4, stk + (((tm1 <<< (2 : BitVec 64)) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (4 * rest.length + j)))
    (hk : ∀ m', (bytes stk (bytes64 (linstFramesWords (fr2 :: rest).reverse) ++ tail) ⋆ F) m' →
      Q m') :
    let p1 := stk + ((tm1 <<< (2 : BitVec 64)) + (1 : BitVec 64)) * (8 : BitVec 64)
    let p2 := stk + ((tm1 <<< (2 : BitVec 64)) + BitVec.ofNat 64 j2) * (8 : BitVec 64)
    storeOk m i64 p1 ∧ storeOk (storeMem m i64 p1 v1) i64 p2 ∧
      Q (storeMem (storeMem m i64 p1 v1) i64 p2 v2) := by
  obtain ⟨o1, m1⟩ := stk4_store_top 1 (by decide) hu1 hfit hm (haddr 1 (by decide)) (fun _ h => h)
  obtain ⟨o2, m2⟩ := stk4_store_top j2 hj2 hu2 hfit m1 (haddr j2 hj2) (fun _ h => h)
  exact ⟨o1, o2, hk _ m2⟩
private theorem bytes_u64_push1_step {stk p : BitVec 64} (x : BitVec 64) {ws : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (htail : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64) (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * ws.length)) :
    storeOk m i64 p ∧
      (bytes stk (bytes64 (ws ++ [x]) ++ tail.drop 8) ⋆ F) (storeMem m i64 p x) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split htail hfit hm
  exact store_cell64_step _ x hsp haddr fun _ hm' =>
    bytes_u64_push_merge (by rw [List.length_drop]; omega) hm'
private theorem stk4_push_frame_step {stk top : BitVec 64} (fr : LkLInstFrame)
    {frames : List LkLInstFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (hflen : frames.length = top.toNat)
    (h32 : 32 ≤ tail.length) (hfit : 32 * frames.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (linstFramesWords frames.reverse) ++ tail) ⋆ F) m)
    (hk : ∀ m', (bytes stk (bytes64 (linstFramesWords (fr :: frames).reverse) ++ tail.drop 32) ⋆
      F) m' → Q m') :
    let p0 := stk + (top <<< (2 : BitVec 64)) * (8 : BitVec 64)
    let p1 := stk + ((top <<< (2 : BitVec 64)) + (1 : BitVec 64)) * (8 : BitVec 64)
    let p2 := stk + ((top <<< (2 : BitVec 64)) + (2 : BitVec 64)) * (8 : BitVec 64)
    let p3 := stk + ((top <<< (2 : BitVec 64)) + (3 : BitVec 64)) * (8 : BitVec 64)
    let m1 := storeMem m i64 p0 fr.origp; let m2 := storeMem m1 i64 p1 (BitVec.ofNat 64 fr.st)
    let m3 := storeMem m2 i64 p2 fr.slot2
    storeOk m i64 p0 ∧ storeOk m1 i64 p1 ∧ storeOk m2 i64 p2 ∧
    storeOk m3 i64 p3 ∧ Q (storeMem m3 i64 p3 fr.slot3) := by
  have hl : (linstFramesWords frames.reverse).length = 4 * frames.length := by
    rw [linstFramesWords_length, List.length_reverse]
  have hfa : ∀ (k : Nat) (x : List (BitVec 64)), x.length = 4 * frames.length + k →
      stk + ((top <<< (2 : BitVec 64)) + BitVec.ofNat 64 k) * (8 : BitVec 64) =
        stk + BitVec.ofNat 64 (8 * x.length) := fun k x hx => by
    rw [hx, hflen]; exact bv64_word4_off stk top k
  obtain ⟨o0, m1⟩ := bytes_u64_push1_step (p := stk + (top <<< (2 : BitVec 64)) * (8 : BitVec 64))
    fr.origp (by omega) (by omega) hm (by rw [hl, hflen]; exact bv64_word4_off0 stk top)
  obtain ⟨o1, m2⟩ := bytes_u64_push1_step
    (p := stk + ((top <<< (2 : BitVec 64)) + (1 : BitVec 64)) * (8 : BitVec 64))
    (BitVec.ofNat 64 fr.st) (by simp; omega) (by simp [hl]; omega) m1 (hfa 1 _ (by simp [hl]))
  obtain ⟨o2, m3⟩ := bytes_u64_push1_step
    (p := stk + ((top <<< (2 : BitVec 64)) + (2 : BitVec 64)) * (8 : BitVec 64)) fr.slot2
    (by simp; omega) (by simp [hl]; omega) m2 (hfa 2 _ (by simp [hl]))
  obtain ⟨o3, m4⟩ := bytes_u64_push1_step
    (p := stk + ((top <<< (2 : BitVec 64)) + (3 : BitVec 64)) * (8 : BitVec 64)) fr.slot3
    (by simp; omega) (by simp [hl]; omega) m3 (hfa 3 _ (by simp [hl]))
  rw [show (((linstFramesWords frames.reverse ++ [fr.origp]) ++ [BitVec.ofNat 64 fr.st]) ++
      [fr.slot2]) ++ [fr.slot3] = linstFramesWords (fr :: frames).reverse
    from by rw [linstFramesWords_rev_cons]; simp [LkLInstFrame.words, List.append_assoc],
    List.drop_drop, List.drop_drop, List.drop_drop] at m4
  exact ⟨o0, o1, o2, o3, hk _ m4⟩
private theorem lkLInst_pop_arith {tp : BitVec 64} {fr : LkLInstFrame} {rest : List LkLInstFrame}
    {tl : List UInt8} {cap : Nat} (hfl : rest.length + 1 = tp.toNat)
    (htl : 32 * (rest.length + 1) + tl.length = cap) :
    (tp - 1#64).toNat = rest.length ∧
    32 * rest.length + (bytes64 fr.words ++ tl).length = cap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
    show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, ?_⟩
  rw [List.length_append, bytes64_length]
  simp only [LkLInstFrame.words, List.length_cons, List.length_nil]; omega

/-! ## 3. Frame Semantics, Loop State, Invariants, & AST Extractors -/

private def LkLInstFrame.expectChild (fr : LkLInstFrame) : LkExpr :=
  match fr.orig with
  | .app fn arg => if fr.st = 0 then fn else arg
  | .lam _ ty b _ | .forallE _ ty b _ => if fr.st = 0 then ty else b
  | .letE _ ty val b _ => if fr.st = 0 then ty else if fr.st = 1 then val else b
  | .mdata _ e' | .proj _ _ e' => e'
  | e => e

section FramePreds
variable {rt pool : BitVec 64} {σ : Type}
private abbrev LkLInstFrame.StWf (W : LkBaseWorld rt pool σ) (lps : List LkName)
    (lvs : List LkLevel) (s : σ) (fr : LkLInstFrame) : Prop :=
  match fr.orig with
  | .app fn _ => fr.st = 0 ∨ (fr.st = 1 ∧ W.RealE s (fn.instantiateLParamsPure lps lvs) fr.slot2)
  | .lam _ ty _ _ | .forallE _ ty _ _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ W.RealE s (ty.instantiateLParamsPure lps lvs) fr.slot2)
  | .letE _ ty val _ _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ W.RealE s (ty.instantiateLParamsPure lps lvs) fr.slot2) ∨
    (fr.st = 2 ∧ W.RealE s (ty.instantiateLParamsPure lps lvs) fr.slot2 ∧
      W.RealE s (val.instantiateLParamsPure lps lvs) fr.slot3)
  | .mdata _ _ | .proj _ _ _ => fr.st = 0 | _ => False
private def LkLInstFrame.Wf (W : LkBaseWorld rt pool σ) (lps : List LkName) (lvs : List LkLevel)
    (s : σ) (fr : LkLInstFrame) : Prop :=
  W.RealE s fr.orig fr.origp ∧ lkExprLevelsDepthLt fr.orig (2 ^ 63) ∧ fr.StWf W lps lvs s
private theorem lkLInstFrame_wf_step {W : LkBaseWorld rt pool σ} {lps : List LkName}
    {lvs : List LkLevel} {s s' : σ} {fr : LkLInstFrame} (hst : W.Step s s')
    (hwf : fr.Wf W lps lvs s) : fr.Wf W lps lvs s' := by
  rcases fr with ⟨orig, origp, st, s2, s3⟩; rcases hwf with ⟨hr, hd, hm⟩
  refine ⟨W.realE_mono hst hr, hd, ?_⟩
  cases orig with
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases hm with h0 | ⟨h1, h2⟩; exact Or.inl h0; exact Or.inr ⟨h1, W.realE_mono hst h2⟩
  | letE _ _ _ _ _ =>
    rcases hm with h0 | ⟨h1, h2⟩ | ⟨h2, ha, hb⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨h1, W.realE_mono hst h2⟩)
    · exact Or.inr (Or.inr ⟨h2, W.realE_mono hst ha, W.realE_mono hst hb⟩)
  | _ => exact hm
private def LkLInstFramesOk (W : LkBaseWorld rt pool σ) (lps : List LkName) (lvs : List LkLevel)
    (e0 : LkExpr) (s : σ) : List LkLInstFrame → LkExpr → Prop
  | [], topE => topE = e0
  | fr :: rest, topE =>
    fr.Wf W lps lvs s ∧ fr.expectChild = topE ∧ LkLInstFramesOk W lps lvs e0 s rest fr.orig
private theorem lkLInstFramesOk_step {W : LkBaseWorld rt pool σ} {lps : List LkName}
    {lvs : List LkLevel} {e0 : LkExpr} {s s' : σ} {frames : List LkLInstFrame} {topE : LkExpr}
    (hst : W.Step s s') (hok : LkLInstFramesOk W lps lvs e0 s frames topE) :
    LkLInstFramesOk W lps lvs e0 s' frames topE := by
  induction frames generalizing topE with
  | nil => exact hok
  | cons _ _ ih =>
    rcases hok with ⟨hwf, hexp, hrest⟩; exact ⟨lkLInstFrame_wf_step hst hwf, hexp, ih hrest⟩
private theorem lkLInstFramesOk_topE_depth {W : LkBaseWorld rt pool σ} {lps : List LkName}
    {lvs : List LkLevel} {e0 : LkExpr} {s : σ} {frames : List LkLInstFrame} {topE : LkExpr}
    (hd0 : lkExprLevelsDepthLt e0 (2 ^ 63)) (hok : LkLInstFramesOk W lps lvs e0 s frames topE) :
    lkExprLevelsDepthLt topE (2 ^ 63) := by
  cases frames with
  | nil => subst hok; exact hd0
  | cons fr _ =>
    rcases fr with ⟨orig, _, st, _, _⟩; rcases hok with ⟨⟨_, hd, _⟩, hexp, _⟩
    dsimp only [LkLInstFrame.expectChild] at hexp
    cases orig <;> dsimp only at hexp <;> try (subst hexp; exact hd)
    all_goals split at hexp <;> (try split at hexp) <;> subst hexp <;>
      first | exact hd.1 | exact hd.2.1 | exact hd.2.2 | exact hd.2
private theorem lkLInstFramesOk_topE_reduced {W : LkBaseWorld rt pool σ} {lps : List LkName}
    {lvs : List LkLevel} {e0 : LkExpr} {s : σ} {frames : List LkLInstFrame} {topE : LkExpr}
    (hred0 : lkExprLevelsReduced e0) (hok : LkLInstFramesOk W lps lvs e0 s frames topE) :
    lkExprLevelsReduced topE := by
  induction frames generalizing topE with
  | nil => subst hok; exact hred0
  | cons fr rest ih =>
    rcases hok with ⟨_, hexp, hrest⟩
    have hr := ih hrest
    dsimp only [LkLInstFrame.expectChild] at hexp
    cases ho : fr.orig <;> rw [ho] at hr hexp <;> dsimp only at hexp <;>
      try (subst hexp; exact hr)
    all_goals split at hexp <;> (try split at hexp) <;> subst hexp <;>
      first | exact hr.1 | exact hr.2.1 | exact hr.2.2 | exact hr.2
end FramePreds

private abbrev LInstLoopTs : List Ty := [i64, i64, i64, i64, i32, i64, i32]
private abbrev LInstAscTs : List Ty := [i64, i64, i32, i64, i32]

private structure LkLInstEnv (Γ : Env) : Prop where
  mk ::
  (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
  (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
  (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
  (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
  (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
  (hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec)
  (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
  (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec)
  (hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateSpec)
  (hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateSpec)
  (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
  (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
  (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec)
  (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec)
  (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec)
  (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32))
  (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32))
  (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec)
  (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec)
  (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec)

private structure LkLInstLoopSt (σ : Type) (craw : BitVec 64) where
  mk ::
  (cap stk top cur : BitVec 64) (hasRes : BitVec 32) (res : BitVec 64) (oom : BitVec 32)
  (stW : σ) (ext : AllocMap) (cb : LkRepCacheBuf craw) (stkCap : Nat)
  (frames : List LkLInstFrame) (tail : List UInt8) (topE : LkExpr)

private def LkLInstLoopSt.proj {σ : Type} {craw : BitVec 64}
    (st : LkLInstLoopSt σ craw) : Tup Val LInstLoopTs :=
  (st.cap, st.stk, st.top, st.cur, st.hasRes, st.res, st.oom, ())
private def LkLInstLoopSt.meas {σ : Type} {craw : BitVec 64} (st : LkLInstLoopSt σ craw) : Nat :=
  (if st.oom = 0#32 then 1 else 0) +
  lkExprStackWork (st.frames.map fun fr => (fr.orig, fr.st)) +
  (if st.hasRes = 0#32 then lkExprDfsWork st.topE else 0)

section LInstPreds
variable {rt pool craw : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
  (s0 : σ) (ext0 : AllocMap) (crawCap : Nat) (e0 : LkExpr) (lps : List LkName) (lvs : List LkLevel)
private def LkLInstLoopInv (st : LkLInstLoopSt σ craw) : Prop :=
  W.Step s0 st.stW ∧ st.stk ≠ 0#64 ∧ st.stk ≠ craw ∧ ext0 st.stk = none ∧
  cacheBaseExt craw st.cb st.ext =
    AllocMap.insert (AllocMap.insert ext0 craw crawCap) st.stk st.stkCap ∧
  st.cb.Wf st.ext (W.RealE st.stW) (lkInstLPFn lps lvs) ∧ st.frames.length = st.top.toNat ∧
  st.top.toNat ≤ st.cap.toNat ∧ 0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  32 * st.cap.toNat ≤ st.stkCap ∧ st.stkCap < 2 ^ 64 ∧ st.stk.toNat + st.stkCap < 2 ^ 64 ∧
  32 * st.frames.length + st.tail.length = st.stkCap ∧ (st.oom = 0#32 ∨ st.oom = 1#32) ∧
  (st.oom = 0#32 → (st.hasRes = 0#32 ∨ st.hasRes = 1#32) ∧
    LkLInstFramesOk W lps lvs e0 st.stW st.frames st.topE ∧
    (st.hasRes = 0#32 → W.RealE st.stW st.topE st.cur) ∧
    (st.hasRes = 1#32 → W.RealE st.stW (st.topE.instantiateLParamsPure lps lvs) st.res)) ∧
  (∀ fr ∈ st.frames, W.ValidObj st.stW fr.slot2 ∧ W.ValidObj st.stW fr.slot3)
private def LkLInstLoopMem (F1 : Mem 64 → Prop) (st : LkLInstLoopSt σ craw) : Mem 64 → Prop :=
  W.Inv st.stW st.ext ⋆ st.cb.mem ⋆
    bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1
private def LkLInstBrkInv (st : LkLInstLoopSt σ craw) : Prop :=
  LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st ∧
  (st.oom = 0#32 → st.frames = [] ∧ W.RealE st.stW (e0.instantiateLParamsPure lps lvs) st.res)
private abbrev LInstContOk (F1 : Mem 64 → Prop) (st : LkLInstLoopSt σ craw)
    (K : Cont LInstLoopTs) : Prop :=
  ∀ (st' : LkLInstLoopSt σ craw) m', st'.meas < st.meas →
    LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st' → LkLInstLoopMem W F1 st' m' → K st'.proj m'
private abbrev LInstAscContOk (F1 : Mem 64 → Prop) (st : LkLInstLoopSt σ craw)
    (K : Cont LInstAscTs) : Prop :=
  ∀ (st' : LkLInstLoopSt σ craw) m', st'.meas < st.meas →
    LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st' → LkLInstLoopMem W F1 st' m' →
    st'.cap = st.cap → st'.stk = st.stk →
    K (st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m'
end LInstPreds

private def kLet {ts : List Ty} (x : Tup Val ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kLoad (x : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (t := t') _ k => if h : t' = i64 then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kCall {bs : List Ty} (x : Tup Val bs) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := bs') _ k _ => if h : bs' = bs then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kJnzT : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
private def kJnzE : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
private def kGrpB0 {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kGrpE {ts : List Ty} (J : Cont ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private abbrev kF (e : Expr Val Cont [i64]) := e |> kLet (ts := [Ty.bool]) (false, ()) |> kJnzE
private abbrev kL0 (e : Expr Val Cont [i64]) := e |> kLet (ts := [i64]) (0#64, ())

section LInstExprs
variable (rt pool e0p psp vsp craw sraw : BitVec 64)
private def linstLoopRoot : Expr Val Cont [i64] :=
  lk_expr_instantiate_lparams_body Val Cont (rt, pool, e0p, psp, vsp, ())
  |> kGrpE (ts := []) (fun _ _ => True)
  |> kL0 |> kF |> kL0 |> kF |> kCall (bs := [i32]) (1#32, ()) |> kF
  |> kCall (bs := [i64]) (craw, ()) |> kF
  |> kCall (bs := []) () |> kL0 |> kCall (bs := [i64]) (sraw, ()) |> kF
private def linstAfterExpr (B : Cont LInstLoopTs) (st : Tup Val LInstLoopTs) :=
  linstLoopRoot rt pool e0p psp vsp craw sraw |> kGrpB0 B st
private def linstIterExpr (B L : Cont LInstLoopTs) (st : Tup Val LInstLoopTs) :=
  linstLoopRoot rt pool e0p psp vsp craw sraw |> kGrpE B |> kGrpB0 L st
private def linstDescentExpr (B L Jc : Cont LInstLoopTs) (st : Tup Val LInstLoopTs) :=
  linstIterExpr rt pool e0p psp vsp craw sraw B L st
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT |> kGrpE Jc
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT
private def linstDescentTagExpr (B L Jc Jd3 : Cont LInstLoopTs) (tag : BitVec 32)
    (st : Tup Val LInstLoopTs) :=
  linstDescentExpr rt pool e0p psp vsp craw sraw B L Jc st
  |> kGrpE (ts := LInstLoopTs) (fun _ _ => True) |> kCall (bs := [i32]) (1#32, ()) |> kF
  |> kGrpB0 (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> kGrpE (ts := LInstLoopTs) (fun _ _ => True) |> kF
  |> kCall (bs := [i32]) (tag, ()) |> kGrpE Jd3 |> kLet (ts := [Ty.bool]) (true, ())
private def linstAscentExpr (B L Jc : Cont LInstLoopTs) (st : Tup Val LInstLoopTs) :=
  linstIterExpr rt pool e0p psp vsp craw sraw B L st
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT |> kGrpE Jc
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzE
private def linstAscentTailExpr (B L Jc : Cont LInstLoopTs) (Ja1 : Cont LInstAscTs)
    (origp fst : BitVec 64) (tag : BitVec 32) (st : Tup Val LInstLoopTs) :=
  let tm1 := st.snd.snd.fst - (1 : BitVec 64)
  linstAscentExpr rt pool e0p psp vsp craw sraw B L Jc st |> kF
  |> kLet (ts := [i64]) (tm1, ()) |> kLet (ts := [i64]) (tm1 <<< (2 : BitVec 64), ())
  |> kL0 |> kL0 |> kLoad origp |> kL0 |> kL0 |> kL0 |> kLoad fst
  |> kCall (bs := [i32]) (tag, ()) |> kGrpE (ts := LInstAscTs) (fun _ _ => True)
  |> kF |> kGrpE Ja1 |> kGrpE (ts := []) (fun _ _ => True) |> kF |> kF
end LInstExprs

/-! ## 4. Loop Transition Lemmas & Shared Helpers -/

section LInstLoopHelpers

variable {Γ : Env} {rt pool e0p psp vsp craw sraw : BitVec 64} {σ : Type}
  {W : LkBaseWorld rt pool σ} {s0 : σ} {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr}
  {lps : List LkName} {lvs : List LkLevel} {F1 : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

private theorem region_craw_rejoin {A F : Mem 64 → Prop} {m : Mem 64}
    (hle : 408 ≤ crawCap) (hlt : crawCap < 2 ^ 64)
    (hm : (A ⋆ region craw 408 ⋆ (region (craw + 408#64) (crawCap - 408) ⋆ F)) m) :
    (A ⋆ region craw crawCap ⋆ F) m := by
  rw [region_split_at (p := craw) (a := 408) (b := crawCap) hle (by omega)]; fperm hm

private theorem lkLInstLoopInv_set_oom {st : LkLInstLoopSt σ craw} {sw' : σ} {res' : BitVec 64}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hstep : W.Step st.stW sw') :
    LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs
      { st with res := res', oom := 1#32, stW := sw' } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, hfv⟩
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, h4, lkRepCacheBuf_wf_step W hstep (fun _ => rfl) h5,
    h6, h7, h8, h9, h10, h11, h12, h13, Or.inr rfl, (fun h => by cases h),
    fun f hf => ⟨W.valid_mono hstep (hfv f hf).1, W.valid_mono hstep (hfv f hf).2⟩⟩

private theorem lkLInstLoopInv_set_res {st : LkLInstLoopSt σ craw}
    {sw' : σ} {ext' : AllocMap} {cb' : LkRepCacheBuf craw} {res' : BitVec 64}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hoom0 : st.oom = 0#32)
    (hstep : W.Step st.stW sw')
    (hbase' : cacheBaseExt craw cb' ext' = cacheBaseExt craw st.cb st.ext)
    (hcbWf' : cb'.Wf ext' (W.RealE sw') (lkInstLPFn lps lvs))
    (hres : W.RealE sw' (st.topE.instantiateLParamsPure lps lvs) res') :
    LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs
      { st with hasRes := 1#32, res := res', stW := sw', ext := ext', cb := cb' } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, _, hok, hfv⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, hbase'.trans h4, hcbWf',
    h6, h7, h8, h9, h10, h11, h12, h13, Or.inl hoom0,
    fun _ => ⟨Or.inr rfl, lkLInstFramesOk_step hstep hfrs, (fun h => by cases h), fun _ => hres⟩,
    fun f hf => ⟨W.valid_mono hstep (hfv f hf).1, W.valid_mono hstep (hfv f hf).2⟩⟩

private theorem lkLInstLoopInv_advance {st : LkLInstLoopSt σ craw}
    {fr fr' : LkLInstFrame} {rest : List LkLInstFrame} {ch : LkExpr} {chp : BitVec 64}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (horigEq : fr'.orig = fr.orig)
    (hfrWf' : fr'.Wf W lps lvs st.stW) (hexp' : fr'.expectChild = ch)
    (hchR : W.RealE st.stW ch chp)
    (hfrVal' : (W.ValidObj st.stW fr.slot2 ∧ W.ValidObj st.stW fr.slot3) →
      W.ValidObj st.stW fr'.slot2 ∧ W.ValidObj st.stW fr'.slot3) :
    LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs { st with
      cur := chp, hasRes := 0#32, res := 0#64, frames := fr' :: rest, topE := ch } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, hok, hfv⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0; rw [hfrEq] at hfrs h6 h13 hfv; rcases hfrs with ⟨_, _, hrest⟩
  exact ⟨h0, h1, h2, h3, h4, h5, by simpa using h6, h7, h8, h9, h10, h11, h12, by simpa using h13,
    Or.inl hoom0, fun _ => ⟨Or.inl rfl, ⟨hfrWf', hexp', horigEq ▸ hrest⟩,
      fun _ => hchR, (fun h => by cases h)⟩,
    fun f hf => by
      rcases List.mem_cons.mp hf with rfl | h
      · exact hfrVal' (hfv fr List.mem_cons_self)
      · exact hfv f (List.mem_cons_of_mem fr h)⟩

private theorem lkLInstLoopInv_pop_oom {st : LkLInstLoopSt σ craw}
    {fr : LkLInstFrame} {rest : List LkLInstFrame} {sw' : σ}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hstep : W.Step st.stW sw') :
    LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs { st with
      top := st.top - 1#64, oom := 1#32, stW := sw',
      frames := rest, tail := bytes64 fr.words ++ st.tail } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, hfv⟩
  rw [hfrEq] at hfv; rw [hfrEq, List.length_cons] at h6 h13
  obtain ⟨hsub, hpop⟩ := lkLInst_pop_arith h6 h13
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, h4, lkRepCacheBuf_wf_step W hstep (fun _ => rfl) h5,
    hsub.symm, by dsimp only; omega, h8, h9, h10, h11, h12, hpop, Or.inr rfl, (fun h => by cases h),
    fun f hf => let h := hfv f (List.mem_cons_of_mem fr hf)
      ⟨W.valid_mono hstep h.1, W.valid_mono hstep h.2⟩⟩

private theorem lkLInstLoopInv_pop_ok {st : LkLInstLoopSt σ craw}
    {fr : LkLInstFrame} {rest : List LkLInstFrame}
    {sw' : σ} {ext' : AllocMap} {cb' : LkRepCacheBuf craw} {out : BitVec 64}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hstep : W.Step st.stW sw')
    (hbase' : cacheBaseExt craw cb' ext' = cacheBaseExt craw st.cb st.ext)
    (hcbWf' : cb'.Wf ext' (W.RealE sw') (lkInstLPFn lps lvs))
    (hout : W.RealE sw' (fr.orig.instantiateLParamsPure lps lvs) out) :
    LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs { st with
      top := st.top - 1#64, hasRes := 1#32, res := out, stW := sw', ext := ext', cb := cb',
      frames := rest, tail := bytes64 fr.words ++ st.tail, topE := fr.orig } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, _, hok, hfv⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0; rw [hfrEq] at hfrs hfv; rcases hfrs with ⟨_, _, hrest⟩
  rw [hfrEq, List.length_cons] at h6 h13; obtain ⟨hsub, hpop⟩ := lkLInst_pop_arith h6 h13
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, hbase'.trans h4, hcbWf', hsub.symm,
    by dsimp only; omega, h8, h9, h10, h11, h12, hpop, Or.inl hoom0,
    fun _ => ⟨Or.inr rfl, lkLInstFramesOk_step hstep hrest, (fun h => by cases h), fun _ => hout⟩,
    fun f hf => let h := hfv f (List.mem_cons_of_mem fr hf)
      ⟨W.valid_mono hstep h.1, W.valid_mono hstep h.2⟩⟩

private theorem lkLInst_push_work_lt (e ch : LkExpr)
    (hch : match e with
      | .app fn _ => ch = fn | .lam _ ty _ _ | .forallE _ ty _ _ | .letE _ ty _ _ _ => ch = ty
      | .mdata _ e' | .proj _ _ e' => ch = e' | _ => False) :
    lkExprFrameWork e 0 + lkExprDfsWork ch < lkExprDfsWork e := by
  cases e with
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    dsimp only at hch; subst hch; simp only [lkExprFrameWork, lkExprDfsWork]; omega
  | _ => exact False.elim hch

private abbrev wasSharedExpr (origp : BitVec 64) (Jws : Cont [i32]) : Expr Val Cont [i64] :=
  .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var origp, ()) fun p =>
    .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
            args := (.var p.fst, .imm 0, ()) } fun p1 =>
      .jnz (.var p1.fst) (.jump Jws (.imm 1, ())) (.jump Jws (.imm 0, ()))

private theorem lk_linst_was_shared_join (env : LkLInstEnv Γ) (ops : LkExprWorldOps W)
    {s1 : σ} {ext1 : AllocMap} {e : LkExpr} {ep : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {body : Tup Val [i32] → Expr Val Cont [i64]} (he : W.RealE s1 e ep) (hm : (W.Inv s1 ext1 ⋆ F) m)
    (hbody : ∀ ws : BitVec 32, wp Γ Q X (body (ws, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons body .nil)
      fun Jws => wasSharedExpr ep Jws.fst) m :=
  wp_join_state1 (t := i32) (α := BitVec 32) id (fun _ ml => m = ml)
    (fun _ ws _ h => h ▸ hbody ws) fun Jws hJws => by
      refine wpCall env.hUnsh <| ops.expr_is_unshared_ok he hm fun b hb => ?_; fsimp [wpu]
      rcases hb with rfl | rfl
      · exact jnz_p rfl (hJws 1#32 m rfl)
      · exact jnz_np (by decide) (hJws 0#32 m rfl)

/-! ## 5. OOM Cleanup & Final Teardown (`lk_linst_after_loop_wp`) -/

private theorem lk_linst_oom_dec_slot_wp (env : LkLInstEnv Γ) {st : LkLInstLoopSt σ craw}
    {fr : LkLInstFrame} {rest : List LkLInstFrame} {tl : List UInt8} {sw : σ} {tp : BitVec 64}
    {m1 : Mem 64} {J : Cont []} (j : Nat) (v : BitVec 64) (thr : Nat) (hj : j < 4)
    (hv : fr.words[j]'(by simp [LkLInstFrame.words]; omega) = v) (hvVal : W.ValidObj sw v)
    (htpSub : (tp - 1#64).toNat = rest.length) (hfitL : 32 * (rest.length + 1) + tl.length < 2 ^ 64)
    (hm1 : (W.Inv sw st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ tl) ⋆ F1) m1)
    (hJ : ∀ sw' m', W.Step sw sw' ∧ (W.Inv sw' st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ tl) ⋆ F1) m' → J () m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .cmp .uge i64 .bool (by decide),
               args := (.var (BitVec.ofNat 64 fr.st), .imm thr, ()) } fun p1 =>
        .jnz (.var p1.fst)
          (.let_ { sig := [i64, i64], code := .add i64,
                   args := (.var ((tp - 1#64) <<< (2 : BitVec 64)), .imm j, ()) } fun p2 =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.var p2.fst, .imm 8, ()) }
              fun p3 =>
              .let_ { sig := [i64, i64], code := .add i64, args := (.var st.stk, .var p3.fst, ()) }
                fun p4 => .load i64 (.var p4.fst) fun ld =>
                  .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ld, ())
                    fun _ => .jump J ()) (.jump J ())) m1 := by
  fsimp [wpu]; by_cases hge : (BitVec.ofNat 64 thr).ule (BitVec.ofNat 64 fr.st) = true
  · refine jnz_t hge ?_
    have haddr := bv64_word4_off st.stk (tp - 1#64) j; rw [htpSub] at haddr
    refine stk4_load_word j v hj hv hfitL (by fperm hm1 :
      (bytes st.stk _ ⋆ (W.Inv sw st.ext ⋆ st.cb.mem ⋆ F1)) m1) haddr ?_
    exact wpCall env.hDec <| W.dec_ok hvVal (by fperm hm1 :
      (W.Inv sw st.ext ⋆ (st.cb.mem ⋆ bytes st.stk _ ⋆ F1)) m1)
      fun _ sw' m' hstep hm' => hJ sw' m' ⟨hstep, by fperm hm'⟩
  · exact jnz_f (Bool.eq_false_iff.mpr hge) (hJ sw m1 ⟨W.step_refl _, hm1⟩)

private theorem lk_linst_after_loop_wp (env : LkLInstEnv Γ) (ops : LkExprWorldOps W)
    {F : Mem 64 → Prop} {B : Cont LInstLoopTs} {st : LkLInstLoopSt σ craw} {m : Mem 64}
    (hcraw0 : craw ≠ 0#64) (hcrawNone : ext0 craw = none)
    (hcrawLe : 408 ≤ crawCap) (hcrawLt : crawCap < 2 ^ 64)
    (hQ0 : ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s0 s' → (W.Inv s' ext0 ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (e0.instantiateLParamsPure lps lvs) r)) → Q (r, ()) m')
    (hbrk : LkLInstBrkInv W s0 ext0 crawCap e0 lps lvs st)
    (hm : LkLInstLoopMem W (region (craw + 408#64) (crawCap - 408) ⋆ F) st m) :
    wp Γ Q X (linstAfterExpr rt pool e0p psp vsp craw sraw B st.proj) m := by
  rcases hbrk with ⟨⟨hstep0, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe,
    _, hcapLe, _, hstkCapLt, _, htotLen, hoomOr, _, hfv0⟩, hokDone⟩
  let F2 := region (craw + 408#64) (crawCap - 408) ⋆ F
  dsimp only [linstAfterExpr, linstLoopRoot, kF, kL0, kLet, kCall, kJnzE, kGrpB0, kGrpE,
    lk_expr_instantiate_lparams_body, Blocks.get, LkLInstLoopSt.proj]
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × σ × List LkLInstFrame × List UInt8) (fun a => (a.1, a.2.1, ()))
    (fun a m1 => let (_, res', sw', frs', tl') := a
      W.Step st.stW sw' ∧ 32 * frs'.length + tl'.length = st.stkCap ∧
      (res' = 0#64 ∨ (res' ≠ 0#64 ∧ W.RealE sw' (e0.instantiateLParamsPure lps lvs) res')) ∧
      (W.Inv sw' st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (linstFramesWords frs'.reverse) ++ tl') ⋆ F2) m1) ?_ ?_
  · rintro _Jd ⟨_, res', sw', frs', tl'⟩ m1 ⟨hsw', hlen', hres', hm1⟩; dsimp only [Blocks.get]
    obtain ⟨hstkSome, _⟩ := cacheBaseExt_stk_some hstkCraw hbase
    obtain ⟨hcbPres, heraseBase⟩ := cacheBaseExt_erase_stk hstkCraw hstkNone hbase
    have hbsLen : (bytes64 (linstFramesWords frs'.reverse) ++ tl').length = st.stkCap := by
      rw [List.length_append, bytes64_length, linstFramesWords_length, List.length_reverse]; omega
    refine wpCall env.hFree <| W.free_ok hstk0 hstkSome
      (bytes_to_region_sep (A := W.Inv sw' st.ext) (B := st.cb.mem ⋆ F2) hbsLen
        (by fperm hm1)) fun m2 hm2 => ?_
    apply wp_call_of_spec; apply env.hRepDes; dsimp only [vals, Arg.val]
    refine ops.rep_cache_destroy_ok (F := F2) (lkRepCacheBuf_wf_step W hsw' hcbPres hcbWf)
      (by dsimp only [Arg.val] at hm2; fperm hm2 : (W.Inv sw' _ ⋆ st.cb.mem ⋆ F2) m2)
      fun s3 m3 hst23 hm3 => ?_
    rw [show (if st.cb.es = craw then AllocMap.erase st.ext st.stk
        else AllocMap.erase (AllocMap.erase st.ext st.stk) st.cb.es) =
        AllocMap.insert ext0 craw crawCap from heraseBase] at hm3
    apply wp_call_of_spec; apply env.hFree; dsimp only [vals, Arg.val]
    refine W.free_ok hcraw0 (by simp [AllocMap.insert])
      (region_craw_rejoin hcrawLe hcrawLt hm3) fun m4 hm4 => ?_
    rw [allocMap_erase_insert_self hcrawNone] at hm4
    refine hQ0 res' s3 m4 (W.step_trans (W.step_trans hstep0 hsw') hst23) hm4 ?_
    rcases hres' with rfl | ⟨hne, hr⟩; exact Or.inl rfl; exact Or.inr ⟨hne, W.realE_mono hst23 hr⟩
  · intro Jd hJd; rcases hoomOr with hoom0 | hoom1
    · rw [hoom0]; fsimp [wpu]
      exact jnz_ne_f rfl (hJd (st.top, st.res, st.stW, st.frames, st.tail) m ⟨W.step_refl _,
        htotLen,
        by by_cases h : st.res = 0#64; exact Or.inl h; exact Or.inr ⟨h, (hokDone hoom0).2⟩, hm⟩)
    · rw [hoom1]; fsimp [wpu]; refine jnz_ne_t (by decide) ?_
      refine wp_while_record (ts := [i64]) (α := BitVec 64 × σ × List LkLInstFrame × List UInt8)
        (fun a => (a.1, ())) (fun a => a.2.2.1.length)
        (fun a => let (tp, sw, frs, tl) := a
          W.Step st.stW sw ∧ frs.length = tp.toNat ∧ tp.toNat ≤ 0x01000000 ∧
          32 * frs.length + tl.length = st.stkCap ∧
          (∀ fr ∈ frs, W.ValidObj sw fr.slot2 ∧ W.ValidObj sw fr.slot3))
        (fun a => let (_, sw, frs, tl) := a
          W.Inv sw st.ext ⋆ st.cb.mem ⋆
            bytes st.stk (bytes64 (linstFramesWords frs.reverse) ++ tl) ⋆ F2) emp
        (fun _L hL => hL (st.top, st.stW, st.frames, st.tail) m
          ⟨W.step_refl _, hflen, by omega, htotLen, hfv0⟩ (by rw [sep_emp]; exact hm))
        fun _L ⟨tp, sw, frs, tl⟩ m1 ⟨hsw, hfl, htpLe, htlLen, hfrV⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; dsimp only [Blocks.get] at hm1 ⊢
      cases frs with
      | nil =>
        have htp0 : tp = 0#64 := BitVec.eq_of_toNat_eq (by
          simp only [List.length_nil] at hfl; change tp.toNat = 0; omega)
        subst htp0; fsimp [wpu]
        exact jnz_f (by decide) (hJd (0#64, 0#64, sw, [], tl) m1 ⟨hsw, htlLen, Or.inl rfl, hm1⟩)
      | cons fr rest =>
        simp only [List.length_cons] at hfl htlLen
        obtain ⟨htpSub, htlPop⟩ := lkLInst_pop_arith (fr := fr) hfl htlLen
        have hgt : (0#64 : BitVec 64).ult tp = true := by unfold BitVec.ult; simp; omega
        have hfitL : 32 * (rest.length + 1) + tl.length < 2 ^ 64 := by omega
        have haddr1 := bv64_word4_off st.stk (tp - 1#64) 1; rw [htpSub] at haddr1
        fsimp [wpu]; refine jnz_t hgt ?_
        refine stk4_load_word 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL
          (by fperm hm1 : (bytes st.stk _ ⋆ (W.Inv sw st.ext ⋆ st.cb.mem ⋆ F2)) m1) haddr1 ?_
        let Pdec : σ → σ → Mem 64 → Prop := fun sw0 swk mk => W.Step sw0 swk ∧
          (W.Inv swk st.ext ⋆ st.cb.mem ⋆
            bytes st.stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ tl) ⋆ F2) mk
        refine wp_join_state0 (Pdec sw) ?_ fun _ hJ1 => lk_linst_oom_dec_slot_wp (F1 := F2)
          env 2 fr.slot2 1 (by decide) rfl (hfrV fr List.mem_cons_self).1 htpSub hfitL hm1 hJ1
        rintro _ sw2 m2 ⟨hst12, hm2⟩
        refine wp_join_state0 (Pdec sw2) ?_ fun _ hJ2 => lk_linst_oom_dec_slot_wp (F1 := F2)
          env 3 fr.slot3 2 (by decide) rfl (W.valid_mono hst12 (hfrV fr List.mem_cons_self).2)
          htpSub hfitL hm2 hJ2
        rintro _ sw3 m3 ⟨hst23, hm3⟩; rw [bytes64_linst_pop] at hm3
        have hst13 := W.step_trans hst12 hst23
        exact ih (tp - 1#64, sw3, rest, bytes64 fr.words ++ tl) m3 (by simp)
          ⟨W.step_trans hsw hst13, htpSub.symm, by omega, htlPop,
            fun f hf => let h := hfrV f (List.mem_cons_of_mem fr hf)
              ⟨W.valid_mono hst13 h.1, W.valid_mono hst13 h.2⟩⟩ (by rw [sep_emp]; exact hm3)

/-! ## 6. Descent Helpers (`sort`, `const`, `push`, & `lk_linst_descent_wp`) -/

private theorem lk_linst_inc_res_wp (env : LkLInstEnv Γ)
    {st : LkLInstLoopSt σ craw} {p : BitVec 64} {m : Mem 64} {J : Cont LInstLoopTs}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hoom0 : st.oom = 0#32)
    (hhr0 : st.hasRes = 0#32) (hp : W.RealE st.stW (st.topE.instantiateLParamsPure lps lvs) p)
    (hm : (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1)) m)
    (hJ : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st J) :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ()) fun _ =>
      .jump J (.var st.cap, .var st.stk, .var st.top, .var st.cur, .imm 1, .var p, .var st.oom,
        ())) m := by
  unfold LInstContOk LkLInstLoopMem at hJ
  refine wpCall env.hInc <| W.inc_ok (W.valid_of_realE hp) hm fun sw' m1 hst1 hm1 =>
    hJ { st with hasRes := 1#32, res := p, stW := sw' } m1
      (by dsimp only [LkLInstLoopSt.meas]; rw [hoom0, hhr0]
          have := lkExprDfsWork_ge2 st.topE; simp; omega)
      (lkLInstLoopInv_set_res hinv hoom0 hst1 rfl
        (lkRepCacheBuf_wf_step W hst1 (fun _ => rfl) hinv.2.2.2.2.2.1) (W.realE_mono hst1 hp))
      (by dsimp only; fperm hm1)

private abbrev leafPostMkGroupExpr (rt craw : BitVec 64) (st : LkLInstLoopSt σ craw)
    (out : BitVec 64) (Jleaf : Cont [i32, i64, i32]) : Expr Val Cont [i64] :=
  .group (sig := [[i32, i32]])
    (fun _ => .cons (fun p => .jump Jleaf (.var p.fst, .var out, .var p.snd.fst, ())) .nil)
    fun Jm =>
      .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
              args := (.var out, .imm 0, ()) } fun pc =>
        .jnz (.var pc.fst) (.jump Jm.fst (.var st.hasRes, .imm 1, ()))
          (.group (sig := [[]])
            (fun _ => .cons (fun _ => .jump Jm.fst (.imm 1, .var st.oom, ())) .nil)
            fun J2 =>
              .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var st.cur, ()) fun pu =>
                .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                        args := (.var pu.fst, .imm 0, ()) } fun pu0 =>
                  .jnz (.var pu0.fst)
                    (.call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64])
                      (bs := [i64]) (.var rt, .var craw, .var st.cur, .imm 0, .var out, ())
                      fun _ => .jump J2.fst ())
                    (.jump J2.fst ()))

private theorem lk_linst_leaf_post_mk_wp (env : LkLInstEnv Γ) (ops : LkExprWorldOps W)
    {st : LkLInstLoopSt σ craw} {sw1 : σ} {out : BitVec 64} {m1 : Mem 64}
    {Jleaf : Cont [i32, i64, i32]}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (hst1 : W.Step st.stW sw1)
    (hout : out = 0#64 ∨ (out ≠ 0#64 ∧ W.RealE sw1 (st.topE.instantiateLParamsPure lps lvs) out))
    (hm1 : (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1) m1)
    (hJleaf : ∀ (st' : LkLInstLoopSt σ craw) m', st'.meas < st.meas →
      LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st' → LkLInstLoopMem W F1 st' m' →
      st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
      Jleaf (st'.hasRes, st'.res, st'.oom, ()) m') :
    wp Γ Q X (leafPostMkGroupExpr rt craw st out Jleaf) m1 := by
  have hcurR := W.realE_mono hst1 ((hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0).2.2.1 hhr0)
  have hcbWf1 := lkRepCacheBuf_wf_step W hst1 (fun _ => rfl) hinv.2.2.2.2.2.1
  unfold leafPostMkGroupExpr; refine wp_fwd_join fun Jm hJm => ?_; fsimp [wpu]
  by_cases hout0 : out = 0#64
  · exact jnz_p hout0 (hJm _ m1 (hJleaf { st with res := out, oom := 1#32, stW := sw1 } m1
      (by dsimp only [LkLInstLoopSt.meas]; rw [hoom0, hhr0]; simp)
      (lkLInstLoopInv_set_oom hinv hst1) hm1 rfl rfl rfl rfl))
  · refine jnz_np hout0 ?_
    have houtR : W.RealE sw1 (st.topE.instantiateLParamsPure lps lvs) out := by
      rcases hout with h0 | ⟨_, hr⟩; exact absurd h0 hout0; exact hr
    refine wp_join_state0 (α := σ × AllocMap × LkRepCacheBuf craw)
      (fun a m2 => let (sw2, ext2, cb2) := a
        W.Step sw1 sw2 ∧ cacheBaseExt craw cb2 ext2 = cacheBaseExt craw st.cb st.ext ∧
        cb2.Wf ext2 (W.RealE sw2) (lkInstLPFn lps lvs) ∧
        (W.Inv sw2 ext2 ⋆ cb2.mem ⋆
          bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1) m2) ?_ ?_
    · rintro _J2 ⟨sw2, ext2, cb2⟩ m2 ⟨hst12, hbase2, hcbWf2, hm2⟩
      exact hJm _ m2 (hJleaf { st with
          hasRes := 1#32, res := out, stW := sw2, ext := ext2, cb := cb2 } m2
        (by dsimp only [LkLInstLoopSt.meas]; rw [hoom0, hhr0]
            have := lkExprDfsWork_ge2 st.topE; simp; omega)
        (lkLInstLoopInv_set_res hinv hoom0 (W.step_trans hst1 hst12) hbase2 hcbWf2
          (W.realE_mono hst12 houtR)) hm2 rfl rfl rfl rfl)
    · intro J2 hJ2
      refine wpCall env.hUnsh <| ops.expr_is_unshared_ok hcurR
        (by fperm hm1 : (W.Inv sw1 st.ext ⋆
          (st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆
            F1)) m1) fun b hb => ?_
      fsimp [wpu]; rcases hb with rfl | rfl
      · refine jnz_p rfl (wpCall env.hRepIns <| ops.rep_cache_insert_ok hcbWf1 hcurR houtR
          (by fperm hm1 : (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆
            (bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1)) m1)
          fun _ sw2 ext2 cb2 m2 hst12 hext2 hcbWf2 hm2 =>
          hJ2 (sw2, ext2, cb2) m2 ⟨hst12, cacheBaseExt_insert_pres hext2, hcbWf2, by fperm hm2⟩)
      · exact jnz_np (by decide) (hJ2 (sw1, st.ext, st.cb) m1 ⟨W.step_refl _, rfl, hcbWf1, hm1⟩)

private theorem lk_linst_leaf_same_wp (env : LkLInstEnv Γ)
    {st : LkLInstLoopSt σ craw} {sw1 : σ} {nu : BitVec 64} {m1 : Mem 64}
    {Jleaf : Cont [i32, i64, i32]}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (hst1 : W.Step st.stW sw1)
    (hnuVal : W.ValidObj sw1 nu)
    (heqSelf : st.topE.instantiateLParamsPure lps lvs = st.topE)
    (hm1 : (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1) m1)
    (hJleaf : ∀ (st' : LkLInstLoopSt σ craw) m', st'.meas < st.meas →
      LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st' → LkLInstLoopMem W F1 st' m' →
      st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
      Jleaf (st'.hasRes, st'.res, st'.oom, ()) m') :
    wp Γ Q X (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var nu, ()) fun _ =>
      .call "lk_inc" (as := [i64]) (bs := []) (.var st.cur, ()) fun _ =>
        .jump Jleaf (.imm 1, .var st.cur, .var st.oom, ())) m1 := by
  have hcurR := ((hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0).2.2.1 hhr0)
  refine wpCall env.hDec <| W.dec_ok hnuVal (by fperm hm1 : (W.Inv sw1 st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1)) m1)
    fun _ sw2 m2 hst12 hm2 => wpCall env.hInc <| W.inc_ok
      (W.valid_mono (W.step_trans hst1 hst12) (W.valid_of_realE hcurR)) hm2
      fun sw3 m3 hst23 hm3 => ?_
  have hstAll := W.step_trans hst1 (W.step_trans hst12 hst23)
  exact hJleaf { st with hasRes := 1#32, res := st.cur, stW := sw3 } m3
    (by dsimp only [LkLInstLoopSt.meas]; rw [hoom0, hhr0]
        have := lkExprDfsWork_ge2 st.topE; simp; omega)
    (lkLInstLoopInv_set_res hinv hoom0 hstAll rfl
      (lkRepCacheBuf_wf_step W hstAll (fun _ => rfl) hinv.2.2.2.2.2.1)
      (by rw [heqSelf]; exact W.realE_mono hstAll hcurR))
    (by unfold LkLInstLoopMem; dsimp only; fperm hm3) rfl rfl rfl rfl

private theorem lk_linst_descent_sort_wp (env : LkLInstEnv Γ) (Lops : LkLevelWorldOps W)
    (Eops : LkExprWorldOps W) {u : LkLevel}
    {B L Jc Jd3 : Cont LInstLoopTs} {st : LkLInstLoopSt σ craw} {m : Mem 64}
    (hdetL : ∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2)
    (hpsNe : lps ≠ []) (hvsNe : lvs ≠ [])
    (hred0 : lkExprLevelsReduced e0)
    (hd0 : lkExprLevelsDepthLt e0 (2 ^ 63)) (hvOff : ∀ v ∈ lvs, v.getOffset < 2 ^ 63)
    (hpsR : W.RealNList s0 lps psp) (hvsR : W.RealLList s0 lvs vsp)
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (he : st.topE = .sort u)
    (hm : LkLInstLoopMem W F1 st m) (hJd3 : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st Jd3) :
    wp Γ Q X (linstDescentTagExpr rt pool e0p psp vsp craw sraw B L Jc Jd3
      (lkExprTag st.topE) st.proj |> kJnzT) m := by
  have hstep0 := hinv.1
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0
  have hcurR := hhr0Ok hhr0; have htopD := lkLInstFramesOk_topE_depth hd0 hfrs
  have htopR := lkLInstFramesOk_topE_reduced hred0 hfrs
  rw [he] at hcurR htopD htopR; unfold LkLInstLoopMem at hm
  unfold LInstContOk LkLInstLoopMem at hJd3
  have hm_w : (W.Inv st.stW st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1))
      m := by fperm hm
  dsimp only [linstDescentTagExpr, linstDescentExpr, linstIterExpr, linstLoopRoot, kF, kL0, kLet,
    kCall, kJnzT, kJnzE, kGrpB0, kGrpE, lk_expr_instantiate_lparams_body, Blocks.get,
    LkLInstLoopSt.proj]
  refine wpCall env.hGet <| Eops.expr_sort_level_ok hcurR hm_w fun up hupR =>
    wpCall env.hLvlInst ⟨σ, W, Lops, st.stW, st.ext, u, lps, lvs,
      st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1,
      hdetL, htopR, htopD, hvOff, hm_w, hupR, W.realNList_mono hstep0 hpsR,
      W.realLList_mono hstep0 hvsR, fun nu sw1 m1 hst1 hm1 hnu => ?_⟩
  refine wp_fwd_join fun Js1 hJs1 => ?_; fsimp [wpu]
  rcases hnu with rfl | ⟨hnuNe, hnuR⟩
  · exact jnz_p rfl (hJs1 _ m1 (hJd3 { st with oom := 1#32, stW := sw1 } m1
      (by dsimp only [LkLInstLoopSt.meas]; rw [hoom0, hhr0]; simp)
      (lkLInstLoopInv_set_oom hinv hst1) (by dsimp only; fperm hm1)))
  · refine jnz_np hnuNe (wp_fwd_join fun Js2 hJs2 => ?_); fsimp [wpu]
    have hJleaf : ∀ (st' : LkLInstLoopSt σ craw) m', st'.meas < st.meas →
        LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st' → LkLInstLoopMem W F1 st' m' →
        st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
        Js2 (st'.hasRes, st'.res, st'.oom, ()) m' := fun st' m' hmt hi' hm' hc hs ht hcu =>
      hJs2 _ m' (hJs1 _ m' (by rw [← hc, ← hs, ← ht, ← hcu]; exact hJd3 st' m' hmt hi' hm'))
    by_cases hsame : nu = up
    · refine jnz_p hsame (lk_linst_leaf_same_wp env hinv hoom0 hhr0 hst1
        (W.valid_of_realL hnuR) ?_ (by fperm hm1) hJleaf)
      have huEq := hdetL sw1 nu _ _ hnuR (hsame ▸ W.realL_mono hst1 hupR)
      rw [he, (lkInstLP_ctors hpsNe hvsNe).1 u, huEq]
    · refine jnz_np hsame (wpCall env.hMkSort <| Eops.mk_sort_ok hnuR hm1
        fun out sw2 m2 hst12 hm2 hout => ?_)
      rw [← (lkInstLP_ctors hpsNe hvsNe).1 u, ← he] at hout
      exact lk_linst_leaf_post_mk_wp env Eops hinv hoom0 hhr0 (W.step_trans hst1 hst12)
        hout (by fperm hm2) hJleaf

private theorem lk_linst_descent_const_wp (env : LkLInstEnv Γ) (Lops : LkLevelWorldOps W)
    (Eops : LkExprWorldOps W) {nm : LkName} {us : List LkLevel}
    {B L Jc Jd3 Jd4 : Cont LInstLoopTs} {st : LkLInstLoopSt σ craw} {m : Mem 64}
    (hdetL : ∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2)
    (hdetLL : ∀ s' p us1 us2, W.RealLList s' us1 p → W.RealLList s' us2 p → us1 = us2)
    (hpsNe : lps ≠ []) (hvsNe : lvs ≠ [])
    (hred0 : lkExprLevelsReduced e0)
    (hd0 : lkExprLevelsDepthLt e0 (2 ^ 63)) (hvOff : ∀ v ∈ lvs, v.getOffset < 2 ^ 63)
    (hpsR : W.RealNList s0 lps psp) (hvsR : W.RealLList s0 lvs vsp)
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (he : st.topE = .const nm us)
    (hm : LkLInstLoopMem W F1 st m) (hJd4 : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st Jd4) :
    wp Γ Q X (linstDescentTagExpr rt pool e0p psp vsp craw sraw B L Jc Jd3
      (lkExprTag st.topE) st.proj |> kJnzE |> kGrpE Jd4 |> kLet (ts := [Ty.bool]) (true, ())
      |> kJnzT) m := by
  have hstep0 := hinv.1
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0
  have hcurR := hhr0Ok hhr0; have htopD := lkLInstFramesOk_topE_depth hd0 hfrs
  have htopR := lkLInstFramesOk_topE_reduced hred0 hfrs
  rw [he] at hcurR htopD htopR; unfold LkLInstLoopMem at hm
  unfold LInstContOk LkLInstLoopMem at hJd4
  have hm_w : (W.Inv st.stW st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1))
      m := by fperm hm
  dsimp only [linstDescentTagExpr, linstDescentExpr, linstIterExpr, linstLoopRoot, kF, kL0, kLet,
    kCall, kJnzT, kJnzE, kGrpB0, kGrpE, lk_expr_instantiate_lparams_body, Blocks.get,
    LkLInstLoopSt.proj]
  refine wpCall env.hGet <| Eops.expr_const_levels_ok hcurR hm_w fun usp huspR =>
    wpCall env.hLvlListInst ⟨σ, W, Lops, st.stW, st.ext, us, lps, lvs,
      st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1,
      hdetL, htopR, htopD, hvOff, hm_w, huspR, W.realNList_mono hstep0 hpsR,
      W.realLList_mono hstep0 hvsR, fun nus sw1 m1 hst1 hm1 hnus => ?_⟩
  refine wp_fwd_join fun Jc1 hJc1 => ?_; fsimp [wpu]
  rcases hnus with rfl | ⟨hnusNe, hnusR⟩
  · exact jnz_p rfl (hJc1 _ m1 (hJd4 { st with oom := 1#32, stW := sw1 } m1
      (by dsimp only [LkLInstLoopSt.meas]; rw [hoom0, hhr0]; simp)
      (lkLInstLoopInv_set_oom hinv hst1) (by dsimp only; fperm hm1)))
  · refine jnz_np hnusNe (wp_fwd_join fun Jc2 hJc2 => ?_); fsimp [wpu]
    have hJleaf : ∀ (st' : LkLInstLoopSt σ craw) m', st'.meas < st.meas →
        LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st' → LkLInstLoopMem W F1 st' m' →
        st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
        Jc2 (st'.hasRes, st'.res, st'.oom, ()) m' := fun st' m' hmt hi' hm' hc hs ht hcu =>
      hJc2 _ m' (hJc1 _ m' (by rw [← hc, ← hs, ← ht, ← hcu]; exact hJd4 st' m' hmt hi' hm'))
    by_cases hsame : nus = usp
    · refine jnz_p hsame ?_
      have husEq := hdetLL sw1 nus _ _ hnusR (hsame ▸ W.realLList_mono hst1 huspR)
      exact lk_linst_leaf_same_wp env hinv hoom0 hhr0 hst1 (W.valid_of_realLList hnusR)
        (by rw [he, (lkInstLP_ctors hpsNe hvsNe).2.1 nm us, husEq]) (by fperm hm1) hJleaf
    · refine jnz_np hsame ?_
      refine wpCall env.hGet <| Eops.expr_const_name_ok (W.realE_mono hst1 hcurR) hm1
        fun nmp hnmp => wpCall env.hInc <| W.inc_ok (W.valid_of_realN hnmp) hm1
          fun sw2 m2 hst12 hm2 =>
        wpCall env.hMkConst <| Eops.mk_const_ok (W.realN_mono hst12 hnmp)
          (W.realLList_mono hst12 hnusR) hm2 fun out sw3 m3 hst23 hm3 hout => ?_
      rw [← (lkInstLP_ctors hpsNe hvsNe).2.1 nm us, ← he] at hout
      exact lk_linst_leaf_post_mk_wp env Eops hinv hoom0 hhr0
        (W.step_trans hst1 (W.step_trans hst12 hst23)) hout (by fperm hm3) hJleaf

private theorem lk_linst_descent_push_wp (env : LkLInstEnv Γ) (ops : LkExprWorldOps W)
    {B L Jc Jd3 Jd4 : Cont LInstLoopTs} {st : LkLInstLoopSt σ craw} {m : Mem 64}
    (hd0 : lkExprLevelsDepthLt e0 (2 ^ 63))
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hcomp : match st.topE with
      | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ =>
        True | _ => False)
    (hm : LkLInstLoopMem W F1 st m)
    (hL : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st L)
    (hJd4 : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st Jd4) :
    wp Γ Q X (linstDescentTagExpr rt pool e0p psp vsp craw sraw B L Jc Jd3
      (lkExprTag st.topE) st.proj |> kJnzE |> kGrpE Jd4 |> kF) m := by
  have hinvFull := hinv
  rcases hinv with ⟨hstep0, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hok, hfv⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0; have hcurReal := hhr0Ok hhr0
  have htopD := lkLInstFramesOk_topE_depth hd0 hfrs
  unfold LkLInstLoopMem at hm; unfold LInstContOk LkLInstLoopMem at hL hJd4
  dsimp only [linstDescentTagExpr, linstDescentExpr, linstIterExpr, linstLoopRoot, kF, kL0, kLet,
    kCall, kJnzT, kJnzE, kGrpB0, kGrpE, lk_expr_instantiate_lparams_body, Blocks.get,
    LkLInstLoopSt.proj]
  refine wp_join_state (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × AllocMap × Nat × List UInt8) (fun a => (a.1, a.2.1, 0#32, ()))
    (fun a m1 => let (cap', stk', ext', stkCap', tl') := a
      stk' ≠ 0#64 ∧ stk' ≠ craw ∧ ext0 stk' = none ∧
      cacheBaseExt craw st.cb ext' =
        AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk' stkCap' ∧
      st.cb.Wf ext' (W.RealE st.stW) (lkInstLPFn lps lvs) ∧ st.top.toNat < cap'.toNat ∧
      0 < cap'.toNat ∧ cap'.toNat ≤ 0x01000000 ∧ 32 * cap'.toNat ≤ stkCap' ∧ stkCap' < 2 ^ 64 ∧
      stk'.toNat + stkCap' < 2 ^ 64 ∧ 32 * st.frames.length + tl'.length = stkCap' ∧
      (W.Inv st.stW ext' ⋆ st.cb.mem ⋆
        bytes stk' (bytes64 (linstFramesWords st.frames.reverse) ++ tl') ⋆ F1) m1) ?_ ?_
  · rintro _Jr ⟨cap', stk', ext', stkCap', tl'⟩ m1
      ⟨hstk0', hstkCraw', hstkNone', hbase', hcbWf', htopLt', hcapPos', hcapLe',
       hstkCapLe', hstkCapLt', hstkFit', htotLen', hm1⟩
    dsimp only [Blocks.get]; let frNew : LkLInstFrame := ⟨st.topE, st.cur, 0, 0#64, 0#64⟩
    fsimp [wpu]
    refine stk4_push_frame_step frNew (top := st.top) (tail := tl') hflen (by omega)
      (by omega) (by fperm hm1 : (bytes stk' _ ⋆ (W.Inv st.stW ext' ⋆ st.cb.mem ⋆ F1)) m1)
      fun m5 hm5 => ?_
    have hm5_w : (W.Inv st.stW ext' ⋆ (st.cb.mem ⋆
        bytes stk' (bytes64 (linstFramesWords (frNew :: st.frames).reverse) ++ tl'.drop 32) ⋆ F1))
        m5 := by fperm hm5
    have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hfrWf : frNew.Wf W lps lvs st.stW := by
      refine ⟨hcurReal, htopD, ?_⟩; dsimp only [frNew]; cases he : st.topE with
      | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ => exact Or.inl rfl
      | mdata _ _ | proj _ _ _ => rfl
      | _ => rw [he] at hcomp; exact False.elim hcomp
    have hfin : ∀ (ch : LkExpr) (chp : BitVec 64), W.RealE st.stW ch chp →
        frNew.expectChild = ch →
        lkExprFrameWork st.topE 0 + lkExprDfsWork ch < lkExprDfsWork st.topE →
        Jd4 (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ()) m5 := by
      intro ch chp hchR hexp hwk
      let stN : LkLInstLoopSt σ craw :=
        ⟨cap', stk', st.top + 1#64, chp, 0#32, st.res, 0#32, st.stW, ext',
          st.cb, stkCap', frNew :: st.frames, tl'.drop 32, ch⟩
      rw [hhr0]; refine hJd4 stN m5 ?_ ?_ (by dsimp only [stN]; fperm hm5)
      · simp only [stN, LkLInstLoopSt.meas, List.map_cons, lkExprStackWork, frNew]
        rw [hoom0, hhr0]; simp only [↓reduceIte]; omega
      · exact ⟨hstep0, hstk0', hstkCraw', hstkNone', hbase', hcbWf', by simp [stN, htop1, hflen],
          by dsimp only [stN]; rw [htop1]; omega, hcapPos', hcapLe', hstkCapLe', hstkCapLt',
          hstkFit', by simp only [stN, List.length_cons, List.length_drop]; omega, Or.inl rfl,
          fun _ => ⟨Or.inl rfl, ⟨hfrWf, hexp, hfrs⟩, fun _ => hchR, (fun h => by cases h)⟩,
          fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact ⟨W.valid_zero _, W.valid_zero _⟩
            · exact hfv f h⟩
    refine wp_fwd_join fun Jc1 hJc1 => ?_
    cases he : st.topE with
    | app fn arg =>
      rw [he] at hcurReal; dsimp only [lkExprTag]; fsimp [wpu]; refine jnz_p rfl ?_
      exact wpCall env.hGet <| ops.expr_app_fn_ok hcurReal hm5_w fun chp hchR =>
        hJc1 _ m5 (hfin fn chp hchR (by simp [frNew, LkLInstFrame.expectChild, he])
          (lkLInst_push_work_lt _ _ (by rw [he])))
    | lam nm ty b bi | forallE nm ty b bi | letE nm ty val b nd =>
      rw [he] at hcurReal; dsimp only [lkExprTag]; fsimp [wpu]; refine jnz_np (by decide) ?_
      refine wp_fwd_join fun Jc2 hJc2 => wp_join_state0 (α := Unit) (fun _ ml => m5 = ml)
        (fun _ _ _ hmEq => by
          subst hmEq
          have hgo : ∀ chp, W.RealE st.stW ty chp → Jc2 (chp, ()) m5 := fun chp hchR =>
            hJc2 _ m5 (hJc1 _ m5 (hfin ty chp hchR (by simp [frNew, LkLInstFrame.expectChild, he])
              (lkLInst_push_work_lt _ _ (by rw [he]))))
          first | exact wpCall env.hGet (ops.expr_lam_dom_ok hcurReal hm5_w hgo)
                | exact wpCall env.hGet (ops.expr_forall_dom_ok hcurReal hm5_w hgo)
                | exact wpCall env.hGet (ops.expr_let_ty_ok hcurReal hm5_w hgo))
        fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m5 rfl
    | mdata md e' | proj sn idx e' =>
      rw [he] at hcurReal; dsimp only [lkExprTag]; fsimp [wpu]; refine jnz_np (by decide) ?_
      refine wp_fwd_join fun Jc2 hJc2 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_fwd_join fun Jc3 hJc3 => ?_; fsimp [wpu]
          have hgo : ∀ chp, W.RealE st.stW e' chp → Jc3 (chp, ()) m5 := fun chp hchR =>
            hJc3 _ m5 (hJc2 _ m5 (hJc1 _ m5 (hfin e' chp hchR
              (by simp [frNew, LkLInstFrame.expectChild, he])
              (lkLInst_push_work_lt _ _ (by rw [he])))))
          first
          | exact jnz_p rfl (wpCall env.hGet (ops.expr_mdata_expr_ok hcurReal hm5_w hgo))
          | exact jnz_np (by decide) (wpCall env.hGet (ops.expr_proj_expr_ok hcurReal hm5_w hgo))
    | _ => rw [he] at hcomp; exact False.elim hcomp
  · intro Jr hJr; fsimp [wpu]; by_cases hfull : st.top = st.cap
    · refine jnz_p hfull ?_
      obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stk4_realloc_arith hcapPos hcapLe
      have hoomStep : ∀ m1, (W.Inv st.stW st.ext ⋆ st.cb.mem ⋆
          bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1) m1 →
          L { st with oom := 1#32 }.proj m1 := fun m1 hm1 =>
        hL { st with oom := 1#32 } m1
          (by dsimp only [LkLInstLoopSt.meas]; rw [hoom0, hhr0]; simp)
          (lkLInstLoopInv_set_oom hinvFull (W.step_refl _)) hm1
      refine jnz_f huleF ?_
      by_cases hbig : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : BitVec 64)) = true
      · exact jnz_t hbig (hoomStep m hm)
      · have hsm := Bool.eq_false_iff.mpr hbig
        have hncapLe : (st.cap <<< (1 : BitVec 64)).toNat ≤ 0x01000000 := by
          unfold BitVec.ult at hsm; simp at hsm; omega
        refine jnz_f hsm ?_
        obtain ⟨hstkSome, _⟩ := cacheBaseExt_stk_some hstkCraw hbase
        have hbsLen : (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail).length =
            st.stkCap := by
          rw [List.length_append, bytes64_length, linstFramesWords_length, List.length_reverse]
          omega
        refine wpCall env.hRealloc <| W.realloc_ok hstkSome hbsLen hnszNe (by fperm hm :
            (W.Inv st.stW st.ext ⋆ bytes st.stk _ ⋆ (st.cb.mem ⋆ F1)) m) fun np m1 hresR => ?_
        rcases hresR with ⟨rfl, hm1⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, hnpFit,
          hnpNone, hbs'Len, hpre', hm1⟩
        · fsimp [wpu]; exact jnz_p rfl (hoomStep m1 (by fperm hm1))
        · fsimp [wpu]; refine jnz_np hnp0 ?_
          obtain ⟨hnpCraw, hnpExt0, hcbPres', hbase'⟩ :=
            cacheBaseExt_realloc_stk (newCap := newCap) hstkCraw hstkNone hcbWf hbase hnpNone
          have hwsLen : (linstFramesWords st.frames.reverse).length = 4 * st.frames.length := by
            rw [linstFramesWords_length, List.length_reverse]
          rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
            rw [hwsLen]; change _ ≤ ((st.cap <<< (1 : BitVec 64)) * (32 : BitVec 64)).toNat
            rw [hnsz]; omega)] at hm1
          have hnewLe' : 32 * (2 * st.cap.toNat) ≤ newCap := by
            change ((st.cap <<< (1 : BitVec 64)) * (32 : BitVec 64)).toNat ≤ newCap at hnewLe
            rwa [hnsz] at hnewLe
          rw [hoom0]
          exact hJr (st.cap <<< (1 : BitVec 64), np,
              AllocMap.insert (AllocMap.erase st.ext st.stk) np newCap,
              newCap, bs'.drop (8 * (linstFramesWords st.frames.reverse).length)) m1
            ⟨hnp0, hnpCraw, hnpExt0, hbase', lkRepCacheBuf_wf_step W (W.step_refl _) hcbPres' hcbWf,
              by rw [hncap]; omega, by rw [hncap]; omega, hncapLe, by rw [hncap]; exact hnewLe',
              hnewLt, hnpFit, by rw [List.length_drop, hbs'Len, hwsLen]; omega,
              by dsimp only [Arg.val] at hm1; fperm hm1⟩
    · refine jnz_np hfull ?_; rw [hoom0]
      exact hJr (st.cap, st.stk, st.ext, st.stkCap, st.tail) m
        ⟨hstk0, hstkCraw, hstkNone, hbase, hcbWf,
          by have : st.top.toNat ≠ st.cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega,
          hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm⟩

private theorem lk_linst_descent_wp (env : LkLInstEnv Γ) (Lops : LkLevelWorldOps W)
    (Eops : LkExprWorldOps W) {B L Jc : Cont LInstLoopTs} {st : LkLInstLoopSt σ craw} {m : Mem 64}
    (hdetL : ∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2)
    (hdetLL : ∀ s' p us1 us2, W.RealLList s' us1 p → W.RealLList s' us2 p → us1 = us2)
    (hpsNe : lps ≠ []) (hvsNe : lvs ≠ [])
    (hred0 : lkExprLevelsReduced e0)
    (hd0 : lkExprLevelsDepthLt e0 (2 ^ 63)) (hvOff : ∀ v ∈ lvs, v.getOffset < 2 ^ 63)
    (hpsR : W.RealNList s0 lps psp) (hvsR : W.RealLList s0 lvs vsp)
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (hm : LkLInstLoopMem W F1 st m)
    (hL : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st L)
    (hJc : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st Jc) :
    wp Γ Q X (linstDescentExpr rt pool e0p psp vsp craw sraw B L Jc st.proj) m := by
  have hinvFull := hinv
  have hcbWf := hinv.2.2.2.2.2.1
  have hcurReal := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0).2.2.1 hhr0
  unfold LkLInstLoopMem at hm; unfold LInstContOk LkLInstLoopMem at hL hJc
  have hm_w : (W.Inv st.stW st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1))
      m := by fperm hm
  dsimp only [linstDescentExpr, linstIterExpr, linstLoopRoot, kF, kL0, kLet, kCall, kJnzT, kJnzE,
    kGrpB0, kGrpE, lk_expr_instantiate_lparams_body, Blocks.get, LkLInstLoopSt.proj]
  refine wp_fwd_join fun Jd hJd => ?_
  have hJd' : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st Jd :=
    fun st' m' hmt hi' hm' => hJd _ m' (hJc st' m' hmt hi' hm')
  refine wpCall env.hHasLP <| Eops.expr_has_level_param_ok hcurReal hm_w ?_; fsimp [wpu]
  cases hlp : st.topE.structHasLevelParam
  · refine jnz_p rfl (lk_linst_inc_res_wp env hinvFull hoom0 hhr0
      (by rw [instantiateLParamsPure_shortCircuit _ _ _ (Or.inl hlp)]; exact hcurReal) hm_w hJd')
  · refine jnz_np (by decide) (wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun hit m1 => m = m1 ∧
        (hit = 0#64 ∨ (hit ≠ 0#64 ∧ W.RealE st.stW (st.topE.instantiateLParamsPure lps lvs) hit)))
      ?_ ?_)
    · rintro _Jh hit _ ⟨rfl, hhit⟩
      refine wp_fwd_join fun Jd2 hJd2 => ?_; fsimp [wpu]; by_cases hhit0 : hit = 0#64
      · refine jnz_ne_f hhit0 (wpCall env.hTag <| Eops.expr_tag_ok hcurReal hm_w
          (wp_fwd_join fun Jd3 hJd3 => ?_))
        have hJd3' : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st Jd3 :=
          fun st' m' hmt hi' hm' => hJd3 _ m' (hJd2 _ m' (hJd' st' m' hmt hi' hm'))
        have htagCases :
            (∃ u, st.topE = .sort u ∧ lkExprTag st.topE = 3#32) ∨
            (∃ nm us, st.topE = .const nm us ∧ lkExprTag st.topE = 4#32) ∨
            (lkExprTag st.topE ≠ 3#32 ∧ lkExprTag st.topE ≠ 4#32 ∧
              match st.topE with
              | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
              | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
          cases he : st.topE <;> rw [he] at hlp
          all_goals first
            | (simp [LkExpr.structHasLevelParam] at hlp; done)
            | exact Or.inl ⟨_, rfl, rfl⟩
            | exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
            | exact Or.inr (Or.inr ⟨by dsimp [lkExprTag]; decide, by dsimp [lkExprTag]; decide,
                trivial⟩)
        apply FC.Head.head_wp_cmp_eq rfl rfl
        rcases htagCases with ⟨u, he, htag3⟩ | ⟨nm, us, he, htag4⟩ | ⟨hne3, hne4, hcomp⟩
        · exact jnz_t (beq_iff_eq.mpr htag3) (lk_linst_descent_sort_wp (e0p := e0p) (psp := psp)
            (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3)
            env Lops Eops hdetL hpsNe hvsNe hred0 hd0 hvOff hpsR hvsR hinvFull hoom0 hhr0 he hm
            hJd3')
        · refine jnz_f (by rw [htag4]; decide) (wp_fwd_join fun Jd4 hJd4 => ?_)
          apply FC.Head.head_wp_cmp_eq rfl rfl
          exact jnz_t (beq_iff_eq.mpr htag4) (lk_linst_descent_const_wp (e0p := e0p) (psp := psp)
            (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3) (Jd4 := Jd4)
            env Lops Eops hdetL hdetLL hpsNe hvsNe hred0 hd0 hvOff hpsR hvsR hinvFull hoom0 hhr0
            he hm fun st' m' hmt hi' hm' => hJd4 _ m' (hJd3' st' m' hmt hi' hm'))
        · refine jnz_f (beq_false_of_ne hne3) (wp_fwd_join fun Jd4 hJd4 => ?_)
          apply FC.Head.head_wp_cmp_eq rfl rfl
          exact jnz_f (beq_false_of_ne hne4) (lk_linst_descent_push_wp (e0p := e0p) (psp := psp)
            (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3) (Jd4 := Jd4)
            env Eops hd0 hinvFull hoom0 hhr0 hcomp hm hL
            fun st' m' hmt hi' hm' => hJd4 _ m' (hJd3' st' m' hmt hi' hm'))
      · refine jnz_ne_t hhit0 (lk_linst_inc_res_wp env hinvFull hoom0 hhr0
          (by rcases hhit with h0 | ⟨_, hr⟩; exact absurd h0 hhit0; exact hr) hm_w
          fun st' m' hmt hi' hm' => hJd2 _ m' (hJd' st' m' hmt hi' hm'))
    · intro Jh hJh
      refine wpCall env.hUnsh <| Eops.expr_is_unshared_ok hcurReal hm_w fun b hb => ?_; fsimp [wpu]
      rcases hb with rfl | rfl
      · exact jnz_p rfl (wpCall env.hRepLk <| lkRepCacheBuf_lookup W hcbWf hcurReal
          (by fperm hm : (W.Inv st.stW st.ext ⋆ st.cb.mem ⋆
            (bytes st.stk (bytes64 (linstFramesWords st.frames.reverse) ++ st.tail) ⋆ F1)) m)
          fun r hr => hJh r m ⟨rfl, hr⟩)
      · exact jnz_np (by decide) (hJh 0#64 m ⟨rfl, Or.inl rfl⟩)

/-! ## 7. Ascent Helpers (`post_upd`, `tail`, & `lk_linst_ascent_wp`) -/

private abbrev postUpdGroupExpr (rt craw : BitVec 64) (fr : LkLInstFrame)
    (st : LkLInstLoopSt σ craw) (wasShared : BitVec 32) (out : BitVec 64)
    (JaOut : Cont LInstAscTs) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i32]])
    (fun _ => .cons (fun p3 =>
      .jump JaOut (.var (st.top - (1 : BitVec 64)), .var st.cur,
        .var st.hasRes, .var p3.fst, .var p3.snd.fst, ())) .nil)
    fun Ju =>
      .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
              args := (.var out, .imm 0, ()) } fun pc =>
        .jnz (.var pc.fst) (.jump Ju.fst (.var st.res, .imm 1, ()))
          (.group (sig := [[]])
            (fun _ => .cons (fun _ => .jump Ju.fst (.var out, .var st.oom, ())) .nil)
            fun J2 =>
              .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                      args := (.var wasShared, .imm 0, ()) } fun pw =>
                .jnz (.var pw.fst)
                  (.call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64])
                    (bs := [i64]) (.var rt, .var craw, .var fr.origp, .imm 0, .var out, ())
                    fun _ => .jump J2.fst ())
                  (.jump J2.fst ()))

private theorem lk_linst_post_upd_wp (env : LkLInstEnv Γ) (ops : LkExprWorldOps W)
    {st : LkLInstLoopSt σ craw} {fr : LkLInstFrame}
    {rest : List LkLInstFrame} {JaOut : Cont LInstAscTs} {sw1 : σ} {out : BitVec 64}
    {wasShared : BitVec 32} {m1 : Mem 64}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hstep1 : W.Step st.stW sw1)
    (hfrSt : lkExprFrameWork fr.orig fr.st = 1)
    (hfrOrigR : W.RealE sw1 fr.orig fr.origp)
    (houtOr : out = 0#64 ∨ (out ≠ 0#64 ∧ W.RealE sw1 (fr.orig.instantiateLParamsPure lps lvs) out))
    (hm1 : (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
      F1) m1)
    (hJa : LInstAscContOk W s0 ext0 crawCap e0 lps lvs F1 st JaOut) :
    wp Γ Q X (postUpdGroupExpr rt craw fr st wasShared out JaOut) m1 := by
  have hcbWf1 := lkRepCacheBuf_wf_step W hstep1 (fun _ => rfl) hinv.2.2.2.2.2.1
  unfold postUpdGroupExpr; refine wp_fwd_join fun Ju hJu => ?_; fsimp [wpu]
  have hmeasPop : ∀ (o' hr' : BitVec 32) (sw' : σ) (ext' : AllocMap) (cb' : LkRepCacheBuf craw)
      (r' : BitVec 64) (e' : LkExpr), hr' = 1#32 →
      ({ st with
          top := st.top - 1#64, hasRes := hr', res := r', oom := o', stW := sw',
          ext := ext', cb := cb', frames := rest, tail := bytes64 fr.words ++ st.tail,
          topE := e' } : LkLInstLoopSt σ craw).meas < st.meas := by
    intro o' hr' _ _ _ _ _ hhr'; dsimp only [LkLInstLoopSt.meas]; rw [hoom0, hhr1, hfrEq, hhr']
    simp only [List.map_cons, lkExprStackWork, hfrSt,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    split <;> omega
  by_cases hout0 : out = 0#64
  · exact jnz_p hout0 (hJu _ m1 (hJa { st with
      top := st.top - 1#64, oom := 1#32, stW := sw1,
      frames := rest, tail := bytes64 fr.words ++ st.tail } m1
      (by simpa [hhr1] using hmeasPop 1#32 1#32 sw1 st.ext st.cb st.res st.topE rfl)
      (lkLInstLoopInv_pop_oom hinv hfrEq hstep1) hm1 rfl rfl))
  · refine jnz_np hout0 ?_
    have houtR : W.RealE sw1 (fr.orig.instantiateLParamsPure lps lvs) out := by
      rcases houtOr with h0 | ⟨_, hr⟩; exact absurd h0 hout0; exact hr
    refine wp_join_state0 (α := σ × AllocMap × LkRepCacheBuf craw)
      (fun a m2 => let (sw2, ext2, cb2) := a
        W.Step sw1 sw2 ∧ cacheBaseExt craw cb2 ext2 = cacheBaseExt craw st.cb st.ext ∧
        cb2.Wf ext2 (W.RealE sw2) (lkInstLPFn lps lvs) ∧
        (W.Inv sw2 ext2 ⋆ cb2.mem ⋆
          bytes st.stk (bytes64 (linstFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          F1) m2) ?_ ?_
    · rintro _J2 ⟨sw2, ext2, cb2⟩ m2 ⟨hstep12, hbase2, hcbWf2, hm2⟩
      refine hJu _ m2 ?_; dsimp only [wp, vals, Arg.val]; rw [hhr1]
      exact hJa { st with
        top := st.top - 1#64, hasRes := 1#32, res := out, stW := sw2,
        ext := ext2, cb := cb2, frames := rest, tail := bytes64 fr.words ++ st.tail,
        topE := fr.orig } m2
        (hmeasPop st.oom 1#32 sw2 ext2 cb2 out fr.orig rfl)
        (lkLInstLoopInv_pop_ok hinv hfrEq hoom0 (W.step_trans hstep1 hstep12) hbase2 hcbWf2
          (W.realE_mono hstep12 houtR)) hm2 rfl rfl
    · intro J2 hJ2; fsimp [wpu]; by_cases hws0 : wasShared = 0#32
      · exact jnz_ne_f hws0 (hJ2 (sw1, st.ext, st.cb) m1 ⟨W.step_refl _, rfl, hcbWf1, hm1⟩)
      · exact jnz_ne_t hws0 (wpCall env.hRepIns <| ops.rep_cache_insert_ok hcbWf1 hfrOrigR houtR
          (by fperm hm1 : (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆ (bytes st.stk _ ⋆ F1)) m1)
          fun _ sw2 ext2 cb2 m2 hst12 hext2 hcbWf2 hm2 =>
            hJ2 (sw2, ext2, cb2) m2 ⟨hst12, cacheBaseExt_insert_pres hext2, hcbWf2, by fperm hm2⟩)

private theorem lk_linst_ascent_prep {st : LkLInstLoopSt σ craw}
    {fr : LkLInstFrame} {rest : List LkLInstFrame} {m : Mem 64}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hm : LkLInstLoopMem W F1 st m) :
    st.top ≠ 0#64 ∧ 32 * (rest.length + 1) + st.tail.length < 2 ^ 64 ∧
    fr.Wf W lps lvs st.stW ∧ fr.expectChild = st.topE ∧
    W.RealE st.stW (st.topE.instantiateLParamsPure lps lvs) st.res ∧
    (∀ j < 4, st.stk + ((((st.top - 1#64) <<< (2 : BitVec 64)) + BitVec.ofNat 64 j) *
      (8 : BitVec 64)) = st.stk + BitVec.ofNat 64 (8 * (4 * rest.length + j))) ∧
    (bytes st.stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
      (W.Inv st.stW st.ext ⋆ st.cb.mem ⋆ F1)) m ∧
    (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m ∧
    (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
      F1)) m := by
  rcases hinv with ⟨_, _, _, _, _, _, hflen, _, _, _, _, hstkCapLt, _, htotLen, _, hok, _⟩
  obtain ⟨_, hfrs, _, hhr1Ok⟩ := hok hoom0
  unfold LkLInstLoopMem at hm; rw [hfrEq] at hflen htotLen hfrs hm
  simp only [List.length_cons] at hflen htotLen; rcases hfrs with ⟨hfrWf, hexp, _⟩
  have htopSub := (lkLInst_pop_arith (fr := fr) hflen htotLen).1
  have hm_w : (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m := by
    fperm hm
  refine ⟨fun h => by have := congrArg BitVec.toNat h; change st.top.toNat = 0 at this; omega,
    by omega, hfrWf, hexp, hhr1Ok hhr1,
    fun j _ => by have h := bv64_word4_off st.stk (st.top - 1#64) j; rwa [htopSub] at h,
    by fperm hm, hm_w, by rw [← bytes64_linst_pop]; exact hm_w⟩

private theorem lk_linst_adv_finish {st : LkLInstLoopSt σ craw}
    {fr : LkLInstFrame} (fr2 : LkLInstFrame) {rest : List LkLInstFrame}
    {ch : LkExpr} {chp : BitVec 64} {m1 : Mem 64} {J : Cont LInstAscTs}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (horigEq : fr2.orig = fr.orig) (horigpEq : fr2.origp = fr.origp)
    (hfrStWf : fr2.StWf W lps lvs st.stW) (hexp2 : fr2.expectChild = ch)
    (hchR : W.RealE st.stW ch chp)
    (hfrVal2 : (W.ValidObj st.stW fr.slot2 ∧ W.ValidObj st.stW fr.slot3) →
      W.ValidObj st.stW fr2.slot2 ∧ W.ValidObj st.stW fr2.slot3)
    (hwk : lkExprFrameWork fr2.orig fr2.st + lkExprDfsWork ch < lkExprFrameWork fr.orig fr.st)
    (hm1 : (bytes st.stk (bytes64 (linstFramesWords (fr2 :: rest).reverse) ++ st.tail) ⋆
      (W.Inv st.stW st.ext ⋆ st.cb.mem ⋆ F1)) m1)
    (hJ : LInstAscContOk W s0 ext0 crawCap e0 lps lvs F1 st J) :
    J (st.top, chp, 0#32, 0#64, st.oom, ()) m1 := by
  have hfrs := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0).2.1; rw [hfrEq] at hfrs
  let stN : LkLInstLoopSt σ craw :=
    { st with cur := chp, hasRes := 0#32, res := 0#64, frames := fr2 :: rest, topE := ch }
  exact hJ stN m1 (by
    simp only [stN, LkLInstLoopSt.meas, hoom0, hhr1, hfrEq, List.map_cons, lkExprStackWork,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]; omega)
    (lkLInstLoopInv_advance hinv hfrEq hoom0 horigEq
      ⟨horigEq.symm ▸ horigpEq.symm ▸ hfrs.1.1, horigEq.symm ▸ hfrs.1.2.1, hfrStWf⟩
      hexp2 hchR hfrVal2)
    (by unfold LkLInstLoopMem; dsimp only [stN]; fperm hm1) rfl rfl

private theorem lk_linst_ascent_bin_upd_wp (env : LkLInstEnv Γ) (ops : LkExprWorldOps W)
    {st : LkLInstLoopSt σ craw} {fr : LkLInstFrame}
    {rest : List LkLInstFrame} {JaOut : Cont LInstAscTs} {m : Mem 64}
    {selBody : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hfrSt : lkExprFrameWork fr.orig fr.st = 1)
    (horigR : W.RealE st.stW fr.orig fr.origp)
    (hm_w : (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m)
    (hsel : ∀ (Jo : Cont [i64]),
      (∀ (out : BitVec 64) (sw1 : σ) (m1 : Mem 64), W.Step st.stW sw1 →
        (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆ bytes st.stk
          (bytes64 (linstFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆ F1) m1 →
        (out = 0#64 ∨ (out ≠ 0#64 ∧ W.RealE sw1 (fr.orig.instantiateLParamsPure lps lvs) out)) →
        Jo (out, ()) m1) → wp Γ Q X (selBody (Jo, ())) m)
    (hJa : LInstAscContOk W s0 ext0 crawCap e0 lps lvs F1 st JaOut) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons (fun p1 =>
      .group (sig := [[i64]])
        (fun _ => .cons (fun p2 => postUpdGroupExpr rt craw fr st p1.fst p2.fst JaOut) .nil)
        selBody) .nil) fun Jws => wasSharedExpr fr.origp Jws.fst) m := by
  refine lk_linst_was_shared_join env ops horigR hm_w fun _ => ?_
  exact wp_join_state1 (t := i64) (α := BitVec 64 × σ) Prod.fst
    (fun p m1 => W.Step st.stW p.2 ∧
      (W.Inv p.2 st.ext ⋆ st.cb.mem ⋆ bytes st.stk
        (bytes64 (linstFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆ F1) m1 ∧
      (p.1 = 0#64 ∨ (p.1 ≠ 0#64 ∧ W.RealE p.2 (fr.orig.instantiateLParamsPure lps lvs) p.1)))
    (fun _ ⟨out, sw1⟩ m1 ⟨hst1, hm1, hout⟩ => lk_linst_post_upd_wp env ops (fr := fr)
      (rest := rest) hinv hfrEq hoom0 hhr1 hst1 hfrSt (W.realE_mono hst1 horigR)
      hout hm1 hJa)
    fun Jo hJo => hsel Jo fun out sw1 m1 hst1 hm1 hout => hJo (out, sw1) m1 ⟨hst1, hm1, hout⟩

private theorem lk_linst_ascent_tail_wp (env : LkLInstEnv Γ) (ops : LkExprWorldOps W)
    {B L Jc : Cont LInstLoopTs} {Ja1 : Cont LInstAscTs}
    {st : LkLInstLoopSt σ craw} {fr : LkLInstFrame} {rest : List LkLInstFrame} {m : Mem 64}
    (hpsNe : lps ≠ []) (hvsNe : lvs ≠ [])
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (htailC : match fr.orig with | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False)
    (hm : LkLInstLoopMem W F1 st m)
    (hJa1 : LInstAscContOk W s0 ext0 crawCap e0 lps lvs F1 st Ja1) :
    wp Γ Q X (linstAscentTailExpr rt pool e0p psp vsp craw sraw B L Jc Ja1
      fr.origp (BitVec.ofNat 64 fr.st) (lkExprTag fr.orig) st.proj) m := by
  obtain ⟨_, hfitL, hfrWf, hexp, hresReal, haddrJ, hm_stk, hm_w, hm_pop⟩ :=
    lk_linst_ascent_prep hinv hfrEq hoom0 hhr1 hm
  dsimp only [linstAscentTailExpr, linstAscentExpr, linstIterExpr, linstLoopRoot, kF, kL0, kLet,
    kLoad, kCall, kJnzT, kJnzE, kGrpB0, kGrpE, lk_expr_instantiate_lparams_body, Blocks.get,
    LkLInstLoopSt.proj]
  refine wp_fwd_join fun Ja2 hJa2 => ?_
  rcases fr with ⟨orig, origp, fst, s2, s3⟩; rcases hfrWf with ⟨horigR, horigD, hstWf⟩
  dsimp only [LkLInstFrame.expectChild] at hexp; cases he : orig with
  | letE nm ty val b nd =>
    rw [he] at hexp horigR horigD hstWf; dsimp only [lkExprTag]
    fsimp [wpu]; refine jnz_p rfl (wp_fwd_join fun Ja3 hJa3 => ?_); fsimp [wpu]
    rcases hstWf with rfl | ⟨rfl, hs2R⟩ | ⟨rfl, hs2R, hs3R⟩
    · simp only [↓reduceIte] at hexp; rw [← hexp] at hresReal
      refine jnz_p rfl ?_; let fr2 : LkLInstFrame := ⟨orig, origp, 1, st.res, s3⟩
      refine stk4_adv_store2 (fr := ⟨orig, origp, 0, s2, s3⟩)
        (fr1 := ⟨orig, origp, 1, s2, s3⟩) (fr2 := fr2) 2 (by decide) rfl rfl hfitL hm_stk
        haddrJ fun m1 hm1 => wpCall env.hGet <| ops.expr_let_val_ok horigR (by fperm hm1 :
        (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆ bytes st.stk _ ⋆ F1)) m1) fun valp hvalR =>
        lk_linst_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl
          (by simp only [fr2, he]; exact Or.inr (Or.inl ⟨rfl, hresReal⟩))
          (by simp [fr2, LkLInstFrame.expectChild, he]) hvalR
          (fun h => ⟨W.valid_of_realE hresReal, h.2⟩)
          (by simp [fr2, he, lkExprFrameWork]; omega) hm1
          fun st' m' hmt hi' hm' hc hs => hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs))
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresReal
      refine jnz_np (by decide) (wp_fwd_join fun Ja4 hJa4 => ?_); fsimp [wpu]; refine jnz_p rfl ?_
      let fr2 : LkLInstFrame := ⟨orig, origp, 2, s2, st.res⟩
      refine stk4_adv_store2 (fr := ⟨orig, origp, 1, s2, s3⟩)
        (fr1 := ⟨orig, origp, 2, s2, s3⟩) (fr2 := fr2) 3 (by decide) rfl rfl hfitL hm_stk
        haddrJ fun m1 hm1 => wpCall env.hGet <| ops.expr_let_body_ok horigR (by fperm hm1 :
        (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆ bytes st.stk _ ⋆ F1)) m1) fun bp hbR =>
        lk_linst_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl
          (by simp only [fr2, he]; exact Or.inr (Or.inr ⟨rfl, hs2R, hresReal⟩))
          (by simp only [fr2, LkLInstFrame.expectChild, he, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, ↓reduceIte]) hbR
          (fun h => ⟨h.1, W.valid_of_realE hresReal⟩) (by simp [fr2, he, lkExprFrameWork]) hm1
          fun st' m' hmt hi' hm' hc hs =>
            hJa4 _ m' (hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs)))
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hexp
      rw [← hexp] at hresReal
      refine jnz_np (by decide) (wp_fwd_join fun Ja4 hJa4 => ?_); fsimp [wpu]
      refine jnz_np (by decide) ?_
      refine stk4_load_word 2 s2 (by decide) rfl hfitL hm_stk (haddrJ 2 (by decide)) ?_
      refine stk4_load_word 3 s3 (by decide) rfl hfitL hm_stk (haddrJ 3 (by decide)) ?_
      refine lk_linst_was_shared_join env ops horigR hm_w fun _ => wpCall env.hUpdLet <|
        ops.upd_let_ok horigR hs2R hs3R hresReal hm_pop fun out sw1 m1 hst1 hm1 hout => ?_
      rw [← (lkInstLP_ctors hpsNe hvsNe).2.2.2.2.2.1 nm ty val b nd, ← he] at hout
      exact lk_linst_post_upd_wp env ops (fr := ⟨orig, origp, 2, s2, s3⟩) (rest := rest)
        hinv hfrEq hoom0 hhr1 hst1 (by rw [he]; rfl)
        (by rw [he]; exact W.realE_mono hst1 horigR) hout (by fperm hm1)
        fun st' m' hmt hi' hm' hc hs =>
          hJa4 _ m' (hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs)))
  | mdata md e' | proj sn idx e' =>
    rw [he] at hexp horigR horigD hstWf; subst hstWf; rw [← hexp] at hresReal
    dsimp only [lkExprTag]; fsimp [wpu]
    refine jnz_np (by decide) (lk_linst_ascent_bin_upd_wp env ops
      (fr := ⟨orig, origp, 0, s2, s3⟩) (rest := rest) (JaOut := Ja2) hinv hfrEq hoom0 hhr1
      (by rw [he]; rfl) (by rw [he]; exact horigR) hm_w (fun Jo hJo => by
        fsimp [wpu]; first
        | (refine jnz_p rfl (wpCall env.hUpdMd <| ops.upd_mdata_ok horigR hresReal hm_pop
             fun out sw1 m1 hst1 hm1 hout => ?_)
           rw [← (lkInstLP_ctors hpsNe hvsNe).2.2.2.2.2.2.1 md e', ← he] at hout
           exact hJo out sw1 m1 hst1 (by fperm hm1) hout)
        | (refine jnz_np (by decide) (wpCall env.hUpdProj <| ops.upd_proj_ok horigR hresReal hm_pop
             fun out sw1 m1 hst1 hm1 hout => ?_)
           rw [← (lkInstLP_ctors hpsNe hvsNe).2.2.2.2.2.2.2 sn idx e', ← he] at hout
           exact hJo out sw1 m1 hst1 (by fperm hm1) hout))
      fun st' m' hmt hi' hm' hcp' hsk' => hJa2 _ m' (hJa1 st' m' hmt hi' hm' hcp' hsk'))
  | _ => rw [he] at htailC; exact False.elim htailC

private theorem lk_linst_ascent_wp (env : LkLInstEnv Γ) (ops : LkExprWorldOps W)
    {B L Jc : Cont LInstLoopTs} {st : LkLInstLoopSt σ craw} {m : Mem 64}
    (hpsNe : lps ≠ []) (hvsNe : lvs ≠ [])
    (hinv : LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hm : LkLInstLoopMem W F1 st m)
    (hB : ∀ (bst : LkLInstLoopSt σ craw) m',
      LkLInstBrkInv W s0 ext0 crawCap e0 lps lvs bst →
      LkLInstLoopMem W F1 bst m' → B bst.proj m')
    (hJc : LInstContOk W s0 ext0 crawCap e0 lps lvs F1 st Jc) :
    wp Γ Q X (linstAscentExpr rt pool e0p psp vsp craw sraw B L Jc st.proj) m := by
  dsimp only [linstAscentExpr, linstIterExpr, linstLoopRoot, kF, kL0, kLet, kCall, kJnzT, kJnzE,
    kGrpB0, kGrpE, lk_expr_instantiate_lparams_body, Blocks.get, LkLInstLoopSt.proj]
  apply FC.Head.head_wp_cmp_eq rfl rfl; cases hfrEq : st.frames with
  | nil =>
    have hflen := hinv.2.2.2.2.2.2.1; rw [hfrEq] at hflen
    obtain ⟨_, hfrs, _, hhr1Ok⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0
    rw [hfrEq] at hfrs; dsimp only [LkLInstFramesOk] at hfrs
    have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
      simp only [List.length_nil] at hflen; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
    exact jnz_t (beq_iff_eq.mpr htop0)
      (hB st m ⟨hinv, fun _ => ⟨hfrEq, by rw [← hfrs]; exact hhr1Ok hhr1⟩⟩ hm)
  | cons fr rest =>
    obtain ⟨htopNe0, hfitL, hfrWf, hexp, hresReal, haddrJ, hm_stk, hm_w, hm_pop⟩ :=
      lk_linst_ascent_prep hinv hfrEq hoom0 hhr1 hm
    refine jnz_f (beq_false_of_ne htopNe0) ?_; fsimp [wpu]
    refine stk4_load_word 0 fr.origp (by decide) rfl hfitL hm_stk
      (by simpa using haddrJ 0 (by decide)) ?_
    refine stk4_load_word 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hm_stk
      (haddrJ 1 (by decide)) ?_
    refine wpCall env.hTag <| ops.expr_tag_ok hfrWf.1 hm_w (wp_fwd_join fun Ja hJa => ?_)
    have hJa' : LInstAscContOk W s0 ext0 crawCap e0 lps lvs F1 st Ja :=
      fun st' m' hmt hi' hm' hc hs => hJa _ m' (by
        dsimp only [wp, vals, Arg.val]; rw [← hc, ← hs]; exact hJc st' m' hmt hi' hm')
    have hbranch : (∃ fn arg, fr.orig = .app fn arg) ∨
        (∃ nm ty b bi, fr.orig = .lam nm ty b bi ∨ fr.orig = .forallE nm ty b bi) ∨
        (lkExprTag fr.orig ≠ 5#32 ∧ lkExprTag fr.orig ≠ 6#32 ∧ lkExprTag fr.orig ≠ 7#32 ∧
          match fr.orig with
          | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
      have hwf := hfrWf.2.2; unfold LkLInstFrame.StWf at hwf; cases he : fr.orig with
      | app _ _ => exact Or.inl ⟨_, _, rfl⟩
      | lam _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inl rfl⟩)
      | forallE _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inr rfl⟩)
      | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
        exact Or.inr (Or.inr ⟨by dsimp [lkExprTag]; decide, by dsimp [lkExprTag]; decide,
          by dsimp [lkExprTag]; decide, trivial⟩)
      | _ => rw [he] at hwf; exact False.elim hwf
    rcases hbranch with ⟨fn, arg, he⟩ | ⟨nm, ty, b, bi, hlf⟩ | ⟨hne5, hne6, hne7, htailC⟩
    · rcases fr with ⟨orig, origp, fst, s2, s3⟩; rcases hfrWf with ⟨horigR, horigD, hstWf⟩
      dsimp only [LkLInstFrame.expectChild] at hexp he; rw [he] at hexp horigR horigD hstWf
      rw [show lkExprTag orig = 5#32 from by rw [he]; rfl]
      fsimp [wpu]; refine jnz_p rfl (wp_fwd_join fun Ja1 hJa1 => ?_); fsimp [wpu]
      rcases hstWf with rfl | ⟨rfl, hs2R⟩
      · simp only [↓reduceIte] at hexp; rw [← hexp] at hresReal
        refine jnz_p rfl ?_; let fr2 : LkLInstFrame := ⟨orig, origp, 1, st.res, s3⟩
        refine stk4_adv_store2 (fr := ⟨orig, origp, 0, s2, s3⟩)
          (fr1 := ⟨orig, origp, 1, s2, s3⟩) (fr2 := fr2) 2 (by decide) rfl rfl hfitL hm_stk
          haddrJ fun m1 hm1 => wpCall env.hGet <| ops.expr_app_arg_ok horigR (by fperm hm1 :
          (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆ bytes st.stk _ ⋆ F1)) m1) fun argp hargR =>
          lk_linst_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl
            (by simp only [fr2, he]; exact Or.inr ⟨rfl, hresReal⟩)
            (by simp [fr2, LkLInstFrame.expectChild, he]) hargR
            (fun h => ⟨W.valid_of_realE hresReal, h.2⟩) (by simp [fr2, he, lkExprFrameWork])
            hm1 fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)
      · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresReal
        refine jnz_np (by decide) ?_
        refine stk4_load_word 2 s2 (by decide) rfl hfitL hm_stk (haddrJ 2 (by decide)) ?_
        refine lk_linst_was_shared_join env ops horigR hm_w fun _ => wpCall env.hUpdApp <|
          ops.upd_app_ok horigR hs2R hresReal hm_pop fun out sw1 m1 hst1 hm1 hout => ?_
        rw [← (lkInstLP_ctors hpsNe hvsNe).2.2.1 fn arg, ← he] at hout
        exact lk_linst_post_upd_wp env ops (fr := ⟨orig, origp, 1, s2, s3⟩)
          (rest := rest) hinv hfrEq hoom0 hhr1 hst1 (by rw [he]; rfl)
          (by rw [he]; exact W.realE_mono hst1 horigR) hout (by fperm hm1)
          fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)
    · rcases fr with ⟨orig, origp, fst, s2, s3⟩; rcases hfrWf with ⟨horigR, horigD, hstWf⟩
      dsimp only [LkLInstFrame.expectChild] at hexp hlf
      rcases hlf with he | he <;>
        (rw [he] at hexp horigR horigD hstWf
         rw [show lkExprTag orig = _ from by rw [he]]; dsimp only [lkExprTag]
         fsimp [wpu]; refine jnz_np (by decide) (wp_fwd_join fun Ja1 hJa1 => ?_)
         refine wp_join_state0 (α := Unit) (fun _ ml => m = ml)
           (fun _ _ _ hmEq => by
             subst hmEq; refine wp_fwd_join fun Ja2 hJa2 => ?_; fsimp [wpu]
             rcases hstWf with rfl | ⟨rfl, hs2R⟩
             · simp only [↓reduceIte] at hexp; rw [← hexp] at hresReal
               refine jnz_p rfl ?_; let fr2 : LkLInstFrame := ⟨orig, origp, 1, st.res, s3⟩
               refine stk4_adv_store2 (fr := ⟨orig, origp, 0, s2, s3⟩)
                 (fr1 := ⟨orig, origp, 1, s2, s3⟩) (fr2 := fr2) 2 (by decide) rfl rfl hfitL
                 hm_stk haddrJ fun m1 hm1 => ?_
               have hstepBody : ∀ bp, W.RealE st.stW b bp →
                   Ja2 (st.top, bp, 0#32, 0#64, st.oom, ()) m1 := fun bp hbR =>
                 lk_linst_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl
                   (by simp only [fr2, he]; exact Or.inr ⟨rfl, hresReal⟩)
                   (by simp only [fr2, LkLInstFrame.expectChild, he, Nat.one_ne_zero, ↓reduceIte])
                   hbR (fun h => ⟨W.valid_of_realE hresReal, h.2⟩)
                   (by simp [fr2, he, lkExprFrameWork]) hm1
                   fun st' m' hmt hi' hm' hc hs =>
                     hJa2 _ m' (hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs))
               have hm1_w : (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
                   bytes st.stk (bytes64 (linstFramesWords (fr2 :: rest).reverse) ++ st.tail) ⋆ F1))
                   m1 := by fperm hm1
               first | exact wpCall env.hGet (ops.expr_lam_body_ok horigR hm1_w hstepBody)
                     | exact wpCall env.hGet (ops.expr_forall_body_ok horigR hm1_w hstepBody)
             · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresReal
               refine jnz_np (by decide) ?_
               refine stk4_load_word 2 s2 (by decide) rfl hfitL hm_stk (haddrJ 2 (by decide)) ?_
               refine lk_linst_ascent_bin_upd_wp env ops (fr := ⟨orig, origp, 1, s2, s3⟩)
                 (rest := rest) (JaOut := Ja2) hinv hfrEq hoom0 hhr1 (by rw [he]; rfl)
                 (by rw [he]; exact horigR) hm_w (fun Jo hJo => by
                   fsimp [wpu]; first
                   | (refine jnz_p rfl (wpCall env.hUpdLam <| ops.upd_lam_ok horigR hs2R hresReal
                        hm_pop fun out sw1 m1 hst1 hm1 hout => ?_)
                      rw [← (lkInstLP_ctors hpsNe hvsNe).2.2.2.1 nm ty b bi, ← he] at hout
                      exact hJo out sw1 m1 hst1 (by fperm hm1) hout)
                   | (refine jnz_np (by decide) (wpCall env.hUpdFor <| ops.upd_forall_ok horigR hs2R
                        hresReal hm_pop fun out sw1 m1 hst1 hm1 hout => ?_)
                      rw [← (lkInstLP_ctors hpsNe hvsNe).2.2.2.2.1 nm ty b bi, ← he] at hout
                      exact hJo out sw1 m1 hst1 (by fperm hm1) hout))
                 fun st' m' hmt hi' hm' hc hs =>
                   hJa2 _ m' (hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)))
           fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m rfl)
    · apply FC.Head.head_wp_cmp_eq rfl rfl
      refine jnz_f (beq_false_of_ne hne5) (wp_fwd_join fun Ja1 hJa1 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_)
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hne6) ?_
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hne7) ?_
      dsimp only [Prod.fst]
      exact lk_linst_ascent_tail_wp (e0p := e0p) (psp := psp) (vsp := vsp) (sraw := sraw)
        (B := B) (L := L) (Jc := Jc) (Ja1 := Ja1) (fr := fr) (rest := rest)
        env ops hpsNe hvsNe hinv hfrEq hoom0 hhr1 htailC hm
        fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)

end LInstLoopHelpers

/-! ## 8. Public WP Soundness Theorems (`instantiate_lparams`, `instantiate_lparams_checked`) -/

public section

theorem lk_expr_instantiate_lparams_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec)
    (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec)
    (hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateSpec)
    (hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec) :
    ∀ xs m Q X, lkExprInstantiateLParamsSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_lparams.body xs m Q X := by
  have env : LkLInstEnv Γ := ⟨hRealloc, hFree, hTag, hInc, hDec, hGet, hHasLP, hMkSort, hMkConst,
    hLvlInst, hLvlListInst, hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor, hUpdLet,
    hUpdMd, hUpdProj⟩
  dsimp [lk_expr_instantiate_lparams]
  rintro ⟨rt, pool, e0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨σ, W, Lops, Eops, s0, ext0, e0, lps, lvs, F, hdetL, hdetLL, hred0, hd0, hvOff, he0, hpsR,
     hvsR, hm0, hQ0⟩
  unfold Func.wp lk_expr_instantiate_lparams_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m' = m0 ∧ (e0.structHasLevelParam = false ∨ lps = [] ∨ lvs = []))
    (fun _ _ _ ⟨hm', hsc⟩ => by
      subst hm'
      have heq := instantiateLParamsPure_shortCircuit e0 lps lvs hsc
      exact wpCall hInc <| W.inc_ok (W.valid_of_realE he0) hm0 fun s1 m1 hst1 hm1 =>
        hQ0 e0p s1 m1 hst1 hm1 (if h0 : e0p = 0#64 then Or.inl h0
         else Or.inr ⟨h0, by rw [heq]; exact W.realE_mono hst1 he0⟩))
    fun Jsc hJsc => ?_
  fsimp [wpu]; by_cases hpsNil : lps = []
  · exact jnz_ne_t ((isTaggedScalar_iff_and1_ne psp).mp
      ((Lops.list_name_nil_iff hpsR).mpr hpsNil)) (hJsc () m0 ⟨rfl, Or.inr (Or.inl hpsNil)⟩)
  · refine jnz_ne_f ((isTaggedScalar_false_iff_and1_eq psp).mp
      (Bool.eq_false_iff.mpr fun h => hpsNil ((Lops.list_name_nil_iff hpsR).mp h))) ?_
    by_cases hvsNil : lvs = []
    · exact jnz_ne_t ((isTaggedScalar_iff_and1_ne vsp).mp
        ((Lops.list_level_nil_iff hvsR).mpr hvsNil)) (hJsc () m0 ⟨rfl, Or.inr (Or.inr hvsNil)⟩)
    · refine jnz_ne_f ((isTaggedScalar_false_iff_and1_eq vsp).mp
        (Bool.eq_false_iff.mpr fun h => hvsNil ((Lops.list_level_nil_iff hvsR).mp h))) ?_
      refine wpCall hHasLP <| Eops.expr_has_level_param_ok he0 hm0 ?_; fsimp [wpu]
      cases hlp : e0.structHasLevelParam
      · exact jnz_p rfl (hJsc () m0 ⟨rfl, Or.inl hlp⟩)
      · refine jnz_np (by decide) (wpCall hMalloc <| W.malloc_ok hm0 fun craw m1 hresC => ?_)
        rcases hresC with ⟨rfl, hm1⟩ | ⟨crawCap, hcraw0, hcrawLe, hcrawLt, _, hcrawNone, hm1⟩
        · fsimp [wpu]; exact jnz_p rfl (hQ0 0#64 s0 m1 (W.step_refl _) hm1 (Or.inl rfl))
        · fsimp [wpu]; refine jnz_np hcraw0 ?_
          have hcrawLe' : 408 ≤ crawCap := by simpa using hcrawLe
          rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)] at hm1
          let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
          refine wpCall hRepInit <| lkRepCacheBuf_init W (f := lkInstLPFn lps lvs) (F := F1) hcraw0
            (by dsimp only [F1]; fperm hm1) fun cb0 m2 hcb0Es hcb0Wf hm2 => ?_
          fsimp [wpu]
          refine wpCall hMalloc <| W.malloc_ok (F := cb0.mem ⋆ F1) (by fperm hm2)
            fun sraw m3 hresS => ?_
          rcases hresS with ⟨rfl, hm3⟩ | ⟨stkCap, hsraw0, hstkLe, hstkLt, hstkFit, hstkNone1, hm3⟩
          · fsimp [wpu]; refine jnz_p rfl (wpCall hRepDes <| Eops.rep_cache_destroy_ok (F := F1)
              hcb0Wf (by fperm hm3) fun s4 m4 hst04 hm4 => ?_)
            rw [ite_eq_left hcb0Es] at hm4
            refine wpCall hFree <| W.free_ok hcraw0 (by simp [AllocMap.insert])
              (region_craw_rejoin hcrawLe' hcrawLt hm4) fun m5 hm5 => ?_
            dsimp only [Arg.val] at hm5
            rw [allocMap_erase_insert_self hcrawNone] at hm5
            exact hQ0 0#64 s4 m5 hst04 hm5 (Or.inl rfl)
          · fsimp [wpu]; refine jnz_np hsraw0 ?_
            have hsrawCraw : sraw ≠ craw := fun h => by
              subst h; unfold AllocMap.insert at hstkNone1; simp at hstkNone1
            have hsrawNone0 : ext0 sraw = none := by
              unfold AllocMap.insert at hstkNone1; rwa [ite_eq_right hsrawCraw] at hstkNone1
            obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack (by fperm hm3 :
              (region sraw stkCap ⋆ (W.Inv s0 _ ⋆ cb0.mem ⋆ F1)) m3)
            let st0 : LkLInstLoopSt σ craw :=
              ⟨32#64, sraw, 0#64, e0p, 0#32, 0#64, 0#32, s0,
                AllocMap.insert (AllocMap.insert ext0 craw crawCap) sraw stkCap,
                cb0, stkCap, [], bs0, e0⟩
            refine wp_while_record_break (brkTs := LInstLoopTs) (lpTs := LInstLoopTs)
              (β := LkLInstLoopSt σ craw) (α := LkLInstLoopSt σ craw)
              LkLInstLoopSt.proj (LkLInstBrkInv W s0 ext0 crawCap e0 lps lvs) (LkLInstLoopMem W F1)
              LkLInstLoopSt.proj LkLInstLoopSt.meas
              (LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs) (LkLInstLoopMem W F1) emp
              (fun B bst ml hbrk hml => lk_linst_after_loop_wp (e0p := e0p) (psp := psp)
                (vsp := vsp) (sraw := sraw) (B := B) env Eops hcraw0 hcrawNone hcrawLe' hcrawLt
                hQ0 hbrk (by rwa [sep_emp] at hml))
              (fun B L stL ml hB ih hinvL hml => by
                rw [sep_emp] at hml; dsimp only [Blocks.get, LkLInstLoopSt.proj]
                apply FC.Head.head_wp_cmp_eq rfl rfl
                rcases hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
                · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_join_state (ts := LInstLoopTs)
                    (α := LkLInstLoopSt σ craw) LkLInstLoopSt.proj
                    (fun st' m' => st'.meas < stL.meas ∧
                      LkLInstLoopInv W s0 ext0 crawCap e0 lps lvs st' ∧ LkLInstLoopMem W F1 st' m')
                    (fun _ st' m' ⟨hmt, hi', hm'⟩ => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                    fun Jc hJc => ?_)
                  apply FC.Head.head_wp_cmp_eq rfl rfl
                  rcases (hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0).1 with hhr0 | hhr1
                  · exact jnz_t (beq_iff_eq.mpr hhr0) (lk_linst_descent_wp (e0p := e0p)
                      (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc)
                      env Lops Eops hdetL hdetLL hpsNil hvsNil hred0 hd0 hvOff hpsR hvsR hinvL
                      hoom0 hhr0 hml (fun st' m' hmt hi' hm' => ih st' m' hmt hi'
                        (by rw [sep_emp]; exact hm')) fun st' m' hmt hi' hm' =>
                        hJc st' m' ⟨hmt, hi', hm'⟩)
                  · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hhr1]; decide)
                      (lk_linst_ascent_wp (e0p := e0p) (psp := psp) (vsp := vsp) (sraw := sraw)
                        (B := B) (L := L) (Jc := Jc) env Eops hpsNil hvsNil hinvL hoom0 hhr1 hml
                        (fun bst m' hbk hmb => hB bst m' hbk (by rw [sep_emp]; exact hmb))
                        fun st' m' hmt hi' hm' => hJc st' m' ⟨hmt, hi', hm'⟩)
                · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hoom1]; decide)
                    (hB stL ml ⟨hinvL, fun h => absurd (hoom1.symm.trans h) (by decide)⟩
                      (by rw [sep_emp]; exact hml)))
              fun _ _ _ hL => hL st0 m3
                ⟨W.step_refl _, hsraw0, hsrawCraw, hsrawNone0, by simp [cacheBaseExt, st0, hcb0Es],
                  lkRepCacheBuf_wf_step W (W.step_refl _) (fun h => absurd hcb0Es h) hcb0Wf,
                  rfl, by dsimp only [st0]; decide, by dsimp only [st0]; decide,
                  by dsimp only [st0]; decide,
                  by change 1024 ≤ stkCap at hstkLe; dsimp [st0]; omega,
                  hstkLt, hstkFit, by simp [st0, hbs0Len], Or.inl rfl,
                  fun _ => ⟨Or.inl rfl, rfl, fun _ => he0, fun h => by cases h⟩,
                  fun _ h => by cases h⟩
                (by rw [sep_emp]; unfold LkLInstLoopMem; dsimp only [st0, List.reverse_nil,
                  linstFramesWords, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u)

theorem lk_expr_instantiate_lparams_checked_wp (Γ : Env)
    (hLen : Γ.Has "lk_list_len" lkListLenSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec)
    (hInst : Γ.Has "lk_expr_instantiate_lparams" lkExprInstantiateLParamsSpec) :
    ∀ xs m Q X, lkExprInstantiateLParamsCheckedSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_lparams_checked.body xs m Q X := by
  dsimp [lk_expr_instantiate_lparams_checked]
  rintro ⟨rt, pool, e0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨σ, W, Lops, Eops, hLenOk, s0, ext0, e0, lps, lvs, F, hdetL, hdetLL, hred0, hd0, hvOff,
     hpsLen, hvsLen, he0, hpsR, hvsR, hm0, hQ0⟩
  unfold Func.wp lk_expr_instantiate_lparams_checked_body
  refine wpCall hLen <| hLenOk.1 hpsR hm0 hpsLen <| wpCall hLen <| hLenOk.2 hvsR hm0 hvsLen ?_
  fsimp [wpu]; by_cases hlenEq : lps.length = lvs.length
  · have hbvEq : BitVec.ofNat 64 lps.length = BitVec.ofNat 64 lvs.length := by rw [hlenEq]
    refine jnz_ne_f hbvEq ?_
    refine wp_join_state0 (α := Unit)
      (fun _ m' => m' = m0 ∧ (e0.structHasLevelParam = false ∨ lvs = []))
      (fun _ _ _ ⟨hm', hsc⟩ => by
        subst hm'
        have heq : e0.instantiateLParamsPure lps lvs = e0 :=
          instantiateLParamsPure_shortCircuit e0 lps lvs
            (by rcases hsc with h | h; exact Or.inl h; exact Or.inr (Or.inr h))
        exact wpCall hInc <| W.inc_ok (W.valid_of_realE he0) hm0 fun s1 m1 hst1 hm1 =>
          hQ0 e0p s1 m1 hst1 hm1 (if h0 : e0p = 0#64 then Or.inl h0
           else Or.inr ⟨h0, hlenEq, by rw [heq]; exact W.realE_mono hst1 he0⟩))
      fun Jsc hJsc => ?_
    fsimp [wpu]; by_cases hvsNil : lvs = []
    · exact jnz_ne_t ((isTaggedScalar_iff_and1_ne vsp).mp
        ((Lops.list_level_nil_iff hvsR).mpr hvsNil)) (hJsc () m0 ⟨rfl, Or.inr hvsNil⟩)
    · refine jnz_ne_f ((isTaggedScalar_false_iff_and1_eq vsp).mp
        (Bool.eq_false_iff.mpr fun h => hvsNil ((Lops.list_level_nil_iff hvsR).mp h))) ?_
      refine wpCall hHasLP <| Eops.expr_has_level_param_ok he0 hm0 ?_; fsimp [wpu]
      cases hlp : e0.structHasLevelParam
      · exact jnz_p rfl (hJsc () m0 ⟨rfl, Or.inl hlp⟩)
      · refine jnz_np (by decide) (wpCall hInst ⟨σ, W, Lops, Eops, s0, ext0, e0, lps, lvs, F,
          hdetL, hdetLL, hred0, hd0, hvOff, he0, hpsR, hvsR, hm0, fun r s' m' hst hm' hr => ?_⟩)
        exact hQ0 r s' m' hst hm' (by
          rcases hr with rfl | ⟨hne, hre⟩; exact Or.inl rfl; exact Or.inr ⟨hne, hlenEq, hre⟩)
  · have hbvNe : BitVec.ofNat 64 lps.length ≠ BitVec.ofNat 64 lvs.length := fun h => by
      have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpsLen,
        Nat.mod_eq_of_lt hvsLen] at ht
      exact hlenEq ht
    exact jnz_ne_t hbvNe (hQ0 0#64 s0 m0 (W.step_refl _) hm0 (Or.inl rfl))

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
