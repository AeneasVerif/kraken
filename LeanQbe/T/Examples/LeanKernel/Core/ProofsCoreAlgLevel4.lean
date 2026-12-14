/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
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
# FrameCalc WP Proofs: `Core/Level.lean` Part 4 (`ProofsCoreAlgLevel4.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for:
- `lk_level_instantiate` (`lkLevelInstantiateSpec`, `lk_level_instantiate_wp`)
- `lk_level_list_instantiate` (`lkLevelListInstantiateSpec`, `lk_level_list_instantiate_wp`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime LeanQbe.T.Examples.LeanKernel.Core
open LeanObj ProofsLeanObj ProofsLeanObjDecOom Level Spec ProofsData ProofsNameLevel
open ProofsNameLevelCtors ProofsCoreAlgLevel ProofsCoreAlgLevel2 ProofsCoreAlgLevel3
open ProofsCoreAlgCommon
open scoped LeanQbe.T.FC

public section

/-! ## 1. Public Specifications -/

/-- FrameCalc WP specification of `lk_level_instantiate`. -/
@[expose] def lkLevelInstantiateSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, pool, u, ps, vs, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (s : σ)
      (ext : AllocMap) (lu : LkLevel) (lps : List LkName) (lvs : List LkLevel)
      (F : Mem 64 → Prop),
      (∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2) ∧
      lu.structDepth < 2 ^ 63 ∧ (∀ v ∈ lvs, v.getOffset < 2 ^ 63) ∧
      (W.Inv s ext ⋆ F) m ∧ W.RealL s lu u ∧ W.RealNList s lps ps ∧ W.RealLList s lvs vs ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lu.substParams lps lvs) r)) → Q (r, ()) m'

/-- FrameCalc WP specification of `lk_level_list_instantiate`. -/
@[expose] def lkLevelListInstantiateSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, pool, us, ps, vs, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (s : σ)
      (ext : AllocMap) (lus : List LkLevel) (lps : List LkName) (lvs : List LkLevel)
      (F : Mem 64 → Prop),
      (∀ s' p u1 u2, W.RealL s' u1 p → W.RealL s' u2 p → u1 = u2) ∧
      (∀ u ∈ lus, u.structDepth < 2 ^ 63) ∧ (∀ v ∈ lvs, v.getOffset < 2 ^ 63) ∧
      (W.Inv s ext ⋆ F) m ∧ W.RealLList s lus us ∧ W.RealNList s lps ps ∧ W.RealLList s lvs vs ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealLList s' (lus.map (fun u => u.substParams lps lvs)) r)) →
        Q (r, ()) m'

end

/-! ## 2. Pure `LkLevel.substParams` Lemmas, Offset Bounds, & DFS Measure -/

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

private theorem lkLevel_getOffset_le_structDepth (u : LkLevel) : u.getOffset ≤ u.structDepth := by
  induction u with
  | succ v ih => simp only [LkLevel.getOffset, LkLevel.structDepth]; omega
  | _ => simp [LkLevel.getOffset, LkLevel.structDepth]

private theorem lkLevel_mkMax_getOffset_le (u v : LkLevel) :
    (LkLevel.mkMax u v).getOffset ≤ Nat.max u.getOffset v.getOffset := by
  unfold LkLevel.mkMax Nat.max
  repeat (split <;> try omega)
  simp [LkLevel.getOffset]

private theorem lkLevel_mkIMax_getOffset_le (u v : LkLevel) :
    (LkLevel.mkIMax u v).getOffset ≤ Nat.max u.getOffset v.getOffset := by
  unfold LkLevel.mkIMax
  split
  · exact lkLevel_mkMax_getOffset_le u v
  · unfold Nat.max
    split
    · simp [LkLevel.getOffset]
    · split
      · omega
      · split
        · omega
        · simp [LkLevel.getOffset]

private theorem lkLookupParam_mem :
    ∀ {ps : List LkName} {vs : List LkLevel} {n : LkName} {v : LkLevel},
      lkLookupParam ps vs n = some v → v ∈ vs
  | p :: ps, u :: us, n, v, h => by
    unfold lkLookupParam at h
    split at h
    · injection h with h'; subst h'; exact List.mem_cons_self
    · exact List.mem_cons_of_mem u (lkLookupParam_mem h)
  | [], _, _, _, h => by simp [lkLookupParam] at h
  | _ :: _, [], _, _, h => by simp [lkLookupParam] at h

private theorem lkLevel_substParams_getOffset_le (u : LkLevel) (ps : List LkName)
    (vs : List LkLevel) (M : Nat) (hM : ∀ v ∈ vs, v.getOffset ≤ M) :
    (u.substParams ps vs).getOffset ≤ u.structDepth + M := by
  induction u with
  | zero | mvar _ =>
    unfold LkLevel.substParams; split <;> simp [LkLevel.getOffset, LkLevel.structDepth]
  | param n =>
    unfold LkLevel.substParams; split
    · simp [LkLevel.getOffset, LkLevel.structDepth]
    · dsimp only
      cases hlk : lkLookupParam ps vs n with
      | none => simp [LkLevel.getOffset, LkLevel.structDepth]
      | some v =>
        simp only [Option.getD_some, LkLevel.structDepth, Nat.zero_add]
        exact hM v (lkLookupParam_mem hlk)
  | succ v ih =>
    unfold LkLevel.substParams; split
    · have := lkLevel_getOffset_le_structDepth (.succ v); omega
    · simp only [LkLevel.getOffset, LkLevel.structDepth]; omega
  | max a b iha ihb =>
    unfold LkLevel.substParams; split
    · have := lkLevel_getOffset_le_structDepth (.max a b); omega
    · have hm := lkLevel_mkMax_getOffset_le (a.substParams ps vs) (b.substParams ps vs)
      simp only [LkLevel.structDepth, Nat.max] at hm ⊢; omega
  | imax a b iha ihb =>
    unfold LkLevel.substParams; split
    · have := lkLevel_getOffset_le_structDepth (.imax a b); omega
    · have hm := lkLevel_mkIMax_getOffset_le (a.substParams ps vs) (b.substParams ps vs)
      simp only [LkLevel.structDepth, Nat.max] at hm ⊢; omega

private theorem lkLevel_substParams_getOffset_lt (u : LkLevel) (ps : List LkName)
    (vs : List LkLevel) (hd : u.structDepth < 2 ^ 63) (hv : ∀ v ∈ vs, v.getOffset < 2 ^ 63) :
    (u.substParams ps vs).getOffset < 2 ^ 64 := by
  have h := lkLevel_substParams_getOffset_le u ps vs (2 ^ 63 - 1)
    (fun v hm => Nat.le_sub_one_of_lt (hv v hm))
  omega

private theorem lkLevel_substParams_eq_self (u : LkLevel) (ps : List LkName) (vs : List LkLevel)
    (h : u.structHasParam = false ∨ ps = [] ∨ vs = []) : u.substParams ps vs = u := by
  unfold LkLevel.substParams
  rcases h with h1 | h1 | h1 <;> simp [h1]

private theorem lkLevel_substParams_ctors {ps : List LkName} {vs : List LkLevel}
    (hps : ps ≠ []) (hvs : vs ≠ []) :
    (∀ n, (LkLevel.param n).substParams ps vs = (lkLookupParam ps vs n).getD (.param n)) ∧
    (∀ v, v.structHasParam = true →
      (LkLevel.succ v).substParams ps vs = .succ (v.substParams ps vs)) ∧
    (∀ a b, (a.structHasParam || b.structHasParam) = true →
      (LkLevel.max a b).substParams ps vs =
        LkLevel.mkMax (a.substParams ps vs) (b.substParams ps vs)) ∧
    (∀ a b, (a.structHasParam || b.structHasParam) = true →
      (LkLevel.imax a b).substParams ps vs =
        LkLevel.mkIMax (a.substParams ps vs) (b.substParams ps vs)) := by
  have hp : ps.isEmpty = false := List.isEmpty_eq_false_iff.mpr hps
  have hv : vs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvs
  refine ⟨fun n => by
      conv => lhs; unfold LkLevel.substParams
      simp [LkLevel.structHasParam, hp, hv],
    fun v h => by
      conv => lhs; unfold LkLevel.substParams
      simp [LkLevel.structHasParam, h, hp, hv],
    fun a b h => by
      conv => lhs; unfold LkLevel.substParams
      simp [LkLevel.structHasParam, h, hp, hv],
    fun a b h => by
      conv => lhs; unfold LkLevel.substParams
      simp [LkLevel.structHasParam, h, hp, hv]⟩

private def lkLevelDfsWork : LkLevel → Nat
  | .zero | .param _ | .mvar _ => 2
  | .succ u => 2 + lkLevelDfsWork u
  | .max u v => 3 + lkLevelDfsWork u + lkLevelDfsWork v
  | .imax u v => 3 + lkLevelDfsWork u + lkLevelDfsWork v

private theorem lkLevelDfsWork_ge2 (u : LkLevel) : 2 ≤ lkLevelDfsWork u := by
  cases u <;> simp [lkLevelDfsWork] <;> omega

private def lkLevelFrameWork : LkLevel → Nat → Nat
  | .max _ v, 1 => 2 + lkLevelDfsWork v
  | .imax _ v, 1 => 2 + lkLevelDfsWork v
  | _, _ => 1

private def lkLevelStackWork : List (LkLevel × Nat) → Nat
  | [] => 0
  | (u, st) :: rest => lkLevelFrameWork u st + lkLevelStackWork rest

/-! ## 3. BitVec, `AllocMap`, & 3-Word Stack Helpers -/

private theorem bv64_add_nat {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h]
private theorem bv64_ult_iff {a b : BitVec 64} :
    (a.ult b = true ↔ a.toNat < b.toNat) ∧ (a.ult b = false ↔ ¬ a.toNat < b.toNat) := by
  unfold BitVec.ult; exact ⟨decide_eq_true_iff, decide_eq_false_iff_not⟩
private theorem bv64_word3_off (stk k : BitVec 64) (j : Nat) :
    stk + (((k * (3 : BitVec 64)) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (3 * k.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (3 : BitVec 64).toNat = 3 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]
  omega
private theorem bv64_word3_off0 (stk k : BitVec 64) :
    stk + ((k * (3 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (3 * k.toNat)) := by simpa using bv64_word3_off stk k 0
private theorem bv64_stk3_realloc_arith {cap : BitVec 64}
    (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧ (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) * (24 : BitVec 64)).toNat = 24 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) * (24 : BitVec 64) ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsz : ((cap <<< (1 : BitVec 64)) * (24 : BitVec 64)).toNat = 24 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hncap, show (24 : BitVec 64).toNat = 24 from rfl,
      Nat.mul_comm _ 24, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hncap, Bool.eq_false_iff.mpr (by unfold BitVec.ule; rw [hncap]; simp; omega), hsz,
    fun h => by have ht := congrArg BitVec.toNat h; rw [hsz] at ht; simp at ht; omega⟩
private theorem allocMap_erase_insert_self {m : AllocMap} {p : BitVec 64} {v : Nat}
    (hnone : m p = none) : AllocMap.erase (AllocMap.insert m p v) p = m := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]
private theorem lkBaseFreeBytes {rt pool p : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s : σ} {ext : AllocMap} {cap : Nat} {bs : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost} (hp0 : p ≠ 0#64) (hnone : ext p = none) (hlen : bs.length = cap)
    (hm : (W.Inv s (AllocMap.insert ext p cap) ⋆ bytes p bs ⋆ F) m)
    (hQ : ∀ m', (W.Inv s ext ⋆ F) m' → Q () m') : c0MheapFreeSpec (rt, p, ()) m Q X :=
  W.free_ok hp0 (by simp [AllocMap.insert]) (bytes_to_region_sep hlen hm) fun m' hm' =>
    hQ m' (by rwa [allocMap_erase_insert_self hnone] at hm')

private structure LkInstFrame where
  mk :: (orig : LkLevel) (origp : BitVec 64) (st : Nat) (lhs : BitVec 64)
private def LkInstFrame.words (fr : LkInstFrame) : List (BitVec 64) :=
  [fr.origp, BitVec.ofNat 64 fr.st, fr.lhs]
private def instFramesWords (frames : List LkInstFrame) : List (BitVec 64) :=
  frames.flatMap LkInstFrame.words
private theorem instFramesWords_length (frames : List LkInstFrame) :
    (instFramesWords frames).length = 3 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    simp only [instFramesWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkInstFrame.words, List.length_nil] at ih ⊢; omega
private theorem instFramesWords_rev_cons (fr : LkInstFrame) (rest : List LkInstFrame) :
    instFramesWords (fr :: rest).reverse = instFramesWords rest.reverse ++ fr.words := by
  rw [List.reverse_cons]; simp [instFramesWords, List.flatMap_append]
private theorem bytes64_inst_pop {stk : BitVec 64} {fr : LkInstFrame}
    {rest : List LkInstFrame} {tail : List UInt8} :
    bytes stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ tail) =
      bytes stk (bytes64 (instFramesWords rest.reverse) ++ (bytes64 fr.words ++ tail)) := by
  rw [instFramesWords_rev_cons, bytes64_append, List.append_assoc]
private theorem list_set_append_right_l {α : Type} :
    ∀ (a b : List α) (j : Nat) (v : α), (a ++ b).set (a.length + j) v = a ++ b.set j v
  | [], _, _, _ => by simp
  | x :: xs, b, j, v => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.set_cons_succ]
    exact congrArg (x :: ·) (list_set_append_right_l xs b j v)
private theorem stk3_split_top {stk : BitVec 64} {fr : LkInstFrame} {rest : List LkInstFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (j : Nat) (hj : j < 3)
    (hfit : 24 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m) :
    let ws := instFramesWords (fr :: rest).reverse; let k := 3 * rest.length + j
    (cell64 (stk + BitVec.ofNat 64 (8 * k)) (fr.words[j]'(by simp [LkInstFrame.words]; omega)) ⋆
      (bytes stk (bytes64 (ws.take k)) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * (k + 1))) (bytes64 (ws.drop (k + 1)) ++ tail) ⋆ F)) m := by
  have hl : (instFramesWords (fr :: rest).reverse).length = 3 * (rest.length + 1) := by
    rw [instFramesWords_length, List.length_reverse, List.length_cons]
  have hsp := bytes64_split_word (base := stk) (ws := instFramesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 3 * rest.length + j) (by omega) (by omega) hm
  have hval : (instFramesWords (fr :: rest).reverse)[3 * rest.length + j]'(by omega) =
      fr.words[j]'(by simp [LkInstFrame.words]; omega) := by
    simp only [instFramesWords_rev_cons]
    rw [List.getElem_append_right (by rw [instFramesWords_length, List.length_reverse]; omega)]
    simp [instFramesWords_length, List.length_reverse]
  rw [hval] at hsp; dsimp only; fperm hsp
private theorem stk3_load_word {stk p : BitVec 64} {fr : LkInstFrame} {rest : List LkInstFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 64 → Prop}
    (j : Nat) (v : BitVec 64) (hj : j < 3)
    (hv : fr.words[j]'(by simp [LkInstFrame.words]; omega) = v)
    (hfit : 24 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (3 * rest.length + j))) (hk : Q v) :
    ∃ x, loadVal m i64 p = some x ∧ Q x := by
  have hsp := stk3_split_top j hj hfit hm; rw [hv] at hsp; exact load_cell64_step _ hsp haddr hk
private theorem stk3_store_top {stk p v : BitVec 64} {fr fr' : LkInstFrame}
    {rest : List LkInstFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (j : Nat) (hj : j < 3) (hupd : fr.words.set j v = fr'.words)
    (hfit : 24 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (3 * rest.length + j)))
    (hk : ∀ m', (bytes stk (bytes64 (instFramesWords (fr' :: rest).reverse) ++ tail) ⋆ F) m' →
      Q m') : storeOk m i64 p ∧ Q (storeMem m i64 p v) := by
  have hl : (instFramesWords (fr :: rest).reverse).length = 3 * (rest.length + 1) := by
    rw [instFramesWords_length, List.length_reverse, List.length_cons]
  refine store_cell64_step _ v (stk3_split_top j hj hfit hm) haddr fun m' hm' => ?_
  have hmg := bytes64_merge_word (base := stk) (ws := instFramesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 3 * rest.length + j) (v := v) (by omega) (by omega)
    (by fperm hm')
  rw [show (instFramesWords (fr :: rest).reverse).set (3 * rest.length + j) v =
      instFramesWords (fr' :: rest).reverse from by
    rw [instFramesWords_rev_cons, instFramesWords_rev_cons,
      show 3 * rest.length = (instFramesWords rest.reverse).length by
        rw [instFramesWords_length, List.length_reverse], list_set_append_right_l, hupd]] at hmg
  exact hk m' hmg
private theorem bytes_u64_push1_step {stk p : BitVec 64} (x : BitVec 64) {ws : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (htail : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64) (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * ws.length)) :
    storeOk m i64 p ∧
      (bytes stk (bytes64 (ws ++ [x]) ++ tail.drop 8) ⋆ F) (storeMem m i64 p x) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split htail hfit hm
  exact store_cell64_step _ x hsp haddr fun _ hm' =>
    bytes_u64_push_merge (by rw [List.length_drop]; omega) hm'
private theorem lkInst_pop_arith {tp : BitVec 64} {fr : LkInstFrame} {rest : List LkInstFrame}
    {tl : List UInt8} {cap : Nat} (hfl : rest.length + 1 = tp.toNat)
    (htl : 24 * (rest.length + 1) + tl.length = cap) :
    (tp - 1#64).toNat = rest.length ∧
    24 * rest.length + (bytes64 fr.words ++ tl).length = cap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
    show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, ?_⟩
  rw [List.length_append, bytes64_length]
  simp only [LkInstFrame.words, List.length_cons, List.length_nil]; omega

/-! ## 4. Frame Semantics, Extractors, & Helpers for `lk_level_instantiate` -/

private def LkInstFrame.expectChild (fr : LkInstFrame) : LkLevel :=
  match fr.orig with
  | .succ a => a
  | .max a b | .imax a b => if fr.st = 1 then a else b
  | u => u

section InstPreds
variable {rt pool : BitVec 64} {σ : Type}
private abbrev LkInstFrame.StWf (W : LkBaseWorld rt pool σ) (lps : List LkName)
    (lvs : List LkLevel) (s : σ) (fr : LkInstFrame) : Prop :=
  match fr.orig with
  | .succ _ => fr.st = 0
  | .max a _ | .imax a _ => fr.st = 1 ∨ (fr.st = 2 ∧ W.RealL s (a.substParams lps lvs) fr.lhs)
  | _ => False
private def LkInstFrame.Wf (W : LkBaseWorld rt pool σ) (lps : List LkName) (lvs : List LkLevel)
    (s : σ) (fr : LkInstFrame) : Prop :=
  W.RealL s fr.orig fr.origp ∧ fr.orig.structHasParam = true ∧ fr.orig.structDepth < 2 ^ 63 ∧
  fr.StWf W lps lvs s
private theorem lkInstFrame_wf_step {W : LkBaseWorld rt pool σ} {lps : List LkName}
    {lvs : List LkLevel} {s s' : σ} {fr : LkInstFrame} (hst : W.Step s s')
    (hwf : fr.Wf W lps lvs s) : fr.Wf W lps lvs s' := by
  rcases fr with ⟨orig, origp, st, lhs⟩; rcases hwf with ⟨hr, hp, hd, hm⟩
  refine ⟨W.realL_mono hst hr, hp, hd, ?_⟩
  cases orig with
  | max _ _ | imax _ _ =>
    rcases hm with h1 | ⟨h2, hl⟩; exact Or.inl h1; exact Or.inr ⟨h2, W.realL_mono hst hl⟩
  | _ => exact hm
private def LkInstFramesOk (W : LkBaseWorld rt pool σ) (lps : List LkName) (lvs : List LkLevel)
    (u0 : LkLevel) (s : σ) : List LkInstFrame → LkLevel → Prop
  | [], topL => topL = u0
  | fr :: rest, topL =>
    fr.Wf W lps lvs s ∧ fr.expectChild = topL ∧ LkInstFramesOk W lps lvs u0 s rest fr.orig
private theorem lkInstFramesOk_step {W : LkBaseWorld rt pool σ} {lps : List LkName}
    {lvs : List LkLevel} {u0 : LkLevel} {s s' : σ} {frames : List LkInstFrame} {topL : LkLevel}
    (hst : W.Step s s') (hok : LkInstFramesOk W lps lvs u0 s frames topL) :
    LkInstFramesOk W lps lvs u0 s' frames topL := by
  induction frames generalizing topL with
  | nil => exact hok
  | cons _ _ ih =>
    rcases hok with ⟨hwf, hexp, hrest⟩; exact ⟨lkInstFrame_wf_step hst hwf, hexp, ih hrest⟩
private theorem lkInstFramesOk_depth_lt {W : LkBaseWorld rt pool σ} {lps : List LkName}
    {lvs : List LkLevel} {u0 : LkLevel} {s : σ} {frames : List LkInstFrame} {topL : LkLevel}
    (hd0 : u0.structDepth < 2 ^ 63) (hok : LkInstFramesOk W lps lvs u0 s frames topL) :
    topL.structDepth < 2 ^ 63 := by
  cases frames with
  | nil => subst hok; exact hd0
  | cons fr _ =>
    rcases fr with ⟨orig, _, st, _⟩; rcases hok with ⟨⟨_, _, hd, _⟩, hexp, _⟩
    dsimp only [LkInstFrame.expectChild] at hexp
    cases orig with
    | succ a => dsimp only at hexp; subst hexp; simp only [LkLevel.structDepth] at hd; omega
    | max a b | imax a b =>
      dsimp only at hexp
      split at hexp <;> (subst hexp; simp only [LkLevel.structDepth, Nat.max] at hd; omega)
    | _ => dsimp only at hexp; subst hexp; exact hd
end InstPreds

private abbrev InstLoopTs : List Ty := [i64, i64, i64, i64, i32, i64, i32]
private abbrev InstAscTs : List Ty := [i64, i64, i32, i64, i32]

private structure LkInstEnv (Γ : Env) : Prop where
  mk ::
  (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
  (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
  (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
  (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
  (hInc : Γ.Has "lk_inc" lkIncSpec)
  (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
  (hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
  (hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamSpec)
  (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccSpec)
  (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxSpec)
  (hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxSpec)

private structure LkInstLoopSt (σ : Type) where
  mk ::
  (cap stk top cur : BitVec 64) (hasRes : BitVec 32) (res : BitVec 64) (oom : BitVec 32)
  (stW : σ) (stkCap : Nat) (frames : List LkInstFrame) (tail : List UInt8) (topL : LkLevel)

private def LkInstLoopSt.proj {σ : Type} (st : LkInstLoopSt σ) : Tup Val InstLoopTs :=
  (st.cap, st.stk, st.top, st.cur, st.hasRes, st.res, st.oom, ())
private def LkInstLoopSt.meas {σ : Type} (st : LkInstLoopSt σ) : Nat :=
  (if st.oom = 0#32 then 1 else 0) +
  lkLevelStackWork (st.frames.map fun fr => (fr.orig, fr.st)) +
  (if st.hasRes = 0#32 then lkLevelDfsWork st.topL else 0)

section InstLoopPreds
variable {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
  (s0 : σ) (ext0 : AllocMap) (u0 : LkLevel) (lps : List LkName) (lvs : List LkLevel)
private def LkInstLoopInv (st : LkInstLoopSt σ) : Prop :=
  W.Step s0 st.stW ∧ st.stk ≠ 0#64 ∧ ext0 st.stk = none ∧
  st.frames.length = st.top.toNat ∧ st.top.toNat ≤ st.cap.toNat ∧
  0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  24 * st.cap.toNat ≤ st.stkCap ∧ st.stkCap < 2 ^ 64 ∧ st.stk.toNat + st.stkCap < 2 ^ 64 ∧
  24 * st.frames.length + st.tail.length = st.stkCap ∧ (st.oom = 0#32 ∨ st.oom = 1#32) ∧
  (st.oom = 0#32 → (st.hasRes = 0#32 ∨ st.hasRes = 1#32) ∧
    LkInstFramesOk W lps lvs u0 st.stW st.frames st.topL ∧
    (st.hasRes = 0#32 → W.RealL st.stW st.topL st.cur) ∧
    (st.hasRes = 1#32 → W.RealL st.stW (st.topL.substParams lps lvs) st.res)) ∧
  (∀ fr ∈ st.frames, W.ValidObj st.stW fr.lhs)
private def LkInstLoopMem (F : Mem 64 → Prop) (st : LkInstLoopSt σ) : Mem 64 → Prop :=
  W.Inv st.stW (AllocMap.insert ext0 st.stk st.stkCap) ⋆
    bytes st.stk (bytes64 (instFramesWords st.frames.reverse) ++ st.tail) ⋆ F
private def LkInstBrkInv (st : LkInstLoopSt σ) : Prop :=
  LkInstLoopInv W s0 ext0 u0 lps lvs st ∧
  (st.oom = 0#32 → st.frames = [] ∧ W.RealL st.stW (u0.substParams lps lvs) st.res)
private abbrev InstContOk (F : Mem 64 → Prop) (st : LkInstLoopSt σ) (K : Cont InstLoopTs) : Prop :=
  ∀ (st' : LkInstLoopSt σ) m', st'.meas < st.meas →
    LkInstLoopInv W s0 ext0 u0 lps lvs st' → LkInstLoopMem W ext0 F st' m' → K st'.proj m'
private abbrev InstAscContOk (F : Mem 64 → Prop) (st : LkInstLoopSt σ) (K : Cont InstAscTs) :
    Prop :=
  ∀ (st' : LkInstLoopSt σ) m', st'.meas < st.meas →
    LkInstLoopInv W s0 ext0 u0 lps lvs st' → LkInstLoopMem W ext0 F st' m' →
    st'.cap = st.cap → st'.stk = st.stk →
    K (st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m'
end InstLoopPreds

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

section InstExprs
variable (rt pool u0p psp vsp sraw : BitVec 64)
private def instLoopRoot : Expr Val Cont [i64] :=
  lk_level_instantiate_body Val Cont (rt, pool, u0p, psp, vsp, ())
  |> kGrpE (ts := []) (fun _ _ => True) |> kCall (bs := [i32]) (1#32, ()) |> kF
  |> kL0 |> kF |> kL0 |> kF |> kL0 |> kCall (bs := [i64]) (sraw, ()) |> kF
private def instAfterExpr (B : Cont InstLoopTs) (st : Tup Val InstLoopTs) :=
  instLoopRoot rt pool u0p psp vsp sraw |> kGrpB0 B st
private def instIterExpr (B L : Cont InstLoopTs) (st : Tup Val InstLoopTs) :=
  instLoopRoot rt pool u0p psp vsp sraw |> kGrpE B |> kGrpB0 L st
private def instDescentExpr (B L Jc : Cont InstLoopTs) (st : Tup Val InstLoopTs) :=
  instIterExpr rt pool u0p psp vsp sraw B L st
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT |> kGrpE Jc
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT
private def instPushExpr (B L Jc Jd2 : Cont InstLoopTs) (tag : BitVec 32)
    (st : Tup Val InstLoopTs) :=
  instDescentExpr rt pool u0p psp vsp sraw B L Jc st
  |> kGrpE (ts := InstLoopTs) (fun _ _ => True) |> kCall (bs := [i32]) (1#32, ()) |> kF
  |> kCall (bs := [i32]) (tag, ()) |> kGrpE Jd2 |> kF
private def instAscentExpr (B L Jc : Cont InstLoopTs) (st : Tup Val InstLoopTs) :=
  instIterExpr rt pool u0p psp vsp sraw B L st
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT |> kGrpE Jc
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzE
private def instAscentBinExpr (B L Jc : Cont InstLoopTs) (Ja : Cont InstAscTs)
    (origp fst : BitVec 64) (st : Tup Val InstLoopTs) :=
  let tm1 := st.snd.snd.fst - (1 : BitVec 64)
  instAscentExpr rt pool u0p psp vsp sraw B L Jc st |> kF
  |> kLet (ts := [i64]) (tm1, ()) |> kLet (ts := [i64]) (tm1 * (3 : BitVec 64), ())
  |> kL0 |> kL0 |> kLoad origp |> kL0 |> kL0 |> kL0 |> kLoad fst
  |> kGrpE (ts := InstAscTs) (fun _ _ => True) |> kF |> kGrpE Ja |> kF
end InstExprs

section InstLoopHelpers
variable {Γ : Env} {rt pool u0p psp vsp sraw : BitVec 64} {σ : Type}
  {W : LkBaseWorld rt pool σ} {s0 : σ} {ext0 : AllocMap} {u0 : LkLevel}
  {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

private theorem lkInstLoopInv_set_oom {st : LkInstLoopSt σ} {sw' : σ} {res' : BitVec 64}
    (hinv : LkInstLoopInv W s0 ext0 u0 lps lvs st) (hstep : W.Step st.stW sw') :
    LkInstLoopInv W s0 ext0 u0 lps lvs { st with res := res', oom := 1#32, stW := sw' } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, hfv⟩
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Or.inr rfl,
    (fun h => by cases h), fun f hf => W.valid_mono hstep (hfv f hf)⟩

private theorem lkInstLoopInv_set_res {st : LkInstLoopSt σ} {sw' : σ} {res' : BitVec 64}
    (hinv : LkInstLoopInv W s0 ext0 u0 lps lvs st) (hoom0 : st.oom = 0#32)
    (hstep : W.Step st.stW sw') (hres : W.RealL sw' (st.topL.substParams lps lvs) res') :
    LkInstLoopInv W s0 ext0 u0 lps lvs
      { st with hasRes := 1#32, res := res', stW := sw' } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hok, hfv⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Or.inl hoom0,
    fun _ => ⟨Or.inr rfl, lkInstFramesOk_step hstep hfrs, (fun h => by cases h), fun _ => hres⟩,
    fun f hf => W.valid_mono hstep (hfv f hf)⟩

private theorem lkInstLoopInv_pop_oom {st : LkInstLoopSt σ} {fr : LkInstFrame}
    {rest : List LkInstFrame} {sw' : σ} {res' : BitVec 64}
    (hinv : LkInstLoopInv W s0 ext0 u0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hstep : W.Step st.stW sw') :
    LkInstLoopInv W s0 ext0 u0 lps lvs { st with
      top := st.top - 1#64, res := res', oom := 1#32, stW := sw',
      frames := rest, tail := bytes64 fr.words ++ st.tail } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, hfv⟩
  rw [hfrEq] at hfv; rw [hfrEq, List.length_cons] at h3 h10
  obtain ⟨hsub, hpop⟩ := lkInst_pop_arith h3 h10
  exact ⟨W.step_trans h0 hstep, h1, h2, hsub.symm, by dsimp only; omega, h5, h6, h7, h8, h9, hpop,
    Or.inr rfl, (fun h => by cases h),
    fun f hf => W.valid_mono hstep (hfv f (List.mem_cons_of_mem fr hf))⟩

private theorem lkInstLoopInv_pop_ok {st : LkInstLoopSt σ} {fr : LkInstFrame}
    {rest : List LkInstFrame} {sw' : σ} {out : BitVec 64}
    (hinv : LkInstLoopInv W s0 ext0 u0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hstep : W.Step st.stW sw')
    (hout : W.RealL sw' (fr.orig.substParams lps lvs) out) :
    LkInstLoopInv W s0 ext0 u0 lps lvs { st with
      top := st.top - 1#64, hasRes := 1#32, res := out, stW := sw',
      frames := rest, tail := bytes64 fr.words ++ st.tail, topL := fr.orig } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, hok, hfv⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0; rw [hfrEq] at hfrs hfv; rcases hfrs with ⟨_, _, hrest⟩
  rw [hfrEq, List.length_cons] at h3 h10; obtain ⟨hsub, hpop⟩ := lkInst_pop_arith h3 h10
  exact ⟨W.step_trans h0 hstep, h1, h2, hsub.symm, by dsimp only; omega, h5, h6, h7, h8, h9, hpop,
    Or.inl hoom0, fun _ => ⟨Or.inr rfl, lkInstFramesOk_step hstep hrest,
      (fun h => by cases h), fun _ => hout⟩,
    fun f hf => W.valid_mono hstep (hfv f (List.mem_cons_of_mem fr hf))⟩

/-! ### 4.1 After-Loop OOM Unwind & Free -/

private theorem lk_inst_after_loop_wp (env : LkInstEnv Γ)
    {B : Cont InstLoopTs} {st : LkInstLoopSt σ} {m : Mem 64}
    (hQ0 : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext0 ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (u0.substParams lps lvs) r)) → Q (r, ()) m')
    (hbrk : LkInstBrkInv W s0 ext0 u0 lps lvs st) (hm : LkInstLoopMem W ext0 F st m) :
    wp Γ Q X (instAfterExpr rt pool u0p psp vsp sraw B st.proj) m := by
  rcases hbrk with ⟨⟨hstep0, hstk0, hstkNone, hflen, htopLe, _, hcapLe, _, hstkCapLt, _,
    htotLen, hoomOr, _, hfv0⟩, hokDone⟩
  dsimp only [instAfterExpr, instLoopRoot, kF, kLet, kCall, kJnzE, kGrpB0, kGrpE, kL0,
    lk_level_instantiate_body, Blocks.get, LkInstLoopSt.proj]
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × σ × List LkInstFrame × List UInt8) (fun a => (a.1, a.2.1, ()))
    (fun a m1 => let (_, res', sw', frs', tl') := a
      W.Step st.stW sw' ∧ 24 * frs'.length + tl'.length = st.stkCap ∧
      (res' = 0#64 ∨ (res' ≠ 0#64 ∧ W.RealL sw' (u0.substParams lps lvs) res')) ∧
      (W.Inv sw' (AllocMap.insert ext0 st.stk st.stkCap) ⋆
        bytes st.stk (bytes64 (instFramesWords frs'.reverse) ++ tl') ⋆ F) m1) ?_ ?_
  · rintro _Jd ⟨_, res', sw', frs', tl'⟩ m1 ⟨hsw', hlen', hres', hm1⟩; dsimp only [Blocks.get]
    have hbsLen : (bytes64 (instFramesWords frs'.reverse) ++ tl').length = st.stkCap := by
      rw [List.length_append, bytes64_length, instFramesWords_length, List.length_reverse]; omega
    exact wpCall env.hFree <| lkBaseFreeBytes hstk0 hstkNone hbsLen hm1 fun m2 hm2 =>
      hQ0 res' sw' m2 (W.step_trans hstep0 hsw') hm2 hres'
  · intro Jd hJd; rcases hoomOr with hoom0 | hoom1
    · rw [hoom0]; fsimp [wpu]
      refine jnz_ne_f rfl (hJd (st.top, st.res, st.stW, st.frames, st.tail) m
        ⟨W.step_refl _, htotLen,
          by by_cases h : st.res = 0#64; exact Or.inl h; exact Or.inr ⟨h, (hokDone hoom0).2⟩,
          hm⟩)
    · rw [hoom1]; fsimp [wpu]; refine jnz_ne_t (by decide) ?_
      refine wp_while_record (ts := [i64]) (α := BitVec 64 × σ × List LkInstFrame × List UInt8)
        (fun a => (a.1, ())) (fun a => a.2.2.1.length)
        (fun a => let (tp, sw, frs, tl) := a
          W.Step st.stW sw ∧ frs.length = tp.toNat ∧ tp.toNat ≤ 0x01000000 ∧
          24 * frs.length + tl.length = st.stkCap ∧ (∀ fr ∈ frs, W.ValidObj sw fr.lhs))
        (fun a => let (_, sw, frs, tl) := a
          W.Inv sw (AllocMap.insert ext0 st.stk st.stkCap) ⋆
            bytes st.stk (bytes64 (instFramesWords frs.reverse) ++ tl) ⋆ F) emp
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
        obtain ⟨htpSub, htlPop⟩ := lkInst_pop_arith (fr := fr) hfl htlLen
        have hgt : (0#64 : BitVec 64).ult tp = true := by unfold BitVec.ult; simp; omega
        have hfitL : 24 * (rest.length + 1) + tl.length < 2 ^ 64 := by omega
        have haddr1 := bv64_word3_off st.stk (tp - 1#64) 1; rw [htpSub] at haddr1
        have haddr2 := bv64_word3_off st.stk (tp - 1#64) 2; rw [htpSub] at haddr2
        fsimp [wpu]; refine jnz_t hgt ?_
        refine wp_join_state0 (α := σ) (fun sw' m' => W.Step sw sw' ∧
          (W.Inv sw' (AllocMap.insert ext0 st.stk st.stkCap) ⋆
            bytes st.stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ tl) ⋆ F) m')
          (fun _ sw' m' ⟨hsw', hm'⟩ => by
            rw [bytes64_inst_pop] at hm'
            exact ih (tp - 1#64, sw', rest, bytes64 fr.words ++ tl) m' (by simp)
              ⟨W.step_trans hsw hsw', htpSub.symm, by omega, htlPop,
                fun f hf => W.valid_mono hsw' (hfrV f (List.mem_cons_of_mem fr hf))⟩
              (by rw [sep_emp]; exact hm'))
          fun J1 hJ1 => ?_
        fsimp [wpu]
        refine stk3_load_word 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL
          (by fperm hm1 : (bytes st.stk _ ⋆ (W.Inv sw _ ⋆ F)) m1) haddr1 ?_
        by_cases hst2 : BitVec.ofNat 64 fr.st = 2#64
        · refine jnz_p hst2 ?_
          refine stk3_load_word 2 fr.lhs (by decide) rfl hfitL
            (by fperm hm1 : (bytes st.stk _ ⋆ (W.Inv sw _ ⋆ F)) m1) haddr2 ?_
          exact wpCall env.hDec <| W.dec_ok (hfrV fr List.mem_cons_self) (by fperm hm1 :
            (W.Inv sw _ ⋆ (bytes st.stk _ ⋆ F)) m1) fun _ sw' m2 hstep hm2 =>
            hJ1 sw' m2 ⟨hstep, by fperm hm2⟩
        · exact jnz_np hst2 (hJ1 sw m1 ⟨W.step_refl _, hm1⟩)

/-! ### 4.2 Descent: Push/Realloc & Main Descent -/

private theorem lk_inst_push_wp (env : LkInstEnv Γ) (ops : LkLevelWorldOps W)
    {B L Jc Jd : Cont InstLoopTs} {st : LkInstLoopSt σ} {m : Mem 64}
    (hd0 : u0.structDepth < 2 ^ 63)
    (hinv : LkInstLoopInv W s0 ext0 u0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hp : st.topL.structHasParam = true)
    (hcomp : match st.topL with | .succ _ | .max _ _ | .imax _ _ => True | _ => False)
    (hm : LkInstLoopMem W ext0 F st m)
    (hL : InstContOk W s0 ext0 u0 lps lvs F st L)
    (hJd : InstContOk W s0 ext0 u0 lps lvs F st Jd) :
    wp Γ Q X (instPushExpr rt pool u0p psp vsp sraw B L Jc Jd (lkLevelTag st.topL) st.proj) m := by
  have hinvFull := hinv
  rcases hinv with ⟨hstep0, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, _, hok, hfv⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0; have hcurReal := hhr0Ok hhr0
  have htopD := lkInstFramesOk_depth_lt hd0 hfrs
  unfold LkInstLoopMem at hm; unfold InstContOk LkInstLoopMem at hL hJd
  dsimp only [instPushExpr, instDescentExpr, instIterExpr, instLoopRoot, kF, kLet, kCall,
    kJnzT, kJnzE, kGrpB0, kGrpE, kL0, lk_level_instantiate_body, Blocks.get, LkInstLoopSt.proj]
  refine wp_join_state (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × Nat × List UInt8) (fun a => (a.1, a.2.1, 0#32, ()))
    (fun a m1 => let (cap', stk', stkCap', tl') := a
      stk' ≠ 0#64 ∧ ext0 stk' = none ∧ st.top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
      cap'.toNat ≤ 0x01000000 ∧ 24 * cap'.toNat ≤ stkCap' ∧ stkCap' < 2 ^ 64 ∧
      stk'.toNat + stkCap' < 2 ^ 64 ∧ 24 * st.frames.length + tl'.length = stkCap' ∧
      (W.Inv st.stW (AllocMap.insert ext0 stk' stkCap') ⋆
        bytes stk' (bytes64 (instFramesWords st.frames.reverse) ++ tl') ⋆ F) m1) ?_ ?_
  · rintro _Jr ⟨cap', stk', stkCap', tl'⟩ m1
      ⟨hstk0', hstkNone', htopLt', hcapPos', hcapLe', hstkCapLe', hstkCapLt', hstkFit',
       htotLen', hm1⟩
    dsimp only [Blocks.get]; fsimp [wpu]
    have hwsLen : (instFramesWords st.frames.reverse).length = 3 * st.frames.length := by
      rw [instFramesWords_length, List.length_reverse]
    obtain ⟨o0, m2⟩ := bytes_u64_push1_step
      (p := stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64))
      (ws := instFramesWords st.frames.reverse) (tail := tl')
      st.cur (by omega) (by rw [hwsLen]; omega)
      (by fperm hm1 : (bytes stk' _ ⋆ (W.Inv st.stW _ ⋆ F)) m1)
      (by rw [hwsLen, hflen]; exact bv64_word3_off0 stk' st.top)
    refine ⟨o0, ?_⟩
    let stVal : Nat := match st.topL with | .succ _ => 0 | _ => 1
    let frNew : LkInstFrame := ⟨st.topL, st.cur, stVal, 0#64⟩
    refine wp_fwd_join fun Js4 hJs4 => ?_
    have hpush2 : Js4 (BitVec.ofNat 64 stVal, ()) (storeMem m1 i64
        (stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64)) st.cur) := by
      refine hJs4 _ _ ?_; fsimp [wpu]
      obtain ⟨o1, m3⟩ := bytes_u64_push1_step
        (p := stk' + (st.top * (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64))
        (ws := instFramesWords st.frames.reverse ++ [st.cur]) (tail := tl'.drop 8)
        (BitVec.ofNat 64 stVal) (by simp only [List.length_drop]; omega)
        (by simp only [List.length_append, List.length_singleton, List.length_drop, hwsLen]; omega)
        m2 (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
               exact bv64_word3_off stk' st.top 1)
      obtain ⟨o2, m4⟩ := bytes_u64_push1_step
        (p := stk' + (st.top * (3 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64))
        (ws := (instFramesWords st.frames.reverse ++ [st.cur]) ++ [BitVec.ofNat 64 stVal])
        (tail := (tl'.drop 8).drop 8) 0#64 (by simp only [List.length_drop]; omega)
        (by simp only [List.length_append, List.length_singleton, List.length_drop, hwsLen]; omega)
        m3 (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
               exact bv64_word3_off stk' st.top 2)
      rw [show ((instFramesWords st.frames.reverse ++ [st.cur]) ++ [BitVec.ofNat 64 stVal]) ++
            [0#64] = instFramesWords (frNew :: st.frames).reverse from by
          rw [instFramesWords_rev_cons]; simp [frNew, LkInstFrame.words, List.append_assoc],
        List.drop_drop, List.drop_drop] at m4
      refine ⟨o1, o2, ?_⟩
      have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      let m4_val := storeMem
        (storeMem (storeMem m1 i64 (stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64)) st.cur)
          i64 (stk' + (st.top * (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64))
          (BitVec.ofNat 64 stVal))
        i64 (stk' + (st.top * (3 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64)) 0#64
      have hm4_w : (W.Inv st.stW (AllocMap.insert ext0 stk' stkCap') ⋆
          (bytes stk' (bytes64 (instFramesWords (frNew :: st.frames).reverse) ++ tl'.drop 24) ⋆ F))
          m4_val := by fperm m4
      have hfin : ∀ (ch : LkLevel) (chp : BitVec 64), W.RealL st.stW ch chp →
          frNew.Wf W lps lvs st.stW → frNew.expectChild = ch →
          lkLevelFrameWork st.topL stVal + lkLevelDfsWork ch < lkLevelDfsWork st.topL →
          Jd (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ()) m4_val := by
        intro ch chp hchR hfrWf hexp hwk
        let stN : LkInstLoopSt σ := ⟨cap', stk', st.top + 1#64, chp, 0#32, st.res, 0#32,
          st.stW, stkCap', frNew :: st.frames, tl'.drop 24, ch⟩
        rw [hhr0]; refine hJd stN m4_val ?_ ?_ (by dsimp only [stN]; fperm m4)
        · simp only [stN, LkInstLoopSt.meas, List.map_cons, lkLevelStackWork, frNew]
          rw [hoom0, hhr0]; simp only [↓reduceIte]; omega
        · exact ⟨hstep0, hstk0', hstkNone', by simp [stN, htop1, hflen],
            by dsimp only [stN]; rw [htop1]; omega, hcapPos', hcapLe', hstkCapLe', hstkCapLt',
            hstkFit', by simp only [stN, List.length_cons, List.length_drop]; omega, Or.inl rfl,
            fun _ => ⟨Or.inl rfl, ⟨hfrWf, hexp, hfrs⟩, fun _ => hchR, (fun h => by cases h)⟩,
            fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h
              · exact W.valid_zero _
              · exact hfv f h⟩
      cases he : st.topL with
      | succ a =>
        rw [he] at hcurReal
        exact wpCall env.hGet <| ops.level_succ_arg_ok hcurReal hm4_w fun chp hchR =>
          hfin a chp hchR ⟨by dsimp [frNew]; rwa [he], hp, htopD,
              by dsimp [frNew, stVal]; rw [he]⟩
            (by simp [frNew, LkInstFrame.expectChild, he])
            (by dsimp [stVal]; rw [he]; simp [lkLevelFrameWork, lkLevelDfsWork])
      | max a b =>
        rw [he] at hcurReal
        exact wpCall env.hGet <| ops.level_max_lhs_ok hcurReal hm4_w fun chp hchR =>
          hfin a chp hchR ⟨by dsimp [frNew]; rwa [he], hp, htopD,
              by dsimp [frNew, stVal]; rw [he]; exact Or.inl rfl⟩
            (by simp [frNew, LkInstFrame.expectChild, stVal, he])
            (by dsimp [stVal]; rw [he]; simp [lkLevelFrameWork, lkLevelDfsWork]; omega)
      | imax a b =>
        rw [he] at hcurReal
        exact wpCall env.hGet <| ops.level_imax_lhs_ok hcurReal hm4_w fun chp hchR =>
          hfin a chp hchR ⟨by dsimp [frNew]; rwa [he], hp, htopD,
              by dsimp [frNew, stVal]; rw [he]; exact Or.inl rfl⟩
            (by simp [frNew, LkInstFrame.expectChild, stVal, he])
            (by dsimp [stVal]; rw [he]; simp [lkLevelFrameWork, lkLevelDfsWork]; omega)
      | _ => rw [he] at hcomp; exact False.elim hcomp
    cases he : st.topL with
    | succ a =>
      have hsv : stVal = 0 := by dsimp [stVal]; rw [he]
      dsimp only [lkLevelTag]; fsimp [wpu]; exact jnz_p rfl (by simpa [hsv] using hpush2)
    | max a b | imax a b =>
      have hsv : stVal = 1 := by dsimp [stVal]; rw [he]
      dsimp only [lkLevelTag]; fsimp [wpu]; exact jnz_np (by decide) (by simpa [hsv] using hpush2)
    | _ => rw [he] at hcomp; exact False.elim hcomp
  · intro Jr hJr; fsimp [wpu]; by_cases hfull : st.top = st.cap
    · refine jnz_p hfull ?_
      obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stk3_realloc_arith hcapPos hcapLe
      have hoomStep : ∀ m1, (W.Inv st.stW (AllocMap.insert ext0 st.stk st.stkCap) ⋆
          bytes st.stk (bytes64 (instFramesWords st.frames.reverse) ++ st.tail) ⋆ F) m1 →
          L { st with oom := 1#32 }.proj m1 := fun m1 hm1 =>
        hL { st with oom := 1#32 } m1
          (by dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr0]; simp)
          (lkInstLoopInv_set_oom hinvFull (W.step_refl _)) hm1
      refine jnz_f huleF ?_
      by_cases hbig : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : BitVec 64)) = true
      · exact jnz_t hbig (hoomStep m hm)
      · have hsm := Bool.eq_false_iff.mpr hbig
        have hncapLe : (st.cap <<< (1 : BitVec 64)).toNat ≤ 0x01000000 := by
          unfold BitVec.ult at hsm; simp at hsm; omega
        refine jnz_f hsm ?_
        have hbsLen : (bytes64 (instFramesWords st.frames.reverse) ++ st.tail).length =
            st.stkCap := by
          rw [List.length_append, bytes64_length, instFramesWords_length, List.length_reverse]
          omega
        refine wpCall env.hRealloc <| W.realloc_ok (by simp [AllocMap.insert]) hbsLen hnszNe hm
          fun np m1 hresR => ?_
        rcases hresR with ⟨rfl, hm1⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, hnpFit,
          hnpNone, hbs'Len, hpre', hm1⟩
        · fsimp [wpu]; exact jnz_p rfl (hoomStep m1 hm1)
        · fsimp [wpu]; refine jnz_np hnp0 ?_
          dsimp only [Arg.val] at hnpNone hm1
          rw [allocMap_erase_insert_self hstkNone] at hnpNone hm1
          have hwsLen : (instFramesWords st.frames.reverse).length = 3 * st.frames.length := by
            rw [instFramesWords_length, List.length_reverse]
          rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
            rw [hwsLen]; change _ ≤ ((st.cap <<< (1 : BitVec 64)) * (24 : BitVec 64)).toNat
            rw [hnsz]; omega)] at hm1
          have hnewLe' : 24 * (2 * st.cap.toNat) ≤ newCap := by
            change ((st.cap <<< (1 : BitVec 64)) * (24 : BitVec 64)).toNat ≤ newCap at hnewLe
            rwa [hnsz] at hnewLe
          rw [hoom0]
          exact hJr (st.cap <<< (1 : BitVec 64), np, newCap,
              bs'.drop (8 * (instFramesWords st.frames.reverse).length)) m1
            ⟨hnp0, hnpNone, by rw [hncap]; omega, by rw [hncap]; omega, hncapLe,
              by rw [hncap]; exact hnewLe', hnewLt, hnpFit,
              by rw [List.length_drop, hbs'Len, hwsLen]; omega, hm1⟩
    · refine jnz_np hfull ?_; rw [hoom0]
      exact hJr (st.cap, st.stk, st.stkCap, st.tail) m
        ⟨hstk0, hstkNone,
          by have : st.top.toNat ≠ st.cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega,
          hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm⟩

private theorem lk_inst_descent_wp (env : LkInstEnv Γ) (ops : LkLevelWorldOps W)
    {B L Jc : Cont InstLoopTs} {st : LkInstLoopSt σ} {m : Mem 64}
    (hd0 : u0.structDepth < 2 ^ 63) (hps : lps ≠ []) (hvs : lvs ≠ [])
    (hpsR : W.RealNList s0 lps psp) (hvsR : W.RealLList s0 lvs vsp)
    (hinv : LkInstLoopInv W s0 ext0 u0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (hm : LkInstLoopMem W ext0 F st m)
    (hL : InstContOk W s0 ext0 u0 lps lvs F st L)
    (hJc : InstContOk W s0 ext0 u0 lps lvs F st Jc) :
    wp Γ Q X (instDescentExpr rt pool u0p psp vsp sraw B L Jc st.proj) m := by
  have hinvFull := hinv
  rcases hinv with ⟨hstep0, _, _, _, _, _, _, _, _, _, _, _, hok, _⟩
  obtain ⟨_, _, hhr0Ok, _⟩ := hok hoom0; have hcurReal := hhr0Ok hhr0
  unfold LkInstLoopMem at hm; unfold InstContOk LkInstLoopMem at hL hJc
  have hm_w : (W.Inv st.stW (AllocMap.insert ext0 st.stk st.stkCap) ⋆
      (bytes st.stk (bytes64 (instFramesWords st.frames.reverse) ++ st.tail) ⋆ F)) m := by
    fperm hm
  dsimp only [instDescentExpr, instIterExpr, instLoopRoot, kF, kLet, kCall, kJnzT, kJnzE,
    kGrpB0, kGrpE, kL0, lk_level_instantiate_body, Blocks.get, LkInstLoopSt.proj]
  refine wp_fwd_join fun Jd hJd => ?_
  have hJd' : InstContOk W s0 ext0 u0 lps lvs F st Jd :=
    fun st' m' hmt hi' hm' => hJd _ m' (hJc st' m' hmt hi' hm')
  refine wpCall env.hHasP <| ops.level_has_param_ok hcurReal hm_w ?_
  cases hhp : st.topL.structHasParam with
  | false =>
    fsimp [wpu]; refine jnz_p rfl ?_
    refine wpCall env.hInc <| W.inc_ok (W.valid_of_realL hcurReal) hm_w fun sw' m1 hst1 hm1 =>
      hJd' { st with hasRes := 1#32, res := st.cur, stW := sw' } m1
        (by dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr0]
            have := lkLevelDfsWork_ge2 st.topL; simp; omega)
        (lkInstLoopInv_set_res hinvFull hoom0 hst1
          (by rw [lkLevel_substParams_eq_self _ _ _ (Or.inl hhp)]
              exact W.realL_mono hst1 hcurReal))
        (by unfold LkInstLoopMem; dsimp only; fperm hm1)
  | true =>
    fsimp [wpu]; refine jnz_np (by decide) ?_
    refine wpCall env.hTag <| ops.level_tag_ok hcurReal hm_w (wp_fwd_join fun Jd2 hJd2 => ?_)
    have hJd2' : InstContOk W s0 ext0 u0 lps lvs F st Jd2 :=
      fun st' m' hmt hi' hm' => hJd2 _ m' (hJd' st' m' hmt hi' hm')
    have htagCases :
        (∃ nm, st.topL = .param nm ∧ lkLevelTag st.topL = 4#32) ∨
        (lkLevelTag st.topL ≠ 4#32 ∧
          match st.topL with | .succ _ | .max _ _ | .imax _ _ => True | _ => False) := by
      cases he : st.topL with
      | zero | mvar _ => rw [he] at hhp; simp [LkLevel.structHasParam] at hhp
      | param nm => exact Or.inl ⟨nm, rfl, rfl⟩
      | succ _ | max _ _ | imax _ _ => exact Or.inr ⟨by dsimp [lkLevelTag]; decide, trivial⟩
    apply FC.Head.head_wp_cmp_eq rfl rfl
    rcases htagCases with ⟨nm, he, htag4⟩ | ⟨htagNe, hcomp⟩
    · refine jnz_t (beq_iff_eq.mpr htag4) ?_
      rw [he] at hcurReal
      refine wpCall env.hGet <| ops.level_param_name_ok hcurReal hm_w fun nmp hnmp =>
        wpCall env.hLkP <| ops.level_lookup_param_ok (W.realNList_mono hstep0 hpsR)
          (W.realLList_mono hstep0 hvsR) hnmp hm_w fun found => ?_
      have hsubEq := (lkLevel_substParams_ctors hps hvs).1 nm
      cases hlk : lkLookupParam lps lvs nm with
      | none =>
        intro hf0; subst hf0
        refine wp_fwd_join fun Jp hJp => ?_; fsimp [wpu]; refine jnz_ne_f rfl ?_
        exact wpCall env.hInc <| W.inc_ok (W.valid_of_realL hcurReal) hm_w fun sw' m1 hst1 hm1 =>
          hJp _ m1 (hJd2' { st with hasRes := 1#32, res := st.cur, stW := sw' } m1
            (by dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr0]
                have := lkLevelDfsWork_ge2 st.topL; simp; omega)
            (lkInstLoopInv_set_res hinvFull hoom0 hst1
              (by rw [he, hsubEq, hlk]; exact W.realL_mono hst1 hcurReal))
            (by unfold LkInstLoopMem; dsimp only; fperm hm1))
      | some v =>
        intro hfNe hvR
        refine wp_fwd_join fun Jp hJp => ?_; fsimp [wpu]; refine jnz_ne_t hfNe ?_
        exact wpCall env.hInc <| W.inc_ok (W.valid_of_realL hvR) hm_w fun sw' m1 hst1 hm1 =>
          hJp _ m1 (hJd2' { st with hasRes := 1#32, res := found, stW := sw' } m1
            (by dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr0]
                have := lkLevelDfsWork_ge2 st.topL; simp; omega)
            (lkInstLoopInv_set_res hinvFull hoom0 hst1
              (by rw [he, hsubEq, hlk]; exact W.realL_mono hst1 hvR))
            (by unfold LkInstLoopMem; dsimp only; fperm hm1))
    · refine jnz_f (beq_false_of_ne htagNe) ?_
      exact lk_inst_push_wp (u0p := u0p) (psp := psp) (vsp := vsp) (sraw := sraw)
        (B := B) (L := L) (Jc := Jc) (Jd := Jd2) env ops hd0 hinvFull hoom0 hhr0
        hhp hcomp hm hL hJd2'

/-! ### 4.3 Ascent: Binary (`max`/`imax`) Sharing Check & Full Ascent -/

private theorem lk_inst_bin_share_wp (env : LkInstEnv Γ) (ops : LkLevelWorldOps W)
    {s1 : σ} {ext1 : AllocMap} {u1 u2 lout : LkLevel} {origp lhs rhs out : BitVec 64}
    {isMax : Bool} {F1 : Mem 64 → Prop} {m1 : Mem 64} {J4 : Cont [i64]}
    (hdet : ∀ s' p a b, W.RealL s' a p → W.RealL s' b p → a = b)
    (horig : W.RealL s1 (if isMax then .max u1 u2 else .imax u1 u2) origp)
    (hlhs : W.RealL s1 (u1.substParams lps lvs) lhs)
    (hrhs : W.RealL s1 (u2.substParams lps lvs) rhs)
    (hloutEq : lout = if isMax then LkLevel.mkMax (u1.substParams lps lvs) (u2.substParams lps lvs)
      else LkLevel.mkIMax (u1.substParams lps lvs) (u2.substParams lps lvs))
    (hout : out = 0#64 ∨ (out ≠ 0#64 ∧ W.RealL s1 lout out))
    (hm1 : (W.Inv s1 ext1 ⋆ F1) m1)
    (hJ4 : ∀ out' s' m', W.Step s1 s' → (W.Inv s' ext1 ⋆ F1) m' →
      (out' = 0#64 ∨ (out' ≠ 0#64 ∧ W.RealL s' lout out')) → J4 (out', ()) m') :
    let t : BitVec 32 := if isMax then 2#32 else 3#32
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .cmp .ne i64 .bool (by decide),
               args := (.var out, .imm 0, ()) } fun p1 =>
        .jnz (.var p1.fst)
          (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var origp, .imm 0, ()) fun p2 =>
            .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                    args := (.var lhs, .var p2.fst, ()) } fun p3 =>
              .jnz (.var p3.fst)
                (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var origp, .imm 1, ())
                  fun p4 =>
                  .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                          args := (.var rhs, .var p4.fst, ()) } fun p5 =>
                    .jnz (.var p5.fst)
                      (.let_ { sig := [i64, i64], code := .and i64,
                               args := (.var out, .imm 1, ()) } fun p6 =>
                        .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
                                args := (.var p6.fst, .imm 0, ()) } fun p7 =>
                          .jnz (.var p7.fst)
                            (.call "lk_obj_tag" (as := [i64]) (bs := [i32]) (.var out, ())
                              fun p8 =>
                              .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                                      args := (.var p8.fst, .var t, ()) } fun p9 =>
                                .jnz (.var p9.fst)
                                  (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64])
                                    (.var out, .imm 0, ()) fun p10 =>
                                    .let_ { sig := [i64, i64],
                                            code := .cmp .eq i64 .bool (by decide),
                                            args := (.var p10.fst, .var lhs, ()) } fun p11 =>
                                      .jnz (.var p11.fst)
                                        (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64])
                                          (.var out, .imm 1, ()) fun p12 =>
                                          .let_ { sig := [i64, i64],
                                                  code := .cmp .eq i64 .bool (by decide),
                                                  args := (.var p12.fst, .var rhs, ()) } fun p13 =>
                                            .jnz (.var p13.fst)
                                              (.call "lk_dec" (as := [i64, i64]) (bs := [i32])
                                                (.var rt, .var out, ()) fun _ =>
                                                .call "lk_inc" (as := [i64]) (bs := [])
                                                  (.var origp, ()) fun _ =>
                                                  .jump J4 (.var origp, ()))
                                              (.jump J4 (.var out, ())))
                                        (.jump J4 (.var out, ())))
                                  (.jump J4 (.var out, ())))
                            (.jump J4 (.var out, ())))
                      (.jump J4 (.var out, ())))
                (.jump J4 (.var out, ())))
          (.jump J4 (.var out, ()))) m1 := by
  have hkeep : J4 (out, ()) m1 := hJ4 out s1 m1 (W.step_refl _) hm1 hout
  fsimp [wpu]; rcases hout with rfl | ⟨houtNe, houtR⟩
  · exact jnz_ne_f rfl hkeep
  · refine jnz_ne_t houtNe ?_
    have getOrig0 : ∀ Q' : Post [i64], (∀ p, W.RealL s1 u1 p → Q' (p, ()) m1) →
        lkCtorGetSpec (origp, 0#32, ()) m1 Q' X := fun Q' hk => by
      cases isMax
      · exact ops.level_imax_lhs_ok horig hm1 hk
      · exact ops.level_max_lhs_ok horig hm1 hk
    have getOrig1 : ∀ Q' : Post [i64], (∀ p, W.RealL s1 u2 p → Q' (p, ()) m1) →
        lkCtorGetSpec (origp, 1#32, ()) m1 Q' X := fun Q' hk => by
      cases isMax
      · exact ops.level_imax_rhs_ok horig hm1 hk
      · exact ops.level_max_rhs_ok horig hm1 hk
    refine wpCall env.hGet <| getOrig0 _ fun u1p hu1p => ?_; fsimp [wpu]
    by_cases hlEq : lhs = u1p
    · refine jnz_p hlEq ?_; subst u1p
      refine wpCall env.hGet <| getOrig1 _ fun u2p hu2p => ?_; fsimp [wpu]
      by_cases hrEq : rhs = u2p
      · refine jnz_p hrEq ?_; subst u2p
        by_cases hns : (out &&& 1#64) = 0#64
        · refine jnz_p hns ?_
          refine wpCall env.hTag <| ops.level_tag_ok houtR hm1 ?_; fsimp [wpu]
          by_cases htEq : lkLevelTag lout = if isMax then 2#32 else 3#32
          · refine jnz_p htEq ?_
            cases hlout : lout with
            | max a b =>
              cases isMax
              · rw [hlout] at htEq; dsimp [lkLevelTag] at htEq; exact absurd htEq (by decide)
              · rw [hlout] at houtR
                refine wpCall env.hGet <| ops.level_max_lhs_ok houtR hm1 fun ap hap => ?_
                fsimp [wpu]; by_cases haEq : ap = lhs
                · refine jnz_p haEq ?_; subst ap
                  refine wpCall env.hGet <| ops.level_max_rhs_ok houtR hm1 fun bp hbp => ?_
                  fsimp [wpu]; by_cases hbEq : bp = rhs
                  · refine jnz_p hbEq ?_; subst bp
                    have ha : a = u1 := hdet s1 _ a u1 hap hu1p
                    have hb : b = u2 := hdet s1 _ b u2 hbp hu2p
                    subst ha; subst hb
                    exact wpCall env.hDec <| W.dec_ok (W.valid_of_realL houtR) hm1
                      fun _ s2 m2 hst2 hm2 => wpCall env.hInc <| W.inc_ok
                        (W.valid_mono hst2 (W.valid_of_realL horig)) hm2 fun s3 m3 hst3 hm3 =>
                        hJ4 origp s3 m3 (W.step_trans hst2 hst3) hm3
                          (if h0 : origp = 0#64 then Or.inl h0 else Or.inr ⟨h0,
                            by rw [hlout]; exact W.realL_mono (W.step_trans hst2 hst3) horig⟩)
                  · exact jnz_np hbEq hkeep
                · exact jnz_np haEq hkeep
            | imax a b =>
              cases isMax
              · rw [hlout] at houtR
                refine wpCall env.hGet <| ops.level_imax_lhs_ok houtR hm1 fun ap hap => ?_
                fsimp [wpu]; by_cases haEq : ap = lhs
                · refine jnz_p haEq ?_; subst ap
                  refine wpCall env.hGet <| ops.level_imax_rhs_ok houtR hm1 fun bp hbp => ?_
                  fsimp [wpu]; by_cases hbEq : bp = rhs
                  · refine jnz_p hbEq ?_; subst bp
                    have ha : a = u1 := hdet s1 _ a u1 hap hu1p
                    have hb : b = u2 := hdet s1 _ b u2 hbp hu2p
                    subst ha; subst hb
                    exact wpCall env.hDec <| W.dec_ok (W.valid_of_realL houtR) hm1
                      fun _ s2 m2 hst2 hm2 => wpCall env.hInc <| W.inc_ok
                        (W.valid_mono hst2 (W.valid_of_realL horig)) hm2 fun s3 m3 hst3 hm3 =>
                        hJ4 origp s3 m3 (W.step_trans hst2 hst3) hm3
                          (if h0 : origp = 0#64 then Or.inl h0 else Or.inr ⟨h0,
                            by rw [hlout]; exact W.realL_mono (W.step_trans hst2 hst3) horig⟩)
                  · exact jnz_np hbEq hkeep
                · exact jnz_np haEq hkeep
              · rw [hlout] at htEq; dsimp [lkLevelTag] at htEq; exact absurd htEq (by decide)
            | _ =>
              rw [hlout] at htEq; cases isMax <;> dsimp [lkLevelTag] at htEq <;>
                exact absurd htEq (by decide)
          · exact jnz_np htEq hkeep
        · exact jnz_np hns hkeep
      · exact jnz_np hrEq hkeep
    · exact jnz_np hlEq hkeep

private theorem lk_inst_ascent_bin_wp (env : LkInstEnv Γ) (ops : LkLevelWorldOps W)
    {B L Jc : Cont InstLoopTs} {Ja : Cont InstAscTs} {st : LkInstLoopSt σ}
    {fr : LkInstFrame} {rest : List LkInstFrame} {m : Mem 64}
    (hdet : ∀ s' p a b, W.RealL s' a p → W.RealL s' b p → a = b)
    (hvOff : ∀ v ∈ lvs, v.getOffset < 2 ^ 63) (hps : lps ≠ []) (hvs : lvs ≠ [])
    (hinv : LkInstLoopInv W s0 ext0 u0 lps lvs st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hst2 : fr.st = 2) (hm : LkInstLoopMem W ext0 F st m)
    (hJa : InstAscContOk W s0 ext0 u0 lps lvs F st Ja) :
    wp Γ Q X (instAscentBinExpr rt pool u0p psp vsp sraw B L Jc Ja
      fr.origp (BitVec.ofNat 64 fr.st) st.proj) m := by
  have hinvFull := hinv
  rcases hinv with ⟨hstep0, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, _, hok, _⟩
  obtain ⟨_, hfrs, _, hhr1Ok⟩ := hok hoom0
  have hresR := hhr1Ok hhr1; rw [hfrEq] at hfrs hflen htotLen
  rcases hfrs with ⟨⟨horigR, horigHp, horigD, hstWf⟩, hexp, _⟩
  simp only [List.length_cons] at hflen htotLen
  obtain ⟨htpSub, _⟩ := lkInst_pop_arith (fr := fr) hflen htotLen
  have hfitL : 24 * (rest.length + 1) + st.tail.length < 2 ^ 64 := by omega
  have haddr2 := bv64_word3_off st.stk (st.top - 1#64) 2; rw [htpSub] at haddr2
  unfold LkInstLoopMem at hm; rw [hfrEq] at hm
  unfold InstAscContOk LkInstLoopMem at hJa
  dsimp only [instAscentBinExpr, instAscentExpr, instIterExpr, instLoopRoot, kF, kLet, kCall,
    kJnzT, kJnzE, kGrpB0, kGrpE, kLoad, kL0, lk_level_instantiate_body, Blocks.get,
    LkInstLoopSt.proj]
  fsimp [wpu]
  refine stk3_load_word 2 fr.lhs (by decide) rfl hfitL
    (by fperm hm : (bytes st.stk _ ⋆ (W.Inv st.stW _ ⋆ F)) m) haddr2 ?_
  have hm_w : (W.Inv st.stW (AllocMap.insert ext0 st.stk st.stkCap) ⋆
      (bytes st.stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F)) m := by
    fperm hm
  refine wpCall env.hTag <| ops.level_tag_ok horigR hm_w ?_
  have hbin : ∃ (isMax : Bool) (u1 u2 : LkLevel),
      fr.orig = (if isMax then .max u1 u2 else .imax u1 u2) ∧
      u1.structDepth < 2 ^ 63 ∧ u2.structDepth < 2 ^ 63 ∧
      W.RealL st.stW (u1.substParams lps lvs) fr.lhs ∧ st.topL = u2 := by
    dsimp only [LkInstFrame.StWf, LkInstFrame.expectChild] at hstWf hexp
    cases ho : fr.orig with
    | max a b =>
      rw [ho] at horigD hstWf hexp; dsimp only at hstWf hexp
      rcases hstWf with h1 | ⟨_, hl⟩; · omega
      simp only [hst2] at hexp
      simp only [LkLevel.structDepth, Nat.max] at horigD
      exact ⟨true, a, b, rfl, by omega, by omega, hl, hexp.symm⟩
    | imax a b =>
      rw [ho] at horigD hstWf hexp; dsimp only at hstWf hexp
      rcases hstWf with h1 | ⟨_, hl⟩; · omega
      simp only [hst2] at hexp
      simp only [LkLevel.structDepth, Nat.max] at horigD
      exact ⟨false, a, b, rfl, by omega, by omega, hl, hexp.symm⟩
    | succ _ => rw [ho] at hstWf; dsimp only at hstWf; omega
    | _ => rw [ho] at hstWf; exact False.elim hstWf
  rcases hbin with ⟨isMax, u1, u2, hfrOrigEq, hu1D, hu2D, hlhsR, htopLEq⟩
  rw [htopLEq] at hresR
  have hloutEq : fr.orig.substParams lps lvs =
      if isMax then LkLevel.mkMax (u1.substParams lps lvs) (u2.substParams lps lvs)
      else LkLevel.mkIMax (u1.substParams lps lvs) (u2.substParams lps lvs) := by
    cases isMax
    · rw [hfrOrigEq] at horigHp ⊢
      exact (lkLevel_substParams_ctors hps hvs).2.2.2 u1 u2 horigHp
    · rw [hfrOrigEq] at horigHp ⊢
      exact (lkLevel_substParams_ctors hps hvs).2.2.1 u1 u2 horigHp
  let lout := fr.orig.substParams lps lvs
  refine wp_join_state1 (t := i64) (α := BitVec 64 × σ) Prod.fst
    (fun p m1 => W.Step st.stW p.2 ∧
      (W.Inv p.2 (AllocMap.insert ext0 st.stk st.stkCap) ⋆
        (bytes st.stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F)) m1 ∧
      (p.1 = 0#64 ∨ (p.1 ≠ 0#64 ∧ W.RealL p.2 lout p.1))) ?_ ?_
  · rintro _J3 ⟨out, s1⟩ m1 ⟨hst1, hm1, hout⟩
    refine wp_join_state1 (t := i64) (α := BitVec 64 × σ) Prod.fst
      (fun p m2 => W.Step st.stW p.2 ∧
        (W.Inv p.2 (AllocMap.insert ext0 st.stk st.stkCap) ⋆
          (bytes st.stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F)) m2 ∧
        (p.1 = 0#64 ∨ (p.1 ≠ 0#64 ∧ W.RealL p.2 lout p.1))) ?_ ?_
    · rintro _J4 ⟨out', s2⟩ m2 ⟨hst2', hm2, hout'⟩
      refine wpCall env.hDec <| W.dec_ok (W.valid_mono hst2' (W.valid_of_realL hlhsR)) hm2
        fun _ s3 m3 hst3 hm3 => wpCall env.hDec <| W.dec_ok
          (W.valid_mono (W.step_trans hst2' hst3) (W.valid_of_realL hresR)) hm3
          fun _ s4 m4 hst4 hm4 => wp_fwd_join fun J5 hJ5 => ?_
      have hstAll := W.step_trans hst2' (W.step_trans hst3 hst4)
      have hm4p : (W.Inv s4 (AllocMap.insert ext0 st.stk st.stkCap) ⋆
          bytes st.stk (bytes64 (instFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          F) m4 := by rw [← bytes64_inst_pop]; fperm hm4
      fsimp [wpu]; by_cases ho0 : out' = 0#64
      · refine jnz_p ho0 (hJ5 _ m4 (hJa { st with
          top := st.top - 1#64, oom := 1#32, stW := s4,
          frames := rest, tail := bytes64 fr.words ++ st.tail } m4 ?_
          (lkInstLoopInv_pop_oom hinvFull hfrEq hstAll) hm4p rfl rfl))
        simp only [LkInstLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWork, hoom0, hhr1]
        simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]; omega
      · refine jnz_np ho0 (hJ5 _ m4 (by
          rw [hhr1]
          exact hJa { st with
            top := st.top - 1#64, hasRes := 1#32, res := out', stW := s4,
            frames := rest, tail := bytes64 fr.words ++ st.tail, topL := fr.orig } m4
            (by simp only [LkInstLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWork, hoom0, hhr1,
                  hst2, lkLevelFrameWork]; cases fr.orig <;> simp <;> omega)
            (lkInstLoopInv_pop_ok hinvFull hfrEq hoom0 hstAll
              (by rcases hout' with h0 | ⟨_, hr⟩; exact absurd h0 ho0
                  exact W.realL_mono (W.step_trans hst3 hst4) hr))
            hm4p rfl rfl))
    · intro J4 hJ4
      have htEq : lkLevelTag fr.orig = if isMax then 2#32 else 3#32 := by
        rw [hfrOrigEq]; cases isMax <;> rfl
      rw [htEq]
      exact lk_inst_bin_share_wp (isMax := isMax) env ops hdet
        (W.realL_mono hst1 (hfrOrigEq ▸ horigR)) (W.realL_mono hst1 hlhsR)
        (W.realL_mono hst1 hresR) hloutEq hout hm1
        fun out' s2 m2 hst12 hm2 hout' => hJ4 (out', s2) m2 ⟨W.step_trans hst1 hst12, hm2, hout'⟩
  · intro J3 hJ3
    have ho1 := lkLevel_substParams_getOffset_lt u1 lps lvs hu1D hvOff
    have ho2 := lkLevel_substParams_getOffset_lt u2 lps lvs hu2D hvOff
    cases isMax
    · rw [hfrOrigEq]; dsimp [lkLevelTag]; fsimp [wpu]; refine jnz_np (by decide) ?_
      exact wpCall env.hMkIMax ⟨σ, W, ops, st.stW, AllocMap.insert ext0 st.stk st.stkCap,
        u1.substParams lps lvs, u2.substParams lps lvs, _, ho1, ho2, hm_w, hlhsR, hresR,
        fun r s1 m1 hst1 hm1 hr => hJ3 (r, s1) m1 ⟨hst1, hm1, by simpa [lout, hloutEq] using hr⟩⟩
    · rw [hfrOrigEq]; dsimp [lkLevelTag]; fsimp [wpu]
      exact wpCall env.hMkMax ⟨σ, W, ops, st.stW, AllocMap.insert ext0 st.stk st.stkCap,
        u1.substParams lps lvs, u2.substParams lps lvs, _, ho1, ho2, hm_w, hlhsR, hresR,
        fun r s1 m1 hst1 hm1 hr => hJ3 (r, s1) m1 ⟨hst1, hm1, by simpa [lout, hloutEq] using hr⟩⟩

private theorem lk_inst_ascent_wp (env : LkInstEnv Γ) (ops : LkLevelWorldOps W)
    {B L Jc : Cont InstLoopTs} {st : LkInstLoopSt σ} {m : Mem 64}
    (hdet : ∀ s' p a b, W.RealL s' a p → W.RealL s' b p → a = b)
    (hvOff : ∀ v ∈ lvs, v.getOffset < 2 ^ 63) (hps : lps ≠ []) (hvs : lvs ≠ [])
    (hinv : LkInstLoopInv W s0 ext0 u0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hm : LkInstLoopMem W ext0 F st m)
    (hB : ∀ st' m', LkInstBrkInv W s0 ext0 u0 lps lvs st' → LkInstLoopMem W ext0 F st' m' →
      B st'.proj m')
    (hJc : InstContOk W s0 ext0 u0 lps lvs F st Jc) :
    wp Γ Q X (instAscentExpr rt pool u0p psp vsp sraw B L Jc st.proj) m := by
  have hinvFull := hinv
  rcases hinv with ⟨hstep0, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, _, hok, hfv⟩
  obtain ⟨_, hfrs, _, hhr1Ok⟩ := hok hoom0; have hresR := hhr1Ok hhr1
  unfold LkInstLoopMem at hm; unfold InstContOk LkInstLoopMem at hJc
  simp only [instAscentExpr, instIterExpr, instLoopRoot, kF, kLet, kCall, kJnzT, kJnzE,
    kGrpB0, kGrpE, kL0, lk_level_instantiate_body, Blocks.get, LkInstLoopSt.proj, ↓reduceDIte]
  fsimp [wpu]; cases hfrEq : st.frames with
  | nil =>
    have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hfrEq, List.length_nil] at hflen; change st.top.toNat = 0; omega)
    rw [hfrEq] at hfrs; subst hfrs
    exact jnz_p htop0 (hB st m ⟨hinvFull, fun _ => ⟨hfrEq, hresR⟩⟩ hm)
  | cons fr rest =>
    rw [hfrEq] at hfrs hflen htotLen hm hfv
    rcases hfrs with ⟨⟨horigR, horigHp, horigD, hstWf⟩, hexp, hrest⟩
    simp only [List.length_cons] at hflen htotLen
    have htopNe0 : st.top ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; simp at this; omega
    obtain ⟨htpSub, _⟩ := lkInst_pop_arith (fr := fr) hflen htotLen
    have hfitL : 24 * (rest.length + 1) + st.tail.length < 2 ^ 64 := by omega
    have haddr0 := bv64_word3_off0 st.stk (st.top - 1#64); rw [htpSub] at haddr0
    have haddr1 := bv64_word3_off st.stk (st.top - 1#64) 1; rw [htpSub] at haddr1
    have haddr2 := bv64_word3_off st.stk (st.top - 1#64) 2; rw [htpSub] at haddr2
    refine jnz_np htopNe0 ?_
    refine stk3_load_word 0 fr.origp (by decide) rfl hfitL
      (by fperm hm : (bytes st.stk _ ⋆ (W.Inv st.stW _ ⋆ F)) m) haddr0 ?_
    refine stk3_load_word 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL
      (by fperm hm : (bytes st.stk _ ⋆ (W.Inv st.stW _ ⋆ F)) m) haddr1 ?_
    refine wp_fwd_join fun Ja hJa => ?_
    have hJa' : InstAscContOk W s0 ext0 u0 lps lvs F st Ja :=
      fun st' m' hmt hi' hm' hce hse => hJa _ m' (by
        dsimp only [wp, vals, Arg.val]; rw [← hce, ← hse]; exact hJc st' m' hmt hi' hm')
    have hm_w : (W.Inv st.stW (AllocMap.insert ext0 st.stk st.stkCap) ⋆
        (bytes st.stk (bytes64 (instFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F)) m := by
      fperm hm
    have hstCases : fr.st = 0 ∨ fr.st = 1 ∨ fr.st = 2 := by
      dsimp only [LkInstFrame.StWf] at hstWf
      cases ho : fr.orig with
      | succ _ => rw [ho] at hstWf; exact Or.inl hstWf
      | max _ _ | imax _ _ =>
        rw [ho] at hstWf
        rcases hstWf with h1 | ⟨h2, _⟩; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2)
      | zero | param _ | mvar _ => rw [ho] at hstWf; exact False.elim hstWf
    rcases hstCases with hst0 | hst1 | hst2
    · rw [hst0]; fsimp [wpu]; refine jnz_p rfl (wp_fwd_join fun Js0 hJs0 => ?_)
      have hsucc : ∃ a, fr.orig = .succ a ∧ st.topL = a := by
        dsimp only [LkInstFrame.StWf, LkInstFrame.expectChild] at hstWf hexp
        cases ho : fr.orig with
        | succ a => rw [ho] at hexp; exact ⟨a, rfl, hexp.symm⟩
        | max _ _ | imax _ _ => rw [ho] at hstWf; rcases hstWf with h1 | ⟨h2, _⟩ <;> omega
        | zero | param _ | mvar _ => rw [ho] at hstWf; exact False.elim hstWf
      rcases hsucc with ⟨a, hfrOrig, htopL⟩; rw [htopL] at hresR
      have hsubEq : fr.orig.substParams lps lvs = .succ (a.substParams lps lvs) := by
        rw [hfrOrig] at horigHp ⊢; exact (lkLevel_substParams_ctors hps hvs).2.1 a horigHp
      refine wpCall env.hGet <| ops.level_succ_arg_ok (hfrOrig ▸ horigR) hm_w fun ap hap => ?_
      fsimp [wpu]; by_cases hreq : st.res = ap
      · refine jnz_p hreq ?_; subst hreq
        have haEq : a.substParams lps lvs = a := hdet st.stW st.res _ _ hresR hap
        refine wpCall env.hDec <| W.dec_ok (W.valid_of_realL hresR) hm_w fun _ s1 m1 hst1 hm1 =>
          wpCall env.hInc <| W.inc_ok (W.valid_mono hst1 (W.valid_of_realL horigR)) hm1
            fun s2 m2 hst2 hm2 =>
            hJs0 _ m2 (by
              have hm2p : (W.Inv s2 (AllocMap.insert ext0 st.stk st.stkCap) ⋆
                  bytes st.stk (bytes64 (instFramesWords rest.reverse) ++
                    (bytes64 fr.words ++ st.tail)) ⋆ F) m2 := by
                rw [← bytes64_inst_pop]; fperm hm2
              rw [hhr1]
              exact hJa' { st with
                top := st.top - 1#64, hasRes := 1#32, res := fr.origp, stW := s2,
                frames := rest, tail := bytes64 fr.words ++ st.tail, topL := fr.orig } m2
                (by simp only [LkInstLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWork,
                      hoom0, hhr1, hst0, lkLevelFrameWork]; cases fr.orig <;> simp <;> omega)
                (lkInstLoopInv_pop_ok hinvFull hfrEq hoom0 (W.step_trans hst1 hst2)
                  (by rw [hsubEq, haEq, ← hfrOrig]
                      exact W.realL_mono (W.step_trans hst1 hst2) horigR))
                hm2p rfl rfl)
      · refine jnz_np hreq ?_
        refine wpCall env.hMkSucc <| ops.level_mk_succ_ok hresR hm_w fun r s1 m1 hst1 hm1 hr =>
          wp_fwd_join fun Js0b hJs0b => ?_
        have hm1p : (W.Inv s1 (AllocMap.insert ext0 st.stk st.stkCap) ⋆
            bytes st.stk (bytes64 (instFramesWords rest.reverse) ++
              (bytes64 fr.words ++ st.tail)) ⋆ F) m1 := by
          rw [← bytes64_inst_pop]; fperm hm1
        fsimp [wpu]; rcases hr with rfl | ⟨hrNe, hrR⟩
        · refine jnz_p rfl (hJs0b _ m1 (hJs0 _ m1 (by
            rw [hhr1]
            exact hJa' { st with
              top := st.top - 1#64, hasRes := 1#32, res := 0#64, oom := 1#32, stW := s1,
              frames := rest, tail := bytes64 fr.words ++ st.tail } m1
              (by simp only [LkInstLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWork,
                    hoom0, hhr1]; simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
                  omega)
              (by have h := lkInstLoopInv_pop_oom (res' := 0#64) hinvFull hfrEq hst1
                  rwa [hhr1] at h) hm1p rfl rfl)))
        · refine jnz_np hrNe (hJs0b _ m1 (hJs0 _ m1 (by
            rw [hhr1]
            exact hJa' { st with
              top := st.top - 1#64, hasRes := 1#32, res := r, stW := s1,
              frames := rest, tail := bytes64 fr.words ++ st.tail, topL := fr.orig } m1
              (by simp only [LkInstLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWork,
                    hoom0, hhr1, hst0, lkLevelFrameWork]; cases fr.orig <;> simp <;> omega)
              (lkInstLoopInv_pop_ok hinvFull hfrEq hoom0 hst1 (by rw [hsubEq]; exact hrR))
              hm1p rfl rfl)))
    · rw [hst1]; fsimp [wpu]; refine jnz_np (by decide) (wp_fwd_join fun Ja2 hJa2 => ?_)
      fsimp [wpu]; refine jnz_p rfl ?_
      let fr1 : LkInstFrame := { fr with st := 2 }
      let fr2 : LkInstFrame := { fr1 with lhs := st.res }
      obtain ⟨o1, m1⟩ := stk3_store_top (fr := fr) (fr' := fr1) (v := 2#64) 1 (by decide)
        (by simp [fr1, LkInstFrame.words]) hfitL
        (by fperm hm : (bytes st.stk _ ⋆ (W.Inv st.stW _ ⋆ F)) m) haddr1 (fun _ h => h)
      obtain ⟨o2, m2⟩ := stk3_store_top (fr := fr1) (fr' := fr2) (v := st.res) 2 (by decide)
        (by simp [fr1, fr2, LkInstFrame.words]) hfitL m1 haddr2 (fun _ h => h)
      refine ⟨o1, o2, ?_⟩
      let m2_val := storeMem
        (storeMem m i64 (st.stk + ((st.top - 1#64) * 3 + 1#64) * 8) 2#64)
        i64 (st.stk + ((st.top - 1#64) * 3 + 2#64) * 8) st.res
      have hm2_w : (W.Inv st.stW (AllocMap.insert ext0 st.stk st.stkCap) ⋆
          (bytes st.stk (bytes64 (instFramesWords (fr2 :: rest).reverse) ++ st.tail) ⋆ F))
          m2_val := by fperm m2
      have hgo : ∀ (b : LkLevel) (bp : BitVec 64), W.RealL st.stW b bp →
          fr2.Wf W lps lvs st.stW → fr2.expectChild = b →
          lkLevelFrameWork fr.orig 2 + lkLevelDfsWork b < lkLevelFrameWork fr.orig 1 →
          Ja2 (st.top, bp, 0#32, 0#64, st.oom, ()) m2_val := fun b bp hbR hwf2 hexp2 hwk =>
        hJa2 _ m2_val (hJa' { st with
            cur := bp, hasRes := 0#32, res := 0#64, frames := fr2 :: rest, topL := b } m2_val
            (by simp only [LkInstLoopSt.meas, hfrEq, List.map_cons, lkLevelStackWork,
                  hoom0, hhr1, hst1, fr2, fr1]; simp only [↓reduceIte]; omega)
            ⟨hstep0, hstk0, hstkNone, by simpa using hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
              hstkCapLt, hstkFit, by simpa using htotLen, Or.inl hoom0,
              fun _ => ⟨Or.inl rfl, ⟨hwf2, hexp2, hrest⟩, fun _ => hbR, (fun h => by cases h)⟩,
              fun f hf => by
                rcases List.mem_cons.mp hf with rfl | h
                · exact W.valid_of_realL hresR
                · exact hfv f (List.mem_cons_of_mem fr h)⟩
            (by unfold LkInstLoopMem; dsimp only; fperm m2) rfl rfl)
      dsimp only [LkInstFrame.StWf, LkInstFrame.expectChild] at hstWf hexp
      cases ho : fr.orig with
      | max a b =>
        rw [ho] at horigR hexp; simp only [hst1] at hexp; rw [← hexp] at hresR
        exact wpCall env.hGet <| ops.level_max_rhs_ok horigR hm2_w fun bp hbR =>
          hgo b bp hbR ⟨by dsimp [fr2, fr1]; rwa [ho], horigHp, horigD,
            by dsimp [fr2, fr1, LkInstFrame.StWf]; rw [ho]; exact Or.inr ⟨rfl, hresR⟩⟩
            (by simp [fr2, fr1, LkInstFrame.expectChild, ho])
            (by rw [ho]; simp [lkLevelFrameWork])
      | imax a b =>
        rw [ho] at horigR hexp; simp only [hst1] at hexp; rw [← hexp] at hresR
        exact wpCall env.hGet <| ops.level_imax_rhs_ok horigR hm2_w fun bp hbR =>
          hgo b bp hbR ⟨by dsimp [fr2, fr1]; rwa [ho], horigHp, horigD,
            by dsimp [fr2, fr1, LkInstFrame.StWf]; rw [ho]; exact Or.inr ⟨rfl, hresR⟩⟩
            (by simp [fr2, fr1, LkInstFrame.expectChild, ho])
            (by rw [ho]; simp [lkLevelFrameWork])
      | succ _ => rw [ho] at hstWf; dsimp only at hstWf; omega
      | zero | param _ | mvar _ => rw [ho] at hstWf; exact False.elim hstWf
    · rw [hst2]; fsimp [wpu]; refine jnz_np (by decide) (wp_fwd_join fun Ja2 hJa2 => ?_)
      fsimp [wpu]; refine jnz_np (by decide) ?_
      have hJa2' : InstAscContOk W s0 ext0 u0 lps lvs F st Ja2 :=
        fun st' m' hmt hi' hm' hce hse => hJa2 _ m' (hJa' st' m' hmt hi' hm' hce hse)
      exact lk_inst_ascent_bin_wp (u0p := u0p) (psp := psp) (vsp := vsp) (sraw := sraw)
        (B := B) (L := L) (Jc := Jc) (Ja := Ja2) env ops hdet hvOff hps hvs
        hinvFull hfrEq hoom0 hhr1 hst2 (by unfold LkInstLoopMem; rw [hfrEq]; exact hm) hJa2'
end InstLoopHelpers

/-! ## 5. Main WP Theorem: `lk_level_instantiate_wp` -/

public section

theorem lk_level_instantiate_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamSpec)
    (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxSpec) :
    ∀ xs m Q X, lkLevelInstantiateSpec xs m Q X →
      Func.wp Γ lk_level_instantiate.body xs m Q X := by
  dsimp [lk_level_instantiate]
  rintro ⟨rt, pool, u0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, s0, ext0, u0, lps, lvs, F, hdet, hd0, hvOff, hm0, hu0R, hpsR, hvsR, hQ0⟩
  let env : LkInstEnv Γ :=
    ⟨hRealloc, hFree, hTag, hGet, hInc, hDec, hHasP, hLkP, hMkSucc, hMkMax, hMkIMax⟩
  unfold Func.wp lk_level_instantiate_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m' = m0 ∧ (u0.structHasParam = false ∨ lps = [] ∨ lvs = []))
    (fun _ _ _ ⟨hm', hsc⟩ => by
      subst hm'
      exact wpCall hInc <| W.inc_ok (W.valid_of_realL hu0R) hm0 fun s1 m1 hst1 hm1 =>
        hQ0 u0p s1 m1 hst1 hm1 (if h0 : u0p = 0#64 then Or.inl h0 else Or.inr ⟨h0,
          by rw [lkLevel_substParams_eq_self u0 lps lvs hsc]; exact W.realL_mono hst1 hu0R⟩))
    fun Jsc hJsc => ?_
  refine wpCall hHasP <| ops.level_has_param_ok hu0R hm0 ?_
  cases hhp : u0.structHasParam with
  | false => fsimp [wpu]; exact jnz_p rfl (hJsc () m0 ⟨rfl, Or.inl hhp⟩)
  | true =>
    fsimp [wpu]; refine jnz_np (by decide) ?_
    by_cases hpsNil : lps = []
    · have hand := (isTaggedScalar_iff_and1_ne psp).mp ((ops.list_name_nil_iff hpsR).mpr hpsNil)
      exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inr (Or.inl hpsNil)⟩)
    · have handP := (isTaggedScalar_false_iff_and1_eq psp).mp
        (Bool.eq_false_iff.mpr fun h => hpsNil ((ops.list_name_nil_iff hpsR).mp h))
      refine jnz_ne_f handP ?_
      by_cases hvsNil : lvs = []
      · have hand := (isTaggedScalar_iff_and1_ne vsp).mp ((ops.list_level_nil_iff hvsR).mpr hvsNil)
        exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inr (Or.inr hvsNil)⟩)
      · have handV := (isTaggedScalar_false_iff_and1_eq vsp).mp
          (Bool.eq_false_iff.mpr fun h => hvsNil ((ops.list_level_nil_iff hvsR).mp h))
        refine jnz_ne_f handV ?_
        refine wpCall hMalloc <| W.malloc_ok hm0 fun sraw m1 hres => ?_
        rcases hres with ⟨rfl, hm1⟩ | ⟨stkCap, hsraw0, hszLe, hcapLt, hfit, hnone, hm1⟩
        · fsimp [wpu]; exact jnz_p rfl (hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl))
        · have hcapGe : 384 ≤ stkCap := by simpa [Arg.val] using hszLe
          obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
            (region sraw stkCap ⋆ (W.Inv s0 (AllocMap.insert ext0 sraw stkCap) ⋆ F)) m1)
          fsimp [wpu]; refine jnz_np hsraw0 ?_
          refine wp_join_state (ts := InstLoopTs) (α := LkInstLoopSt σ) LkInstLoopSt.proj
            (fun st m' => LkInstBrkInv W s0 ext0 u0 lps lvs st ∧ LkInstLoopMem W ext0 F st m')
            (fun B st m' ⟨hbrk, hm'⟩ => lk_inst_after_loop_wp (u0p := u0p) (psp := psp)
              (vsp := vsp) (sraw := sraw) (B := B) env hQ0 hbrk hm')
            fun B hB => ?_
          refine wp_while_record (ts := InstLoopTs) (α := LkInstLoopSt σ) LkInstLoopSt.proj
            LkInstLoopSt.meas (LkInstLoopInv W s0 ext0 u0 lps lvs) (LkInstLoopMem W ext0 F) emp
            (fun _L hL => hL ⟨16#64, sraw, 0#64, u0p, 0#32, 0#64, 0#32, s0, stkCap, [], bs1, u0⟩
              m1 ⟨W.step_refl s0, hsraw0, hnone, rfl, by dsimp only; decide, by dsimp only; decide,
                by dsimp only; decide, hcapGe, hcapLt, hfit, by simp [hbs1Len], Or.inl rfl,
                fun _ => ⟨Or.inl rfl, rfl, fun _ => hu0R, (fun h => by cases h)⟩,
                fun _ h => by cases h⟩
              (by rw [sep_emp]; unfold LkInstLoopMem
                  dsimp only [List.reverse_nil, instFramesWords, List.flatMap_nil,
                    bytes64, List.nil_append]
                  fperm hm1r))
            fun L st m2 hinv hm2 ih => ?_
          rw [sep_emp] at hm2
          have hL : InstContOk W s0 ext0 u0 lps lvs F st L :=
            fun st' m' hmt hi' hm' => ih st' m' hmt hi' (by rw [sep_emp]; exact hm')
          have hB' : ∀ st' m', LkInstBrkInv W s0 ext0 u0 lps lvs st' →
              LkInstLoopMem W ext0 F st' m' → B st'.proj m' :=
            fun st' m' hb hm' => hB st' m' ⟨hb, hm'⟩
          dsimp only [Blocks.get, LkInstLoopSt.proj]
          apply FC.Head.head_wp_cmp_eq rfl rfl
          rcases hinv.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
          · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_fwd_join fun Jc hJc => ?_)
            have hJc' : InstContOk W s0 ext0 u0 lps lvs F st Jc :=
              fun st' m' hmt hi' hm' => hJc _ m' (hL st' m' hmt hi' hm')
            apply FC.Head.head_wp_cmp_eq rfl rfl
            rcases (hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hoom0).1 with hhr0 | hhr1
            · refine jnz_t (beq_iff_eq.mpr hhr0) ?_
              exact lk_inst_descent_wp (u0p := u0p) (psp := psp) (vsp := vsp) (sraw := sraw)
                (B := B) (L := L) (Jc := Jc) env ops hd0 hpsNil hvsNil hpsR hvsR hinv hoom0 hhr0
                hm2 hL hJc'
            · refine jnz_f (by dsimp only [Arg.val]; rw [hhr1]; decide) ?_
              exact lk_inst_ascent_wp (u0p := u0p) (psp := psp) (vsp := vsp) (sraw := sraw)
                (B := B) (L := L) (Jc := Jc) env ops hdet hvOff hpsNil hvsNil hinv hoom0 hhr1
                hm2 hB' hJc'
          · exact jnz_f (by dsimp only [Arg.val]; rw [hoom1]; decide)
              (hB' st m2 ⟨hinv, fun h => by rw [hoom1] at h; cases h⟩ hm2)

end

/-! ## 6. `lk_level_list_instantiate` Helpers & Main WP Theorem -/

private theorem lk_list_map_subst_eq_self {lus : List LkLevel} {lps : List LkName}
    {lvs : List LkLevel} (h : ∀ u ∈ lus, u.substParams lps lvs = u) :
    lus.map (fun u => u.substParams lps lvs) = lus := by
  induction lus with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons, h u List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem u hx))]

private theorem lk_list_dec_arr_up_wp {Γ : Env} {rt pool raw bound : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap} {ws : List (BitVec 64)}
    {tail : List UInt8} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {after : Expr Val Cont [i64]} (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hval : ∀ x ∈ ws, W.ValidObj s x)
    (hlen : bound.toNat = ws.length) (htot : 8 * ws.length + tail.length = cap)
    (hcapLt : cap < 2 ^ 64)
    (hm : (W.Inv s ext ⋆ bytes raw (bytes64 ws ++ tail) ⋆ F) m)
    (hAfter : ∀ s' m', W.Step s s' →
      (W.Inv s' ext ⋆ bytes raw (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X after m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
      .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
              args := (.var p.fst, .var bound, ()) } fun p1 =>
        .jnz (.var p1.fst)
          (.let_ { sig := [i64, i64], code := .mul i64, args := (.var p.fst, .imm 8, ()) } fun p2 =>
            .let_ { sig := [i64, i64], code := .add i64,
                    args := (.var raw, .var p2.fst, ()) } fun p3 =>
              .load i64 (.var p3.fst) fun ld =>
                .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ld, ()) fun _ =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var p.fst, .imm 1, ()) } fun p4 =>
                    .jump Js.fst (.var p4.fst, ()))
          after) .nil) fun Js => .jump Js.fst (.imm 0, ())) m := by
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × σ) (fun a => (a.1, ()))
    (fun a => bound.toNat - a.1.toNat) (fun a => a.1.toNat ≤ bound.toNat ∧ W.Step s a.2)
    (fun a => W.Inv a.2 ext ⋆ bytes raw (bytes64 ws ++ tail) ⋆ F) emp
    (fun _L hL => hL (0#64, s) m ⟨Nat.zero_le _, W.step_refl s⟩ (by rw [sep_emp]; exact hm))
    fun _L ⟨j, sw⟩ m1 ⟨hjle, hsw⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get]
  by_cases hlt : j.toNat < bound.toNat
  · have hult := bv64_ult_iff.1.mpr hlt
    have hsp := bytes64_split_word (k := j.toNat) (by omega) (by omega)
      (by fperm hm1 : (bytes raw (bytes64 ws ++ tail) ⋆ (W.Inv sw ext ⋆ F)) m1)
    fsimp [wpu]; refine jnz_t hult ?_
    refine load_cell64_step (R := bytes raw (bytes64 (ws.take j.toNat)) ⋆
        bytes (raw + BitVec.ofNat 64 (8 * (j.toNat + 1))) (bytes64 (ws.drop (j.toNat + 1)) ++ tail)
          ⋆ (W.Inv sw ext ⋆ F)) _ (by fperm hsp)
      (by rw [bv64_mul8_eq j (by omega), Nat.mul_comm]) ?_
    exact wpCall hDec <| W.dec_ok (W.valid_mono hsw (hval _ (List.getElem_mem _))) (by fperm hm1 :
        (W.Inv sw ext ⋆ (bytes raw (bytes64 ws ++ tail) ⋆ F)) m1) fun _ sw' m2 hstep hm2 => by
      have hj1 := bv64_add_nat (a := j) (n := 1) (by omega)
      exact ih (j + 1#64, sw') m2 (by dsimp only; rw [hj1]; omega)
        ⟨by dsimp only; rw [hj1]; omega, W.step_trans hsw hstep⟩
        (by rw [sep_emp]; dsimp only; fperm hm2)
  · clear ih; fsimp [wpu]; exact jnz_f (bv64_ult_iff.2.mpr hlt) (hAfter sw m1 hsw hm1)

private theorem lk_list_dec_arr_down_wp {Γ : Env} {rt pool raw bound : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap} {ws : List (BitVec 64)}
    {tail : List UInt8} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hval : ∀ x ∈ ws, W.ValidObj s x)
    (hraw0 : raw ≠ 0#64) (hnone : ext raw = none) (hle : bound.toNat ≤ ws.length)
    (htot : 8 * ws.length + tail.length = cap) (hcapLt : cap < 2 ^ 64)
    (hm : (W.Inv s (AllocMap.insert ext raw cap) ⋆ bytes raw (bytes64 ws ++ tail) ⋆ F) m)
    (hQ : ∀ s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' → Q (0#64, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun Js => .cons (fun p =>
      .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
              args := (.var p.fst, .imm 0, ()) } fun p1 =>
        .jnz (.var p1.fst)
          (.let_ { sig := [i64, i64], code := .sub i64, args := (.var p.fst, .imm 1, ()) } fun p2 =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.var p2.fst, .imm 8, ()) }
              fun p3 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var raw, .var p3.fst, ()) } fun p4 =>
                .load i64 (.var p4.fst) fun ld =>
                  .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ld, ()) fun _ =>
                    .jump Js.fst (.var p2.fst, ()))
          (.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (.var rt, .var raw, ()) fun _ =>
            .ret (.imm 0, ()))) .nil) fun Js => .jump Js.fst (.var bound, ())) m := by
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × σ) (fun a => (a.1, ()))
    (fun a => a.1.toNat) (fun a => a.1.toNat ≤ ws.length ∧ W.Step s a.2)
    (fun a => W.Inv a.2 (AllocMap.insert ext raw cap) ⋆ bytes raw (bytes64 ws ++ tail) ⋆ F) emp
    (fun _L hL => hL (bound, s) m ⟨hle, W.step_refl s⟩ (by rw [sep_emp]; exact hm))
    fun _L ⟨k, sw⟩ m1 ⟨hkle, hsw⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hkle hsw ⊢
  by_cases hk0 : k = 0#64
  · subst hk0; clear ih; fsimp [wpu]
    refine jnz_f (by decide) (wpCall hFree <| lkBaseFreeBytes hraw0 hnone
      (by rw [List.length_append, bytes64_length]; exact htot) hm1 fun m2 hm2 => hQ sw m2 hsw hm2)
  · have hpos : 0 < k.toNat := Nat.pos_of_ne_zero fun h => hk0 (BitVec.eq_of_toNat_eq h)
    have hugt : (0#64 : BitVec 64).ult k = true := by unfold BitVec.ult; simp [hpos]
    have hsub : (k - 1#64).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hsp := bytes64_split_word (k := (k - 1#64).toNat) (by omega) (by omega)
      (by fperm hm1 : (bytes raw (bytes64 ws ++ tail) ⋆ (W.Inv sw _ ⋆ F)) m1)
    fsimp [wpu]; refine jnz_t hugt ?_
    refine load_cell64_step (R := bytes raw (bytes64 (ws.take (k - 1#64).toNat)) ⋆
        bytes (raw + BitVec.ofNat 64 (8 * ((k - 1#64).toNat + 1)))
          (bytes64 (ws.drop ((k - 1#64).toNat + 1)) ++ tail) ⋆ (W.Inv sw _ ⋆ F)) _
      (by fperm hsp)
      (by change raw + (k - 1#64) * 8 = _; rw [bv64_mul8_eq (k - 1#64) (by omega), Nat.mul_comm])
      ?_
    exact wpCall hDec <| W.dec_ok (W.valid_mono hsw (hval _ (List.getElem_mem _))) (by fperm hm1 :
        (W.Inv sw _ ⋆ (bytes raw (bytes64 ws ++ tail) ⋆ F)) m1) fun _ sw' m2 hstep hm2 =>
      ih (k - 1#64, sw') m2 (by dsimp only; omega)
        ⟨by dsimp only; omega, W.step_trans hsw hstep⟩
        (by rw [sep_emp]; dsimp only; fperm hm2)

public section

theorem lk_level_list_instantiate_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsSpec)
    (hInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateSpec) :
    ∀ xs m Q X, lkLevelListInstantiateSpec xs m Q X →
      Func.wp Γ lk_level_list_instantiate.body xs m Q X := by
  dsimp [lk_level_list_instantiate]
  rintro ⟨rt, pool, us0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, s0, ext, lus0, lps, lvs, F, hdet, hd0, hvOff, hm0, hus0R, hpsR, hvsR, hQ0⟩
  unfold Func.wp lk_level_list_instantiate_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m' = m0 ∧ (lus0 = [] ∨ lps = [] ∨ lvs = []))
    (fun _ _ _ ⟨hm', hsc⟩ => by
      subst hm'
      have hmapEq : lus0.map (fun u => u.substParams lps lvs) = lus0 := by
        rcases hsc with rfl | h1 | h1
        · rfl
        · exact lk_list_map_subst_eq_self fun u _ =>
            lkLevel_substParams_eq_self _ _ _ (Or.inr (Or.inl h1))
        · exact lk_list_map_subst_eq_self fun u _ =>
            lkLevel_substParams_eq_self _ _ _ (Or.inr (Or.inr h1))
      exact wpCall hInc <| W.inc_ok (W.valid_of_realLList hus0R) hm0 fun s1 m1 hst1 hm1 =>
        hQ0 us0p s1 m1 hst1 hm1 (if h0 : us0p = 0#64 then Or.inl h0 else Or.inr ⟨h0,
          by rw [hmapEq]; exact W.realLList_mono hst1 hus0R⟩))
    fun Jsc hJsc => ?_
  fsimp [wpu]; by_cases husNil : lus0 = []
  · exact jnz_ne_t ((isTaggedScalar_iff_and1_ne us0p).mp
      ((ops.list_level_nil_iff hus0R).mpr husNil)) (hJsc () m0 ⟨rfl, Or.inl husNil⟩)
  · refine jnz_ne_f ((isTaggedScalar_false_iff_and1_eq us0p).mp
      (Bool.eq_false_iff.mpr fun h => husNil ((ops.list_level_nil_iff hus0R).mp h))) ?_
    by_cases hpsNil : lps = []
    · exact jnz_ne_t ((isTaggedScalar_iff_and1_ne psp).mp
        ((ops.list_name_nil_iff hpsR).mpr hpsNil)) (hJsc () m0 ⟨rfl, Or.inr (Or.inl hpsNil)⟩)
    · refine jnz_ne_f ((isTaggedScalar_false_iff_and1_eq psp).mp
        (Bool.eq_false_iff.mpr fun h => hpsNil ((ops.list_name_nil_iff hpsR).mp h))) ?_
      by_cases hvsNil : lvs = []
      · exact jnz_ne_t ((isTaggedScalar_iff_and1_ne vsp).mp
          ((ops.list_level_nil_iff hvsR).mpr hvsNil)) (hJsc () m0 ⟨rfl, Or.inr (Or.inr hvsNil)⟩)
      · refine jnz_ne_f ((isTaggedScalar_false_iff_and1_eq vsp).mp
          (Bool.eq_false_iff.mpr fun h => hvsNil ((ops.list_level_nil_iff hvsR).mp h))) ?_
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List LkLevel)
          (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.length)
          (fun st => W.RealLList s0 st.2.2 st.2.1 ∧ st.1.toNat + st.2.2.length = lus0.length ∧
            st.1.toNat ≤ 0x0FFFFFFF) (fun _ => Eq m0) emp
          (fun _L hL => hL (0#64, us0p, lus0) m0 ⟨hus0R, by dsimp; simp, by dsimp; decide⟩
            (by rw [sep_emp]))
          fun _L ⟨len, cur, rem⟩ m1 ⟨hrem, hsum, hle⟩ hm1 ih1 => ?_
        rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hrem hsum hle ⊢
        cases rem with
        | cons hd tl =>
          have hand := (isTaggedScalar_false_iff_and1_eq cur).mp
            (Bool.eq_false_iff.mpr fun h => by
              have := (ops.list_level_nil_iff hrem).mp h; cases this)
          fsimp [wpu]; refine jnz_p hand ?_
          by_cases hbig : 0x0FFFFFFF ≤ len.toNat
          · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = true := by
              unfold BitVec.ule; simp [hbig]
            clear ih1; exact jnz_t huge (hQ0 0#64 s0 m0 (W.step_refl s0) hm0 (Or.inl rfl))
          · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = false := by
              unfold BitVec.ule; simp [hbig]
            refine jnz_f huge (wpCall hGet <| ops.list_level_tl_ok hrem hm0 fun tp htp => ?_)
            have hl1 := bv64_add_nat (a := len) (n := 1) (by omega)
            exact ih1 (len + 1#64, tp, tl) m0 (by simp)
              ⟨htp, by dsimp only; simp at hsum; rw [hl1]; omega, by dsimp only; rw [hl1]; omega⟩
              (by rw [sep_emp])
        | nil =>
          have hand := (isTaggedScalar_iff_and1_ne cur).mp ((ops.list_level_nil_iff hrem).mpr rfl)
          have hlenEq : len.toNat = lus0.length := by simp at hsum; exact hsum
          clear ih1; fsimp [wpu]
          refine jnz_np hand (wpCall hMalloc <| W.malloc_ok hm0 fun raw m1 hres => ?_)
          rcases hres with ⟨rfl, hm1⟩ | ⟨cap, hraw0, hszLe, hcapLt, _, hnone, hm1⟩
          · fsimp [wpu]; exact jnz_p rfl (hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl))
          · have hcapGe : 8 * lus0.length ≤ cap := by
              dsimp only [Arg.val] at hszLe
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlenEq] at hszLe; exact hszLe
            obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
              (region raw cap ⋆ (W.Inv s0 (AllocMap.insert ext raw cap) ⋆ F)) m1)
            fsimp [wpu]; refine jnz_np hraw0 ?_
            refine wp_while_record (ts := [i64, i64, i32])
              (α := BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 64 × LkLevel) ×
                List LkLevel × σ × List UInt8)
              (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => st.2.2.2.2.1.length)
              (fun st => let (cur2, i, ch, filled, rem2, sw, tail2) := st
                W.Step s0 sw ∧ filled.length = i.toNat ∧ i.toNat ≤ lus0.length ∧
                filled.map Prod.snd ++ rem2 = lus0 ∧ W.RealLList sw rem2 cur2 ∧
                (∀ e ∈ filled, W.RealL sw (e.2.substParams lps lvs) e.1) ∧
                (ch = 0#32 → ∀ e ∈ filled, e.2.substParams lps lvs = e.2) ∧
                8 * filled.length + tail2.length = cap)
              (fun st => W.Inv st.2.2.2.2.2.1 (AllocMap.insert ext raw cap) ⋆
                bytes raw (bytes64 (st.2.2.2.1.map Prod.fst) ++ st.2.2.2.2.2.2) ⋆ F) emp
              (fun _L2 hL2 => hL2 (us0p, 0#64, 0#32, [], lus0, s0, bs1) m1
                ⟨W.step_refl s0, rfl, Nat.zero_le _, rfl, hus0R, fun _ h => by simp at h,
                  fun _ _ h => by simp at h, by simp [hbs1Len]⟩
                (by rw [sep_emp]; dsimp only [List.map_nil, bytes64, List.nil_append]
                    fperm hm1r))
              fun _L2 ⟨cur2, i, ch, filled, rem2, sw, tail2⟩ m2
                ⟨hsw, hflen, hile, hsplit, hrem2, hfReal, hch0, htot⟩ hm2 ih2 => ?_
            rw [sep_emp] at hm2; dsimp only [Blocks.get]
            cases rem2 with
            | cons hd tl =>
              have hiLt : i.toNat < lus0.length := by
                have := congrArg List.length hsplit; simp at this; omega
              have hult := bv64_ult_iff.1.mpr (by rw [hlenEq]; exact hiLt : i.toNat < len.toNat)
              have hhdMem : hd ∈ lus0 := by
                rw [← hsplit]; exact List.mem_append_right _ List.mem_cons_self
              fsimp [wpu]; refine jnz_t hult ?_
              refine wpCall hGet <| ops.list_level_hd_ok hrem2 (by fperm hm2 :
                  (W.Inv sw _ ⋆ (bytes raw _ ⋆ F)) m2) fun orig horig =>
                wpCall hInst ⟨σ, W, ops, sw, AllocMap.insert ext raw cap, hd, lps, lvs,
                  bytes raw (bytes64 (filled.map Prod.fst) ++ tail2) ⋆ F, hdet, hd0 hd hhdMem,
                  hvOff, (by fperm hm2), horig, W.realNList_mono hsw hpsR,
                  W.realLList_mono hsw hvsR, fun nu sw1 m3 hst1 hm3 hnu => ?_⟩
              have hsw1 := W.step_trans hsw hst1
              fsimp [wpu]; rcases hnu with rfl | ⟨hnuNe, hnuR⟩
              · clear ih2
                refine jnz_p rfl (lk_list_dec_arr_up_wp (ext := AllocMap.insert ext raw cap)
                  (ws := filled.map Prod.fst) hDec
                  (fun x hx => by
                    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
                    exact W.valid_mono hst1 (W.valid_of_realL (hfReal e he)))
                  (by rw [List.length_map, hflen]) (by rw [List.length_map]; exact htot) hcapLt
                  (by fperm hm3) fun sw2 m4 hst2 hm4 =>
                    wpCall hFree <| lkBaseFreeBytes hraw0 hnone
                      (by rw [List.length_append, bytes64_length, List.length_map]; exact htot) hm4
                      fun m5 hm5 => hQ0 0#64 sw2 m5 (W.step_trans hsw1 hst2) hm5 (Or.inl rfl))
              · refine jnz_np hnuNe ?_
                refine wp_join_state1 (t := i32) (α := BitVec 32) id
                  (fun ch' m' => m' = m3 ∧
                    (ch' = 0#32 → (∀ e ∈ filled, e.2.substParams lps lvs = e.2) ∧
                      hd.substParams lps lvs = hd))
                  (fun _Jch ch' _ ⟨hmEq, hch'⟩ => by
                    subst hmEq
                    obtain ⟨_, hsp⟩ := bytes_u64_push_split (stk := raw) (xs := filled.map Prod.fst)
                      (tail := tail2) (F := W.Inv sw1 (AllocMap.insert ext raw cap) ⋆ F)
                      (by omega) (by rw [List.length_map]; omega) (by fperm hm3)
                    fsimp [wpu]; rw [bv64_mul8_eq i (by omega), ← hflen, ← List.length_map Prod.fst]
                    refine store_cell64_step _ nu hsp rfl fun m4 hm4 => ?_
                    have hm4' : (W.Inv sw1 (AllocMap.insert ext raw cap) ⋆
                        bytes raw (bytes64 ((filled ++ [(nu, hd)]).map Prod.fst) ++ tail2.drop 8) ⋆
                        F) m4 := by
                      have h := bytes_u64_push_merge (stk := raw) (x := nu)
                        (xs := filled.map Prod.fst) (tail' := tail2.drop 8)
                        (F := W.Inv sw1 (AllocMap.insert ext raw cap) ⋆ F)
                        (by rw [List.length_map, List.length_drop]; omega) hm4
                      simpa [List.map_append] using (by fperm h :
                        (W.Inv sw1 (AllocMap.insert ext raw cap) ⋆
                          bytes raw (bytes64 (filled.map Prod.fst ++ [nu]) ++ tail2.drop 8) ⋆ F) m4)
                    refine wpCall hGet <| ops.list_level_tl_ok (W.realLList_mono hst1 hrem2)
                      (by fperm hm4' : (W.Inv sw1 (AllocMap.insert ext raw cap) ⋆
                        (bytes raw _ ⋆ F)) m4) fun tp htp => ?_
                    have hi1 := bv64_add_nat (a := i) (n := 1) (by omega)
                    exact ih2 (tp, i + 1#64, ch', filled ++ [(nu, hd)], tl, sw1, tail2.drop 8) m4
                      (by simp) ⟨hsw1, by simp [hflen, hi1], by rw [hi1]; omega,
                        by rw [List.map_append]; simpa [List.append_assoc] using hsplit, htp,
                        fun e he => by
                          rcases List.mem_append.mp he with h1 | h2
                          · exact W.realL_mono hst1 (hfReal e h1)
                          · simp at h2; subst h2; exact hnuR,
                        fun h0 e he => by
                          have ⟨hf0, hhd0⟩ := hch' h0
                          rcases List.mem_append.mp he with h1 | h2
                          · exact hf0 e h1
                          · simp at h2; subst h2; exact hhd0,
                        by simp [List.length_drop]; omega⟩ (by rw [sep_emp]; exact hm4'))
                  fun Jch hJch => by
                    fsimp [wpu]; by_cases hne : nu = orig
                    · refine jnz_ne_f hne (hJch ch m3 ⟨rfl, fun h0 =>
                        ⟨hch0 h0, hdet sw1 nu _ _ hnuR (hne ▸ W.realL_mono hst1 horig)⟩⟩)
                    · exact jnz_ne_t hne (hJch 1#32 m3 ⟨rfl, fun h => absurd h (by decide)⟩)
            | nil =>
              have hfi : filled.length = lus0.length := by
                have := congrArg List.length hsplit; simp at this; omega
              have hult := bv64_ult_iff.2.mpr (by omega : ¬i.toNat < len.toNat)
              clear ih2; fsimp [wpu]; refine jnz_f hult ?_
              by_cases hchZ : ch = 0#32
              · have hmapId : lus0.map (fun u => u.substParams lps lvs) = lus0 := by
                  have hfeq : filled.map Prod.snd = lus0 := by simpa using hsplit
                  rw [← hfeq]
                  exact lk_list_map_subst_eq_self fun u hu => by
                    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu; exact hch0 hchZ e he
                refine jnz_p hchZ (lk_list_dec_arr_up_wp (ws := filled.map Prod.fst) hDec
                  (fun x hx => by
                    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
                    exact W.valid_of_realL (hfReal e he))
                  (by rw [List.length_map, hfi, hlenEq]) (by rw [List.length_map]; exact htot)
                  hcapLt hm2 fun sw1 m3 hst1 hm3 =>
                    wpCall hFree <| lkBaseFreeBytes hraw0 hnone
                      (by rw [List.length_append, bytes64_length, List.length_map]; exact htot) hm3
                      fun m4 hm4 => wpCall hInc <| W.inc_ok
                        (W.valid_mono (W.step_trans hsw hst1) (W.valid_of_realLList hus0R)) hm4
                        fun sw2 m5 hst2 hm5 =>
                        let hstAll := W.step_trans hsw (W.step_trans hst1 hst2)
                        hQ0 us0p sw2 m5 hstAll hm5
                          (if h0 : us0p = 0#64 then Or.inl h0 else Or.inr ⟨h0,
                            by rw [hmapId]; exact W.realLList_mono hstAll hus0R⟩))
              · refine jnz_np hchZ ?_
                refine wp_while_record (ts := [i64, i64])
                  (α := BitVec 64 × BitVec 64 × List (BitVec 64 × LkLevel) × List LkLevel ×
                    σ × List UInt8)
                  (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.1.length)
                  (fun st => let (remLen, acc, pref, built, sw3, tail3) := st
                    W.Step s0 sw3 ∧ pref.length = remLen.toNat ∧ pref.map Prod.snd ++ built = lus0 ∧
                    (∀ e ∈ pref, W.RealL sw3 (e.2.substParams lps lvs) e.1) ∧
                    W.RealLList sw3 (built.map (fun u => u.substParams lps lvs)) acc ∧
                    8 * pref.length + tail3.length = cap)
                  (fun st => W.Inv st.2.2.2.2.1 (AllocMap.insert ext raw cap) ⋆
                    bytes raw (bytes64 (st.2.2.1.map Prod.fst) ++ st.2.2.2.2.2) ⋆ F) emp
                  (fun _L3 hL3 => hL3 (len, 1#64, filled, [], sw, tail2) m2
                    ⟨hsw, by omega, hsplit, hfReal, ops.list_level_nil_ok sw, htot⟩
                    (by rw [sep_emp]; exact hm2))
                  fun _L3 ⟨remLen, acc, pref, built, sw3, tail3⟩ m3
                    ⟨hst3, hplen, hpsplit, hpReal, hacc, htot3⟩ hm3 ih3 => ?_
                rw [sep_emp] at hm3; dsimp only [Blocks.get]
                by_cases hremZ : remLen = 0#64
                · subst hremZ; have hpNil := List.eq_nil_of_length_eq_zero hplen; subst hpNil
                  have hbuiltEq : built = lus0 := by simpa using hpsplit
                  subst hbuiltEq; clear ih3; fsimp [wpu]
                  exact jnz_f (by decide) (wpCall hFree <| lkBaseFreeBytes hraw0 hnone
                    (by simpa [bytes64] using htot3) hm3 fun m4 hm4 => hQ0 acc sw3 m4 hst3 hm4
                      (if h0 : acc = 0#64 then Or.inl h0 else Or.inr ⟨h0, hacc⟩))
                · have hpos : 0 < remLen.toNat :=
                    Nat.pos_of_ne_zero fun h => hremZ (BitVec.eq_of_toNat_eq h)
                  have hugt : (0#64 : BitVec 64).ult remLen = true := by
                    unfold BitVec.ult; simp [hpos]
                  obtain ⟨pInit, ⟨nup, uLast⟩, rfl⟩ :=
                    list_exists_snoc (xs := pref) (fun h => by simp [h] at hplen; omega)
                  have hsub : (remLen - 1#64).toNat = pInit.length := by
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                      show (1#64 : BitVec 64).toNat = 1 from rfl]; simp at hplen; omega
                  have hfit3 : 8 * ((pInit.map Prod.fst).length + 1) + tail3.length ≤ 2 ^ 64 := by
                    rw [List.length_map]; simp at htot3; omega
                  have hm3_pop := bytes_u64_pop_split (stk := raw) (x := nup)
                    (xs := pInit.map Prod.fst) (tail := tail3)
                    (F := W.Inv sw3 (AllocMap.insert ext raw cap) ⋆ F) hfit3 (by
                      simpa [List.map_append] using (by fperm hm3 :
                        (bytes raw (bytes64 ((pInit ++ [(nup, uLast)]).map Prod.fst) ++ tail3) ⋆
                          (W.Inv sw3 (AllocMap.insert ext raw cap) ⋆ F)) m3))
                  have hmerge3 : (W.Inv sw3 (AllocMap.insert ext raw cap) ⋆
                      (bytes raw (bytes64 (pInit.map Prod.fst) ++
                        (Int.toBytes 8 nup.toInt ++ tail3)) ⋆ F)) m3 := by
                    have h := bytes_u64_pop_merge (stk := raw) (x := nup) (xs := pInit.map Prod.fst)
                      (tail := tail3) (F := W.Inv sw3 (AllocMap.insert ext raw cap) ⋆ F)
                      hfit3 hm3_pop
                    fperm h
                  have htailLen' :
                      8 * pInit.length + (Int.toBytes 8 nup.toInt ++ tail3).length = cap := by
                    rw [List.length_append, Int.toBytes_length]; simp at htot3; omega
                  fsimp [wpu]; refine jnz_t hugt ?_
                  refine load_cell64_step _ hm3_pop (by
                    have := congrArg List.length hpsplit; simp at this
                    change raw + (remLen - 1#64) * (8 : BitVec 64) = _
                    rw [bv64_mul8_eq (remLen - 1#64) (by rw [hsub]; omega), hsub,
                      List.length_map]) ?_
                  refine wpCall hCons <| ops.list_cons_level_ok
                    (hpReal (nup, uLast) (by simp)) hacc hmerge3
                    fun node sw4 m4 hst4 hm4 hnres => ?_
                  fsimp [wpu]; rcases hnres with rfl | ⟨hn0, hnodeReal⟩
                  · clear ih3
                    refine jnz_p rfl (lk_list_dec_arr_down_wp (ws := pInit.map Prod.fst) hDec hFree
                      (fun x hx => by
                        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
                        exact W.valid_mono hst4
                          (W.valid_of_realL (hpReal e (List.mem_append_left _ he))))
                      hraw0 hnone (by rw [List.length_map]; exact Nat.le_of_eq hsub)
                      (by rw [List.length_map]; exact htailLen') hcapLt (by fperm hm4)
                      fun sw5 m5 hst5 hm5 =>
                        hQ0 0#64 sw5 m5 (W.step_trans hst3 (W.step_trans hst4 hst5)) hm5
                          (Or.inl rfl))
                  · exact jnz_np hn0 (ih3 (remLen - 1#64, node, pInit, uLast :: built, sw4,
                        Int.toBytes 8 nup.toInt ++ tail3) m4 (by dsimp; simp)
                      ⟨W.step_trans hst3 hst4, hsub.symm,
                        by rw [List.map_append] at hpsplit; simpa [List.append_assoc] using hpsplit,
                        fun e he => W.realL_mono hst4 (hpReal e (List.mem_append_left _ he)),
                        by simpa [List.map_cons] using hnodeReal, htailLen'⟩
                      (by rw [sep_emp]; dsimp only; fperm hm4))

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4
