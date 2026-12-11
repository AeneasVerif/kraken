/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernelPrep.Runtime
public import LeanQbe.T.Examples.LeanKernelPrep.Ast
public import LeanQbe.T.Examples.LeanKernelPrep.Spec
public import LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
public import LeanQbe.T.Examples.LeanKernelPrep.ProofsBase
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Step Proofs for Mutually Recursive `whnf` and `is_def_eq` (`ProofsWhnfDefEq`)

Proves polymorphic-`Γ` inductive step theorems `whnf_step_wp` and `is_def_eq_step_wp` over
`lean__whnf_body` and `lean__is_def_eq_body` (`<= std3`, `0` `sorry`):
* Abstracts `Spec.whnf` / `Spec.isDefEq` behind an opaque `resSpec : KRes` variable + irreducible
  `Hide` wrapper before every `sym => fsteps`, preventing `grind` / `simp` unfolding blowup.
* Proves exact functional equivalence to `Spec.whnf` and `Spec.isDefEq`, read-only `EnvAt` /
  `LocalCtxAt` preservation, and exact `ScopedDiagnostics` RAII restoration of `diag.enabled`
  across ALL normal, recursive, and `TRY`-error return paths.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option maxHeartbeats 600000

namespace LeanQbe.T.Examples.LeanKernelPrep.Proofs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open LeanQbe.T.Examples.LeanKernelPrep.Ast
open LeanQbe.T.Examples.LeanKernelPrep.Spec
open LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
open scoped LeanQbe.T.FC

/-! ## Shared Opaque Helpers -/

/-- Opaque wrapper hiding spec equalities from `fsteps`'s internal `grind` E-graph. -/
private def Hide (P : Prop) : Prop := P
attribute [irreducible] Hide
private theorem hide_intro {P : Prop} (h : P) : Hide P := by unfold Hide; exact h
private theorem hide_elim {P : Prop} (h : Hide P) : P := by unfold Hide at h; exact h

private theorem bv8_setWidth32_eq {x : BitVec 8} {c : Nat} (hc : c < 256)
    (h : BitVec.setWidth 32 x = BitVec.ofNat 32 c) : x = BitVec.ofNat 8 c := by
  have hx : x.toNat < 256 := x.isLt
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  exact h1

private theorem bv8_setWidth32_ne {x : BitVec 8} {c : Nat} (hc : c < 256)
    (h : BitVec.setWidth 32 x ≠ BitVec.ofNat 32 c) : x ≠ BitVec.ofNat 8 c := by
  intro heq
  apply h
  subst heq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]

private theorem nodeIdx_lt_of_not_le {e len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (h : ¬ len.toNat ≤ (2 ^ 64 - BitVec.toNat (1#64 : BitVec 64) +
      (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64) :
    nodeIdx e < n := by
  have hs : (e >>> (3#64 : BitVec 64)).toNat = (e >>> 3).toNat := by simp
  unfold nodeIdx
  rw [BitVec.toNat_sub, ← hs]
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

private theorem nodeIdx_ge_of_le {e len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (h : len.toNat ≤ (2 ^ 64 - BitVec.toNat (1#64 : BitVec 64) +
      (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64) :
    n ≤ nodeIdx e := by
  have hs : (e >>> (3#64 : BitVec 64)).toNat = (e >>> 3).toNat := by simp
  unfold nodeIdx
  rw [BitVec.toNat_sub, ← hs]
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

private theorem nodeIdx_lt_of_lt {e len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (h : (2 ^ 64 - BitVec.toNat (1#64 : BitVec 64) +
      (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64 < len.toNat) :
    nodeIdx e < n := by
  have hs : (e >>> (3#64 : BitVec 64)).toNat = (e >>> 3).toNat := by simp
  unfold nodeIdx
  rw [BitVec.toNat_sub, ← hs]
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

private theorem nodeIdx_ge_of_not_lt {e len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (h : ¬ (2 ^ 64 - BitVec.toNat (1#64 : BitVec 64) +
      (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64 < len.toNat) :
    n ≤ nodeIdx e := by
  have hs : (e >>> (3#64 : BitVec 64)).toNat = (e >>> 3).toNat := by simp
  unfold nodeIdx
  rw [BitVec.toNat_sub, ← hs]
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

private def RaiiPost (pEnv : BitVec 64) (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (pLctx : BitVec 64) (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
    (pDiag : BitVec 64) (origEn : BitVec 32) (R : Mem 64 → Prop) (resOn : KRes) :
    Post [Ty.bool, i64, i32] :=
  fun r m' =>
    r.1 = resOn.1.1 ∧ r.2.1 = resOn.1.2.1 ∧ r.2.2.1 = resOn.1.2.2 ∧
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag { resOn.2 with enabled := origEn } R m'

private theorem raiiPost_to_kResPost {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {R : Mem 64 → Prop} {resOn resOrig : KRes} {origEn : BitVec 32}
    (hsh : KResDiagShift resOn resOrig 1#32 origEn)
    {r : Tup Val [Ty.bool, i64, i32]} {m' : Mem 64}
    (h : RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resOn r m') :
    KResPost pEnv env cs nodes pLctx lctx ls pDiag R resOrig r m' :=
  kResPost_of_shift hsh h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem kernelMem_unpack {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {diag : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m) :
    (Eq (env.At pEnv) ⋆ Eq (diag.At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m := by
  unfold KernelMem EnvAt DiagAt at hm; framecalc

private theorem wp_env_find_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pEnv key : BitVec 64} {k : Tup Val [Ty.bool, i64] → Expr Val Cont rs}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes)
    (hm : (EnvAt pEnv env cs nodes ⋆ R) m)
    (hFind : ∀ xs m Q X, EnvFindSpec xs m Q X →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hk : ∀ r : Tup Val [Ty.bool, i64],
      (match findConst cs key with
       | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
       | none => r.1 = false ∧ r.2.1 = 0#64) →
      wp Γ Q X (k r) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "lean__Environment__find"
      (Arg.var (t := i64) pEnv, Arg.var (t := i64) key, PUnit.unit) k) m := by
  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
  exact ⟨fun r m' => (match findConst cs key with
      | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
      | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m,
    X, hFind (pEnv, key, ()) m _ X ⟨env, cs, nodes, R, hwf, hm, fun r hr => ⟨hr, rfl⟩⟩,
    fun r m' ⟨hr, hm'⟩ => hm' ▸ hk r hr, fun _ _ _ _ h => h⟩

private theorem wp_focus_node {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {body : Expr Val Cont rs} {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {diag : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {ndExpr : BitVec 64} (hlt : nodeIdx ndExpr < nodes.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m)
    (h : KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m →
      ∀ Rest : Mem 64 → Prop,
      (Eq (nodes[nodeIdx ndExpr].At (env.m_nodes + ((ndExpr >>> 3) - 1#64) * 32#64)) ⋆ Rest) m →
      wp Γ Q X body m) : wp Γ Q X body m := by
  obtain ⟨Rest, hmNd⟩ := kernelMem_focus_node hwf hlt hm
  exact h hm Rest hmNd

private theorem wp_focus_const {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {body : Expr Val Cont rs} {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {diag : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : EnvWf env cs nodes) {ci : Nat} (hlt : ci < cs.length)
    (hm : KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m)
    (h : ∀ Rest : Mem 64 → Prop,
      (Eq (cs[ci].At (env.m_consts + BitVec.ofNat 64 ci * 32#64)) ⋆ Rest) m →
      wp Γ Q X body m) : wp Γ Q X body m := by
  obtain ⟨Rest, hmCe⟩ := kernelMem_focus_const hwf hlt hm
  exact h Rest hmCe

private theorem fuel_succ_of_ne_zero {fuel : BitVec 64} (hne : fuel ≠ 0#64) :
    ∃ f' : Nat, fuel.toNat = f' + 1 ∧ (fuel - 1#64).toNat = f' := by
  obtain ⟨hpos, hsub⟩ := bv64_sub1_toNat hne
  exact ⟨fuel.toNat - 1, by omega, hsub⟩

private theorem ci_sub_one_eq {x : BitVec 64} {ci len : Nat}
    (hx : x = BitVec.ofNat 64 (ci + 1)) (hlt : ci < len) (hfit : 32 * len < 2 ^ 64) :
    x - 1#64 = BitVec.ofNat 64 ci := by
  rw [hx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega))]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem tryKRes_false {r : KRes} {k : BitVec 64 → lean__Diagnostics → KRes}
    (hf : r.1.1 = false) : tryKRes r k = propErr r.1.2.2 r.2 := by
  simp [tryKRes, hf]

private theorem tryKRes_true {r : KRes} {k : BitVec 64 → lean__Diagnostics → KRes}
    (ht : r.1.1 = true) : tryKRes r k = k r.1.2.1 r.2 := by
  simp [tryKRes, ht]

private theorem substLevels_eq_param {val lvl : BitVec 64}
    (h1 : (val &&& 1#64) ≠ 0#64)
    (h2 : ((val >>> (1#64 : BitVec 64)) &&& 7#64) = 3#64)
    (h3 : (((val >>> (4#64 : BitVec 64)) &&& 16777215#64) &&& 15#64) = 1#64)
    (h4 : ((((val >>> (4#64 : BitVec 64)) &&& 16777215#64) >>> (4#64 : BitVec 64)) &&& 15#64) =
      (0#64 &&& 15#64)) :
    (1#64 ||| 3#64 <<< (1#64 : BitVec 64)) |||
      ((((lvl &&& 255#64) |||
        ((((lvl >>> (8#64 : BitVec 64)) &&& 65535#64) +
          ((((val >>> (4#64 : BitVec 64)) &&& 16777215#64) >>> (8#64 : BitVec 64)) &&& 65535#64)) &&&
          65535#64) <<< (8#64 : BitVec 64)) &&& 16777215#64) <<< (4#64 : BitVec 64)) =
      substLevelsSpec val 0#64 lvl := by
  have hs1 : (val >>> (1#64 : BitVec 64)) = val >>> 1 := by simp
  have hs4 : (val >>> (4#64 : BitVec 64)) = val >>> 4 := by simp
  have hs8 : (lvl >>> (8#64 : BitVec 64)) = lvl >>> 8 := by simp
  have hs4b : ∀ x : BitVec 64, (x >>> (4#64 : BitVec 64)) = x >>> 4 := fun _ => by simp
  have hs8b : ∀ x : BitVec 64, (x >>> (8#64 : BitVec 64)) = x >>> 8 := fun _ => by simp
  have hsl8 : ∀ x : BitVec 64, (x <<< (8#64 : BitVec 64)) = x <<< 8 := fun _ => by simp
  have hsl4 : ∀ x : BitVec 64, (x <<< (4#64 : BitVec 64)) = x <<< 4 := fun _ => by simp
  have h7 : (1#64 ||| 3#64 <<< (1#64 : BitVec 64) : BitVec 64) = 7#64 := by decide
  rw [hs1] at h2; rw [hs4] at h3 h4; rw [hs4b] at h4
  unfold substLevelsSpec levelSubst mkSort
  simp only [h1, h2, h3, h4, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  rw [h7, hs4, hs8, hs8b, hsl8, hsl4]

private theorem substLevels_eq_sort_noparam {val lvl : BitVec 64}
    (h1 : (val &&& 1#64) ≠ 0#64)
    (h2 : ((val >>> (1#64 : BitVec 64)) &&& 7#64) = 3#64)
    (hnp : ¬ ((((val >>> (4#64 : BitVec 64)) &&& 16777215#64) &&& 15#64) = 1#64 ∧
      ((((val >>> (4#64 : BitVec 64)) &&& 16777215#64) >>> (4#64 : BitVec 64)) &&& 15#64) =
        (0#64 &&& 15#64))) :
    (1#64 ||| 3#64 <<< (1#64 : BitVec 64)) |||
      ((((val >>> (4#64 : BitVec 64)) &&& 16777215#64) &&& 16777215#64) <<< (4#64 : BitVec 64)) =
      substLevelsSpec val 0#64 lvl := by
  have hs1 : (val >>> (1#64 : BitVec 64)) = val >>> 1 := by simp
  have hs4 : (val >>> (4#64 : BitVec 64)) = val >>> 4 := by simp
  have hs4b : ∀ x : BitVec 64, (x >>> (4#64 : BitVec 64)) = x >>> 4 := fun _ => by simp
  have hsl4 : ∀ x : BitVec 64, (x <<< (4#64 : BitVec 64)) = x <<< 4 := fun _ => by simp
  have h7 : (1#64 ||| 3#64 <<< (1#64 : BitVec 64) : BitVec 64) = 7#64 := by decide
  rw [hs1] at h2; rw [hs4, hs4b] at hnp
  unfold substLevelsSpec levelSubst mkSort
  simp only [h1, h2, hnp, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  rw [h7, hs4, hsl4]

private theorem substLevels_eq_other {val lvl : BitVec 64}
    (h : ¬ ((val &&& 1#64) ≠ 0#64 ∧ ((val >>> (1#64 : BitVec 64)) &&& 7#64) = 3#64)) :
    val = substLevelsSpec val 0#64 lvl := by
  have hs1 : (val >>> (1#64 : BitVec 64)) = val >>> 1 := by simp
  rw [hs1] at h
  unfold substLevelsSpec
  simp only [h, ↓reduceIte]

/-! ## Step Lemma 1: `whnf_step_wp` -/

/-- Polymorphic-`Γ` inductive WP step lemma for `lean__whnf` at fuel budget `k`. -/
public theorem whnf_step_wp (Γ : Env) (k : Nat)
    (hFind : ∀ xs m Q X, EnvFindSpec xs m Q X →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, WhnfSpec k xs m Q X → Func.wp Γ lean__whnf_body xs m Q X := by
  rintro ⟨pEnv, pLctx, e, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ0⟩
  let dOn : lean__Diagnostics := { diag with enabled := 1#32 }
  have hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag diag.enabled R
        (whnf cs nodes ls e dOn fuel.toNat) r m' → Q r m' :=
    fun r m' h => hQ0 r m'
      (raiiPost_to_kResPost (whnf_enabled_shift cs nodes ls e diag 1#32 fuel.toNat) h)
  generalize hRes0 : whnf cs nodes ls e dOn fuel.toNat = resSpec at hQ
  have hRes : Hide (whnf cs nodes ls e dOn fuel.toNat = resSpec) := hide_intro hRes0
  clear hRes0
  have hmUnpack := kernelMem_unpack hm
  clear hm hQ0
  dsimp only [Func.wp, lean__whnf_body]
  sym =>
    fsteps
    · tactic =>
        have hf0 : fuel = 0#64 := by assumption
        subst hf0
        have hRes' := hide_elim hRes
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [h0] at hRes'; unfold whnf errRes at hRes'
        rw [← hRes']
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
    · tactic =>
        have hfnz : fuel ≠ 0#64 := by assumption
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero hfnz
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have htag : scalarTag e = 2#64 := by assumption
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, ↓reduceIte, htag, beq_self_eq_true, errRes] at hRes'
        rw [← hRes']
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
    · tactic =>
        have hfnz : fuel ≠ 0#64 := by assumption
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero hfnz
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have htag : scalarTag e ≠ 2#64 := by assumption
        have hbeq : (scalarTag e == 2#64) = false := beq_false_of_ne htag
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, ↓reduceIte, hbeq, Bool.false_eq_true, okRes] at hRes'
        rw [← hRes']
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
    · tactic =>
        have hfnz : fuel ≠ 0#64 := by assumption
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero hfnz
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hge : nodes.length ≤ nodeIdx e := nodeIdx_ge_of_le hEnvWf.2.1 (by assumption)
        have hgn : getNode? nodes e = none := getNode?_eq_none_of_ge hge
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, errRes] at hRes'
        rw [← hRes']
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
    · tactic =>
        have hfnz : fuel ≠ 0#64 := by assumption
        obtain ⟨f', hf', hfSub⟩ := fuel_succ_of_ne_zero hfnz
        have hfk' : f' < k := by omega
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hndB : isNode e = true := (isNode_true_iff e).mpr ⟨by assumption, by assumption⟩
        have hlt : nodeIdx e < nodes.length := nodeIdx_lt_of_not_le hEnvWf.2.1 (by assumption)
        have hgn : getNode? nodes e = some nodes[nodeIdx e] := getNode?_eq_some hndB hlt
        let d1 : lean__Diagnostics := { dOn with checks := diag.checks + 1#32 }
        refine wp_focus_node hEnvWf hlt
          (by unfold KernelMem EnvAt DiagAt; framecalc)
          fun hm1 RestN hmNd => ?_
        have hRes1 := hide_elim hRes; clear hRes
        rw [hf'] at hRes1; unfold whnf at hRes1
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn] at hRes1
        generalize hndEq : nodes[nodeIdx e] = nd at hmNd hRes1
        have hRes := hide_intro hRes1; clear hRes1
        sym =>
          fsteps
          · tactic =>
              -- Case 4.1: `nd.m_tag == NODE_TAG_CONST (4)`
              have htag : nd.m_tag = 4#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hRes1 := hide_elim hRes; clear hRes
              simp only [htag, beq_self_eq_true, ↓reduceIte] at hRes1
              refine wp_env_find_call hEnvWf (by unfold KernelMem at hm1; framecalc) hFind
                fun rFind hrFind => ?_
              cases hfc : findConst cs nd.a0 with
              | none =>
                rw [hfc] at hrFind hRes1
                rcases hrFind with ⟨hf1, _⟩
                dsimp only at hRes1
                have hRes := hide_intro hRes1; clear hRes1 hmNd hm1
                rw [wp]; dsimp only [Arg.val]
                refine ⟨fun h => by rw [hf1] at h; exact absurd h (by decide), fun _ => ?_⟩
                sym =>
                  fsteps
                  tactic =>
                    rw [← hide_elim hRes]
                    refine ⟨rfl, rfl, rfl, ?_⟩
                    dsimp only [errRes, d1, dOn]; unfold KernelMem EnvAt DiagAt; framecalc
              | some ci =>
                rw [hfc] at hrFind hRes1
                rcases hrFind with ⟨hf1, hf2⟩
                have hciLt : ci < cs.length := findConst_lt hfc
                have hcsGet : cs[ci]? = some cs[ci] := List.getElem?_eq_getElem hciLt
                simp only [hcsGet] at hRes1
                rw [wp]; dsimp only [Arg.val]
                refine ⟨fun _ => ?_, fun h => by rw [hf1] at h; exact absurd h (by decide)⟩
                have hciSub : rFind.2.1 - 1#64 = BitVec.ofNat 64 ci :=
                  ci_sub_one_eq hf2 hciLt hEnvWf.2.2.1
                refine wp_focus_const hEnvWf hciLt hm1 fun RestC hmCe => ?_
                rw [← hciSub] at hmCe
                generalize hceEq : cs[ci] = ce at hmCe hRes1
                have hRes := hide_intro hRes1; clear hRes1
                -- Step past `env.consts_ptr()`, `ce->m_tag`, `ce->val_raw`, and `subst_levels`
                sym =>
                  fsteps
                  · tactic =>
                      -- `subst_levels` arm 1: Sort + matching Param 0
                      have hsub : _ = substLevelsSpec ce.val_raw 0#64 nd.a1 :=
                        substLevels_eq_param (by assumption) (by assumption)
                          (by assumption) (by assumption)
                      have hdef : ce.m_tag = 1#8 := bv8_setWidth32_eq (by decide) (by assumption)
                      have hvnz : ce.val_raw ≠ 0#64 := by assumption
                      have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = true := by
                        simp [hdef, hvnz]
                      have hRes1 := hide_elim hRes
                      simp only [hcond, ↓reduceIte] at hRes1
                      rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                      refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                        X, hWhnf f' hfk' (pEnv, pLctx, _, fuel - 1#64, pDiag, ()) _ _ X
                          ⟨by omega, env, cs, nodes, lctx, ls, d1, R,
                           hEnvWf, hLctxWf, hm1,
                           fun r0 m0 h => by
                             rw [hfSub] at h
                             have h' : KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                                 (whnf cs nodes ls (substLevelsSpec ce.val_raw 0#64 nd.a1) d1 f')
                                 r0 m0 := by rwa [← hsub]
                             dsimp only [d1, dOn] at h'
                             rwa [hRes1] at h'⟩,
                        ?_, fun _ _ _ _ h => h⟩
                      intro rW mW hrW
                      have hmWU := kernelMem_unpack hrW.2.2.2
                      clear hRes1 hmNd hmCe hm1
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                          unfold KernelMem EnvAt DiagAt; framecalc
                  · tactic =>
                      -- `subst_levels` arm 2: Sort, param_id != 0
                      have hsub : _ = substLevelsSpec ce.val_raw 0#64 nd.a1 :=
                        substLevels_eq_sort_noparam (by assumption) (by assumption)
                          (fun ⟨_, hne⟩ => absurd hne (by assumption))
                      have hdef : ce.m_tag = 1#8 := bv8_setWidth32_eq (by decide) (by assumption)
                      have hvnz : ce.val_raw ≠ 0#64 := by assumption
                      have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = true := by
                        simp [hdef, hvnz]
                      have hRes1 := hide_elim hRes
                      simp only [hcond, ↓reduceIte] at hRes1
                      rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                      refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                        X, hWhnf f' hfk' (pEnv, pLctx, _, fuel - 1#64, pDiag, ()) _ _ X
                          ⟨by omega, env, cs, nodes, lctx, ls, d1, R,
                           hEnvWf, hLctxWf, hm1,
                           fun r0 m0 h => by
                             rw [hfSub] at h
                             have h' : KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                                 (whnf cs nodes ls (substLevelsSpec ce.val_raw 0#64 nd.a1) d1 f')
                                 r0 m0 := by rwa [← hsub]
                             dsimp only [d1, dOn] at h'
                             rwa [hRes1] at h'⟩,
                        ?_, fun _ _ _ _ h => h⟩
                      intro rW mW hrW
                      have hmWU := kernelMem_unpack hrW.2.2.2
                      clear hRes1 hmNd hmCe hm1
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                          unfold KernelMem EnvAt DiagAt; framecalc
                  · tactic =>
                      -- `subst_levels` arm 3: Sort, kind != PARAM
                      have hsub : _ = substLevelsSpec ce.val_raw 0#64 nd.a1 :=
                        substLevels_eq_sort_noparam (by assumption) (by assumption)
                          (fun ⟨hne, _⟩ => absurd hne (by assumption))
                      have hdef : ce.m_tag = 1#8 := bv8_setWidth32_eq (by decide) (by assumption)
                      have hvnz : ce.val_raw ≠ 0#64 := by assumption
                      have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = true := by
                        simp [hdef, hvnz]
                      have hRes1 := hide_elim hRes
                      simp only [hcond, ↓reduceIte] at hRes1
                      rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                      refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                        X, hWhnf f' hfk' (pEnv, pLctx, _, fuel - 1#64, pDiag, ()) _ _ X
                          ⟨by omega, env, cs, nodes, lctx, ls, d1, R,
                           hEnvWf, hLctxWf, hm1,
                           fun r0 m0 h => by
                             rw [hfSub] at h
                             have h' : KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                                 (whnf cs nodes ls (substLevelsSpec ce.val_raw 0#64 nd.a1) d1 f')
                                 r0 m0 := by rwa [← hsub]
                             dsimp only [d1, dOn] at h'
                             rwa [hRes1] at h'⟩,
                        ?_, fun _ _ _ _ h => h⟩
                      intro rW mW hrW
                      have hmWU := kernelMem_unpack hrW.2.2.2
                      clear hRes1 hmNd hmCe hm1
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                          unfold KernelMem EnvAt DiagAt; framecalc
                  · tactic =>
                      -- `subst_levels` arm 4: scalar non-Sort
                      have hsub : ce.val_raw = substLevelsSpec ce.val_raw 0#64 nd.a1 :=
                        substLevels_eq_other (fun ⟨_, hne⟩ => absurd hne (by assumption))
                      have hdef : ce.m_tag = 1#8 := bv8_setWidth32_eq (by decide) (by assumption)
                      have hvnz : ce.val_raw ≠ 0#64 := by assumption
                      have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = true := by
                        simp [hdef, hvnz]
                      have hRes1 := hide_elim hRes
                      simp only [hcond, ↓reduceIte] at hRes1
                      rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                      refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                        X, hWhnf f' hfk' (pEnv, pLctx, ce.val_raw, fuel - 1#64, pDiag, ()) _ _ X
                          ⟨by omega, env, cs, nodes, lctx, ls, d1, R,
                           hEnvWf, hLctxWf, hm1,
                           fun r0 m0 h => by
                             rw [hfSub] at h
                             have h' : KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                                 (whnf cs nodes ls (substLevelsSpec ce.val_raw 0#64 nd.a1) d1 f')
                                 r0 m0 := by rwa [← hsub]
                             dsimp only [d1, dOn] at h'
                             rwa [hRes1] at h'⟩,
                        ?_, fun _ _ _ _ h => h⟩
                      intro rW mW hrW
                      have hmWU := kernelMem_unpack hrW.2.2.2
                      clear hRes1 hmNd hmCe hm1
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                          unfold KernelMem EnvAt DiagAt; framecalc
                  · tactic =>
                      -- `subst_levels` arm 5: non-scalar
                      have hsub : ce.val_raw = substLevelsSpec ce.val_raw 0#64 nd.a1 :=
                        substLevels_eq_other (fun ⟨hne, _⟩ => absurd (by assumption) hne)
                      have hdef : ce.m_tag = 1#8 := bv8_setWidth32_eq (by decide) (by assumption)
                      have hvnz : ce.val_raw ≠ 0#64 := by assumption
                      have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = true := by
                        simp [hdef, hvnz]
                      have hRes1 := hide_elim hRes
                      simp only [hcond, ↓reduceIte] at hRes1
                      rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                      refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                        X, hWhnf f' hfk' (pEnv, pLctx, ce.val_raw, fuel - 1#64, pDiag, ()) _ _ X
                          ⟨by omega, env, cs, nodes, lctx, ls, d1, R,
                           hEnvWf, hLctxWf, hm1,
                           fun r0 m0 h => by
                             rw [hfSub] at h
                             have h' : KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                                 (whnf cs nodes ls (substLevelsSpec ce.val_raw 0#64 nd.a1) d1 f')
                                 r0 m0 := by rwa [← hsub]
                             dsimp only [d1, dOn] at h'
                             rwa [hRes1] at h'⟩,
                        ?_, fun _ _ _ _ h => h⟩
                      intro rW mW hrW
                      have hmWU := kernelMem_unpack hrW.2.2.2
                      clear hRes1 hmNd hmCe hm1
                      sym =>
                        fsteps
                        tactic =>
                          refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                          unfold KernelMem EnvAt DiagAt; framecalc
                  · tactic =>
                      -- `ce.val_raw == 0` -> `ok(e)`
                      have hv0 : ce.val_raw = 0#64 := by assumption
                      have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = false := by
                        simp [hv0]
                      have hRes1 := hide_elim hRes
                      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hRes1
                      rw [← hRes1]
                      refine ⟨rfl, rfl, rfl, ?_⟩
                      dsimp only [okRes, d1, dOn]; unfold KernelMem EnvAt DiagAt; framecalc
                  · tactic =>
                      -- `ce.m_tag != 1` -> `ok(e)`
                      have hndef : ce.m_tag ≠ 1#8 := bv8_setWidth32_ne (by decide) (by assumption)
                      have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = false := by
                        simp [hndef]
                      have hRes1 := hide_elim hRes
                      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hRes1
                      rw [← hRes1]
                      refine ⟨rfl, rfl, rfl, ?_⟩
                      dsimp only [okRes, d1, dOn]; unfold KernelMem EnvAt DiagAt; framecalc
          · tactic =>
              -- Case 4.2: `nd.m_tag == NODE_TAG_LET (8)` -> `infer_type`, `is_def_eq`, zeta `whnf`
              have htag : nd.m_tag = 8#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hRes1 := hide_elim hRes; clear hRes
              simp only [htag, beq_self_eq_true, ↓reduceIte,
                show (8#8 == 4#8) = false by decide, Bool.false_eq_true] at hRes1
              rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
              refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                  (inferType cs nodes ls nd.a1 d1 f'),
                X, hInfer f' hfk' (pEnv, pLctx, nd.a1, fuel - 1#64, pDiag, ()) _ _ X
                  ⟨by omega, env, cs, nodes, lctx, ls, d1, R, hEnvWf, hLctxWf, hm1,
                   fun _ _ h => by simpa only [hfSub] using h⟩,
                ?_, fun _ _ _ _ h => h⟩
              intro r1 m2 hr1
              have hm2U := kernelMem_unpack hr1.2.2.2
              cases hok1 : r1.1 with
              | false =>
                have hrf : (inferType cs nodes ls nd.a1 d1 f').1.1 = false := by
                  rw [← hr1.1, hok1]
                rw [tryKRes_false hrf] at hRes1
                have hRes := hide_intro hRes1; clear hRes1 hmNd
                sym =>
                  fsteps
                  tactic =>
                    rw [← hide_elim hRes]
                    refine ⟨rfl, rfl, hr1.2.2.1, ?_⟩
                    unfold KernelMem EnvAt DiagAt propErr; framecalc
              | true =>
                have hrt : (inferType cs nodes ls nd.a1 d1 f').1.1 = true := by
                  rw [← hr1.1, hok1]
                rw [tryKRes_true hrt, ← hr1.2.1] at hRes1
                let d2 := (inferType cs nodes ls nd.a1 d1 f').2
                have hm2 : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d2 R m2 := hr1.2.2.2
                have hRes := hide_intro hRes1; clear hRes1 hmNd
                refine wp_focus_node hEnvWf hlt hm2 fun _ RestN2 hmNd2 => ?_
                rw [hndEq] at hmNd2
                sym =>
                  fsteps
                  tactic =>
                    have hRes1 := hide_elim hRes; clear hRes
                    rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                    refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                        (isDefEq cs nodes ls r1.2.1 nd.a0 d2 f'),
                      X, hDefEq f' hfk' (pEnv, pLctx, r1.2.1, nd.a0, fuel - 1#64, pDiag, ()) m2 _ X
                        ⟨by omega, env, cs, nodes, lctx, ls, d2, R, hEnvWf, hLctxWf, hm2,
                         fun _ _ h => by simpa only [hfSub] using h⟩,
                      ?_, fun _ _ _ _ h => h⟩
                    intro r2 m3 hr2
                    have hm3U := kernelMem_unpack hr2.2.2.2
                    cases hok2 : r2.1 with
                    | false =>
                      have hrf2 : (isDefEq cs nodes ls r1.2.1 nd.a0 d2 f').1.1 = false := by
                        rw [← hr2.1, hok2]
                      rw [tryKRes_false hrf2] at hRes1
                      have hRes := hide_intro hRes1; clear hRes1 hmNd2 hm2U
                      sym =>
                        fsteps
                        tactic =>
                          rw [← hide_elim hRes]
                          refine ⟨rfl, rfl, hr2.2.2.1, ?_⟩
                          unfold KernelMem EnvAt DiagAt propErr; framecalc
                    | true =>
                      have hrt2 : (isDefEq cs nodes ls r1.2.1 nd.a0 d2 f').1.1 = true := by
                        rw [← hr2.1, hok2]
                      rw [tryKRes_true hrt2, ← hr2.2.1] at hRes1
                      let d3 := (isDefEq cs nodes ls r1.2.1 nd.a0 d2 f').2
                      have hm3 : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d3 R m3 :=
                        hr2.2.2.2
                      have hRes := hide_intro hRes1; clear hRes1 hmNd2 hm2U
                      refine wp_focus_node hEnvWf hlt hm3 fun _ RestN3 hmNd3 => ?_
                      rw [hndEq] at hmNd3
                      sym =>
                        fsteps
                        · tactic =>
                            have heq0 : r2.2.1 = 0#64 := by assumption
                            have hRes1 := hide_elim hRes
                            simp only [heq0, beq_self_eq_true, ↓reduceIte, errRes] at hRes1
                            clear hmNd3 hm3
                            sym =>
                              fsteps
                              tactic =>
                                rw [← hRes1]
                                refine ⟨rfl, rfl, rfl, ?_⟩
                                unfold KernelMem EnvAt DiagAt; framecalc
                        · tactic =>
                            have hne0 : r2.2.1 ≠ 0#64 := by assumption
                            have hbf : (r2.2.1 == 0#64) = false := beq_false_of_ne hne0
                            have hred : nd.a1 = instantiateBVar0Spec nd.a2 nd.a1 := by
                              have hb : nd.a2 = 1#64 := by assumption
                              simp [instantiateBVar0Spec, hb]
                            have hRes1 := hide_elim hRes
                            simp only [hbf, Bool.false_eq_true, ↓reduceIte, ← hred] at hRes1
                            rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                            refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                              X, hWhnf f' hfk' (pEnv, pLctx, nd.a1, fuel - 1#64, pDiag, ()) m3 _ X
                                ⟨by omega, env, cs, nodes, lctx, ls, d3, R,
                                 hEnvWf, hLctxWf, hm3,
                                 fun _ _ h => by simpa only [hfSub, d3, hRes1] using h⟩,
                              ?_, fun _ _ _ _ h => h⟩
                            intro rW mW hrW
                            have hmWU := kernelMem_unpack hrW.2.2.2
                            clear hRes1 hmNd3 hm3U
                            sym =>
                              fsteps
                              tactic =>
                                refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                                unfold KernelMem EnvAt DiagAt; framecalc
                        · tactic =>
                            have hne0 : r2.2.1 ≠ 0#64 := by assumption
                            have hbf : (r2.2.1 == 0#64) = false := beq_false_of_ne hne0
                            have hred : nd.a2 = instantiateBVar0Spec nd.a2 nd.a1 := by
                              have hb : nd.a2 ≠ 1#64 := by assumption
                              simp [instantiateBVar0Spec, hb]
                            have hRes1 := hide_elim hRes
                            simp only [hbf, Bool.false_eq_true, ↓reduceIte, ← hred] at hRes1
                            rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                            refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                              X, hWhnf f' hfk' (pEnv, pLctx, nd.a2, fuel - 1#64, pDiag, ()) m3 _ X
                                ⟨by omega, env, cs, nodes, lctx, ls, d3, R,
                                 hEnvWf, hLctxWf, hm3,
                                 fun _ _ h => by simpa only [hfSub, d3, hRes1] using h⟩,
                              ?_, fun _ _ _ _ h => h⟩
                            intro rW mW hrW
                            have hmWU := kernelMem_unpack hrW.2.2.2
                            clear hRes1 hmNd3 hm3U
                            sym =>
                              fsteps
                              tactic =>
                                refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                                unfold KernelMem EnvAt DiagAt; framecalc
          · tactic =>
              -- Case 4.3: `nd.m_tag == NODE_TAG_APP (5)` -> `whnf(nd.a0)`, beta if `LAM`
              have htag : nd.m_tag = 5#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hRes1 := hide_elim hRes; clear hRes
              simp only [htag, beq_self_eq_true, ↓reduceIte,
                show (5#8 == 4#8) = false by decide,
                show (5#8 == 8#8) = false by decide, Bool.false_eq_true] at hRes1
              rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
              refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                  (whnf cs nodes ls nd.a0 d1 f'),
                X, hWhnf f' hfk' (pEnv, pLctx, nd.a0, fuel - 1#64, pDiag, ()) _ _ X
                  ⟨by omega, env, cs, nodes, lctx, ls, d1, R, hEnvWf, hLctxWf, hm1,
                   fun _ _ h => by simpa only [hfSub] using h⟩,
                ?_, fun _ _ _ _ h => h⟩
              intro r1 m2 hr1
              have hm2U := kernelMem_unpack hr1.2.2.2
              cases hok1 : r1.1 with
              | false =>
                have hrf : (whnf cs nodes ls nd.a0 d1 f').1.1 = false := by
                  rw [← hr1.1, hok1]
                rw [tryKRes_false hrf] at hRes1
                have hRes := hide_intro hRes1; clear hRes1 hmNd
                sym =>
                  fsteps
                  tactic =>
                    rw [← hide_elim hRes]
                    refine ⟨rfl, rfl, hr1.2.2.1, ?_⟩
                    unfold KernelMem EnvAt DiagAt propErr; framecalc
              | true =>
                have hrt : (whnf cs nodes ls nd.a0 d1 f').1.1 = true := by
                  rw [← hr1.1, hok1]
                rw [tryKRes_true hrt, ← hr1.2.1] at hRes1
                let d2 := (whnf cs nodes ls nd.a0 d1 f').2
                have hm2 : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d2 R m2 := hr1.2.2.2
                have hRes := hide_intro hRes1; clear hRes1 hmNd
                -- Instantiate the shared `group` join block `J0 () := return ok(e)` cleanly!
                rw [wp]; dsimp only [Arg.val]
                refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                rw [wp]
                intro ⟨JOk, ⟨⟩⟩ ⟨hJOk, _⟩
                have hRetOk : Hide (okRes e d2 = resSpec) → JOk () m2 := by
                  intro hOk
                  refine hJOk () m2 ?_
                  clear hm2
                  sym =>
                    fsteps
                    tactic =>
                      rw [← hide_elim hOk]
                      refine ⟨rfl, rfl, rfl, ?_⟩
                      unfold KernelMem EnvAt DiagAt okRes; framecalc
                sym =>
                  fsteps
                  · tactic =>
                      have hfnNdB : isNode r1.2.1 = true :=
                        (isNode_true_iff r1.2.1).mpr ⟨by assumption, by assumption⟩
                      have hfnLt : nodeIdx r1.2.1 < nodes.length :=
                        nodeIdx_lt_of_lt hEnvWf.2.1 (by assumption)
                      have hfnGn : getNode? nodes r1.2.1 = some nodes[nodeIdx r1.2.1] :=
                        getNode?_eq_some hfnNdB hfnLt
                      have hRes1 := hide_elim hRes; clear hRes
                      simp only [hfnGn] at hRes1
                      refine wp_focus_node hEnvWf hfnLt hm2 fun _ RestFn hmFnNd => ?_
                      generalize hfnEq : nodes[nodeIdx r1.2.1] = fnNd at hmFnNd hRes1
                      have hRes := hide_intro hRes1; clear hRes1
                      sym =>
                        fsteps
                        · tactic =>
                            have hlam : fnNd.m_tag = 6#8 :=
                              bv8_setWidth32_eq (by decide) (by assumption)
                            have hRes1 := hide_elim hRes; clear hRes
                            simp only [hlam, beq_self_eq_true, ↓reduceIte] at hRes1
                            have hRes := hide_intro hRes1; clear hRes1
                            refine wp_focus_node hEnvWf hlt hm2 fun _ RestN2 hmNd2 => ?_
                            rw [hndEq] at hmNd2
                            sym =>
                              fsteps
                              · tactic =>
                                  have hred : nd.a1 = instantiateBVar0Spec fnNd.a1 nd.a1 := by
                                    have hb : fnNd.a1 = 1#64 := by assumption
                                    simp [instantiateBVar0Spec, hb]
                                  have hRes1 := hide_elim hRes
                                  rw [← hred] at hRes1
                                  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                                  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                                    X, hWhnf f' hfk' (pEnv, pLctx, nd.a1, fuel - 1#64, pDiag, ())
                                      m2 _ X
                                      ⟨by omega, env, cs, nodes, lctx, ls, d2, R,
                                       hEnvWf, hLctxWf, hm2,
                                       fun _ _ h => by simpa only [hfSub, d2, hRes1] using h⟩,
                                    ?_, fun _ _ _ _ h => h⟩
                                  intro rW mW hrW
                                  have hmWU := kernelMem_unpack hrW.2.2.2
                                  clear hRes1 hmFnNd hmNd2 hm2U
                                  sym =>
                                    fsteps
                                    tactic =>
                                      refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                                      unfold KernelMem EnvAt DiagAt; framecalc
                              · tactic =>
                                  have hred : fnNd.a1 = instantiateBVar0Spec fnNd.a1 nd.a1 := by
                                    have hb : fnNd.a1 ≠ 1#64 := by assumption
                                    simp [instantiateBVar0Spec, hb]
                                  have hRes1 := hide_elim hRes
                                  rw [← hred] at hRes1
                                  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                                  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
                                    X, hWhnf f' hfk' (pEnv, pLctx, fnNd.a1, fuel - 1#64, pDiag, ())
                                      m2 _ X
                                      ⟨by omega, env, cs, nodes, lctx, ls, d2, R,
                                       hEnvWf, hLctxWf, hm2,
                                       fun _ _ h => by simpa only [hfSub, d2, hRes1] using h⟩,
                                    ?_, fun _ _ _ _ h => h⟩
                                  intro rW mW hrW
                                  have hmWU := kernelMem_unpack hrW.2.2.2
                                  clear hRes1 hmFnNd hmNd2 hm2U
                                  sym =>
                                    fsteps
                                    tactic =>
                                      refine ⟨hrW.1, hrW.2.1, hrW.2.2.1, ?_⟩
                                      unfold KernelMem EnvAt DiagAt; framecalc
                        · tactic =>
                            have hnlam : fnNd.m_tag ≠ 6#8 :=
                              bv8_setWidth32_ne (by decide) (by assumption)
                            have hbf : (fnNd.m_tag == 6#8) = false := beq_false_of_ne hnlam
                            have hRes1 := hide_elim hRes
                            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hRes1
                            exact hide_intro hRes1
                  · tactic =>
                      have hge : nodes.length ≤ nodeIdx r1.2.1 :=
                        nodeIdx_ge_of_not_lt hEnvWf.2.1 (by assumption)
                      have hRes1 := hide_elim hRes
                      simp only [getNode?_eq_none_of_ge hge] at hRes1
                      exact hide_intro hRes1
                  · tactic =>
                      have hnf : isNode r1.2.1 = false :=
                        (isNode_false_iff r1.2.1).mpr (Or.inr (by assumption))
                      have hRes1 := hide_elim hRes
                      simp only [getNode?_eq_none_of_false hnf] at hRes1
                      exact hide_intro hRes1
                  · tactic =>
                      have hnf : isNode r1.2.1 = false :=
                        (isNode_false_iff r1.2.1).mpr (Or.inl (by assumption))
                      have hRes1 := hide_elim hRes
                      simp only [getNode?_eq_none_of_false hnf] at hRes1
                      exact hide_intro hRes1
          · tactic =>
              have htag : nd.m_tag = 6#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hRes1 := hide_elim hRes
              simp only [htag,
                show (6#8 == 4#8) = false by decide,
                show (6#8 == 8#8) = false by decide,
                show (6#8 == 5#8) = false by decide,
                show (6#8 == 6#8 || 6#8 == 7#8) = true by decide,
                Bool.false_eq_true, ↓reduceIte, okRes] at hRes1
              rw [← hRes1]
              refine ⟨rfl, rfl, rfl, ?_⟩
              dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
          · tactic =>
              have htag : nd.m_tag = 7#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hRes1 := hide_elim hRes
              simp only [htag,
                show (7#8 == 4#8) = false by decide,
                show (7#8 == 8#8) = false by decide,
                show (7#8 == 5#8) = false by decide,
                show (7#8 == 6#8 || 7#8 == 7#8) = true by decide,
                Bool.false_eq_true, ↓reduceIte, okRes] at hRes1
              rw [← hRes1]
              refine ⟨rfl, rfl, rfl, ?_⟩
              dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
          · tactic =>
              have h4 : (nd.m_tag == 4#8) = false :=
                beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
              have h8 : (nd.m_tag == 8#8) = false :=
                beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
              have h5 : (nd.m_tag == 5#8) = false :=
                beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
              have h6 : (nd.m_tag == 6#8) = false :=
                beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
              have h7 : (nd.m_tag == 7#8) = false :=
                beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
              have hRes1 := hide_elim hRes
              simp only [h4, h8, h5, h6, h7, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                errRes] at hRes1
              rw [← hRes1]
              refine ⟨rfl, rfl, rfl, ?_⟩
              dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
    · tactic =>
        have hfnz : fuel ≠ 0#64 := by assumption
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero hfnz
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hndF : isNode e = false := (isNode_false_iff e).mpr (Or.inr (by assumption))
        have hgn : getNode? nodes e = none := getNode?_eq_none_of_false hndF
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, errRes] at hRes'
        rw [← hRes']
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
    · tactic =>
        have hfnz : fuel ≠ 0#64 := by assumption
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero hfnz
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hndF : isNode e = false := (isNode_false_iff e).mpr (Or.inl (by assumption))
        have hgn : getNode? nodes e = none := getNode?_eq_none_of_false hndF
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, errRes] at hRes'
        rw [← hRes']
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc

/-! ## Step Lemma 2: `is_def_eq_step_wp` -/

/-- Polymorphic-`Γ` inductive WP step lemma for `lean__is_def_eq` at fuel budget `k`. -/
public theorem is_def_eq_step_wp (Γ : Env) (k : Nat)
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, IsDefEqSpec k xs m Q X → Func.wp Γ lean__is_def_eq_body xs m Q X := by
  rintro ⟨pEnv, pLctx, a, b, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ0⟩
  let dOn : lean__Diagnostics := { diag with enabled := 1#32 }
  have hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag diag.enabled R
        (isDefEq cs nodes ls a b dOn fuel.toNat) r m' → Q r m' :=
    fun r m' h => hQ0 r m'
      (raiiPost_to_kResPost (isDefEq_enabled_shift cs nodes ls a b diag 1#32 fuel.toNat) h)
  generalize hRes0 : isDefEq cs nodes ls a b dOn fuel.toNat = resSpec at hQ
  have hRes : Hide (isDefEq cs nodes ls a b dOn fuel.toNat = resSpec) := hide_intro hRes0
  clear hRes0
  have hmUnpack := kernelMem_unpack hm
  clear hm hQ0
  dsimp only [Func.wp, lean__is_def_eq_body]
  sym =>
    fsteps
    · tactic =>
        have hf0 : fuel = 0#64 := by assumption
        subst hf0
        have hRes' := hide_elim hRes
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [h0] at hRes'; unfold isDefEq errRes at hRes'
        rw [← hRes']
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
    · tactic =>
        have hfnz : fuel ≠ 0#64 := by assumption
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero hfnz
        have hab : a = b := by assumption
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold isDefEq at hRes'
        simp only [hab, beq_self_eq_true, ↓reduceIte, okRes] at hRes'
        rw [← hRes']
        refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only [dOn]; unfold KernelMem EnvAt DiagAt; framecalc
    · tactic =>
        -- Branch 2: `a != b` -> `whnf(a)`, `whnf(b)`, structural + proof irrelevance
        have hfnz : fuel ≠ 0#64 := by assumption
        obtain ⟨f', hf', hfSub⟩ := fuel_succ_of_ne_zero hfnz
        have hfk' : f' < k := by omega
        have hne : a ≠ b := by assumption
        have hbf : (a == b) = false := beq_false_of_ne hne
        let d1 : lean__Diagnostics := { dOn with checks := diag.checks + 1#32 }
        have hRes1 := hide_elim hRes; clear hRes
        rw [hf'] at hRes1; unfold isDefEq at hRes1
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hRes1
        -- Call 1: `TRY(auto wa, whnf(env, lctx, a, fuel - 1, diag))`
        rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
        refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
            (whnf cs nodes ls a d1 f'),
          X, hWhnf f' hfk' (pEnv, pLctx, a, fuel - 1#64, pDiag, ()) _ _ X
            ⟨by omega, env, cs, nodes, lctx, ls, d1, R, hEnvWf, hLctxWf,
             by unfold KernelMem EnvAt DiagAt; dsimp only [d1, dOn]; framecalc,
             fun _ _ h => by simpa only [hfSub] using h⟩,
          ?_, fun _ _ _ _ h => h⟩
        intro r1 m2 hr1
        have hm2U := kernelMem_unpack hr1.2.2.2
        cases hok1 : r1.1 with
        | false =>
          have hrf : (whnf cs nodes ls a d1 f').1.1 = false := by rw [← hr1.1, hok1]
          rw [tryKRes_false hrf] at hRes1
          have hRes := hide_intro hRes1; clear hRes1
          sym =>
            fsteps
            tactic =>
              rw [← hide_elim hRes]
              refine ⟨rfl, rfl, hr1.2.2.1, ?_⟩
              unfold KernelMem EnvAt DiagAt propErr; framecalc
        | true =>
          have hrt : (whnf cs nodes ls a d1 f').1.1 = true := by rw [← hr1.1, hok1]
          rw [tryKRes_true hrt, ← hr1.2.1] at hRes1
          let d2 := (whnf cs nodes ls a d1 f').2
          have hm2 : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d2 R m2 := hr1.2.2.2
          have hRes := hide_intro hRes1; clear hRes1
          sym =>
            fsteps
            tactic =>
              -- Call 2: `TRY(auto wb, whnf(env, lctx, b, fuel - 1, diag))`
              have hRes1 := hide_elim hRes; clear hRes
              rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
              refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                  (whnf cs nodes ls b d2 f'),
                X, hWhnf f' hfk' (pEnv, pLctx, b, fuel - 1#64, pDiag, ()) m2 _ X
                  ⟨by omega, env, cs, nodes, lctx, ls, d2, R, hEnvWf, hLctxWf, hm2,
                   fun _ _ h => by simpa only [hfSub, d2] using h⟩,
                ?_, fun _ _ _ _ h => h⟩
              intro r2 m3 hr2
              have hm3U := kernelMem_unpack hr2.2.2.2
              cases hok2 : r2.1 with
              | false =>
                have hrf2 : (whnf cs nodes ls b d2 f').1.1 = false := by rw [← hr2.1, hok2]
                rw [tryKRes_false hrf2] at hRes1
                have hRes := hide_intro hRes1; clear hRes1 hm2 hm2U
                sym =>
                  fsteps
                  tactic =>
                    rw [← hide_elim hRes]
                    refine ⟨rfl, rfl, hr2.2.2.1, ?_⟩
                    unfold KernelMem EnvAt DiagAt propErr; framecalc
              | true =>
                have hrt2 : (whnf cs nodes ls b d2 f').1.1 = true := by rw [← hr2.1, hok2]
                rw [tryKRes_true hrt2, ← hr2.2.1] at hRes1
                let d3 := (whnf cs nodes ls b d2 f').2
                have hm3 : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d3 R m3 := hr2.2.2.2
                have hRes := hide_intro hRes1; clear hRes1 hm2 hm2U
                -- Step `jnz true` + `ceql wa wb` cleanly without entering `Expr.group`!
                rw [wp]; dsimp only [Arg.val]
                refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                rw [wp]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, Prod.fst]
                rw [wp]; dsimp only [Arg.val]
                refine ⟨fun hEq => ?_, fun hNe => ?_⟩
                · -- `wa == wb` -> `ok(1)`
                  have hwab : r1.2.1 = r2.2.1 := of_decide_eq_true hEq
                  have hRes1 := hide_elim hRes
                  simp only [hwab, beq_self_eq_true, ↓reduceIte, okRes] at hRes1
                  clear hm3
                  sym =>
                    fsteps
                    tactic =>
                      rw [← hRes1]
                      refine ⟨rfl, rfl, rfl, ?_⟩
                      unfold KernelMem EnvAt DiagAt; framecalc
                · -- `wa != wb`: structural check + shared `group` join for `proofIrrelStep`!
                  have hwn : r1.2.1 ≠ r2.2.1 := of_decide_eq_false hNe
                  have hbfw : (r1.2.1 == r2.2.1) = false := beq_false_of_ne hwn
                  have hRes1 := hide_elim hRes; clear hRes
                  simp only [hbfw, Bool.false_eq_true, ↓reduceIte] at hRes1
                  have hRes := hide_intro hRes1; clear hRes1
                  rw [wp]
                  intro ⟨JPI, ⟨⟩⟩ ⟨hJPI, _⟩
                  have hRunPI : ∀ (dJ : lean__Diagnostics) (mJ : Mem 64),
                      KernelMem pEnv env cs nodes pLctx lctx ls pDiag dJ R mJ →
                      Hide (proofIrrelStep
                        (fun x dx => inferType cs nodes ls x dx f')
                        (fun x dx => whnf cs nodes ls x dx f')
                        (fun x y dx => isDefEq cs nodes ls x y dx f')
                        r1.2.1 r2.2.1 dJ = resSpec) →
                      JPI () mJ := by
                        intro dJ mJ hmJ hPi
                        refine hJPI () mJ ?_
                        have hmJU := kernelMem_unpack hmJ
                        have hPi1 := hide_elim hPi; clear hPi
                        unfold proofIrrelStep at hPi1
                        -- Step PI.1: `TRY(auto ta, infer_type(wa))`
                        sym =>
                          fsteps
                          tactic =>
                            rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                            refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                                (inferType cs nodes ls r1.2.1 dJ f'),
                              X, hInfer f' hfk' (pEnv, pLctx, r1.2.1, fuel - 1#64, pDiag, ()) mJ _ X
                                ⟨by omega, env, cs, nodes, lctx, ls, dJ, R, hEnvWf, hLctxWf, hmJ,
                                 fun _ _ h => by simpa only [hfSub] using h⟩,
                              ?_, fun _ _ _ _ h => h⟩
                            intro rTa mTa hrTa
                            have hmTaU := kernelMem_unpack hrTa.2.2.2
                            cases hokTa : rTa.1 with
                            | false =>
                              have hrf := show (inferType cs nodes ls r1.2.1 dJ f').1.1 = false by
                                rw [← hrTa.1, hokTa]
                              rw [tryKRes_false hrf] at hPi1
                              have hPiH := hide_intro hPi1; clear hPi1 hmJ hmJU
                              sym =>
                                fsteps
                                tactic =>
                                  rw [← hide_elim hPiH]
                                  refine ⟨rfl, rfl, hrTa.2.2.1, ?_⟩
                                  unfold KernelMem EnvAt DiagAt propErr; framecalc
                            | true =>
                              have hrt := show (inferType cs nodes ls r1.2.1 dJ f').1.1 = true by
                                rw [← hrTa.1, hokTa]
                              rw [tryKRes_true hrt, ← hrTa.2.1] at hPi1
                              let dTa := (inferType cs nodes ls r1.2.1 dJ f').2
                              have hmTa : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dTa R mTa :=
                                hrTa.2.2.2
                              have hPiH := hide_intro hPi1; clear hPi1 hmJ hmJU
                              sym =>
                                fsteps
                                tactic =>
                                  -- Step PI.2: `TRY(auto sa, infer_type(ta))`
                                  have hPi1 := hide_elim hPiH; clear hPiH
                                  rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                                  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                                      (inferType cs nodes ls rTa.2.1 dTa f'),
                                    X, hInfer f' hfk' (pEnv, pLctx, rTa.2.1, fuel - 1#64, pDiag, ())
                                      mTa _ X
                                      ⟨by omega, env, cs, nodes, lctx, ls, dTa, R, hEnvWf, hLctxWf,
                                       hmTa, fun _ _ h => by simpa only [hfSub, dTa] using h⟩,
                                    ?_, fun _ _ _ _ h => h⟩
                                  intro rSa mSa hrSa
                                  have hmSaU := kernelMem_unpack hrSa.2.2.2
                                  cases hokSa : rSa.1 with
                                  | false =>
                                    have hrf := show (inferType cs nodes ls rTa.2.1 dTa f').1.1 =
                                        false by rw [← hrSa.1, hokSa]
                                    rw [tryKRes_false hrf] at hPi1
                                    have hPiH := hide_intro hPi1; clear hPi1 hmTa hmTaU
                                    sym =>
                                      fsteps
                                      tactic =>
                                        rw [← hide_elim hPiH]
                                        refine ⟨rfl, rfl, hrSa.2.2.1, ?_⟩
                                        unfold KernelMem EnvAt DiagAt propErr; framecalc
                                  | true =>
                                    have hrt := show (inferType cs nodes ls rTa.2.1 dTa f').1.1 =
                                        true by rw [← hrSa.1, hokSa]
                                    rw [tryKRes_true hrt, ← hrSa.2.1] at hPi1
                                    let dSa := (inferType cs nodes ls rTa.2.1 dTa f').2
                                    have hmSa : KernelMem pEnv env cs nodes pLctx lctx ls pDiag
                                        dSa R mSa := hrSa.2.2.2
                                    have hPiH := hide_intro hPi1; clear hPi1 hmTa hmTaU
                                    sym =>
                                      fsteps
                                      tactic =>
                                        -- Step PI.3: `TRY(auto sa_w, whnf(sa))`
                                        have hPi1 := hide_elim hPiH; clear hPiH
                                        rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                                        refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
                                            (whnf cs nodes ls rSa.2.1 dSa f'),
                                          X, hWhnf f' hfk'
                                            (pEnv, pLctx, rSa.2.1, fuel - 1#64, pDiag, ()) mSa _ X
                                            ⟨by omega, env, cs, nodes, lctx, ls, dSa, R,
                                             hEnvWf, hLctxWf, hmSa,
                                             fun _ _ h => by simpa only [hfSub, dSa] using h⟩,
                                          ?_, fun _ _ _ _ h => h⟩
                                        intro rSw mSw hrSw
                                        have hmSwU := kernelMem_unpack hrSw.2.2.2
                                        cases hokSw : rSw.1 with
                                        | false =>
                                          have hrf := show (whnf cs nodes ls rSa.2.1 dSa f').1.1 =
                                              false by rw [← hrSw.1, hokSw]
                                          rw [tryKRes_false hrf] at hPi1
                                          have hPiH := hide_intro hPi1; clear hPi1 hmSa hmSaU
                                          sym =>
                                            fsteps
                                            tactic =>
                                              rw [← hide_elim hPiH]
                                              refine ⟨rfl, rfl, hrSw.2.2.1, ?_⟩
                                              unfold KernelMem EnvAt DiagAt propErr; framecalc
                                        | true =>
                                          have hrt := show (whnf cs nodes ls rSa.2.1 dSa f').1.1 =
                                              true by rw [← hrSw.1, hokSw]
                                          rw [tryKRes_true hrt, ← hrSw.2.1] at hPi1
                                          let dSw := (whnf cs nodes ls rSa.2.1 dSa f').2
                                          have hmSw : KernelMem pEnv env cs nodes pLctx lctx ls
                                              pDiag dSw R mSw := hrSw.2.2.2
                                          have hPiH := hide_intro hPi1; clear hPi1 hmSa hmSaU
                                          sym =>
                                            fsteps
                                            · tactic =>
                                                -- `sa_w == Sort 0` -> `TRY(tb, infer_type(wb))`, `is_def_eq(ta, tb)`
                                                have hsz : rSw.2.1 = sortZero := by
                                                  have hc : rSw.2.1 =
                                                      (1#64 ||| 3#64 <<< (1#64 : BitVec 64)) |||
                                                      (0#64 &&& 16777215#64) <<< (4#64 : BitVec 64) :=
                                                    by assumption
                                                  have h7 : ((1#64 ||| 3#64 <<< (1#64 : BitVec 64)) |||
                                                      (0#64 &&& 16777215#64) <<< (4#64 : BitVec 64) :
                                                      BitVec 64) = sortZero := by decide
                                                  rw [hc, h7]
                                                have hPi1 := hide_elim hPiH; clear hPiH
                                                simp only [hsz, beq_self_eq_true, ↓reduceIte] at hPi1
                                                rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                                                refine ⟨KResPost pEnv env cs nodes pLctx lctx ls
                                                    pDiag R (inferType cs nodes ls r2.2.1 dSw f'),
                                                  X, hInfer f' hfk'
                                                    (pEnv, pLctx, r2.2.1, fuel - 1#64, pDiag, ())
                                                    mSw _ X
                                                    ⟨by omega, env, cs, nodes, lctx, ls, dSw, R,
                                                     hEnvWf, hLctxWf, hmSw,
                                                     fun _ _ h => by simpa only [hfSub, dSw] using h⟩,
                                                  ?_, fun _ _ _ _ h => h⟩
                                                intro rTb mTb hrTb
                                                have hmTbU := kernelMem_unpack hrTb.2.2.2
                                                cases hokTb : rTb.1 with
                                                | false =>
                                                  have hrf := show (inferType cs nodes ls r2.2.1
                                                      dSw f').1.1 = false by rw [← hrTb.1, hokTb]
                                                  rw [tryKRes_false hrf] at hPi1
                                                  have hPiH := hide_intro hPi1; clear hPi1 hmSw hmSwU
                                                  sym =>
                                                    fsteps
                                                    tactic =>
                                                      rw [← hide_elim hPiH]
                                                      refine ⟨rfl, rfl, hrTb.2.2.1, ?_⟩
                                                      unfold KernelMem EnvAt DiagAt propErr
                                                      framecalc
                                                | true =>
                                                  have hrt := show (inferType cs nodes ls r2.2.1
                                                      dSw f').1.1 = true by rw [← hrTb.1, hokTb]
                                                  rw [tryKRes_true hrt, ← hrTb.2.1] at hPi1
                                                  let dTb := (inferType cs nodes ls r2.2.1 dSw f').2
                                                  have hmTb : KernelMem pEnv env cs nodes pLctx
                                                      lctx ls pDiag dTb R mTb := hrTb.2.2.2
                                                  have hPiH := hide_intro hPi1; clear hPi1 hmSw hmSwU
                                                  sym =>
                                                    fsteps
                                                    tactic =>
                                                      have hPi1 := hide_elim hPiH
                                                      rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                                                      refine ⟨KResPost pEnv env cs nodes pLctx lctx ls
                                                          pDiag R resSpec,
                                                        X, hDefEq f' hfk'
                                                          (pEnv, pLctx, rTa.2.1, rTb.2.1,
                                                           fuel - 1#64, pDiag, ()) mTb _ X
                                                          ⟨by omega, env, cs, nodes, lctx, ls,
                                                           dTb, R, hEnvWf, hLctxWf, hmTb,
                                                           fun _ _ h => by
                                                             simpa only [hfSub, dTb, hPi1] using h⟩,
                                                        ?_, fun _ _ _ _ h => h⟩
                                                      intro rEq mEq hrEq
                                                      have hmEqU := kernelMem_unpack hrEq.2.2.2
                                                      clear hPi1 hmTb hmTbU
                                                      sym =>
                                                        fsteps
                                                        tactic =>
                                                          refine ⟨hrEq.1, hrEq.2.1, hrEq.2.2.1, ?_⟩
                                                          unfold KernelMem EnvAt DiagAt; framecalc
                                            · tactic =>
                                                -- `sa_w != Sort 0` -> `ok(0)`
                                                have hnsz : rSw.2.1 ≠ sortZero := by
                                                  have hc : rSw.2.1 ≠
                                                      (1#64 ||| 3#64 <<< (1#64 : BitVec 64)) |||
                                                      (0#64 &&& 16777215#64) <<< (4#64 : BitVec 64) :=
                                                    by assumption
                                                  have h7 : ((1#64 ||| 3#64 <<< (1#64 : BitVec 64)) |||
                                                      (0#64 &&& 16777215#64) <<< (4#64 : BitVec 64) :
                                                      BitVec 64) = sortZero := by decide
                                                  rwa [h7] at hc
                                                have hbf := beq_false_of_ne hnsz
                                                have hPi1 := hide_elim hPiH
                                                simp only [hbf, Bool.false_eq_true, ↓reduceIte,
                                                  okRes] at hPi1
                                                rw [← hPi1]
                                                refine ⟨rfl, rfl, rfl, ?_⟩
                                                unfold KernelMem EnvAt DiagAt; framecalc
                  -- Now dispatch the structural check (`wa`, `wb` nodes) into `ok(1)` or `hRunPI`!
                  rw [wp]
                  intro ⟨JWa, ⟨⟩⟩ ⟨hJWa, _⟩
                  have hWaFalse : isNode r1.2.1 = false → JWa (false, ()) m3 := by
                    intro hnf
                    refine hJWa (false, ()) m3 ?_
                    have hRes1 := hide_elim hRes
                    simp only [getNode?_eq_none_of_false hnf] at hRes1
                    sym =>
                      fsteps
                      tactic => exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                  have hWaTrue : isNode r1.2.1 = true → JWa (true, ()) m3 := by
                    intro hnt
                    refine hJWa (true, ()) m3 ?_
                    sym =>
                      fsteps
                      · tactic =>
                          -- Both `wa` and `wb` are valid nodes `na`, `nb`!
                          have hwaLt : nodeIdx r1.2.1 < nodes.length :=
                            nodeIdx_lt_of_lt hEnvWf.2.1 (by assumption)
                          have hwaGn : getNode? nodes r1.2.1 = some nodes[nodeIdx r1.2.1] :=
                            getNode?_eq_some hnt hwaLt
                          have hntB : isNode r2.2.1 = true :=
                            (isNode_true_iff r2.2.1).mpr ⟨by assumption, by assumption⟩
                          have hwbLt : nodeIdx r2.2.1 < nodes.length :=
                            nodeIdx_lt_of_lt hEnvWf.2.1 (by assumption)
                          have hwbGn : getNode? nodes r2.2.1 = some nodes[nodeIdx r2.2.1] :=
                            getNode?_eq_some hntB hwbLt
                          have hRes1 := hide_elim hRes; clear hRes
                          simp only [hwaGn, hwbGn] at hRes1
                          refine wp_focus_node hEnvWf hwaLt hm3 fun _ RestA hmNa => ?_
                          generalize hnaEq : nodes[nodeIdx r1.2.1] = na at hmNa hRes1
                          have hRes := hide_intro hRes1; clear hRes1
                          sym =>
                            fsteps
                            tactic =>
                              -- Loaded `na.m_tag`; now focus `nb` to load `nb.m_tag`
                              refine wp_focus_node hEnvWf hwbLt hm3 fun _ RestB hmNb => ?_
                              have hRes1 := hide_elim hRes; clear hRes
                              generalize hnbEq : nodes[nodeIdx r2.2.1] = nb at hmNb hRes1
                              have hRes := hide_intro hRes1; clear hRes1
                              clear hmNa
                              sym =>
                                fsteps
                                · tactic =>
                                    -- `na.m_tag == nb.m_tag`
                                    have htagEq : na.m_tag = nb.m_tag := by
                                      have hc : BitVec.setWidth 32 na.m_tag =
                                          BitVec.setWidth 32 nb.m_tag := by assumption
                                      have h1 := congrArg BitVec.toNat hc
                                      have ha : na.m_tag.toNat < 256 := na.m_tag.isLt
                                      have hb : nb.m_tag.toNat < 256 := nb.m_tag.isLt
                                      simp only [BitVec.toNat_setWidth] at h1
                                      rw [Nat.mod_eq_of_lt (by omega),
                                        Nat.mod_eq_of_lt (by omega)] at h1
                                      exact BitVec.eq_of_toNat_eq h1
                                    have hRes1 := hide_elim hRes; clear hRes
                                    simp only [← htagEq, beq_self_eq_true, ↓reduceIte] at hRes1
                                    have hRes := hide_intro hRes1; clear hRes1
                                    clear hmNb
                                    refine wp_focus_node hEnvWf hwaLt hm3 fun _ _ hmNaTag => ?_
                                    rw [hnaEq] at hmNaTag
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          -- `na.m_tag == NODE_TAG_CONST (4)`
                                          have h4 : na.m_tag = 4#8 :=
                                            bv8_setWidth32_eq (by decide) (by assumption)
                                          have hRes1 := hide_elim hRes; clear hRes
                                          simp only [h4, beq_self_eq_true, ↓reduceIte] at hRes1
                                          have hRes := hide_intro hRes1; clear hRes1
                                          clear hmNaTag
                                          refine wp_focus_node hEnvWf hwaLt hm3 fun _ _ hmNa2 => ?_
                                          rw [hnaEq] at hmNa2
                                          sym =>
                                            fsteps
                                            tactic =>
                                              clear hmNa2
                                              refine wp_focus_node hEnvWf hwbLt hm3 fun _ _ hmNb2 => ?_
                                              rw [hnbEq] at hmNb2
                                              sym =>
                                                fsteps
                                                · tactic =>
                                                    have ha0 : na.a0 = nb.a0 := by assumption
                                                    clear hmNb2
                                                    refine wp_focus_node hEnvWf hwaLt hm3 fun _ _ hmNa3 => ?_
                                                    rw [hnaEq] at hmNa3
                                                    sym =>
                                                      fsteps
                                                      tactic =>
                                                        clear hmNa3
                                                        refine wp_focus_node hEnvWf hwbLt hm3 fun _ _ hmNb3 => ?_
                                                        rw [hnbEq] at hmNb3
                                                        sym =>
                                                          fsteps
                                                          · tactic =>
                                                              have ha1 : na.a1 = nb.a1 := by assumption
                                                              have hRes1 := hide_elim hRes
                                                              simp only [ha0, ha1, beq_self_eq_true,
                                                                Bool.and_self, ↓reduceIte, okRes] at hRes1
                                                              clear hmNb3 hm3
                                                              sym =>
                                                                fsteps
                                                                tactic =>
                                                                  rw [← hRes1]
                                                                  refine ⟨rfl, rfl, rfl, ?_⟩
                                                                  unfold KernelMem EnvAt DiagAt; framecalc
                                                          · tactic =>
                                                              have ha1 : na.a1 ≠ nb.a1 := by assumption
                                                              have hbf1 := beq_false_of_ne ha1
                                                              have hRes1 := hide_elim hRes
                                                              simp only [hbf1, Bool.and_false,
                                                                Bool.false_eq_true, ↓reduceIte] at hRes1
                                                              exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                                                · tactic =>
                                                    have ha0 : na.a0 ≠ nb.a0 := by assumption
                                                    have hbf0 := beq_false_of_ne ha0
                                                    have hRes1 := hide_elim hRes
                                                    simp only [hbf0, Bool.false_and,
                                                      Bool.false_eq_true, ↓reduceIte] at hRes1
                                                    exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                                      · tactic =>
                                          -- `na.m_tag != 4`: shared `JElse` + `JStruct` for `5 || 7 || 6`
                                          have hn4 : (na.m_tag == 4#8) = false :=
                                            beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
                                          have hRes1 := hide_elim hRes; clear hRes
                                          simp only [hn4, Bool.false_eq_true, ↓reduceIte] at hRes1
                                          have hRes := hide_intro hRes1; clear hRes1
                                          rw [wp]
                                          intro ⟨JElse, ⟨⟩⟩ ⟨hJElse, _⟩
                                          have hGoPI : ∀ dJ mJ,
                                              KernelMem pEnv env cs nodes pLctx lctx ls pDiag dJ R mJ →
                                              Hide (proofIrrelStep
                                                (fun x dx => inferType cs nodes ls x dx f')
                                                (fun x dx => whnf cs nodes ls x dx f')
                                                (fun x y dx => isDefEq cs nodes ls x y dx f')
                                                r1.2.1 r2.2.1 dJ = resSpec) →
                                              JElse () mJ := by
                                            intro dJ mJ hmJ hPi
                                            refine hJElse () mJ ?_
                                            sym =>
                                              fsteps
                                              tactic => exact hRunPI dJ mJ hmJ hPi
                                          clear hJElse
                                          rw [wp]
                                          intro ⟨JStruct, ⟨⟩⟩ ⟨hJStruct, _⟩
                                          have hStructTrue :
                                              (na.m_tag == 5#8 || na.m_tag == 7#8 || na.m_tag == 6#8) = true →
                                              JStruct () m3 := by
                                            intro hntS
                                            refine hJStruct () m3 ?_
                                            have hRes1 := hide_elim hRes
                                            simp only [hntS, ↓reduceIte] at hRes1
                                            have hResS := hide_intro hRes1; clear hRes1
                                            sym =>
                                              fsteps
                                              tactic =>
                                                clear hmNaTag
                                                refine wp_focus_node hEnvWf hwbLt hm3 fun _ _ hmNb2 => ?_
                                                rw [hnbEq] at hmNb2
                                                sym =>
                                                  fsteps
                                                  tactic =>
                                                    have hRes1 := hide_elim hResS; clear hResS
                                                    rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                                                    refine ⟨KResPost pEnv env cs nodes pLctx lctx ls
                                                        pDiag R (isDefEq cs nodes ls na.a0 nb.a0 d3 f'),
                                                      X, hDefEq f' hfk'
                                                        (pEnv, pLctx, na.a0, nb.a0, fuel - 1#64, pDiag, ())
                                                        m3 _ X
                                                        ⟨by omega, env, cs, nodes, lctx, ls, d3, R,
                                                         hEnvWf, hLctxWf, hm3,
                                                         fun _ _ h => by simpa only [hfSub, d3] using h⟩,
                                                      ?_, fun _ _ _ _ h => h⟩
                                                    intro rEq0 m4 hrEq0
                                                    have hm4U := kernelMem_unpack hrEq0.2.2.2
                                                    cases hokEq0 : rEq0.1 with
                                                    | false =>
                                                      have hrf := show (isDefEq cs nodes ls na.a0 nb.a0 d3 f').1.1 =
                                                          false by rw [← hrEq0.1, hokEq0]
                                                      rw [tryKRes_false hrf] at hRes1
                                                      have hResH := hide_intro hRes1; clear hRes1 hmNb2 hm3 hm3U
                                                      sym =>
                                                        fsteps
                                                        tactic =>
                                                          rw [← hide_elim hResH]
                                                          refine ⟨rfl, rfl, hrEq0.2.2.1, ?_⟩
                                                          unfold KernelMem EnvAt DiagAt propErr; framecalc
                                                    | true =>
                                                      have hrt := show (isDefEq cs nodes ls na.a0 nb.a0 d3 f').1.1 =
                                                          true by rw [← hrEq0.1, hokEq0]
                                                      rw [tryKRes_true hrt, ← hrEq0.2.1] at hRes1
                                                      let d4 := (isDefEq cs nodes ls na.a0 nb.a0 d3 f').2
                                                      have hm4 : KernelMem pEnv env cs nodes pLctx lctx ls
                                                          pDiag d4 R m4 := hrEq0.2.2.2
                                                      have hResH := hide_intro hRes1; clear hRes1 hmNb2 hm3 hm3U
                                                      sym =>
                                                        fsteps
                                                        · tactic =>
                                                            have heq0Nz : rEq0.2.1 ≠ 0#64 := by assumption
                                                            have hRes1 := hide_elim hResH; clear hResH
                                                            have hbt : (rEq0.2.1 != 0#64) = true := by simp [heq0Nz]
                                                            simp only [hbt, ↓reduceIte] at hRes1
                                                            have hResH := hide_intro hRes1; clear hRes1
                                                            refine wp_focus_node hEnvWf hwaLt hm4 fun _ _ hmNa4 => ?_
                                                            rw [hnaEq] at hmNa4
                                                            sym =>
                                                              fsteps
                                                              tactic =>
                                                                clear hmNa4
                                                                refine wp_focus_node hEnvWf hwbLt hm4 fun _ _ hmNb4 => ?_
                                                                rw [hnbEq] at hmNb4
                                                                sym =>
                                                                  fsteps
                                                                  tactic =>
                                                                    have hRes1 := hide_elim hResH; clear hResH
                                                                    rw [wp]; dsimp only [vals, Arg.val, Prod.fst]
                                                                    refine ⟨KResPost pEnv env cs nodes pLctx lctx ls
                                                                        pDiag R (isDefEq cs nodes ls na.a1 nb.a1 d4 f'),
                                                                      X, hDefEq f' hfk'
                                                                        (pEnv, pLctx, na.a1, nb.a1, fuel - 1#64, pDiag, ())
                                                                        m4 _ X
                                                                        ⟨by omega, env, cs, nodes, lctx, ls, d4, R,
                                                                         hEnvWf, hLctxWf, hm4,
                                                                         fun _ _ h => by simpa only [hfSub, d4] using h⟩,
                                                                      ?_, fun _ _ _ _ h => h⟩
                                                                    intro rEq1 m5 hrEq1
                                                                    have hm5U := kernelMem_unpack hrEq1.2.2.2
                                                                    cases hokEq1 : rEq1.1 with
                                                                    | false =>
                                                                      have hrf := show (isDefEq cs nodes ls na.a1 nb.a1 d4 f').1.1 =
                                                                          false by rw [← hrEq1.1, hokEq1]
                                                                      rw [tryKRes_false hrf] at hRes1
                                                                      have hResF := hide_intro hRes1; clear hRes1 hmNb4 hm4 hm4U
                                                                      sym =>
                                                                        fsteps
                                                                        tactic =>
                                                                          rw [← hide_elim hResF]
                                                                          refine ⟨rfl, rfl, hrEq1.2.2.1, ?_⟩
                                                                          unfold KernelMem EnvAt DiagAt propErr; framecalc
                                                                    | true =>
                                                                      have hrt := show (isDefEq cs nodes ls na.a1 nb.a1 d4 f').1.1 =
                                                                          true by rw [← hrEq1.1, hokEq1]
                                                                      rw [tryKRes_true hrt, ← hrEq1.2.1] at hRes1
                                                                      let d5 := (isDefEq cs nodes ls na.a1 nb.a1 d4 f').2
                                                                      have hm5 : KernelMem pEnv env cs nodes pLctx lctx ls
                                                                          pDiag d5 R m5 := hrEq1.2.2.2
                                                                      have hResF := hide_intro hRes1; clear hRes1 hmNb4 hm4 hm4U
                                                                      sym =>
                                                                        fsteps
                                                                        · tactic =>
                                                                            have heq1Nz : rEq1.2.1 ≠ 0#64 := by assumption
                                                                            have hbt1 : (rEq1.2.1 != 0#64) = true := by simp [heq1Nz]
                                                                            have hRes1 := hide_elim hResF
                                                                            simp only [hbt1, ↓reduceIte, okRes] at hRes1
                                                                            rw [← hRes1]
                                                                            refine ⟨rfl, rfl, rfl, ?_⟩
                                                                            unfold KernelMem EnvAt DiagAt; framecalc
                                                                        · tactic =>
                                                                            have heq1Z : rEq1.2.1 = 0#64 := by assumption
                                                                            have hRes1 := hide_elim hResF
                                                                            simp only [heq1Z, bne_self_eq_false,
                                                                              Bool.false_eq_true, ↓reduceIte] at hRes1
                                                                            exact hGoPI d5 m5 hm5 (hide_intro hRes1)
                                                        · tactic =>
                                                            have heq0Z : rEq0.2.1 = 0#64 := by assumption
                                                            have hRes1 := hide_elim hResH
                                                            simp only [heq0Z, bne_self_eq_false,
                                                              Bool.false_eq_true, ↓reduceIte] at hRes1
                                                            exact hGoPI d4 m4 hm4 (hide_intro hRes1)
                                          clear hJStruct
                                          sym =>
                                            fsteps
                                            · tactic =>
                                                have h5 : na.m_tag = 5#8 := bv8_setWidth32_eq (by decide) (by assumption)
                                                simp [h5]
                                            · tactic =>
                                                have h7 : na.m_tag = 7#8 := bv8_setWidth32_eq (by decide) (by assumption)
                                                simp [h7]
                                            · tactic =>
                                                have h6 : na.m_tag = 6#8 := bv8_setWidth32_eq (by decide) (by assumption)
                                                simp [h6]
                                            · tactic =>
                                                have hn5 : (na.m_tag == 5#8) = false :=
                                                  beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
                                                have hn7 : (na.m_tag == 7#8) = false :=
                                                  beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
                                                have hn6 : (na.m_tag == 6#8) = false :=
                                                  beq_false_of_ne (bv8_setWidth32_ne (by decide) (by assumption))
                                                have hRes1 := hide_elim hRes
                                                simp only [hn5, hn7, hn6, Bool.or_self,
                                                  Bool.false_eq_true, ↓reduceIte] at hRes1
                                                exact hGoPI d3 m3 hm3 (hide_intro hRes1)
                                · tactic =>
                                    -- `na.m_tag != nb.m_tag`
                                    have htagNe : na.m_tag ≠ nb.m_tag := by
                                      intro h; apply (by assumption : BitVec.setWidth 32 na.m_tag ≠ BitVec.setWidth 32 nb.m_tag); rw [h]
                                    have hbf := beq_false_of_ne htagNe
                                    have hRes1 := hide_elim hRes
                                    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hRes1
                                    exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                      · tactic =>
                          -- `wb.node_idx() >= num_nodes`
                          have hwaLt : nodeIdx r1.2.1 < nodes.length :=
                            nodeIdx_lt_of_lt hEnvWf.2.1 (by assumption)
                          have hwaGn : getNode? nodes r1.2.1 = some nodes[nodeIdx r1.2.1] :=
                            getNode?_eq_some hnt hwaLt
                          have hgeB : nodes.length ≤ nodeIdx r2.2.1 :=
                            nodeIdx_ge_of_not_lt hEnvWf.2.1 (by assumption)
                          have hRes1 := hide_elim hRes
                          simp only [hwaGn, getNode?_eq_none_of_ge hgeB] at hRes1
                          exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                      · tactic =>
                          -- `(wb & 7) != 0`
                          have hwaLt : nodeIdx r1.2.1 < nodes.length :=
                            nodeIdx_lt_of_lt hEnvWf.2.1 (by assumption)
                          have hwaGn : getNode? nodes r1.2.1 = some nodes[nodeIdx r1.2.1] :=
                            getNode?_eq_some hnt hwaLt
                          have hnfB : isNode r2.2.1 = false :=
                            (isNode_false_iff r2.2.1).mpr (Or.inr (by assumption))
                          have hRes1 := hide_elim hRes
                          simp only [hwaGn, getNode?_eq_none_of_false hnfB] at hRes1
                          exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                      · tactic =>
                          -- `wb == 0`
                          have hwaLt : nodeIdx r1.2.1 < nodes.length :=
                            nodeIdx_lt_of_lt hEnvWf.2.1 (by assumption)
                          have hwaGn : getNode? nodes r1.2.1 = some nodes[nodeIdx r1.2.1] :=
                            getNode?_eq_some hnt hwaLt
                          have hnfB : isNode r2.2.1 = false :=
                            (isNode_false_iff r2.2.1).mpr (Or.inl (by assumption))
                          have hRes1 := hide_elim hRes
                          simp only [hwaGn, getNode?_eq_none_of_false hnfB] at hRes1
                          exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                      · tactic =>
                          -- `wa.node_idx() >= num_nodes`
                          have hgeA : nodes.length ≤ nodeIdx r1.2.1 :=
                            nodeIdx_ge_of_not_lt hEnvWf.2.1 (by assumption)
                          have hRes1 := hide_elim hRes
                          simp only [getNode?_eq_none_of_ge hgeA] at hRes1
                          exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                  -- Dispatch `wa.is_node()` into `JWa`!
                  sym =>
                    fsteps
                    · tactic =>
                        exact hWaTrue ((isNode_true_iff r1.2.1).mpr ⟨by assumption, by assumption⟩)
                    · tactic =>
                        exact hWaFalse ((isNode_false_iff r1.2.1).mpr (Or.inr (by assumption)))
                    · tactic =>
                        exact hWaFalse ((isNode_false_iff r1.2.1).mpr (Or.inl (by assumption)))

end LeanQbe.T.Examples.LeanKernelPrep.Proofs
