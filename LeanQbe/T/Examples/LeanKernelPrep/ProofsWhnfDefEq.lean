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

private theorem kernelMem_pack {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {diag : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (env.At pEnv) ⋆ Eq (diag.At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag diag R m := by
  unfold KernelMem EnvAt DiagAt; framecalc

private theorem wp_let_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (OpCode.sub i64) (Arg.var a) (Arg.imm b)) k) m := by
  rw [wp]; dsimp only [op2, Op.wp, OpCode.wp, lift2, vals, Arg.val]; exact h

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
          ((((val >>> (4#64 : BitVec 64)) &&& 16777215#64) >>> (8#64 : BitVec 64)) &&&
            65535#64)) &&& 65535#64) <<< (8#64 : BitVec 64)) &&&
        16777215#64) <<< (4#64 : BitVec 64)) =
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

/-! ## Shared `TRY` & Tail-Call RAII Combinators -/

private theorem wp_try_err_ret {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {origEn errCode : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d1 : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m1 : Mem 64}
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hm1U : (Eq (env.At pEnv) ⋆ Eq (d1.At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m1)
    (hEq : propErr errCode d1 = resSpec) :
    wp Γ Q X
      (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
        (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var errCode, PUnit.unit))) m1 := by
  have hEqH := hide_intro hEq
  clear hEq
  sym =>
    fsteps
    tactic =>
      rw [← hide_elim hEqH]
      dsimp only [RaiiPost, propErr]
      refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩

private theorem wp_try_infer {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {okCont : Tup Val [Ty.bool, i64, i32] → Expr Val Cont [Ty.bool, i64, i32]}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop}
    {resSpec : KRes} {contSpec : BitVec 64 → lean__Diagnostics → KRes}
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (tryKRes (Spec.inferType cs nodes ls arg dCur k') contSpec = resSpec))
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      (Eq (env.At pEnv) ⋆ Eq (d1.At pDiag) ⋆
        (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
          LocalCtxAt pLctx lctx ls ⋆ R)) m1 →
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      Hide (contSpec r.2.1 d1 = resSpec) →
      wp Γ Q X (okCont r) m1) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__infer_type"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.jnz (Arg.var r.1) (okCont r)
          (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
            (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r.2.2.1, PUnit.unit))))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (Spec.inferType cs nodes ls arg dCur k'),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hInfer k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf']; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    have hR := hide_elim hRes
    cases hok : r.1 with
    | false =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hEq : propErr r.2.2.1 (Spec.inferType cs nodes ls arg dCur k').2 = resSpec := by
        rw [← hR, tryKRes_false (by rw [← hr1, hok]), hr3]
      exact wp_try_err_ret hQ (kernelMem_unpack hm1) hEq
    | true =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hEq : contSpec r.2.1 (Spec.inferType cs nodes ls arg dCur k').2 = resSpec := by
        rw [← hR, tryKRes_true (by rw [← hr1, hok]), hr2]
      exact hOk r m1 _ (kernelMem_unpack hm1) hm1 (hide_intro hEq)

private theorem wp_try_whnf {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {okCont : Tup Val [Ty.bool, i64, i32] → Expr Val Cont [Ty.bool, i64, i32]}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop}
    {resSpec : KRes} {contSpec : BitVec 64 → lean__Diagnostics → KRes}
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (tryKRes (Spec.whnf cs nodes ls arg dCur k') contSpec = resSpec))
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      (Eq (env.At pEnv) ⋆ Eq (d1.At pDiag) ⋆
        (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
          LocalCtxAt pLctx lctx ls ⋆ R)) m1 →
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      Hide (contSpec r.2.1 d1 = resSpec) →
      wp Γ Q X (okCont r) m1) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__whnf"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.jnz (Arg.var r.1) (okCont r)
          (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
            (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r.2.2.1, PUnit.unit))))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (Spec.whnf cs nodes ls arg dCur k'),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hWhnf k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf']; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    have hR := hide_elim hRes
    cases hok : r.1 with
    | false =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hEq : propErr r.2.2.1 (Spec.whnf cs nodes ls arg dCur k').2 = resSpec := by
        rw [← hR, tryKRes_false (by rw [← hr1, hok]), hr3]
      exact wp_try_err_ret hQ (kernelMem_unpack hm1) hEq
    | true =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hEq : contSpec r.2.1 (Spec.whnf cs nodes ls arg dCur k').2 = resSpec := by
        rw [← hR, tryKRes_true (by rw [← hr1, hok]), hr2]
      exact hOk r m1 _ (kernelMem_unpack hm1) hm1 (hide_intro hEq)

private theorem wp_try_defEq {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx argA argB fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {okCont : Tup Val [Ty.bool, i64, i32] → Expr Val Cont [Ty.bool, i64, i32]}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop}
    {resSpec : KRes} {contSpec : BitVec 64 → lean__Diagnostics → KRes}
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (tryKRes (Spec.isDefEq cs nodes ls argA argB dCur k') contSpec = resSpec))
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      (Eq (env.At pEnv) ⋆ Eq (d1.At pDiag) ⋆
        (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
          LocalCtxAt pLctx lctx ls ⋆ R)) m1 →
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      Hide (contSpec r.2.1 d1 = resSpec) →
      wp Γ Q X (okCont r) m1) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32])
        "lean__is_def_eq"
        (Arg.var pEnv, Arg.var pLctx, Arg.var argA, Arg.var argB,
          Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.jnz (Arg.var r.1) (okCont r)
          (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
            (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r.2.2.1, PUnit.unit))))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (Spec.isDefEq cs nodes ls argA argB dCur k'),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hDefEq k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf']; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    have hR := hide_elim hRes
    cases hok : r.1 with
    | false =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hEq : propErr r.2.2.1 (Spec.isDefEq cs nodes ls argA argB dCur k').2 = resSpec := by
        rw [← hR, tryKRes_false (by rw [← hr1, hok]), hr3]
      exact wp_try_err_ret hQ (kernelMem_unpack hm1) hEq
    | true =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hEq : contSpec r.2.1 (Spec.isDefEq cs nodes ls argA argB dCur k').2 = resSpec := by
        rw [← hR, tryKRes_true (by rw [← hr1, hok]), hr2]
      exact hOk r m1 _ (kernelMem_unpack hm1) hm1 (hide_intro hEq)

private theorem wp_tail_whnf {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes}
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (Spec.whnf cs nodes ls arg dCur k' = resSpec)) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__whnf"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
          (Expr.ret (Arg.var r.1, Arg.var r.2.1, Arg.var r.2.2.1, PUnit.unit)))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hWhnf k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf', hide_elim hRes]; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    have hm1U := kernelMem_unpack hm1
    clear hm1 hRes
    sym =>
      fsteps
      tactic => exact ⟨hr1, hr2, hr3, kernelMem_pack (by framecalc)⟩

private theorem wp_tail_defEq {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx argA argB fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes}
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQ : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (Spec.isDefEq cs nodes ls argA argB dCur k' = resSpec)) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32])
        "lean__is_def_eq"
        (Arg.var pEnv, Arg.var pLctx, Arg.var argA, Arg.var argB,
          Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
          (Expr.ret (Arg.var r.1, Arg.var r.2.1, Arg.var r.2.2.1, PUnit.unit)))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R resSpec,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hDefEq k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf', hide_elim hRes]; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    have hm1U := kernelMem_unpack hm1
    clear hm1 hRes
    sym =>
      fsteps
      tactic => exact ⟨hr1, hr2, hr3, kernelMem_pack (by framecalc)⟩

private abbrev sortZeroRaw : BitVec 64 :=
  (1#64 ||| 3#64 <<< (1#64 : BitVec 64)) ||| (0#64 &&& 16777215#64) <<< (4#64 : BitVec 64)

private theorem sortZero_raw_eq : sortZeroRaw = sortZero := by
  decide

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
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hRes'; unfold whnf errRes at hRes'
        rw [← hRes']; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
    · tactic =>
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero (by assumption : fuel ≠ 0#64)
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have htag : scalarTag e = 2#64 := by assumption
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, ↓reduceIte, htag, beq_self_eq_true, errRes] at hRes'
        rw [← hRes']; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
    · tactic =>
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero (by assumption : fuel ≠ 0#64)
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have hbeq : (scalarTag e == 2#64) = false := beq_false_of_ne (by assumption)
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, ↓reduceIte, hbeq, Bool.false_eq_true, okRes] at hRes'
        rw [← hRes']; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
    · tactic =>
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero (by assumption : fuel ≠ 0#64)
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hgn := getNode?_eq_none_of_ge (nodeIdx_ge_of_le hEnvWf.2.1 (by assumption))
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, errRes] at hRes'
        rw [← hRes']; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
    · tactic =>
        obtain ⟨f', hf', hfSub⟩ := fuel_succ_of_ne_zero (by assumption : fuel ≠ 0#64)
        have hfk' : f' < k := by omega
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hndB : isNode e = true := (isNode_true_iff e).mpr ⟨by assumption, by assumption⟩
        have hlt : nodeIdx e < nodes.length := nodeIdx_lt_of_not_le hEnvWf.2.1 (by assumption)
        have hgn : getNode? nodes e = some nodes[nodeIdx e] := getNode?_eq_some hndB hlt
        let d1 : lean__Diagnostics := { dOn with checks := diag.checks + 1#32 }
        refine wp_focus_node hEnvWf hlt (by unfold KernelMem EnvAt DiagAt; framecalc)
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
                rw [hfc] at hrFind hRes1; rcases hrFind with ⟨hf1, _⟩; dsimp only at hRes1
                have hRes := hide_intro hRes1; clear hRes1 hmNd hm1
                rw [wp]; dsimp only [Arg.val]
                refine ⟨fun h => by rw [hf1] at h; exact absurd h (by decide), fun _ => ?_⟩
                sym =>
                  fsteps
                  tactic =>
                    rw [← hide_elim hRes]
                    exact ⟨rfl, rfl, rfl,
                      kernelMem_pack (by dsimp only [errRes, d1, dOn]; framecalc)⟩
              | some ci =>
                rw [hfc] at hrFind hRes1; rcases hrFind with ⟨hf1, hf2⟩
                have hciLt : ci < cs.length := findConst_lt hfc
                have hcsGet : cs[ci]? = some cs[ci] := List.getElem?_eq_getElem hciLt
                simp only [hcsGet] at hRes1
                rw [wp]; dsimp only [Arg.val]
                refine ⟨fun _ => ?_, fun h => by rw [hf1] at h; exact absurd h (by decide)⟩
                have hciSub := ci_sub_one_eq hf2 hciLt hEnvWf.2.2.1
                refine wp_focus_const hEnvWf hciLt hm1 fun RestC hmCe => ?_
                rw [← hciSub] at hmCe
                generalize hceEq : cs[ci] = ce at hmCe hRes1
                have hRes := hide_intro hRes1; clear hRes1
                have hTailConst : ∀ body : BitVec 64,
                    ce.m_tag = 1#8 → ce.val_raw ≠ 0#64 →
                    body = substLevelsSpec ce.val_raw 0#64 nd.a1 →
                    Hide (whnf cs nodes ls body d1 f' = resSpec) := by
                  intro body hdef hvnz hsub
                  have hcond : (ce.m_tag == 1#8 && ce.val_raw != 0#64) = true := by
                    simp [hdef, hvnz]
                  have h1 := hide_elim hRes
                  simp only [hcond, ↓reduceIte] at h1
                  exact hide_intro (by rwa [hsub])
                sym =>
                  fsteps
                  · tactic =>
                      exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1
                        (hTailConst _ (bv8_setWidth32_eq (by decide) (by assumption))
                          (by assumption) (substLevels_eq_param (by assumption) (by assumption)
                            (by assumption) (by assumption)))
                  · tactic =>
                      exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1
                        (hTailConst _ (bv8_setWidth32_eq (by decide) (by assumption))
                          (by assumption) (substLevels_eq_sort_noparam (by assumption)
                            (by assumption) (fun ⟨_, hne⟩ => absurd hne (by assumption))))
                  · tactic =>
                      exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1
                        (hTailConst _ (bv8_setWidth32_eq (by decide) (by assumption))
                          (by assumption) (substLevels_eq_sort_noparam (by assumption)
                            (by assumption) (fun ⟨hne, _⟩ => absurd hne (by assumption))))
                  · tactic =>
                      exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1
                        (hTailConst _ (bv8_setWidth32_eq (by decide) (by assumption))
                          (by assumption) (substLevels_eq_other
                            (fun ⟨_, hne⟩ => absurd hne (by assumption))))
                  · tactic =>
                      exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1
                        (hTailConst _ (bv8_setWidth32_eq (by decide) (by assumption))
                          (by assumption) (substLevels_eq_other
                            (fun ⟨hne, _⟩ => absurd (by assumption) hne)))
                  · tactic =>
                      have hv0 : ce.val_raw = 0#64 := by assumption
                      have hRes1 := hide_elim hRes
                      simp only [show (ce.m_tag == 1#8 && ce.val_raw != 0#64) = false by simp [hv0],
                        Bool.false_eq_true, ↓reduceIte] at hRes1
                      rw [← hRes1]
                      exact ⟨rfl, rfl, rfl,
                        kernelMem_pack (by dsimp only [okRes, d1, dOn]; framecalc)⟩
                  · tactic =>
                      have hndef : ce.m_tag ≠ 1#8 := bv8_setWidth32_ne (by decide) (by assumption)
                      have hRes1 := hide_elim hRes
                      simp only [show (ce.m_tag == 1#8 && ce.val_raw != 0#64) = false by
                          simp [hndef], Bool.false_eq_true, ↓reduceIte] at hRes1
                      rw [← hRes1]
                      exact ⟨rfl, rfl, rfl,
                        kernelMem_pack (by dsimp only [okRes, d1, dOn]; framecalc)⟩
          · tactic =>
              -- Case 4.2: `nd.m_tag == NODE_TAG_LET (8)`
              have htag : nd.m_tag = 8#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hResLet := hide_intro (by
                have h1 := hide_elim hRes
                simp only [htag, beq_self_eq_true, ↓reduceIte,
                  show (8#8 == 4#8) = false by decide, Bool.false_eq_true] at h1
                exact h1)
              clear hRes
              refine wp_try_infer hInfer hQ hfk' hfSub hEnvWf hLctxWf hm1 hResLet
                fun r1 m2 d2 hm2U hm2 hRes2 => ?_
              clear hmNd hm1 hResLet
              refine wp_focus_node hEnvWf hlt hm2 fun _ RestN2 hmNd2 => ?_
              rw [hndEq] at hmNd2
              sym =>
                fsteps
                tactic =>
                  refine wp_try_defEq hDefEq hQ hfk' hfSub hEnvWf hLctxWf hm2 hRes2
                    fun r2 m3 d3 hm3U hm3 hRes3 => ?_
                  clear hmNd2 hm2 hm2U hRes2
                  refine wp_focus_node hEnvWf hlt hm3 fun _ RestN3 hmNd3 => ?_
                  rw [hndEq] at hmNd3
                  sym =>
                    fsteps
                    · tactic =>
                        have heq0 : r2.2.1 = 0#64 := by assumption
                        have hRes1 := hide_elim hRes3
                        simp only [heq0, beq_self_eq_true, ↓reduceIte, errRes] at hRes1
                        clear hmNd3 hm3
                        sym =>
                          fsteps
                          tactic =>
                            rw [← hRes1]; exact ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                    · tactic =>
                        have hbf := beq_false_of_ne (by assumption : r2.2.1 ≠ 0#64)
                        have hred : nd.a1 = instantiateBVar0Spec nd.a2 nd.a1 := by
                          have hb : nd.a2 = 1#64 := by assumption
                          simp [instantiateBVar0Spec, hb]
                        exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm3 (hide_intro (by
                          have h1 := hide_elim hRes3
                          simp only [hbf, Bool.false_eq_true, ↓reduceIte, ← hred] at h1; exact h1))
                    · tactic =>
                        have hbf := beq_false_of_ne (by assumption : r2.2.1 ≠ 0#64)
                        have hred : nd.a2 = instantiateBVar0Spec nd.a2 nd.a1 := by
                          have hb : nd.a2 ≠ 1#64 := by assumption
                          simp [instantiateBVar0Spec, hb]
                        exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm3 (hide_intro (by
                          have h1 := hide_elim hRes3
                          simp only [hbf, Bool.false_eq_true, ↓reduceIte, ← hred] at h1; exact h1))
          · tactic =>
              -- Case 4.3: `nd.m_tag == NODE_TAG_APP (5)`
              have htag : nd.m_tag = 5#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hResApp := hide_intro (by
                have h1 := hide_elim hRes
                simp only [htag, beq_self_eq_true, ↓reduceIte,
                  show (5#8 == 4#8) = false by decide,
                  show (5#8 == 8#8) = false by decide, Bool.false_eq_true] at h1
                exact h1)
              clear hRes
              refine wp_try_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm1 hResApp
                fun r1 m2 d2 hm2U hm2 hRes2 => ?_
              clear hmNd hm1 hResApp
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
                    exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [okRes]; framecalc)⟩
              sym =>
                fsteps
                · tactic =>
                    have hfnNdB : isNode r1.2.1 = true :=
                      (isNode_true_iff r1.2.1).mpr ⟨by assumption, by assumption⟩
                    have hfnLt := nodeIdx_lt_of_lt hEnvWf.2.1 (by assumption)
                    have hfnGn := getNode?_eq_some hfnNdB hfnLt
                    have hRes1 := hide_elim hRes2; clear hRes2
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
                                exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm2
                                  (hide_intro (by have h1 := hide_elim hRes; rwa [← hred] at h1))
                            · tactic =>
                                have hred : fnNd.a1 = instantiateBVar0Spec fnNd.a1 nd.a1 := by
                                  have hb : fnNd.a1 ≠ 1#64 := by assumption
                                  simp [instantiateBVar0Spec, hb]
                                exact wp_tail_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm2
                                  (hide_intro (by have h1 := hide_elim hRes; rwa [← hred] at h1))
                      · tactic =>
                          have hbf := beq_false_of_ne
                            (bv8_setWidth32_ne (c := 6) (by decide) (by assumption))
                          have hRes1 := hide_elim hRes
                          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hRes1
                          exact hide_intro hRes1
                · tactic =>
                    have hge := nodeIdx_ge_of_not_lt hEnvWf.2.1 (by assumption)
                    have hRes1 := hide_elim hRes2
                    simp only [getNode?_eq_none_of_ge hge] at hRes1; exact hide_intro hRes1
                · tactic =>
                    have hnf := (isNode_false_iff r1.2.1).mpr (Or.inr (by assumption))
                    have hRes1 := hide_elim hRes2
                    simp only [getNode?_eq_none_of_false hnf] at hRes1; exact hide_intro hRes1
                · tactic =>
                    have hnf := (isNode_false_iff r1.2.1).mpr (Or.inl (by assumption))
                    have hRes1 := hide_elim hRes2
                    simp only [getNode?_eq_none_of_false hnf] at hRes1; exact hide_intro hRes1
          · tactic =>
              have htag : nd.m_tag = 6#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hRes1 := hide_elim hRes
              simp only [htag, show (6#8 == 4#8) = false by decide,
                show (6#8 == 8#8) = false by decide, show (6#8 == 5#8) = false by decide,
                show (6#8 == 6#8 || 6#8 == 7#8) = true by decide,
                Bool.false_eq_true, ↓reduceIte, okRes] at hRes1
              rw [← hRes1]; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
          · tactic =>
              have htag : nd.m_tag = 7#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hRes1 := hide_elim hRes
              simp only [htag, show (7#8 == 4#8) = false by decide,
                show (7#8 == 8#8) = false by decide, show (7#8 == 5#8) = false by decide,
                show (7#8 == 6#8 || 7#8 == 7#8) = true by decide,
                Bool.false_eq_true, ↓reduceIte, okRes] at hRes1
              rw [← hRes1]; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
          · tactic =>
              have h4 := beq_false_of_ne (bv8_setWidth32_ne (c := 4) (by decide) (by assumption))
              have h8 := beq_false_of_ne (bv8_setWidth32_ne (c := 8) (by decide) (by assumption))
              have h5 := beq_false_of_ne (bv8_setWidth32_ne (c := 5) (by decide) (by assumption))
              have h6 := beq_false_of_ne (bv8_setWidth32_ne (c := 6) (by decide) (by assumption))
              have h7 := beq_false_of_ne (bv8_setWidth32_ne (c := 7) (by decide) (by assumption))
              have hRes1 := hide_elim hRes
              simp only [h4, h8, h5, h6, h7, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                errRes] at hRes1
              rw [← hRes1]; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
    · tactic =>
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero (by assumption : fuel ≠ 0#64)
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hgn := getNode?_eq_none_of_false (nodes := nodes)
          ((isNode_false_iff e).mpr (Or.inr (by assumption)))
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, errRes] at hRes'
        rw [← hRes']; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
    · tactic =>
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero (by assumption : fuel ≠ 0#64)
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hgn := getNode?_eq_none_of_false (nodes := nodes)
          ((isNode_false_iff e).mpr (Or.inl (by assumption)))
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold whnf at hRes'
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, errRes] at hRes'
        rw [← hRes']; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩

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
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hRes'; unfold isDefEq errRes at hRes'
        rw [← hRes']; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
    · tactic =>
        obtain ⟨f', hf', _⟩ := fuel_succ_of_ne_zero (by assumption : fuel ≠ 0#64)
        have hab : a = b := by assumption
        have hRes' := hide_elim hRes
        rw [hf'] at hRes'; unfold isDefEq at hRes'
        simp only [hab, beq_self_eq_true, ↓reduceIte, okRes] at hRes'
        rw [← hRes']; exact ⟨rfl, rfl, rfl, kernelMem_pack (by dsimp only [dOn]; framecalc)⟩
    · tactic =>
        -- Branch 2: `a != b` -> `whnf(a)`, `whnf(b)`, structural + proof irrelevance
        obtain ⟨f', hf', hfSub⟩ := fuel_succ_of_ne_zero (by assumption : fuel ≠ 0#64)
        have hfk' : f' < k := by omega
        have hbf := beq_false_of_ne (by assumption : a ≠ b)
        let d1 : lean__Diagnostics := { dOn with checks := diag.checks + 1#32 }
        have hRes1 := hide_intro (by
          have h1 := hide_elim hRes
          rw [hf'] at h1; unfold isDefEq at h1
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h1; exact h1)
        clear hRes
        refine wp_try_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf
          (by unfold KernelMem EnvAt DiagAt; dsimp only [d1, dOn]; framecalc) hRes1
          fun r1 m2 d2 hm2U hm2 hRes2 => ?_
        clear hRes1
        apply wp_let_sub
        refine wp_try_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hm2 hRes2
          fun r2 m3 d3 hm3U hm3 hRes3 => ?_
        clear hm2 hm2U hRes2
        -- Step `ceql wa wb` + `jnz` without entering `Expr.group`
        rw [wp]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, Prod.fst]
        rw [wp]; dsimp only [Arg.val]
        refine ⟨fun hEq => ?_, fun hNe => ?_⟩
        · have hwab : r1.2.1 = r2.2.1 := of_decide_eq_true hEq
          have hRes1 := hide_elim hRes3
          simp only [hwab, beq_self_eq_true, ↓reduceIte, okRes] at hRes1
          clear hm3
          sym =>
            fsteps
            tactic => rw [← hRes1]; exact ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
        · have hbfw := beq_false_of_ne (of_decide_eq_false hNe)
          have hRes := hide_intro (by
            have h1 := hide_elim hRes3
            simp only [hbfw, Bool.false_eq_true, ↓reduceIte] at h1; exact h1)
          clear hRes3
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
            have hPiU := hide_intro (by
              have h1 := hide_elim hPi; unfold proofIrrelStep at h1; exact h1)
            clear hPi
            apply wp_let_sub
            refine wp_try_infer hInfer hQ hfk' hfSub hEnvWf hLctxWf hmJ hPiU
              fun rTa mTa dTa hmTaU hmTa hPi2 => ?_
            clear hmJ hPiU
            apply wp_let_sub
            refine wp_try_infer hInfer hQ hfk' hfSub hEnvWf hLctxWf hmTa hPi2
              fun rSa mSa dSa hmSaU hmSa hPi3 => ?_
            clear hmTa hmTaU hPi2
            apply wp_let_sub
            refine wp_try_whnf hWhnf hQ hfk' hfSub hEnvWf hLctxWf hmSa hPi3
              fun rSw mSw dSw hmSwU hmSw hPi4 => ?_
            clear hmSa hmSaU hPi3
            sym =>
              fsteps
              · tactic =>
                  have hsz : rSw.2.1 = sortZero := by
                    have hc : rSw.2.1 = sortZeroRaw := by assumption
                    rw [hc, sortZero_raw_eq]
                  have hPi5 := hide_intro (by
                    have h1 := hide_elim hPi4
                    simp only [hsz, beq_self_eq_true, ↓reduceIte] at h1; exact h1)
                  refine wp_try_infer hInfer hQ hfk' hfSub hEnvWf hLctxWf hmSw hPi5
                    fun rTb mTb dTb hmTbU hmTb hPi6 => ?_
                  clear hmSw hmSwU hPi4 hPi5
                  apply wp_let_sub
                  exact wp_tail_defEq hDefEq hQ hfk' hfSub hEnvWf hLctxWf hmTb hPi6
              · tactic =>
                  have hnsz : rSw.2.1 ≠ sortZero := by
                    have hc : rSw.2.1 ≠ sortZeroRaw := by assumption
                    rwa [sortZero_raw_eq] at hc
                  have hPi1 := hide_elim hPi4
                  simp only [beq_false_of_ne hnsz, Bool.false_eq_true, ↓reduceIte, okRes] at hPi1
                  rw [← hPi1]; exact ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
          -- Now dispatch structural check (`wa`, `wb` nodes) into `ok(1)` or `hRunPI`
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
                  have hwaLt := nodeIdx_lt_of_lt (e := r1.2.1) hEnvWf.2.1 (by assumption)
                  have hwaGn := getNode?_eq_some hnt hwaLt
                  have hntB := (isNode_true_iff r2.2.1).mpr ⟨by assumption, by assumption⟩
                  have hwbLt := nodeIdx_lt_of_lt (e := r2.2.1) hEnvWf.2.1 (by assumption)
                  have hwbGn := getNode?_eq_some hntB hwbLt
                  have hRes1 := hide_elim hRes; clear hRes
                  simp only [hwaGn, hwbGn] at hRes1
                  refine wp_focus_node hEnvWf hwaLt hm3 fun _ RestA hmNa => ?_
                  generalize hnaEq : nodes[nodeIdx r1.2.1] = na at hmNa hRes1
                  have hRes := hide_intro hRes1; clear hRes1
                  sym =>
                    fsteps
                    tactic =>
                      refine wp_focus_node hEnvWf hwbLt hm3 fun _ RestB hmNb => ?_
                      have hRes1 := hide_elim hRes; clear hRes hmNa
                      generalize hnbEq : nodes[nodeIdx r2.2.1] = nb at hmNb hRes1
                      have hRes := hide_intro hRes1; clear hRes1
                      sym =>
                        fsteps
                        · tactic =>
                            have htagEq : na.m_tag = nb.m_tag := by
                              have hc : BitVec.setWidth 32 na.m_tag =
                                  BitVec.setWidth 32 nb.m_tag := by assumption
                              have h1 := congrArg BitVec.toNat hc
                              have ha := na.m_tag.isLt; have hb := nb.m_tag.isLt
                              simp only [BitVec.toNat_setWidth] at h1
                              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
                              exact BitVec.eq_of_toNat_eq h1
                            have hRes := hide_intro (by
                              have h1 := hide_elim hRes
                              simp only [← htagEq, beq_self_eq_true, ↓reduceIte] at h1; exact h1)
                            clear hmNb
                            refine wp_focus_node hEnvWf hwaLt hm3 fun _ _ hmNaTag => ?_
                            rw [hnaEq] at hmNaTag
                            sym =>
                              fsteps_nogrp
                              · tactic =>
                                  have h4 :=
                                    bv8_setWidth32_eq (by decide) (by assumption : _ = 4#32)
                                  have hRes := hide_intro (by
                                    have h1 := hide_elim hRes
                                    simp only [h4, beq_self_eq_true, ↓reduceIte] at h1; exact h1)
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
                                            refine wp_focus_node hEnvWf hwaLt hm3
                                              fun _ _ hmNa3 => ?_
                                            rw [hnaEq] at hmNa3
                                            sym =>
                                              fsteps
                                              tactic =>
                                                clear hmNa3
                                                refine wp_focus_node hEnvWf hwbLt hm3
                                                  fun _ _ hmNb3 => ?_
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
                                                          exact ⟨rfl, rfl, rfl,
                                                            kernelMem_pack (by framecalc)⟩
                                                  · tactic =>
                                                      have hbf1 := beq_false_of_ne
                                                        (by assumption : na.a1 ≠ nb.a1)
                                                      have hRes1 := hide_elim hRes
                                                      simp only [hbf1, Bool.and_false,
                                                        Bool.false_eq_true, ↓reduceIte] at hRes1
                                                      exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                                        · tactic =>
                                            have hbf0 := beq_false_of_ne
                                              (by assumption : na.a0 ≠ nb.a0)
                                            have hRes1 := hide_elim hRes
                                            simp only [hbf0, Bool.false_and,
                                              Bool.false_eq_true, ↓reduceIte] at hRes1
                                            exact hRunPI d3 m3 hm3 (hide_intro hRes1)
                              · tactic =>
                                  have hn4 := beq_false_of_ne
                                    (bv8_setWidth32_ne (c := 4) (by decide) (by assumption))
                                  have hRes := hide_intro (by
                                    have h1 := hide_elim hRes
                                    simp only [hn4, Bool.false_eq_true, ↓reduceIte] at h1; exact h1)
                                  rw [wp]; intro ⟨JElse, ⟨⟩⟩ ⟨hJElse, _⟩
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
                                    sym => fsteps; tactic => exact hRunPI dJ mJ hmJ hPi
                                  clear hJElse
                                  rw [wp]; intro ⟨JStruct, ⟨⟩⟩ ⟨hJStruct, _⟩
                                  have hStructTrue :
                                      (na.m_tag == 5#8 || na.m_tag == 7#8 || na.m_tag == 6#8) =
                                        true →
                                      JStruct () m3 := by
                                    intro hntS
                                    refine hJStruct () m3 ?_
                                    have hResS := hide_intro (by
                                      have h1 := hide_elim hRes
                                      simp only [hntS, ↓reduceIte] at h1; exact h1)
                                    sym =>
                                      fsteps
                                      tactic =>
                                        clear hmNaTag
                                        refine wp_focus_node hEnvWf hwbLt hm3 fun _ _ hmNb2 => ?_
                                        rw [hnbEq] at hmNb2
                                        sym =>
                                          fsteps
                                          tactic =>
                                            refine wp_try_defEq hDefEq hQ hfk' hfSub hEnvWf hLctxWf
                                              hm3 hResS fun rEq0 m4 d4 hm4U hm4 hRes4 => ?_
                                            clear hmNb2 hm3 hm3U hResS
                                            sym =>
                                              fsteps
                                              · tactic =>
                                                  have hbt : (rEq0.2.1 != 0#64) = true :=
                                                    bne_iff_ne.mpr (by assumption)
                                                  have hRes4' := hide_intro (by
                                                    have h1 := hide_elim hRes4
                                                    simp only [hbt, ↓reduceIte] at h1; exact h1)
                                                  refine wp_focus_node hEnvWf hwaLt hm4
                                                    fun _ _ hmNa4 => ?_
                                                  rw [hnaEq] at hmNa4
                                                  sym =>
                                                    fsteps
                                                    tactic =>
                                                      clear hmNa4
                                                      refine wp_focus_node hEnvWf hwbLt hm4
                                                        fun _ _ hmNb4 => ?_
                                                      rw [hnbEq] at hmNb4
                                                      sym =>
                                                        fsteps
                                                        tactic =>
                                                          refine wp_try_defEq hDefEq hQ hfk' hfSub
                                                            hEnvWf hLctxWf hm4 hRes4'
                                                            fun rEq1 m5 d5 hm5U hm5 hRes5 => ?_
                                                          clear hmNb4 hm4 hm4U hRes4 hRes4'
                                                          sym =>
                                                            fsteps
                                                            · tactic =>
                                                                have hbt1 : (rEq1.2.1 != 0#64) =
                                                                    true :=
                                                                  bne_iff_ne.mpr (by assumption)
                                                                have h1 := hide_elim hRes5
                                                                simp only [hbt1, ↓reduceIte,
                                                                  okRes] at h1
                                                                rw [← h1]
                                                                exact ⟨rfl, rfl, rfl,
                                                                  kernelMem_pack (by framecalc)⟩
                                                            · tactic =>
                                                                have hz1 : rEq1.2.1 = 0#64 :=
                                                                  by assumption
                                                                have h1 := hide_elim hRes5
                                                                simp only [hz1, bne_self_eq_false,
                                                                  Bool.false_eq_true, ↓reduceIte]
                                                                  at h1
                                                                exact hGoPI d5 m5 hm5
                                                                  (hide_intro h1)
                                              · tactic =>
                                                  have hz0 : rEq0.2.1 = 0#64 := by assumption
                                                  have h1 := hide_elim hRes4
                                                  simp only [hz0, bne_self_eq_false,
                                                    Bool.false_eq_true, ↓reduceIte] at h1
                                                  exact hGoPI d4 m4 hm4 (hide_intro h1)
                                  clear hJStruct
                                  sym =>
                                    fsteps
                                    · tactic =>
                                        simp [bv8_setWidth32_eq (c := 5) (by decide)
                                          (by assumption)]
                                    · tactic =>
                                        simp [bv8_setWidth32_eq (c := 7) (by decide)
                                          (by assumption)]
                                    · tactic =>
                                        simp [bv8_setWidth32_eq (c := 6) (by decide)
                                          (by assumption)]
                                    · tactic =>
                                        have hn5 := beq_false_of_ne
                                          (bv8_setWidth32_ne (c := 5) (by decide) (by assumption))
                                        have hn7 := beq_false_of_ne
                                          (bv8_setWidth32_ne (c := 7) (by decide) (by assumption))
                                        have hn6 := beq_false_of_ne
                                          (bv8_setWidth32_ne (c := 6) (by decide) (by assumption))
                                        have h1 := hide_elim hRes
                                        simp only [hn5, hn7, hn6, Bool.or_self,
                                          Bool.false_eq_true, ↓reduceIte] at h1
                                        exact hGoPI d3 m3 hm3 (hide_intro h1)
                        · tactic =>
                            have htagNe : na.m_tag ≠ nb.m_tag := by
                              intro h
                              apply (by assumption :
                                BitVec.setWidth 32 na.m_tag ≠ BitVec.setWidth 32 nb.m_tag)
                              rw [h]
                            have h1 := hide_elim hRes
                            simp only [beq_false_of_ne htagNe, Bool.false_eq_true, ↓reduceIte] at h1
                            exact hRunPI d3 m3 hm3 (hide_intro h1)
              · tactic =>
                  have hwaGn := getNode?_eq_some hnt
                    (nodeIdx_lt_of_lt (e := r1.2.1) hEnvWf.2.1 (by assumption))
                  have hgeB := nodeIdx_ge_of_not_lt (e := r2.2.1) hEnvWf.2.1 (by assumption)
                  have h1 := hide_elim hRes
                  simp only [hwaGn, getNode?_eq_none_of_ge hgeB] at h1
                  exact hRunPI d3 m3 hm3 (hide_intro h1)
              · tactic =>
                  have hwaGn := getNode?_eq_some hnt
                    (nodeIdx_lt_of_lt (e := r1.2.1) hEnvWf.2.1 (by assumption))
                  have hnfB := (isNode_false_iff r2.2.1).mpr (Or.inr (by assumption))
                  have h1 := hide_elim hRes
                  simp only [hwaGn, getNode?_eq_none_of_false hnfB] at h1
                  exact hRunPI d3 m3 hm3 (hide_intro h1)
              · tactic =>
                  have hwaGn := getNode?_eq_some hnt
                    (nodeIdx_lt_of_lt (e := r1.2.1) hEnvWf.2.1 (by assumption))
                  have hnfB := (isNode_false_iff r2.2.1).mpr (Or.inl (by assumption))
                  have h1 := hide_elim hRes
                  simp only [hwaGn, getNode?_eq_none_of_false hnfB] at h1
                  exact hRunPI d3 m3 hm3 (hide_intro h1)
              · tactic =>
                  have hgeA := nodeIdx_ge_of_not_lt (e := r1.2.1) hEnvWf.2.1 (by assumption)
                  have h1 := hide_elim hRes
                  simp only [getNode?_eq_none_of_ge hgeA] at h1
                  exact hRunPI d3 m3 hm3 (hide_intro h1)
          sym =>
            fsteps
            · tactic => exact hWaTrue ((isNode_true_iff r1.2.1).mpr ⟨by assumption, by assumption⟩)
            · tactic => exact hWaFalse ((isNode_false_iff r1.2.1).mpr (Or.inr (by assumption)))
            · tactic => exact hWaFalse ((isNode_false_iff r1.2.1).mpr (Or.inl (by assumption)))

end LeanQbe.T.Examples.LeanKernelPrep.Proofs
