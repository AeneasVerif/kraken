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
# FrameCalc WP Step Proof for Mutually Recursive `infer_type` (`ProofsInfer`)

Proves the polymorphic-`Γ` inductive step theorem `infer_type_step_wp` over
`lean__infer_type_body`, covering `Sort`, `FVar`, `Const` (`subst_levels`), `App`
(`whnf` + `is_def_eq` + `instantiate_bvar0`), `Forall` (`Level::imax`), `Lam` (verified
`Forall` witness), and `Let` (type-checked zeta + tail `infer_type`), with exact
`ScopedDiagnostics` RAII restoration of `diag.enabled` on all normal and `TRY`-error paths.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernelPrep.Proofs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernelPrep.Runtime
open LeanQbe.T.Examples.LeanKernelPrep.Ast
open LeanQbe.T.Examples.LeanKernelPrep.Spec
open LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
open scoped LeanQbe.T.FC

/-! ## Private Helpers: Opaque Spec Box, Spatial Packing & `TRY` Combinators -/

/-- Irreducible wrapper hiding pure `Spec` equations from `fsteps`/`grind`. -/
private def Hide (P : Prop) : Prop := P
attribute [irreducible] Hide

private theorem hide_intro {P : Prop} (h : P) : Hide P := by
  unfold Hide; exact h

private theorem hide_elim {P : Prop} (h : Hide P) : P := by
  unfold Hide at h; exact h

private def RaiiPost (pEnv : BitVec 64) (env : lean__Environment)
    (cs : List lean__ConstEntry) (nodes : List lean__ExprNode)
    (pLctx : BitVec 64) (lctx : lean__LocalCtx) (ls : List lean__LocalEntry)
    (pDiag : BitVec 64) (origEn : BitVec 32) (R : Mem 64 → Prop) (res : KRes) :
    Post [Ty.bool, i64, i32] :=
  fun r m' =>
    r.1 = res.1.1 ∧ r.2.1 = res.1.2.1 ∧ r.2.2.1 = res.1.2.2 ∧
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag { res.2 with enabled := origEn } R m'

private theorem kernelMem_unpack {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (h : KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m) :
    (Eq (env.At pEnv) ⋆ Eq (d.At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m := by
  unfold KernelMem EnvAt DiagAt at h; framecalc

private theorem kernelMem_pack {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq (env.At pEnv) ⋆ Eq (d.At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R m := by
  unfold KernelMem EnvAt DiagAt; framecalc

private theorem wp_bind_mem {Γ : Env} {bs : List Ty} {Q : Post bs} {X : XPost}
    {body : Expr Val Cont bs} {m0 : Mem 64}
    {pEnv pLctx pDiag : BitVec 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop}
    (hm : (Eq (env.At pEnv) ⋆ Eq (d.At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m0)
    (hCont : ∀ mCur,
      (Eq (env.At pEnv) ⋆ Eq (d.At pDiag) ⋆
        (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
          LocalCtxAt pLctx lctx ls ⋆ R)) mCur →
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d R mCur →
      wp Γ Q X body mCur) :
    wp Γ Q X body m0 :=
  hCont m0 hm (kernelMem_pack hm)

private theorem bv8_setWidth32_eq {x : BitVec 8} {c : Nat} (hc : c < 256)
    (h : BitVec.setWidth 32 x = BitVec.ofNat 32 c) :
    x = BitVec.ofNat 8 c := by
  have hx : x.toNat < 256 := x.isLt
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  exact h1

private theorem bv8_setWidth32_ne {x : BitVec 8} {c : Nat} (hc : c < 256)
    (h : BitVec.setWidth 32 x ≠ BitVec.ofNat 32 c) :
    x ≠ BitVec.ofNat 8 c := by
  intro heq
  apply h
  subst heq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_succ_sub1 {ci len : Nat} (hlt : ci < len) (hfit : 32 * len < 2 ^ 64) :
    BitVec.ofNat 64 (ci + 1) - 1#64 = BitVec.ofNat 64 ci := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    simp only [BitVec.toNat_ofNat]; omega))]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem wp_let_sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (op2 (OpCode.sub i64) (Arg.var a) (Arg.imm b)) k) m := by
  rw [wp]; dsimp only [op2, Op.wp, OpCode.wp, lift2, vals, Arg.val]; exact h

private theorem mkSort_of_raw (v : BitVec 64) :
    ((1#64 ||| 3#64 <<< 1) ||| (v &&& 16777215#64) <<< 4) = mkSort v := by
  have h7 : (1#64 ||| 3#64 <<< 1 : BitVec 64) = 7#64 := by decide
  rw [h7]; rfl

private theorem isSort_false_of_not_scalar {e : BitVec 64} (h : (e &&& 1#64) = 0#64) :
    isSort e = false := by
  simp [isSort, isScalar, h]

private theorem isSort_false_of_ne_tag {e : BitVec 64} (h : ((e >>> 1) &&& 7#64) ≠ 3#64) :
    isSort e = false := by
  simp [isSort, scalarTag, h]

private theorem inferType_const {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 4#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      match findConst cs nd.a0 with
      | none => errRes 1#32 d1
      | some ci =>
        match cs[ci]? with
        | none => errRes 1#32 d1
        | some ce => okRes (substLevelsSpec ce.type_raw 0#64 nd.a1) d1 := by
  unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag, beq_self_eq_true]
  rfl

private theorem inferType_app {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 5#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      tryKRes (Spec.inferType cs nodes ls nd.a0 d1 k) fun fnTy d2 =>
      tryKRes (Spec.whnf cs nodes ls fnTy d2 k) fun fnTyW d3 =>
      match getNode? nodes fnTyW with
      | none => errRes 6#32 d3
      | some piNd =>
        if piNd.m_tag != 7#8 then errRes 6#32 d3
        else
          tryKRes (Spec.inferType cs nodes ls nd.a1 d3 k) fun argTy d4 =>
          tryKRes (Spec.isDefEq cs nodes ls argTy piNd.a0 d4 k) fun eqOk d5 =>
          if eqOk == 0#64 then errRes 5#32 d5
          else okRes (instantiateBVar0Spec piNd.a1 nd.a1) d5 := by
  conv => lhs; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag,
    show (5#8 == 4#8) = false by decide, beq_self_eq_true]
  rfl

private theorem inferType_forall {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 7#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      tryKRes (Spec.inferType cs nodes ls nd.a0 d1 k) fun dTy d2 =>
      tryKRes (Spec.whnf cs nodes ls dTy d2 k) fun dW d3 =>
      if !isSort dW then errRes 7#32 d3
      else
        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 k) fun cTy d4 =>
        tryKRes (Spec.whnf cs nodes ls cTy d4 k) fun cW d5 =>
        if !isSort cW then errRes 7#32 d5
        else okRes (mkSort (levelImax (asLevel dW) (asLevel cW))) d5 := by
  conv => lhs; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag,
    show (7#8 == 4#8) = false by decide,
    show (7#8 == 5#8) = false by decide, beq_self_eq_true]

private theorem inferType_lam {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 6#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      tryKRes (Spec.inferType cs nodes ls nd.a0 d1 k) fun dTy d2 =>
      tryKRes (Spec.whnf cs nodes ls dTy d2 k) fun dW d3 =>
      if !isSort dW then errRes 7#32 d3
      else
        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 k) fun bTy d4 =>
        match getNode? nodes nd.a2 with
        | none => errRes 5#32 d4
        | some piNd =>
          if piNd.m_tag != 7#8 then errRes 5#32 d4
          else
            tryKRes (Spec.isDefEq cs nodes ls nd.a0 piNd.a0 d4 k) fun eqD d5 =>
            if eqD == 0#64 then errRes 5#32 d5
            else
              tryKRes (Spec.isDefEq cs nodes ls bTy piNd.a1 d5 k) fun eqC d6 =>
              if eqC == 0#64 then errRes 5#32 d6
              else okRes nd.a2 d6 := by
  conv => lhs; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag,
    show (6#8 == 4#8) = false by decide,
    show (6#8 == 5#8) = false by decide,
    show (6#8 == 7#8) = false by decide, beq_self_eq_true]
  rfl

private theorem inferType_let {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {ls : List lean__LocalEntry} {e : BitVec 64} {d : lean__Diagnostics} {k : Nat}
    {nd : lean__ExprNode}
    (hsc : isScalar e = false) (hgn : getNode? nodes e = some nd) (htag : nd.m_tag = 8#8) :
    Spec.inferType cs nodes ls e d (k + 1) =
      let d1 : lean__Diagnostics := { d with checks := d.checks + 1#32 }
      tryKRes (Spec.inferType cs nodes ls nd.a0 d1 k) fun tTy d2 =>
      tryKRes (Spec.whnf cs nodes ls tTy d2 k) fun tW d3 =>
      if !isSort tW then errRes 7#32 d3
      else
        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 k) fun vTy d4 =>
        tryKRes (Spec.isDefEq cs nodes ls vTy nd.a0 d4 k) fun eqV d5 =>
        if eqV == 0#64 then errRes 5#32 d5
        else Spec.inferType cs nodes ls (instantiateBVar0Spec nd.a2 nd.a1) d5 k := by
  conv => lhs; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, htag,
    show (8#8 == 4#8) = false by decide,
    show (8#8 == 5#8) = false by decide,
    show (8#8 == 7#8) = false by decide,
    show (8#8 == 6#8) = false by decide, beq_self_eq_true]

private theorem nodeIdx_lt_of_not_le {e len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (hn : ¬ len.toNat ≤ (2 ^ 64 - BitVec.toNat (1#64) +
      (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64) :
    nodeIdx e < n := by
  have hsub : ((e >>> 3) - 1#64).toNat =
      (2 ^ 64 - BitVec.toNat (1#64) + (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; rfl
  unfold nodeIdx
  omega

private theorem nodeIdx_ge_of_le {e len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (hl : len.toNat ≤ (2 ^ 64 - BitVec.toNat (1#64) +
      (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64) :
    n ≤ nodeIdx e := by
  have hsub : ((e >>> 3) - 1#64).toNat =
      (2 ^ 64 - BitVec.toNat (1#64) + (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; rfl
  unfold nodeIdx
  omega

private theorem mkSort_succ_eq (e : BitVec 64) :
    ((1#64 ||| 3#64 <<< 1) |||
      (((e >>> 4 &&& 16777215#64 &&& 255#64) |||
          ((((e >>> 4 &&& 16777215#64) >>> 8 &&& 65535#64) + 1#64) &&& 65535#64) <<< 8) &&&
        16777215#64) <<< 4) =
    mkSort (levelSucc (asLevel e)) := by
  have h7 : (1#64 ||| 3#64 <<< 1 : BitVec 64) = 7#64 := by decide
  rw [h7]
  rfl

/-- Shared RAII `TRY` error-return helper: runs `~ScopedDiagnostics()` and closes `Q`. -/
private theorem wp_try_err_ret {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {pEnv pLctx pDiag : BitVec 64} {origEn errCode : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d1 : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m1 : Mem 64}
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hm1U : (Eq (env.At pEnv) ⋆ Eq (d1.At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m1)
    (hEq : resSpec = propErr errCode d1) :
    wp Γ Q X
      (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
        (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var errCode, PUnit.unit))) m1 := by
  have hEqH := hide_intro hEq
  clear hEq
  sym =>
    fsteps
    tactic =>
      rw [hide_elim hEqH]
      dsimp only [RaiiPost, propErr]
      refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩

/-- Generic `TRY(auto x, infer_type(...))` combinator handling the call + RAII error path once. -/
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
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (resSpec = tryKRes (Spec.inferType cs nodes ls arg dCur k') contSpec))
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      (Eq (env.At pEnv) ⋆ Eq (d1.At pDiag) ⋆
        (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
          LocalCtxAt pLctx lctx ls ⋆ R)) m1 →
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      Hide (resSpec = contSpec r.2.1 d1) →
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
      have hEq : resSpec = propErr r.2.2.1 (Spec.inferType cs nodes ls arg dCur k').2 := by
        rw [hR]; unfold tryKRes; rw [← hr1, hok, hr3]; rfl
      exact wp_try_err_ret hQOn (kernelMem_unpack hm1) hEq
    | true =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hEq : resSpec = contSpec r.2.1 (Spec.inferType cs nodes ls arg dCur k').2 := by
        rw [hR]; unfold tryKRes; rw [← hr1, hok, hr2]; rfl
      exact hOk r m1 _ (kernelMem_unpack hm1) hm1 (hide_intro hEq)

/-- Generic `TRY(auto x, whnf(...))` combinator handling the call + RAII error path once. -/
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
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (resSpec = tryKRes (Spec.whnf cs nodes ls arg dCur k') contSpec))
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      (Eq (env.At pEnv) ⋆ Eq (d1.At pDiag) ⋆
        (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
          LocalCtxAt pLctx lctx ls ⋆ R)) m1 →
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      Hide (resSpec = contSpec r.2.1 d1) →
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
      have hEq : resSpec = propErr r.2.2.1 (Spec.whnf cs nodes ls arg dCur k').2 := by
        rw [hR]; unfold tryKRes; rw [← hr1, hok, hr3]; rfl
      exact wp_try_err_ret hQOn (kernelMem_unpack hm1) hEq
    | true =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hEq : resSpec = contSpec r.2.1 (Spec.whnf cs nodes ls arg dCur k').2 := by
        rw [hR]; unfold tryKRes; rw [← hr1, hok, hr2]; rfl
      exact hOk r m1 _ (kernelMem_unpack hm1) hm1 (hide_intro hEq)

/-- Generic `TRY(auto x, is_def_eq(...))` combinator handling the call + RAII error path once. -/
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
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (resSpec = tryKRes (Spec.isDefEq cs nodes ls argA argB dCur k') contSpec))
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m1 : Mem 64) (d1 : lean__Diagnostics),
      (Eq (env.At pEnv) ⋆ Eq (d1.At pDiag) ⋆
        (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
          LocalCtxAt pLctx lctx ls ⋆ R)) m1 →
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d1 R m1 →
      Hide (resSpec = contSpec r.2.1 d1) →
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
      have hEq : resSpec = propErr r.2.2.1 (Spec.isDefEq cs nodes ls argA argB dCur k').2 := by
        rw [hR]; unfold tryKRes; rw [← hr1, hok, hr3]; rfl
      exact wp_try_err_ret hQOn (kernelMem_unpack hm1) hEq
    | true =>
      rw [wp]; dsimp only [Arg.val]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hEq : resSpec = contSpec r.2.1 (Spec.isDefEq cs nodes ls argA argB dCur k').2 := by
        rw [hR]; unfold tryKRes; rw [← hr1, hok, hr2]; rfl
      exact hOk r m1 _ (kernelMem_unpack hm1) hm1 (hide_intro hEq)

/-- Tail `return infer_type(...)` + RAII restore helper for `NODE_TAG_LET`. -/
private theorem wp_tail_infer {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel' pDiag : BitVec 64} {origEn : BitVec 32}
    {hint : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes}
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : fuel'.toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (resSpec = Spec.inferType cs nodes ls arg dCur k')) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__infer_type"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var fuel', Arg.var pDiag, PUnit.unit)
        (fun r => Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
          (Expr.ret (Arg.var r.1, Arg.var r.2.1, Arg.var r.2.2.1, PUnit.unit)))
        hint) mCur := by
  rw [wp]; dsimp only [vals, Arg.val]
  refine ⟨KResPost pEnv env cs nodes pLctx lctx ls pDiag R
      (Spec.inferType cs nodes ls arg dCur k'),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · apply hInfer k' hk'
    refine ⟨by omega, env, cs, nodes, lctx, ls, dCur, R, hEnvWf, hLctxWf, hmCur, ?_⟩
    rw [hf']; exact fun r m' h => h
  · intro r m1 ⟨hr1, hr2, hr3, hm1⟩
    have hm1U := kernelMem_unpack hm1
    have hEq := hide_elim hRes
    rw [← hEq] at hr1 hr2 hr3 hm1U
    clear hm1 hEq hRes
    sym =>
      fsteps
      tactic =>
        dsimp only [RaiiPost]
        exact ⟨hr1, hr2, hr3, kernelMem_pack (by framecalc)⟩

/-- Combined `TRY(infer_type); TRY(whnf)` combinator handling both calls and RAII errors. -/
private theorem wp_try_infer_whnf {Γ : Env} {Q : Post [Ty.bool, i64, i32]} {X : XPost}
    {k k' : Nat} {pEnv pLctx arg fuel pDiag : BitVec 64} {origEn : BitVec 32}
    {okCont : Tup Val [Ty.bool, i64, i32] → Expr Val Cont [Ty.bool, i64, i32]}
    {h1 h2 : InlineHint} {mCur : Mem 64}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dCur : lean__Diagnostics} {R : Mem 64 → Prop}
    {resSpec : KRes} {contSpec : BitVec 64 → lean__Diagnostics → KRes}
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec r m' → Q r m')
    (hk' : k' < k) (hf' : (fuel - 1#64).toNat = k')
    (hEnvWf : EnvWf env cs nodes) (hLctxWf : LocalCtxWf lctx ls)
    (hmCur : KernelMem pEnv env cs nodes pLctx lctx ls pDiag dCur R mCur)
    (hRes : Hide (resSpec =
      tryKRes (Spec.inferType cs nodes ls arg dCur k') fun ty d1 =>
      tryKRes (Spec.whnf cs nodes ls ty d1 k') contSpec))
    (hOk : ∀ (r : Tup Val [Ty.bool, i64, i32]) (m2 : Mem 64) (d2 : lean__Diagnostics),
      (Eq (env.At pEnv) ⋆ Eq (d2.At pDiag) ⋆
        (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
          LocalCtxAt pLctx lctx ls ⋆ R)) m2 →
      KernelMem pEnv env cs nodes pLctx lctx ls pDiag d2 R m2 →
      Hide (resSpec = contSpec r.2.1 d2) →
      wp Γ Q X (okCont r) m2) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__infer_type"
        (Arg.var pEnv, Arg.var pLctx, Arg.var arg, Arg.var (fuel - 1#64),
          Arg.var pDiag, PUnit.unit)
        (fun r1 => Expr.jnz (Arg.var r1.1)
          (Expr.let_ (op2 (OpCode.sub i64) (Arg.var fuel) (Arg.imm 1#64)) fun rf =>
            Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__whnf"
              (Arg.var pEnv, Arg.var pLctx, Arg.var r1.2.1, Arg.var rf.1,
                Arg.var pDiag, PUnit.unit)
              (fun r2 => Expr.jnz (Arg.var r2.1) (okCont r2)
                (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
                  (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r2.2.2.1, PUnit.unit))))
              h2)
          (Expr.store (t := i32) (Arg.var origEn) (Arg.var pDiag)
            (Expr.ret (Arg.imm false, Arg.imm 0#64, Arg.var r1.2.2.1, PUnit.unit))))
        h1) mCur := by
  refine wp_try_infer hInfer hQOn hk' hf' hEnvWf hLctxWf hmCur hRes
    fun _ m1 _ _ hm1 hRes1 => ?_
  apply wp_let_sub
  exact wp_try_whnf hWhnf hQOn hk' hf' hEnvWf hLctxWf hm1 hRes1 hOk

private theorem raii_err_of_eq {pEnv pLctx pDiag : BitVec 64} {origEn code : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hRes : resSpec = errRes code d)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ d with enabled := origEn, last_err := BitVec.setWidth 64 code } :
        lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec
      (false, 0#64, code, ()) m := by
  rw [hRes]; exact ⟨rfl, rfl, rfl, kernelMem_pack hm⟩

private theorem raii_ok_of_eq {pEnv pLctx pDiag v v' : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hRes : resSpec = okRes v' d) (hv : v = v')
    (hm : (Eq (env.At pEnv) ⋆ Eq (({ d with enabled := origEn } : lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec
      (true, v, 0#32, ()) m := by
  rw [hRes]; exact ⟨rfl, hv, rfl, kernelMem_pack hm⟩

private theorem raii_not_sort {pEnv pLctx pDiag w : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec k : KRes} {m : Mem 64}
    (hRes : Hide (resSpec = if !isSort w then errRes 7#32 d else k)) (hns : isSort w = false)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ d with enabled := origEn, last_err := 7#64 } : lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec
      (false, 0#64, 7#32, ()) m :=
  raii_err_of_eq (by rw [hide_elim hRes, hns]; rfl) hm

private theorem hide_sort_ok {resSpec k : KRes} {w : BitVec 64} {d : lean__Diagnostics}
    (hRes : Hide (resSpec = if !isSort w then errRes 7#32 d else k))
    (hs : isSort w = true) : Hide (resSpec = k) :=
  hide_intro (by rw [hide_elim hRes, hs]; rfl)

private theorem raii_node_none {pEnv pLctx pDiag x : BitVec 64} {origEn code : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes}
    {f : lean__ExprNode → KRes} {m : Mem 64}
    (hRes : Hide (resSpec = match getNode? nodes x with | none => errRes code d | some p => f p))
    (hgn : getNode? nodes x = none)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ d with enabled := origEn, last_err := BitVec.setWidth 64 code } :
        lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec
      (false, 0#64, code, ()) m :=
  raii_err_of_eq (by rw [hide_elim hRes, hgn]) hm

private theorem raii_pi_ne {pEnv pLctx pDiag x : BitVec 64} {origEn code : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {piNd : lean__ExprNode}
    {f : lean__ExprNode → KRes} {m : Mem 64}
    (hRes : Hide (resSpec = match getNode? nodes x with
      | none => errRes code d
      | some p => if p.m_tag != 7#8 then errRes code d else f p))
    (hgn : getNode? nodes x = some piNd) (hne : piNd.m_tag ≠ 7#8)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ d with enabled := origEn, last_err := BitVec.setWidth 64 code } :
        lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec
      (false, 0#64, code, ()) m :=
  raii_err_of_eq (by
    rw [hide_elim hRes, hgn]; dsimp only
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]) hm

private theorem hide_pi_ok {nodes : List lean__ExprNode} {x : BitVec 64} {code : BitVec 32}
    {d : lean__Diagnostics} {resSpec : KRes} {piNd : lean__ExprNode} {f : lean__ExprNode → KRes}
    (hRes : Hide (resSpec = match getNode? nodes x with
      | none => errRes code d
      | some p => if p.m_tag != 7#8 then errRes code d else f p))
    (hgn : getNode? nodes x = some piNd) (heq : piNd.m_tag = 7#8) :
    Hide (resSpec = f piNd) :=
  hide_intro (by
    rw [hide_elim hRes, hgn]; dsimp only
    simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])

private theorem raii_eq_zero {pEnv pLctx pDiag eq : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec k : KRes} {m : Mem 64}
    (hRes : Hide (resSpec = if eq == 0#64 then errRes 5#32 d else k)) (hz : eq = 0#64)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ d with enabled := origEn, last_err := 5#64 } : lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec
      (false, 0#64, 5#32, ()) m :=
  raii_err_of_eq (by rw [hide_elim hRes, hz]; rfl) hm

private theorem hide_eq_nz {resSpec k : KRes} {eq : BitVec 64} {d : lean__Diagnostics}
    (hRes : Hide (resSpec = if eq == 0#64 then errRes 5#32 d else k))
    (hnz : eq ≠ 0#64) : Hide (resSpec = k) :=
  hide_intro (by rw [hide_elim hRes]; simp only [beq_iff_eq, hnz, ↓reduceIte])

private theorem substLevels_sort_param {ty lvl : BitVec 64}
    (h1 : (ty &&& 1#64) ≠ 0#64) (h2 : ((ty >>> 1) &&& 7#64) = 3#64)
    (h3 : (((ty >>> 4) &&& 0xFFFFFF#64) &&& 0xF#64) = 1#64)
    (h4 : ((((ty >>> 4) &&& 0xFFFFFF#64) >>> 4) &&& 0xF#64) = (0#64 &&& 0xF#64)) :
    ((1#64 ||| 3#64 <<< 1) |||
      ((((lvl &&& 255#64) |||
        ((((lvl >>> 8) &&& 65535#64) +
          ((((ty >>> 4) &&& 16777215#64) >>> 8) &&& 65535#64)) &&& 65535#64) <<< 8) &&&
        16777215#64) <<< 4)) = substLevelsSpec ty 0#64 lvl := by
  unfold substLevelsSpec; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
  unfold levelSubst; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h3, h4⟩)]
  exact mkSort_of_raw _

private theorem substLevels_sort_noparam {ty lvl : BitVec 64}
    (h1 : (ty &&& 1#64) ≠ 0#64) (h2 : ((ty >>> 1) &&& 7#64) = 3#64)
    (hnp : ¬ ((((ty >>> 4) &&& 0xFFFFFF#64) &&& 0xF#64) = 1#64 ∧
      ((((ty >>> 4) &&& 0xFFFFFF#64) >>> 4) &&& 0xF#64) = (0#64 &&& 0xF#64))) :
    ((1#64 ||| 3#64 <<< 1) |||
      ((((ty >>> 4) &&& 16777215#64) &&& 16777215#64) <<< 4)) = substLevelsSpec ty 0#64 lvl := by
  unfold substLevelsSpec; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
  unfold levelSubst; rw [ite_eq_right_of_eq_false _ _ (eq_false hnp)]
  exact mkSort_of_raw _

private theorem substLevels_other {ty lvl : BitVec 64}
    (h : ¬ ((ty &&& 1#64) ≠ 0#64 ∧ ((ty >>> 1) &&& 7#64) = 3#64)) :
    ty = substLevelsSpec ty 0#64 lvl := by
  unfold substLevelsSpec; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

private theorem imax_zero_eq {u v : BitVec 64} (hv0 : v = 0#64) :
    ((1#64 ||| 3#64 <<< 1) ||| (0#64 &&& 16777215#64) <<< 4) = mkSort (levelImax u v) := by
  unfold levelImax; rw [ite_eq_left_of_eq_true _ _ (eq_true hv0)]; exact mkSort_of_raw _

private theorem imax_nat_le_eq {u v : BitVec 64} (hv0 : v ≠ 0#64)
    (hu0 : (u &&& 0xF#64) = 0#64) (hv0k : (v &&& 0xF#64) = 0#64)
    (hle : ((v >>> 8) &&& 0xFFFF#64).toNat ≤ ((u >>> 8) &&& 0xFFFF#64).toNat) :
    ((1#64 ||| 3#64 <<< 1) |||
      ((((u >>> 8) &&& 65535#64) <<< 8) &&& 16777215#64) <<< 4) = mkSort (levelImax u v) := by
  unfold levelImax
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hu0, hv0k⟩)]
  dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true (BitVec.le_def.mpr hle))]
  exact mkSort_of_raw _

private theorem imax_nat_gt_eq {u v : BitVec 64} (hv0 : v ≠ 0#64)
    (hu0 : (u &&& 0xF#64) = 0#64) (hv0k : (v &&& 0xF#64) = 0#64)
    (hgt : ¬ ((v >>> 8) &&& 0xFFFF#64).toNat ≤ ((u >>> 8) &&& 0xFFFF#64).toNat) :
    ((1#64 ||| 3#64 <<< 1) |||
      ((((v >>> 8) &&& 65535#64) <<< 8) &&& 16777215#64) <<< 4) = mkSort (levelImax u v) := by
  unfold levelImax
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hu0, hv0k⟩)]
  dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hgt (BitVec.le_def.mp h)))]
  exact mkSort_of_raw _

private theorem imax_nonnat_eq {u v : BitVec 64} (hv0 : v ≠ 0#64)
    (hnn : ¬ ((u &&& 0xF#64) = 0#64 ∧ (v &&& 0xF#64) = 0#64)) :
    ((1#64 ||| 3#64 <<< 1) ||| (v &&& 16777215#64) <<< 4) = mkSort (levelImax u v) := by
  unfold levelImax
  rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
      ite_eq_right_of_eq_false _ _ (eq_false hnn)]
  exact mkSort_of_raw _

private abbrev bvar0Raw : BitVec 64 :=
  (1#64 ||| 0#64 <<< 1) ||| (0#64 &&& 268435455#64) <<< 4

private theorem bvar0_raw_eq : bvar0Raw = 1#64 := by decide

private theorem raii_imax_ok {pEnv pLctx pDiag w v u : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {d : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hRes : Hide (resSpec = if !isSort w then errRes 7#32 d
      else okRes (mkSort (levelImax u (asLevel w))) d))
    (hs1 : (w &&& 1#64) ≠ 0#64) (hs2 : ((w >>> 1) &&& 7#64) = 3#64)
    (hv : v = mkSort (levelImax u (asLevel w)))
    (hm : (Eq (env.At pEnv) ⋆ Eq ({ d with enabled := origEn }.At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec (true, v, 0#32, ()) m :=
  raii_ok_of_eq (hide_elim (hide_sort_ok hRes ((isSort_true_iff w).mpr ⟨hs1, hs2⟩))) hv hm

private theorem raii_infer_bad_node {pEnv pLctx pDiag e fuel : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dOn : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hRes : Hide (resSpec = Spec.inferType cs nodes ls e dOn fuel.toNat))
    (hne : fuel ≠ 0#64) (hsc : isScalar e = false) (hgn : getNode? nodes e = none)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ enabled := origEn, checks := dOn.checks + 1#32,
             last_err := 9#64 } : lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec (false, 0#64, 9#32, ()) m := by
  have ⟨hpos, _⟩ := bv64_sub1_toNat hne
  have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
  rw [hide_elim hRes, hfn]; unfold inferType
  simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn]
  dsimp only [RaiiPost, errRes]
  exact ⟨rfl, rfl, rfl, kernelMem_pack hm⟩

private theorem raii_infer_mvar {pEnv pLctx pDiag e fuel : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dOn : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hRes : Hide (resSpec = Spec.inferType cs nodes ls e dOn fuel.toNat))
    (hne : fuel ≠ 0#64) (hsc : isScalar e = true) (htag : scalarTag e = 2#64)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ enabled := origEn, checks := dOn.checks + 1#32,
             last_err := 3#64 } : lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec (false, 0#64, 3#32, ()) m := by
  have ⟨hpos, _⟩ := bv64_sub1_toNat hne
  have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
  rw [hide_elim hRes, hfn]; unfold inferType
  simp only [hsc, ↓reduceIte, htag, beq_self_eq_true]
  dsimp only [RaiiPost, errRes]
  exact ⟨rfl, rfl, rfl, kernelMem_pack hm⟩

private theorem raii_infer_bvar {pEnv pLctx pDiag e fuel : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dOn : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hRes : Hide (resSpec = Spec.inferType cs nodes ls e dOn fuel.toNat))
    (hne : fuel ≠ 0#64) (hsc : isScalar e = true) (ht0 : scalarTag e = 0#64)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ enabled := origEn, checks := dOn.checks + 1#32,
             last_err := 4#64 } : lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec (false, 0#64, 4#32, ()) m := by
  have ⟨hpos, _⟩ := bv64_sub1_toNat hne
  have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
  rw [hide_elim hRes, hfn]; unfold inferType
  simp only [hsc, ↓reduceIte, ht0, beq_self_eq_true,
    show (0#64 == 2#64) = false by decide, Bool.false_eq_true]
  dsimp only [RaiiPost, errRes]
  exact ⟨rfl, rfl, rfl, kernelMem_pack hm⟩

private theorem raii_infer_bad_scalar {pEnv pLctx pDiag e fuel : BitVec 64} {origEn : BitVec 32}
    {env : lean__Environment} {cs : List lean__ConstEntry} {nodes : List lean__ExprNode}
    {lctx : lean__LocalCtx} {ls : List lean__LocalEntry}
    {dOn : lean__Diagnostics} {R : Mem 64 → Prop} {resSpec : KRes} {m : Mem 64}
    (hRes : Hide (resSpec = Spec.inferType cs nodes ls e dOn fuel.toNat))
    (hne : fuel ≠ 0#64) (hsc : isScalar e = true)
    (ht2 : scalarTag e ≠ 2#64) (ht0 : scalarTag e ≠ 0#64)
    (ht1 : scalarTag e ≠ 1#64) (ht3 : scalarTag e ≠ 3#64)
    (hm : (Eq (env.At pEnv) ⋆
      Eq (({ enabled := origEn, checks := dOn.checks + 1#32,
             last_err := 9#64 } : lean__Diagnostics).At pDiag) ⋆
      (ConstTableAt env.m_consts cs ⋆ ExprDagAt env.m_nodes nodes ⋆
        LocalCtxAt pLctx lctx ls ⋆ R)) m) :
    RaiiPost pEnv env cs nodes pLctx lctx ls pDiag origEn R resSpec (false, 0#64, 9#32, ()) m := by
  have ⟨hpos, _⟩ := bv64_sub1_toNat hne
  have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
  rw [hide_elim hRes, hfn]; unfold inferType
  simp only [hsc, ↓reduceIte, beq_iff_eq, ht2, ht0, ht1, ht3]
  dsimp only [RaiiPost, errRes]
  exact ⟨rfl, rfl, rfl, kernelMem_pack hm⟩

set_option maxHeartbeats 800000 in
public theorem infer_type_step_wp (Γ : Env) (k : Nat)
    (hFind : ∀ xs m Q X, EnvFindSpec xs m Q X →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hLctx : ∀ xs m Q X, LctxFindSpec xs m Q X →
      Γ "lean__LocalCtx__find_type" [i64, i64] [Ty.bool, i64] xs m Q X)
    (hWhnf : ∀ k' < k, ∀ xs m Q X, WhnfSpec k' xs m Q X →
      Γ "lean__whnf" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hDefEq : ∀ k' < k, ∀ xs m Q X, IsDefEqSpec k' xs m Q X →
      Γ "lean__is_def_eq" [i64, i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X)
    (hInfer : ∀ k' < k, ∀ xs m Q X, InferTypeSpec k' xs m Q X →
      Γ "lean__infer_type" [i64, i64, i64, i64, i64] [Ty.bool, i64, i32] xs m Q X) :
    ∀ xs m Q X, InferTypeSpec k xs m Q X → Func.wp Γ lean__infer_type_body xs m Q X := by
  rintro ⟨pEnv, pLctx, e, fuel, pDiag, ⟨⟩⟩ m Q X
    ⟨hfuel, env, cs, nodes, lctx, ls, diag, R, hEnvWf, hLctxWf, hm, hQ⟩
  let dOn : lean__Diagnostics := { diag with enabled := 1#32 }
  have hQOn : ∀ r m',
      RaiiPost pEnv env cs nodes pLctx lctx ls pDiag diag.enabled R
        (Spec.inferType cs nodes ls e dOn fuel.toNat) r m' → Q r m' :=
    fun r m' ⟨h1, h2, h3, hm'⟩ =>
      hQ r m' (kResPost_of_shift (inferType_enabled_shift cs nodes ls e diag 1#32 fuel.toNat)
        h1 h2 h3 hm')
  clear hQ
  generalize hRes0 : Spec.inferType cs nodes ls e dOn fuel.toNat = resSpec at hQOn
  have hRes : Hide (resSpec = Spec.inferType cs nodes ls e dOn fuel.toNat) := hide_intro hRes0.symm
  clear hRes0
  have hmUnpack := kernelMem_unpack hm
  dsimp only [Func.wp, lean__infer_type_body]
  sym =>
    fsteps
    · tactic =>
        have hf0 : fuel = 0#64 := by assumption
        subst hf0
        exact raii_err_of_eq (by rw [hide_elim hRes]; rfl) (by dsimp only [dOn]; framecalc)
    · tactic =>
        exact raii_infer_mvar hRes (by assumption) ((isScalar_true_iff e).mpr (by assumption))
          (by assumption) (by dsimp only [dOn]; framecalc)
    · tactic =>
        exact raii_infer_bvar hRes (by assumption) ((isScalar_true_iff e).mpr (by assumption))
          (by assumption) (by dsimp only [dOn]; framecalc)
    · tactic =>
        have ⟨hpos, _⟩ := bv64_sub1_toNat (by assumption : fuel ≠ 0#64)
        have hsc := (isScalar_true_iff e).mpr (by assumption)
        have ht1 : scalarTag e = 1#64 := by assumption
        let d1On : lean__Diagnostics := { dOn with checks := dOn.checks + 1#32 }
        have hres := hide_intro (by
          rw [hide_elim hRes, show fuel.toNat = (fuel.toNat - 1) + 1 by omega]; unfold inferType
          dsimp only
          simp only [hsc, ↓reduceIte, ht1, show (1#64 == 2#64) = false by decide,
            show (1#64 == 0#64) = false by decide, beq_self_eq_true, Bool.false_eq_true]
          rfl : resSpec = match findLocal ls (scalarPayload e) with
            | none => errRes 4#32 d1On | some ty => okRes ty d1On)
        refine wp_bind_mem (d := d1On) (by dsimp only [d1On, dOn]; framecalc) fun m1 hm1U hm1 => ?_
        clear hm hmUnpack; rw [wp]; dsimp only [vals, Arg.val]
        refine ⟨fun r m' => (match findLocal ls (scalarPayload e) with
            | some ty => r.1 = true ∧ r.2.1 = ty | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m1,
          X, hLctx _ _ _ X ⟨lctx, ls, EnvAt pEnv env cs nodes ⋆ DiagAt pDiag d1On ⋆ R,
            hLctxWf, by unfold KernelMem at hm1; framecalc, fun r hr => ⟨hr, rfl⟩⟩,
          ?_, fun _ _ _ _ h => h⟩
        intro rF mF ⟨hrF, hmF⟩; subst hmF
        cases hfl : findLocal ls (scalarPayload e) with
        | none =>
          rw [hfl] at hrF; rcases hrF with ⟨hr1, _⟩
          sym =>
            fsteps; all_goals tactic =>
              try (rw [hr1] at *; contradiction)
              exact raii_err_of_eq (by rw [hide_elim hres, hfl]; rfl)
                (by dsimp only [d1On, dOn]; framecalc)
        | some ty =>
          rw [hfl] at hrF; rcases hrF with ⟨hr1, hr2⟩
          sym =>
            fsteps; all_goals tactic =>
              try (rw [hr1] at *; contradiction)
              exact raii_ok_of_eq (by rw [hide_elim hres, hfl]) hr2
                (by dsimp only [d1On, dOn]; framecalc)
    · tactic =>
        have ⟨hpos, _⟩ := bv64_sub1_toNat (by assumption : fuel ≠ 0#64)
        have hsc := (isScalar_true_iff e).mpr (by assumption)
        have ht3 : scalarTag e = 3#64 := by assumption
        exact raii_ok_of_eq (by
          rw [hide_elim hRes, show fuel.toNat = (fuel.toNat - 1) + 1 by omega]; unfold inferType
          simp only [hsc, ↓reduceIte, ht3, show (3#64 == 2#64) = false by decide,
            show (3#64 == 0#64) = false by decide, show (3#64 == 1#64) = false by decide,
            beq_self_eq_true, Bool.false_eq_true]; rfl)
          (mkSort_succ_eq e) (by dsimp only [dOn]; framecalc)
    · tactic =>
        exact raii_infer_bad_scalar hRes (by assumption) ((isScalar_true_iff e).mpr (by assumption))
          (by assumption) (by assumption) (by assumption) (by assumption)
          (by dsimp only [dOn]; framecalc)
    · tactic =>
        exact raii_infer_bad_node hRes (by assumption) ((isScalar_false_iff e).mpr (by assumption))
          (getNode?_eq_none_of_ge (nodeIdx_ge_of_le hEnvWf.2.1 (by assumption)))
          (by dsimp only [dOn]; framecalc)
    · tactic =>
        have ⟨hpos, hsub⟩ := bv64_sub1_toNat (by assumption : fuel ≠ 0#64)
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc := (isScalar_false_iff e).mpr (by assumption)
        have hndT := (isNode_true_iff e).mpr ⟨by assumption, by assumption⟩
        have hlt := nodeIdx_lt_of_not_le hEnvWf.2.1 (by assumption)
        have hgn := getNode?_eq_some hndT hlt
        let d1On : lean__Diagnostics := { dOn with checks := dOn.checks + 1#32 }
        refine wp_bind_mem (d := d1On) (by dsimp only [d1On, dOn]; framecalc) fun m1 hm1U hm1 => ?_
        rename_i _mA _hmA _hcA _mB _hmB _hcB _J1 _hJ1 _hc1 _hc2 _hc3
        clear _hmB _mB _hmA _mA _hJ1 _J1 hJ J _hcA _hcB _hc1 _hc2 _hc3 hc hm hmUnpack m
        obtain ⟨RestNd, hNd⟩ := kernelMem_focus_node hEnvWf hlt hm1
        generalize hndEq : nodes[nodeIdx e] = nd at hgn hNd
        have hk' : fuel.toNat - 1 < k := by omega
        sym =>
          fsteps
          · tactic =>
              -- Node 0: `CONST` (`nd.m_tag == 4`)
              have htag := bv8_setWidth32_eq (by decide) (by assumption : _ = 4#32)
              have hResC := hide_intro (((hide_elim hRes).trans
                (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
                (inferType_const hsc hgn htag))
              rw [wp]; dsimp only [vals, Arg.val]
              refine ⟨fun r m' => (match findConst cs nd.a0 with
                  | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
                  | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m1,
                X, hFind _ _ _ X ⟨env, cs, nodes, LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag d1On ⋆ R,
                  hEnvWf, by unfold KernelMem at hm1; framecalc, fun r hr => ⟨hr, rfl⟩⟩,
                ?_, fun _ _ _ _ h => h⟩
              intro rF mF ⟨hrF, hmF⟩; subst hmF; rcases rF with ⟨rF1, rF2, ⟨⟩⟩
              cases hfc : findConst cs nd.a0 with
              | none =>
                rw [hfc] at hrF; rcases hrF with ⟨rfl, rfl⟩
                sym =>
                  fsteps; tactic =>
                    exact raii_err_of_eq (by rw [hide_elim hResC, hfc]; rfl)
                      (by dsimp only [d1On, dOn]; framecalc)
              | some ci =>
                rw [hfc] at hrF; rcases hrF with ⟨rfl, rfl⟩
                have hciLt := findConst_lt hfc
                have hcsGet := List.getElem?_eq_getElem hciLt
                obtain ⟨RestCe, hCe⟩ := kernelMem_focus_const hEnvWf hciLt hm1
                generalize hceEq : cs[ci] = ce at hcsGet hCe
                rw [← bv64_ofNat_succ_sub1 hciLt hEnvWf.2.2.1] at hCe
                have hResCe : resSpec = okRes (substLevelsSpec ce.type_raw 0#64 nd.a1) d1On := by
                  rw [hide_elim hResC, hfc]; dsimp only; rw [hcsGet]
                sym =>
                  fsteps
                  · tactic =>
                      exact raii_ok_of_eq hResCe
                        (substLevels_sort_param (by assumption) (by assumption)
                          (by assumption) (by assumption))
                        (by dsimp only [d1On, dOn]; framecalc)
                  · tactic =>
                      exact raii_ok_of_eq hResCe
                        (substLevels_sort_noparam (by assumption) (by assumption)
                          (fun ⟨_, h⟩ => absurd h (by assumption)))
                        (by dsimp only [d1On, dOn]; framecalc)
                  · tactic =>
                      exact raii_ok_of_eq hResCe
                        (substLevels_sort_noparam (by assumption) (by assumption)
                          (fun ⟨h, _⟩ => absurd h (by assumption)))
                        (by dsimp only [d1On, dOn]; framecalc)
                  · tactic =>
                      exact raii_ok_of_eq hResCe
                        (substLevels_other (fun ⟨_, h⟩ => absurd h (by assumption)))
                        (by dsimp only [d1On, dOn]; framecalc)
                  · tactic =>
                      exact raii_ok_of_eq hResCe
                        (substLevels_other (fun ⟨h, _⟩ => h (by assumption)))
                        (by dsimp only [d1On, dOn]; framecalc)
          · tactic =>
              -- Node 1: `APP` (`nd.m_tag == 5`)
              have htag := bv8_setWidth32_eq (by decide) (by assumption : _ = 5#32)
              have hResApp := hide_intro (((hide_elim hRes).trans
                (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
                (inferType_app hsc hgn htag))
              refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm1 hResApp
                fun rFnTyW m3 d3 hm3U hm3 hRes3 => ?_
              clear hm1U hm1 hNd RestNd hResApp
              let fnTyW : BitVec 64 := rFnTyW.2.1
              sym =>
                fsteps
                · tactic =>
                    exact raii_node_none hRes3
                      (getNode?_eq_none_of_ge (nodeIdx_ge_of_le hEnvWf.2.1 (by assumption)))
                      (by framecalc)
                · tactic =>
                    have hndPi := (isNode_true_iff fnTyW).mpr ⟨by assumption, by assumption⟩
                    have hltPi := nodeIdx_lt_of_not_le hEnvWf.2.1 (by assumption)
                    have hgnPi := getNode?_eq_some hndPi hltPi
                    obtain ⟨RestPi, hPi⟩ := kernelMem_focus_node hEnvWf hltPi hm3
                    generalize hpiEq : nodes[nodeIdx fnTyW] = piNd at hgnPi hPi
                    obtain ⟨RestNd3, hNd3⟩ := kernelMem_focus_node hEnvWf hlt hm3
                    rw [hndEq] at hNd3
                    sym =>
                      fsteps
                      · tactic =>
                          exact raii_pi_ne hRes3 hgnPi
                            (bv8_setWidth32_ne (c := 7) (by decide) (by assumption)) (by framecalc)
                      · tactic =>
                          have hRes4 := hide_pi_ok hRes3 hgnPi
                            (bv8_setWidth32_eq (c := 7) (by decide) (by assumption))
                          refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
                            fun rArgTy m4 d4 hm4U hm4 hRes5 => ?_
                          clear hm3U hm3 hPi RestPi hNd3 RestNd3 hRes3 hRes4
                          obtain ⟨RestPi4, hPi4⟩ := kernelMem_focus_node hEnvWf hltPi hm4
                          rw [hpiEq] at hPi4
                          sym =>
                            fsteps; tactic =>
                              refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm4 hRes5
                                fun rEqOk m5 d5 hm5U hm5 hRes6 => ?_
                              clear hm4U hm4 hPi4 RestPi4 hRes5
                              obtain ⟨RestPi5, hPi5⟩ := kernelMem_focus_node hEnvWf hltPi hm5
                              rw [hpiEq] at hPi5
                              obtain ⟨RestNd5, hNd5⟩ := kernelMem_focus_node hEnvWf hlt hm5
                              rw [hndEq] at hNd5
                              sym =>
                                fsteps
                                · tactic =>
                                    exact raii_eq_zero hRes6 (by assumption) (by framecalc)
                                · tactic =>
                                    have hbv : piNd.a1 = 1#64 := by
                                      have h1 : piNd.a1 = bvar0Raw := by assumption
                                      rwa [bvar0_raw_eq] at h1
                                    exact raii_ok_of_eq (by
                                      rw [hide_elim (hide_eq_nz hRes6 (by assumption))]
                                      simp only [instantiateBVar0Spec, hbv, ↓reduceIte]; rfl) rfl
                                      (by framecalc)
                                · tactic =>
                                    have hbv : piNd.a1 ≠ 1#64 := by
                                      have h1 : piNd.a1 ≠ bvar0Raw := by assumption
                                      rwa [bvar0_raw_eq] at h1
                                    exact raii_ok_of_eq (by
                                      rw [hide_elim (hide_eq_nz hRes6 (by assumption))]
                                      simp only [instantiateBVar0Spec, hbv, ↓reduceIte]; rfl) rfl
                                      (by framecalc)
                · tactic =>
                    exact raii_node_none hRes3
                      (getNode?_eq_none_of_false
                        ((isNode_false_iff fnTyW).mpr (Or.inr (by assumption)))) (by framecalc)
                · tactic =>
                    exact raii_node_none hRes3
                      (getNode?_eq_none_of_false
                        ((isNode_false_iff fnTyW).mpr (Or.inl (by assumption)))) (by framecalc)
          · tactic =>
              -- Node 2: `FORALL` (`nd.m_tag == 7`)
              have htag := bv8_setWidth32_eq (by decide) (by assumption : _ = 7#32)
              have hResF := hide_intro (((hide_elim hRes).trans
                (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
                (inferType_forall hsc hgn htag))
              refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm1 hResF
                fun rDW m3 d3 hm3U hm3 hRes3 => ?_
              clear hm1U hm1 hNd RestNd hResF
              obtain ⟨RestNd3, hNd3⟩ := kernelMem_focus_node hEnvWf hlt hm3
              rw [hndEq] at hNd3
              sym =>
                fsteps
                · tactic =>
                    exact raii_not_sort hRes3 (isSort_false_of_ne_tag (by assumption))
                      (by framecalc)
                · tactic =>
                    have hRes4 := hide_sort_ok hRes3
                      ((isSort_true_iff rDW.2.1).mpr ⟨by assumption, by assumption⟩)
                    refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
                      fun rCW m5 d5 hm5U hm5 hRes6 => ?_
                    clear hm3U hm3 hNd3 RestNd3 hRes3 hRes4
                    sym =>
                      fsteps
                      · tactic =>
                          exact raii_not_sort hRes6 (isSort_false_of_ne_tag (by assumption))
                            (by framecalc)
                      · tactic =>
                          exact raii_imax_ok hRes6 (by assumption) (by assumption)
                            (imax_zero_eq (by assumption)) (by framecalc)
                      · tactic =>
                          exact raii_imax_ok hRes6 (by assumption) (by assumption)
                            (imax_nat_le_eq (by assumption) (by assumption) (by assumption)
                              (by assumption)) (by framecalc)
                      · tactic =>
                          exact raii_imax_ok hRes6 (by assumption) (by assumption)
                            (imax_nat_gt_eq (by assumption) (by assumption) (by assumption)
                              (by assumption)) (by framecalc)
                      · tactic =>
                          exact raii_imax_ok hRes6 (by assumption) (by assumption)
                            (imax_nonnat_eq (by assumption)
                              (fun ⟨_, h⟩ => absurd h (by assumption))) (by framecalc)
                      · tactic =>
                          exact raii_imax_ok hRes6 (by assumption) (by assumption)
                            (imax_nonnat_eq (by assumption)
                              (fun ⟨h, _⟩ => absurd h (by assumption))) (by framecalc)
                      · tactic =>
                          exact raii_not_sort hRes6 (isSort_false_of_not_scalar (by assumption))
                            (by framecalc)
                · tactic =>
                    exact raii_not_sort hRes3 (isSort_false_of_not_scalar (by assumption))
                      (by framecalc)
          · tactic =>
              -- Node 3: `LAM` (`nd.m_tag == 6`)
              have htag := bv8_setWidth32_eq (by decide) (by assumption : _ = 6#32)
              have hResL := hide_intro (((hide_elim hRes).trans
                (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
                (inferType_lam hsc hgn htag))
              refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm1 hResL
                fun rDW m3 d3 hm3U hm3 hRes3 => ?_
              clear hm1U hm1 hNd RestNd hResL
              obtain ⟨RestNd3, hNd3⟩ := kernelMem_focus_node hEnvWf hlt hm3
              rw [hndEq] at hNd3
              sym =>
                fsteps
                · tactic =>
                    exact raii_not_sort hRes3 (isSort_false_of_ne_tag (by assumption))
                      (by framecalc)
                · tactic =>
                    have hRes4 := hide_sort_ok hRes3
                      ((isSort_true_iff rDW.2.1).mpr ⟨by assumption, by assumption⟩)
                    refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
                      fun rBTy m4 d4 hm4U hm4 hRes5 => ?_
                    clear hm3U hm3 hNd3 RestNd3 hRes3 hRes4
                    obtain ⟨RestNd4, hNd4⟩ := kernelMem_focus_node hEnvWf hlt hm4
                    rw [hndEq] at hNd4
                    sym =>
                      fsteps
                      · tactic =>
                          exact raii_node_none hRes5
                            (getNode?_eq_none_of_ge (nodeIdx_ge_of_le hEnvWf.2.1 (by assumption)))
                            (by framecalc)
                      · tactic =>
                          have hndPi := (isNode_true_iff nd.a2).mpr ⟨by assumption, by assumption⟩
                          have hltPi := nodeIdx_lt_of_not_le hEnvWf.2.1 (by assumption)
                          have hgnPi := getNode?_eq_some hndPi hltPi
                          obtain ⟨RestPi4, hPi4⟩ := kernelMem_focus_node hEnvWf hltPi hm4
                          generalize hpiEq : nodes[nodeIdx nd.a2] = piNd at hgnPi hPi4
                          sym =>
                            fsteps
                            · tactic =>
                                exact raii_pi_ne hRes5 hgnPi
                                  (bv8_setWidth32_ne (c := 7) (by decide) (by assumption))
                                  (by framecalc)
                            · tactic =>
                                have hRes6 := hide_pi_ok hRes5 hgnPi
                                  (bv8_setWidth32_eq (c := 7) (by decide) (by assumption))
                                refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm4 hRes6
                                  fun rEqD m5 d5 hm5U hm5 hRes7 => ?_
                                clear hm4U hm4 hNd4 RestNd4 hPi4 RestPi4 hRes5 hRes6
                                obtain ⟨RestPi5, hPi5⟩ := kernelMem_focus_node hEnvWf hltPi hm5
                                rw [hpiEq] at hPi5
                                sym =>
                                  fsteps
                                  · tactic =>
                                      exact raii_eq_zero hRes7 (by assumption) (by framecalc)
                                  · tactic =>
                                      have hRes8 := hide_eq_nz hRes7 (by assumption)
                                      refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm5
                                        hRes8 fun rEqC m6 d6 hm6U hm6 hRes9 => ?_
                                      clear hm5U hm5 hPi5 RestPi5 hRes7 hRes8
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            exact raii_eq_zero hRes9 (by assumption) (by framecalc)
                                        · tactic =>
                                            exact raii_ok_of_eq
                                              (hide_elim (hide_eq_nz hRes9 (by assumption)))
                                              rfl (by framecalc)
                      · tactic =>
                          exact raii_node_none hRes5
                            (getNode?_eq_none_of_false
                              ((isNode_false_iff nd.a2).mpr (Or.inr (by assumption))))
                            (by framecalc)
                      · tactic =>
                          exact raii_node_none hRes5
                            (getNode?_eq_none_of_false
                              ((isNode_false_iff nd.a2).mpr (Or.inl (by assumption))))
                            (by framecalc)
                · tactic =>
                    exact raii_not_sort hRes3 (isSort_false_of_not_scalar (by assumption))
                      (by framecalc)
          · tactic =>
              -- Node 4: `LET` (`nd.m_tag == 8`)
              have htag := bv8_setWidth32_eq (by decide) (by assumption : _ = 8#32)
              have hResLet := hide_intro (((hide_elim hRes).trans
                (congrArg (Spec.inferType cs nodes ls e dOn) hfn)).trans
                (inferType_let hsc hgn htag))
              refine wp_try_infer_whnf hInfer hWhnf hQOn hk' hsub hEnvWf hLctxWf hm1 hResLet
                fun rTW m3 d3 hm3U hm3 hRes3 => ?_
              clear hm1U hm1 hNd RestNd hResLet
              obtain ⟨RestNd3, hNd3⟩ := kernelMem_focus_node hEnvWf hlt hm3
              rw [hndEq] at hNd3
              sym =>
                fsteps
                · tactic =>
                    exact raii_not_sort hRes3 (isSort_false_of_ne_tag (by assumption))
                      (by framecalc)
                · tactic =>
                    have hRes4 := hide_sort_ok hRes3
                      ((isSort_true_iff rTW.2.1).mpr ⟨by assumption, by assumption⟩)
                    refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
                      fun rVTy m4 d4 hm4U hm4 hRes5 => ?_
                    clear hm3U hm3 hNd3 RestNd3 hRes3 hRes4
                    obtain ⟨RestNd4, hNd4⟩ := kernelMem_focus_node hEnvWf hlt hm4
                    rw [hndEq] at hNd4
                    sym =>
                      fsteps; tactic =>
                        refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm4 hRes5
                          fun rEqV m5 d5 hm5U hm5 hRes6 => ?_
                        clear hm4U hm4 hNd4 RestNd4 hRes5
                        obtain ⟨RestNd5, hNd5⟩ := kernelMem_focus_node hEnvWf hlt hm5
                        rw [hndEq] at hNd5
                        sym =>
                          fsteps
                          · tactic =>
                              exact raii_eq_zero hRes6 (by assumption) (by framecalc)
                          · tactic =>
                              have hbv : nd.a2 = 1#64 := by
                                have h1 : nd.a2 = bvar0Raw := by assumption
                                rwa [bvar0_raw_eq] at h1
                              exact wp_tail_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm5
                                (hide_intro (by
                                  rw [hide_elim (hide_eq_nz hRes6 (by assumption))]
                                  simp only [instantiateBVar0Spec, hbv, ↓reduceIte]))
                          · tactic =>
                              have hbv : nd.a2 ≠ 1#64 := by
                                have h1 : nd.a2 ≠ bvar0Raw := by assumption
                                rwa [bvar0_raw_eq] at h1
                              exact wp_tail_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm5
                                (hide_intro (by
                                  rw [hide_elim (hide_eq_nz hRes6 (by assumption))]
                                  simp only [instantiateBVar0Spec, hbv, ↓reduceIte]))
                · tactic =>
                    exact raii_not_sort hRes3 (isSort_false_of_not_scalar (by assumption))
                      (by framecalc)
          · tactic =>
              have ht4 := bv8_setWidth32_ne (c := 4) (by decide) (by assumption)
              have ht5 := bv8_setWidth32_ne (c := 5) (by decide) (by assumption)
              have ht7 := bv8_setWidth32_ne (c := 7) (by decide) (by assumption)
              have ht6 := bv8_setWidth32_ne (c := 6) (by decide) (by assumption)
              have ht8 := bv8_setWidth32_ne (c := 8) (by decide) (by assumption)
              exact raii_err_of_eq (by
                rw [hide_elim hRes, hfn]; unfold inferType
                simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, beq_iff_eq,
                  ht4, ht5, ht7, ht6, ht8]; rfl) (by dsimp only [d1On, dOn]; framecalc)
    · tactic =>
        exact raii_infer_bad_node hRes (by assumption) ((isScalar_false_iff e).mpr (by assumption))
          (getNode?_eq_none_of_false ((isNode_false_iff e).mpr (Or.inr (by assumption))))
          (by dsimp only [dOn]; framecalc)
    · tactic =>
        exact raii_infer_bad_node hRes (by assumption) ((isScalar_false_iff e).mpr (by assumption))
          (getNode?_eq_none_of_false ((isNode_false_iff e).mpr (Or.inl (by assumption))))
          (by dsimp only [dOn]; framecalc)

end LeanQbe.T.Examples.LeanKernelPrep.Proofs
