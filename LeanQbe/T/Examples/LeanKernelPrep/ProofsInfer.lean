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

/-- Irreducible wrapper preventing `fsteps`/`grind` from indexing or reducing pure `Spec` equations. -/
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
  rw [wp]; simpa [op2, Op.wp, OpCode.wp, lift2, vals, Arg.val] using h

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
    (hn : ¬ len.toNat ≤ (2 ^ 64 - BitVec.toNat (1#64) + (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64) :
    nodeIdx e < n := by
  have hsub : ((e >>> 3) - 1#64).toNat =
      (2 ^ 64 - BitVec.toNat (1#64) + (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; rfl
  unfold nodeIdx
  omega

private theorem nodeIdx_ge_of_le {e len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (hl : len.toNat ≤ (2 ^ 64 - BitVec.toNat (1#64) + (e >>> (3#64 : BitVec 64)).toNat) % 2 ^ 64) :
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
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [Ty.bool, i64, i32]) "lean__is_def_eq"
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
  have hRes : Hide (resSpec = Spec.inferType cs nodes ls e dOn fuel.toNat) :=
    hide_intro hRes0.symm
  clear hRes0
  have hmUnpack := kernelMem_unpack hm
  dsimp only [Func.wp, lean__infer_type_body]
  sym =>
    fsteps
    · tactic =>
        -- Goal 0: `fuel == 0` -> `OUT_OF_FUEL (8)`
        have hf0 : fuel = 0#64 := by assumption
        subst hf0
        rw [hide_elim hRes]
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [h0]
        dsimp only [RaiiPost, inferType, errRes, dOn]
        refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 1: scalar `MVAR` (`stag == 2`) -> `HAS_METAVARS (3)`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, _⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have htag : scalarTag e = 2#64 := by assumption
        rw [hide_elim hRes, hfn]; unfold inferType
        simp only [hsc, ↓reduceIte, htag, beq_self_eq_true]
        dsimp only [RaiiPost, errRes, dOn]
        refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 2: scalar `BVAR` (`stag == 0`) -> `HAS_FREE_VARS (4)`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, _⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have ht0 : scalarTag e = 0#64 := by assumption
        rw [hide_elim hRes, hfn]; unfold inferType
        simp only [hsc, ↓reduceIte, ht0, beq_self_eq_true,
          show (0#64 == 2#64) = false by decide, Bool.false_eq_true]
        dsimp only [RaiiPost, errRes, dOn]
        refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 3: scalar `FVAR` (`stag == 1`) -> `lctx.find_type(e.scalar_payload())`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, _⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have ht1 : scalarTag e = 1#64 := by assumption
        let d1On : lean__Diagnostics := { dOn with checks := dOn.checks + 1#32 }
        have hres : Hide (resSpec =
            match findLocal ls (scalarPayload e) with
            | none => errRes 4#32 d1On
            | some ty => okRes ty d1On) := hide_intro (by
          rw [hide_elim hRes, hfn]; unfold inferType; dsimp only
          simp only [hsc, ↓reduceIte, ht1,
            show (1#64 == 2#64) = false by decide,
            show (1#64 == 0#64) = false by decide,
            beq_self_eq_true, Bool.false_eq_true]
          rfl)
        refine wp_bind_mem (d := d1On) (by dsimp only [d1On, dOn]; framecalc) fun m1 hm1U hm1 => ?_
        clear hm hmUnpack
        rw [wp]; dsimp only [vals, Arg.val]
        let PLctx : Post [Ty.bool, i64] := fun r m' =>
          (match findLocal ls (scalarPayload e) with
           | some ty => r.1 = true ∧ r.2.1 = ty
           | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m1
        refine ⟨PLctx, X, hLctx _ _ PLctx X
          ⟨lctx, ls, EnvAt pEnv env cs nodes ⋆ DiagAt pDiag d1On ⋆ R,
            hLctxWf, by unfold KernelMem at hm1; framecalc, fun r hr => ⟨hr, rfl⟩⟩,
          ?_, fun _ _ _ _ h => h⟩
        intro rF mF ⟨hrF, hmF⟩
        subst hmF
        cases hfl : findLocal ls (scalarPayload e) with
        | none =>
          rw [hfl] at hrF
          rcases hrF with ⟨hr1, hr2⟩
          sym =>
            fsteps
            all_goals
              tactic =>
                try (rw [hr1] at *; contradiction)
                rw [hide_elim hres, hfl]
                dsimp only [RaiiPost, errRes, d1On, dOn]
                refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
        | some ty =>
          rw [hfl] at hrF
          rcases hrF with ⟨hr1, hr2⟩
          sym =>
            fsteps
            all_goals
              tactic =>
                try (rw [hr1] at *; contradiction)
                rw [hide_elim hres, hfl, hr2]
                dsimp only [RaiiPost, okRes, d1On, dOn]
                refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 4: scalar `SORT` (`stag == 3`) -> `ok(mkSort (levelSucc (asLevel e)))`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, _⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have ht3 : scalarTag e = 3#64 := by assumption
        rw [hide_elim hRes, hfn]; unfold inferType
        simp only [hsc, ↓reduceIte, ht3,
          show (3#64 == 2#64) = false by decide,
          show (3#64 == 0#64) = false by decide,
          show (3#64 == 1#64) = false by decide,
          beq_self_eq_true, Bool.false_eq_true]
        dsimp only [RaiiPost, okRes, dOn]
        refine ⟨rfl, mkSort_succ_eq e, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 5: invalid scalar tag -> `INVALID_NODE (9)`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, _⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = true := (isScalar_true_iff e).mpr (by assumption)
        have ht2 : scalarTag e ≠ 2#64 := by assumption
        have ht0 : scalarTag e ≠ 0#64 := by assumption
        have ht1 : scalarTag e ≠ 1#64 := by assumption
        have ht3 : scalarTag e ≠ 3#64 := by assumption
        rw [hide_elim hRes, hfn]; unfold inferType
        simp only [hsc, ↓reduceIte, beq_iff_eq, ht2, ht0, ht1, ht3]
        dsimp only [RaiiPost, errRes, dOn]
        refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 6: `isNode e` but `nodeIdx e ≥ nodes.length` -> `INVALID_NODE (9)`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, _⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hge : nodes.length ≤ nodeIdx e := nodeIdx_ge_of_le hEnvWf.2.1 (by assumption)
        have hgn : getNode? nodes e = none := getNode?_eq_none_of_ge hge
        rw [hide_elim hRes, hfn]; unfold inferType
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn]
        dsimp only [RaiiPost, errRes, dOn]
        refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 7: valid `ExprNode` at `nodeIdx e < nodes.length`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, hsub⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hndT : isNode e = true := (isNode_true_iff e).mpr ⟨by assumption, by assumption⟩
        have hlt : nodeIdx e < nodes.length := nodeIdx_lt_of_not_le hEnvWf.2.1 (by assumption)
        have hgn : getNode? nodes e = some (nodes[nodeIdx e]'hlt) := getNode?_eq_some hndT hlt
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
              -- Node Subgoal 0: `CONST` (`nd.m_tag == 4`)
              have htag : nd.m_tag = 4#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hResC : Hide (resSpec =
                  match findConst cs nd.a0 with
                  | none => errRes 1#32 d1On
                  | some ci =>
                    match cs[ci]? with
                    | none => errRes 1#32 d1On
                    | some ce => okRes (substLevelsSpec ce.type_raw 0#64 nd.a1) d1On) :=
                hide_intro (by
                  have h0 := hide_elim hRes
                  rw [hfn, inferType_const hsc hgn htag] at h0
                  exact h0)
              rw [wp]; dsimp only [vals, Arg.val]
              let PFind : Post [Ty.bool, i64] := fun r m' =>
                (match findConst cs nd.a0 with
                 | some idx => r.1 = true ∧ r.2.1 = BitVec.ofNat 64 (idx + 1)
                 | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m1
              refine ⟨PFind, X, hFind _ _ PFind X
                ⟨env, cs, nodes, LocalCtxAt pLctx lctx ls ⋆ DiagAt pDiag d1On ⋆ R,
                  hEnvWf, by unfold KernelMem at hm1; framecalc, fun r hr => ⟨hr, rfl⟩⟩,
                ?_, fun _ _ _ _ h => h⟩
              intro rF mF ⟨hrF, hmF⟩
              subst hmF
              rcases rF with ⟨rF1, rF2, ⟨⟩⟩
              cases hfc : findConst cs nd.a0 with
              | none =>
                rw [hfc] at hrF; dsimp only at hrF
                rcases hrF with ⟨rfl, rfl⟩
                sym =>
                  fsteps
                  tactic =>
                    rw [hide_elim hResC, hfc]
                    dsimp only [RaiiPost, errRes, d1On, dOn]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
              | some ci =>
                rw [hfc] at hrF; dsimp only at hrF
                rcases hrF with ⟨rfl, rfl⟩
                have hciLt : ci < cs.length := findConst_lt hfc
                have hcsGet : cs[ci]? = some (cs[ci]'hciLt) := List.getElem?_eq_getElem hciLt
                have hciSub := bv64_ofNat_succ_sub1 hciLt hEnvWf.2.2.1
                obtain ⟨RestCe, hCe⟩ := kernelMem_focus_const hEnvWf hciLt hm1
                generalize hceEq : cs[ci] = ce at hcsGet hCe
                rw [← hciSub] at hCe
                sym =>
                  fsteps
                  · tactic =>
                      have h1 : (ce.type_raw &&& 1#64) ≠ 0#64 := by assumption
                      have h2 : ((ce.type_raw >>> 1) &&& 7#64) = 3#64 := by assumption
                      have h3 : (((ce.type_raw >>> 4) &&& 0xFFFFFF#64) &&& 0xF#64) = 1#64 := by assumption
                      have h4 : ((((ce.type_raw >>> 4) &&& 0xFFFFFF#64) >>> 4) &&& 0xF#64) = (0#64 &&& 0xF#64) := by assumption
                      rw [hide_elim hResC, hfc]; dsimp only; rw [hcsGet]
                      dsimp only [RaiiPost, okRes, d1On, dOn]
                      refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                      unfold substLevelsSpec; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
                      unfold levelSubst; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h3, h4⟩)]
                      exact mkSort_of_raw _
                  · tactic =>
                      have h1 : (ce.type_raw &&& 1#64) ≠ 0#64 := by assumption
                      have h2 : ((ce.type_raw >>> 1) &&& 7#64) = 3#64 := by assumption
                      have h4 : ((((ce.type_raw >>> 4) &&& 0xFFFFFF#64) >>> 4) &&& 0xF#64) ≠ (0#64 &&& 0xF#64) := by assumption
                      rw [hide_elim hResC, hfc]; dsimp only; rw [hcsGet]
                      dsimp only [RaiiPost, okRes, d1On, dOn]
                      refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                      unfold substLevelsSpec; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
                      unfold levelSubst; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨_, h⟩ => h4 h))]
                      exact mkSort_of_raw _
                  · tactic =>
                      have h1 : (ce.type_raw &&& 1#64) ≠ 0#64 := by assumption
                      have h2 : ((ce.type_raw >>> 1) &&& 7#64) = 3#64 := by assumption
                      have h3 : (((ce.type_raw >>> 4) &&& 0xFFFFFF#64) &&& 0xF#64) ≠ 1#64 := by assumption
                      rw [hide_elim hResC, hfc]; dsimp only; rw [hcsGet]
                      dsimp only [RaiiPost, okRes, d1On, dOn]
                      refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                      unfold substLevelsSpec; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
                      unfold levelSubst; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨h, _⟩ => h3 h))]
                      exact mkSort_of_raw _
                  · tactic =>
                      have h2 : ((ce.type_raw >>> 1) &&& 7#64) ≠ 3#64 := by assumption
                      rw [hide_elim hResC, hfc]; dsimp only; rw [hcsGet]
                      dsimp only [RaiiPost, okRes, d1On, dOn]
                      refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                      unfold substLevelsSpec
                      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨_, h⟩ => h2 h))]
                  · tactic =>
                      have h1 : (ce.type_raw &&& 1#64) = 0#64 := by assumption
                      rw [hide_elim hResC, hfc]; dsimp only; rw [hcsGet]
                      dsimp only [RaiiPost, okRes, d1On, dOn]
                      refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                      unfold substLevelsSpec
                      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨h, _⟩ => h h1))]
          · tactic =>
              -- Node Subgoal 1: `APP` (`nd.m_tag == 5`)
              have htag : nd.m_tag = 5#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hResApp : Hide (resSpec =
                  tryKRes (Spec.inferType cs nodes ls nd.a0 d1On (fuel.toNat - 1)) fun fnTy d2 =>
                  tryKRes (Spec.whnf cs nodes ls fnTy d2 (fuel.toNat - 1)) fun fnTyW d3 =>
                  match getNode? nodes fnTyW with
                  | none => errRes 6#32 d3
                  | some piNd =>
                    if piNd.m_tag != 7#8 then errRes 6#32 d3
                    else
                      tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun argTy d4 =>
                      tryKRes (Spec.isDefEq cs nodes ls argTy piNd.a0 d4 (fuel.toNat - 1)) fun eqOk d5 =>
                      if eqOk == 0#64 then errRes 5#32 d5
                      else okRes (instantiateBVar0Spec piNd.a1 nd.a1) d5) :=
                hide_intro (by
                  have h0 := hide_elim hRes
                  rw [hfn, inferType_app hsc hgn htag] at h0
                  exact h0)
              refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm1 hResApp
                fun rFnTy m2 d2 hm2U hm2 hRes2 => ?_
              clear hm1U hm1 hNd RestNd hResApp
              apply wp_let_sub
              refine wp_try_whnf hWhnf hQOn hk' hsub hEnvWf hLctxWf hm2 hRes2
                fun rFnTyW m3 d3 hm3U hm3 hRes3 => ?_
              clear hm2U hm2 hRes2
              let fnTyW : BitVec 64 := rFnTyW.2.1
              sym =>
                fsteps
                · tactic =>
                    have hge : nodes.length ≤ nodeIdx fnTyW := nodeIdx_ge_of_le hEnvWf.2.1 (by assumption)
                    have hgnPi : getNode? nodes fnTyW = none := getNode?_eq_none_of_ge hge
                    rw [hide_elim hRes3, hgnPi]
                    dsimp only [RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                · tactic =>
                    have hndPi : isNode fnTyW = true :=
                      (isNode_true_iff fnTyW).mpr ⟨by assumption, by assumption⟩
                    have hltPi : nodeIdx fnTyW < nodes.length :=
                      nodeIdx_lt_of_not_le hEnvWf.2.1 (by assumption)
                    have hgnPi : getNode? nodes fnTyW = some (nodes[nodeIdx fnTyW]'hltPi) :=
                      getNode?_eq_some hndPi hltPi
                    obtain ⟨RestPi, hPi⟩ := kernelMem_focus_node hEnvWf hltPi hm3
                    generalize hpiEq : nodes[nodeIdx fnTyW] = piNd at hgnPi hPi
                    obtain ⟨RestNd3, hNd3⟩ := kernelMem_focus_node hEnvWf hlt hm3
                    rw [hndEq] at hNd3
                    sym =>
                      fsteps
                      · tactic =>
                          have hnePi : piNd.m_tag ≠ 7#8 := bv8_setWidth32_ne (by decide) (by assumption)
                          rw [hide_elim hRes3, hgnPi]
                          dsimp only
                          simp only [bne_iff_ne, ne_eq, hnePi, not_false_eq_true, ↓reduceIte]
                          dsimp only [RaiiPost, errRes]
                          refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                      · tactic =>
                          have heqPi : piNd.m_tag = 7#8 := bv8_setWidth32_eq (by decide) (by assumption)
                          have hRes4 : Hide (resSpec =
                              tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun argTy d4 =>
                              tryKRes (Spec.isDefEq cs nodes ls argTy piNd.a0 d4 (fuel.toNat - 1)) fun eqOk d5 =>
                              if eqOk == 0#64 then errRes 5#32 d5
                              else okRes (instantiateBVar0Spec piNd.a1 nd.a1) d5) :=
                            hide_intro (by
                              rw [hide_elim hRes3, hgnPi]; dsimp only
                              simp only [heqPi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
                          refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
                            fun rArgTy m4 d4 hm4U hm4 hRes5 => ?_
                          clear hm3U hm3 hPi RestPi hNd3 RestNd3 hRes3 hRes4
                          obtain ⟨RestPi4, hPi4⟩ := kernelMem_focus_node hEnvWf hltPi hm4
                          rw [hpiEq] at hPi4
                          sym =>
                            fsteps
                            tactic =>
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
                                    have hz : rEqOk.2.1 = 0#64 := by assumption
                                    rw [hide_elim hRes6, hz]
                                    simp only [beq_self_eq_true, ↓reduceIte]
                                    dsimp only [RaiiPost, errRes]
                                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                                · tactic =>
                                    have hnz : rEqOk.2.1 ≠ 0#64 := by assumption
                                    have hbv : piNd.a1 = 1#64 := by
                                      have h1 : piNd.a1 = (1#64 ||| 0#64 <<< 1) ||| (0#64 &&& 268435455#64) <<< 4 := by assumption
                                      simpa using h1
                                    rw [hide_elim hRes6]
                                    simp only [beq_iff_eq, hnz, ↓reduceIte, instantiateBVar0Spec, hbv]
                                    dsimp only [RaiiPost, okRes]
                                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                                · tactic =>
                                    have hnz : rEqOk.2.1 ≠ 0#64 := by assumption
                                    have hbv : piNd.a1 ≠ 1#64 := by
                                      have h1 : piNd.a1 ≠ (1#64 ||| 0#64 <<< 1) ||| (0#64 &&& 268435455#64) <<< 4 := by assumption
                                      simpa using h1
                                    rw [hide_elim hRes6]
                                    simp only [beq_iff_eq, hnz, ↓reduceIte, instantiateBVar0Spec, hbv]
                                    dsimp only [RaiiPost, okRes]
                                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                · tactic =>
                    have hndF : isNode fnTyW = false := (isNode_false_iff fnTyW).mpr (Or.inr (by assumption))
                    have hgnPi : getNode? nodes fnTyW = none := getNode?_eq_none_of_false hndF
                    rw [hide_elim hRes3, hgnPi]
                    dsimp only [RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                · tactic =>
                    have hndF : isNode fnTyW = false := (isNode_false_iff fnTyW).mpr (Or.inl (by assumption))
                    have hgnPi : getNode? nodes fnTyW = none := getNode?_eq_none_of_false hndF
                    rw [hide_elim hRes3, hgnPi]
                    dsimp only [RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
          · tactic =>
              -- Node Subgoal 2: `FORALL` (`nd.m_tag == 7`)
              have htag : nd.m_tag = 7#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hResF : Hide (resSpec =
                  tryKRes (Spec.inferType cs nodes ls nd.a0 d1On (fuel.toNat - 1)) fun dTy d2 =>
                  tryKRes (Spec.whnf cs nodes ls dTy d2 (fuel.toNat - 1)) fun dW d3 =>
                  if !isSort dW then errRes 7#32 d3
                  else
                    tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun cTy d4 =>
                    tryKRes (Spec.whnf cs nodes ls cTy d4 (fuel.toNat - 1)) fun cW d5 =>
                    if !isSort cW then errRes 7#32 d5
                    else okRes (mkSort (levelImax (asLevel dW) (asLevel cW))) d5) :=
                hide_intro (by
                  have h0 := hide_elim hRes
                  rw [hfn, inferType_forall hsc hgn htag] at h0
                  exact h0)
              refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm1 hResF
                fun rDTy m2 d2 hm2U hm2 hRes2 => ?_
              clear hm1U hm1 hNd RestNd hResF
              apply wp_let_sub
              refine wp_try_whnf hWhnf hQOn hk' hsub hEnvWf hLctxWf hm2 hRes2
                fun rDW m3 d3 hm3U hm3 hRes3 => ?_
              clear hm2U hm2 hRes2
              obtain ⟨RestNd3, hNd3⟩ := kernelMem_focus_node hEnvWf hlt hm3
              rw [hndEq] at hNd3
              sym =>
                fsteps
                · tactic =>
                    have hns : isSort rDW.2.1 = false := isSort_false_of_ne_tag (by assumption)
                    rw [hide_elim hRes3, hns]
                    dsimp only [Bool.not_false, ↓reduceIte, RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                · tactic =>
                    have hsDW : isSort rDW.2.1 = true :=
                      (isSort_true_iff rDW.2.1).mpr ⟨by assumption, by assumption⟩
                    have hRes4 : Hide (resSpec =
                        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun cTy d4 =>
                        tryKRes (Spec.whnf cs nodes ls cTy d4 (fuel.toNat - 1)) fun cW d5 =>
                        if !isSort cW then errRes 7#32 d5
                        else okRes (mkSort (levelImax (asLevel rDW.2.1) (asLevel cW))) d5) :=
                      hide_intro (by
                        rw [hide_elim hRes3, hsDW]
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte])
                    refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
                      fun rCTy m4 d4 hm4U hm4 hRes5 => ?_
                    clear hm3U hm3 hNd3 RestNd3 hRes3 hRes4
                    apply wp_let_sub
                    refine wp_try_whnf hWhnf hQOn hk' hsub hEnvWf hLctxWf hm4 hRes5
                      fun rCW m5 d5 hm5U hm5 hRes6 => ?_
                    clear hm4U hm4 hRes5
                    sym =>
                      fsteps
                      · tactic =>
                          have hns : isSort rCW.2.1 = false := isSort_false_of_ne_tag (by assumption)
                          rw [hide_elim hRes6, hns]
                          dsimp only [Bool.not_false, ↓reduceIte, RaiiPost, errRes]
                          refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                      · tactic =>
                          have hsCW : isSort rCW.2.1 = true :=
                            (isSort_true_iff rCW.2.1).mpr ⟨by assumption, by assumption⟩
                          have hv0 : asLevel rCW.2.1 = 0#64 := by assumption
                          rw [hide_elim hRes6, hsCW]
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          dsimp only [RaiiPost, okRes]
                          refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                          unfold levelImax; rw [ite_eq_left_of_eq_true _ _ (eq_true hv0)]
                          exact mkSort_of_raw _
                      · tactic =>
                          have hsCW : isSort rCW.2.1 = true :=
                            (isSort_true_iff rCW.2.1).mpr ⟨by assumption, by assumption⟩
                          have hv0 : asLevel rCW.2.1 ≠ 0#64 := by assumption
                          have hu0 : (asLevel rDW.2.1 &&& 0xF#64) = 0#64 := by assumption
                          have hv0k : (asLevel rCW.2.1 &&& 0xF#64) = 0#64 := by assumption
                          have hle : ((asLevel rCW.2.1 >>> 8) &&& 0xFFFF#64).toNat ≤
                              ((asLevel rDW.2.1 >>> 8) &&& 0xFFFF#64).toNat := by assumption
                          rw [hide_elim hRes6, hsCW]
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          dsimp only [RaiiPost, okRes]
                          refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                          unfold levelImax
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
                              ite_eq_left_of_eq_true _ _ (eq_true ⟨hu0, hv0k⟩)]
                          dsimp only
                          rw [ite_eq_left_of_eq_true _ _ (eq_true (BitVec.le_def.mpr hle))]
                          exact mkSort_of_raw _
                      · tactic =>
                          have hsCW : isSort rCW.2.1 = true :=
                            (isSort_true_iff rCW.2.1).mpr ⟨by assumption, by assumption⟩
                          have hv0 : asLevel rCW.2.1 ≠ 0#64 := by assumption
                          have hu0 : (asLevel rDW.2.1 &&& 0xF#64) = 0#64 := by assumption
                          have hv0k : (asLevel rCW.2.1 &&& 0xF#64) = 0#64 := by assumption
                          have hgt : ¬ ((asLevel rCW.2.1 >>> 8) &&& 0xFFFF#64).toNat ≤
                              ((asLevel rDW.2.1 >>> 8) &&& 0xFFFF#64).toNat := by assumption
                          rw [hide_elim hRes6, hsCW]
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          dsimp only [RaiiPost, okRes]
                          refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                          unfold levelImax
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
                              ite_eq_left_of_eq_true _ _ (eq_true ⟨hu0, hv0k⟩)]
                          dsimp only
                          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hgt (BitVec.le_def.mp h)))]
                          exact mkSort_of_raw _
                      · tactic =>
                          have hsCW : isSort rCW.2.1 = true :=
                            (isSort_true_iff rCW.2.1).mpr ⟨by assumption, by assumption⟩
                          have hv0 : asLevel rCW.2.1 ≠ 0#64 := by assumption
                          have hv0k : (asLevel rCW.2.1 &&& 0xF#64) ≠ 0#64 := by assumption
                          rw [hide_elim hRes6, hsCW]
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          dsimp only [RaiiPost, okRes]
                          refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                          unfold levelImax
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
                              ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨_, h⟩ => hv0k h))]
                          exact mkSort_of_raw _
                      · tactic =>
                          have hsCW : isSort rCW.2.1 = true :=
                            (isSort_true_iff rCW.2.1).mpr ⟨by assumption, by assumption⟩
                          have hv0 : asLevel rCW.2.1 ≠ 0#64 := by assumption
                          have hu0 : (asLevel rDW.2.1 &&& 0xF#64) ≠ 0#64 := by assumption
                          rw [hide_elim hRes6, hsCW]
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          dsimp only [RaiiPost, okRes]
                          refine ⟨rfl, ?_, rfl, kernelMem_pack (by framecalc)⟩
                          unfold levelImax
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hv0),
                              ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨h, _⟩ => hu0 h))]
                          exact mkSort_of_raw _
                      · tactic =>
                          have hns : isSort rCW.2.1 = false := isSort_false_of_not_scalar (by assumption)
                          rw [hide_elim hRes6, hns]
                          dsimp only [Bool.not_false, ↓reduceIte, RaiiPost, errRes]
                          refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                · tactic =>
                    have hns : isSort rDW.2.1 = false := isSort_false_of_not_scalar (by assumption)
                    rw [hide_elim hRes3, hns]
                    dsimp only [Bool.not_false, ↓reduceIte, RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
          · tactic =>
              -- Node Subgoal 3: `LAM` (`nd.m_tag == 6`)
              have htag : nd.m_tag = 6#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hResL : Hide (resSpec =
                  tryKRes (Spec.inferType cs nodes ls nd.a0 d1On (fuel.toNat - 1)) fun dTy d2 =>
                  tryKRes (Spec.whnf cs nodes ls dTy d2 (fuel.toNat - 1)) fun dW d3 =>
                  if !isSort dW then errRes 7#32 d3
                  else
                    tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun bTy d4 =>
                    match getNode? nodes nd.a2 with
                    | none => errRes 5#32 d4
                    | some piNd =>
                      if piNd.m_tag != 7#8 then errRes 5#32 d4
                      else
                        tryKRes (Spec.isDefEq cs nodes ls nd.a0 piNd.a0 d4 (fuel.toNat - 1)) fun eqD d5 =>
                        if eqD == 0#64 then errRes 5#32 d5
                        else
                          tryKRes (Spec.isDefEq cs nodes ls bTy piNd.a1 d5 (fuel.toNat - 1)) fun eqC d6 =>
                          if eqC == 0#64 then errRes 5#32 d6
                          else okRes nd.a2 d6) :=
                hide_intro (by
                  have h0 := hide_elim hRes
                  rw [hfn, inferType_lam hsc hgn htag] at h0
                  exact h0)
              refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm1 hResL
                fun rDTy m2 d2 hm2U hm2 hRes2 => ?_
              clear hm1U hm1 hNd RestNd hResL
              apply wp_let_sub
              refine wp_try_whnf hWhnf hQOn hk' hsub hEnvWf hLctxWf hm2 hRes2
                fun rDW m3 d3 hm3U hm3 hRes3 => ?_
              clear hm2U hm2 hRes2
              obtain ⟨RestNd3, hNd3⟩ := kernelMem_focus_node hEnvWf hlt hm3
              rw [hndEq] at hNd3
              sym =>
                fsteps
                · tactic =>
                    have hns : isSort rDW.2.1 = false := isSort_false_of_ne_tag (by assumption)
                    rw [hide_elim hRes3, hns]
                    dsimp only [Bool.not_false, ↓reduceIte, RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                · tactic =>
                    have hsDW : isSort rDW.2.1 = true :=
                      (isSort_true_iff rDW.2.1).mpr ⟨by assumption, by assumption⟩
                    have hRes4 : Hide (resSpec =
                        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun bTy d4 =>
                        match getNode? nodes nd.a2 with
                        | none => errRes 5#32 d4
                        | some piNd =>
                          if piNd.m_tag != 7#8 then errRes 5#32 d4
                          else
                            tryKRes (Spec.isDefEq cs nodes ls nd.a0 piNd.a0 d4 (fuel.toNat - 1)) fun eqD d5 =>
                            if eqD == 0#64 then errRes 5#32 d5
                            else
                              tryKRes (Spec.isDefEq cs nodes ls bTy piNd.a1 d5 (fuel.toNat - 1)) fun eqC d6 =>
                              if eqC == 0#64 then errRes 5#32 d6
                              else okRes nd.a2 d6) :=
                      hide_intro (by
                        rw [hide_elim hRes3, hsDW]
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte])
                    refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
                      fun rBTy m4 d4 hm4U hm4 hRes5 => ?_
                    clear hm3U hm3 hNd3 RestNd3 hRes3 hRes4
                    obtain ⟨RestNd4, hNd4⟩ := kernelMem_focus_node hEnvWf hlt hm4
                    rw [hndEq] at hNd4
                    sym =>
                      fsteps
                      · tactic =>
                          have hge : nodes.length ≤ nodeIdx nd.a2 :=
                            nodeIdx_ge_of_le hEnvWf.2.1 (by assumption)
                          have hgnPi : getNode? nodes nd.a2 = none := getNode?_eq_none_of_ge hge
                          rw [hide_elim hRes5, hgnPi]
                          dsimp only [RaiiPost, errRes]
                          refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                      · tactic =>
                          have hndPi : isNode nd.a2 = true :=
                            (isNode_true_iff nd.a2).mpr ⟨by assumption, by assumption⟩
                          have hltPi : nodeIdx nd.a2 < nodes.length :=
                            nodeIdx_lt_of_not_le hEnvWf.2.1 (by assumption)
                          have hgnPi : getNode? nodes nd.a2 = some (nodes[nodeIdx nd.a2]'hltPi) :=
                            getNode?_eq_some hndPi hltPi
                          obtain ⟨RestPi4, hPi4⟩ := kernelMem_focus_node hEnvWf hltPi hm4
                          generalize hpiEq : nodes[nodeIdx nd.a2] = piNd at hgnPi hPi4
                          sym =>
                            fsteps
                            · tactic =>
                                have hnePi : piNd.m_tag ≠ 7#8 :=
                                  bv8_setWidth32_ne (by decide) (by assumption)
                                rw [hide_elim hRes5, hgnPi]; dsimp only
                                simp only [bne_iff_ne, ne_eq, hnePi, not_false_eq_true, ↓reduceIte]
                                dsimp only [RaiiPost, errRes]
                                refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                            · tactic =>
                                have heqPi : piNd.m_tag = 7#8 :=
                                  bv8_setWidth32_eq (by decide) (by assumption)
                                have hRes6 : Hide (resSpec =
                                    tryKRes (Spec.isDefEq cs nodes ls nd.a0 piNd.a0 d4 (fuel.toNat - 1)) fun eqD d5 =>
                                    if eqD == 0#64 then errRes 5#32 d5
                                    else
                                      tryKRes (Spec.isDefEq cs nodes ls rBTy.2.1 piNd.a1 d5 (fuel.toNat - 1)) fun eqC d6 =>
                                      if eqC == 0#64 then errRes 5#32 d6
                                      else okRes nd.a2 d6) :=
                                  hide_intro (by
                                    rw [hide_elim hRes5, hgnPi]; dsimp only
                                    simp only [heqPi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
                                refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm4 hRes6
                                  fun rEqD m5 d5 hm5U hm5 hRes7 => ?_
                                clear hm4U hm4 hNd4 RestNd4 hPi4 RestPi4 hRes5 hRes6
                                obtain ⟨RestPi5, hPi5⟩ := kernelMem_focus_node hEnvWf hltPi hm5
                                rw [hpiEq] at hPi5
                                sym =>
                                  fsteps
                                  · tactic =>
                                      have hz : rEqD.2.1 = 0#64 := by assumption
                                      rw [hide_elim hRes7, hz]
                                      simp only [beq_self_eq_true, ↓reduceIte]
                                      dsimp only [RaiiPost, errRes]
                                      refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                                  · tactic =>
                                      have hnz : rEqD.2.1 ≠ 0#64 := by assumption
                                      have hRes8 : Hide (resSpec =
                                          tryKRes (Spec.isDefEq cs nodes ls rBTy.2.1 piNd.a1 d5 (fuel.toNat - 1)) fun eqC d6 =>
                                          if eqC == 0#64 then errRes 5#32 d6
                                          else okRes nd.a2 d6) :=
                                        hide_intro (by
                                          rw [hide_elim hRes7]
                                          simp only [beq_iff_eq, hnz, ↓reduceIte])
                                      refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm5 hRes8
                                        fun rEqC m6 d6 hm6U hm6 hRes9 => ?_
                                      clear hm5U hm5 hPi5 RestPi5 hRes7 hRes8
                                      sym =>
                                        fsteps
                                        · tactic =>
                                            have hz : rEqC.2.1 = 0#64 := by assumption
                                            rw [hide_elim hRes9, hz]
                                            simp only [beq_self_eq_true, ↓reduceIte]
                                            dsimp only [RaiiPost, errRes]
                                            refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                                        · tactic =>
                                            have hnzC : rEqC.2.1 ≠ 0#64 := by assumption
                                            rw [hide_elim hRes9]
                                            simp only [beq_iff_eq, hnzC, ↓reduceIte]
                                            dsimp only [RaiiPost, okRes]
                                            refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                      · tactic =>
                          have hndF : isNode nd.a2 = false :=
                            (isNode_false_iff nd.a2).mpr (Or.inr (by assumption))
                          have hgnPi : getNode? nodes nd.a2 = none := getNode?_eq_none_of_false hndF
                          rw [hide_elim hRes5, hgnPi]
                          dsimp only [RaiiPost, errRes]
                          refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                      · tactic =>
                          have hndF : isNode nd.a2 = false :=
                            (isNode_false_iff nd.a2).mpr (Or.inl (by assumption))
                          have hgnPi : getNode? nodes nd.a2 = none := getNode?_eq_none_of_false hndF
                          rw [hide_elim hRes5, hgnPi]
                          dsimp only [RaiiPost, errRes]
                          refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                · tactic =>
                    have hns : isSort rDW.2.1 = false := isSort_false_of_not_scalar (by assumption)
                    rw [hide_elim hRes3, hns]
                    dsimp only [Bool.not_false, ↓reduceIte, RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
          · tactic =>
              -- Node Subgoal 4: `LET` (`nd.m_tag == 8`)
              have htag : nd.m_tag = 8#8 := bv8_setWidth32_eq (by decide) (by assumption)
              have hResLet : Hide (resSpec =
                  tryKRes (Spec.inferType cs nodes ls nd.a0 d1On (fuel.toNat - 1)) fun tTy d2 =>
                  tryKRes (Spec.whnf cs nodes ls tTy d2 (fuel.toNat - 1)) fun tW d3 =>
                  if !isSort tW then errRes 7#32 d3
                  else
                    tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun vTy d4 =>
                    tryKRes (Spec.isDefEq cs nodes ls vTy nd.a0 d4 (fuel.toNat - 1)) fun eqV d5 =>
                    if eqV == 0#64 then errRes 5#32 d5
                    else Spec.inferType cs nodes ls (instantiateBVar0Spec nd.a2 nd.a1) d5 (fuel.toNat - 1)) :=
                hide_intro (by
                  have h0 := hide_elim hRes
                  rw [hfn, inferType_let hsc hgn htag] at h0
                  exact h0)
              refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm1 hResLet
                fun rTTy m2 d2 hm2U hm2 hRes2 => ?_
              clear hm1U hm1 hNd RestNd hResLet
              apply wp_let_sub
              refine wp_try_whnf hWhnf hQOn hk' hsub hEnvWf hLctxWf hm2 hRes2
                fun rTW m3 d3 hm3U hm3 hRes3 => ?_
              clear hm2U hm2 hRes2
              obtain ⟨RestNd3, hNd3⟩ := kernelMem_focus_node hEnvWf hlt hm3
              rw [hndEq] at hNd3
              sym =>
                fsteps
                · tactic =>
                    have hns : isSort rTW.2.1 = false := isSort_false_of_ne_tag (by assumption)
                    rw [hide_elim hRes3, hns]
                    dsimp only [Bool.not_false, ↓reduceIte, RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                · tactic =>
                    have hsTW : isSort rTW.2.1 = true :=
                      (isSort_true_iff rTW.2.1).mpr ⟨by assumption, by assumption⟩
                    have hRes4 : Hide (resSpec =
                        tryKRes (Spec.inferType cs nodes ls nd.a1 d3 (fuel.toNat - 1)) fun vTy d4 =>
                        tryKRes (Spec.isDefEq cs nodes ls vTy nd.a0 d4 (fuel.toNat - 1)) fun eqV d5 =>
                        if eqV == 0#64 then errRes 5#32 d5
                        else Spec.inferType cs nodes ls (instantiateBVar0Spec nd.a2 nd.a1) d5 (fuel.toNat - 1)) :=
                      hide_intro (by
                        rw [hide_elim hRes3, hsTW]
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte])
                    refine wp_try_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm3 hRes4
                      fun rVTy m4 d4 hm4U hm4 hRes5 => ?_
                    clear hm3U hm3 hNd3 RestNd3 hRes3 hRes4
                    obtain ⟨RestNd4, hNd4⟩ := kernelMem_focus_node hEnvWf hlt hm4
                    rw [hndEq] at hNd4
                    sym =>
                      fsteps
                      tactic =>
                        refine wp_try_defEq hDefEq hQOn hk' hsub hEnvWf hLctxWf hm4 hRes5
                          fun rEqV m5 d5 hm5U hm5 hRes6 => ?_
                        clear hm4U hm4 hNd4 RestNd4 hRes5
                        obtain ⟨RestNd5, hNd5⟩ := kernelMem_focus_node hEnvWf hlt hm5
                        rw [hndEq] at hNd5
                        sym =>
                          fsteps
                          · tactic =>
                              have hz : rEqV.2.1 = 0#64 := by assumption
                              rw [hide_elim hRes6, hz]
                              simp only [beq_self_eq_true, ↓reduceIte]
                              dsimp only [RaiiPost, errRes]
                              refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
                          · tactic =>
                              have hnz : rEqV.2.1 ≠ 0#64 := by assumption
                              have hbv : nd.a2 = 1#64 := by
                                have h1 : nd.a2 = (1#64 ||| 0#64 <<< 1) ||| (0#64 &&& 268435455#64) <<< 4 := by assumption
                                simpa using h1
                              have hResTail : Hide (resSpec =
                                  Spec.inferType cs nodes ls nd.a1 d5 (fuel.toNat - 1)) :=
                                hide_intro (by
                                  rw [hide_elim hRes6]
                                  simp only [beq_iff_eq, hnz, ↓reduceIte, instantiateBVar0Spec, hbv])
                              exact wp_tail_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm5 hResTail
                          · tactic =>
                              have hnz : rEqV.2.1 ≠ 0#64 := by assumption
                              have hbv : nd.a2 ≠ 1#64 := by
                                have h1 : nd.a2 ≠ (1#64 ||| 0#64 <<< 1) ||| (0#64 &&& 268435455#64) <<< 4 := by assumption
                                simpa using h1
                              have hResTail : Hide (resSpec =
                                  Spec.inferType cs nodes ls nd.a2 d5 (fuel.toNat - 1)) :=
                                hide_intro (by
                                  rw [hide_elim hRes6]
                                  simp only [beq_iff_eq, hnz, ↓reduceIte, instantiateBVar0Spec, hbv])
                              exact wp_tail_infer hInfer hQOn hk' hsub hEnvWf hLctxWf hm5 hResTail
                · tactic =>
                    have hns : isSort rTW.2.1 = false := isSort_false_of_not_scalar (by assumption)
                    rw [hide_elim hRes3, hns]
                    dsimp only [Bool.not_false, ↓reduceIte, RaiiPost, errRes]
                    refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
          · tactic =>
              -- Node Subgoal 5: invalid node tag -> `INVALID_NODE (9)`
              have ht4 : nd.m_tag ≠ 4#8 := bv8_setWidth32_ne (by decide) (by assumption)
              have ht5 : nd.m_tag ≠ 5#8 := bv8_setWidth32_ne (by decide) (by assumption)
              have ht7 : nd.m_tag ≠ 7#8 := bv8_setWidth32_ne (by decide) (by assumption)
              have ht6 : nd.m_tag ≠ 6#8 := bv8_setWidth32_ne (by decide) (by assumption)
              have ht8 : nd.m_tag ≠ 8#8 := bv8_setWidth32_ne (by decide) (by assumption)
              rw [hide_elim hRes, hfn]; unfold inferType
              simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn, beq_iff_eq,
                ht4, ht5, ht7, ht6, ht8]
              dsimp only [RaiiPost, errRes, d1On, dOn]
              refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 8: `¬isScalar e`, `e ≠ 0`, `e &&& 7 ≠ 0` -> `INVALID_NODE (9)`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, _⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hndF : isNode e = false := (isNode_false_iff e).mpr (Or.inr (by assumption))
        have hgn : getNode? nodes e = none := getNode?_eq_none_of_false hndF
        rw [hide_elim hRes, hfn]; unfold inferType
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn]
        dsimp only [RaiiPost, errRes, dOn]
        refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩
    · tactic =>
        -- Goal 9: `¬isScalar e`, `e = 0` -> `INVALID_NODE (9)`
        have hne : fuel ≠ 0#64 := by assumption
        have ⟨hpos, _⟩ := bv64_sub1_toNat hne
        have hfn : fuel.toNat = (fuel.toNat - 1) + 1 := by omega
        have hsc : isScalar e = false := (isScalar_false_iff e).mpr (by assumption)
        have hndF : isNode e = false := (isNode_false_iff e).mpr (Or.inl (by assumption))
        have hgn : getNode? nodes e = none := getNode?_eq_none_of_false hndF
        rw [hide_elim hRes, hfn]; unfold inferType
        simp only [hsc, Bool.false_eq_true, ↓reduceIte, hgn]
        dsimp only [RaiiPost, errRes, dOn]
        refine ⟨rfl, rfl, rfl, kernelMem_pack (by framecalc)⟩

end LeanQbe.T.Examples.LeanKernelPrep.Proofs
