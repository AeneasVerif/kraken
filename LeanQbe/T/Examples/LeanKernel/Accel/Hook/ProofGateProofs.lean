/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Transitive `<= std3` Proof-Gate `WP` Proof & Hostile Rejection (`Accel/Hook/ProofGateProofs`)

Proves all remaining read-only walk functions of `Hook/ProofGate`:
- `lk_ro_vis_enqueue_wp`, `lk_ro_enqueue_name_list_wp`, `lk_ro_enqueue_rec_ctors_wp`,
  `lk_ro_enqueue_cinfo_names_wp` (`InductiveVal.{all, ctors}`, `ConstructorVal.induct`,
  `RecursorVal.{all, rules[].ctor}`),
- `lk_ro_scan_expr_stk_wp` (non-`fvar`/`mvar` + per-node `Expr.Data` mask + `Expr.proj.typeName`),
- `lk_ro_check_expr_std3_wp` (full `CollectAxioms`-parity BFS preserving `Eq m_ro` and certifying
  `exprDataIsGround proofVal.data = true ∧ RoExprClosedStd3 pe proofVal` on return `1#32`),
together with explicit hostile rejection theorems (`sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, custom axioms, fake `BadQuot` `quotInfo`, hidden `badAx` via
`Expr.proj` -> `InductiveVal.ctors`, forged root-only `Expr.Data = 0` with dirty child flags,
`unsafeDef`/`partialDef`, `opaqueInfo`, unforced thunks, and `False.elim (fvar x)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore

/-! ## 1. Expression-Stack Scanner `WP` Proof (`lk_ro_scan_expr_stk_wp`) -/

private def pgScanAllOk (mask : BitVec 64) (S : List RoNameVal) (e : RoExprVal) : Prop :=
  roExprNodesSafe mask e ∧ ∀ nm ∈ roExprConsts e, nm ∈ S

private def pgScanInv (mask : BitVec 64) (initExprs stkExprs : List RoExprVal)
    (visNms : List RoNameVal) : Prop :=
  ∀ (S : List RoNameVal),
    (∀ nm ∈ visNms, nm ∈ S) →
    (∀ e ∈ stkExprs, pgScanAllOk mask S e) →
    ∀ e ∈ initExprs, pgScanAllOk mask S e

private theorem pgScanInv_pop {mask : BitVec 64} {initExprs rest : List RoExprVal}
    {visNms visNms' : List RoNameVal} {e : RoExprVal}
    (h : pgScanInv mask initExprs (rest ++ [e]) visNms)
    (hext : ∃ extra, visNms' = visNms ++ extra)
    (hok : ∀ S, (∀ nm ∈ visNms', nm ∈ S) → pgScanAllOk mask S e) :
    pgScanInv mask initExprs rest visNms' := by
  intro S hsub hstk
  have hsub0 : ∀ nm ∈ visNms, nm ∈ S := by
    rcases hext with ⟨_, rfl⟩; exact fun nm hx => hsub nm (List.mem_append_left _ hx)
  refine h S hsub0 fun x hx => ?_
  rcases List.mem_append.mp hx with hr | he
  · exact hstk x hr
  · rcases List.mem_singleton.mp he with rfl
    exact hok S hsub

private theorem pgScanInv_replace {mask : BitVec 64} {initExprs rest children : List RoExprVal}
    {visNms visNms' : List RoNameVal} {e : RoExprVal}
    (h : pgScanInv mask initExprs (rest ++ [e]) visNms)
    (hext : ∃ extra, visNms' = visNms ++ extra)
    (hstep : ∀ S, (∀ nm ∈ visNms', nm ∈ S) →
      (∀ c ∈ children, pgScanAllOk mask S c) → pgScanAllOk mask S e) :
    pgScanInv mask initExprs (rest ++ children) visNms' := by
  intro S hsub hstk
  have hsub0 : ∀ nm ∈ visNms, nm ∈ S := by
    rcases hext with ⟨_, rfl⟩; exact fun nm hx => hsub nm (List.mem_append_left _ hx)
  refine h S hsub0 fun x hx => ?_
  rcases List.mem_append.mp hx with hr | he
  · exact hstk x (List.mem_append_left _ hr)
  · rcases List.mem_singleton.mp he with rfl
    exact hstep S hsub fun c hc => hstk c (List.mem_append_right _ hc)

private theorem pgExprStkOk_top {m_ro : Mem 64} {stkWs : List (BitVec 64)} {sp1 : Nat}
    {stkExprs : List RoExprVal} (h : PgExprStkOk m_ro stkWs (sp1 + 1) stkExprs) :
    ∃ (rest : List RoExprVal) (e : RoExprVal),
      stkExprs = rest ++ [e] ∧ rest.length = sp1 ∧
      RoExpr m_ro (stkWs[sp1]'(by have := h.1; omega)) e ∧ roExprNamesDepthOk e := by
  have hne : stkExprs ≠ [] := by intro hn; have := h.2.1; simp [hn] at this
  let rest := stkExprs.dropLast
  let e := stkExprs.getLast hne
  have hsp : stkExprs = rest ++ [e] := (list_dropLast_append_getLast stkExprs hne).symm
  have hrLen : rest.length = sp1 := by simp [rest, h.2.1]
  have heAt : stkExprs[sp1]? = some e := by
    rw [hsp, List.getElem?_append_right (by omega), hrLen, Nat.sub_self]; rfl
  have hpAt : stkWs[sp1]? = some (stkWs[sp1]'(by have := h.1; omega)) :=
    List.getElem?_eq_getElem (by have := h.1; omega)
  obtain ⟨hro, hdep⟩ := h.2.2 sp1 _ e (by omega) hpAt heAt
  exact ⟨rest, e, hsp, hrLen, hro, hdep⟩

private theorem pgExprStkOk_pop {m_ro : Mem 64} {stkWs : List (BitVec 64)} {sp1 : Nat}
    {stkExprs rest : List RoExprVal} {e : RoExprVal}
    (h : PgExprStkOk m_ro stkWs (sp1 + 1) stkExprs)
    (hsplit : stkExprs = rest ++ [e]) (hrLen : rest.length = sp1) :
    PgExprStkOk m_ro stkWs sp1 rest :=
  ⟨by have := h.1; omega, hrLen, fun k p x hk hp hx => by
    have hx' : stkExprs[k]? = some x := by
      rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
    exact h.2.2 k p x (by omega) hp hx'⟩

private theorem pgExprStkOk_replace_one {m_ro : Mem 64} {stkWs : List (BitVec 64)} {sp1 : Nat}
    {stkExprs rest : List RoExprVal} {e c1 : RoExprVal} {p1 : BitVec 64}
    (h : PgExprStkOk m_ro stkWs (sp1 + 1) stkExprs)
    (hsplit : stkExprs = rest ++ [e]) (hrLen : rest.length = sp1)
    (hc1 : RoExpr m_ro p1 c1) (hd1 : roExprNamesDepthOk c1) :
    PgExprStkOk m_ro (stkWs.set sp1 p1) (sp1 + 1) (rest ++ [c1]) := by
  refine ⟨by simp; exact h.1, by simp [hrLen], fun k p x hk hp hx => ?_⟩
  by_cases hkl : k < sp1
  · rw [List.getElem?_set_ne (by omega)] at hp
    rw [List.getElem?_append_left (by omega)] at hx
    have hx' : stkExprs[k]? = some x := by
      rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
    exact h.2.2 k p x (by omega) hp hx'
  · have hke : k = sp1 := by omega
    subst k
    rw [List.getElem?_set_self (by have := h.1; omega)] at hp; cases Option.some.inj hp
    rw [List.getElem?_append_right (by omega), hrLen, Nat.sub_self] at hx
    cases Option.some.inj hx; exact ⟨hc1, hd1⟩

private theorem pgExprStkOk_replace_two {m_ro : Mem 64} {stkWs : List (BitVec 64)} {sp1 : Nat}
    {stkExprs rest : List RoExprVal} {e c1 c2 : RoExprVal} {p1 p2 : BitVec 64}
    (h : PgExprStkOk m_ro stkWs (sp1 + 1) stkExprs)
    (hcap : sp1 + 2 ≤ stkWs.length) (hsplit : stkExprs = rest ++ [e]) (hrLen : rest.length = sp1)
    (hc1 : RoExpr m_ro p1 c1) (hd1 : roExprNamesDepthOk c1)
    (hc2 : RoExpr m_ro p2 c2) (hd2 : roExprNamesDepthOk c2) :
    PgExprStkOk m_ro ((stkWs.set sp1 p1).set (sp1 + 1) p2) (sp1 + 2) (rest ++ [c1, c2]) := by
  refine ⟨by simp; omega, by simp [hrLen], fun k p x hk hp hx => ?_⟩
  by_cases hkl : k < sp1
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hp
    rw [List.getElem?_append_left (by omega)] at hx
    have hx' : stkExprs[k]? = some x := by
      rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
    exact h.2.2 k p x (by omega) hp hx'
  · by_cases hk1 : k = sp1
    · subst k
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)] at hp
      cases Option.some.inj hp
      rw [List.getElem?_append_right (by omega), hrLen, Nat.sub_self] at hx
      cases Option.some.inj hx; exact ⟨hc1, hd1⟩
    · have hk2 : k = sp1 + 1 := by omega
      subst k
      rw [List.getElem?_set_self (by simp; omega)] at hp; cases Option.some.inj hp
      rw [List.getElem?_append_right (by omega), hrLen, show sp1 + 1 - sp1 = 1 by omega] at hx
      cases Option.some.inj hx; exact ⟨hc2, hd2⟩

private theorem pgExprStkOk_replace_three {m_ro : Mem 64} {stkWs : List (BitVec 64)} {sp1 : Nat}
    {stkExprs rest : List RoExprVal} {e c1 c2 c3 : RoExprVal} {p1 p2 p3 : BitVec 64}
    (h : PgExprStkOk m_ro stkWs (sp1 + 1) stkExprs)
    (hcap : sp1 + 3 ≤ stkWs.length) (hsplit : stkExprs = rest ++ [e]) (hrLen : rest.length = sp1)
    (hc1 : RoExpr m_ro p1 c1) (hd1 : roExprNamesDepthOk c1)
    (hc2 : RoExpr m_ro p2 c2) (hd2 : roExprNamesDepthOk c2)
    (hc3 : RoExpr m_ro p3 c3) (hd3 : roExprNamesDepthOk c3) :
    PgExprStkOk m_ro (((stkWs.set sp1 p1).set (sp1 + 1) p2).set (sp1 + 2) p3)
      (sp1 + 3) (rest ++ [c1, c2, c3]) := by
  refine ⟨by simp; omega, by simp [hrLen], fun k p x hk hp hx => ?_⟩
  by_cases hkl : k < sp1
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)] at hp
    rw [List.getElem?_append_left (by omega)] at hx
    have hx' : stkExprs[k]? = some x := by
      rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
    exact h.2.2 k p x (by omega) hp hx'
  · by_cases hk1 : k = sp1
    · subst k
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega)] at hp
      cases Option.some.inj hp
      rw [List.getElem?_append_right (by omega), hrLen, Nat.sub_self] at hx
      cases Option.some.inj hx; exact ⟨hc1, hd1⟩
    · by_cases hk2 : k = sp1 + 1
      · subst k
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)] at hp
        cases Option.some.inj hp
        rw [List.getElem?_append_right (by omega), hrLen, show sp1 + 1 - sp1 = 1 by omega] at hx
        cases Option.some.inj hx; exact ⟨hc2, hd2⟩
      · have hk3 : k = sp1 + 2 := by omega
        subst k
        rw [List.getElem?_set_self (by simp; omega)] at hp; cases Option.some.inj hp
        rw [List.getElem?_append_right (by omega), hrLen, show sp1 + 2 - sp1 = 2 by omega] at hx
        cases Option.some.inj hx; exact ⟨hc3, hd3⟩

private theorem roExprNamesDepthOk_app {d : BitVec 64} {a b : RoExprVal}
    (h : roExprNamesDepthOk (.app d a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun nm hm => h nm (List.mem_append_left _ hm), fun nm hm => h nm (List.mem_append_right _ hm)⟩

private theorem roExprNamesDepthOk_lam {d : BitVec 64} {bi : BitVec 8} {nm : RoNameVal}
    {a b : RoExprVal} (h : roExprNamesDepthOk (.lam d bi nm a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun x hm => h x (List.mem_append_left _ hm), fun x hm => h x (List.mem_append_right _ hm)⟩

private theorem roExprNamesDepthOk_forallE {d : BitVec 64} {bi : BitVec 8} {nm : RoNameVal}
    {a b : RoExprVal} (h : roExprNamesDepthOk (.forallE d bi nm a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun x hm => h x (List.mem_append_left _ hm), fun x hm => h x (List.mem_append_right _ hm)⟩

private theorem roExprNamesDepthOk_letE {d : BitVec 64} {nd : BitVec 8} {nm : RoNameVal}
    {a b c : RoExprVal} (h : roExprNamesDepthOk (.letE d nd nm a b c)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b ∧ roExprNamesDepthOk c :=
  ⟨fun x hm => h x (List.mem_append_left _ (List.mem_append_left _ hm)),
   fun x hm => h x (List.mem_append_left _ (List.mem_append_right _ hm)),
   fun x hm => h x (List.mem_append_right _ hm)⟩

private theorem roExprNamesDepthOk_proj {d : BitVec 64} {tnm : RoNameVal} {idx : Nat}
    {st : RoExprVal} (h : roExprNamesDepthOk (.proj d tnm idx st)) :
    tnm.depth ≤ 64 ∧ roExprNamesDepthOk st :=
  ⟨h tnm List.mem_cons_self, fun x hm => h x (List.mem_cons_of_mem _ hm)⟩

private theorem pg_store_stk1 {Γ : Env} (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {stkPtr sp ePtr v : BitVec 64} {idx : BitVec 32} {stkWs : List (BitVec 64)}
    {k : Expr Val Cont rs}
    (hc : RoCell64 m_ro (ePtr + 8#64 + (idx.setWidth 64 <<< 3)) v)
    (hi : sp.toNat < stkWs.length) (hfit : stkWs.length * 8 < 2 ^ 64)
    (hm : (Eq m_ro ⋆ array64 stkPtr stkWs ⋆ F) m)
    (hk : ∀ m', (Eq m_ro ⋆ array64 stkPtr (stkWs.set sp.toNat v) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (t := i64) sp, Arg.imm (t := i64) 8, ()) } fun p0 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) stkPtr, Arg.var (t := i64) p0.fst, ()) } fun p1 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var (t := i64) ePtr, Arg.imm (t := i32) idx, ()) fun p2 =>
       .store (t := i64) (Arg.var (t := i64) p2.fst) (Arg.var (t := i64) p1.fst) k) m := by
  have hmR : (Eq m_ro ⋆ (array64 stkPtr stkWs ⋆ F)) m := by sep_ac hm
  change wp Γ Q X
    (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
      (Arg.var (t := i64) ePtr, Arg.imm (t := i32) idx, ()) fun p2 =>
     .store (t := i64) (Arg.var (t := i64) p2.fst)
       (Arg.var (t := i64) (stkPtr + sp * (8 : BitVec 64))) k) m
  refine wp_call_ro_ctor_get hGet hc hmR ?_
  have ha : stkPtr + sp * (8 : BitVec 64) = stkPtr + BitVec.ofNat 64 (8 * sp.toNat) := by
    rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_eq sp (by omega)]
  have ⟨hok, hm1⟩ := store_array64 (i := sp.toNat) v hi
    (by sep_ac hm : (array64 stkPtr stkWs ⋆ (Eq m_ro ⋆ F)) m)
  refine ⟨by dsimp only [Arg.val]; rw [ha]; exact hok, ?_⟩
  dsimp only [Arg.val]; rw [ha]
  exact hk _ (by sep_ac hm1)

private theorem pg_store_stk_off {Γ : Env} (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {stkPtr sp off ePtr v : BitVec 64} {idx : BitVec 32} {stkWs : List (BitVec 64)}
    {k : Expr Val Cont rs}
    (hc : RoCell64 m_ro (ePtr + 8#64 + (idx.setWidth 64 <<< 3)) v)
    (hi : (sp + off).toNat < stkWs.length) (hfit : stkWs.length * 8 < 2 ^ 64)
    (hm : (Eq m_ro ⋆ array64 stkPtr stkWs ⋆ F) m)
    (hk : ∀ m', (Eq m_ro ⋆ array64 stkPtr (stkWs.set (sp + off).toNat v) ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) sp, Arg.imm (t := i64) off, ()) } fun pa =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (t := i64) pa.fst, Arg.imm (t := i64) 8, ()) } fun p0 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) stkPtr, Arg.var (t := i64) p0.fst, ()) } fun p1 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var (t := i64) ePtr, Arg.imm (t := i32) idx, ()) fun p2 =>
       .store (t := i64) (Arg.var (t := i64) p2.fst) (Arg.var (t := i64) p1.fst) k) m := by
  exact pg_store_stk1 hGet hc hi hfit hm hk

private theorem wp_sub_ult_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cap sp imm : BitVec 64} {eT eF : Expr Val Cont rs} {ok}
    (hle : sp.toNat ≤ cap.toNat)
    (hT : cap.toNat - sp.toNat < imm.toNat → wp Γ Q X eT m)
    (hF : sp.toNat + imm.toNat ≤ cap.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var cap, Arg.var sp, ()) } fun p =>
     .let_ (ts := [Ty.bool])
      { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok,
        args := (Arg.var p.fst, Arg.imm imm, ()) } fun q =>
     .jnz (Arg.var q.fst) eT eF) m := by
  have hsub : (cap - sp).toNat = cap.toNat - sp.toNat := by bv_omega
  change wp Γ Q X (.let_ (ts := [Ty.bool])
    { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok,
      args := (Arg.var (t := i64) (cap - sp), Arg.imm imm, ()) } fun q =>
    .jnz (Arg.var q.fst) eT eF) m
  exact wp_cmp_ult_jnz (fun h => hT (by omega)) (fun h => hF (by omega))

private theorem wp_and_ne0_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont rs} {ok}
    (hT : (a &&& b) ≠ 0#64 → wp Γ Q X eT m) (hF : (a &&& b) = 0#64 → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.and i64, args := (Arg.var a, Arg.var b, ()) } fun p =>
     .let_ (ts := [Ty.bool])
      { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool ok,
        args := (Arg.var p.fst, Arg.imm 0, ()) } fun q =>
     .jnz (Arg.var q.fst) eT eF) m := by
  change wp Γ Q X (.let_ (ts := [Ty.bool])
    { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool ok,
      args := (Arg.var (t := i64) (a &&& b), Arg.imm 0, ()) } fun q =>
    .jnz (Arg.var q.fst) eT eF) m
  exact wp_cmp_ne_jnz hT hF

/-- Factored `app`/`lam`/`forallE`/`letE`/`mdata`/`proj` step for `lk_ro_scan_expr_stk_wp`. -/
private theorem pg_scan_nonleaf_wp {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec)
    {Q : Post [i64]} {X : XPost} {m_ro m' : Mem 64} {F : Mem 64 → Prop}
    {dataMask scPtr exprStk exprCap visBuf visCap visLen sp1 stepsNext ePtr : BitVec 64}
    {sW vW : List (BitVec 64)} {initE sE rest : List RoExprVal} {vN : List RoNameVal}
    {eVal : RoExprVal} {J : Cont [i64, i64]}
    {ok5 ok5c ok6 ok6c ok7 ok7c ok8 ok8c ok10 ok10c ok11 ok11e ok11c}
    (hStk : PgExprStkOk m_ro sW (sp1.toNat + 1) sE)
    (hVis : PgVisOk m_ro vW visLen.toNat vN)
    (hInv : pgScanInv dataMask initE sE vN)
    (hsplit : sE = rest ++ [eVal]) (hrLen : rest.length = sp1.toNat)
    (heRo : RoExpr m_ro ePtr eVal) (heDep : roExprNamesDepthOk eVal)
    (hMaskOk : (eVal.data &&& dataMask) = 0#64)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : vW.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ exprCap.toNat)
    (hNotLeaf : pgExprTag eVal ≠ 0#32 ∧ pgExprTag eVal ≠ 1#32 ∧ pgExprTag eVal ≠ 2#32 ∧
      pgExprTag eVal ≠ 3#32 ∧ pgExprTag eVal ≠ 4#32 ∧ pgExprTag eVal ≠ 9#32)
    (hm' : (Eq m_ro ⋆ cell64 (scPtr + 40#64) visLen ⋆
      array64 exprStk sW ⋆ array64 visBuf vW ⋆ F) m')
    (hFail : ∀ vLen' vW' vN' m1,
      vW'.length = vW.length → PgVisOk m_ro vW' vLen'.toNat vN' →
      (∃ extra, vN' = vN ++ extra) →
      (Eq m_ro ⋆ cell64 (scPtr + 40#64) vLen' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW' ⋆ F) m1 →
      Q (stepsNext, ()) m1)
    (hJump : ∀ (spN vLen' : BitVec 64) (sW' vW' : List (BitVec 64))
      (sE' : List RoExprVal) (vN' : List RoNameVal) (mN : Mem 64),
      spN.toNat ≤ exprCap.toNat → sW'.length = sW.length → vW'.length = vW.length →
      PgExprStkOk m_ro sW' spN.toNat sE' → PgVisOk m_ro vW' vLen'.toNat vN' →
      (∃ extra, vN' = vN ++ extra) → pgScanInv dataMask initE sE' vN' →
      (Eq m_ro ⋆ cell64 (scPtr + 40#64) vLen' ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ F) mN →
      J (stepsNext, spN, ()) mN) :
    let tag := pgExprTag eVal
    wp Γ Q X
      (.let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok5,
          args := (Arg.var tag, Arg.imm 5, ()) } fun p5 =>
       .jnz (Arg.var p5.fst)
         (.let_ (ts := [i64])
           { sig := [i64, i64], code := OpCode.sub i64,
             args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
          .let_ (ts := [Ty.bool])
           { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok5c,
             args := (Arg.var ps.fst, Arg.imm 2, ()) } fun pc =>
          .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
            (.let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
             .let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
             .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
               (Arg.var ePtr, Arg.imm 0, ()) fun v0 =>
             .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
              (.let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
               .let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
               .let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
               .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                 (Arg.var ePtr, Arg.imm 1, ()) fun v1 =>
               .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                (.let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var sp1, Arg.imm 2, ()) } fun spN =>
                 .jump J (Arg.var stepsNext, Arg.var spN.fst, ())))))
        (.let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok6,
            args := (Arg.var tag, Arg.imm 6, ()) } fun p6 =>
         .jnz (Arg.var p6.fst)
           (.let_ (ts := [i64])
             { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
            .let_ (ts := [Ty.bool])
             { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok6c,
               args := (Arg.var ps.fst, Arg.imm 2, ()) } fun pc =>
            .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
             (.let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
              .let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
              .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
              .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                  (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                 (.let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var sp1, Arg.imm 2, ()) } fun spN =>
                  .jump J (Arg.var stepsNext, Arg.var spN.fst, ())))))
         (.let_ (ts := [Ty.bool])
           { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok7,
             args := (Arg.var tag, Arg.imm 7, ()) } fun p7 =>
          .jnz (Arg.var p7.fst)
            (.let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.sub i64,
                args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
             .let_ (ts := [Ty.bool])
              { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok7c,
                args := (Arg.var ps.fst, Arg.imm 2, ()) } fun pc =>
             .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
              (.let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
               .let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
               .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                 (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
               .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                (.let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                 .let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                 .let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                 .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                   (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                 .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                  (.let_ (ts := [i64])
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var sp1, Arg.imm 2, ()) } fun spN =>
                   .jump J (Arg.var stepsNext, Arg.var spN.fst, ())))))
          (.let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok8,
              args := (Arg.var tag, Arg.imm 8, ()) } fun p8 =>
           .jnz (Arg.var p8.fst)
             (.let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.sub i64,
                 args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
              .let_ (ts := [Ty.bool])
               { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok8c,
                 args := (Arg.var ps.fst, Arg.imm 3, ()) } fun pc =>
              .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                  (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
                .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                 (.let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                  .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                    (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                  .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var sp1, Arg.imm 2, ()) } fun c0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var c0.fst, Arg.imm 8, ()) } fun c1 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var c1.fst, ()) } fun c2 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var ePtr, Arg.imm 3, ()) fun v2 =>
                    .store (t := i64) (Arg.var v2.fst) (Arg.var c2.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 3, ()) } fun spN =>
                      .jump J (Arg.var stepsNext, Arg.var spN.fst, ()))))))
           (.let_ (ts := [Ty.bool])
             { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok10,
               args := (Arg.var tag, Arg.imm 10, ()) } fun p10 =>
            .jnz (Arg.var p10.fst)
              (.let_ (ts := [Ty.bool])
                { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok10c,
                  args := (Arg.var sp1, Arg.var exprCap, ()) } fun pc =>
               .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
                (.let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                 .let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                 .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                   (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
                 .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                  (.let_ (ts := [i64])
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var sp1, Arg.imm 1, ()) } fun spN =>
                   .jump J (Arg.var stepsNext, Arg.var spN.fst, ()))))
            (.let_ (ts := [Ty.bool])
              { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok11,
                args := (Arg.var tag, Arg.imm 11, ()) } fun p11 =>
             .jnz (Arg.var p11.fst)
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var scPtr, Arg.imm 40, ()) } fun pvl =>
                .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                  (Arg.var ePtr, Arg.imm 0, ()) fun ptnm =>
                .call "lk_ro_vis_enqueue" (as := [i64, i64, i64, i64]) (bs := [i32])
                  (Arg.var visBuf, Arg.var visCap, Arg.var pvl.fst, Arg.var ptnm.fst, ()) fun pr =>
                .let_ (ts := [Ty.bool])
                 { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok11e,
                   args := (Arg.var pr.fst, Arg.imm 0, ()) } fun pq =>
                .jnz (Arg.var pq.fst) (.ret (Arg.var stepsNext, ()))
                 (.let_ (ts := [Ty.bool])
                   { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok11c,
                     args := (Arg.var sp1, Arg.var exprCap, ()) } fun pc =>
                  .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var ePtr, Arg.imm 2, ()) fun v0 =>
                    .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 1, ()) } fun spN =>
                      .jump J (Arg.var stepsNext, Arg.var spN.fst, ())))))
               (.ret (Arg.var stepsNext, ())))))))) m' := by
  have hFail0 : Q (stepsNext, ()) m' := hFail visLen vW vN m' rfl hVis ⟨[], by simp⟩ hm'
  have hmStk : (Eq m_ro ⋆ array64 exprStk sW ⋆
      (cell64 (scPtr + 40#64) visLen ⋆ array64 visBuf vW ⋆ F)) m' := by sep_ac hm'
  cases eVal with
  | bvar _ _ => exact absurd rfl hNotLeaf.1
  | fvar _ _ => exact absurd rfl hNotLeaf.2.1
  | mvar _ _ => exact absurd rfl hNotLeaf.2.2.1
  | sort _ _ => exact absurd rfl hNotLeaf.2.2.2.1
  | const _ _ _ => exact absurd rfl hNotLeaf.2.2.2.2.1
  | lit _ _ => exact absurd rfl hNotLeaf.2.2.2.2.2
  | app dA fn arg =>
    rcases heRo with ⟨p0, p1, _, hc0, hc1, hfn, harg⟩
    obtain ⟨hd1, hd2⟩ := roExprNamesDepthOk_app heDep
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun hcap2 => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have hsp1A : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (by simpa using hc0) (by omega) (by omega) hmStk fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc1)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    rw [hsp1A] at hm2
    exact hJump (sp1 + 2#64) visLen _ vW (rest ++ [fn, arg]) vN m2 (by omega) (by simp) rfl
      (hsp1A2 ▸ pgExprStkOk_replace_two hStk (by omega) hsplit hrLen hfn hd1 harg hd2)
      hVis ⟨[], by simp⟩
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hc => by
        have h1 := hc fn List.mem_cons_self
        have h2 := hc arg (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨⟨hMaskOk, h1.1, h2.1⟩, fun x hx => (List.mem_append.mp hx).elim (h1.2 x) (h2.2 x)⟩)
      (by sep_ac hm2)
  | lam dL bi bnm ty bd =>
    rcases heRo with ⟨_, p1, p2, _, _, hc1, hc2, _, _, hty, hbd⟩
    obtain ⟨hd1, hd2⟩ := roExprNamesDepthOk_lam heDep
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun hcap2 => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have hsp1A : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hmStk fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc2)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    rw [hsp1A] at hm2
    exact hJump (sp1 + 2#64) visLen _ vW (rest ++ [ty, bd]) vN m2 (by omega) (by simp) rfl
      (hsp1A2 ▸ pgExprStkOk_replace_two hStk (by omega) hsplit hrLen hty hd1 hbd hd2)
      hVis ⟨[], by simp⟩
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hc => by
        have h1 := hc ty List.mem_cons_self
        have h2 := hc bd (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨⟨hMaskOk, h1.1, h2.1⟩, fun x hx => (List.mem_append.mp hx).elim (h1.2 x) (h2.2 x)⟩)
      (by sep_ac hm2)
  | forallE dF bi bnm ty bd =>
    rcases heRo with ⟨_, p1, p2, _, _, hc1, hc2, _, _, hty, hbd⟩
    obtain ⟨hd1, hd2⟩ := roExprNamesDepthOk_forallE heDep
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun hcap2 => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have hsp1A : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hmStk fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc2)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    rw [hsp1A] at hm2
    exact hJump (sp1 + 2#64) visLen _ vW (rest ++ [ty, bd]) vN m2 (by omega) (by simp) rfl
      (hsp1A2 ▸ pgExprStkOk_replace_two hStk (by omega) hsplit hrLen hty hd1 hbd hd2)
      hVis ⟨[], by simp⟩
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hc => by
        have h1 := hc ty List.mem_cons_self
        have h2 := hc bd (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨⟨hMaskOk, h1.1, h2.1⟩, fun x hx => (List.mem_append.mp hx).elim (h1.2 x) (h2.2 x)⟩)
      (by sep_ac hm2)
  | letE dE nd bnm ty val bd =>
    rcases heRo with ⟨_, p1, p2, p3, _, _, hc1, hc2, hc3, _, _, hty, hval, hbd⟩
    obtain ⟨hd1, hd2, hd3⟩ := roExprNamesDepthOk_letE heDep
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))))
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun hcap3 => ?_)
    have h3n : (3 : BitVec 64).toNat = 3 := rfl
    have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    have hsp1A3 : (sp1 + 3#64).toNat = sp1.toNat + 3 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hmStk fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc2)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    refine pg_store_stk_off (off := 2#64) hGet (roCell64_off hc3)
      (by simp; omega) (by simp; omega) hm2 fun m3 hm3 => ?_
    rw [hsp1A1, hsp1A2] at hm3
    exact hJump (sp1 + 3#64) visLen _ vW (rest ++ [ty, val, bd]) vN m3 (by omega) (by simp) rfl
      (hsp1A3 ▸ pgExprStkOk_replace_three hStk (by omega) hsplit hrLen hty hd1 hval hd2 hbd hd3)
      hVis ⟨[], by simp⟩
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hc => by
        have h1 := hc ty List.mem_cons_self
        have h2 := hc val (List.mem_cons_of_mem _ List.mem_cons_self)
        have h3 := hc bd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        refine ⟨⟨hMaskOk, h1.1, h2.1, h3.1⟩, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with h12 | h3m
        · exact (List.mem_append.mp h12).elim (h1.2 x) (h2.2 x)
        · exact h3.2 x h3m)
      (by sep_ac hm3)
  | mdata dM inner =>
    rcases heRo with ⟨p1, _, _, _, hc1, hinner⟩
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
            wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))))
    refine wp_cmp_uge_vv_jnz (fun _ => hFail0) (fun hlt => ?_)
    have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hmStk fun m1 hm1 => ?_
    exact hJump (sp1 + 1#64) visLen _ vW (rest ++ [inner]) vN m1 (by omega) (by simp) rfl
      (hsp1A1 ▸ pgExprStkOk_replace_one hStk hsplit hrLen hinner heDep)
      hVis ⟨[], by simp⟩
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hc => by
        have hi := hc inner List.mem_cons_self
        exact ⟨⟨hMaskOk, hi.1⟩, hi.2⟩)
      (by sep_ac hm1)
  | proj dP tnm idx st =>
    rcases heRo with ⟨p0, _, p2, _, hc0, _, hc2, htnm, _, hst⟩
    obtain ⟨htnmDep, hstDep⟩ := roExprNamesDepthOk_proj heDep
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
            wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))))))
    have hmRo : (Eq m_ro ⋆ (cell64 (scPtr + 40#64) visLen ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ F)) m' := by sep_ac hm'
    change wp Γ Q X (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
      (Arg.var ePtr, Arg.imm 0, ()) _) m'
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmRo ?_
    refine wp_call_ro_vis_enqueue (visCap := Arg.var visCap)
      (visLenOutPtr := Arg.var (scPtr + 40#64)) (F := array64 exprStk sW ⋆ F)
      hEnq hvL hv8 hVis htnm htnmDep (by sep_ac hm') ?_
    intro r vW1 vLen1 vN1 m1 hvL1 hr01 hVis1 hex1 htnmMem hm1
    rcases hr01 with rfl | rfl
    · exact wp_cmp_eq_jnz (fun _ => hFail vLen1 vW1 vN1 m1 hvL1 hVis1 hex1 (by sep_ac hm1))
        (fun h => absurd rfl h)
    · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_cmp_uge_vv_jnz
        (fun _ => hFail vLen1 vW1 vN1 m1 hvL1 hVis1 hex1 (by sep_ac hm1)) (fun hlt => ?_)
      have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
      have hm1Stk : (Eq m_ro ⋆ array64 exprStk sW ⋆
          (cell64 (scPtr + 40#64) vLen1 ⋆ array64 visBuf vW1 ⋆ F)) m1 := by sep_ac hm1
      refine pg_store_stk1 hGet (roCell64_off hc2) (by omega) (by omega) hm1Stk fun m2 hm2 => ?_
      exact hJump (sp1 + 1#64) vLen1 _ vW1 (rest ++ [st]) vN1 m2 (by omega) (by simp) hvL1
        (hsp1A1 ▸ pgExprStkOk_replace_one hStk hsplit hrLen hst hstDep)
        hVis1 hex1
        (pgScanInv_replace (hsplit ▸ hInv) hex1 fun S hsub hc => by
          have hs := hc st List.mem_cons_self
          refine ⟨⟨hMaskOk, hs.1⟩, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hstM
          · exact hsub _ (htnmMem rfl)
          · exact hs.2 x hstM)
        (by sep_ac hm2)

public section

theorem lk_ro_scan_expr_stk_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec) :
    ∀ xs m Q X, lkRoScanExprStkSpec xs m Q X → Func.wp Γ lk_ro_scan_expr_stk.body xs m Q X := by
  dsimp [lk_ro_scan_expr_stk]
  rintro ⟨(scPtr : BitVec 64), (dataMask : BitVec 64), (steps0 : BitVec 64), ⟨⟩⟩ m Q X
    ⟨m_ro, exprStk, exprCap, exprSp0, visBuf, visCap, visLen0, maxSteps,
     stkWs0, visWs0, stkExprs0, visNms0, R,
     hsL0, hs8, hvL0, hv8, hst0Le, hStk0, hVis0, hm0, hQ⟩
  unfold Func.wp lk_ro_scan_expr_stk_body; dsimp only
  let Ffix : Mem 64 → Prop :=
    cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
    cell64 (scPtr + 24#64) visBuf ⋆ cell64 (scPtr + 32#64) visCap ⋆
    cell64 (scPtr + 48#64) maxSteps ⋆ R
  have hPack : ∀ spC vlC sW vW m',
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ Ffix) m' →
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap spC visBuf visCap vlC maxSteps ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ R) m' := by
    intro spC vlC sW vW m' hx
    unfold proofGateScratchHdrMem; dsimp only [Ffix] at hx; sep_ac hx
  unfold proofGateScratchHdrMem at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      have hm1' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) visLen0 ⋆
          array64 exprStk stkWs0 ⋆ array64 visBuf visWs0 ⋆ Ffix) m1 := by
        dsimp only [Ffix]; sep_ac hm1
      let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (steps, sp, ()) m' =>
        sp.toNat ≤ exprCap.toNat ∧ steps0.toNat ≤ steps.toNat ∧ steps.toNat ≤ maxSteps.toNat ∧
        ∃ (vl : BitVec 64) (sW vW : List (BitVec 64))
          (sE : List RoExprVal) (vN : List RoNameVal),
          sW.length = stkWs0.length ∧ vW.length = visWs0.length ∧
          PgExprStkOk m_ro sW sp.toNat sE ∧ PgVisOk m_ro vW vl.toNat vN ∧
          (∃ extra, vN = visNms0 ++ extra) ∧ pgScanInv dataMask stkExprs0 sE vN ∧
          (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl ⋆
            array64 exprStk sW ⋆ array64 visBuf vW ⋆ Ffix) m'
      refine wp_loop_inv Inv (fun (steps, _, ()) _ => maxSteps.toNat - steps.toNat)
        (fun J hJ => ?_) (fun J (steps, sp, ()) m' hInv ih => ?_)
      · exact hJ (steps0, exprSp0, ()) m1
          ⟨by have := hStk0.1; omega, Nat.le_refl _, hst0Le, visLen0, stkWs0, visWs0,
           stkExprs0, visNms0, rfl, rfl, hStk0, hVis0, ⟨[], by simp⟩, fun _ _ h => h, hm1'⟩
      rcases hInv with
        ⟨hspLe, hstGe0, hstLe, vl, sW, vW, sE, vN, hsL, hvL, hStk, hVis, hex, hScan, hm'⟩
      clear hm0 hm1 hm1' m1
      by_cases hsp0 : sp.toNat = 0
      · have hgtSp : (0#64 : BitVec 64).ult sp = false := by unfold BitVec.ult; simp [hsp0]
        have hnil : sE = [] := List.eq_nil_of_length_eq_zero (by have := hStk.2.1; omega)
        have hDone : ∀ e ∈ stkExprs0,
            roExprNodesSafe dataMask e ∧ ∀ nm ∈ roExprConsts e, nm ∈ vN :=
          hScan vN (fun _ hx => hx) (by rw [hnil]; exact fun _ hx => nomatch hx)
        have hm'Sp : (cell64 (scPtr + 16#64) 1#64 ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) vl ⋆
            array64 exprStk sW ⋆ array64 visBuf vW ⋆ Ffix)) m' := by sep_ac hm'
        sym =>
          fsteps
          tactic =>
            rename_i hm2
            exact hQ steps 0#64 vl sW vW vN _ hsL hvL hstGe0 hstLe hVis hex
              (fun _ => hDone) (hPack 0#64 vl sW vW _ (by sep_ac hm2))
      have hspPos : 0 < sp.toNat := by omega
      have hgtSp : (0#64 : BitVec 64).ult sp = true := by unfold BitVec.ult; simpa using hspPos
      by_cases hstGe : maxSteps.toNat ≤ steps.toNat
      · have hultSt : steps.ult maxSteps = false := by unfold BitVec.ult; simp [hstGe]
        sym =>
          fsteps
          tactic =>
            exact hQ steps 1#64 vl sW vW vN m' hsL hvL hstGe0 hstLe hVis hex
              (fun h => by cases h) (hPack 1#64 vl sW vW m' hm')
      have hstLt : steps.toNat < maxSteps.toNat := by omega
      have hultSt : steps.ult maxSteps = true := by unfold BitVec.ult; simp; omega
      have hstNext : (steps + 1#64).toNat = steps.toNat + 1 := by have := maxSteps.isLt; bv_omega
      let sp1 := sp - 1#64
      have hsp1Nat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
      have hStk1 : PgExprStkOk m_ro sW (sp1.toNat + 1) sE := by
        rwa [show sp1.toNat + 1 = sp.toNat by omega]
      obtain ⟨rest, eVal, hsplit, hrLen, heRo, heDep⟩ := pgExprStkOk_top hStk1
      obtain ⟨numObjs, htagLe11, heHdr⟩ := pgExpr_hdr_props heRo
      have ⟨hdrE, heNe, heEv, heTag, _, hcEH, _⟩ := heHdr
      have hFailN : ∀ vl' vW' vN' m2,
          vW'.length = vW.length → PgVisOk m_ro vW' vl'.toNat vN' →
          (∃ extra, vN' = vN ++ extra) →
          (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl' ⋆
            array64 exprStk sW ⋆ array64 visBuf vW' ⋆ Ffix) m2 →
          Q (steps + 1#64, ()) m2 := by
        intro vl' vW' vN' m2 hvL' hVis' hex' hm2
        have hexC : ∃ extra, vN' = visNms0 ++ extra := by
          rcases hex with ⟨e1, rfl⟩; rcases hex' with ⟨e2, rfl⟩
          exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩
        exact hQ (steps + 1#64) 1#64 vl' sW vW' vN' m2 hsL (hvL'.trans hvL)
          (by omega) (by omega) hVis' hexC (fun h => by cases h) (hPack 1#64 vl' sW vW' m2 hm2)
      have hFailHere : Q (steps + 1#64, ()) m' := hFailN vl vW vN m' rfl hVis ⟨[], by simp⟩ hm'
      have hm'Ro : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl ⋆
          array64 exprStk sW ⋆ array64 visBuf vW ⋆ Ffix)) m' := by sep_ac hm'
      have hm'Stk : (array64 exprStk sW ⋆ (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
          cell64 (scPtr + 40#64) vl ⋆ array64 visBuf vW ⋆ Ffix)) m' := by sep_ac hm'
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ProofGateCoreProofs.wp_load_array64 (idx := sp1) (by omega) (by omega) hm'Stk ?_
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr heNe, heEv, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic =>
          refine wp_call_ro_obj_tag_ptr hTag heNe heEv hcEH hm'Ro ?_; rw [heTag]
        ftactic =>
          have h11 : (11 : BitVec 32).toNat = 11 := rfl
          refine wp_cmp_ugt_jnz (fun hgt => by dsimp only at hgt; omega) (fun _ => ?_)
          refine wp_call_ro_expr_data hEData heHdr hm'Ro ?_
          refine wp_and_ne0_jnz (fun _ => hFailHere) (fun hMaskOk => ?_)
          have hLeafStep : ∀ (hok : ∀ S, (∀ nm ∈ vN, nm ∈ S) → pgScanAllOk dataMask S eVal),
              J (steps + 1#64, sp1, ()) m' := fun hok =>
            ih (steps + 1#64, sp1, ()) m' (by dsimp only; omega)
              ⟨by omega, by omega, by omega, vl, sW, vW, rest, vN, hsL, hvL,
               pgExprStkOk_pop hStk1 hsplit hrLen, hVis, hex,
               pgScanInv_pop (hsplit ▸ hScan) ⟨[], by simp⟩ hok, hm'⟩
          by_cases h0 : pgExprTag eVal = 0#32
          · rw [h0]
            refine wp_cmp_eq_jnz (fun _ => hLeafStep fun _ _ => ?_) (fun h => absurd rfl h)
            cases eVal <;> simp [pgExprTag] at h0; exact ⟨hMaskOk, fun _ h => nomatch h⟩
          refine wp_cmp_eq_jnz (fun h => absurd h h0) (fun _ => ?_)
          by_cases h3 : pgExprTag eVal = 3#32
          · rw [h3]
            refine wp_cmp_eq_jnz (fun _ => hLeafStep fun _ _ => ?_) (fun h => absurd rfl h)
            cases eVal <;> simp [pgExprTag] at h3; exact ⟨hMaskOk, fun _ h => nomatch h⟩
          refine wp_cmp_eq_jnz (fun h => absurd h h3) (fun _ => ?_)
          by_cases h9 : pgExprTag eVal = 9#32
          · rw [h9]
            refine wp_cmp_eq_jnz (fun _ => hLeafStep fun _ _ => ?_) (fun h => absurd rfl h)
            cases eVal <;> simp [pgExprTag] at h9; exact ⟨hMaskOk, fun _ h => nomatch h⟩
          refine wp_cmp_eq_jnz (fun h => absurd h h9) (fun _ => ?_)
          by_cases h1 : pgExprTag eVal = 1#32
          · rw [h1]; exact wp_cmp_eq_jnz (fun _ => hFailHere) (fun h => absurd rfl h)
          refine wp_cmp_eq_jnz (fun h => absurd h h1) (fun _ => ?_)
          by_cases h2 : pgExprTag eVal = 2#32
          · rw [h2]; exact wp_cmp_eq_jnz (fun _ => hFailHere) (fun h => absurd rfl h)
          refine wp_cmp_eq_jnz (fun h => absurd h h2) (fun _ => ?_)
          by_cases h4 : pgExprTag eVal = 4#32
          · rw [h4]
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            cases eVal with
            | const dC nm us =>
              rcases heRo with ⟨nmPtr, _, _, hcNm, _, hnmRo, _⟩
              have hnmDep : nm.depth ≤ 64 := heDep nm List.mem_cons_self
              change wp Γ Q X (.call (rs := [i64]) "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                (Arg.var _, Arg.imm 0, ()) _) m'
              refine wp_call_ro_ctor_get hGet (by simpa using hcNm) hm'Ro ?_
              refine wp_call_ro_vis_enqueue (visCap := Arg.var visCap)
                (visLenOutPtr := Arg.var (scPtr + 40#64))
                (F := cell64 (scPtr + 16#64) 1#64 ⋆ array64 exprStk sW ⋆ Ffix)
                hEnq (by dsimp only [Arg.val]; omega) hv8 hVis hnmRo hnmDep
                (by dsimp only [Arg.val]; sep_ac hm') ?_
              intro r vW1 vl1 vN1 m2 hvL1 hr01 hVis1 hex1 hnmMem hm2
              dsimp only [Arg.val] at hm2
              rcases hr01 with rfl | rfl
              · exact wp_cmp_eq_jnz
                  (fun _ => hFailN vl1 vW1 vN1 m2 hvL1 hVis1 hex1 (by sep_ac hm2))
                  (fun h => absurd rfl h)
              · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                have hexC : ∃ extra, vN1 = visNms0 ++ extra := by
                  rcases hex with ⟨e1, rfl⟩; rcases hex1 with ⟨e2, rfl⟩
                  exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩
                exact ih (steps + 1#64, sp1, ()) m2 (by dsimp only; omega)
                  ⟨by omega, by omega, by omega, vl1, sW, vW1, rest, vN1, hsL, hvL1.trans hvL,
                   pgExprStkOk_pop hStk1 hsplit hrLen, hVis1, hexC,
                   pgScanInv_pop (hsplit ▸ hScan) hex1 (fun S hsub =>
                     ⟨by simpa [roExprNodesSafe, RoExprVal.data] using hMaskOk, fun y hy => by
                       rcases List.mem_singleton.mp hy with rfl; exact hsub _ (hnmMem rfl)⟩),
                   by sep_ac hm2⟩
            | _ => simp [pgExprTag] at h4
          refine wp_cmp_eq_jnz (fun h => absurd h h4) (fun _ => ?_)
          exact pg_scan_nonleaf_wp (F := cell64 (scPtr + 16#64) 1#64 ⋆ Ffix)
            hGet hEnq hStk1 hVis hScan hsplit hrLen heRo heDep hMaskOk
            (by omega) hs8 (by omega) hv8 (by dsimp only [sp1] at hsp1Nat; bv_omega)
            ⟨h0, h1, h2, h3, h4, h9⟩
            (by sep_ac hm')
            (fun vl' vW' vN' m2 hvL' hVis' hex' hm2 =>
              hFailN vl' vW' vN' m2 hvL' hVis' hex' (by sep_ac hm2))
            (fun spN vl' sW' vW' sE' vN' mN hspN hsW' hvW' hStkN hVisN hexN hScanN hmN => by
              have hexC : ∃ extra, vN' = visNms0 ++ extra := by
                rcases hex with ⟨e1, rfl⟩; rcases hexN with ⟨e2, rfl⟩
                exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩
              exact ih (steps + 1#64, spN, ()) mN (by dsimp only; omega)
                ⟨hspN, by omega, by omega, vl', sW', vW', sE', vN',
                 hsW'.trans hsL, hvW'.trans hvL, hStkN, hVisN, hexC, hScanN, by sep_ac hmN⟩)

end

/-! ## 2. Transitive `<= std3` BFS Closure Proof (`lk_ro_check_expr_std3_wp`) -/

private def pgBfsNodeOk (pe : RoProofEnv) (visNms : List RoNameVal) (nm : RoNameVal) : Prop :=
  ∃ ci,
    roEnvFindPure pe.base nm = some ci ∧
    roConstInfoIsSafeDecl ci (pe.quotKind nm) = true ∧
    (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) ∧
    (∀ cv, ci = .quotInfo cv → roNameIsStdQuotPure nm = true) ∧
    (∀ nm' ∈ roConstInfoDeclNames ci, nm' ∈ visNms) ∧
    (∀ e ∈ roProofEnvDeclExprs pe nm ci,
      roExprNodesSafe (roDeclDataMask ci) e ∧ ∀ nm' ∈ roExprConsts e, nm' ∈ visNms)

private theorem pgBfsNodeOk_append {pe : RoProofEnv} {visNms extra : List RoNameVal}
    {nm : RoNameVal} (h : pgBfsNodeOk pe visNms nm) :
    pgBfsNodeOk pe (visNms ++ extra) nm := by
  rcases h with ⟨ci, hfind, hsafe, hax, hqt, hdn, hde⟩
  exact ⟨ci, hfind, hsafe, hax, hqt,
    fun nm' h => List.mem_append_left _ (hdn nm' h),
    fun e he => ⟨(hde e he).1, fun nm' h => List.mem_append_left _ ((hde e he).2 nm' h)⟩⟩

private theorem pgBfs_finish {pe : RoProofEnv} {proofVal : RoExprVal} {visNms : List RoNameVal}
    (hProofSafe : roExprNodesSafe lkNoFVarMVarLParamMask proofVal)
    (hProofConsts : ∀ nm ∈ roExprConsts proofVal, nm ∈ visNms)
    (hAll : ∀ nm ∈ visNms, pgBfsNodeOk pe visNms nm) :
    RoExprClosedStd3 pe proofVal := by
  have hReachMem : ∀ a b, RoConstReach pe a b → a ∈ visNms → b ∈ visNms := by
    intro a b hr
    induction hr with
    | refl _ => exact id
    | step hstep _ ih =>
      intro ha
      rcases hstep with ⟨ci, hfind, hdep⟩
      obtain ⟨ci', hfind', _, _, _, hdn, hde⟩ := hAll _ ha
      rw [hfind] at hfind'; cases Option.some.inj hfind'
      rcases hdep with hnm | ⟨e, he, hb⟩
      · exact ih (hdn _ hnm)
      · exact ih ((hde e he).2 _ hb)
  refine ⟨hProofSafe, fun nm hreach => ?_⟩
  rcases hreach with ⟨nm0, hnm0, hr⟩
  have hnmVis : nm ∈ visNms := hReachMem nm0 nm hr (hProofConsts nm0 hnm0)
  obtain ⟨ci, hfind, hsafe, hax, hqt, _, hde⟩ := hAll nm hnmVis
  exact ⟨ci, hfind, hsafe, hax, hqt, fun e he => (hde e he).1⟩

private theorem pg_bfs_anti_spoof_wp {Γ : Env}
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m1 : Mem 64} {F : Mem 64 → Prop}
    {ciPtr nmPtr : BitVec 64} {ci : RoConstInfoVal} {nm : RoNameVal}
    {k : Expr Val Cont [i32]} {okAx okStd3 okQt okStdQ}
    (hciRo : RoConstInfo m_ro ciPtr ci) (hnmRo : RoName m_ro nmPtr nm)
    (hm1 : (Eq m_ro ⋆ F) m1) (hFail : Q (0#32, ()) m1)
    (hk : (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) →
      (∀ cv, ci = .quotInfo cv → roNameIsStdQuotPure nm = true) →
      wp Γ Q X k m1) :
    wp Γ Q X
      (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var ciPtr, ()) fun pTag =>
       .group
         (fun (_Js : Tup Cont [[]]) =>
           Blocks.cons (ts := []) (fun (_ : Tup Val []) => k) Blocks.nil)
         (fun Js =>
           .let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okAx,
              args := (Arg.var pTag.fst, Arg.imm 0, ()) } fun qAx =>
           .jnz (Arg.var qAx.fst)
             (.call "lk_ro_name_is_std3_axiom" (as := [i64]) (bs := [i32])
               (Arg.var nmPtr, ()) fun pStd =>
              .let_ (ts := [Ty.bool])
               { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okStd3,
                 args := (Arg.var pStd.fst, Arg.imm 0, ()) } fun qStd =>
              .jnz (Arg.var qStd.fst) (.ret (Arg.imm 0, ())) (.jump Js.fst PUnit.unit))
             (.group
               (fun (_Js1 : Tup Cont [[]]) =>
                 Blocks.cons (ts := []) (fun (_ : Tup Val []) => .jump Js.fst PUnit.unit)
                   Blocks.nil)
               (fun Js1 =>
                 .let_ (ts := [Ty.bool])
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okQt,
                    args := (Arg.var pTag.fst, Arg.imm 4, ()) } fun qQt =>
                 .jnz (Arg.var qQt.fst)
                   (.call "lk_ro_name_is_std_quot" (as := [i64]) (bs := [i32])
                     (Arg.var nmPtr, ()) fun pQ =>
                    .let_ (ts := [Ty.bool])
                     { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okStdQ,
                       args := (Arg.var pQ.fst, Arg.imm 0, ()) } fun qQ =>
                    .jnz (Arg.var qQ.fst) (.ret (Arg.imm 0, ())) (.jump Js1.fst PUnit.unit))
                   (.jump Js1.fst PUnit.unit))))) m1 := by
  obtain ⟨hdrCi, _, _, _, hciNe, hciEv, _, _, _, _, hcCiH, _, _, _, htagCi⟩ :=
    roConstInfo_tag_cval hciRo
  refine wp_call_ro_obj_tag_ptr hTag hciNe hciEv hcCiH hm1 ?_
  refine wp_join_group
    (fun () mJ => mJ = m1 ∧
      (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) ∧
      (∀ cv, ci = .quotInfo cv → roNameIsStdQuotPure nm = true))
    (fun _ () mJ ⟨hmJ, haxOk, hqtOk⟩ => by subst hmJ; exact hk haxOk hqtOk)
    (fun _ hJ => ?_)
  cases ci with
  | axInfo cv isU =>
    rw [htagCi.1]
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_call_ro_name_is_std3_axiom hStd3 hnmRo hm1 ?_
    cases haxNm : roNameIsStd3AxiomPure nm with
    | false => exact wp_cmp_eq_jnz (fun _ => hFail) (fun h => absurd rfl h)
    | true =>
      exact wp_cmp_eq_jnz (fun h => by cases h)
        (fun _ => hJ () m1 ⟨rfl, (fun _ _ _ => haxNm), (fun _ h => by cases h)⟩)
  | quotInfo cv =>
    rw [htagCi.1]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_join_group
      (fun () mJ => mJ = m1 ∧ roNameIsStdQuotPure nm = true)
      (fun _ () mJ ⟨hmJ, hqNm⟩ => by
        subst mJ; exact hJ () m1 ⟨rfl, (fun _ _ h => by cases h), (fun _ _ => hqNm)⟩)
      (fun _ hJ1 => ?_)
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_call_ro_name_is_std_quot hStdQ hnmRo hm1 ?_
    cases hqNm : roNameIsStdQuotPure nm with
    | false => exact wp_cmp_eq_jnz (fun _ => hFail) (fun h => absurd rfl h)
    | true =>
      exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ => hJ1 () m1 ⟨rfl, hqNm⟩)
  | defnInfo _ _ _ _ _ | thmInfo _ | opaqueInfo _
  | inductInfo _ _ _ _ _ _ _ _ _ | ctorInfo _ _ _ _ _ _ | recInfo _ _ _ _ _ _ _ _ _ =>
    rw [htagCi.1]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_join_group (fun () mJ => mJ = m1)
      (fun _ () mJ hmJ => by
        subst mJ; exact hJ () m1 ⟨rfl, (fun _ _ h => by cases h), (fun _ h => by cases h)⟩)
      (fun _ hJ1 => ?_)
    exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ => hJ1 () m1 rfl)

/-- Factored `push_cinfo_exprs` + `dmask` + `scan_expr_stk` tail of the BFS loop body. -/
private theorem pg_bfs_push_and_scan_wp {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec)
    {Q : Post [i32]} {X : XPost} {m_ro mB : Mem 64} {Fwl : Mem 64 → Prop}
    {pe : RoProofEnv} {nm : RoNameVal} {ci : RoConstInfoVal}
    {scPtr exprStk exprCap visBuf visCap maxSteps pairsPtr spC vl2 ciPtr
      stepsNext visHeadNext : BitVec 64}
    {sW vW2 wW1 : List (BitVec 64)} {vN2 : List RoNameVal}
    {J : Cont [i64, i64]} {okPush okLp okSp}
    (hciRo : RoConstInfo m_ro ciPtr ci)
    (hdepExprs : ∀ e ∈ roProofEnvDeclExprs pe nm ci, roExprNamesDepthOk e)
    (hthm : ∀ cv, ci = .thmInfo cv →
      ∃ val, pe.thmVal nm = some val ∧
        ∀ p, RoConstInfo m_ro p (.thmInfo cv) → RoThmValAt m_ro p val)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hv2L : vW2.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hstLe : stepsNext.toNat ≤ maxSteps.toNat)
    (hVis2 : PgVisOk m_ro vW2 vl2.toNat vN2)
    (hmB : (Eq m_ro ⋆
      proofGateScratchHdrMem scPtr exprStk exprCap spC visBuf visCap vl2 maxSteps ⋆
      array64 exprStk sW ⋆ array64 visBuf vW2 ⋆ array64 pairsPtr wW1 ⋆ Fwl) mB)
    (hFail : ∀ sp' vl' sW' vW' mX,
      sW'.length = sW.length → vW'.length = vW2.length →
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW1 ⋆ Fwl) mX →
      Q (0#32, ()) mX)
    (hCont : ∀ steps2 sp3 vl3 sW3 vW3 vN3 mE,
      stepsNext.toNat ≤ steps2.toNat → steps2.toNat ≤ maxSteps.toNat →
      sW3.length = sW.length → vW3.length = vW2.length →
      PgVisOk m_ro vW3 vl3.toNat vN3 → (∃ extra, vN3 = vN2 ++ extra) →
      (∀ e ∈ roProofEnvDeclExprs pe nm ci,
        roExprNodesSafe (roDeclDataMask ci) e ∧ ∀ nm' ∈ roExprConsts e, nm' ∈ vN3) →
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap sp3 visBuf visCap vl3 maxSteps ⋆
        array64 exprStk sW3 ⋆ array64 visBuf vW3 ⋆ array64 pairsPtr wW1 ⋆ Fwl) mE →
      J (steps2, visHeadNext, ()) mE) :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp0 =>
       .store (t := i64) (Arg.imm 0) (Arg.var psp0.fst)
       (.let_ (ts := [i64])
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp1 =>
        .call "lk_ro_push_cinfo_exprs" (as := [i64, i64, i64, i64]) (bs := [i32])
          (Arg.var ciPtr, Arg.var exprStk, Arg.var exprCap, Arg.var psp1.fst, ()) fun prP =>
        .let_ (ts := [Ty.bool])
         { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okPush,
           args := (Arg.var prP.fst, Arg.imm 0, ()) } fun qP =>
        .jnz (Arg.var qP.fst) (.ret (Arg.imm 0, ()))
        (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ciPtr, Arg.imm 0, ()) fun pv =>
         .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var pv.fst, Arg.imm 0, ()) fun pcv =>
         .group
           (fun (_Js : Tup Cont [[i64]]) =>
             Blocks.cons (ts := [i64])
               (fun (dm : Tup Val [i64]) =>
                 .call "lk_ro_scan_expr_stk" (as := [i64, i64, i64]) (bs := [i64])
                   (Arg.var scPtr, Arg.var dm.fst, Arg.var stepsNext, ()) fun pst =>
                 .let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp2 =>
                 .load i64 (Arg.var psp2.fst) fun sp3 =>
                 .let_ (ts := [Ty.bool])
                  { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool okSp,
                    args := (Arg.var sp3, Arg.imm 0, ()) } fun qSp =>
                 .jnz (Arg.var qSp.fst) (.ret (Arg.imm 0, ()))
                   (.jump J (Arg.var pst.fst, Arg.var visHeadNext, ())))
               Blocks.nil)
           (fun Js =>
             .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
               (Arg.var pcv.fst, Arg.imm 1, ()) fun plp =>
             .let_ (ts := [Ty.bool])
              { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool okLp,
                args := (Arg.var plp.fst, Arg.imm 1, ()) } fun qLp =>
             .jnz (Arg.var qLp.fst)
               (.jump Js.fst (Arg.imm 0x00000F0000000000, ()))
               (.jump Js.fst (Arg.imm 0x0000070000000000, ())))))) mB := by
  let Frest : Mem 64 → Prop :=
    cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
    cell64 (scPtr + 24#64) visBuf ⋆ cell64 (scPtr + 32#64) visCap ⋆
    cell64 (scPtr + 48#64) maxSteps ⋆ array64 pairsPtr wW1 ⋆ Fwl
  have hUnpack : ∀ sp' vl' sW' vW' mX,
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW1 ⋆ Fwl) mX →
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ Frest) mX := by
    intro sp' vl' sW' vW' mX hx; unfold proofGateScratchHdrMem at hx; dsimp only [Frest]; sep_ac hx
  have hPack : ∀ sp' vl' sW' vW' mX,
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ Frest) mX →
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW1 ⋆ Fwl) mX := by
    intro sp' vl' sW' vW' mX hx; unfold proofGateScratchHdrMem; dsimp only [Frest] at hx; sep_ac hx
  have hmB' := hUnpack spC vl2 sW vW2 mB hmB
  have hmBSp : (cell64 (scPtr + 16#64) spC ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) vl2 ⋆
      array64 exprStk sW ⋆ array64 visBuf vW2 ⋆ Frest)) mB := by sep_ac hmB'
  change wp Γ Q X (.store (t := i64) (Arg.imm 0) (Arg.var (scPtr + 16#64)) _) mB
  refine wp_store_cell64 hmBSp fun mC hmC => ?_
  change wp Γ Q X (.call "lk_ro_push_cinfo_exprs" (as := [i64, i64, i64, i64]) (bs := [i32])
    (Arg.var ciPtr, Arg.var exprStk, Arg.var exprCap, Arg.var (scPtr + 16#64), ()) _) mC
  apply wp_call_of_spec; apply hPushCi
  dsimp only [lkRoPushCinfoExprsSpec, vals, Arg.val]
  refine ⟨m_ro, ci, pe.thmVal nm, sW, 0#64,
    (cell64 (scPtr + 40#64) vl2 ⋆ array64 visBuf vW2 ⋆ Frest), hciRo,
    fun cv hciT => by
      subst hciT; obtain ⟨val, hopt, hall⟩ := hthm cv rfl; exact ⟨val, hopt, hall ciPtr hciRo⟩,
    hsL, hs8, Nat.zero_le _, by sep_ac hmC, ?_⟩
  intro rP sW2 sp2 mD hs2L hrP01 hrPOk hmD
  rcases hrP01 with rfl | rfl
  · exact wp_cmp_eq_jnz
      (fun _ => hFail sp2 vl2 sW2 vW2 mD hs2L rfl (hPack _ _ _ _ _ (by sep_ac hmD)))
      (fun h => absurd rfl h)
  · obtain ⟨hsp2Eq, hsp2Le, _, hpushedP⟩ := hrPOk rfl
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    obtain ⟨hdrCi, v, cvP, cv, _, _, _, _, _, _, _, hcv, hcvP, hcvRep, htagCi⟩ :=
      roConstInfo_tag_cval hciRo
    rcases hcvRep with ⟨_, lpPtr, _, _, _, _, hclp, _, _, hLp, _⟩
    have hDmaskEq : roDeclDataMask ci =
        if cv.levelParams.isEmpty then lkNoFVarMVarLParamMask else lkNoFVarMVarMask := by
      cases ci <;> rcases htagCi with ⟨_, rfl⟩ <;> rfl
    have hmDRo : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) sp2 ⋆ cell64 (scPtr + 40#64) vl2 ⋆
        array64 exprStk sW2 ⋆ array64 visBuf vW2 ⋆ Frest)) mD := by sep_ac hmD
    refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmDRo ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hcvP) hmDRo ?_
    refine wp_join_group (fun (dm, ()) mJ => mJ = mD ∧ dm = roDeclDataMask ci)
      (fun _ (dm, ()) mJ ⟨hmJ, hdm⟩ => ?_) (fun _ hJ => ?_)
    · subst mJ; subst hdm
      have hStk2 : PgExprStkOk m_ro sW2 sp2.toNat (roProofEnvDeclExprs pe nm ci) := by
        refine ⟨by omega, by simp [hsp2Eq, roProofEnvDeclExprs], fun k p ex hk hp hex' => ?_⟩
        have hp' : sW2[(0#64 : BitVec 64).toNat + k]? = some p := by simpa using hp
        exact ⟨hpushedP k p ex hp' hex', hdepExprs ex (List.mem_of_getElem? hex')⟩
      have hmDHdr : (Eq m_ro ⋆
          proofGateScratchHdrMem scPtr exprStk exprCap sp2 visBuf visCap vl2 maxSteps ⋆
          array64 exprStk sW2 ⋆ array64 visBuf vW2 ⋆ (array64 pairsPtr wW1 ⋆ Fwl)) mD := by
        have h := hPack sp2 vl2 sW2 vW2 mD (by sep_ac hmD); sep_ac h
      apply wp_call_of_spec; apply hScan
      dsimp only [lkRoScanExprStkSpec, vals, Arg.val]
      refine ⟨m_ro, exprStk, exprCap, sp2, visBuf, visCap, vl2, maxSteps, sW2, vW2,
        roProofEnvDeclExprs pe nm ci, vN2, (array64 pairsPtr wW1 ⋆ Fwl),
        by omega, hs8, hv2L, hv8, hstLe, hStk2, hVis2, hmDHdr, ?_⟩
      intro steps2 sp3 vl3 sW3 vW3 vN3 mE hs3L hv3L hst2Ge hst2Le hVis3 hex3 hScan3 hmE
      have hmE' := hUnpack sp3 vl3 sW3 vW3 mE (by sep_ac hmE)
      have hmESp : (cell64 (scPtr + 16#64) sp3 ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) vl3 ⋆
          array64 exprStk sW3 ⋆ array64 visBuf vW3 ⋆ Frest)) mE := by sep_ac hmE'
      change wp Γ Q X (.load i64 (Arg.var (scPtr + 16#64)) _) mE
      refine wp_load_cell64 hmESp ?_
      refine wp_cmp_ne_jnz
        (fun _ => hFail sp3 vl3 sW3 vW3 mE (hs3L.trans hs2L) hv3L (by sep_ac hmE))
        (fun hsp3Zero => ?_)
      exact hCont steps2 sp3 vl3 sW3 vW3 vN3 mE hst2Ge hst2Le (hs3L.trans hs2L) hv3L hVis3 hex3
        (hScan3 hsp3Zero) (by sep_ac hmE)
    · refine wp_call_ro_ctor_get hGet (roCell64_off hclp) hmDRo ?_
      cases hlp : cv.levelParams with
      | nil =>
        rw [hlp] at hLp
        have hlp1 : lpPtr = 1#64 := hLp; subst hlp1
        refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
        exact hJ (lkNoFVarMVarLParamMask, ()) mD ⟨rfl, by rw [hDmaskEq, hlp]; rfl⟩
      | cons _ _ =>
        rw [hlp] at hLp
        rcases hLp with ⟨_, _, _, _, hlpEv, _⟩
        have hlpNe1 : lpPtr ≠ 1#64 := fun h => by rw [h] at hlpEv; cases hlpEv
        refine wp_cmp_eq_jnz (fun h => absurd h hlpNe1) (fun _ => ?_)
        exact hJ (lkNoFVarMVarMask, ()) mD ⟨rfl, by rw [hDmaskEq, hlp]; rfl⟩

public section

theorem lk_ro_check_expr_std3_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hEnqCi : Γ.Has "lk_ro_enqueue_cinfo_names" lkRoEnqueueCinfoNamesSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec) :
    ∀ xs m Q X, lkRoCheckExprStd3Spec xs m Q X →
      Func.wp Γ lk_ro_check_expr_std3.body xs m Q X := by
  dsimp [lk_ro_check_expr_std3]
  rintro ⟨env, proofPtr, scPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, pe, proofVal, exprStk, exprCap, exprSp, visBuf, visCap, visLen0, maxSteps,
     pairsPtr, capPairs, wlMaxSteps, stkWs0, visWs0, wlWs0, R,
     hpe, hproofRo, hproofDep, hscNe, hstkL, hstk8, hvisL, hvis8, hwlL, hwl16, hm, hQ⟩
  unfold Func.wp lk_ro_check_expr_std3_body; dsimp only
  have henvPtr : env ≠ 0#64 ∧ (env &&& 1#64) = 0#64 := by
    rcases hpe.1 with ⟨_, _, _, _, hne, hev, _⟩; exact ⟨hne, hev⟩
  have hproofPtr : proofPtr ≠ 0#64 ∧ (proofPtr &&& 1#64) = 0#64 := by
    obtain ⟨_, _, _, hne, hev, _⟩ := pgExpr_hdr_props hproofRo; exact ⟨hne, hev⟩
  have hRet0 : ∀ sp' vl' sW vW wW m',
      sW.length = stkWs0.length → vW.length = visWs0.length → wW.length = wlWs0.length →
      (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps
        pairsPtr capPairs wlMaxSteps sW vW wW ⋆ R) m' → Q (0#32, ()) m' :=
    fun sp' vl' sW vW wW m' hs hv hw hm' =>
      hQ 0#32 sp' vl' sW vW wW m' hs hv hw (Or.inl rfl) (fun h => by cases h) hm'
  let Fwl : Mem 64 → Prop :=
    cell64 (scPtr + 56#64) pairsPtr ⋆ cell64 (scPtr + 64#64) capPairs ⋆
    cell64 (scPtr + 72#64) wlMaxSteps ⋆ R
  let Ffix : Mem 64 → Prop :=
    cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
    cell64 (scPtr + 24#64) visBuf ⋆ cell64 (scPtr + 32#64) visCap ⋆
    cell64 (scPtr + 48#64) maxSteps ⋆ Fwl
  have hFpack : ∀ sp' vl' sW vW wW m',
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' →
      (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps
        pairsPtr capPairs wlMaxSteps sW vW wW ⋆ R) m' := by
    intro sp' vl' sW vW wW m' hx
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
    have h64 : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by bv_omega
    have h72 : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by bv_omega
    rw [h64, h72]; dsimp only [Ffix, Fwl] at hx; sep_ac hx
  have hHdrPack : ∀ sp' vl' sW vW wW m',
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' →
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ (array64 pairsPtr wW ⋆ Fwl)) m' := by
    intro sp' vl' sW vW wW m' hx
    unfold proofGateScratchHdrMem; dsimp only [Ffix] at hx; sep_ac hx
  have hHdrUnpack : ∀ sp' vl' sW vW wW m',
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ (array64 pairsPtr wW ⋆ Fwl)) m' →
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' := by
    intro sp' vl' sW vW wW m' hx
    unfold proofGateScratchHdrMem at hx; dsimp only [Ffix]; sep_ac hx
  have hmU : (Eq m_ro ⋆ (cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
      cell64 (scPtr + 16#64) exprSp ⋆ cell64 (scPtr + 24#64) visBuf ⋆
      cell64 (scPtr + 32#64) visCap ⋆ cell64 (scPtr + 40#64) visLen0 ⋆
      cell64 (scPtr + 48#64) maxSteps ⋆ cell64 (scPtr + 56#64) pairsPtr ⋆
      cell64 (scPtr + 64#64) capPairs ⋆ cell64 (scPtr + 72#64) wlMaxSteps ⋆
      array64 pairsPtr wlWs0 ⋆ array64 exprStk stkWs0 ⋆ array64 visBuf visWs0 ⋆ R)) m := by
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hm
    have h64 : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by bv_omega
    have h72 : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by bv_omega
    rw [h64, h72] at hm; sep_ac hm
  sym =>
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr henvPtr.1, henvPtr.2, beq_self_eq_true, Bool.and_self,
        ↓reduceIte]
    fsteps_nogrp
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · ftactic =>
        have hexCapPos : 0 < exprCap.toNat := by bv_omega
        have hcap64 : 64 ≤ capPairs.toNat := by bv_omega
        sym =>
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hproofPtr.1, hproofPtr.2, beq_self_eq_true,
              Bool.and_self, ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_pg_expr_is_ground hGround hproofRo hmU ?_
          ftactic =>
            cases hgnd : exprDataIsGround proofVal.data with
            | false =>
              sym =>
                fsteps
                tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
            | true =>
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m1 pk1 hpk1 hpk1L hm1 m2 hm2 m3 hm3
                  rw [hpk1] at hm3
                  have hm3' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) 0#64 ⋆
                      array64 exprStk (stkWs0.set 0 proofPtr) ⋆ array64 visBuf visWs0 ⋆
                      array64 pairsPtr wlWs0 ⋆ Ffix) m3 := by
                    dsimp only [Ffix, Fwl]; sep_ac hm3
                  have hInitStk : PgExprStkOk m_ro (stkWs0.set 0 proofPtr) 1 [proofVal] :=
                    ⟨by simp; omega, rfl, fun k p e hk hp he => by
                      have hk0 : k = 0 := by omega
                      subst hk0
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
                      rw [List.getElem?_set_self (by omega)] at hp; cases Option.some.inj hp
                      exact ⟨hproofRo, hproofDep⟩⟩
                  have hInitVis : PgVisOk m_ro visWs0 0 [] :=
                    ⟨Nat.zero_le _, rfl, fun _ _ _ hk => absurd hk (by simp)⟩
                  apply wp_call_of_spec; apply hScan
                  dsimp only [lkRoScanExprStkSpec, vals, Arg.val]
                  refine ⟨m_ro, exprStk, exprCap, 1#64, visBuf, visCap, 0#64, maxSteps,
                    stkWs0.set 0 proofPtr, visWs0, [proofVal], [], (array64 pairsPtr wlWs0 ⋆ Fwl),
                    by simp [hstkL], hstk8, hvisL, hvis8, Nat.zero_le _, hInitStk, hInitVis,
                    hHdrPack 1#64 0#64 _ _ _ m3 hm3', ?_⟩
                  intro steps1 sp1 vl1 sW1 vW1 vN1 m4 hs1L hv1L _ hst1Le hVis1 _ hScan1 hm4
                  have hm4' := hHdrUnpack sp1 vl1 sW1 vW1 wlWs0 m4 hm4
                  have hs1L' : sW1.length = stkWs0.length := by simpa using hs1L
                  have hm4Sp : (cell64 (scPtr + 16#64) sp1 ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) vl1 ⋆
                      array64 exprStk sW1 ⋆ array64 visBuf vW1 ⋆
                      array64 pairsPtr wlWs0 ⋆ Ffix)) m4 := by sep_ac hm4'
                  sym =>
                    fsteps_nogrp
                    ftactic => refine wp_load_cell64 hm4Sp ?_
                    ftactic =>
                      by_cases hsp1Ne : sp1 ≠ 0#64
                      · sym =>
                          fsteps
                          tactic =>
                            exact hRet0 sp1 vl1 sW1 vW1 wlWs0 m4 hs1L' hv1L rfl
                              (hFpack sp1 vl1 sW1 vW1 wlWs0 m4 hm4')
                      have hsp1Zero : sp1 = 0#64 := Classical.not_not.mp hsp1Ne
                      subst hsp1Zero
                      obtain ⟨hProofSafe, hProofConsts⟩ :=
                        hScan1 rfl proofVal List.mem_cons_self
                      clear hm hmU hm1 hpk1 hpk1L pk1 m1 hm2 m2 hm3 hm3' m3 hm4 hm4Sp
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let Inv : Tup Val [i64, i64] → Mem 64 → Prop :=
                            fun (steps, visHead, ()) m' =>
                              steps.toNat ≤ maxSteps.toNat ∧
                              ∃ (spC vl : BitVec 64) (sW vW wW : List (BitVec 64))
                                (vN : List RoNameVal),
                                visHead.toNat ≤ vl.toNat ∧
                                sW.length = stkWs0.length ∧ vW.length = visWs0.length ∧
                                wW.length = wlWs0.length ∧
                                PgVisOk m_ro vW vl.toNat vN ∧
                                (∀ nm ∈ roExprConsts proofVal, nm ∈ vN) ∧
                                (∀ (k : Nat) (nm : RoNameVal),
                                  k < visHead.toNat → vN[k]? = some nm → pgBfsNodeOk pe vN nm) ∧
                                (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vl ⋆
                                  array64 exprStk sW ⋆ array64 visBuf vW ⋆
                                  array64 pairsPtr wW ⋆ Ffix) m'
                          refine wp_loop_inv Inv
                            (fun (steps, _, ()) _ => maxSteps.toNat - steps.toNat)
                            (fun J hJ => ?_) (fun J (steps, visHead, ()) m' hInv ih => ?_)
                          · exact hJ (steps1, 0#64, ()) m4
                              ⟨hst1Le, 0#64, vl1, sW1, vW1, wlWs0, vN1, Nat.zero_le _, hs1L',
                               hv1L, rfl, hVis1, hProofConsts, (fun _ _ hk => absurd hk (by simp)),
                               hm4'⟩
                          rcases hInv with
                            ⟨hstLe, spC, vl, sW, vW, wW, vN, hvhLe, hsL, hvL, hwL, hVis,
                             hPrfC, hDone, hm'⟩
                          clear hm4' m4 hVis1 hProofConsts
                          have hFailB : ∀ sp' vl' sW' vW' wW' mX,
                              sW'.length = stkWs0.length → vW'.length = visWs0.length →
                              wW'.length = wlWs0.length →
                              (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
                                array64 exprStk sW' ⋆ array64 visBuf vW' ⋆
                                array64 pairsPtr wW' ⋆ Ffix) mX → Q (0#32, ()) mX :=
                            fun sp' vl' sW' vW' wW' mX h1 h2 h3 hmX =>
                              hRet0 sp' vl' sW' vW' wW' mX h1 h2 h3
                                (hFpack sp' vl' sW' vW' wW' mX hmX)
                          have hm'Vl : (cell64 (scPtr + 40#64) vl ⋆ (Eq m_ro ⋆
                              cell64 (scPtr + 16#64) spC ⋆ array64 exprStk sW ⋆
                              array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by sep_ac hm'
                          sym =>
                            fsteps_nogrp
                            ftactic => refine wp_load_cell64 hm'Vl ?_
                            ftactic =>
                              by_cases hvhGe : vl.toNat ≤ visHead.toNat
                              · have hultVh : visHead.ult vl = false := by
                                  unfold BitVec.ult; simp; omega
                                have hAllDone : ∀ nm ∈ vN, pgBfsNodeOk pe vN nm := by
                                  intro nm hnm
                                  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hnm
                                  exact hDone k nm (by have := hVis.2.1; omega)
                                    (by rw [List.getElem?_eq_getElem hk, hget])
                                have hClosed : RoExprClosedStd3 pe proofVal :=
                                  pgBfs_finish hProofSafe hPrfC hAllDone
                                have hm'Sp : (cell64 (scPtr + 16#64) spC ⋆ (Eq m_ro ⋆
                                    cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
                                    array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
                                  sep_ac hm'
                                sym =>
                                  fsteps
                                  tactic =>
                                    rename_i hmF
                                    exact hQ 1#32 0#64 vl sW vW wW _ hsL hvL hwL (Or.inr rfl)
                                      (fun _ => ⟨hgnd, hClosed⟩)
                                      (hFpack 0#64 vl sW vW wW _ (by sep_ac hmF))
                              have hvhLt : visHead.toNat < vl.toNat := by omega
                              have hultVh : visHead.ult vl = true := by
                                unfold BitVec.ult; simp; omega
                              by_cases hstGe : maxSteps.toNat ≤ steps.toNat
                              · have hultSt : steps.ult maxSteps = false := by
                                  unfold BitVec.ult; simp [hstGe]
                                sym =>
                                  fsteps
                                  tactic => exact hFailB spC vl sW vW wW m' hsL hvL hwL hm'
                              have hstLt : steps.toNat < maxSteps.toNat := by omega
                              have hultSt : steps.ult maxSteps = true := by
                                unfold BitVec.ult; simp; omega
                              have hstInc : (steps + 1#64).toNat = steps.toNat + 1 := by
                                have := maxSteps.isLt; bv_omega
                              have hstInc' : (steps + (1 : BitVec 64)).toNat = steps.toNat + 1 :=
                                hstInc
                              have hvhInc : (visHead + 1#64).toNat = visHead.toNat + 1 := by
                                have := vl.isLt; bv_omega
                              have hvhVis : visHead.toNat < vW.length := by
                                have := hVis.1; omega
                              have hvhNms : visHead.toNat < vN.length := by
                                have := hVis.2.1; omega
                              let nmPtr := vW[visHead.toNat]'hvhVis
                              let nm := vN[visHead.toNat]'hvhNms
                              obtain ⟨hnmRo, hnmDep⟩ :=
                                hVis.2.2 visHead.toNat nmPtr nm hvhLt
                                  (List.getElem?_eq_getElem hvhVis)
                                  (List.getElem?_eq_getElem hvhNms)
                              have hm'Vis : (array64 visBuf vW ⋆ (Eq m_ro ⋆
                                  cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vl ⋆
                                  array64 exprStk sW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
                                sep_ac hm'
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ProofGateCoreProofs.wp_load_array64 (idx := visHead)
                                    hvhVis (by omega) hm'Vis ?_
                                fsteps_nogrp
                                ftactic =>
                                  have hsplitW : array64 pairsPtr wW =
                                      (array64 pairsPtr (wW.take 64) ⋆
                                        array64 (pairsPtr + BitVec.ofNat 64 (8 * 64))
                                          (wW.drop 64)) :=
                                    array64_split_at (by omega)
                                  have hmW : (Eq m_ro ⋆ array64 pairsPtr (wW.take 64) ⋆
                                      (array64 (pairsPtr + BitVec.ofNat 64 (8 * 64)) (wW.drop 64) ⋆
                                        cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vl ⋆
                                        array64 exprStk sW ⋆ array64 visBuf vW ⋆ Ffix)) m' := by
                                    rw [hsplitW] at hm'; sep_ac hm'
                                  apply wp_call_of_spec; apply hEnvFind
                                  dsimp only [lkRoEnvFindSpec, vals, Arg.val]
                                  refine ⟨m_ro, pe.base, nm, wW.take 64, _, hpe.1, hnmRo, hnmDep,
                                    by rw [List.length_take_of_le (by omega)]; rfl,
                                    by rw [List.length_take_of_le (by omega)]; decide, hmW, ?_⟩
                                  intro ciPtr pathWs1 mA hp1L hciFind hmA
                                  let wW1 := pathWs1 ++ wW.drop 64
                                  have hw1L : wW1.length = wlWs0.length := by
                                    simp [wW1, hp1L]; omega
                                  have hmA' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆
                                      cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
                                      array64 visBuf vW ⋆ array64 pairsPtr wW1 ⋆ Ffix) mA := by
                                    rw [array64_append, hp1L, List.length_take_of_le (by omega)]
                                    sep_ac hmA
                                  have hFailA : Q (0#32, ()) mA :=
                                    hFailB spC vl sW vW wW1 mA hsL hvL hw1L hmA'
                                  refine wp_cmp_eq_jnz (fun _ => hFailA) (fun hci0 => ?_)
                                  obtain ⟨ci, hfindEq, hciRo⟩ := hciFind hci0
                                  obtain ⟨⟨hdepNames, hdepExprs⟩, hciExtra⟩ := hpe.2 nm ci hfindEq
                                  have hmARo : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) spC ⋆
                                      cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
                                      array64 visBuf vW ⋆ array64 pairsPtr wW1 ⋆ Ffix)) mA := by
                                    sep_ac hmA'
                                  apply wp_call_of_spec; apply hSafeDecl
                                  dsimp only [lkRoCinfoIsSafeDeclSpec, vals, Arg.val]
                                  refine ⟨m_ro, ci, pe.quotKind nm, _, hciRo,
                                    fun cv hciQ => by
                                      subst hciQ
                                      obtain ⟨qk, hqopt, hall⟩ := hciExtra
                                      exact ⟨qk, hqopt, hall ciPtr hciRo⟩,
                                    hmARo, ?_⟩
                                  cases hsafe : roConstInfoIsSafeDecl ci (pe.quotKind nm) with
                                  | false =>
                                    exact wp_cmp_eq_jnz (fun _ => hFailA) (fun h => absurd rfl h)
                                  | true =>
                                    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                                    refine pg_bfs_anti_spoof_wp hTag hStd3 hStdQ hciRo hnmRo
                                      hmARo hFailA fun haxOk hqtOk => ?_
                                    change wp Γ Q X (.call (rs := [i32]) "lk_ro_enqueue_cinfo_names"
                                      (as := [i64, i64, i64, i64]) (bs := [i32])
                                      (Arg.var ciPtr, Arg.var visBuf, Arg.var visCap,
                                        Arg.var (scPtr + 40#64), ()) _) mA
                                    apply wp_call_of_spec; apply hEnqCi
                                    dsimp only [lkRoEnqueueCinfoNamesSpec, vals, Arg.val]
                                    refine ⟨m_ro, ci, vW, vl, vN,
                                      (cell64 (scPtr + 16#64) spC ⋆ array64 exprStk sW ⋆
                                        array64 pairsPtr wW1 ⋆ Ffix),
                                      hciRo, hdepNames, by omega, hvis8, hVis, by sep_ac hmA', ?_⟩
                                    intro rE vW2 vl2 vN2 mB hv2L hrE01 hVis2 hex2 hciNmsMem hmB
                                    have hv2L' : vW2.length = visWs0.length := hv2L.trans hvL
                                    rcases hrE01 with rfl | rfl
                                    · exact wp_cmp_eq_jnz
                                        (fun _ => hFailB spC vl2 sW vW2 wW1 mB hsL hv2L' hw1L
                                          (by sep_ac hmB))
                                        (fun h => absurd rfl h)
                                    · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                                      have hmBHdr : (Eq m_ro ⋆
                                          proofGateScratchHdrMem scPtr exprStk exprCap spC visBuf
                                            visCap vl2 maxSteps ⋆
                                          array64 exprStk sW ⋆ array64 visBuf vW2 ⋆
                                          array64 pairsPtr wW1 ⋆ Fwl) mB := by
                                        have h := hHdrPack spC vl2 sW vW2 wW1 mB (by sep_ac hmB)
                                        sep_ac h
                                      refine pg_bfs_push_and_scan_wp hGet hPushCi hScan hciRo
                                        hdepExprs
                                        (fun cv hciT => by
                                          subst hciT; exact hciExtra)
                                        (by omega) hstk8 (by omega) hvis8 (by omega) hVis2 hmBHdr
                                        (fun sp' vl' sW' vW' mX h1 h2 hmX =>
                                          hFailB sp' vl' sW' vW' wW1 mX (h1.trans hsL)
                                            (h2.trans hv2L') hw1L
                                            (hHdrUnpack sp' vl' sW' vW' wW1 mX (by sep_ac hmX)))
                                        (fun steps2 sp3 vl3 sW3 vW3 vN3 mE hst2Ge hst2Le hs3L hv3L
                                            hVis3 hex3 hDeOk hmE => by
                                          have hex23 : ∃ extra, vN3 = vN ++ extra := by
                                            rcases hex2 with ⟨e2, rfl⟩; rcases hex3 with ⟨e3, rfl⟩
                                            exact ⟨e2 ++ e3, by simp [List.append_assoc]⟩
                                          have hvl3Ge : vl.toNat ≤ vl3.toNat := by
                                            rcases hex23 with ⟨e, he⟩
                                            have h1 := hVis.2.1; have h2 := hVis3.2.1
                                            have := congrArg List.length he; simp at this; omega
                                          exact ih (steps2, visHead + 1#64, ()) mE
                                            (by dsimp only; omega)
                                            ⟨hst2Le, sp3, vl3, sW3, vW3, wW1, vN3, by omega,
                                             hs3L.trans hsL, hv3L.trans hv2L', hw1L, hVis3,
                                             (fun x hx => by
                                               rcases hex23 with ⟨e, rfl⟩
                                               exact List.mem_append_left _ (hPrfC x hx)),
                                             (fun k y hk hy => by
                                               rcases hex23 with ⟨e23, he23⟩
                                               by_cases hkl : k < visHead.toNat
                                               · rw [he23, List.getElem?_append_left (by omega)]
                                                   at hy
                                                 exact he23 ▸ pgBfsNodeOk_append (hDone k y hkl hy)
                                               · have hke : k = visHead.toNat := by omega
                                                 subst k
                                                 rw [he23, List.getElem?_append_left (by omega),
                                                   List.getElem?_eq_getElem hvhNms] at hy
                                                 cases Option.some.inj hy
                                                 refine ⟨ci, hfindEq, hsafe, haxOk, hqtOk,
                                                   ?_, hDeOk⟩
                                                 intro nm' hnm'
                                                 rcases hex3 with ⟨e3, rfl⟩
                                                 exact List.mem_append_left _
                                                   (hciNmsMem rfl nm' hnm')),
                                             hHdrUnpack sp3 vl3 sW3 vW3 wW1 mE (by sep_ac hmE)⟩)

/-! ## 3. Explicit `std3`, `Quot`, `CollectAxioms`, Child-`Data`, & Hostile Rejection Theorems -/

@[expose] def propextName (h : BitVec 64) : RoNameVal := .str .anon std3PropextBytes h
@[expose] def quotName (h : BitVec 64) : RoNameVal := .str .anon std3QuotBytes h
@[expose] def quotMkName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3QuotBytes h1) stdQuotMkBytes h2
@[expose] def quotLiftName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3QuotBytes h1) stdQuotLiftBytes h2
@[expose] def quotIndName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3QuotBytes h1) stdQuotIndBytes h2
@[expose] def badQuotName (h : BitVec 64) : RoNameVal :=
  .str .anon [0x42, 0x61, 0x64, 0x51, 0x75, 0x6F, 0x74, 0x00] h
@[expose] def quotSoundName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3QuotBytes h1) std3SoundBytes h2
@[expose] def classicalChoiceName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3ClassicalBytes h1) std3ChoiceBytes h2
@[expose] def sorryAxName (h : BitVec 64) : RoNameVal :=
  .str .anon [0x73, 0x6F, 0x72, 0x72, 0x79, 0x41, 0x78, 0x00] h
@[expose] def leanOfReduceBoolName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon [0x4C, 0x65, 0x61, 0x6E, 0x00] h1)
    [0x6F, 0x66, 0x52, 0x65, 0x64, 0x75, 0x63, 0x65, 0x42, 0x6F, 0x6F, 0x6C, 0x00] h2
@[expose] def leanTrustCompilerName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon [0x4C, 0x65, 0x61, 0x6E, 0x00] h1)
    [0x74, 0x72, 0x75, 0x73, 0x74, 0x43, 0x6F, 0x6D, 0x70, 0x69, 0x6C, 0x65, 0x72, 0x00] h2
@[expose] def falseElimName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon [0x46, 0x61, 0x6C, 0x73, 0x65, 0x00] h1)
    [0x65, 0x6C, 0x69, 0x6D, 0x00] h2

theorem roNameIsStd3AxiomPure_propext (h : BitVec 64) :
    roNameIsStd3AxiomPure (propextName h) = true := rfl

theorem roNameIsStd3AxiomPure_quot_sound (h1 h2 : BitVec 64) :
    roNameIsStd3AxiomPure (quotSoundName h1 h2) = true := rfl

theorem roNameIsStd3AxiomPure_classical_choice (h1 h2 : BitVec 64) :
    roNameIsStd3AxiomPure (classicalChoiceName h1 h2) = true := rfl

theorem roNameIsStd3AxiomPure_rejects_sorryAx (h : BitVec 64) :
    roNameIsStd3AxiomPure (sorryAxName h) = false := rfl

theorem roNameIsStd3AxiomPure_rejects_ofReduceBool (h1 h2 : BitVec 64) :
    roNameIsStd3AxiomPure (leanOfReduceBoolName h1 h2) = false := rfl

theorem roNameIsStd3AxiomPure_rejects_trustCompiler (h1 h2 : BitVec 64) :
    roNameIsStd3AxiomPure (leanTrustCompilerName h1 h2) = false := rfl

theorem roNameIsStdQuotPure_quot (h : BitVec 64) :
    roNameIsStdQuotPure (quotName h) = true := rfl

theorem roNameIsStdQuotPure_quot_mk (h1 h2 : BitVec 64) :
    roNameIsStdQuotPure (quotMkName h1 h2) = true := rfl

theorem roNameIsStdQuotPure_quot_lift (h1 h2 : BitVec 64) :
    roNameIsStdQuotPure (quotLiftName h1 h2) = true := rfl

theorem roNameIsStdQuotPure_quot_ind (h1 h2 : BitVec 64) :
    roNameIsStdQuotPure (quotIndName h1 h2) = true := rfl

theorem roNameIsStdQuotPure_rejects_badQuot (h : BitVec 64) :
    roNameIsStdQuotPure (badQuotName h) = false := rfl

theorem lk_ro_name_is_std3_axiom_rejects_sorryAx_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec)
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {nmPtr h : BitVec 64}
    (hnm : RoName m_ro nmPtr (sorryAxName h)) (hm : (Eq m_ro ⋆ R) m) :
    Func.wp Γ lk_ro_name_is_std3_axiom.body (nmPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m _ _
    ⟨m_ro, sorryAxName h, R, hnm, hm, ⟨rfl, rfl⟩⟩

theorem lk_ro_name_is_std3_axiom_rejects_ofReduceBool_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec)
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {nmPtr h1 h2 : BitVec 64}
    (hnm : RoName m_ro nmPtr (leanOfReduceBoolName h1 h2)) (hm : (Eq m_ro ⋆ R) m) :
    Func.wp Γ lk_ro_name_is_std3_axiom.body (nmPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m _ _
    ⟨m_ro, leanOfReduceBoolName h1 h2, R, hnm, hm, ⟨rfl, rfl⟩⟩

theorem lk_ro_name_is_std3_axiom_rejects_trustCompiler_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec)
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {nmPtr h1 h2 : BitVec 64}
    (hnm : RoName m_ro nmPtr (leanTrustCompilerName h1 h2)) (hm : (Eq m_ro ⋆ R) m) :
    Func.wp Γ lk_ro_name_is_std3_axiom.body (nmPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m _ _
    ⟨m_ro, leanTrustCompilerName h1 h2, R, hnm, hm, ⟨rfl, rfl⟩⟩

theorem lk_ro_cinfo_is_safe_decl_rejects_badQuot_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hQuotTag : Γ.Has "lk_ro_std_quot_tag" lkRoStdQuotTagSpec)
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {ciPtr h : BitVec 64}
    {lps : List RoNameVal} {ty : RoExprVal} {qk : BitVec 8}
    (hci : RoConstInfo m_ro ciPtr (.quotInfo ⟨badQuotName h, lps, ty⟩))
    (hqk : RoQuotKindAt m_ro ciPtr qk) (hm : (Eq m_ro ⋆ R) m) :
    Func.wp Γ lk_ro_cinfo_is_safe_decl.body (ciPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_cinfo_is_safe_decl_wp Γ hIsPtr hTag hGet hGet8 hStd3 hQuotTag (ciPtr, ()) m _ _
    ⟨m_ro, .quotInfo ⟨badQuotName h, lps, ty⟩, some qk, R, hci,
     fun _ h => by cases h; exact ⟨qk, rfl, hqk⟩, hm, ⟨rfl, rfl⟩⟩

theorem lk_ro_check_expr_std3_rejects_of_not_ok (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hEnqCi : Γ.Has "lk_ro_enqueue_cinfo_names" lkRoEnqueueCinfoNamesSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec)
    {m_ro m : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {env proofPtr scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
      pairsPtr capPairs wlMaxSteps : BitVec 64}
    {stkWs visWs wlWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hpe : RoProofEnvRep m_ro env pe) (hpr : RoExpr m_ro proofPtr proofVal)
    (hdep : roExprNamesDepthOk proofVal) (hsc : scPtr ≠ 0#64)
    (hsL : stkWs.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : visWs.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hwL : wlWs.length = 2 * capPairs.toNat) (hw16 : 16 * capPairs.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap exprSp visBuf visCap visLen
      maxSteps pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆ R) m)
    (hbad : ¬ (exprDataIsGround proofVal.data = true ∧ RoExprClosedStd3 pe proofVal)) :
    Func.wp Γ lk_ro_check_expr_std3.body (env, proofPtr, scPtr, ()) m
      (fun (r, ()) m' => r = 0#32 ∧ ∃ R', (Eq m_ro ⋆ R') m') (fun _ _ _ _ => False) := by
  refine lk_ro_check_expr_std3_wp Γ hIsPtr hTag hGet hGround hEnvFind hStd3 hStdQ hSafeDecl
    hEnqCi hPushCi hScan (env, proofPtr, scPtr, ()) m _ _
    ⟨m_ro, pe, proofVal, exprStk, exprCap, exprSp, visBuf, visCap, visLen, maxSteps,
     pairsPtr, capPairs, wlMaxSteps, stkWs, visWs, wlWs, R,
     hpe, hpr, hdep, hsc, hsL, hs8, hvL, hv8, hwL, hw16, hm, ?_⟩
  intro r _ _ _ _ _ m' _ _ _ hr01 hr1 hm'
  rcases hr01 with rfl | rfl
  · repeat rw [sep_assoc] at hm'
    exact ⟨rfl, _, hm'⟩
  · exact absurd (hr1 rfl) hbad

theorem not_roExprClosedStd3_of_sorryAx {pe : RoProofEnv} {e : RoExprVal} {h : BitVec 64}
    {cv : RoConstVal} {isU : BitVec 8}
    (hreach : RoExprReachesConst pe e (sorryAxName h))
    (hfind : roEnvFindPure pe.base (sorryAxName h) = some (.axInfo cv isU)) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, _, hax, _, _⟩ := hcl.2 (sorryAxName h) hreach
  rw [hfind] at hf; cases Option.some.inj hf
  have h1 := hax cv isU rfl
  rw [roNameIsStd3AxiomPure_rejects_sorryAx] at h1; cases h1

theorem not_roExprClosedStd3_of_custom_axiom {pe : RoProofEnv} {e : RoExprVal} {nm : RoNameVal}
    {cv : RoConstVal} {isU : BitVec 8}
    (hreach : RoExprReachesConst pe e nm)
    (hfind : roEnvFindPure pe.base nm = some (.axInfo cv isU))
    (hnot : roNameIsStd3AxiomPure nm = false ∨ roNameIsStd3AxiomPure cv.name = false) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, hsafe, hax, _, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  rcases hnot with h1 | h2
  · have := hax cv isU rfl; rw [h1] at this; cases this
  · simp [roConstInfoIsSafeDecl, h2] at hsafe

theorem not_roExprClosedStd3_of_badQuot {pe : RoProofEnv} {e : RoExprVal} {h : BitVec 64}
    {cv : RoConstVal}
    (hreach : RoExprReachesConst pe e (badQuotName h))
    (hfind : roEnvFindPure pe.base (badQuotName h) = some (.quotInfo cv)) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, _, _, hqt, _⟩ := hcl.2 (badQuotName h) hreach
  rw [hfind] at hf; cases Option.some.inj hf
  have h1 := hqt cv rfl
  rw [roNameIsStdQuotPure_rejects_badQuot] at h1; cases h1

theorem not_roExprClosedStd3_of_proj_induct_ctor_badAx {pe : RoProofEnv} {d : BitVec 64}
    {innerNm ctorNm badAxNm : RoNameVal} {idx : Nat} {st : RoExprVal}
    {cvI cvC cvA : RoConstVal} {np ni nn cidx npC nfC : Nat} {all ctors : List RoNameVal}
    {isR isU isRf isUC isUA : BitVec 8}
    (hInd : roEnvFindPure pe.base innerNm =
      some (.inductInfo cvI np ni nn all ctors isR isU isRf))
    (hCtMem : ctorNm ∈ ctors)
    (hCtor : roEnvFindPure pe.base ctorNm = some (.ctorInfo cvC innerNm cidx npC nfC isUC))
    (hBadMem : badAxNm ∈ roExprConsts cvC.type)
    (hAx : roEnvFindPure pe.base badAxNm = some (.axInfo cvA isUA))
    (hNotStd3 : roNameIsStd3AxiomPure badAxNm = false) :
    ¬ RoExprClosedStd3 pe (.proj d innerNm idx st) := by
  have hStep1 : RoConstStep pe innerNm ctorNm :=
    ⟨_, hInd, .inl (List.mem_append_right _ hCtMem)⟩
  have hStep2 : RoConstStep pe ctorNm badAxNm :=
    ⟨_, hCtor, .inr ⟨cvC.type, List.mem_cons_self, hBadMem⟩⟩
  have hReach : RoExprReachesConst pe (.proj d innerNm idx st) badAxNm :=
    ⟨innerNm, List.mem_cons_self, .step hStep1 (.step hStep2 (.refl _))⟩
  exact not_roExprClosedStd3_of_custom_axiom hReach hAx (.inl hNotStd3)

theorem not_roExprClosedStd3_of_forged_root_dirty_child {pe : RoProofEnv}
    {dChild : BitVec 64} {e1 : RoExprVal}
    (hdirty : (dChild &&& lkNoFVarMVarLParamMask) ≠ 0#64) :
    ¬ RoExprClosedStd3 pe (.app 0#64 e1 (.sort dChild .zero)) := by
  intro hcl
  exact hdirty hcl.1.2.2

theorem not_roExprClosedStd3_of_unsafe_or_partial_def {pe : RoProofEnv} {e : RoExprVal}
    {nm : RoNameVal} {cv : RoConstVal} {val : RoExprVal} {hints : RoHintsVal}
    {saf : BitVec 8} {all : List RoNameVal}
    (hreach : RoExprReachesConst pe e nm)
    (hfind : roEnvFindPure pe.base nm = some (.defnInfo cv val hints saf all))
    (hnsaf : saf ≠ 1#8) : ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, hsafe, _, _, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  simp [roConstInfoIsSafeDecl, beq_false_of_ne hnsaf] at hsafe

theorem not_roExprClosedStd3_of_opaque {pe : RoProofEnv} {e : RoExprVal} {nm : RoNameVal}
    {cv : RoConstVal}
    (hreach : RoExprReachesConst pe e nm)
    (hfind : roEnvFindPure pe.base nm = some (.opaqueInfo cv)) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, hsafe, _, _, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  simp [roConstInfoIsSafeDecl] at hsafe

theorem not_roExprClosedStd3_of_unforced_thunk {pe : RoProofEnv} {e : RoExprVal} {nm : RoNameVal}
    (hreach : RoExprReachesConst pe e nm)
    (hloc : pe.base.localMap nm = none)
    (himp : pe.base.importedLookup nm = .unforcedThunk) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, _, _, _, _⟩ := hcl.2 nm hreach
  simp [roEnvFindPure, hloc, himp] at hf

theorem exprDataIsGround_false_of_flags {d : BitVec 64}
    (h : exprDataHasFVar d = true ∨ exprDataHasExprMVar d = true ∨
         exprDataHasLevelMVar d = true ∨ exprDataHasLevelParam d = true ∨
         0 < exprDataLooseBVarRange d) :
    exprDataIsGround d = false := by
  cases hg : exprDataIsGround d with
  | false => rfl
  | true =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := (Proofs.exprDataIsGround_iff d).mp hg
    rcases h with h | h | h | h | h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h3] at h; cases h
    · rw [h4] at h; cases h
    · omega

/-! ## 4. Contradictory-Context Mutation Test (`False.elim (fvar x)`) -/

/-- Adversarial proof term `False.elim (fvar x)` with arbitrary `Expr.Data` header `d` (either
honest `hasFVar = true` or corrupted/forged `d = 0#64`). -/
@[expose] def falseElimFVarExpr (d dF dX h1 h2 hX : BitVec 64) : RoExprVal :=
  .app d (.const dF (falseElimName h1 h2) []) (.fvar dX (.str .anon [0x78, 0x00] hX))

/-- Concrete trapping program `progOobLoad` is provably NOT `CallSafe`. -/
theorem not_callSafe_progOobLoad :
    ¬ CallSafe (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 := by
  intro hsafe
  have hdec : decodeMod0 (encodeMod0 progOobLoad) = some progOobLoad := rfl
  have hstuck : runSafeLqb0 (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 32 = .stuck := by
    unfold runSafeLqb0; rw [hdec]; rfl
  exact runSafeLqb0_ne_stuck hsafe 32 hstuck

/-- **Mutation-Test Part 1 (Why Axioms-Only Is Unsound)**:
An axioms-only transitive reachability check ACCEPTS `False.elim (fvar x)` (0 disallowed axioms!)
even on trapping `progOobLoad` where `¬ CallSafe`! -/
theorem axiomsOnly_accepts_falseElim_fvar (d dF dX h1 h2 hX : BitVec 64)
    (pe : RoProofEnv)
    (hFE : roEnvFindPure pe.base (falseElimName h1 h2) =
      some (.defnInfo ⟨falseElimName h1 h2, [], .sort 0#64 .zero⟩ (.sort 0#64 .zero)
        .opaque_ 1#8 [])) :
    ¬ CallSafe (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 ∧
    ∀ nm, RoExprReachesConst pe (falseElimFVarExpr d dF dX h1 h2 hX) nm →
      RoConstSafeStd3 pe nm := by
  refine ⟨not_callSafe_progOobLoad, fun nm hreach => ?_⟩
  rcases hreach with ⟨nm0, hnm0, hr⟩
  simp only [falseElimFVarExpr, roExprConsts, List.append_nil, List.mem_singleton] at hnm0
  subst hnm0
  cases hr with
  | refl =>
    exact ⟨_, hFE, rfl, (fun _ _ h => by cases h), (fun _ h => by cases h),
      fun e he => by
        simp only [roProofEnvDeclExprs, roConstInfoDeclExprs, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact (by decide : (0#64 &&& lkNoFVarMVarLParamMask) = 0#64)⟩
  | step hstep _ =>
    rcases hstep with ⟨ci, hf, hdep⟩
    rw [hFE] at hf; cases Option.some.inj hf
    rcases hdep with hnm | ⟨e, he, hmem⟩
    · simp [roConstInfoDeclNames] at hnm
    · simp only [roProofEnvDeclExprs, roConstInfoDeclExprs, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [roExprConsts] at hmem

/-- **Mutation-Test Part 2a (O(1) Groundness Gate Rejection)**:
With `hasFVar = true`, `False.elim (fvar x)` is immediately rejected by `exprDataIsGround` and
`roRecognizeWpTriggerPure`. -/
theorem falseElim_fvar_rejected_by_ground_gate {d dF dX h1 h2 hX : BitVec 64}
    (hfv : exprDataHasFVar d = true) :
    exprDataIsGround (falseElimFVarExpr d dF dX h1 h2 hX).data = false ∧
    ∀ (d0 d1 d2 d3 dP dI dS dC : BitVec 64) (hnm : RoNameVal) (p i s : Nat)
      (rslOpt evalOpt : Option RoNameVal),
      roRecognizeWpTriggerPure
        (.app d0 (.app d1 (.app d2 (.app d3 (.const dC hnm []) (.lit dP (.natVal p)))
          (.lit dI (.natVal i))) (.lit dS (.natVal s))) (falseElimFVarExpr d dF dX h1 h2 hX))
        rslOpt evalOpt = none := by
  have hng : exprDataIsGround d = false := exprDataIsGround_false_of_flags (.inl hfv)
  refine ⟨hng, fun d0 d1 d2 d3 dP dI dS dC hnm p i s rslOpt evalOpt => ?_⟩
  unfold roRecognizeWpTriggerPure
  cases hg0 : exprDataIsGround d0 <;> simp [RoExprVal.data, falseElimFVarExpr, hng]

/-- **Mutation-Test Part 2b (Structural DFS Defense-in-Depth — Even With Corrupted Cache Bits!)**:
EVEN IF `Expr.Data` is forged to `0#64`, `RoExprClosedStd3` rejects `.fvar` structurally so
`lk_ro_check_expr_std3` provably returns `0#32`! -/
theorem falseElim_fvar_rejected_by_dfs_even_if_cache_corrupted (pe : RoProofEnv)
    (d dF dX h1 h2 hX : BitVec 64) :
    ¬ RoExprClosedStd3 pe (falseElimFVarExpr d dF dX h1 h2 hX) := by
  intro hcl
  exact hcl.1.2.2

theorem lk_ro_check_expr_std3_rejects_falseElim_fvar_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hEnqCi : Γ.Has "lk_ro_enqueue_cinfo_names" lkRoEnqueueCinfoNamesSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec)
    {m_ro m : Mem 64} {pe : RoProofEnv} {d dF dX h1 h2 hX : BitVec 64}
    {env proofPtr scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
      pairsPtr capPairs wlMaxSteps : BitVec 64}
    {stkWs visWs wlWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hpe : RoProofEnvRep m_ro env pe)
    (hpr : RoExpr m_ro proofPtr (falseElimFVarExpr d dF dX h1 h2 hX))
    (hsc : scPtr ≠ 0#64)
    (hsL : stkWs.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : visWs.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hwL : wlWs.length = 2 * capPairs.toNat) (hw16 : 16 * capPairs.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap exprSp visBuf visCap visLen
      maxSteps pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆ R) m) :
    Func.wp Γ lk_ro_check_expr_std3.body (env, proofPtr, scPtr, ()) m
      (fun (r, ()) m' => r = 0#32 ∧ ∃ R', (Eq m_ro ⋆ R') m') (fun _ _ _ _ => False) :=
  lk_ro_check_expr_std3_rejects_of_not_ok Γ hIsPtr hTag hGet hGround hEnvFind hStd3 hStdQ hSafeDecl
    hEnqCi hPushCi hScan hpe hpr
    (fun nm hnm => by
      simp only [falseElimFVarExpr, roExprConsts, List.append_nil, List.mem_singleton] at hnm
      subst hnm; change 2 ≤ 64; omega)
    hsc hsL hs8 hvL hv8 hwL hw16 hm
    (fun ⟨_, hcl⟩ => falseElim_fvar_rejected_by_dfs_even_if_cache_corrupted pe d dF dX h1 h2 hX hcl)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
