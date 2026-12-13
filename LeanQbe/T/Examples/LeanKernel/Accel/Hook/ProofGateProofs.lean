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

Proves `lk_ro_check_expr_std3_wp` (preserving `Eq m_ro` identically and certifying both
`exprDataIsGround proofVal.data = true` and `RoExprClosedStd3 pe proofVal` on return `1#32`),
together with:
1. Explicit `std3` acceptance & hostile rejection theorems (`sorryAx`, `Lean.ofReduceBool`,
   `Lean.trustCompiler`, custom axioms, `unsafeDef`/`partialDef`, `opaqueInfo`, non-ground
   expressions, unforced `ImportedTree.lazy` thunks).
2. Explicit contradictory-context mutation test (`False.elim (fvar x)`):
   - Proves `not_callSafe_progOobLoad` (`¬ CallSafe (encodeMod0 progOobLoad) ...`).
   - Proves `axiomsOnly_accepts_falseElim_fvar` (an axioms-only gate accepts `False.elim (fvar x)`
     even on trapping `progOobLoad`).
   - Proves `falseElim_fvar_rejected_by_ground_gate` (O(1) `exprDataIsGround` rejection) AND
     `falseElim_fvar_rejected_by_dfs_even_if_cache_corrupted` /
     `lk_ro_check_expr_std3_rejects_falseElim_fvar_wp` (structural DFS defense-in-depth rejection
     even when `Expr.Data` cache bits are forged to `0#64`!).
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

/-! ## 1. `pgStackOk` Algebraic Stack & Visited-Set Lemmas -/

private structure pgStackOk (m_ro : Mem 64) (pe : RoProofEnv) (proofVal : RoExprVal)
    (stkWs : List (BitVec 64)) (sp : Nat) (visWs : List (BitVec 64)) (visLen : Nat)
    (stkExprs : List RoExprVal) (visNms : List RoNameVal) : Prop where
  hspLe : sp ≤ stkWs.length
  hvisLe : visLen ≤ visWs.length
  hstkLen : stkExprs.length = sp
  hvisLen : visNms.length = visLen
  hstkRo : ∀ (k : Nat) (p : BitVec 64) (e : RoExprVal),
    k < sp → stkWs[k]? = some p → stkExprs[k]? = some e →
    RoExpr m_ro p e ∧ roExprNamesDepthOk e
  hvisRo : ∀ (k : Nat) (p : BitVec 64) (nm : RoNameVal),
    k < visLen → visWs[k]? = some p → visNms[k]? = some nm → RoName m_ro p nm
  hinv : pgInvPure pe proofVal visNms stkExprs

private theorem pgStackOk_init {m_ro : Mem 64} {pe : RoProofEnv} {proofPtr : BitVec 64}
    {proofVal : RoExprVal} {stkWs visWs : List (BitVec 64)}
    (hpos : 0 < stkWs.length) (hro : RoExpr m_ro proofPtr proofVal)
    (hdep : roExprNamesDepthOk proofVal) :
    pgStackOk m_ro pe proofVal (stkWs.set 0 proofPtr) 1 visWs 0 [proofVal] [] :=
  { hspLe := by simp; omega
    hvisLe := Nat.zero_le _
    hstkLen := rfl
    hvisLen := rfl
    hstkRo := fun k p e hk hp he => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
      rw [List.getElem?_set_self hpos] at hp; cases Option.some.inj hp
      exact ⟨hro, hdep⟩
    hvisRo := fun _ _ _ hk => absurd hk (by simp)
    hinv := pgInvPure_init pe proofVal }

private theorem pgStackOk_finish {m_ro : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {stkWs visWs : List (BitVec 64)} {visLen : Nat}
    {stkExprs : List RoExprVal} {visNms : List RoNameVal}
    (h : pgStackOk m_ro pe proofVal stkWs 0 visWs visLen stkExprs visNms) :
    RoExprClosedStd3 pe proofVal := by
  have hnil : stkExprs = [] := List.eq_nil_of_length_eq_zero h.hstkLen
  exact pgInvPure_finish (hnil ▸ h.hinv)

private theorem pgStackOk_top {m_ro : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {stkWs visWs : List (BitVec 64)} {sp1 visLen : Nat}
    {stkExprs : List RoExprVal} {visNms : List RoNameVal}
    (h : pgStackOk m_ro pe proofVal stkWs (sp1 + 1) visWs visLen stkExprs visNms) :
    ∃ (rest : List RoExprVal) (e : RoExprVal),
      stkExprs = rest ++ [e] ∧ rest.length = sp1 ∧
      RoExpr m_ro (stkWs[sp1]'(by have := h.hspLe; omega)) e ∧
      roExprNamesDepthOk e := by
  have hne : stkExprs ≠ [] := by intro hn; have := h.hstkLen; simp [hn] at this
  let rest := stkExprs.dropLast
  let e := stkExprs.getLast hne
  have hsp : stkExprs = rest ++ [e] := (list_dropLast_append_getLast stkExprs hne).symm
  have hrLen : rest.length = sp1 := by simp [rest, h.hstkLen]
  have heAt : stkExprs[sp1]? = some e := by
    rw [hsp, List.getElem?_append_right (by omega), hrLen, Nat.sub_self]; rfl
  have hpAt : stkWs[sp1]? = some (stkWs[sp1]'(by have := h.hspLe; omega)) :=
    List.getElem?_eq_getElem (by have := h.hspLe; omega)
  obtain ⟨hro, hdep⟩ := h.hstkRo sp1 _ e (by omega) hpAt heAt
  exact ⟨rest, e, hsp, hrLen, hro, hdep⟩

private theorem pgStackOk_pop {m_ro : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {stkWs visWs : List (BitVec 64)} {sp1 visLen : Nat}
    {stkExprs rest : List RoExprVal} {visNms : List RoNameVal} {e : RoExprVal}
    (h : pgStackOk m_ro pe proofVal stkWs (sp1 + 1) visWs visLen stkExprs visNms)
    (hsplit : stkExprs = rest ++ [e]) (hrLen : rest.length = sp1)
    (hok : ∀ S, (∀ nm ∈ visNms, nm ∈ S) → pgAllOkOn S e) :
    pgStackOk m_ro pe proofVal stkWs sp1 visWs visLen rest visNms :=
  { hspLe := by have := h.hspLe; omega
    hvisLe := h.hvisLe
    hstkLen := hrLen
    hvisLen := h.hvisLen
    hstkRo := fun k p x hk hp hx => by
      have hx' : stkExprs[k]? = some x := by
        rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
      exact h.hstkRo k p x (by omega) hp hx'
    hvisRo := h.hvisRo
    hinv := pgInvPure_pop_ok (hsplit ▸ h.hinv) hok }

private theorem pgStackOk_replace_one {m_ro : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {stkWs visWs : List (BitVec 64)} {sp1 visLen : Nat}
    {stkExprs rest : List RoExprVal} {visNms : List RoNameVal}
    {e c1 : RoExprVal} {p1 : BitVec 64}
    (h : pgStackOk m_ro pe proofVal stkWs (sp1 + 1) visWs visLen stkExprs visNms)
    (hsplit : stkExprs = rest ++ [e]) (hrLen : rest.length = sp1)
    (hc1 : RoExpr m_ro p1 c1) (hd1 : roExprNamesDepthOk c1)
    (hstep : ∀ S, pgAllOkOn S c1 → pgAllOkOn S e) :
    pgStackOk m_ro pe proofVal (stkWs.set sp1 p1) (sp1 + 1) visWs visLen (rest ++ [c1]) visNms :=
  { hspLe := by simp; exact h.hspLe
    hvisLe := h.hvisLe
    hstkLen := by simp [hrLen]
    hvisLen := h.hvisLen
    hstkRo := fun k p x hk hp hx => by
      by_cases hkl : k < sp1
      · rw [List.getElem?_set_ne (by omega)] at hp
        rw [List.getElem?_append_left (by omega)] at hx
        have hx' : stkExprs[k]? = some x := by
          rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
        exact h.hstkRo k p x (by omega) hp hx'
      · have hke : k = sp1 := by omega
        subst k
        rw [List.getElem?_set_self (by have := h.hspLe; omega)] at hp; cases Option.some.inj hp
        rw [List.getElem?_append_right (by omega), hrLen, Nat.sub_self] at hx
        cases Option.some.inj hx; exact ⟨hc1, hd1⟩
    hvisRo := h.hvisRo
    hinv := pgInvPure_replace (hsplit ▸ h.hinv) fun S hc => hstep S (hc c1 List.mem_cons_self) }

private theorem pgStackOk_replace_two {m_ro : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {stkWs visWs : List (BitVec 64)} {sp1 visLen : Nat}
    {stkExprs rest : List RoExprVal} {visNms : List RoNameVal}
    {e c1 c2 : RoExprVal} {p1 p2 : BitVec 64}
    (h : pgStackOk m_ro pe proofVal stkWs (sp1 + 1) visWs visLen stkExprs visNms)
    (hcap : sp1 + 2 ≤ stkWs.length)
    (hsplit : stkExprs = rest ++ [e]) (hrLen : rest.length = sp1)
    (hc1 : RoExpr m_ro p1 c1) (hd1 : roExprNamesDepthOk c1)
    (hc2 : RoExpr m_ro p2 c2) (hd2 : roExprNamesDepthOk c2)
    (hstep : ∀ S, pgAllOkOn S c1 → pgAllOkOn S c2 → pgAllOkOn S e) :
    pgStackOk m_ro pe proofVal ((stkWs.set sp1 p1).set (sp1 + 1) p2) (sp1 + 2) visWs visLen
      (rest ++ [c1, c2]) visNms :=
  { hspLe := by simp; omega
    hvisLe := h.hvisLe
    hstkLen := by simp [hrLen]
    hvisLen := h.hvisLen
    hstkRo := fun k p x hk hp hx => by
      by_cases hkl : k < sp1
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hp
        rw [List.getElem?_append_left (by omega)] at hx
        have hx' : stkExprs[k]? = some x := by
          rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
        exact h.hstkRo k p x (by omega) hp hx'
      · by_cases hk1 : k = sp1
        · subst k
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)] at hp
          cases Option.some.inj hp
          rw [List.getElem?_append_right (by omega), hrLen, Nat.sub_self] at hx
          cases Option.some.inj hx; exact ⟨hc1, hd1⟩
        · have hk2 : k = sp1 + 1 := by omega
          subst k
          rw [List.getElem?_set_self (by simp; omega)] at hp; cases Option.some.inj hp
          rw [List.getElem?_append_right (by omega), hrLen,
            show sp1 + 1 - sp1 = 1 by omega] at hx
          cases Option.some.inj hx; exact ⟨hc2, hd2⟩
    hvisRo := h.hvisRo
    hinv := pgInvPure_replace (hsplit ▸ h.hinv) fun S hc =>
      hstep S (hc c1 List.mem_cons_self) (hc c2 (List.mem_cons_of_mem _ List.mem_cons_self)) }

private theorem pgStackOk_replace_three {m_ro : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {stkWs visWs : List (BitVec 64)} {sp1 visLen : Nat}
    {stkExprs rest : List RoExprVal} {visNms : List RoNameVal}
    {e c1 c2 c3 : RoExprVal} {p1 p2 p3 : BitVec 64}
    (h : pgStackOk m_ro pe proofVal stkWs (sp1 + 1) visWs visLen stkExprs visNms)
    (hcap : sp1 + 3 ≤ stkWs.length)
    (hsplit : stkExprs = rest ++ [e]) (hrLen : rest.length = sp1)
    (hc1 : RoExpr m_ro p1 c1) (hd1 : roExprNamesDepthOk c1)
    (hc2 : RoExpr m_ro p2 c2) (hd2 : roExprNamesDepthOk c2)
    (hc3 : RoExpr m_ro p3 c3) (hd3 : roExprNamesDepthOk c3)
    (hstep : ∀ S, pgAllOkOn S c1 → pgAllOkOn S c2 → pgAllOkOn S c3 → pgAllOkOn S e) :
    pgStackOk m_ro pe proofVal (((stkWs.set sp1 p1).set (sp1 + 1) p2).set (sp1 + 2) p3)
      (sp1 + 3) visWs visLen (rest ++ [c1, c2, c3]) visNms :=
  { hspLe := by simp; omega
    hvisLe := h.hvisLe
    hstkLen := by simp [hrLen]
    hvisLen := h.hvisLen
    hstkRo := fun k p x hk hp hx => by
      by_cases hkl : k < sp1
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)] at hp
        rw [List.getElem?_append_left (by omega)] at hx
        have hx' : stkExprs[k]? = some x := by
          rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
        exact h.hstkRo k p x (by omega) hp hx'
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
            rw [List.getElem?_append_right (by omega), hrLen,
              show sp1 + 1 - sp1 = 1 by omega] at hx
            cases Option.some.inj hx; exact ⟨hc2, hd2⟩
          · have hk3 : k = sp1 + 2 := by omega
            subst k
            rw [List.getElem?_set_self (by simp; omega)] at hp; cases Option.some.inj hp
            rw [List.getElem?_append_right (by omega), hrLen,
              show sp1 + 2 - sp1 = 2 by omega] at hx
            cases Option.some.inj hx; exact ⟨hc3, hd3⟩
    hvisRo := h.hvisRo
    hinv := pgInvPure_replace (hsplit ▸ h.hinv) fun S hc =>
      hstep S (hc c1 List.mem_cons_self)
        (hc c2 (List.mem_cons_of_mem _ List.mem_cons_self))
        (hc c3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) }

private theorem pgStackOk_expand_const {m_ro : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {stkWs stkWs' visWs : List (BitVec 64)} {sp1 sp2 visLen : Nat}
    {stkExprs rest : List RoExprVal} {visNms : List RoNameVal}
    {d : BitVec 64} {nm : RoNameVal} {us : List RoLevelVal}
    {nmPtr : BitVec 64} {ci : RoConstInfoVal}
    (h : pgStackOk m_ro pe proofVal stkWs (sp1 + 1) visWs visLen stkExprs visNms)
    (hsplit : stkExprs = rest ++ [.const d nm us]) (hrLen : rest.length = sp1)
    (hvisCap : visLen < visWs.length) (hnmRo : RoName m_ro nmPtr nm)
    (hfind : roEnvFindPure pe.base nm = some ci)
    (hsafe : roConstInfoIsSafeDecl ci = true)
    (hax : ∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true)
    (hdepCi : roConstInfoNamesDepthOk pe nm ci)
    (hstkL : stkWs'.length = stkWs.length)
    (hsp2Eq : sp2 = sp1 + (roProofEnvDeclExprs pe nm ci).length)
    (hsp2Le : sp2 ≤ stkWs.length)
    (hpref : ∀ k, k < sp1 → stkWs'[k]? = stkWs[k]?)
    (hpushed : ∀ (j : Nat) (p : BitVec 64) (ex : RoExprVal),
      stkWs'[sp1 + j]? = some p → (roProofEnvDeclExprs pe nm ci)[j]? = some ex →
      RoExpr m_ro p ex) :
    pgStackOk m_ro pe proofVal stkWs' sp2 (visWs.set visLen nmPtr) (visLen + 1)
      (rest ++ roProofEnvDeclExprs pe nm ci) (visNms ++ [nm]) :=
  { hspLe := by omega
    hvisLe := by simp; omega
    hstkLen := by simp [hrLen, hsp2Eq]
    hvisLen := by simp [h.hvisLen]
    hstkRo := fun k p x hk hp hx => by
      by_cases hkl : k < sp1
      · rw [hpref k hkl] at hp
        rw [List.getElem?_append_left (by omega)] at hx
        have hx' : stkExprs[k]? = some x := by
          rw [hsplit, List.getElem?_append_left (by omega)]; exact hx
        exact h.hstkRo k p x (by omega) hp hx'
      · let j := k - sp1
        have hkj : sp1 + j = k := by omega
        rw [List.getElem?_append_right (by rw [hrLen]; omega), hrLen] at hx
        have hxMem : x ∈ roProofEnvDeclExprs pe nm ci := List.mem_of_getElem? hx
        exact ⟨hpushed j p x (hkj ▸ hp) hx, hdepCi x hxMem⟩
    hvisRo := fun k p y hk hp hy => by
      by_cases hkl : k < visLen
      · rw [List.getElem?_set_ne (by omega)] at hp
        rw [List.getElem?_append_left (by rw [h.hvisLen]; exact hkl)] at hy
        exact h.hvisRo k p y hkl hp hy
      · have hke : k = visLen := by omega
        subst k
        rw [List.getElem?_set_self hvisCap] at hp; cases Option.some.inj hp
        rw [List.getElem?_append_right (by rw [h.hvisLen]; omega), h.hvisLen, Nat.sub_self] at hy
        cases Option.some.inj hy; exact hnmRo
    hinv := pgInvPure_expand_const (hsplit ▸ h.hinv) hfind hsafe hax }

private theorem roExprNamesDepthOk_app {d : BitVec 64} {a b : RoExprVal}
    (h : roExprNamesDepthOk (.app d a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun nm hm => h nm (List.mem_append_left _ hm),
   fun nm hm => h nm (List.mem_append_right _ hm)⟩

private theorem roExprNamesDepthOk_lam {d : BitVec 64} {bi : BitVec 8} {nm : RoNameVal}
    {a b : RoExprVal} (h : roExprNamesDepthOk (.lam d bi nm a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun x hm => h x (List.mem_append_left _ hm),
   fun x hm => h x (List.mem_append_right _ hm)⟩

private theorem roExprNamesDepthOk_forallE {d : BitVec 64} {bi : BitVec 8} {nm : RoNameVal}
    {a b : RoExprVal} (h : roExprNamesDepthOk (.forallE d bi nm a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun x hm => h x (List.mem_append_left _ hm),
   fun x hm => h x (List.mem_append_right _ hm)⟩

private theorem roExprNamesDepthOk_letE {d : BitVec 64} {nd : BitVec 8} {nm : RoNameVal}
    {a b c : RoExprVal} (h : roExprNamesDepthOk (.letE d nd nm a b c)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b ∧ roExprNamesDepthOk c :=
  ⟨fun x hm => h x (List.mem_append_left _ (List.mem_append_left _ hm)),
   fun x hm => h x (List.mem_append_left _ (List.mem_append_right _ hm)),
   fun x hm => h x (List.mem_append_right _ hm)⟩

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

/-- Factored `const`-expansion step for `lk_ro_check_expr_std3_wp`. -/
private theorem pg_const_record_and_push_wp {Γ : Env}
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m1 : Mem 64} {Ffix : Mem 64 → Prop}
    {pe : RoProofEnv} {proofVal : RoExprVal} {ci : RoConstInfoVal}
    {scPtr exprStk exprCap visBuf visCap pairsPtr
      sp1 visLen spC vlC nmPtr ciPtr stepsNext : BitVec 64}
    {sW vW wW : List (BitVec 64)} {stkExprs rest : List RoExprVal} {visNms : List RoNameVal}
    {dC : BitVec 64} {nm : RoNameVal}
    {us : List RoLevelVal} {J : Cont [i64, i64, i64]} {ok1 ok2}
    (hOk1 : pgStackOk m_ro pe proofVal sW (sp1.toNat + 1) vW visLen.toNat stkExprs visNms)
    (hsplit : stkExprs = rest ++ [.const dC nm us]) (hrLen : rest.length = sp1.toNat)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : vW.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ exprCap.toNat)
    (hnmRo : RoName m_ro nmPtr nm) (hciRo : RoConstInfo m_ro ciPtr ci)
    (hfindEq : roEnvFindPure pe.base nm = some ci) (hsafe : roConstInfoIsSafeDecl ci = true)
    (haxOk : ∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true)
    (hdepCi : roConstInfoNamesDepthOk pe nm ci)
    (hthmCi : ∀ cv, ci = .thmInfo cv →
      ∃ val, pe.thmVal nm = some val ∧
        ∀ p, RoConstInfo m_ro p (.thmInfo cv) → RoThmValAt m_ro p val)
    (hm1 : (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
      array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m1)
    (hFail : ∀ sp' vl' sW' vW' m',
      sW'.length = sW.length → vW'.length = vW.length →
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW ⋆ Ffix) m' →
      Q (0#32, ()) m')
    (hCont : ∀ sp2 sW1 vW1 m5,
      sp2.toNat ≤ exprCap.toNat → (visLen + 1#64).toNat ≤ visCap.toNat →
      sW1.length = sW.length → vW1.length = vW.length →
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp2 ⋆ cell64 (scPtr + 40#64) (visLen + 1#64) ⋆
        array64 exprStk sW1 ⋆ array64 visBuf vW1 ⋆ array64 pairsPtr wW ⋆ Ffix) m5 →
      (∃ sE' vN', pgStackOk m_ro pe proofVal sW1 sp2.toNat vW1 (visLen + 1#64).toNat sE' vN') →
      J (sp2, visLen + 1#64, stepsNext, ()) m5) :
    wp Γ Q X
      (.let_ (ts := [Ty.bool])
        { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok1,
          args := (Arg.var visLen, Arg.var visCap, ()) } fun p =>
       .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
       (.let_ (ts := [i64])
         { sig := [i64, i64], code := OpCode.mul i64,
           args := (Arg.var visLen, Arg.imm 8, ()) } fun p0 =>
        .let_ (ts := [i64])
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var visBuf, Arg.var p0.fst, ()) } fun p1 =>
        .store (t := i64) (Arg.var nmPtr) (Arg.var p1.fst)
        (.let_ (ts := [i64])
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var visLen, Arg.imm 1, ()) } fun pvl =>
         .let_ (ts := [i64])
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp =>
         .store (t := i64) (Arg.var sp1) (Arg.var psp.fst)
         (.let_ (ts := [i64])
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var scPtr, Arg.imm 40, ()) } fun pvlp =>
          .store (t := i64) (Arg.var pvl.fst) (Arg.var pvlp.fst)
          (.let_ (ts := [i64])
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp2 =>
           .call "lk_ro_push_cinfo_exprs" (as := [i64, i64, i64, i64]) (bs := [i32])
             (Arg.var ciPtr, Arg.var exprStk, Arg.var exprCap, Arg.var psp2.fst, ()) fun pr =>
           .let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok2,
              args := (Arg.var pr.fst, Arg.imm 0, ()) } fun pz =>
           .jnz (Arg.var pz.fst) (.ret (Arg.imm 0, ()))
           (.let_ (ts := [i64])
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp3 =>
            .load i64 (Arg.var psp3.fst) fun spN =>
              .jump J (Arg.var spN, Arg.var pvl.fst, Arg.var stepsNext, ()))))))) m1 := by
  refine wp_cmp_uge_vv_jnz (fun _ => hFail spC vlC sW vW m1 rfl rfl hm1) (fun hvlLt => ?_)
  change wp Γ Q X
    (.store (t := i64) (Arg.var nmPtr) (Arg.var (visBuf + visLen * (8 : BitVec 64))) _) m1
  have haV : visBuf + visLen * (8 : BitVec 64) = visBuf + BitVec.ofNat 64 (8 * visLen.toNat) := by
    rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_eq visLen (by omega)]
  have ⟨hokV, hm2⟩ := store_array64 (i := visLen.toNat) nmPtr (by omega)
    (by sep_ac hm1 : (array64 visBuf vW ⋆ (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆
      cell64 (scPtr + 40#64) vlC ⋆ array64 exprStk sW ⋆ array64 pairsPtr wW ⋆ Ffix)) m1)
  refine ⟨by dsimp only [Arg.val]; rw [haV]; exact hokV, ?_⟩
  dsimp only [Arg.val]; rw [haV]
  let vW1 := vW.set visLen.toNat nmPtr
  let m2 := storeMem m1 i64 (visBuf + BitVec.ofNat 64 (8 * visLen.toNat)) nmPtr
  have hv1L : vW1.length = vW.length := by simp [vW1]
  have hvlNext : (visLen + 1#64).toNat = visLen.toNat + 1 := by have := visCap.isLt; bv_omega
  have hm2Sp : (cell64 (scPtr + 16#64) spC ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) vlC ⋆
      array64 exprStk sW ⋆ array64 visBuf vW1 ⋆ array64 pairsPtr wW ⋆ Ffix)) m2 := by sep_ac hm2
  change wp Γ Q X (.store (t := i64) (Arg.var sp1) (Arg.var (scPtr + 16#64)) _) m2
  refine wp_store_cell64 hm2Sp fun m3 hm3 => ?_
  dsimp only [Arg.val] at hm3
  have hm3Vl : (cell64 (scPtr + 40#64) vlC ⋆ (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp1 ⋆
      array64 exprStk sW ⋆ array64 visBuf vW1 ⋆ array64 pairsPtr wW ⋆ Ffix)) m3 := by sep_ac hm3
  change wp Γ Q X (.store (t := i64) (Arg.var (visLen + 1#64)) (Arg.var (scPtr + 40#64)) _) m3
  refine wp_store_cell64 hm3Vl fun m4 hm4 => ?_
  dsimp only [Arg.val] at hm4
  change wp Γ Q X (.call "lk_ro_push_cinfo_exprs" (as := [i64, i64, i64, i64]) (bs := [i32])
    (Arg.var ciPtr, Arg.var exprStk, Arg.var exprCap, Arg.var (scPtr + 16#64), ()) _) m4
  apply wp_call_of_spec; apply hPushCi
  dsimp only [lkRoPushCinfoExprsSpec, vals, Arg.val]
  refine ⟨m_ro, ci, pe.thmVal nm, sW, sp1,
    (cell64 (scPtr + 40#64) (visLen + 1#64) ⋆ array64 visBuf vW1 ⋆ array64 pairsPtr wW ⋆ Ffix),
    hciRo, fun cv hciEq => by
      obtain ⟨val, hopt, hall⟩ := hthmCi cv hciEq
      exact ⟨val, hopt, hall ciPtr (hciEq ▸ hciRo)⟩,
    hsL, hs8, hsp1Le, by sep_ac hm4, ?_⟩
  intro rP sW1 sp2 m5 hs1L hrP01 hrPOk hm5
  rcases hrP01 with rfl | rfl
  · refine wp_cmp_eq_jnz (fun _ =>
      hFail sp2 (visLen + 1#64) sW1 vW1 m5 hs1L hv1L (by sep_ac hm5)) (fun h => absurd rfl h)
  · obtain ⟨hsp2Eq, hsp2Le, hprefP, hpushedP⟩ := hrPOk rfl
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    have hm5Sp : (cell64 (scPtr + 16#64) sp2 ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) (visLen + 1#64) ⋆
        array64 exprStk sW1 ⋆ array64 visBuf vW1 ⋆ array64 pairsPtr wW ⋆ Ffix)) m5 := by sep_ac hm5
    change wp Γ Q X (.load i64 (Arg.var (scPtr + 16#64)) _) m5
    refine wp_load_cell64 hm5Sp ?_
    exact hCont sp2 sW1 vW1 m5 hsp2Le (by omega) hs1L hv1L (by sep_ac hm5)
      ⟨rest ++ roProofEnvDeclExprs pe nm ci, visNms ++ [nm],
       hvlNext ▸ pgStackOk_expand_const hOk1 hsplit hrLen (by omega)
        hnmRo hfindEq hsafe haxOk hdepCi hs1L hsp2Eq (by omega) hprefP hpushedP⟩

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

/-- Factored non-leaf / non-const (`app`, `lam`, `forallE`, `letE`, `mdata`, `proj`) step for
`lk_ro_check_expr_std3_wp`, using direct `wp_cmp_eq_jnz` with zero `sym` overhead. -/
private theorem pg_step_nonconst_wp {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m' : Mem 64} {F : Mem 64 → Prop}
    {pe : RoProofEnv} {proofVal eVal : RoExprVal}
    {exprStk exprCap sp1 visLen stepsNext ePtr : BitVec 64}
    {sW vW : List (BitVec 64)} {sE rest : List RoExprVal} {vN : List RoNameVal}
    {J : Cont [i64, i64, i64]}
    {ok5 ok5c ok6 ok6c ok7 ok7c ok8 ok8c ok10 ok10c ok11 ok11c}
    (hOk1 : pgStackOk m_ro pe proofVal sW (sp1.toNat + 1) vW visLen.toNat sE vN)
    (hsplit : sE = rest ++ [eVal]) (hrLen : rest.length = sp1.toNat)
    (heRo : RoExpr m_ro ePtr eVal) (heDep : roExprNamesDepthOk eVal)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ exprCap.toNat)
    (hNotLeaf : pgExprTag eVal ≠ 0#32 ∧ pgExprTag eVal ≠ 1#32 ∧ pgExprTag eVal ≠ 2#32 ∧
      pgExprTag eVal ≠ 3#32 ∧ pgExprTag eVal ≠ 4#32 ∧ pgExprTag eVal ≠ 9#32)
    (hm' : (Eq m_ro ⋆ array64 exprStk sW ⋆ F) m')
    (hFail : Q (0#32, ()) m')
    (hJump : ∀ (spN : BitVec 64) (sW' : List (BitVec 64)) (mN : Mem 64),
      spN.toNat ≤ exprCap.toNat → sW'.length = sW.length →
      (Eq m_ro ⋆ array64 exprStk sW' ⋆ F) mN →
      (∃ sE', pgStackOk m_ro pe proofVal sW' spN.toNat vW visLen.toNat sE' vN) →
      J (spN, visLen, stepsNext, ()) mN) :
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
          .jnz (Arg.var pc.fst) (.ret (Arg.imm 0, ()))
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
                 .jump J (Arg.var spN.fst, Arg.var visLen, Arg.var stepsNext, ())))))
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
            .jnz (Arg.var pc.fst) (.ret (Arg.imm 0, ()))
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
                  .jump J (Arg.var spN.fst, Arg.var visLen, Arg.var stepsNext, ())))))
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
             .jnz (Arg.var pc.fst) (.ret (Arg.imm 0, ()))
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
                   .jump J (Arg.var spN.fst, Arg.var visLen, Arg.var stepsNext, ())))))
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
              .jnz (Arg.var pc.fst) (.ret (Arg.imm 0, ()))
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
                      .jump J (Arg.var spN.fst, Arg.var visLen, Arg.var stepsNext, ()))))))
           (.let_ (ts := [Ty.bool])
             { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok10,
               args := (Arg.var tag, Arg.imm 10, ()) } fun p10 =>
            .jnz (Arg.var p10.fst)
              (.let_ (ts := [Ty.bool])
                { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok10c,
                  args := (Arg.var sp1, Arg.var exprCap, ()) } fun pc =>
               .jnz (Arg.var pc.fst) (.ret (Arg.imm 0, ()))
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
                   .jump J (Arg.var spN.fst, Arg.var visLen, Arg.var stepsNext, ()))))
            (.let_ (ts := [Ty.bool])
              { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok11,
                args := (Arg.var tag, Arg.imm 11, ()) } fun p11 =>
             .jnz (Arg.var p11.fst)
               (.let_ (ts := [Ty.bool])
                 { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok11c,
                   args := (Arg.var sp1, Arg.var exprCap, ()) } fun pc =>
                .jnz (Arg.var pc.fst) (.ret (Arg.imm 0, ()))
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
                    .jump J (Arg.var spN.fst, Arg.var visLen, Arg.var stepsNext, ()))))
             (.ret (Arg.imm 0, ())))))))) m' := by
  cases eVal with
  | bvar _ _ => exact absurd rfl hNotLeaf.1
  | fvar _ _ => exact absurd rfl hNotLeaf.2.1
  | mvar _ _ => exact absurd rfl hNotLeaf.2.2.1
  | sort _ _ => exact absurd rfl hNotLeaf.2.2.2.1
  | const _ _ _ => exact absurd rfl hNotLeaf.2.2.2.2.1
  | lit _ _ => exact absurd rfl hNotLeaf.2.2.2.2.2
  | app dA fn arg =>
    rcases heRo with ⟨p0, p1, _, hc0, hc1, hfn, harg⟩
    obtain ⟨hd0, hd1⟩ := roExprNamesDepthOk_app heDep
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail) (fun hcap2 => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have hsp1A : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (by simpa using hc0) (by omega) (by omega) hm' fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc1)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    rw [hsp1A] at hm2
    exact hJump (sp1 + 2#64) _ m2 (by omega) (by simp) hm2
      ⟨_, hsp1A2 ▸ pgStackOk_replace_two hOk1 (by omega) hsplit hrLen hfn hd0 harg hd1
        fun S hf ha =>
        ⟨⟨hf.1, ha.1⟩, fun x hx => (List.mem_append.mp hx).elim (hf.2 x) (ha.2 x)⟩⟩
  | lam dL bi bnm ty bd =>
    rcases heRo with ⟨_, p1, p2, _, _, hc1, hc2, _, _, hty, hbd⟩
    obtain ⟨hd1, hd2⟩ := roExprNamesDepthOk_lam heDep
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail) (fun hcap2 => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have hsp1A : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hm' fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc2)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    rw [hsp1A] at hm2
    exact hJump (sp1 + 2#64) _ m2 (by omega) (by simp) hm2
      ⟨_, hsp1A2 ▸ pgStackOk_replace_two hOk1 (by omega) hsplit hrLen hty hd1 hbd hd2 fun S ht hb =>
        ⟨⟨ht.1, hb.1⟩, fun x hx => (List.mem_append.mp hx).elim (ht.2 x) (hb.2 x)⟩⟩
  | forallE dF bi bnm ty bd =>
    rcases heRo with ⟨_, p1, p2, _, _, hc1, hc2, _, _, hty, hbd⟩
    obtain ⟨hd1, hd2⟩ := roExprNamesDepthOk_forallE heDep
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail) (fun hcap2 => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have hsp1A : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hm' fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc2)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    rw [hsp1A] at hm2
    exact hJump (sp1 + 2#64) _ m2 (by omega) (by simp) hm2
      ⟨_, hsp1A2 ▸ pgStackOk_replace_two hOk1 (by omega) hsplit hrLen hty hd1 hbd hd2 fun S ht hb =>
        ⟨⟨ht.1, hb.1⟩, fun x hx => (List.mem_append.mp hx).elim (ht.2 x) (hb.2 x)⟩⟩
  | letE dE nd bnm ty val bd =>
    rcases heRo with ⟨_, p1, p2, p3, _, _, hc1, hc2, hc3, _, _, hty, hval, hbd⟩
    obtain ⟨hd1, hd2, hd3⟩ := roExprNamesDepthOk_letE heDep
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))))
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail) (fun hcap3 => ?_)
    have h3n : (3 : BitVec 64).toNat = 3 := rfl
    have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    have hsp1A3 : (sp1 + 3#64).toNat = sp1.toNat + 3 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hm' fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc2)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    refine pg_store_stk_off (off := 2#64) hGet (roCell64_off hc3)
      (by simp; omega) (by simp; omega) hm2 fun m3 hm3 => ?_
    rw [hsp1A1, hsp1A2] at hm3
    exact hJump (sp1 + 3#64) _ m3 (by omega) (by simp) hm3
      ⟨_, hsp1A3 ▸ pgStackOk_replace_three hOk1 (by omega) hsplit hrLen hty hd1 hval hd2 hbd hd3
        fun S ht hv hb =>
        ⟨⟨ht.1, hv.1, hb.1⟩, fun x hx => by
          rcases List.mem_append.mp hx with h12 | h3
          · exact (List.mem_append.mp h12).elim (ht.2 x) (hv.2 x)
          · exact hb.2 x h3⟩⟩
  | mdata dM inner =>
    rcases heRo with ⟨p1, _, _, _, hc1, hinner⟩
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
            wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))))
    refine wp_cmp_uge_vv_jnz (fun _ => hFail) (fun hlt => ?_)
    have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hm' fun m1 hm1 => ?_
    exact hJump (sp1 + 1#64) _ m1 (by omega) (by simp) hm1
      ⟨_, hsp1A1 ▸ pgStackOk_replace_one hOk1 hsplit hrLen hinner heDep fun _ hi => hi⟩
  | proj dP tnm idx st =>
    rcases heRo with ⟨_, _, p2, _, _, _, hc2, _, _, hst⟩
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
            wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))))))
    refine wp_cmp_uge_vv_jnz (fun _ => hFail) (fun hlt => ?_)
    have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc2) (by omega) (by omega) hm' fun m1 hm1 => ?_
    exact hJump (sp1 + 1#64) _ m1 (by omega) (by simp) hm1
      ⟨_, hsp1A1 ▸ pgStackOk_replace_one hOk1 hsplit hrLen hst heDep fun _ hs => hs⟩

/-- Factored `const` step (`tag == 4`) for `lk_ro_check_expr_std3_wp`. -/
private theorem pg_step_const_wp {Γ : Env}
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hVisCont : Γ.Has "lk_ro_vis_contains" lkRoVisContainsSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m' : Mem 64} {Ffix : Mem 64 → Prop}
    {pe : RoProofEnv} {proofVal : RoExprVal}
    {env scPtr exprStk exprCap visBuf visCap pairsPtr capPairs
      sp1 visLen spC vlC stepsNext ePtr dC : BitVec 64}
    {nm : RoNameVal} {us : List RoLevelVal}
    {sW vW wW : List (BitVec 64)} {sE rest : List RoExprVal} {vN : List RoNameVal}
    {J : Cont [i64, i64, i64]}
    {okVis okCi okSafe okAx okStd3 okUge okPush}
    (hpe : RoProofEnvRep m_ro env pe)
    (hOk1 : pgStackOk m_ro pe proofVal sW (sp1.toNat + 1) vW visLen.toNat sE vN)
    (hsplit : sE = rest ++ [.const dC nm us]) (hrLen : rest.length = sp1.toNat)
    (heRo : RoExpr m_ro ePtr (.const dC nm us)) (heDep : roExprNamesDepthOk (.const dC nm us))
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : vW.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hwL : wW.length = 2 * capPairs.toNat) (hcap64 : 64 ≤ capPairs.toNat)
    (hsp1Le : sp1.toNat ≤ exprCap.toNat) (hvlLe : visLen.toNat ≤ visCap.toNat)
    (hm' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
      array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m')
    (hFail : ∀ sp' vl' sW' vW' wW' m1,
      sW'.length = sW.length → vW'.length = vW.length → wW'.length = wW.length →
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW' ⋆ Ffix) m1 →
      Q (0#32, ()) m1)
    (hContVisited : (∀ S, (∀ x ∈ vN, x ∈ S) → pgAllOkOn S (.const dC nm us)) →
      J (sp1, visLen, stepsNext, ()) m')
    (hContExpand : ∀ sp2 sW1 vW1 wW1 m5,
      sp2.toNat ≤ exprCap.toNat → (visLen + 1#64).toNat ≤ visCap.toNat →
      sW1.length = sW.length → vW1.length = vW.length → wW1.length = wW.length →
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp2 ⋆ cell64 (scPtr + 40#64) (visLen + 1#64) ⋆
        array64 exprStk sW1 ⋆ array64 visBuf vW1 ⋆ array64 pairsPtr wW1 ⋆ Ffix) m5 →
      (∃ sE' vN', pgStackOk m_ro pe proofVal sW1 sp2.toNat vW1 (visLen + 1#64).toNat sE' vN') →
      J (sp2, visLen + 1#64, stepsNext, ()) m5) :
    wp Γ Q X
      (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var ePtr, Arg.imm 0, ()) fun pNm =>
       .call "lk_ro_vis_contains" (as := [i64, i64, i64]) (bs := [i32])
         (Arg.var visBuf, Arg.var visLen, Arg.var pNm.fst, ()) fun pVis =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool okVis,
          args := (Arg.var pVis.fst, Arg.imm 0, ()) } fun qVis =>
       .jnz (Arg.var qVis.fst)
         (.jump J (Arg.var sp1, Arg.var visLen, Arg.var stepsNext, ()))
         (.call "lk_ro_env_find" (as := [i64, i64, i64, i64]) (bs := [i64])
           (Arg.var env, Arg.var pNm.fst, Arg.var pairsPtr, Arg.imm 64, ()) fun pCi =>
          .let_ (ts := [Ty.bool])
           { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool okCi,
             args := (Arg.var pCi.fst, Arg.imm 0, ()) } fun qCi =>
          .jnz (Arg.var qCi.fst) (.ret (Arg.imm 0, ()))
          (.call "lk_ro_cinfo_is_safe_decl" (as := [i64]) (bs := [i32])
            (Arg.var pCi.fst, ()) fun pSafe =>
           .let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okSafe,
              args := (Arg.var pSafe.fst, Arg.imm 0, ()) } fun qSafe =>
           .jnz (Arg.var qSafe.fst) (.ret (Arg.imm 0, ()))
           (.group
             (fun (_Js : Tup Cont [[]]) =>
               Blocks.cons (ts := [])
                 (fun (_ : Tup Val []) =>
                   .let_ (ts := [Ty.bool])
                    { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool okUge,
                      args := (Arg.var visLen, Arg.var visCap, ()) } fun p =>
                   .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var visLen, Arg.imm 8, ()) } fun p0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var visBuf, Arg.var p0.fst, ()) } fun p1 =>
                    .store (t := i64) (Arg.var pNm.fst) (Arg.var p1.fst)
                    (.let_ (ts := [i64])
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var visLen, Arg.imm 1, ()) } fun pvl =>
                     .let_ (ts := [i64])
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp =>
                     .store (t := i64) (Arg.var sp1) (Arg.var psp.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var scPtr, Arg.imm 40, ()) } fun pvlp =>
                      .store (t := i64) (Arg.var pvl.fst) (Arg.var pvlp.fst)
                      (.let_ (ts := [i64])
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp2 =>
                       .call "lk_ro_push_cinfo_exprs" (as := [i64, i64, i64, i64]) (bs := [i32])
                         (Arg.var pCi.fst, Arg.var exprStk, Arg.var exprCap, Arg.var psp2.fst, ())
                         fun pr =>
                       .let_ (ts := [Ty.bool])
                        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okPush,
                          args := (Arg.var pr.fst, Arg.imm 0, ()) } fun pz =>
                       .jnz (Arg.var pz.fst) (.ret (Arg.imm 0, ()))
                       (.let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp3 =>
                        .load i64 (Arg.var psp3.fst) fun spN =>
                          .jump J (Arg.var spN, Arg.var pvl.fst, Arg.var stepsNext, ())))))))
                 Blocks.nil)
             (fun Js =>
               .call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var pCi.fst, ()) fun pTag =>
               .let_ (ts := [Ty.bool])
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okAx,
                  args := (Arg.var pTag.fst, Arg.imm 0, ()) } fun qAx =>
               .jnz (Arg.var qAx.fst)
                 (.call "lk_ro_name_is_std3_axiom" (as := [i64]) (bs := [i32])
                   (Arg.var pNm.fst, ()) fun pStd =>
                  .let_ (ts := [Ty.bool])
                   { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okStd3,
                     args := (Arg.var pStd.fst, Arg.imm 0, ()) } fun qStd =>
                  .jnz (Arg.var qStd.fst) (.ret (Arg.imm 0, ())) (.jump Js.fst PUnit.unit))
                 (.jump Js.fst PUnit.unit)))))) m' := by
  rcases heRo with ⟨nmPtr, _, _, hcNm, _, hnmRo, _⟩
  have hnmDepth : nm.depth ≤ 64 := heDep nm List.mem_cons_self
  have hm'Ro : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
      array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by sep_ac hm'
  refine wp_call_ro_ctor_get hGet (by simpa using hcNm) hm'Ro ?_
  apply wp_call_of_spec; apply hVisCont
  dsimp only [lkRoVisContainsSpec, vals, Arg.val]
  refine ⟨m_ro, vW, vN, nm,
    (cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
      array64 exprStk sW ⋆ array64 pairsPtr wW ⋆ Ffix),
    by omega, by omega, hOk1.hvisLen, hOk1.hvisRo, hnmRo, by sep_ac hm', ?_⟩
  intro rVis hrVis hrVis01
  rcases hrVis01 with rfl | rfl
  · refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
    have hsplitW : array64 pairsPtr wW =
        (array64 pairsPtr (wW.take 64) ⋆
          array64 (pairsPtr + BitVec.ofNat 64 (8 * 64)) (wW.drop 64)) :=
      array64_split_at (by omega)
    have hmW : (Eq m_ro ⋆ array64 pairsPtr (wW.take 64) ⋆
        (array64 (pairsPtr + BitVec.ofNat 64 (8 * 64)) (wW.drop 64) ⋆
          cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
          array64 exprStk sW ⋆ array64 visBuf vW ⋆ Ffix)) m' := by
      rw [hsplitW] at hm'; sep_ac hm'
    apply wp_call_of_spec; apply hEnvFind
    dsimp only [lkRoEnvFindSpec, vals, Arg.val]
    refine ⟨m_ro, pe.base, nm, wW.take 64,
      (array64 (pairsPtr + BitVec.ofNat 64 (8 * 64)) (wW.drop 64) ⋆
        cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ Ffix),
      hpe.1, hnmRo, hnmDepth,
      by rw [List.length_take_of_le (by omega)]; rfl,
      by rw [List.length_take_of_le (by omega)]; decide, hmW, ?_⟩
    intro ciPtr pathWs1 m1 hp1L hciFind hm1
    let wW1 := pathWs1 ++ wW.drop 64
    have hw1L : wW1.length = wW.length := by simp [wW1, hp1L]; omega
    have hm1' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆
        cell64 (scPtr + 40#64) vlC ⋆ array64 exprStk sW ⋆
        array64 visBuf vW ⋆ array64 pairsPtr wW1 ⋆ Ffix) m1 := by
      rw [array64_append, hp1L, List.length_take_of_le (by omega)]; sep_ac hm1
    have hFail1 : Q (0#32, ()) m1 := hFail spC vlC sW vW wW1 m1 rfl rfl hw1L hm1'
    refine wp_cmp_eq_jnz (fun _ => hFail1) (fun hci0 => ?_)
    obtain ⟨ci, hfindEq, hciRo⟩ := hciFind hci0
    obtain ⟨hdepCi, hthmCi⟩ := hpe.2 nm ci hfindEq
    have hm1Ro : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW1 ⋆ Ffix)) m1 := by sep_ac hm1'
    apply wp_call_of_spec; apply hSafeDecl
    dsimp only [lkRoCinfoIsSafeDeclSpec, vals, Arg.val]
    refine ⟨m_ro, ci, _, hciRo, hm1Ro, ?_⟩
    cases hsafe : roConstInfoIsSafeDecl ci with
    | false => exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
    | true =>
      obtain ⟨hdrCi, _, _, _, hciNe, hciEv, _, _, _, _, hcCiH, _, _, _, htagCi⟩ :=
        roConstInfo_tag_cval hciRo
      refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_join_group
        (fun () mJ => mJ = m1 ∧ ∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true)
        (fun _ () mJ ⟨hmJ, haxOk⟩ => ?_) (fun _ hJ => ?_)
      · subst hmJ
        exact pg_const_record_and_push_wp hPushCi hOk1 hsplit hrLen hsL hs8 hvL hv8 hsp1Le
          hnmRo hciRo hfindEq hsafe haxOk hdepCi (fun cv h => by cases h; exact hthmCi) hm1'
          (fun sp' vl' sW' vW' m2 h1 h2 hm2 => hFail sp' vl' sW' vW' wW1 m2 h1 h2 hw1L hm2)
          (fun sp2 sW1 vW1 m5 h1 h2 h3 h4 hm5 hOkN =>
            hContExpand sp2 sW1 vW1 wW1 m5 h1 h2 h3 h4 hw1L hm5 hOkN)
      · refine wp_call_ro_obj_tag_ptr (a := Arg.var ciPtr) hTag hciNe hciEv hcCiH hm1Ro ?_
        cases ci with
        | axInfo cv isU =>
          rw [htagCi.1]
          refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
          refine wp_call_ro_name_is_std3_axiom hStd3 hnmRo hm1Ro ?_
          cases haxNm : roNameIsStd3AxiomPure nm with
          | false => exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
          | true =>
            exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ => hJ () m1 ⟨rfl, fun _ _ _ => haxNm⟩)
        | defnInfo _ _ _ _ _ | thmInfo _ | opaqueInfo _ | quotInfo _
        | inductInfo _ _ _ _ _ _ _ _ _ | ctorInfo _ _ _ _ _ _ | recInfo _ _ _ _ _ _ _ _ _ =>
          rw [htagCi.1]
          exact wp_cmp_eq_jnz (fun h => by cases h)
            (fun _ => hJ () m1 ⟨rfl, fun _ _ h => by cases h⟩)
  · refine wp_cmp_ne_jnz (fun _ => ?_) (fun h => by cases h)
    exact hContVisited fun S hsub =>
      ⟨trivial, fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact hsub _ (hrVis rfl)⟩

/-! ## 2. `lk_ro_check_expr_std3_wp` (Transitive `<= std3` Closure Proof) -/

public section

theorem lk_ro_check_expr_std3_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hVisCont : Γ.Has "lk_ro_vis_contains" lkRoVisContainsSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec) :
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
  let Ffix : Mem 64 → Prop :=
    cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
    cell64 (scPtr + 24#64) visBuf ⋆ cell64 (scPtr + 32#64) visCap ⋆
    cell64 (scPtr + 48#64) maxSteps ⋆ cell64 (scPtr + 56#64) pairsPtr ⋆
    cell64 (scPtr + 64#64) capPairs ⋆ cell64 (scPtr + 72#64) wlMaxSteps ⋆ R
  have hFpack : ∀ sp' vl' sW vW wW m',
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' →
      (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps
        pairsPtr capPairs wlMaxSteps sW vW wW ⋆ R) m' := by
    intro sp' vl' sW vW wW m' hx
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
    have h64 : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by bv_omega
    have h72 : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by bv_omega
    rw [h64, h72]; dsimp only [Ffix] at hx; sep_ac hx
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
        have hvisCapPos : 0 < visCap.toNat := by bv_omega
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
                    dsimp only [Ffix]; sep_ac hm3
                  let Inv : Tup Val [i64, i64, i64] → Mem 64 → Prop :=
                    fun (sp, visLen, steps, ()) m' =>
                      sp.toNat ≤ exprCap.toNat ∧ visLen.toNat ≤ visCap.toNat ∧
                      steps.toNat ≤ maxSteps.toNat ∧
                      ∃ (spC vlC : BitVec 64) (sW vW wW : List (BitVec 64)),
                        sW.length = stkWs0.length ∧ vW.length = visWs0.length ∧
                        wW.length = wlWs0.length ∧
                        (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
                          array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' ∧
                        ∃ sE vN, pgStackOk m_ro pe proofVal sW sp.toNat vW visLen.toNat sE vN
                  refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => maxSteps.toNat - steps.toNat)
                    (fun J hJ => ?_) (fun J (sp, visLen, steps, ()) m' hInv ih => ?_)
                  · exact hJ (1#64, 0#64, 0#64, ()) m3
                      ⟨by simp; omega, Nat.zero_le _, Nat.zero_le _, 1#64, 0#64,
                       stkWs0.set 0 proofPtr, visWs0, wlWs0, by simp, rfl, rfl, hm3',
                       [proofVal], [], pgStackOk_init (by omega) hproofRo hproofDep⟩
                  rcases hInv with
                    ⟨hspLe, hvlLe, hstLe, spC, vlC, sW, vW, wW, hsL, hvL, hwL, hm', sE, vN, hOk⟩
                  clear hm hmU hm1 hpk1 hpk1L pk1 m1 hm2 m2 hm3 hm3' m3
                  have hFailM : Q (0#32, ()) m' :=
                    hRet0 spC vlC sW vW wW m' hsL hvL hwL (hFpack spC vlC sW vW wW m' hm')
                  by_cases hsp0 : sp.toNat = 0
                  · have hgtSp : (0#64 : BitVec 64).ult sp = false := by
                      unfold BitVec.ult; simp [hsp0]
                    have hClosed : RoExprClosedStd3 pe proofVal := pgStackOk_finish (hsp0 ▸ hOk)
                    have hmS1 : (cell64 (scPtr + 16#64) spC ⋆ (Eq m_ro ⋆
                        cell64 (scPtr + 40#64) vlC ⋆ array64 exprStk sW ⋆ array64 visBuf vW ⋆
                        array64 pairsPtr wW ⋆ Ffix)) m' := by
                      sep_ac hm'
                    sym =>
                      fsteps
                      tactic =>
                        rename_i hmB
                        exact hQ 1#32 0#64 visLen sW vW wW _ hsL hvL hwL (Or.inr rfl)
                          (fun _ => ⟨hgnd, hClosed⟩) (hFpack 0#64 visLen sW vW wW _ (by sep_ac hmB))
                  have hspPos : 0 < sp.toNat := by omega
                  have hgtSp : (0#64 : BitVec 64).ult sp = true := by
                    unfold BitVec.ult; simpa using hspPos
                  by_cases hstGe : maxSteps.toNat ≤ steps.toNat
                  · have hultSt : steps.ult maxSteps = false := by unfold BitVec.ult; simp [hstGe]
                    sym => fsteps; tactic => exact hFailM
                  have hstLt : steps.toNat < maxSteps.toNat := by omega
                  have hultSt : steps.ult maxSteps = true := by unfold BitVec.ult; simp; omega
                  have hstNext : (steps + 1#64).toNat = steps.toNat + 1 := by
                    have := maxSteps.isLt; bv_omega
                  let sp1 := sp - 1#64
                  have hsp1Nat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
                  have hOk1 :
                      pgStackOk m_ro pe proofVal sW (sp1.toNat + 1) vW visLen.toNat sE vN := by
                    rwa [show sp1.toNat + 1 = sp.toNat by omega]
                  obtain ⟨rest, eVal, hsplit, hrLen, heRo, heDep⟩ := pgStackOk_top hOk1
                  obtain ⟨_, _, hdrE, heNe, heEv, heTag, _, hcEH, _⟩ := pgExpr_hdr_props heRo
                  have hm'Ro : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
                      array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
                    sep_ac hm'
                  have hm'Stk : (array64 exprStk sW ⋆ (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆
                      cell64 (scPtr + 40#64) vlC ⋆ array64 visBuf vW ⋆
                      array64 pairsPtr wW ⋆ Ffix)) m' := by
                    sep_ac hm'
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ProofGateCoreProofs.wp_load_array64 (idx := sp1) (by omega) (by omega)
                        hm'Stk ?_
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_ro_is_ptr hIsPtr
                      simp only [Arg.val, bne_iff_ne.mpr heNe, heEv, beq_self_eq_true,
                        Bool.and_self, ↓reduceIte]
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_ro_obj_tag_ptr hTag heNe heEv hcEH hm'Ro ?_; rw [heTag]
                    ftactic =>
                      have hLeafStep : ∀ (hok : ∀ S, (∀ nm ∈ vN, nm ∈ S) → pgAllOkOn S eVal),
                          J (sp1, visLen, steps + 1#64, ()) m' := fun hok =>
                        ih (sp1, visLen, steps + 1#64, ()) m' (by dsimp only; omega)
                          ⟨by omega, hvlLe, by omega, spC, vlC, sW, vW, wW, hsL, hvL, hwL, hm',
                           rest, vN, pgStackOk_pop hOk1 hsplit hrLen hok⟩
                      by_cases h0 : pgExprTag eVal = 0#32
                      · rw [h0]
                        refine wp_cmp_eq_jnz
                          (fun _ => hLeafStep fun _ _ => ?_) (fun h => absurd rfl h)
                        cases eVal <;> simp [pgExprTag] at h0; exact ⟨trivial, fun _ h => nomatch h⟩
                      refine wp_cmp_eq_jnz (fun h => absurd h h0) (fun _ => ?_)
                      by_cases h3 : pgExprTag eVal = 3#32
                      · rw [h3]
                        refine wp_cmp_eq_jnz
                          (fun _ => hLeafStep fun _ _ => ?_) (fun h => absurd rfl h)
                        cases eVal <;> simp [pgExprTag] at h3; exact ⟨trivial, fun _ h => nomatch h⟩
                      refine wp_cmp_eq_jnz (fun h => absurd h h3) (fun _ => ?_)
                      by_cases h9 : pgExprTag eVal = 9#32
                      · rw [h9]
                        refine wp_cmp_eq_jnz
                          (fun _ => hLeafStep fun _ _ => ?_) (fun h => absurd rfl h)
                        cases eVal <;> simp [pgExprTag] at h9; exact ⟨trivial, fun _ h => nomatch h⟩
                      refine wp_cmp_eq_jnz (fun h => absurd h h9) (fun _ => ?_)
                      by_cases h1 : pgExprTag eVal = 1#32
                      · rw [h1]; exact wp_cmp_eq_jnz (fun _ => hFailM) (fun h => absurd rfl h)
                      refine wp_cmp_eq_jnz (fun h => absurd h h1) (fun _ => ?_)
                      by_cases h2 : pgExprTag eVal = 2#32
                      · rw [h2]; exact wp_cmp_eq_jnz (fun _ => hFailM) (fun h => absurd rfl h)
                      refine wp_cmp_eq_jnz (fun h => absurd h h2) (fun _ => ?_)
                      by_cases h4 : pgExprTag eVal = 4#32
                      · rw [h4]
                        refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
                        cases eVal with
                        | const dC nm us =>
                          exact pg_step_const_wp hTag hGet hEnvFind hStd3 hSafeDecl hVisCont hPushCi
                            hpe hOk1 hsplit hrLen heRo heDep (by omega) hstk8 (by omega) hvis8
                            (by omega) hcap64 (by dsimp only [sp1] at hsp1Nat; bv_omega) hvlLe hm'
                            (fun sp' vl' sW' vW' wW' m1 h1 h2 h3 hm1 =>
                              hRet0 sp' vl' sW' vW' wW' m1
                                (h1.trans hsL) (h2.trans hvL) (h3.trans hwL)
                                (hFpack sp' vl' sW' vW' wW' m1 hm1))
                            hLeafStep
                            (fun sp2 sW1 vW1 wW1 m5 h1 h2 h3 h4 h5 hm5 hOkN =>
                              ih (sp2, visLen + 1#64, steps + 1#64, ()) m5 (by dsimp only; omega)
                                ⟨h1, h2, by omega, sp2, visLen + 1#64, sW1, vW1, wW1,
                                 h3.trans hsL, h4.trans hvL, h5.trans hwL, hm5, hOkN⟩)
                        | _ => simp [pgExprTag] at h4
                      refine wp_cmp_eq_jnz (fun h => absurd h h4) (fun _ => ?_)
                      exact pg_step_nonconst_wp
                        (F := cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
                          array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)
                        hGet hOk1 hsplit hrLen heRo heDep (by omega) hstk8
                        (by dsimp only [sp1] at hsp1Nat; bv_omega)
                        ⟨h0, h1, h2, h3, h4, h9⟩
                        (by sep_ac hm') hFailM fun spN sW' mN hspN hsW' hmN ⟨sE', hOkN⟩ =>
                        ih (spN, visLen, steps + 1#64, ()) mN (by dsimp only; omega)
                          ⟨hspN, hvlLe, by omega, spC, vlC, sW', vW, wW,
                           hsW'.trans hsL, hvL, hwL, by sep_ac hmN, sE', vN, hOkN⟩

/-! ## 3. Explicit `std3` & Hostile Rejection Theorems (Pure + `Func.wp`) -/

@[expose] def propextName (h : BitVec 64) : RoNameVal := .str .anon std3PropextBytes h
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

theorem lk_ro_check_expr_std3_rejects_of_not_ok (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hVisCont : Γ.Has "lk_ro_vis_contains" lkRoVisContainsSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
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
  refine lk_ro_check_expr_std3_wp Γ hIsPtr hTag hGet hGround hEnvFind hStd3 hSafeDecl
    hVisCont hPushCi (env, proofPtr, scPtr, ()) m _ _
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
  obtain ⟨ci, hf, _, hax, _⟩ := hcl.2 (sorryAxName h) hreach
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
  obtain ⟨ci, hf, hsafe, hax, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  rcases hnot with h1 | h2
  · have := hax cv isU rfl; rw [h1] at this; cases this
  · simp [roConstInfoIsSafeDecl, h2] at hsafe

theorem not_roExprClosedStd3_of_unsafe_or_partial_def {pe : RoProofEnv} {e : RoExprVal}
    {nm : RoNameVal} {cv : RoConstVal} {val : RoExprVal} {hints : RoHintsVal}
    {saf : BitVec 8} {all : List RoNameVal}
    (hreach : RoExprReachesConst pe e nm)
    (hfind : roEnvFindPure pe.base nm = some (.defnInfo cv val hints saf all))
    (hnsaf : saf ≠ 1#8) : ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, hsafe, _, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  simp [roConstInfoIsSafeDecl, beq_false_of_ne hnsaf] at hsafe

theorem not_roExprClosedStd3_of_opaque {pe : RoProofEnv} {e : RoExprVal} {nm : RoNameVal}
    {cv : RoConstVal}
    (hreach : RoExprReachesConst pe e nm)
    (hfind : roEnvFindPure pe.base nm = some (.opaqueInfo cv)) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, hsafe, _, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  simp [roConstInfoIsSafeDecl] at hsafe

theorem not_roExprClosedStd3_of_unforced_thunk {pe : RoProofEnv} {e : RoExprVal} {nm : RoNameVal}
    (hreach : RoExprReachesConst pe e nm)
    (hloc : pe.base.localMap nm = none)
    (himp : pe.base.importedLookup nm = .unforcedThunk) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, _, _, _⟩ := hcl.2 nm hreach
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
    exact ⟨_, hFE, rfl, (fun _ _ h => by cases h),
      fun e he => by
        simp only [roProofEnvDeclExprs, roConstInfoDeclExprs, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> trivial⟩
  | step hstep _ =>
    rcases hstep with ⟨ci, hf, e, he, hmem⟩
    rw [hFE] at hf; cases Option.some.inj hf
    simp only [roProofEnvDeclExprs, roConstInfoDeclExprs, List.mem_cons,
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
  exact hcl.1.2

theorem lk_ro_check_expr_std3_rejects_falseElim_fvar_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hVisCont : Γ.Has "lk_ro_vis_contains" lkRoVisContainsSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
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
  lk_ro_check_expr_std3_rejects_of_not_ok Γ hIsPtr hTag hGet hGround hEnvFind hStd3 hSafeDecl
    hVisCont hPushCi hpe hpr
    (fun nm hnm => by
      simp only [falseElimFVarExpr, roExprConsts, List.append_nil, List.mem_singleton] at hnm
      subst hnm; change 2 ≤ 64; omega)
    hsc hsL hs8 hvL hv8 hwL hw16 hm
    (fun ⟨_, hcl⟩ => falseElim_fvar_rejected_by_dfs_even_if_cache_corrupted pe d dF dX h1 h2 hX hcl)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
