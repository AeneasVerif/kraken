/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Proofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.RpnProofKit`: Parametric RPN Polynomial & Ideal-Checker WP Kit

Consolidates duplicated pure state-transition lemmas and WP proofs across
`GrindCheckers.CommRing` Profile A (`BitVec 64`) and Profile B (`[Lean.Grind.CommRing α]`):

1. `Expr.renameCalls` / `wp_renameCalls` / `func_wp_of_renameCalls`: structural call-symbol
   renaming equivalence on PHOAS `Expr` / `Blocks` (`<= std3`), transporting WP proofs between
   identical C0 functions emitted by `mkCommRingRpnProg` (`bv64ToIntSym`).
2. `CrpRpnKit`: ring-family and workspace-tail abstraction unifying `Bv64WorkMem`/`IntWorkMem`,
   `Bv64StateWf`/`IntStateWf`, `Bv64IdealSound`/`IntIdealSound`, and `Bv64Extends`/`IntExtends`.
3. Shared pure state lemmas (`reset_sp0`, `setup_sub2`, `extends_set2`, `extends_sub2`,
   `pow_update_pair`, `load_hyp_post`, `cert_eq_finish`) and shared WP theorems
   (`pow_step_wp`, `eval_rpn_wp`, `load_hyps_wp`, `eval_diff_wp`, `check_cert_eq_wp`,
   `crp_check_kit_wp`), plus Profile A's `bv64RpnKit` instance.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext LeanQbe.T.Examples.GrindCheckers.Common

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. Call-Symbol Renaming on PHOAS `Expr` / `Blocks` & `wp` Transport -/

@[expose] public section

mutual
/-- Rename direct call symbols and jump-table target symbols inside a PHOAS `Expr`. -/
def exprRenameCalls (ren : Sym → Sym) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} : Expr V L rs → Expr V L rs
  | .let_ op k => .let_ op fun r => exprRenameCalls ren (k r)
  | .roAddr sym k => .roAddr sym fun p => exprRenameCalls ren (k p)
  | .fnAddr sym k => .fnAddr (ren sym) fun p => exprRenameCalls ren (k p)
  | .load t a k => .load t a fun v => exprRenameCalls ren (k v)
  | .store v a k => .store v a (exprRenameCalls ren k)
  | .call f args k hint => .call (ren f) args (fun r => exprRenameCalls ren (k r)) hint
  | .callTable tbl idx args k =>
      .callTable { tbl with targets := tbl.targets.map ren } idx args
        fun r => exprRenameCalls ren (k r)
  | .callInd fn args k => .callInd fn args fun r => exprRenameCalls ren (k r)
  | .stackalloc size align body k =>
      .stackalloc size align (fun p done => exprRenameCalls ren (body p done))
        fun r => exprRenameCalls ren (k r)
  | .jnz c t e => .jnz c (exprRenameCalls ren t) (exprRenameCalls ren e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
      .group (fun Js => blocksRenameCalls ren (bodies Js)) (fun Js => exprRenameCalls ren (k Js))

/-- Rename call symbols across a join-point `Blocks` tuple. -/
def blocksRenameCalls (ren : Sym → Sym) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} : {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => exprRenameCalls ren (b xs)) (blocksRenameCalls ren bs)
end

end

public section

mutual
/-- `wp` under `Γ` on `exprRenameCalls ren e` is equivalent to `wp` under `fun f => Γ (ren f)`. -/
theorem wp_renameCalls (ren : Sym → Sym) (Γ : Env) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    (e : Expr Val Cont rs) → (m : Mem 64) →
    wp Γ Q X (exprRenameCalls ren e) m ↔ wp (fun f => Γ (ren f)) Q X e m
  | .let_ op k, m => by
      dsimp only [exprRenameCalls, wp]
      have h : (fun r => wp Γ Q X (exprRenameCalls ren (k r)) m) =
          (fun r => wp (fun f => Γ (ren f)) Q X (k r) m) :=
        funext fun r => propext (wp_renameCalls ren Γ Q X (k r) m)
      rw [h]
  | .roAddr _ _, _ | .fnAddr _ _, _ | .callInd _ _ _, _ => Iff.rfl
  | .load _ _ k, m =>
      exists_congr fun v => and_congr_right fun _ => wp_renameCalls ren Γ Q X (k v) m
  | .store v a k, m =>
      and_congr_right fun _ => wp_renameCalls ren Γ Q X k (storeMem m _ a.val v.val)
  | .call _ _ k _, _ =>
      exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
        and_congr_left fun _ => forall_congr' fun r => forall_congr' fun m' =>
          imp_congr_right fun _ => wp_renameCalls ren Γ Q X (k r) m'
  | .callTable tbl idx args k, m => by
      dsimp only [exprRenameCalls, wp]
      rw [List.getElem?_map]
      have hk : ∀ r m', wp Γ Q X (exprRenameCalls ren (k r)) m' ↔
          wp (fun f => Γ (ren f)) Q X (k r) m' :=
        fun r m' => wp_renameCalls ren Γ Q X (k r) m'
      cases h : tbl.targets[idx.val.toNat]? with
      | none => simp
      | some f =>
        simp only [Option.map_some, Option.some.injEq, exists_eq_left', hk]
  | .stackalloc size align body k, m => by
      dsimp only [exprRenameCalls, wp]
      have hk : ∀ res m', wp Γ Q X (exprRenameCalls ren (k res)) m' ↔
          wp (fun f => Γ (ren f)) Q X (k res) m' :=
        fun res m' => wp_renameCalls ren Γ Q X (k res) m'
      have hb : ∀ p (done : Cont _),
          wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
            (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
            (exprRenameCalls ren (body p done)) =
          wp (fun f => Γ (ren f))
            (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
            (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out) (body p done) :=
        fun p done => funext fun m_all => propext (wp_renameCalls ren Γ _ _ (body p done) m_all)
      simp only [hk, hb]
  | .jnz c t e, m => by
      dsimp only [exprRenameCalls, wp]
      exact and_congr
        (imp_congr_right fun _ => wp_renameCalls ren Γ Q X t m)
        (imp_congr_right fun _ => wp_renameCalls ren Γ Q X e m)
  | .jump _ _, _ => Iff.rfl
  | .ret _, _ => Iff.rfl
  | .exit _ _, _ => Iff.rfl
  | .hlt, _ => Iff.rfl
  | .group bodies k, m => by
      dsimp only [exprRenameCalls, wp]
      exact forall_congr' fun Js =>
        imp_congr (closed_renameCalls ren Γ Q X (bodies Js) Js)
          (wp_renameCalls ren Γ Q X (k Js) m)

/-- `Closed` equivalence under `blocksRenameCalls`. -/
theorem closed_renameCalls (ren : Sym → Sym) (Γ : Env) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X (blocksRenameCalls ren bs) Js ↔ Closed (fun f => Γ (ren f)) Q X bs Js
  | [], .nil, () => Iff.rfl
  | _ :: _, .cons b bs, Js => by
      dsimp only [blocksRenameCalls, Closed]
      exact and_congr
        (forall_congr' fun xs => forall_congr' fun m =>
          imp_congr (wp_renameCalls ren Γ Q X (b xs) m) Iff.rfl)
        (closed_renameCalls ren Γ Q X bs Js.2)
end

/-- Transport a `Func.wp` proof across call-renamed PHOAS function bodies. -/
theorem func_wp_of_renameCalls {as rs : List Ty} (ren : Sym → Sym) (Γ : Env)
    (f g : Func as rs) (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (heq : exprRenameCalls ren (f Val Cont xs) = g Val Cont xs)
    (hwp : Func.wp (fun s => Γ (ren s)) f xs m Q X) :
    Func.wp Γ g xs m Q X := by
  unfold Func.wp at hwp ⊢
  rw [← heq]
  exact (wp_renameCalls ren Γ Q X (f Val Cont xs) m).mpr hwp

/-- O(1) symbol map renaming Profile A callees to Profile B callees on shared RPN functions. -/
@[expose] public def bv64ToIntSym : Sym → Sym
  | "crp_bv64_mul_slices" => "crp_int_mul_slices"
  | "crp_bv64_eval_step" => "crp_int_eval_step"
  | "crp_bv64_eval_rpn" => "crp_int_eval_rpn"
  | "crp_bv64_op_addsub" => "crp_int_op_addsub"
  | "crp_bv64_op_neg" => "crp_int_op_neg"
  | "crp_bv64_op_pow" => "crp_int_op_pow"
  | "crp_bv64_check_words" => "crp_int_check_words"
  | s => s

end

/-! ## 2. `CrpRpnKit`: Ring-Polymorphic Workspace & Contract Kit -/

@[expose] public section

/-- Shared header-slot bounds for `sp`, `n_hyps`, `n_steps`, and stack/hyp/step `(base, len)`
handles inside `[0, term_top)`. -/
public def CrpHdrStacksWf (hdr : List (BitVec 64)) : Prop :=
  let ttop := (hdr.getD 1 0#64).toNat
  let sp := (hdr.getD 2 0#64).toNat
  let nh := (hdr.getD 3 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  sp ≤ 64 ∧ nh ≤ 256 ∧ ns ≤ 512 ∧
  (∀ s < sp, (hdr.getD (64 + s) 0#64).toNat + (hdr.getD (128 + s) 0#64).toNat ≤ ttop ∧
    (hdr.getD (192 + s) 0#64 = 0#64 ∨ hdr.getD (192 + s) 0#64 = 1#64)) ∧
  (∀ h < nh, (hdr.getD (256 + h) 0#64).toNat + (hdr.getD (512 + h) 0#64).toNat ≤ ttop) ∧
  (∀ t < ns, (hdr.getD (768 + t) 0#64).toNat + (hdr.getD (1280 + t) 0#64).toNat ≤ ttop)

/-- Abstract workspace, invariant, and polynomial-denotation kit shared by Profile A (`u = 0`,
`BitVec 64`) and Profile B (`u = 1`, all `[Lean.Grind.CommRing α]`). -/
public structure CrpRpnKit.{u} where
  Idx : Type u
  RingOf : Idx → Type
  instRing : ∀ i, CommRing (RingOf i)
  St : Type
  WorkMem : BitVec 64 → Nat → List (BitVec 64) → St → Mem 64 → Prop
  WorkTail : BitVec 64 → Nat → St → Mem 64 → Prop
  MemWf : Nat → St → Prop
  StateWf : Nat → List (BitVec 64) → St → Prop
  Extends : List (BitVec 64) → St → List (BitVec 64) → St → Prop
  sliceDen : ∀ (i : Idx), Context (RingOf i) → St → Nat → Nat → RingOf i
  workMem_iff : ∀ (work : BitVec 64) (unit : Nat) (hdr : List (BitVec 64)) (st : St)
    (m : Mem 64),
    WorkMem work unit hdr st m ↔
      hdr.length = 2048 ∧ MemWf unit st ∧ (array64 work hdr ⋆ WorkTail work unit st) m
  stateWf_stacks : ∀ {unit : Nat} {hdr : List (BitVec 64)} {st : St},
    StateWf unit hdr st → CrpHdrStacksWf hdr
  stateWf_of_hdr_core : ∀ {unit : Nat} {hdr hdr' : List (BitVec 64)} {st : St},
    StateWf unit hdr st →
    hdr'.getD 0 0#64 = hdr.getD 0 0#64 →
    hdr'.getD 1 0#64 = hdr.getD 1 0#64 →
    hdr'.getD 7 0#64 = hdr.getD 7 0#64 →
    CrpHdrStacksWf hdr' →
    StateWf unit hdr' st
  extends_refl : ∀ (hdr : List (BitVec 64)) (st : St), Extends hdr st hdr st
  extends_trans : ∀ {h1 : List (BitVec 64)} {s1 : St} {h2 : List (BitVec 64)} {s2 : St}
    {h3 : List (BitVec 64)} {s3 : St},
    Extends h1 s1 h2 s2 → Extends h2 s2 h3 s3 → Extends h1 s1 h3 s3
  extends_hdr_eq : ∀ {h0 : List (BitVec 64)} {s0 : St} {h1 h2 : List (BitVec 64)} {s1 : St},
    Extends h0 s0 h1 s1 →
    (∀ u, u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 7 ∨ 256 ≤ u → h2.getD u 0#64 = h1.getD u 0#64) →
    Extends h0 s0 h2 s1
  extends_step_grow : ∀ {h0 h1 : List (BitVec 64)} {st : St},
    h1.getD 0 0#64 = h0.getD 0 0#64 → h1.getD 1 0#64 = h0.getD 1 0#64 →
    h1.getD 3 0#64 = h0.getD 3 0#64 → h1.getD 7 0#64 = h0.getD 7 0#64 →
    (h0.getD 4 0#64).toNat ≤ (h1.getD 4 0#64).toNat →
    (∀ h < (h0.getD 3 0#64).toNat,
      h1.getD (256 + h) 0#64 = h0.getD (256 + h) 0#64 ∧
      h1.getD (512 + h) 0#64 = h0.getD (512 + h) 0#64) →
    (∀ t < (h0.getD 4 0#64).toNat,
      h1.getD (768 + t) 0#64 = h0.getD (768 + t) 0#64 ∧
      h1.getD (1280 + t) 0#64 = h0.getD (1280 + t) 0#64) →
    Extends h0 st h1 st
  extends_ttop_nh : ∀ {h0 : List (BitVec 64)} {s0 : St} {h1 : List (BitVec 64)} {s1 : St},
    Extends h0 s0 h1 s1 →
    (h0.getD 1 0#64).toNat ≤ (h1.getD 1 0#64).toNat ∧
    h1.getD 3 0#64 = h0.getD 3 0#64 ∧
    (∀ h < (h0.getD 3 0#64).toNat,
      h1.getD (256 + h) 0#64 = h0.getD (256 + h) 0#64 ∧
      h1.getD (512 + h) 0#64 = h0.getD (512 + h) 0#64)
  sliceDen_zero : ∀ (i : Idx) (ctx : Context (RingOf i)) (st : St) (base : Nat),
    let _ : CommRing (RingOf i) := instRing i
    sliceDen i ctx st base 0 = 0
  extends_sliceDen : ∀ {unit : Nat} {hdr : List (BitVec 64)} {st : St}
    {hdr' : List (BitVec 64)} {st' : St} {base len : Nat},
    StateWf unit hdr st → MemWf unit st → MemWf unit st' →
    Extends hdr st hdr' st' → StateWf unit hdr' st' →
    base + len ≤ (hdr.getD 1 0#64).toNat →
    ∀ (i : Idx) (ctx : Context (RingOf i)),
      sliceDen i ctx st' base len = sliceDen i ctx st base len

attribute [instance] CrpRpnKit.instRing

namespace CrpRpnKit

/-- Denotation of RPN stack entry `s` under `K`. -/
def stkDen (K : CrpRpnKit) (i : K.Idx) (ctx : Context (K.RingOf i))
    (hdr : List (BitVec 64)) (st : K.St) (s : Nat) : K.RingOf i :=
  K.sliceDen i ctx st (hdr.getD (64 + s) 0#64).toNat (hdr.getD (128 + s) 0#64).toNat

/-- Denotation of loaded hypothesis `h` under `K`. -/
def hypDen (K : CrpRpnKit) (i : K.Idx) (ctx : Context (K.RingOf i))
    (hdr : List (BitVec 64)) (st : K.St) (h : Nat) : K.RingOf i :=
  K.sliceDen i ctx st (hdr.getD (256 + h) 0#64).toNat (hdr.getD (512 + h) 0#64).toNat

/-- Denotation of certificate step `t` under `K`. -/
def stepDen (K : CrpRpnKit) (i : K.Idx) (ctx : Context (K.RingOf i))
    (hdr : List (BitVec 64)) (st : K.St) (t : Nat) : K.RingOf i :=
  K.sliceDen i ctx st (hdr.getD (768 + t) 0#64).toNat (hdr.getD (1280 + t) 0#64).toNat

/-- Ideal soundness predicate over all `i : K.Idx`. -/
public def IdealSound (K : CrpRpnKit) (hdr : List (BitVec 64)) (st : K.St) : Prop :=
  ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
    (∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0) →
    (∀ s < (hdr.getD 2 0#64).toNat, hdr.getD (192 + s) 0#64 = 1#64 → K.stkDen i ctx hdr st s = 0) ∧
    (∀ t < (hdr.getD 4 0#64).toNat, K.stepDen i ctx hdr st t = 0)

/-- Top-down list of stack denotations `sp - 1 .. 0` matching `rpnLoopK`. -/
public def stkList (K : CrpRpnKit) (i : K.Idx) (ctx : Context (K.RingOf i))
    (hdr : List (BitVec 64)) (st : K.St) : Nat → List (K.RingOf i)
  | 0 => []
  | s + 1 => K.stkDen i ctx hdr st s :: K.stkList i ctx hdr st s

/-- Kit-level contract for `mul_slices`. -/
public def mulSlicesSpec (K : CrpRpnKit) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, abase, alen, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ R) mem ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat ∧
      bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ R) mem' →
        (r ≠ 0#64 →
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          K.Extends hdr st hdr' st' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' (hdr.getD 2 0#64).toNat ∧
          (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            K.sliceDen i ctx st' (hdr'.getD 5 0#64).toNat (hdr'.getD 6 0#64).toNat =
              K.sliceDen i ctx st abase.toNat alen.toNat *
                K.sliceDen i ctx st bbase.toNat blen.toNat)) →
        Q (r, ()) mem'

/-- Kit-level contract for `pow_step`. -/
public def powStepSpec (K : CrpRpnKit) : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, e, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ R) mem ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      0 < e.toNat ∧
      (hdr.getD 10 0#64).toNat + (hdr.getD 11 0#64).toNat ≤ (hdr.getD 1 0#64).toNat ∧
      (hdr.getD 12 0#64).toNat + (hdr.getD 13 0#64).toNat ≤ (hdr.getD 1 0#64).toNat ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ R) mem' →
        (r ≠ 0#64 →
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          K.Extends hdr st hdr' st' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' (hdr.getD 2 0#64).toNat ∧
          (hdr'.getD 10 0#64).toNat + (hdr'.getD 11 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (hdr'.getD 12 0#64).toNat + (hdr'.getD 13 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            K.sliceDen i ctx st' (hdr'.getD 10 0#64).toNat (hdr'.getD 11 0#64).toNat *
              (K.sliceDen i ctx st' (hdr'.getD 12 0#64).toNat (hdr'.getD 13 0#64).toNat) ^
                (e.toNat / 2) =
            K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat *
              (K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat) ^
                e.toNat)) →
        Q (r, ()) mem'

/-- Kit-level contract for `op_addsub`. -/
public def opAddSubSpec (K : CrpRpnKit) : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, neg_b, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ R) mem ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ R) mem' →
        (r ≠ 0#64 →
          2 ≤ (hdr.getD 2 0#64).toNat ∧
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          K.Extends hdr st hdr' st' ∧
          (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          CrpStkPres hdr hdr' ((hdr.getD 2 0#64).toNat - 2) ∧
          (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            K.stkDen i ctx hdr' st' ((hdr.getD 2 0#64).toNat - 2) =
              if neg_b ≠ 0#64 then
                K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) -
                  K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1)
              else
                K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 2) +
                  K.stkDen i ctx hdr st ((hdr.getD 2 0#64).toNat - 1))) →
        Q (r, ()) mem'

/-- Kit-level contract for `eval_step`. -/
public def evalStepSpec (K : CrpRpnKit) : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, w, allow_cert, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ R) mem ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ R) mem' →
        (r ≠ 0#64 →
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          K.Extends hdr st hdr' st' ∧
          (allow_cert = 0#64 →
            hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
            ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
              K.stkList i ctx hdr' st' (hdr'.getD 2 0#64).toNat =
                rpnStepK ctx w.toNat (K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat))) →
        Q (r, ()) mem'

/-- Kit-level contract for `eval_rpn`. -/
public def evalRpnSpec (K : CrpRpnKit) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (cs : List (BitVec 64)) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ array64 code cs ⋆ R) mem ∧
      len.toNat ≤ cs.length ∧ cs.length < 2 ^ 59 ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ array64 code cs ⋆ R) mem' →
        (r ≠ 0#64 →
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          K.Extends hdr st hdr' st' ∧
          (allow_cert = 0#64 →
            hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
            ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
              K.stkList i ctx hdr' st' (hdr'.getD 2 0#64).toNat =
                rpnLoopK ctx len.toNat (wordStream cs)
                  (K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat))) →
        Q (r, ()) mem'

/-- Kit-level contract for `load_hyps`. -/
public def loadHypsSpec (K : CrpRpnKit) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (ps : List (BitVec 64)) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ array64 prob ps ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ ps.length < 2 ^ 58 ∧ 2 ≤ ps.length ∧
      m.toNat ≤ 256 ∧
      hdr.getD 2 0#64 = 0#64 ∧ hdr.getD 3 0#64 = 0#64 ∧ hdr.getD 4 0#64 = 0#64 ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      ∀ (pos : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ array64 prob ps ⋆ R) mem' →
        (pos ≠ 0#64 →
          pos.toNat ≤ ps.length ∧
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          hdr'.getD 2 0#64 = 0#64 ∧
          hdr'.getD 3 0#64 = m ∧
          skipExprsK m.toNat (probBody (wordStream ps)) = wordStream (ps.drop pos.toNat) ∧
          (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            denoteHypsK ctx m.toNat (wordStream ps) →
            ∀ h < m.toNat, K.hypDen i ctx hdr' st' h = 0)) →
        Q (pos, ()) mem'

/-- Kit-level contract for `eval_diff`. -/
public def evalDiffSpec (K : CrpRpnKit) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (ps : List (BitVec 64)) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ array64 prob ps ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ ps.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 0#64 ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ array64 prob ps ⋆ R) mem' →
        (r ≠ 0#64 →
          K.StateWf unit.toNat hdr' st' ∧
          K.IdealSound hdr' st' ∧
          K.Extends hdr st hdr' st' ∧
          hdr'.getD 2 0#64 = 1#64 ∧
          (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            K.stkDen i ctx hdr' st' 0 =
              denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) -
                denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))))) →
        Q (r, ()) mem'

/-- Kit-level contract for `check_cert_eq`. -/
public def checkCertEqSpec (K : CrpRpnKit) : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr : List (BitVec 64)) (st : K.St) (cs : List (BitVec 64)) (R : Mem 64 → Prop),
      (K.WorkMem work unit.toNat hdr st ⋆ array64 cert cs ⋆ R) mem ∧
      cs.length = cwords.toNat ∧ cs.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 1#64 ∧
      K.StateWf unit.toNat hdr st ∧
      K.IdealSound hdr st ∧
      ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
        (K.WorkMem work unit.toNat hdr' st' ⋆ array64 cert cs ⋆ R) mem' →
        (r = 1#64 →
          ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            (∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0) →
            K.stkDen i ctx hdr st 0 = 0) →
        Q (r, ()) mem'

end CrpRpnKit

end

namespace CrpRpnKit

/-! ## 3. Shared Pure Workspace & State-Transition Lemmas -/

private theorem kit_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m :=
  sep_cast h (by ac_rfl)

public theorem splitHdr (K : CrpRpnKit) {work : BitVec 64} {unit : Nat}
    {hdr : List (BitVec 64)} {st : K.St} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (K.WorkMem work unit hdr st ⋆ R) m) :
    hdr.length = 2048 ∧ K.MemWf unit st ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ Rrest) m ∧
      ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rrest) m' →
        (K.WorkMem work unit hdr' st ⋆ R) m' := by
  rcases sep_iff.mp hm with ⟨m1, m2, hd, hu, hwm, hR⟩
  obtain ⟨hhL, hmwf, hsep⟩ := (K.workMem_iff work unit hdr st m1).mp hwm
  refine ⟨hhL, hmwf, K.WorkTail work unit st ⋆ R,
    kit_sep_assoc_r (sep_iff.mpr ⟨m1, m2, hd, hu, hsep, hR⟩),
    fun hdr' m' hh' hm' => ?_⟩
  rcases sep_iff.mp (kit_sep_assoc_l hm') with ⟨m1', m2', hd', hu', h1', hR'⟩
  exact sep_iff.mpr ⟨m1', m2', hd', hu',
    (K.workMem_iff work unit hdr' st m1').mpr ⟨hh', hmwf, h1'⟩, hR'⟩

private theorem kit_list_len_set {α : Type} {l : List α} {i n : Nat} {v : α}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem kit_set_len {α : Type} {l : List α} {i k : Nat} {v : α}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

private theorem kit_hdr_lt {h : List (BitVec 64)} (hl : h.length = 2048) {i : Nat}
    (hi : i < 2048) : i < h.length :=
  hl ▸ hi

private theorem kit_ne_add_lo {a b s : Nat} (h : a < b) : b + s ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right b s))

private theorem kit_sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_take_drop_inv2 {W P1 P2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ P2 ⋆ (P1 ⋆ R)) m) : (W ⋆ (P1 ⋆ P2) ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_take_drop_l {W P1 P2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P1 ⋆ P2) ⋆ R) m) : (W ⋆ P2 ⋆ (P1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

public theorem extends_hypDen (K : CrpRpnKit) {unit : Nat}
    {hdr : List (BitVec 64)} {st : K.St} {hdr' : List (BitVec 64)} {st' : K.St}
    (hwf : K.StateWf unit hdr st) (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st')
    (hext : K.Extends hdr st hdr' st') (hwf' : K.StateWf unit hdr' st')
    {h : Nat} (hh : h < (hdr.getD 3 0#64).toNat)
    (i : K.Idx) (ctx : Context (K.RingOf i)) :
    K.hypDen i ctx hdr' st' h = K.hypDen i ctx hdr st h := by
  have hstk := K.stateWf_stacks hwf
  obtain ⟨_, _, hhy⟩ := K.extends_ttop_nh hext
  obtain ⟨ha, hb⟩ := hhy h hh
  unfold hypDen
  rw [ha, hb]
  exact K.extends_sliceDen hwf hm0 hm1 hext hwf' (hstk.2.2.2.2.1 h hh) i ctx

private theorem reset_sp0 (K : CrpRpnKit) {unit : Nat} {hdr : List (BitVec 64)} {st : K.St}
    (hhL : hdr.length = 2048) (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st) :
    let hdr' := hdr.set 2 0#64
    K.StateWf unit hdr' st ∧ K.IdealSound hdr' st ∧
    hdr'.getD 2 0#64 = 0#64 ∧ hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ h < (hdr.getD 3 0#64).toNat, ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.hypDen i ctx hdr' st h = K.hypDen i ctx hdr st h) := by
  intro hdr'
  have hg2 : hdr'.getD 2 0#64 = 0#64 := bv64_getD_set_self _ _ _ (by omega)
  have hgOth : ∀ u, u ≠ 2 → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    bv64_getD_set_ne _ _ _ _ (Ne.symm hu)
  have hg0 := hgOth 0 (by decide)
  have hg1 := hgOth 1 (by decide)
  have hg3 := hgOth 3 (by decide)
  have hg4 := hgOth 4 (by decide)
  have hg7 := hgOth 7 (by decide)
  have hge256 : ∀ u, 256 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    hgOth u (by omega)
  obtain ⟨_, hnh, hns, _, hhypWf, hstpWf⟩ := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf hg0 hg1 hg7
      ⟨by rw [hg2]; decide, by rw [hg3]; exact hnh, by rw [hg4]; exact hns,
       fun s hs => by rw [hg2] at hs; simp at hs,
       fun h hh => by
         rw [hg3] at hh
         rw [hge256 (256 + h) (by omega), hge256 (512 + h) (by omega), hg1]
         exact hhypWf h hh,
       fun t ht => by
         rw [hg4] at ht
         rw [hge256 (768 + t) (by omega), hge256 (1280 + t) (by omega), hg1]
         exact hstpWf t ht⟩
  have hhyp : ∀ h < (hdr.getD 3 0#64).toNat, ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.hypDen i ctx hdr' st h = K.hypDen i ctx hdr st h := fun h _ _ _ => by
    unfold hypDen
    rw [hge256 (256 + h) (by omega), hge256 (512 + h) (by omega)]
  have hideal' : K.IdealSound hdr' st := fun i ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0 := fun h hh => by
      rw [← hhyp h hh i ctx]; exact hhyps h (by rw [hg3]; exact hh)
    refine ⟨fun s hs => by rw [hg2] at hs; simp at hs, fun t ht => ?_⟩
    rw [hg4] at ht; unfold stepDen
    rw [hge256 (768 + t) (by omega), hge256 (1280 + t) (by omega)]
    exact (hideal i ctx h0).2 t ht
  exact ⟨hwf', hideal', hg2, hg3, hg4, hhyp⟩

private theorem setup_sub2 (K : CrpRpnKit) {unit : Nat} {hdr : List (BitVec 64)} {st : K.St}
    {b0 len0 b1 len1 id0 id1 : BitVec 64}
    (hhL : hdr.length = 2048) (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hb0 : b0.toNat + len0.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hb1 : b1.toNat + len1.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hi0 : id0 = 0#64 ∨ id0 = 1#64) (hi1 : id1 = 0#64 ∨ id1 = 1#64)
    (hs0 : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      (∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0) →
      id0 = 1#64 → K.sliceDen i ctx st b0.toNat len0.toNat = 0)
    (hs1 : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      (∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0) →
      id1 = 1#64 → K.sliceDen i ctx st b1.toNat len1.toNat = 0) :
    let hdr' := ((((((hdr.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
      192 id0).set 2 2#64
    K.StateWf unit hdr' st ∧ K.IdealSound hdr' st ∧
    hdr'.getD 2 0#64 = 2#64 ∧ hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
    (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx hdr' st 0 = K.sliceDen i ctx st b0.toNat len0.toNat) ∧
    (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx hdr' st 1 = K.sliceDen i ctx st b1.toNat len1.toNat) := by
  intro hdr'
  obtain ⟨⟨hg0, hg3, hg4, hgHyp, hgStp⟩, hg1, hg2, hg7, hg64, hg128, hg192, hg65, hg129, hg193⟩ :=
    hdr_set7_sub2_slots (hdr1 := hdr) (v1 := b1) (v2 := len1) (v3 := id1) (v4 := b0)
      (v5 := len0) (v6 := id0) hhL
  obtain ⟨_, hnh, hns, _, hhypWf, hstpWf⟩ := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf hg0 hg1 hg7
      ⟨by rw [hg2]; decide, by rw [hg3]; exact hnh, by rw [hg4]; exact hns,
       fun s hs => by
         rw [hg2] at hs; rw [hg1]
         rcases (show s = 0 ∨ s = 1 by simp at hs; omega) with rfl | rfl
         · rw [Nat.add_zero, Nat.add_zero, Nat.add_zero, hg64, hg128, hg192]; exact ⟨hb0, hi0⟩
         · rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl,
             show 192 + 1 = 193 from rfl, hg65, hg129, hg193]; exact ⟨hb1, hi1⟩,
       fun h hh => by rw [hg3] at hh; rw [(hgHyp h).1, (hgHyp h).2, hg1]; exact hhypWf h hh,
       fun t ht => by rw [hg4] at ht; rw [(hgStp t).1, (hgStp t).2, hg1]; exact hstpWf t ht⟩
  have hideal' : K.IdealSound hdr' st := fun i ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0 := fun h hh => by
      have h1 := hhyps h (by rw [hg3]; exact hh)
      unfold hypDen at h1 ⊢; rwa [(hgHyp h).1, (hgHyp h).2] at h1
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs
      rcases (show s = 0 ∨ s = 1 by simp at hs; omega) with rfl | rfl
      · unfold stkDen; simp only [Nat.add_zero] at hid ⊢
        rw [hg192] at hid; rw [hg64, hg128]; exact hs0 i ctx h0 hid
      · unfold stkDen; rw [show 192 + 1 = 193 from rfl, hg193] at hid
        rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl, hg65, hg129]
        exact hs1 i ctx h0 hid
    · rw [hg4] at ht; unfold stepDen
      rw [(hgStp t).1, (hgStp t).2]; exact (hideal i ctx h0).2 t ht
  exact ⟨hwf', hideal', hg2, hg3,
    fun _ _ => by unfold stkDen; simp only [Nat.add_zero]; rw [hg64, hg128],
    fun _ _ => by
      unfold stkDen; rw [show 64 + 1 = 65 from rfl, show 128 + 1 = 129 from rfl, hg65, hg129]⟩

private theorem extends_set2 (K : CrpRpnKit) {h0 h1 : List (BitVec 64)} {s0 s1 : K.St}
    (e1 : K.Extends h0 s0 h1 s1) (v : BitVec 64) :
    K.Extends h0 s0 (h1.set 2 v) s1 :=
  K.extends_hdr_eq e1 fun _ hu => bv64_getD_set_ne _ _ _ _ (by omega)

private theorem extends_sub2 (K : CrpRpnKit) {h0 h1 : List (BitVec 64)} {s0 s1 : K.St}
    {b0 len0 b1 len1 id0 id1 : BitVec 64} (e1 : K.Extends h0 s0 h1 s1) :
    K.Extends h0 s0
      (((((((h1.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
        192 id0).set 2 2#64) s1 :=
  K.extends_hdr_eq e1 fun u hu => by
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega)]

private theorem pow_update_pair (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st : K.St} {i1 i2 : Nat}
    (hhL : hdr.length = 2048) (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hi1 : i1 = 10 ∨ i1 = 12) (hi2 : i2 = i1 + 1)
    (hhdr' : hdr' = (hdr.set i1 (hdr.getD 5 0#64)).set i2 (hdr.getD 6 0#64)) :
    K.StateWf unit hdr' st ∧ K.IdealSound hdr' st ∧ K.Extends hdr st hdr' st ∧
    hdr'.getD i1 0#64 = hdr.getD 5 0#64 ∧ hdr'.getD i2 0#64 = hdr.getD 6 0#64 ∧
    (∀ u, u ≠ i1 → u ≠ i2 → hdr'.getD u 0#64 = hdr.getD u 0#64) := by
  have hgOth : ∀ u, u ≠ i1 → u ≠ i2 → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u h1 h2 => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (Ne.symm h2), bv64_getD_set_ne _ _ _ _ (Ne.symm h1)]
  obtain ⟨hsp, hnh, hns, hstk, hhyp, hstp⟩ := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf (hgOth 0 (by omega) (by omega)) (hgOth 1 (by omega) (by omega))
      (hgOth 7 (by omega) (by omega))
      ⟨by rw [hgOth 2 (by omega) (by omega)]; exact hsp,
       by rw [hgOth 3 (by omega) (by omega)]; exact hnh,
       by rw [hgOth 4 (by omega) (by omega)]; exact hns,
       fun s hs => by
         rw [hgOth 2 (by omega) (by omega)] at hs
         rw [hgOth (64 + s) (by omega) (by omega), hgOth (128 + s) (by omega) (by omega),
           hgOth (192 + s) (by omega) (by omega), hgOth 1 (by omega) (by omega)]
         exact hstk s hs,
       fun h hh => by
         rw [hgOth 3 (by omega) (by omega)] at hh
         rw [hgOth (256 + h) (by omega) (by omega), hgOth (512 + h) (by omega) (by omega),
           hgOth 1 (by omega) (by omega)]
         exact hhyp h hh,
       fun t ht => by
         rw [hgOth 4 (by omega) (by omega)] at ht
         rw [hgOth (768 + t) (by omega) (by omega), hgOth (1280 + t) (by omega) (by omega),
           hgOth 1 (by omega) (by omega)]
         exact hstp t ht⟩
  have hideal' : K.IdealSound hdr' st := fun i ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0 := fun h hh => by
      have h1 := hhyps h (by rw [hgOth 3 (by omega) (by omega)]; exact hh)
      unfold hypDen at h1 ⊢
      rwa [hgOth (256 + h) (by omega) (by omega), hgOth (512 + h) (by omega) (by omega)] at h1
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hgOth 2 (by omega) (by omega)] at hs
      rw [hgOth (192 + s) (by omega) (by omega)] at hid
      unfold stkDen
      rw [hgOth (64 + s) (by omega) (by omega), hgOth (128 + s) (by omega) (by omega)]
      exact (hideal i ctx h0).1 s hs hid
    · rw [hgOth 4 (by omega) (by omega)] at ht; unfold stepDen
      rw [hgOth (768 + t) (by omega) (by omega), hgOth (1280 + t) (by omega) (by omega)]
      exact (hideal i ctx h0).2 t ht
  exact ⟨hwf', hideal',
    K.extends_hdr_eq (K.extends_refl hdr st) (fun u hu => hgOth u (by omega) (by omega)),
    by rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)],
    by rw [hhdr', bv64_getD_set_self _ _ _ (by rw [List.length_set, hhL]; omega)], hgOth⟩

private theorem load_hyp_post (K : CrpRpnKit) {unit : Nat}
    {hdr hdr1 hdr' : List (BitVec 64)} {st st1 : K.St} {hi : Nat}
    (hh1L : hdr1.length = 2048) (hm0 : K.MemWf unit st) (hm1 : K.MemWf unit st1)
    (hwf : K.StateWf unit hdr st) (hwf1 : K.StateWf unit hdr1 st1)
    (hext1 : K.Extends hdr st hdr1 st1) (hhiLt : hi < 256)
    (hnh0 : (hdr.getD 3 0#64).toNat = hi) (hnh1 : hdr1.getD 3 0#64 = hdr.getD 3 0#64)
    (hns1 : hdr1.getD 4 0#64 = 0#64) (hsp1 : hdr1.getD 2 0#64 = 1#64)
    (hhdr' : hdr' = (((hdr1.set (256 + hi) (hdr1.getD 64 0#64)).set
      (512 + hi) (hdr1.getD 128 0#64)).set 2 0#64).set 3 (BitVec.ofNat 64 hi + 1#64)) :
    K.StateWf unit hdr' st1 ∧ K.IdealSound hdr' st1 ∧
    hdr'.getD 2 0#64 = 0#64 ∧ hdr'.getD 3 0#64 = BitVec.ofNat 64 hi + 1#64 ∧
    hdr'.getD 4 0#64 = 0#64 ∧
    (∀ h < hi, ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.hypDen i ctx hdr' st1 h = K.hypDen i ctx hdr st h) ∧
    (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.hypDen i ctx hdr' st1 hi = K.stkDen i ctx hdr1 st1 0) := by
  have hhi1 : (BitVec.ofNat 64 hi + 1#64).toNat = hi + 1 := by
    rw [bv64_add_ofNat_toNat (BitVec.ofNat 64 hi) 1 (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hg7, hgHB, hgHL, hgHyp, hgStp⟩ :=
    hdr_set4_loadHyp_slots (hi := hi) (v1 := hdr1.getD 64 0#64) (v2 := hdr1.getD 128 0#64)
      (v3 := BitVec.ofNat 64 hi + 1#64) hh1L hhiLt
  rw [← hhdr'] at hg0 hg1 hg2 hg3 hg4 hg7 hgHB hgHL hgHyp hgStp
  obtain ⟨_, _, _, hstkWf1, hhypWf1, _⟩ := K.stateWf_stacks hwf1
  have hwf' : K.StateWf unit hdr' st1 :=
    K.stateWf_of_hdr_core hwf1 hg0 hg1 hg7
      ⟨by rw [hg2]; decide, by rw [hg3, hhi1]; omega, by rw [hg4, hns1]; decide,
       fun s hs => by rw [hg2] at hs; simp at hs,
       fun h hh => by
         rw [hg3, hhi1] at hh; rw [hg1]
         by_cases hlt : h < hi
         · obtain ⟨a, b⟩ := hgHyp h hlt; rw [a, b]
           exact hhypWf1 h (by rw [hnh1, hnh0]; exact hlt)
         · have hhe : h = hi := by omega
           subst hhe; rw [hgHB, hgHL]
           simpa only [Nat.add_zero] using (hstkWf1 0 (by rw [hsp1]; decide)).1,
       fun t ht => by rw [hg4, hns1] at ht; simp at ht⟩
  have hideal' : K.IdealSound hdr' st1 := fun _ _ _ =>
    ⟨fun s hs => by rw [hg2] at hs; simp at hs,
     fun t ht => by rw [hg4, hns1] at ht; simp at ht⟩
  refine ⟨hwf', hideal', hg2, hg3, hg4.trans hns1, fun h hh i ctx => ?_,
    fun i ctx => by unfold hypDen stkDen; simp only [Nat.add_zero]; rw [hgHB, hgHL]⟩
  unfold hypDen
  obtain ⟨a, b⟩ := hgHyp h hh; rw [a, b]
  exact K.extends_hypDen hwf hm0 hm1 hext1 hwf1 (by omega) i ctx

end CrpRpnKit

public theorem crp_eq_of_sub_eq_zero {α : Type} [CommRing α] {a b : α} (h : a - b = 0) :
    a = b := by
  rw [← AddCommGroup.sub_add_cancel (a := a) (b := b), h, AddCommMonoid.zero_add]

private theorem crp_pk4_full {hdr1 hdr0 : List (BitVec 64)} (hh1L : hdr1.length = 2048) :
    (((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64).set 2 2#64 =
    ((((((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64).set
      64 (hdr1.getD 64 0#64)).set 128 (hdr1.getD 128 0#64)).set 192
        (hdr1.getD 192 0#64)).set 2 2#64 := by
  let base := ((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64
  have hnoop : ∀ k < 2048, k ≠ 65 → k ≠ 129 → k ≠ 193 → base.set k (hdr1.getD k 0#64) = base :=
    fun k hk h1 h2 h3 => by
      have hg : base.getD k 0#64 = hdr1.getD k 0#64 := by
        dsimp only [base]
        rw [bv64_getD_set_ne _ _ _ _ (Ne.symm h3), bv64_getD_set_ne _ _ _ _ (Ne.symm h2),
          bv64_getD_set_ne _ _ _ _ (Ne.symm h1)]
      rw [← hg, hdr_set_noop base k (by simp [base, hh1L]; exact hk)]
  change base.set 2 2#64 = (((base.set 64 _).set 128 _).set 192 _).set 2 2#64
  rw [hnoop 64 (by decide) (by decide) (by decide) (by decide),
    hnoop 128 (by decide) (by decide) (by decide) (by decide),
    hnoop 192 (by decide) (by decide) (by decide) (by decide)]

private theorem crp_rpnLoopK_step_drop {α : Type} [Ring α] (ctx : Context α)
    (cs : List (BitVec 64)) (pc len : Nat) (hlt : pc < len) (hlen : len ≤ cs.length)
    (stk : List α) :
    rpnLoopK ctx (len - pc) (wordStream (cs.drop pc)) stk =
      rpnLoopK ctx (len - (pc + 1)) (wordStream (cs.drop (pc + 1)))
        (rpnStepK ctx (cs[pc]'(by omega)).toNat stk) := by
  rw [show len - pc = (len - (pc + 1)) + 1 by omega]
  change rpnLoopK ctx (len - (pc + 1)) (next64 (wordStream (cs.drop pc)))
      (rpnStepK ctx (low64 (wordStream (cs.drop pc))) stk) = _
  rw [List.drop_eq_getElem_cons (by omega : pc < cs.length),
    low64_wordStream_cons, next64_wordStream_cons]

private theorem crp_denoteHypsStreamK_split {α : Type} [Ring α] (ctx : Context α) :
    ∀ (k : Nat) (r : Nat), denoteHypsStreamK ctx (k + 1) r ↔
      denoteHypsStreamK ctx k r ∧ denoteHeadExprK ctx (skipExprsK k r) = 0
  | 0, r => by
    change (denoteHeadExprK ctx r = 0 ∧ True) ↔ (True ∧ denoteHeadExprK ctx r = 0); exact and_comm
  | k + 1, r => by
    change (denoteHeadExprK ctx r = 0 ∧ denoteHypsStreamK ctx (k + 1) (skipOneExprK r)) ↔
      (denoteHeadExprK ctx r = 0 ∧ denoteHypsStreamK ctx k (skipOneExprK r)) ∧
      denoteHeadExprK ctx (skipExprsK k (skipOneExprK r)) = 0
    rw [crp_denoteHypsStreamK_split ctx k (skipOneExprK r), and_assoc]

private theorem crp_skipExprsK_succ_end :
    ∀ (k : Nat) (r : Nat), skipExprsK (k + 1) r = skipOneExprK (skipExprsK k r)
  | 0, _ => rfl
  | k + 1, r => crp_skipExprsK_succ_end k (skipOneExprK r)

namespace CrpRpnKit

private theorem cert_eq_finish (K : CrpRpnKit) {unit : Nat}
    {hdr0 pkR hdr1 pk4 hdr2 : List (BitVec 64)} {st0 st1 st2 : K.St}
    (hm0 : K.MemWf unit st0) (hm1 : K.MemWf unit st1)
    (hwf0 : K.StateWf unit hdr0 st0) (hwfR : K.StateWf unit pkR st0)
    (hwf1 : K.StateWf unit hdr1 st1) (hideal1 : K.IdealSound hdr1 st1)
    (hext1 : K.Extends pkR st0 hdr1 st1) (hpkR' : pkR = hdr0.set 2 0#64)
    (hsp0 : hdr0.getD 2 0#64 = 1#64) (hnhR : pkR.getD 3 0#64 = hdr0.getD 3 0#64)
    (hhypR : ∀ h < (hdr0.getD 3 0#64).toNat, ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.hypDen i ctx pkR st0 h = K.hypDen i ctx hdr0 st0 h)
    (hsp1 : hdr1.getD 2 0#64 = 1#64) (hid1 : hdr1.getD 192 0#64 = 1#64)
    (hspS : pk4.getD 2 0#64 = 2#64) (hlen0 : hdr2.getD 128 0#64 = 0#64)
    (hstkS0 : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx pk4 st1 0 =
        K.sliceDen i ctx st1 (hdr1.getD 64 0#64).toNat (hdr1.getD 128 0#64).toNat)
    (hstkS1 : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx pk4 st1 1 =
        K.sliceDen i ctx st1 (hdr0.getD 64 0#64).toNat (hdr0.getD 128 0#64).toNat)
    (hsubFDen : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx hdr2 st2 ((pk4.getD 2 0#64).toNat - 2) =
        if (1 : Val i64) ≠ 0#64 then
          K.stkDen i ctx pk4 st1 ((pk4.getD 2 0#64).toNat - 2) -
            K.stkDen i ctx pk4 st1 ((pk4.getD 2 0#64).toNat - 1)
        else
          K.stkDen i ctx pk4 st1 ((pk4.getD 2 0#64).toNat - 2) +
            K.stkDen i ctx pk4 st1 ((pk4.getD 2 0#64).toNat - 1)) :
    ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      (∀ h < (hdr0.getD 3 0#64).toNat, K.hypDen i ctx hdr0 st0 h = 0) →
      K.stkDen i ctx hdr0 st0 0 = 0 := by
  intro i ctx hhyps0
  have hnh1Eq := (K.extends_ttop_nh hext1).2.1
  have hhyps1 : ∀ h < (hdr1.getD 3 0#64).toNat, K.hypDen i ctx hdr1 st1 h = 0 := fun h hh => by
    rw [hnh1Eq, hnhR] at hh
    rw [K.extends_hypDen hwfR hm0 hm1 hext1 hwf1 (by rw [hnhR]; exact hh) i ctx,
      hhypR h hh i ctx]
    exact hhyps0 h hh
  have hcert0 : K.stkDen i ctx hdr1 st1 0 = 0 :=
    (hideal1 i ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1
  have hdf := hsubFDen i ctx; rw [hspS] at hdf
  simp only [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.sub_self,
    show 2 - 1 = 1 from rfl] at hdf
  have hdf' : K.stkDen i ctx hdr2 st2 0 =
      K.stkDen i ctx pk4 st1 0 - K.stkDen i ctx pk4 st1 1 := by
    split at hdf
    · exact hdf
    · rename_i hne; exact absurd (by decide) hne
  have hz2 : K.stkDen i ctx hdr2 st2 0 = 0 := by
    unfold stkDen
    simp only [Nat.add_zero, hlen0, show (0#64 : BitVec 64).toNat = 0 from rfl]
    exact K.sliceDen_zero i ctx st2 _
  rw [hz2, hstkS0 i ctx, hstkS1 i ctx] at hdf'
  have hc0' : K.sliceDen i ctx st1 (hdr1.getD 64 0#64).toNat (hdr1.getD 128 0#64).toNat = 0 :=
    hcert0
  rw [hc0'] at hdf'
  have hg0 : K.sliceDen i ctx st1 (hdr0.getD 64 0#64).toNat (hdr0.getD 128 0#64).toNat = 0 :=
    (crp_eq_of_sub_eq_zero hdf'.symm).symm
  have hb0 : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤ (pkR.getD 1 0#64).toNat := by
    rw [hpkR', bv64_getD_set_ne _ _ _ _ (by omega)]
    simpa only [Nat.add_zero] using ((K.stateWf_stacks hwf0).2.2.2.1 0 (by rw [hsp0]; decide)).1
  rwa [K.extends_sliceDen hwfR hm0 hm1 hext1 hwf1 hb0 i ctx] at hg0

end CrpRpnKit

/-! ## 4. Shared Opaque Head-Stepping WP Helpers -/

public section

theorem kit_wp_step_add_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := by
  rw [wp_let_add_eq]; dsimp only [lift2, i64]; exact hk

theorem kit_wp_step_sub_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := by
  rw [wp_let_sub_eq]; dsimp only [lift2, i64]; exact hk

theorem kit_wp_step_mul_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := by
  rw [wp_let_mul_eq]; dsimp only [lift2, i64]; exact hk

theorem kit_wp_step_and_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, b, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64]; exact hk

theorem kit_wp_step_and1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, .imm 1, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

theorem kit_wp_step_or_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (a, b, ())) k) m := by
  rw [wp_let_or_eq]; dsimp only [lift2, i64]; exact hk

theorem kit_wp_step_shl_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := by
  rw [wp_let_shl_eq]; dsimp only [lift2, i64]; exact hk

theorem kit_wp_step_lshr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, b, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64]; exact hk

theorem kit_wp_step_lshr1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> 1, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, .imm 1, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

theorem kit_wp_step_lshr3_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> 3, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, .imm 3, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

theorem kit_wp_step_lshr8_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> 8, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (a, .imm 8, ())) k) m := by
  rw [wp_let_lshr_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

theorem kit_wp_step_ashr_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.sshiftRight (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ashr i64) (a, b, ())) k) m := by
  rw [wp_let_ashr_eq]; dsimp only [lift2, i64]; exact hk

theorem kit_wp_step_sext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val (.bits 32)} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (a, ())) k) m := by
  rw [wp_let_sext_eq]; exact hk

theorem kit_wp_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c.val + a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.add i64) (c, .var p.1, ())) k) m :=
  kit_wp_step_mul_i64 (kit_wp_step_add_i64 hk)

theorem kit_wp_add_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p =>
      .let_ (Op.mk (.mul i64) (.var p.1, c, ())) fun q =>
      .let_ (Op.mk (.add i64) (d, .var q.1, ())) k) m :=
  kit_wp_step_add_i64 (kit_wp_mul_add hk)

theorem kit_wp_add_sub_mul_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b s c d : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (d.val + (a.val + b.val - s.val) * c.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var p1.1, s, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.1, c, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (d, .var p3.1, ())) k) m :=
  kit_wp_step_add_i64 (kit_wp_step_sub_i64 (kit_wp_mul_add hk))

theorem kit_wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

theorem kit_wp_jnz_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ne_bne]
  exact ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (bne_eq_false_iff_eq.mp h)⟩

theorem kit_wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : b.val.toNat ≤ a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ult_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

theorem kit_wp_jnz_ugt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat ≤ b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ugt_eq]; unfold BitVec.ult
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_lt.mp (of_decide_eq_false h))⟩

theorem kit_wp_jnz_uge {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat ≤ a.val.toNat → wp Γ Q X t m)
    (he : a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i64, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_uge_eq]; unfold BitVec.ule
  exact ⟨fun h => ht (of_decide_eq_true h), fun h => he (Nat.not_le.mp (of_decide_eq_false h))⟩

theorem kit_call_step {Γ : Env} {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {hint : InlineHint}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S vs m (fun r m' => wp Γ Q X (k r) m') X)
    (hv : vals args = vs := by rfl) :
    wp Γ Q X (.call f args k hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem kit_call_step_ret {Γ : Env} {as : List Ty} {f : Sym} {S : Spec as [i64]}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as} {hint : InlineHint}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hS : S vs m Q X) (hv : vals args = vs := by rfl) :
    wp Γ Q X (.call f args (fun (r : Tup Val [i64]) => .ret (.var r.1, ())) hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => by rw [wp_ret]; exact h,
   fun _ _ _ _ h => h⟩

theorem kit_addr_mul8_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 8#64 = p + BitVec.ofNat 64 (8 * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

theorem kit_addr_mul8_var (p x : BitVec 64) :
    p + x * 8#64 = p + BitVec.ofNat 64 (8 * x.toNat) :=
  Common.addr_mul8 p x x.toNat rfl

theorem kit_addr_add_c_mul8 (p : BitVec 64) (c : Nat) (x : BitVec 64)
    (hc : c ≤ 1536) (hx : x.toNat < 1024) :
    p + (BitVec.ofNat 64 c + x) * 8#64 = p + BitVec.ofNat 64 (8 * (c + x.toNat)) := by
  have hadd : (BitVec.ofNat 64 c + x).toNat = c + x.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_le_of_lt hc hx) (by decide))]
  exact Common.addr_mul8 p _ _ hadd

theorem kit_addr_slot_sub (p : BitVec 64) (c k : Nat) (sp : BitVec 64)
    (hc : k ≤ c) (hcHi : c ≤ 256) (hspLo : k ≤ sp.toNat) (hspHi : sp.toNat ≤ 64) :
    p + (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 8#64 =
      p + BitVec.ofNat 64 (8 * (c + (sp.toNat - k))) := by
  have h1 : (BitVec.ofNat 64 c + sp).toNat = c + sp.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcHi (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hcHi hspHi) (by decide))]
  have h2 : (BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k).toNat = c + (sp.toNat - k) := by
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hc hcHi) (by decide))]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1, hkNat]; omega)), h1, hkNat]
    omega
  exact Common.addr_mul8 p _ _ h2

theorem kit_ptr_step_succ8 (p x : BitVec 64) (hx : x.toNat + 1 < 2 ^ 64) :
    p + x * 8#64 + 1#64 * 8#64 = p + BitVec.ofNat 64 (8 * (x.toNat + 1)) := by
  have h1 : p + x * 8#64 + 1#64 * 8#64 = p + (x + 1#64) * 8#64 := by
    rw [BitVec.add_assoc, ← BitVec.add_mul]
  rw [h1, ← bv64_ptr_add_mul8, bv64_add_ofNat_toNat x 1 hx]

end

namespace CrpRpnKit

/-! ## 4b. Shared WP Proofs on `CrpRpnKit` -/

private def KitPowStepQ (K : CrpRpnKit) (work unit e : BitVec 64)
    (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop)
    (Q : Tup Val [i64] → Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64) (hdr' : List (BitVec 64)) (st' : K.St) (mem' : Mem 64),
    (K.WorkMem work unit.toNat hdr' st' ⋆ R) mem' →
    (r ≠ 0#64 →
      K.StateWf unit.toNat hdr' st' ∧ K.IdealSound hdr' st' ∧ K.Extends hdr st hdr' st' ∧
      hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
      CrpStkPres hdr hdr' (hdr.getD 2 0#64).toNat ∧
      (hdr'.getD 10 0#64).toNat + (hdr'.getD 11 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
      (hdr'.getD 12 0#64).toNat + (hdr'.getD 13 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
      (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        K.sliceDen i ctx st' (hdr'.getD 10 0#64).toNat (hdr'.getD 11 0#64).toNat *
          (K.sliceDen i ctx st' (hdr'.getD 12 0#64).toNat (hdr'.getD 13 0#64).toNat) ^
            (e.toNat / 2) =
        K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat *
          (K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat) ^ e.toNat)) →
    Q (r, ()) mem'

private def KitPowJoin1 (K : CrpRpnKit) (work unit e : BitVec 64)
    (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop) : Unit → Mem 64 → Prop :=
  fun () mJ =>
    ∃ (hdrJ : List (BitVec 64)) (stJ : K.St),
      (K.WorkMem work unit.toNat hdrJ stJ ⋆ R) mJ ∧
      K.StateWf unit.toNat hdrJ stJ ∧ K.IdealSound hdrJ stJ ∧ K.Extends hdr st hdrJ stJ ∧
      hdrJ.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdrJ.getD 4 0#64 = hdr.getD 4 0#64 ∧
      CrpStkPres hdr hdrJ (hdr.getD 2 0#64).toNat ∧
      (hdrJ.getD 10 0#64).toNat + (hdrJ.getD 11 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat ∧
      (hdrJ.getD 12 0#64).toNat + (hdrJ.getD 13 0#64).toNat ≤ (hdrJ.getD 1 0#64).toNat ∧
      (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        K.sliceDen i ctx stJ (hdrJ.getD 10 0#64).toNat (hdrJ.getD 11 0#64).toNat =
          (if e.toNat % 2 = 1 then
            K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat *
              K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat
           else
            K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat) ∧
        K.sliceDen i ctx stJ (hdrJ.getD 12 0#64).toNat (hdrJ.getD 13 0#64).toNat =
          K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat)

private def KitPowJoin2 (K : CrpRpnKit) (work unit e : BitVec 64)
    (hdr : List (BitVec 64)) (st : K.St) (R : Mem 64 → Prop) : Unit → Mem 64 → Prop :=
  fun () mF =>
    ∃ (hdrF : List (BitVec 64)) (stF : K.St),
      (K.WorkMem work unit.toNat hdrF stF ⋆ R) mF ∧
      K.StateWf unit.toNat hdrF stF ∧ K.IdealSound hdrF stF ∧ K.Extends hdr st hdrF stF ∧
      hdrF.getD 2 0#64 = hdr.getD 2 0#64 ∧ hdrF.getD 4 0#64 = hdr.getD 4 0#64 ∧
      CrpStkPres hdr hdrF (hdr.getD 2 0#64).toNat ∧
      (hdrF.getD 10 0#64).toNat + (hdrF.getD 11 0#64).toNat ≤ (hdrF.getD 1 0#64).toNat ∧
      (hdrF.getD 12 0#64).toNat + (hdrF.getD 13 0#64).toNat ≤ (hdrF.getD 1 0#64).toNat ∧
      (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        K.sliceDen i ctx stF (hdrF.getD 10 0#64).toNat (hdrF.getD 11 0#64).toNat *
          (K.sliceDen i ctx stF (hdrF.getD 12 0#64).toNat (hdrF.getD 13 0#64).toNat) ^
            (e.toNat / 2) =
        K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat *
          (K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat) ^ e.toNat)

/-- Shared WP proof for `crp_{bv64,int}_pow_step`. -/
public theorem pow_step_wp (K : CrpRpnKit) (Γ : Env)
    (hMul : Γ.Has "crp_bv64_mul_slices" K.mulSlicesSpec) :
    ∀ xs m Q X, K.powStepSpec xs m Q X → Func.wp Γ crp_bv64_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X ⟨hdr, st, R, hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  obtain ⟨hhL, hmwf, Rhdr, hsepH, hreH⟩ := K.splitHdr hm
  have hQ' : KitPowStepQ K work unit e hdr st R Q := hQ; clear hQ
  unfold Func.wp crp_bv64_pow_step_body; dsimp only [op1, op2]
  refine wp_join_group (ts := []) (KitPowJoin1 K work unit e hdr st R)
    (fun _ () mJ hJ => ?_) (fun J1 hJ1 => ?_)
  · dsimp only [Blocks.get_here]
    rcases hJ with ⟨hdrJ, stJ, hwmJ, hwfJ, hidealJ, hextJ, hspJ, hnsJ, hstkJ, hrBndJ, hcBndJ,
      hdenJ⟩
    obtain ⟨hhJL, hmwfJ, RhJ, hsepHJ, _⟩ := K.splitHdr hwmJ
    clear hm hsepH hhL
    refine wp_join_group (ts := []) (KitPowJoin2 K work unit e hdr st R)
      (fun _ () mF hF => ?_) (fun J2 hJ2 => ?_)
    · dsimp only [Blocks.get_here]
      rcases hF with ⟨hdrF, stF, hwmF, hpost⟩
      rw [wp_ret]; exact hQ' 1#64 hdrF stF mF hwmF fun _ => hpost
    · refine kit_wp_jnz_ugt (fun _ => ?_) fun hcLe1 => ?_
      · have hj12 := kit_hdr_lt hhJL (by decide : 12 < 2048)
        have hj13 := kit_hdr_lt hhJL (by decide : 13 < 2048)
        refine kit_wp_mul_add (wp_load_array64 (i := 12) (kit_addr_mul8_imm work 12) hj12
          hsepHJ ?_)
        refine kit_wp_mul_add (wp_load_array64 (i := 13) (kit_addr_mul8_imm work 13) hj13
          hsepHJ ?_)
        have hcBndJ' : (hdrJ[12]'hj12).toNat + (hdrJ[13]'hj13).toNat ≤
            (hdrJ.getD 1 0#64).toNat := by
          rw [bv64_getElem_getD0 hdrJ hj12 rfl, bv64_getElem_getD0 hdrJ hj13 rfl]; exact hcBndJ
        refine kit_call_step hMul
          (work, unit, hdrJ[12]'hj12, hdrJ[13]'hj13, hdrJ[12]'hj12, hdrJ[13]'hj13, ())
          ⟨hdrJ, stJ, R, hwmJ, hwfJ, hidealJ, hcBndJ', hcBndJ',
           fun r2 hdr3 st3 mem3 hm3 hmul2 => ?_⟩
        dsimp only
        refine kit_wp_jnz_eq
          (fun _ => by rw [wp_ret]; exact hQ' 0#64 hdr3 st3 mem3 hm3 (fun h => absurd rfl h))
          fun hr2Ne => ?_
        dsimp only [Arg.val] at hr2Ne
        obtain ⟨hwf3, hideal3, hext3, hsp3, hns3, hstk3, h10_13_3, h56_3, hden3⟩ := hmul2 hr2Ne
        obtain ⟨hh3L, hmwf3, Rh3, hsep3, hre3⟩ := K.splitHdr hm3
        have hden3' : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            K.sliceDen i ctx st3 (hdr3.getD 5 0#64).toNat (hdr3.getD 6 0#64).toNat =
              K.sliceDen i ctx stJ (hdrJ.getD 12 0#64).toNat (hdrJ.getD 13 0#64).toNat *
                K.sliceDen i ctx stJ (hdrJ.getD 12 0#64).toNat (hdrJ.getD 13 0#64).toNat :=
          fun i ctx => by
            rw [hden3 i ctx, bv64_getElem_getD0 hdrJ hj12 rfl, bv64_getElem_getD0 hdrJ hj13 rfl]
        clear hm3 hwmJ hmul2 hden3
        have h3_5 := kit_hdr_lt hh3L (by decide : 5 < 2048)
        have h3_12 := kit_hdr_lt hh3L (by decide : 12 < 2048)
        refine kit_wp_mul_add (kit_wp_mul_add
          (wp_load_array64 (i := 5) (kit_addr_mul8_imm work 5) h3_5 hsep3 ?_))
        refine wp_store_array64 (i := 12) (kit_addr_mul8_imm work 12) h3_12 hsep3 fun m3' hm3' => ?_
        dsimp only [Arg.val] at hm3'
        have hpk3L : (hdr3.set 12 (hdr3[5]'h3_5)).length = 2048 := kit_list_len_set hh3L
        have hpk3_6 := kit_hdr_lt hpk3L (by decide : 6 < 2048)
        have hpk3_13 := kit_hdr_lt hpk3L (by decide : 13 < 2048)
        refine kit_wp_mul_add (kit_wp_mul_add
          (wp_load_array64 (i := 6) (kit_addr_mul8_imm work 6) hpk3_6 hm3' ?_))
        refine wp_store_array64 (i := 13) (kit_addr_mul8_imm work 13) hpk3_13 hm3' fun m4 hm4 => ?_
        rw [wp_jump]; dsimp only [Arg.val] at hm4
        have hg5_3 : hdr3[5]'h3_5 = hdr3.getD 5 0#64 := bv64_getElem_getD0 hdr3 h3_5 rfl
        have hg6_pk3 : (hdr3.set 12 (hdr3[5]'h3_5))[6]'hpk3_6 = hdr3.getD 6 0#64 := by
          rw [bv64_getElem_getD0 _ hpk3_6 rfl, bv64_getD_set_ne _ _ _ _ (by decide)]
        have hpk4Eq : ((hdr3.set 12 (hdr3[5]'h3_5)).set 13
            ((hdr3.set 12 (hdr3[5]'h3_5))[6]'hpk3_6)) =
            (hdr3.set 12 (hdr3.getD 5 0#64)).set 13 (hdr3.getD 6 0#64) := by
          rw [hg6_pk3, hg5_3]
        have hwm4 := hre3 _ m4 (kit_list_len_set hpk3L) hm4
        obtain ⟨hwf4, hideal4, hext4, hg12, hg13, hgOth4⟩ :=
          K.pow_update_pair hh3L hwf3 hideal3 (Or.inr rfl) rfl hpk4Eq
        have htt3 := (K.extends_ttop_nh hext3).1
        refine hJ2 () m4 ⟨_, st3, hwm4, hwf4, hideal4,
          K.extends_trans (K.extends_trans hextJ hext3) hext4,
          by rw [hgOth4 2 (by decide) (by decide), hsp3, hspJ],
          by rw [hgOth4 4 (by decide) (by decide), hns3, hnsJ],
          fun s hs => by
            have hsJ : s < (hdrJ.getD 2 0#64).toNat := by rw [hspJ]; exact hs
            exact ⟨by rw [hgOth4 (64 + s) (by omega) (by omega), (hstk3 s hsJ).1,
                (hstkJ s hs).1],
              by rw [hgOth4 (128 + s) (by omega) (by omega), (hstk3 s hsJ).2.1,
                (hstkJ s hs).2.1],
              by rw [hgOth4 (192 + s) (by omega) (by omega), (hstk3 s hsJ).2.2,
                (hstkJ s hs).2.2]⟩,
          by rw [hgOth4 10 (by decide) (by decide), hgOth4 11 (by decide) (by decide),
              hgOth4 1 (by decide) (by decide), h10_13_3 10 (by decide) (by decide),
              h10_13_3 11 (by decide) (by decide)]; omega,
          by rw [hg12, hg13, hgOth4 1 (by decide) (by decide)]; exact h56_3,
          fun i ctx => ?_⟩
        rw [hgOth4 10 (by decide) (by decide), hgOth4 11 (by decide) (by decide),
          h10_13_3 10 (by decide) (by decide), h10_13_3 11 (by decide) (by decide),
          K.extends_sliceDen hwfJ hmwfJ hmwf3 hext3 hwf3 hrBndJ i ctx,
          (hdenJ i ctx).1, hg12, hg13, hden3' i ctx, (hdenJ i ctx).2]
        exact pow_sq_mul_step
          (K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat)
          (K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat)
          e.toNat
      · rw [wp_jump]; dsimp only [Arg.val] at hcLe1
        have he1 : e.toNat = 1 := by
          change e.toNat ≤ (1#64 : BitVec 64).toNat at hcLe1
          rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at hcLe1; omega
        refine hJ2 () mJ ⟨hdrJ, stJ, hwmJ, hwfJ, hidealJ, hextJ, hspJ, hnsJ,
          hstkJ, hrBndJ, hcBndJ, fun i ctx => ?_⟩
        have h1 := (hdenJ i ctx).1
        rw [he1] at h1 ⊢
        simp only [Nat.reduceMod, ↓reduceIte] at h1
        simp only [Nat.reduceDiv, Semiring.pow_zero, Semiring.mul_one, Semiring.pow_one]
        exact h1
  · refine kit_wp_step_and1_i64 (kit_wp_jnz_ne (fun hcOdd => ?_) fun hcEven => ?_)
    · dsimp only [Arg.val] at hcOdd
      have hodd : e.toNat % 2 = 1 := by
        have handMod : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and]; change e.toNat &&& (2 ^ 1 - 1) = e.toNat % 2
          exact Nat.and_two_pow_sub_one_eq_mod e.toNat 1
        have : (e &&& 1#64).toNat ≠ 0 := fun hz => hcOdd (BitVec.eq_of_toNat_eq hz)
        omega
      have hh10 := kit_hdr_lt hhL (by decide : 10 < 2048)
      have hh11 := kit_hdr_lt hhL (by decide : 11 < 2048)
      have hh12 := kit_hdr_lt hhL (by decide : 12 < 2048)
      have hh13 := kit_hdr_lt hhL (by decide : 13 < 2048)
      refine kit_wp_mul_add (wp_load_array64 (i := 10) (kit_addr_mul8_imm work 10) hh10 hsepH ?_)
      refine kit_wp_mul_add (wp_load_array64 (i := 11) (kit_addr_mul8_imm work 11) hh11 hsepH ?_)
      refine kit_wp_mul_add (wp_load_array64 (i := 12) (kit_addr_mul8_imm work 12) hh12 hsepH ?_)
      refine kit_wp_mul_add (wp_load_array64 (i := 13) (kit_addr_mul8_imm work 13) hh13 hsepH ?_)
      have hrBnd' : (hdr[10]'hh10).toNat + (hdr[11]'hh11).toNat ≤ (hdr.getD 1 0#64).toNat := by
        rw [bv64_getElem_getD0 hdr hh10 rfl, bv64_getElem_getD0 hdr hh11 rfl]; exact hrBnd
      have hcBnd' : (hdr[12]'hh12).toNat + (hdr[13]'hh13).toNat ≤ (hdr.getD 1 0#64).toNat := by
        rw [bv64_getElem_getD0 hdr hh12 rfl, bv64_getElem_getD0 hdr hh13 rfl]; exact hcBnd
      refine kit_call_step hMul
        (work, unit, hdr[10]'hh10, hdr[11]'hh11, hdr[12]'hh12, hdr[13]'hh13, ())
        ⟨hdr, st, R, hm, hwf, hideal, hrBnd', hcBnd',
         fun r1 hdr1 st1 mem1 hm1 hmul1 => ?_⟩
      dsimp only
      refine kit_wp_jnz_eq
        (fun _ => by rw [wp_ret]; exact hQ' 0#64 hdr1 st1 mem1 hm1 (fun h => absurd rfl h))
        fun hr1Ne => ?_
      dsimp only [Arg.val] at hr1Ne
      obtain ⟨hwf1, hideal1, hext1, hsp1, hns1, hstk1, h10_13_1, h56_1, hden1⟩ := hmul1 hr1Ne
      obtain ⟨hh1L, hmwf1, Rh1, hsep1, hre1⟩ := K.splitHdr hm1
      have hden1' : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          K.sliceDen i ctx st1 (hdr1.getD 5 0#64).toNat (hdr1.getD 6 0#64).toNat =
            K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat *
              K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat :=
        fun i ctx => by
          rw [hden1 i ctx, bv64_getElem_getD0 hdr hh10 rfl, bv64_getElem_getD0 hdr hh11 rfl,
            bv64_getElem_getD0 hdr hh12 rfl, bv64_getElem_getD0 hdr hh13 rfl]
      clear hm1 hm hsepH hmul1 hden1
      have h1_5 := kit_hdr_lt hh1L (by decide : 5 < 2048)
      have h1_10 := kit_hdr_lt hh1L (by decide : 10 < 2048)
      refine kit_wp_mul_add (kit_wp_mul_add
        (wp_load_array64 (i := 5) (kit_addr_mul8_imm work 5) h1_5 hsep1 ?_))
      refine wp_store_array64 (i := 10) (kit_addr_mul8_imm work 10) h1_10 hsep1 fun m1' hm1' => ?_
      dsimp only [Arg.val] at hm1'
      have hpk1L : (hdr1.set 10 (hdr1[5]'h1_5)).length = 2048 := kit_list_len_set hh1L
      have hpk1_6 := kit_hdr_lt hpk1L (by decide : 6 < 2048)
      have hpk1_11 := kit_hdr_lt hpk1L (by decide : 11 < 2048)
      refine kit_wp_mul_add (kit_wp_mul_add
        (wp_load_array64 (i := 6) (kit_addr_mul8_imm work 6) hpk1_6 hm1' ?_))
      refine wp_store_array64 (i := 11) (kit_addr_mul8_imm work 11) hpk1_11 hm1' fun m2 hm2 => ?_
      rw [wp_jump]; dsimp only [Arg.val] at hm2
      have hg5_1 : hdr1[5]'h1_5 = hdr1.getD 5 0#64 := bv64_getElem_getD0 hdr1 h1_5 rfl
      have hg6_pk1 : (hdr1.set 10 (hdr1[5]'h1_5))[6]'hpk1_6 = hdr1.getD 6 0#64 := by
        rw [bv64_getElem_getD0 _ hpk1_6 rfl, bv64_getD_set_ne _ _ _ _ (by decide)]
      have hpk2Eq : ((hdr1.set 10 (hdr1[5]'h1_5)).set 11
          ((hdr1.set 10 (hdr1[5]'h1_5))[6]'hpk1_6)) =
          (hdr1.set 10 (hdr1.getD 5 0#64)).set 11 (hdr1.getD 6 0#64) := by
        rw [hg6_pk1, hg5_1]
      have hwm2 := hre1 _ m2 (kit_list_len_set hpk1L) hm2
      obtain ⟨hwf2, hideal2, hext2, hg10, hg11, hgOth2⟩ :=
        K.pow_update_pair hh1L hwf1 hideal1 (Or.inl rfl) rfl hpk2Eq
      have htt1 := (K.extends_ttop_nh hext1).1
      refine hJ1 () m2 ⟨_, st1, hwm2, hwf2, hideal2, K.extends_trans hext1 hext2,
        by rw [hgOth2 2 (by decide) (by decide), hsp1],
        by rw [hgOth2 4 (by decide) (by decide), hns1],
        fun s hs => ⟨by rw [hgOth2 (64 + s) (kit_ne_add_lo (by decide))
              (kit_ne_add_lo (by decide)), (hstk1 s hs).1],
          by rw [hgOth2 (128 + s) (kit_ne_add_lo (by decide))
              (kit_ne_add_lo (by decide)), (hstk1 s hs).2.1],
          by rw [hgOth2 (192 + s) (kit_ne_add_lo (by decide))
              (kit_ne_add_lo (by decide)), (hstk1 s hs).2.2]⟩,
        by rw [hg10, hg11, hgOth2 1 (by decide) (by decide)]; exact h56_1,
        by rw [hgOth2 12 (by decide) (by decide), hgOth2 13 (by decide) (by decide),
            hgOth2 1 (by decide) (by decide), h10_13_1 12 (by decide) (by decide),
            h10_13_1 13 (by decide) (by decide)]; exact Nat.le_trans hcBnd htt1,
        fun i ctx => ⟨?_, ?_⟩⟩
      · simp only [hodd, ↓reduceIte]; rw [hg10, hg11, hden1' i ctx]
      · rw [hgOth2 12 (by decide) (by decide), hgOth2 13 (by decide) (by decide),
          h10_13_1 12 (by decide) (by decide), h10_13_1 13 (by decide) (by decide),
          K.extends_sliceDen hwf hmwf hmwf1 hext1 hwf1 hcBnd i ctx]
    · rw [wp_jump]; dsimp only [Arg.val] at hcEven
      have heven : e.toNat % 2 = 0 := by
        have handMod : (e &&& 1#64).toNat = e.toNat % 2 := by
          rw [BitVec.toNat_and]; change e.toNat &&& (2 ^ 1 - 1) = e.toNat % 2
          exact Nat.and_two_pow_sub_one_eq_mod e.toNat 1
        have : (e &&& 1#64).toNat = 0 := by
          change (e &&& 1#64) = 0#64 at hcEven; rw [hcEven]; rfl
        omega
      refine hJ1 () mem ⟨hdr, st, hreH hdr mem hhL hsepH, hwf, hideal, K.extends_refl hdr st,
        rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, hrBnd, hcBnd, fun _ _ => ?_⟩
      simp [heven]

/-- Shared WP proof for `crp_{bv64,int}_eval_rpn`. -/
public theorem eval_rpn_wp (K : CrpRpnKit) (Γ : Env)
    (hStep : Γ.Has "crp_bv64_eval_step" K.evalStepSpec) :
    ∀ xs m Q X, K.evalRpnSpec xs m Q X → Func.wp Γ crp_bv64_eval_rpn_body xs m Q X := by
  rintro ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q X
    ⟨hdr, st, cs, R, hm, hlenLe, hcsLt, hwf, hideal, hQ⟩
  unfold Func.wp crp_bv64_eval_rpn_body; dsimp only [op1, op2]
  refine wp_loop_inv (ts := [i64])
    (fun (pc, ()) ml =>
      ∃ (hdr1 : List (BitVec 64)) (st1 : K.St),
        (K.WorkMem work unit.toNat hdr1 st1 ⋆ array64 code cs ⋆ R) ml ∧
        pc.toNat ≤ len.toNat ∧
        K.StateWf unit.toNat hdr1 st1 ∧ K.IdealSound hdr1 st1 ∧
        K.Extends hdr st hdr1 st1 ∧
        (allow_cert = 0#64 →
          hdr1.getD 4 0#64 = hdr.getD 4 0#64 ∧
          ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
            rpnLoopK ctx (len.toNat - pc.toNat) (wordStream (cs.drop pc.toNat))
              (K.stkList i ctx hdr1 st1 (hdr1.getD 2 0#64).toNat) =
            rpnLoopK ctx len.toNat (wordStream cs)
              (K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat)))
    (fun (pc, ()) _ => len.toNat - pc.toNat)
    (fun J hJ => ?_) (fun J (pc, ()) ml hinv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ (0#64, ()) mem ⟨hdr, st, hm, Nat.zero_le _, hwf, hideal, K.extends_refl hdr st,
      fun _ => ⟨rfl, fun _ _ => by simp⟩⟩
  · dsimp only [Blocks.get_here]
    rcases hinv with ⟨hdr1, st1, hml, hpcle, hwf1, hideal1, hext1, hrpn1⟩
    clear hm hwf hideal
    refine kit_wp_jnz_ult (fun hpclt => ?_) fun hge => ?_
    · dsimp only [Arg.val] at hpclt
      have hpcCs : pc.toNat < cs.length := Nat.lt_of_lt_of_le hpclt hlenLe
      refine kit_wp_mul_add (wp_load_array64 (kit_addr_mul8_var code pc) hpcCs
        (kit_sep_swap12 hml) ?_)
      refine kit_call_step hStep (work, unit, cs[pc.toNat]'hpcCs, allow_cert, ())
        ⟨hdr1, st1, array64 code cs ⋆ R, kit_sep_assoc_r hml, hwf1, hideal1,
         fun r hdr2 st2 mem2 hm2 hstepP => ?_⟩
      dsimp only
      refine kit_wp_jnz_eq
        (fun _ => by
          rw [wp_ret]
          exact hQ 0#64 hdr2 st2 mem2 (kit_sep_assoc_l hm2) (fun h => absurd rfl h))
        fun hrNe => ?_
      dsimp only [Arg.val] at hrNe
      refine kit_wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := hstepP hrNe
      have hpc1 : (pc + 1#64).toNat = pc.toNat + 1 := bv64_add1_toNat pc (by omega)
      refine ih (pc + 1#64, ()) mem2 (bv64_dec_measure hpclt)
        ⟨hdr2, st2, kit_sep_assoc_l hm2, by omega, hwf2, hideal2, K.extends_trans hext1 hext2,
         fun h0 => ⟨(hstk2 h0).1.trans (hrpn1 h0).1, fun i ctx => ?_⟩⟩
      rw [hpc1, (hstk2 h0).2 i ctx,
        ← crp_rpnLoopK_step_drop ctx cs pc.toNat len.toNat hpclt hlenLe,
        (hrpn1 h0).2 i ctx]
    · rw [wp_ret]; dsimp only [Arg.val] at hge
      have hpceq : pc.toNat = len.toNat := Nat.le_antisymm hpcle hge
      refine hQ 1#64 hdr1 st1 ml hml fun _ =>
        ⟨hwf1, hideal1, hext1, fun h0 => ⟨(hrpn1 h0).1, fun i ctx => ?_⟩⟩
      have h := (hrpn1 h0).2 i ctx
      rw [hpceq, Nat.sub_self] at h
      exact h

/-- Shared WP proof for `crp_{bv64,int}_load_hyps`. -/
public theorem load_hyps_wp (K : CrpRpnKit) (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" K.evalRpnSpec) :
    ∀ xs m Q X, K.loadHypsSpec xs m Q X → Func.wp Γ crp_bv64_load_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q X
    ⟨hdr, st, ps, R, hm, hpsL, hps58, hps2, hm256, hsp0, hnh0, hns0, hwf, hideal, hQ⟩
  unfold Func.wp crp_bv64_load_hyps_body; dsimp only [op1, op2]
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pos, hi, ()) ml =>
      ∃ (hdr1 : List (BitVec 64)) (st1 : K.St),
        (K.WorkMem work unit.toNat hdr1 st1 ⋆ array64 prob ps ⋆ R) ml ∧
        2 ≤ pos.toNat ∧ pos.toNat ≤ ps.length ∧ hi.toNat ≤ m.toNat ∧
        K.StateWf unit.toNat hdr1 st1 ∧ K.IdealSound hdr1 st1 ∧
        hdr1.getD 2 0#64 = 0#64 ∧ hdr1.getD 3 0#64 = hi ∧ hdr1.getD 4 0#64 = 0#64 ∧
        skipExprsK hi.toNat (probBody (wordStream ps)) = wordStream (ps.drop pos.toNat) ∧
        (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          denoteHypsStreamK ctx hi.toNat (probBody (wordStream ps)) →
          ∀ h < hi.toNat, K.hypDen i ctx hdr1 st1 h = 0))
    (fun (_, hi, ()) _ => m.toNat - hi.toNat)
    (fun J hJ => ?_) (fun J (pos, hi, ()) ml hinv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    exact hJ (2#64, 0#64, ()) mem ⟨hdr, st, hm, Nat.le_refl _, hps2, Nat.zero_le _,
      hwf, hideal, hsp0, hnh0, hns0, probBody_wordStream ps,
      fun _ _ _ _ hh => by simp at hh⟩
  · dsimp only [Blocks.get_here]
    rcases hinv with ⟨hdr1, st1, hml, hpos2, hposLe, hhile, hwf1, hideal1, hsp1, hnh1, hns1,
      hskip1, hhyps1⟩
    clear hm hwf hideal
    refine kit_wp_jnz_ult (fun hhilt => ?_) fun hhiGe => ?_
    · dsimp only [Arg.val] at hhilt
      have hfail1 : Q (0#64, ()) ml := hQ 0#64 hdr1 st1 ml hml (fun h => absurd rfl h)
      refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail1) fun hposLt' => ?_
      dsimp only [Arg.val] at hposLt'
      have hposLt : pos.toNat < ps.length := hpsL ▸ hposLt'
      refine kit_wp_mul_add (wp_load_array64 (kit_addr_mul8_var prob pos) hposLt
        (kit_sep_swap12 hml) ?_)
      refine kit_wp_step_sub_i64 (kit_wp_step_sub_i64
        (kit_wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail1) fun hliRem => ?_))
      dsimp only [Arg.val] at hliRem
      change (ps[pos.toNat]'hposLt).toNat ≤ (pwords - pos - 1#64).toNat at hliRem
      have hremNat : (pwords - pos - 1#64).toNat = ps.length - pos.toNat - 1 := by
        have h1 : (pwords - pos).toNat = ps.length - pos.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hpsL]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            rw [h1, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)),
          h1, show (1#64 : BitVec 64).toNat = 1 from rfl]
      have hliFit : pos.toNat + 1 + (ps[pos.toNat]'hposLt).toNat ≤ ps.length := by
        rw [hremNat] at hliRem; omega
      have hsplit := array64_split prob ps (pos.toNat + 1) (by omega) (by omega)
      have hptrEq := kit_ptr_step_succ8 prob pos (by omega)
      have hwmE : (K.WorkMem work unit.toNat hdr1 st1 ⋆
          array64 (prob + pos * 8#64 + 1#64 * 8#64) (ps.drop (pos.toNat + 1)) ⋆
          (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) ml := by
        rw [hptrEq]; have hml0 := hml; rw [hsplit] at hml0; exact kit_sep_take_drop_l hml0
      have hmwf1 := (K.splitHdr (kit_sep_assoc_r hml)).2.1
      clear hml hfail1
      refine kit_wp_mul_add (kit_wp_mul_add (kit_call_step hEval
        (work, unit, prob + pos * 8#64 + 1#64 * 8#64, ps[pos.toNat]'hposLt, 0#64, ())
        ⟨hdr1, st1, ps.drop (pos.toNat + 1), array64 prob (ps.take (pos.toNat + 1)) ⋆ R,
         hwmE, by rw [List.length_drop]; omega, by rw [List.length_drop]; omega,
         hwf1, hideal1, fun r hdr2 st2 mem2 hm2 hevalP => ?_⟩))
      dsimp only
      have hml2 : (K.WorkMem work unit.toNat hdr2 st2 ⋆ array64 prob ps ⋆ R) mem2 := by
        rw [hsplit]; rw [hptrEq] at hm2; exact kit_sep_take_drop_inv2 hm2
      clear hm2 hwmE hideal1
      refine kit_wp_jnz_eq
        (fun _ => by rw [wp_ret]; exact hQ 0#64 hdr2 st2 mem2 hml2 (fun h => absurd rfl h))
        fun hrNe => ?_
      dsimp only [Arg.val] at hrNe
      obtain ⟨hwf2, _, hext2, hstk2⟩ := hevalP hrNe
      obtain ⟨hh2L, hmwf2, Rh2, hsepH2, hreH2⟩ := K.splitHdr (kit_sep_assoc_r hml2)
      have h2_2 := kit_hdr_lt hh2L (by decide : 2 < 2048)
      refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) h2_2 hsepH2 ?_)
      refine kit_wp_jnz_ne
        (fun _ => by rw [wp_ret]; exact hQ 0#64 hdr2 st2 mem2 hml2 (fun h => absurd rfl h))
        fun hcSp2 => ?_
      dsimp only [Arg.val] at hcSp2; clear hml2 hevalP hrNe
      have hsp2 : hdr2.getD 2 0#64 = 1#64 := by
        rw [← bv64_getElem_getD0 hdr2 h2_2 rfl]; exact hcSp2
      have hnh2 : hdr2.getD 3 0#64 = hdr1.getD 3 0#64 := (K.extends_ttop_nh hext2).2.1
      have hns2 : hdr2.getD 4 0#64 = 0#64 := (hstk2 rfl).1.trans hns1
      have hhiLt256 : hi.toNat < 256 := Nat.lt_of_lt_of_le hhilt hm256
      have hhiLt1024 : hi.toNat < 1024 := Nat.lt_trans hhiLt256 (by decide)
      have h2_64 := kit_hdr_lt hh2L (by decide : 64 < 2048)
      have h2_hb : 256 + hi.toNat < hdr2.length :=
        hh2L ▸ Nat.lt_trans (Nat.add_lt_add_left hhiLt256 256) (by decide)
      refine kit_wp_add_mul_add (kit_wp_mul_add
        (wp_load_array64 (i := 64) (kit_addr_mul8_imm work 64) h2_64 hsepH2 ?_))
      refine wp_store_array64 (kit_addr_add_c_mul8 work 256 hi (by decide) hhiLt1024) h2_hb
        hsepH2 fun m2a hm2a => ?_
      dsimp only [Arg.val] at hm2a
      have hpk1L : (hdr2.set (256 + hi.toNat) (hdr2[64]'h2_64)).length = 2048 :=
        kit_list_len_set hh2L
      have hpk1_128 := kit_hdr_lt hpk1L (by decide : 128 < 2048)
      have hpk1_hl : 512 + hi.toNat < (hdr2.set (256 + hi.toNat) (hdr2[64]'h2_64)).length :=
        hpk1L ▸ Nat.lt_trans (Nat.add_lt_add_left hhiLt256 512) (by decide)
      refine kit_wp_add_mul_add (kit_wp_mul_add
        (wp_load_array64 (i := 128) (kit_addr_mul8_imm work 128) hpk1_128 hm2a ?_))
      refine wp_store_array64 (kit_addr_add_c_mul8 work 512 hi (by decide) hhiLt1024) hpk1_hl
        hm2a fun m2b hm2b => ?_
      dsimp only [Arg.val] at hm2b
      refine kit_wp_mul_add (wp_store_array64 (i := 2) (kit_addr_mul8_imm work 2)
        (kit_set_len (kit_hdr_lt hpk1L (by decide))) hm2b fun m2c hm2c => ?_)
      dsimp only [Arg.val] at hm2c
      refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (i := 3)
        (kit_addr_mul8_imm work 3)
        (kit_set_len (kit_set_len (kit_hdr_lt hpk1L (by decide)))) hm2c fun m3 hm3 => ?_))
      refine kit_wp_step_add_i64 (kit_wp_step_add_i64 (kit_wp_step_add_i64 ?_))
      rw [wp_jump]; dsimp only [vals, Arg.val] at hm3 ⊢
      have hg64 : hdr2[64]'h2_64 = hdr2.getD 64 0#64 := bv64_getElem_getD0 hdr2 h2_64 rfl
      have hg128 : (hdr2.set (256 + hi.toNat) (hdr2[64]'h2_64))[128]'hpk1_128 =
          hdr2.getD 128 0#64 := by
        rw [bv64_getElem_getD0 _ hpk1_128 rfl,
          bv64_getD_set_ne _ _ _ _ (kit_ne_add_lo (by decide))]
      have hpk4Eq :
          ((((hdr2.set (256 + hi.toNat) (hdr2[64]'h2_64)).set (512 + hi.toNat)
              ((hdr2.set (256 + hi.toNat) (hdr2[64]'h2_64))[128]'hpk1_128)).set 2 0).set
            3 (hi + 1)) =
          (((hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64)).set
            (512 + hi.toNat) (hdr2.getD 128 0#64)).set 2 0#64).set
            3 (BitVec.ofNat 64 hi.toNat + 1#64) := by
        rw [hg128, hg64, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
      have hwm3 := kit_sep_assoc_l (hreH2 _ m3
        (kit_list_len_set (kit_list_len_set (kit_list_len_set hpk1L))) hm3)
      have hpost := K.load_hyp_post hh2L hmwf1 hmwf2 hwf1 hwf2 hext2 hhiLt256
        (by rw [hnh1]) hnh2 hns2 hsp2 hpk4Eq
      have hposNew : (pos + 1 + ps[pos.toNat]'hposLt).toNat =
          pos.toNat + 1 + (ps[pos.toNat]'hposLt).toNat := by
        rw [bv64_add_toNat _ (ps[pos.toNat]'hposLt) (by
            rw [bv64_add1_toNat pos (by omega)]; omega),
          bv64_add1_toNat pos (by omega)]
      have hhiNew : (hi + 1).toNat = hi.toNat + 1 := bv64_add1_toNat hi (by omega)
      refine ih (pos + 1 + ps[pos.toNat]'hposLt, hi + 1, ()) m3 (bv64_dec_measure hhilt)
        ⟨_, st2, hwm3,
         hposNew ▸ Nat.le_trans hpos2
           (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)),
         hposNew ▸ hliFit, hhiNew ▸ hhilt, hpost.1, hpost.2.1,
         hpost.2.2.1, by rw [hpost.2.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl,
         hpost.2.2.2.2.1, ?_, fun i ctx hhyps h hh => ?_⟩
      · rw [hhiNew, crp_skipExprsK_succ_end, hskip1,
          skipOneExprK_wordStream ps pos.toNat hposLt, hposNew]
      · rw [hhiNew] at hhyps hh; rw [crp_denoteHypsStreamK_split] at hhyps
        by_cases hlt : h < hi.toNat
        · rw [hpost.2.2.2.2.2.1 h hlt i ctx]; exact hhyps1 i ctx hhyps.1 h hlt
        · have hhe : h = hi.toNat := by omega
          subst hhe; rw [hpost.2.2.2.2.2.2 i ctx]
          have hs := (hstk2 rfl).2 i ctx; rw [hsp2, hsp1] at hs
          simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
            show (0#64 : BitVec 64).toNat = 0 from rfl] at hs
          dsimp only [stkList] at hs
          have hhead : K.stkDen i ctx hdr2 st2 0 =
              denoteExprK ctx (ps[pos.toNat]'hposLt).toNat
                (wordStream (ps.drop (pos.toNat + 1))) := by
            unfold denoteExprK; rw [← hs]
          rw [hhead, ← denoteHeadExprK_wordStream ctx ps pos.toNat hposLt, ← hskip1]
          exact hhyps.2
    · rw [wp_ret]; dsimp only [Arg.val] at hhiGe
      have hhieq : hi.toNat = m.toNat := Nat.le_antisymm hhile hhiGe
      have hhiEqBV : hi = m := BitVec.eq_of_toNat_eq hhieq
      refine hQ pos hdr1 st1 ml hml fun _ =>
        ⟨hposLe, hwf1, hideal1, hsp1, by rw [hnh1, hhiEqBV],
          by rw [← hhieq]; exact hskip1,
          fun i ctx hhyps h hh => hhyps1 i ctx (hhieq ▸ hhyps) h (hhieq ▸ hh)⟩

private theorem eval_diff_post (K : CrpRpnKit) {unit : Nat}
    {hdr0 hdr1 hdr2 hdr3 pkR pk7 : List (BitVec 64)} {st0 st1 st2 st3 : K.St}
    {pos l0 l1 : BitVec 64} {ps : List (BitVec 64)}
    (hmwf1 : K.MemWf unit st1) (hmwf2 : K.MemWf unit st2)
    (hwfR : K.StateWf unit pkR st1) (hwf2 : K.StateWf unit hdr2 st2)
    (hwf3 : K.StateWf unit hdr3 st3)
    (hideal3 : K.IdealSound hdr3 st3)
    (hext2 : K.Extends pkR st1 hdr2 st2) (hext0S : K.Extends hdr0 st0 pk7 st2)
    (hext3 : K.Extends pk7 st2 hdr3 st3)
    (hpkR' : pkR = hdr1.set 2 0#64) (hsp0 : hdr0.getD 2 0#64 = 0#64)
    (hspR : pkR.getD 2 0#64 = 0#64) (hsp1 : hdr1.getD 2 0#64 = 1#64)
    (hsp2 : hdr2.getD 2 0#64 = 1#64) (hspS : pk7.getD 2 0#64 = 2#64)
    (hsp3 : (hdr3.getD 2 0#64).toNat = (pk7.getD 2 0#64).toNat - 1)
    (hb0_1 : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤ (hdr1.getD 1 0#64).toNat)
    (hpos0Lt : pos.toNat < ps.length) (hpos1Lt : pos.toNat + 1 + l0.toNat < ps.length)
    (hl0Eq : l0 = ps[pos.toNat]'hpos0Lt)
    (hl1Eq : l1 = ps[pos.toNat + 1 + l0.toNat]'hpos1Lt)
    (hstkS0 : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx pk7 st2 0 = K.sliceDen i ctx st2 (hdr1.getD 64 0#64).toNat
        (hdr1.getD 128 0#64).toNat)
    (hstkS1 : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx pk7 st2 1 = K.sliceDen i ctx st2 (hdr2.getD 64 0#64).toNat
        (hdr2.getD 128 0#64).toNat)
    (hstk1 : (0#64 : BitVec 64) = 0#64 → hdr1.getD 4 0#64 = hdr0.getD 4 0#64 ∧
      ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        K.stkList i ctx hdr1 st1 (hdr1.getD 2 0#64).toNat =
          rpnLoopK ctx l0.toNat (wordStream (ps.drop (pos.toNat + 1)))
            (K.stkList i ctx hdr0 st0 (hdr0.getD 2 0#64).toNat))
    (hstk2 : (0#64 : BitVec 64) = 0#64 → hdr2.getD 4 0#64 = pkR.getD 4 0#64 ∧
      ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        K.stkList i ctx hdr2 st2 (hdr2.getD 2 0#64).toNat =
          rpnLoopK ctx l1.toNat (wordStream (ps.drop (pos.toNat + 1 + l0.toNat + 1)))
            (K.stkList i ctx pkR st1 (pkR.getD 2 0#64).toNat))
    (hsubDen : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.stkDen i ctx hdr3 st3 ((pk7.getD 2 0#64).toNat - 2) =
        if (1#64 : BitVec 64) ≠ 0#64 then
          K.stkDen i ctx pk7 st2 ((pk7.getD 2 0#64).toNat - 2) -
            K.stkDen i ctx pk7 st2 ((pk7.getD 2 0#64).toNat - 1)
        else
          K.stkDen i ctx pk7 st2 ((pk7.getD 2 0#64).toNat - 2) +
            K.stkDen i ctx pk7 st2 ((pk7.getD 2 0#64).toNat - 1)) :
    K.StateWf unit hdr3 st3 ∧ K.IdealSound hdr3 st3 ∧ K.Extends hdr0 st0 hdr3 st3 ∧
      hdr3.getD 2 0#64 = 1#64 ∧ ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        K.stkDen i ctx hdr3 st3 0 =
          denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) -
            denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))) := by
  have hsp3Eq : hdr3.getD 2 0#64 = 1#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hsp3, hspS]; decide
  refine ⟨hwf3, hideal3, K.extends_trans hext0S hext3, hsp3Eq, fun i ctx => ?_⟩
  have hd := hsubDen i ctx; rw [hspS] at hd
  simp only [show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.sub_self,
    show 2 - 1 = 1 from rfl] at hd
  have hd' : K.stkDen i ctx hdr3 st3 0 =
      K.stkDen i ctx pk7 st2 0 - K.stkDen i ctx pk7 st2 1 := by
    split at hd
    · exact hd
    · rename_i hne; exact absurd (by decide) hne
  rw [hd', hstkS0 i ctx, hstkS1 i ctx]
  have hlhsEq : K.sliceDen i ctx st2 (hdr1.getD 64 0#64).toNat
      (hdr1.getD 128 0#64).toNat =
      denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) := by
    rw [K.extends_sliceDen hwfR hmwf1 hmwf2 hext2 hwf2
      (by rw [hpkR', bv64_getD_set_ne _ _ _ _ (by omega)]; exact hb0_1) i ctx]
    have hs := (hstk1 rfl).2 i ctx; rw [hsp1, hsp0] at hs
    simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl] at hs
    dsimp only [stkList] at hs
    change K.stkDen i ctx hdr1 st1 0 = _
    rw [denoteHeadExprK_wordStream ctx ps pos.toNat hpos0Lt, ← hl0Eq]
    unfold denoteExprK; rw [← hs]
  have hrhsEq : K.sliceDen i ctx st2 (hdr2.getD 64 0#64).toNat
      (hdr2.getD 128 0#64).toNat =
      denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))) := by
    have hs := (hstk2 rfl).2 i ctx; rw [hsp2, hspR] at hs
    simp only [show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl] at hs
    dsimp only [stkList] at hs
    change K.stkDen i ctx hdr2 st2 0 = _
    rw [skipOneExprK_wordStream ps pos.toNat hpos0Lt, ← hl0Eq,
      denoteHeadExprK_wordStream ctx ps (pos.toNat + 1 + l0.toNat) hpos1Lt, ← hl1Eq]
    unfold denoteExprK; rw [← hs]
  rw [hlhsEq, hrhsEq]

/-- Shared WP proof for `crp_{bv64,int}_eval_diff`. -/
public theorem eval_diff_wp (K : CrpRpnKit) (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" K.evalRpnSpec)
    (hAdd : Γ.Has "crp_bv64_op_addsub" K.opAddSubSpec) :
    ∀ xs m Q X, K.evalDiffSpec xs m Q X → Func.wp Γ crp_bv64_eval_diff_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q X
    ⟨hdr0, st0, ps, R, hm, hpsL, hps58, hsp0, hwf0, hideal0, hQ⟩
  unfold Func.wp crp_bv64_eval_diff_body; dsimp only [op1, op2]
  have hfail0 : Q (0#64, ()) mem := hQ 0#64 _ _ mem hm (fun h => absurd rfl h)
  refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail0) fun hcPos0 => ?_
  dsimp only [Arg.val] at hcPos0
  have hpos0Lt : pos.toNat < ps.length := hpsL ▸ hcPos0
  refine kit_wp_mul_add (wp_load_array64 (kit_addr_mul8_var prob pos) hpos0Lt
    (kit_sep_swap12 hm) ?_)
  refine kit_wp_step_sub_i64 (kit_wp_step_sub_i64
    (kit_wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfail0) fun hcL0 => ?_))
  dsimp only [Arg.val] at hcL0; clear hfail0
  change (ps[pos.toNat]'hpos0Lt).toNat ≤ (pwords - pos - 1#64).toNat at hcL0
  have hrem0 : (pwords - pos - 1#64).toNat = ps.length - pos.toNat - 1 := by
    have h1 : (pwords - pos).toNat = ps.length - pos.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hpsL]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [h1, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)),
      h1, show (1#64 : BitVec 64).toNat = 1 from rfl]
  have hl0Fit : pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat ≤ ps.length := by
    rw [hrem0] at hcL0; omega
  have hspA := array64_split prob ps (pos.toNat + 1) (by omega) (by omega)
  have hptrA := kit_ptr_step_succ8 prob pos (by omega)
  have hwmE0 : (K.WorkMem work unit.toNat hdr0 st0 ⋆
      array64 (prob + pos * 8#64 + 1#64 * 8#64) (ps.drop (pos.toNat + 1)) ⋆
      (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) mem := by
    rw [hptrA]; rw [hspA] at hm; exact kit_sep_take_drop_l hm
  clear hm
  refine kit_wp_mul_add (kit_wp_mul_add (kit_call_step hEval
    (work, unit, prob + pos * 8#64 + 1#64 * 8#64, ps[pos.toNat]'hpos0Lt, 0#64, ())
    ⟨hdr0, st0, ps.drop (pos.toNat + 1), array64 prob (ps.take (pos.toNat + 1)) ⋆ R,
     hwmE0, by rw [List.length_drop]; omega, by rw [List.length_drop]; omega,
     hwf0, hideal0, fun r0 hdr1 st1 m1 hm1 heval0 => ?_⟩))
  dsimp only
  have hwm1 : (K.WorkMem work unit.toNat hdr1 st1 ⋆ array64 prob ps ⋆ R) m1 := by
    rw [hspA]; rw [hptrA] at hm1; exact kit_sep_take_drop_inv2 hm1
  clear hm1 hwmE0 hwf0 hideal0
  refine kit_wp_jnz_eq
    (fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m1 hwm1 (fun h => absurd rfl h))
    fun hr0Ne => ?_
  dsimp only [Arg.val] at hr0Ne
  obtain ⟨hwf1, hideal1, hext1, hstk1⟩ := heval0 hr0Ne
  obtain ⟨hh1L, hmwf1, Rh1, hsepH1, hreH1⟩ := K.splitHdr (kit_sep_assoc_r hwm1)
  have h1_2 := kit_hdr_lt hh1L (by decide : 2 < 2048)
  refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) h1_2 hsepH1 ?_)
  refine kit_wp_jnz_ne
    (fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m1 hwm1 (fun h => absurd rfl h))
    fun hcSp1 => ?_
  dsimp only [Arg.val] at hcSp1; clear hwm1 heval0 hr0Ne
  have h1_64 := kit_hdr_lt hh1L (by decide : 64 < 2048)
  have h1_128 := kit_hdr_lt hh1L (by decide : 128 < 2048)
  refine kit_wp_mul_add (wp_load_array64 (i := 64) (kit_addr_mul8_imm work 64) h1_64 hsepH1 ?_)
  refine kit_wp_mul_add (wp_load_array64 (i := 128) (kit_addr_mul8_imm work 128) h1_128 hsepH1 ?_)
  refine kit_wp_mul_add (wp_store_array64 (i := 2) (kit_addr_mul8_imm work 2) h1_2 hsepH1
    fun mR hmR => ?_)
  dsimp only [Arg.val] at hmR
  have hwmR := kit_sep_assoc_l (hreH1 (hdr1.set 2 0#64) mR (kit_list_len_set hh1L) hmR)
  have hfailR : Q (0#64, ()) mR := hQ 0#64 _ _ mR hwmR (fun h => absurd rfl h)
  refine kit_wp_step_add_i64 (kit_wp_step_add_i64
    (kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfailR) fun hcPos1 => ?_))
  dsimp only [Arg.val] at hcPos1
  have hpos1Eq : (pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat =
      pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat := by
    rw [bv64_add_toNat _ (ps[pos.toNat]'hpos0Lt) (by
        rw [bv64_add_ofNat_toNat pos 1 (by omega)]; omega),
      bv64_add_ofNat_toNat pos 1 (by omega)]
  have hpos1Lt' : (pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat < ps.length := hpsL ▸ hcPos1
  have hpos1Lt : pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat < ps.length :=
    hpos1Eq ▸ hpos1Lt'
  refine kit_wp_mul_add (wp_load_array64
    (kit_addr_mul8_var prob (pos + 1#64 + ps[pos.toNat]'hpos0Lt)) hpos1Lt'
    (kit_sep_swap12 hwmR) ?_)
  refine kit_wp_step_sub_i64 (kit_wp_step_sub_i64
    (kit_wp_jnz_ugt (fun _ => by rw [wp_ret]; exact hfailR) fun hcL1 => ?_))
  dsimp only [Arg.val] at hcL1; clear hfailR hsepH1 hreH1
  change (ps[(pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt').toNat ≤
    (pwords - (pos + 1#64 + ps[pos.toNat]'hpos0Lt) - 1#64).toNat at hcL1
  have hrem1 :
      (pwords - (pos + 1#64 + ps[pos.toNat]'hpos0Lt) - 1#64).toNat =
        ps.length - (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat) - 1 := by
    have h1 : (pwords - (pos + 1#64 + ps[pos.toNat]'hpos0Lt)).toNat =
        ps.length - (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hpsL, hpos1Eq]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [h1, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)),
      h1, show (1#64 : BitVec 64).toNat = 1 from rfl]
  have hl1Eq : ps[(pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt' =
      ps[pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt := by
    congr 1
  have hl1Fit :
      pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1 +
        (ps[(pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt').toNat ≤ ps.length := by
    rw [hrem1] at hcL1; omega
  have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 h1_2 rfl]; exact hcSp1
  obtain ⟨hwfR, hidealR, hspR, _, _, _⟩ := K.reset_sp0 hh1L hwf1 hideal1
  have hspB := array64_split prob ps
    (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1) (by omega) (by omega)
  have hptrB :
      prob + (pos + 1#64 + ps[pos.toNat]'hpos0Lt) * 8#64 + 1#64 * 8#64 =
        prob + BitVec.ofNat 64 (8 * (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1)) := by
    rw [kit_ptr_step_succ8 prob (pos + 1#64 + ps[pos.toNat]'hpos0Lt) (by rw [hpos1Eq]; omega),
      hpos1Eq]
  have hwmE1 : (K.WorkMem work unit.toNat (hdr1.set 2 0#64) st1 ⋆
      array64 (prob + (pos + 1#64 + ps[pos.toNat]'hpos0Lt) * 8#64 + 1#64 * 8#64)
        (ps.drop (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1)) ⋆
      (array64 prob (ps.take (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1)) ⋆ R)) mR := by
    rw [hptrB]; rw [hspB] at hwmR; exact kit_sep_take_drop_l hwmR
  clear hwmR hideal1
  refine kit_wp_mul_add (kit_wp_mul_add (kit_call_step hEval
    (work, unit, prob + (pos + 1#64 + ps[pos.toNat]'hpos0Lt) * 8#64 + 1#64 * 8#64,
     ps[(pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt', 0#64, ())
    ⟨hdr1.set 2 0#64, st1, ps.drop (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1),
     array64 prob (ps.take (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1)) ⋆ R,
     hwmE1, by rw [List.length_drop]; omega, by rw [List.length_drop]; omega,
     hwfR, hidealR, fun r1 hdr2 st2 m2 hm2 heval1 => ?_⟩))
  dsimp only
  have hwm2 : (K.WorkMem work unit.toNat hdr2 st2 ⋆ array64 prob ps ⋆ R) m2 := by
    rw [hspB]; rw [hptrB] at hm2; exact kit_sep_take_drop_inv2 hm2
  clear hm2 hwmE1 hidealR
  refine kit_wp_jnz_eq
    (fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m2 hwm2 (fun h => absurd rfl h))
    fun hr1Ne => ?_
  dsimp only [Arg.val] at hr1Ne
  obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := heval1 hr1Ne
  obtain ⟨hh2L, hmwf2, Rh2, hsepH2, hreH2⟩ := K.splitHdr (kit_sep_assoc_r hwm2)
  have h2_2 := kit_hdr_lt hh2L (by decide : 2 < 2048)
  refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) h2_2 hsepH2 ?_)
  refine kit_wp_jnz_ne
    (fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m2 hwm2 (fun h => absurd rfl h))
    fun hcSp2 => ?_
  dsimp only [Arg.val] at hcSp2; clear hwm2 heval1 hr1Ne
  have hsp2 : hdr2.getD 2 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr2 h2_2 rfl]; exact hcSp2
  have h2_64 := kit_hdr_lt hh2L (by decide : 64 < 2048)
  have h2_65 := kit_hdr_lt hh2L (by decide : 65 < 2048)
  refine kit_wp_mul_add (kit_wp_mul_add
    (wp_load_array64 (i := 64) (kit_addr_mul8_imm work 64) h2_64 hsepH2 ?_))
  refine wp_store_array64 (i := 65) (kit_addr_mul8_imm work 65) h2_65 hsepH2 fun m2a hm2a => ?_
  dsimp only [Arg.val] at hm2a
  have hpk1_128 : 128 < (hdr2.set 65 (hdr2[64]'h2_64)).length :=
    kit_set_len (kit_hdr_lt hh2L (by decide))
  have hpk1_129 : 129 < (hdr2.set 65 (hdr2[64]'h2_64)).length :=
    kit_set_len (kit_hdr_lt hh2L (by decide))
  refine kit_wp_mul_add (kit_wp_mul_add
    (wp_load_array64 (i := 128) (kit_addr_mul8_imm work 128) hpk1_128 hm2a ?_))
  refine wp_store_array64 (i := 129) (kit_addr_mul8_imm work 129) hpk1_129 hm2a fun m2b hm2b => ?_
  dsimp only [Arg.val] at hm2b
  refine kit_wp_mul_add (wp_store_array64 (i := 193) (kit_addr_mul8_imm work 193)
    (kit_set_len (kit_set_len (kit_hdr_lt hh2L (by decide)))) hm2b fun m2c hm2c => ?_)
  dsimp only [Arg.val] at hm2c
  refine kit_wp_mul_add (wp_store_array64 (i := 64) (kit_addr_mul8_imm work 64)
    (kit_set_len (kit_set_len (kit_set_len (kit_hdr_lt hh2L (by decide)))))
    hm2c fun m2d hm2d => ?_)
  dsimp only [Arg.val] at hm2d
  refine kit_wp_mul_add (wp_store_array64 (i := 128) (kit_addr_mul8_imm work 128)
    (kit_set_len (kit_set_len (kit_set_len (kit_set_len (kit_hdr_lt hh2L (by decide))))))
    hm2d fun m2e hm2e => ?_)
  dsimp only [Arg.val] at hm2e
  refine kit_wp_mul_add (wp_store_array64 (i := 192) (kit_addr_mul8_imm work 192)
    (kit_set_len (kit_set_len (kit_set_len (kit_set_len (kit_set_len
      (kit_hdr_lt hh2L (by decide))))))) hm2e fun m2f hm2f => ?_)
  dsimp only [Arg.val] at hm2f
  refine kit_wp_mul_add (wp_store_array64 (i := 2) (kit_addr_mul8_imm work 2)
    (kit_set_len (kit_set_len (kit_set_len (kit_set_len (kit_set_len (kit_set_len
      (kit_hdr_lt hh2L (by decide)))))))) hm2f fun m3 hm3 => ?_)
  dsimp only [Arg.val] at hm3
  have hg64_2 : hdr2[64]'h2_64 = hdr2.getD 64 0#64 := bv64_getElem_getD0 hdr2 h2_64 rfl
  have hg128_pk1 : (hdr2.set 65 (hdr2[64]'h2_64))[128]'hpk1_128 = hdr2.getD 128 0#64 := by
    rw [bv64_getElem_getD0 _ hpk1_128 rfl, bv64_getD_set_ne _ _ _ _ (by decide)]
  have hg64_1 : hdr1[64]'h1_64 = hdr1.getD 64 0#64 := bv64_getElem_getD0 hdr1 h1_64 rfl
  have hg128_1 : hdr1[128]'h1_128 = hdr1.getD 128 0#64 := bv64_getElem_getD0 hdr1 h1_128 rfl
  have hpk7Eq :
      (((((((hdr2.set 65 (hdr2[64]'h2_64)).set 129
          ((hdr2.set 65 (hdr2[64]'h2_64))[128]'hpk1_128)).set 193 0).set
        64 (hdr1[64]'h1_64)).set 128 (hdr1[128]'h1_128)).set 192 0).set 2 2) =
      ((((((hdr2.set 65 (hdr2.getD 64 0#64)).set 129 (hdr2.getD 128 0#64)).set 193 0#64).set
        64 (hdr1.getD 64 0#64)).set 128 (hdr1.getD 128 0#64)).set 192 0#64).set 2 2#64 := by
    rw [hg128_pk1, hg64_2, hg64_1, hg128_1]; rfl
  have hwmS := hreH2 _ m3 (kit_list_len_set (kit_list_len_set (kit_list_len_set
    (kit_list_len_set (kit_list_len_set (kit_list_len_set (kit_list_len_set hh2L))))))) hm3
  rw [hpk7Eq] at hwmS
  have hb0_1 : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
      (hdr1.getD 1 0#64).toNat := by
    simpa only [Nat.add_zero] using
      ((K.stateWf_stacks hwf1).2.2.2.1 0 (by rw [hsp1]; decide)).1
  have htt2 := (K.extends_ttop_nh hext2).1
  rw [bv64_getD_set_ne _ _ _ _ (by decide)] at htt2
  have hb0Bnd := Nat.le_trans hb0_1 htt2
  have hb1Bnd : (hdr2.getD 64 0#64).toNat + (hdr2.getD 128 0#64).toNat ≤
      (hdr2.getD 1 0#64).toNat := by
    simpa only [Nat.add_zero] using
      ((K.stateWf_stacks hwf2).2.2.2.1 0 (by rw [hsp2]; decide)).1
  obtain ⟨hwfS, hidealS, hspS, _, hstkS0, hstkS1⟩ :=
    K.setup_sub2 hh2L hwf2 hideal2 hb0Bnd hb1Bnd (Or.inl rfl) (Or.inl rfl)
      (fun _ _ _ h => absurd h (by decide)) (fun _ _ _ h => absurd h (by decide))
  have hext02 : K.Extends hdr0 st0 hdr2 st2 :=
    K.extends_trans (K.extends_set2 hext1 0#64) hext2
  have hext0S := K.extends_sub2 (b0 := hdr1.getD 64 0#64) (len0 := hdr1.getD 128 0#64)
    (b1 := hdr2.getD 64 0#64) (len1 := hdr2.getD 128 0#64) (id0 := 0#64) (id1 := 0#64) hext02
  clear hsepH2 hm3 hreH2 hideal2
  refine kit_call_step_ret hAdd (work, unit, 1#64, ())
    ⟨_, st2, array64 prob ps ⋆ R, hwmS, hwfS, hidealS,
     fun rS hdr3 st3 m4 hm4 hsubP => ?_⟩
  refine hQ rS hdr3 st3 m4 (kit_sep_assoc_l hm4) fun hrS => ?_
  obtain ⟨_, hwf3, hideal3, hext3, hsp3, _, _, hsubDen⟩ := hsubP hrS
  exact eval_diff_post K hmwf1 hmwf2 hwfR hwf2 hwf3 hideal3 hext2 hext0S hext3
    rfl hsp0 hspR hsp1 hsp2 hspS hsp3 hb0_1 hpos0Lt hpos1Lt rfl hl1Eq hstkS0
    hstkS1 hstk1 hstk2 hsubDen

/-- Shared WP proof for `crp_{bv64,int}_check_cert_eq`. -/
public theorem check_cert_eq_wp (K : CrpRpnKit) (Γ : Env)
    (hRpn : Γ.Has "crp_bv64_eval_rpn" K.evalRpnSpec)
    (hAddSub : Γ.Has "crp_bv64_op_addsub" K.opAddSubSpec) :
    ∀ xs m Q X, K.checkCertEqSpec xs m Q X → Func.wp Γ crp_bv64_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, st0, cs, R, hm, hcsL, hcs58, hsp0, hwf0, hideal0, hQ⟩
  obtain ⟨hh0L, hmwf0, R0, hsep0, hre0⟩ := K.splitHdr (kit_sep_assoc_r hm)
  clear hm
  unfold Func.wp crp_bv64_check_cert_eq_body; dsimp only [op1, op2]
  have h0_64 := kit_hdr_lt hh0L (by decide : 64 < 2048)
  have h0_128 := kit_hdr_lt hh0L (by decide : 128 < 2048)
  have h0_2 := kit_hdr_lt hh0L (by decide : 2 < 2048)
  refine kit_wp_mul_add (wp_load_array64 (i := 64) (kit_addr_mul8_imm work 64) h0_64 hsep0 ?_)
  refine kit_wp_mul_add (wp_load_array64 (i := 128) (kit_addr_mul8_imm work 128) h0_128 hsep0 ?_)
  refine kit_wp_mul_add (wp_store_array64 (i := 2) (kit_addr_mul8_imm work 2) h0_2 hsep0
    fun m1 hm1 => ?_)
  dsimp only [Arg.val] at hm1
  have hwmR := kit_sep_assoc_l (hre0 (hdr0.set 2 0#64) m1 (kit_list_len_set hh0L) hm1)
  obtain ⟨hwfR, hidealR, _, hnhR, _, hhypR⟩ := K.reset_sp0 hh0L hwf0 hideal0
  clear hsep0 hm1 hre0
  refine kit_call_step hRpn (work, unit, cert, cwords, 1#64, ())
    ⟨hdr0.set 2 0#64, st0, cs, R, hwmR, Nat.le_of_eq hcsL.symm,
     Nat.lt_trans hcs58 (by decide), hwfR, hidealR,
     fun rC hdr1 st1 m2 hm2 hevalC => ?_⟩
  dsimp only; clear hwmR hidealR
  refine kit_wp_jnz_eq
    (fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m2 hm2 (fun h => absurd h (by decide)))
    fun hrCNe => ?_
  dsimp only [Arg.val] at hrCNe
  obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hrCNe
  obtain ⟨hh1L, hmwf1, R1, hsep1, hre1⟩ := K.splitHdr (kit_sep_assoc_r hm2)
  have h1_2 := kit_hdr_lt hh1L (by decide : 2 < 2048)
  have h1_192 := kit_hdr_lt hh1L (by decide : 192 < 2048)
  refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) h1_2 hsep1 ?_)
  refine kit_wp_jnz_ne
    (fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m2 hm2 (fun h => absurd h (by decide)))
    fun hcSp1 => ?_
  refine kit_wp_mul_add (wp_load_array64 (i := 192) (kit_addr_mul8_imm work 192) h1_192 hsep1 ?_)
  refine kit_wp_jnz_ne
    (fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m2 hm2 (fun h => absurd h (by decide)))
    fun hcId1 => ?_
  dsimp only [Arg.val] at hcSp1 hcId1; clear hm2 hevalC hrCNe
  have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 h1_2 rfl]; exact hcSp1
  have hid1 : hdr1.getD 192 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 h1_192 rfl]; exact hcId1
  refine kit_wp_mul_add (wp_store_array64 (i := 65) (kit_addr_mul8_imm work 65)
    (kit_hdr_lt hh1L (by decide)) hsep1 fun m2a hm2a => ?_)
  dsimp only [Arg.val] at hm2a
  refine kit_wp_mul_add (wp_store_array64 (i := 129) (kit_addr_mul8_imm work 129)
    (kit_set_len (kit_hdr_lt hh1L (by decide))) hm2a fun m2b hm2b => ?_)
  dsimp only [Arg.val] at hm2b
  refine kit_wp_mul_add (wp_store_array64 (i := 193) (kit_addr_mul8_imm work 193)
    (kit_set_len (kit_set_len (kit_hdr_lt hh1L (by decide)))) hm2b fun m2c hm2c => ?_)
  dsimp only [Arg.val] at hm2c
  refine kit_wp_mul_add (wp_store_array64 (i := 2) (kit_addr_mul8_imm work 2)
    (kit_set_len (kit_set_len (kit_set_len (kit_hdr_lt hh1L (by decide)))))
    hm2c fun m3 hm3 => ?_)
  dsimp only [Arg.val] at hm3
  have hpk4' :
      ((((hdr1.set 65 (hdr0[64]'h0_64)).set 129 (hdr0[128]'h0_128)).set 193 0).set 2 2) =
      (((hdr1.set 65 (hdr0.getD 64 0#64)).set 129 (hdr0.getD 128 0#64)).set 193 0#64).set 2 2#64 :=
    by rw [bv64_getElem_getD0 hdr0 h0_64 rfl, bv64_getElem_getD0 hdr0 h0_128 rfl]; rfl
  have hpk4Full := hpk4'.trans (crp_pk4_full hh1L)
  have hwmS := hre1 _ m3
    (kit_list_len_set (kit_list_len_set (kit_list_len_set (kit_list_len_set hh1L)))) hm3
  have hgbBnd : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤
      (hdr1.getD 1 0#64).toNat := by
    have h1 : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤
        (hdr0.getD 1 0#64).toNat := by
      simpa only [Nat.add_zero] using
        ((K.stateWf_stacks hwf0).2.2.2.1 0 (by rw [hsp0]; decide)).1
    have h2 := (K.extends_ttop_nh hext1).1
    rw [bv64_getD_set_ne _ _ _ _ (by decide)] at h2; exact Nat.le_trans h1 h2
  have hcbBnd : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
      (hdr1.getD 1 0#64).toNat := by
    simpa only [Nat.add_zero] using
      ((K.stateWf_stacks hwf1).2.2.2.1 0 (by rw [hsp1]; decide)).1
  obtain ⟨hwfS, hidealS, hspS, _, hstkS0, hstkS1⟩ :=
    K.setup_sub2 hh1L hwf1 hideal1 hcbBnd hgbBnd (Or.inr hid1) (Or.inl rfl)
      (fun i ctx hhyps1 _ => (hideal1 i ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1)
      (fun _ _ _ h => absurd h (by decide))
  rw [hpk4Full] at hwmS
  clear hsep1 hm3 hre1
  refine kit_call_step hAddSub (work, unit, 1#64, ())
    ⟨_, st1, array64 cert cs ⋆ R, hwmS, hwfS, hidealS,
     fun rF hdr2 st2 m4 hm4 hsubF => ?_⟩
  dsimp only; clear hwmS hwfS hidealS
  have hm4L := kit_sep_assoc_l hm4
  refine kit_wp_jnz_eq
    (fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m4 hm4L (fun h => absurd h (by decide)))
    fun hrFNe => ?_
  dsimp only [Arg.val] at hrFNe
  obtain ⟨_, _, _, _, _, _, _, hsubFDen⟩ := hsubF hrFNe
  obtain ⟨hh2L, _, R2, hsep2, _⟩ := K.splitHdr hm4
  clear hsubF hrFNe hm4
  have h2_128 := kit_hdr_lt hh2L (by decide : 128 < 2048)
  refine kit_wp_mul_add (wp_load_array64 (i := 128) (kit_addr_mul8_imm work 128) h2_128 hsep2 ?_)
  refine kit_wp_jnz_eq (fun hcLen0 => ?_)
    fun _ => by rw [wp_ret]; exact hQ 0#64 _ _ m4 hm4L (fun h => absurd h (by decide))
  rw [wp_ret]; dsimp only [Arg.val] at hcLen0
  have hlen0 : hdr2.getD 128 0#64 = 0#64 := by
    rw [← bv64_getElem_getD0 hdr2 h2_128 rfl]; exact hcLen0
  exact hQ 1#64 _ _ m4 hm4L fun _ =>
    K.cert_eq_finish hmwf0 hmwf1 hwf0 hwfR hwf1 hideal1 hext1 rfl hsp0 hnhR hhypR
      hsp1 hid1 hspS hlen0 hstkS0 hstkS1 hsubFDen

end CrpRpnKit

/-- Shared WP proof for `crp_{bv64,int}_check` over any validity predicate `Valid`. -/
public theorem crp_check_kit_wp (Valid : List (BitVec 64) → Prop) (Γ : Env)
    (hWords : Γ.Has "crp_bv64_check_words" (crpCheckWordsSpec Valid)) :
    ∀ xs m Q X, crpCheckSpec Valid xs m Q X → Func.wp Γ crp_bv64_check_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  unfold Func.wp crp_bv64_check_body; dsimp only [op1, op2]
  have hfail : Q (0#64, ()) mem := hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
  refine kit_wp_step_and_i64 (kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail) fun hcP => ?_)
  refine kit_wp_step_and_i64 (kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail) fun hcC => ?_)
  refine kit_wp_step_and_i64 (kit_wp_jnz_ne (fun _ => by rw [wp_ret]; exact hfail) fun hcW => ?_)
  dsimp only [Arg.val] at hcP hcC hcW; clear hfail
  change plen &&& 7#64 = 0#64 at hcP
  change clen &&& 7#64 = 0#64 at hcC
  change wlen &&& 7#64 = 0#64 at hcW
  obtain ⟨ps, cs, ws, hpsEq, hcsEq, hwsEq, hpsL, hcsL, hwsL, hpsB, hcsB, hwsB, hmArr⟩ :=
    Common.bytes3_align8_unpack hm hpl hcl hwl hpb60 hcb60 hwb60 hcP hcC hcW
  refine kit_wp_step_lshr3_i64 (kit_wp_step_lshr3_i64 (kit_wp_step_lshr3_i64
    (kit_call_step_ret hWords (prob, plen >>> 3, cert, clen >>> 3, work, wlen >>> 3, ())
      ⟨ps, cs, ws, R, hmArr, hpsEq, hcsEq, hwsEq,
       by omega, by omega, by omega,
       fun r ws' m' hws'L hm' hvalid => ?_⟩)))
  have hwb'L : (bytes64 ws').length = wb.length := by
    rw [← hwsB, bytes64_length, bytes64_length, hws'L]
  have hmB : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work (bytes64 ws') ⋆ R) m' := by
    rw [array64_eq_bytes prob ps (by omega), array64_eq_bytes cert cs (by omega),
      array64_eq_bytes work ws' (by omega), hpsB, hcsB] at hm'
    exact hm'
  exact hQ r (bytes64 ws') m' hwb'L hmB fun hr => ⟨ps, hpsB, hvalid hr⟩

/-! ## 5. Profile A (`BitVec 64`) Instance `bv64RpnKit` -/

@[expose] public section

/-- Workspace non-header array bundle for Profile A (`Bv64WorkMem`). -/
public structure Bv64RpnSt where
  pool : List (BitVec 64)
  tmon : List (BitVec 64)
  tcoef : List (BitVec 64)
  tmpMon : List (BitVec 64)
  tmpCoef : List (BitVec 64)
  ix : List (BitVec 64)
  ix2 : List (BitVec 64)

/-- Pure array-length and capacity invariant of `Bv64RpnSt`. -/
public def Bv64RpnMemWf (unit : Nat) (st : Bv64RpnSt) : Prop :=
  st.pool.length = 2 * unit ∧ st.tmon.length = unit ∧ st.tcoef.length = unit ∧
  st.tmpMon.length = unit ∧ st.tmpCoef.length = unit ∧
  st.ix.length = unit ∧ st.ix2.length = unit ∧
  64 ≤ unit ∧ 2048 + 8 * unit < 2 ^ 58

/-- Separating-conjunction tail of `Bv64WorkMem` after `array64 work hdr`. -/
public def Bv64RpnWorkTail (work : BitVec 64) (unit : Nat) (st : Bv64RpnSt) : Mem 64 → Prop :=
  array64 (work + BitVec.ofNat 64 (8 * 2048)) st.pool ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 2 * unit))) st.tmon ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) st.tcoef ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) st.tmpMon ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) st.tmpCoef ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) st.ix ⋆
  array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) st.ix2

end

public section

theorem bv64RpnKit_workMem_iff (work : BitVec 64) (unit : Nat) (hdr : List (BitVec 64))
    (st : Bv64RpnSt) (m : Mem 64) :
    Bv64WorkMem work unit hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2 m ↔
      hdr.length = 2048 ∧ Bv64RpnMemWf unit st ∧
        (array64 work hdr ⋆ Bv64RpnWorkTail work unit st) m :=
  ⟨fun h => ⟨h.1, ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩,
      sep_cast h.2.2.2.2.2.2.2.2.2.2 (by unfold Bv64RpnWorkTail; ac_rfl)⟩,
   fun ⟨h1, hm, hs⟩ => ⟨h1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
      hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2,
      sep_cast hs (by unfold Bv64RpnWorkTail; ac_rfl)⟩⟩

theorem bv64RpnKit_stateWf_stacks {unit : Nat} {hdr : List (BitVec 64)} {st : Bv64RpnSt}
    (hwf : Bv64StateWf unit hdr st.pool st.tmon st.tcoef) : CrpHdrStacksWf hdr :=
  ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
   hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2⟩

theorem bv64RpnKit_stateWf_of_hdr_core {unit : Nat} {hdr hdr' : List (BitVec 64)} {st : Bv64RpnSt}
    (hwf : Bv64StateWf unit hdr st.pool st.tmon st.tcoef)
    (h0 : hdr'.getD 0 0#64 = hdr.getD 0 0#64)
    (h1 : hdr'.getD 1 0#64 = hdr.getD 1 0#64)
    (_h7 : hdr'.getD 7 0#64 = hdr.getD 7 0#64)
    (hst : CrpHdrStacksWf hdr') : Bv64StateWf unit hdr' st.pool st.tmon st.tcoef :=
  ⟨by rw [h0]; exact hwf.1, by rw [h0]; exact hwf.2.1, hwf.2.2.1,
   by rw [h1]; exact hwf.2.2.2.1, hst.1, hst.2.1, hst.2.2.1,
   fun k hk => by rw [h0]; rw [h1] at hk; exact hwf.2.2.2.2.2.2.2.1 k hk,
   hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩

theorem bv64RpnKit_extends_hdr_eq {h0 : List (BitVec 64)} {s0 : Bv64RpnSt}
    {h1 h2 : List (BitVec 64)} {s1 : Bv64RpnSt}
    (e1 : Bv64Extends h0 s0.pool s0.tmon s0.tcoef h1 s1.pool s1.tmon s1.tcoef)
    (hg : ∀ u, u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 7 ∨ 256 ≤ u →
      h2.getD u 0#64 = h1.getD u 0#64) :
    Bv64Extends h0 s0.pool s0.tmon s0.tcoef h2 s1.pool s1.tmon s1.tcoef :=
  ⟨by rw [hg 0 (by decide)]; exact e1.1, by rw [hg 1 (by decide)]; exact e1.2.1,
   e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2.1,
   by rw [hg 3 (by decide)]; exact e1.2.2.2.2.2.1,
   by rw [hg 4 (by decide)]; exact e1.2.2.2.2.2.2.1,
   fun h hh => by
     rw [hg (256 + h) (by omega), hg (512 + h) (by omega)]
     exact e1.2.2.2.2.2.2.2.1 h hh,
   fun t ht => by
     rw [hg (768 + t) (by omega), hg (1280 + t) (by omega)]
     exact e1.2.2.2.2.2.2.2.2 t ht⟩

theorem bv64RpnKit_extends_step_grow {h0 h1 : List (BitVec 64)} {st : Bv64RpnSt}
    (e0 : h1.getD 0 0#64 = h0.getD 0 0#64) (e1 : h1.getD 1 0#64 = h0.getD 1 0#64)
    (e3 : h1.getD 3 0#64 = h0.getD 3 0#64) (_e7 : h1.getD 7 0#64 = h0.getD 7 0#64)
    (e4 : (h0.getD 4 0#64).toNat ≤ (h1.getD 4 0#64).toNat)
    (hhyp : ∀ h < (h0.getD 3 0#64).toNat,
      h1.getD (256 + h) 0#64 = h0.getD (256 + h) 0#64 ∧
      h1.getD (512 + h) 0#64 = h0.getD (512 + h) 0#64)
    (hstep : ∀ t < (h0.getD 4 0#64).toNat,
      h1.getD (768 + t) 0#64 = h0.getD (768 + t) 0#64 ∧
      h1.getD (1280 + t) 0#64 = h0.getD (1280 + t) 0#64) :
    Bv64Extends h0 st.pool st.tmon st.tcoef h1 st.pool st.tmon st.tcoef :=
  ⟨by rw [e0]; exact Nat.le_refl _, by rw [e1]; exact Nat.le_refl _,
   rfl, rfl, rfl, e3, e4, hhyp, hstep⟩

theorem bv64RpnKit_sliceDen_zero (ctx : Context (BitVec 64)) (st : Bv64RpnSt) (base : Nat) :
    polyDenA ctx st.pool (polySlice st.tmon st.tcoef base 0) = 0#64 := by
  rw [polySlice_zero]; rfl

end

@[expose] public section

/-- `CrpRpnKit` specialization for Profile A (`BitVec 64`). -/
public noncomputable abbrev bv64RpnKit : CrpRpnKit.{0} where
  Idx := PUnit
  RingOf := fun _ => BitVec 64
  instRing := fun _ => inferInstance
  St := Bv64RpnSt
  WorkMem := fun work unit hdr st =>
    Bv64WorkMem work unit hdr st.pool st.tmon st.tcoef st.tmpMon st.tmpCoef st.ix st.ix2
  WorkTail := Bv64RpnWorkTail
  MemWf := Bv64RpnMemWf
  StateWf := fun unit hdr st => Bv64StateWf unit hdr st.pool st.tmon st.tcoef
  Extends := fun hdr st hdr' st' =>
    Bv64Extends hdr st.pool st.tmon st.tcoef hdr' st'.pool st'.tmon st'.tcoef
  sliceDen := fun _ ctx st base len => polyDenA ctx st.pool (polySlice st.tmon st.tcoef base len)
  workMem_iff := bv64RpnKit_workMem_iff
  stateWf_stacks := bv64RpnKit_stateWf_stacks
  stateWf_of_hdr_core := bv64RpnKit_stateWf_of_hdr_core
  extends_refl := fun hdr st => bv64Extends_refl hdr st.pool st.tmon st.tcoef
  extends_trans := fun e1 e2 => bv64Extends_trans e1 e2
  extends_hdr_eq := bv64RpnKit_extends_hdr_eq
  extends_step_grow := bv64RpnKit_extends_step_grow
  extends_ttop_nh := fun e1 => ⟨e1.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.1⟩
  sliceDen_zero := fun _ => bv64RpnKit_sliceDen_zero
  extends_sliceDen := fun hwf hm0 hm1 hext hwf' hb _ ctx =>
    bv64Extends_polyDenA hwf hm0.1 hm1.1 hm0.2.1 hm1.2.1 hm0.2.2.1 hm1.2.2.1 hext hwf' hb ctx

end

public section

public theorem bv64RpnKit_ideal_iff (hdr : List (BitVec 64)) (st : Bv64RpnSt) :
    bv64RpnKit.IdealSound hdr st ↔ Bv64IdealSound hdr st.pool st.tmon st.tcoef :=
  ⟨fun h ctx hhyps => h ⟨⟩ ctx hhyps, fun h _ ctx hhyps => h ctx hhyps⟩

public theorem bv64RpnKit_stkList_eq (ctx : Context (BitVec 64)) (hdr : List (BitVec 64))
    (st : Bv64RpnSt) :
    ∀ s, bv64RpnKit.stkList ⟨⟩ ctx hdr st s = bv64StkList ctx hdr st.pool st.tmon st.tcoef s
  | 0 => rfl
  | s + 1 => congrArg (bv64StkDen ctx hdr st.pool st.tmon st.tcoef s :: ·)
      (bv64RpnKit_stkList_eq ctx hdr st s)

theorem bv64_has_mulSlices {Γ : Env} (hMul : Γ.Has "crp_bv64_mul_slices" bv64MulSlicesSpec) :
    Γ.Has "crp_bv64_mul_slices" bv64RpnKit.mulSlicesSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hab, hbb, hQ⟩
  refine hMul xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, hm, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal, hab, hbb,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, h10, h56, hden⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk, h10, h56,
    fun _ ctx => hden ctx⟩

theorem bv64_has_opAddSub {Γ : Env} (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec) :
    Γ.Has "crp_bv64_op_addsub" bv64RpnKit.opAddSubSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  refine hAdd xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, hm, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
      hQ r hdr' ⟨st.pool, tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hsp2, hwf', hideal', hext', h2, h4, hstk, hden⟩ := hpost hr
  exact ⟨hsp2, hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', hext', h2, h4, hstk,
    fun _ ctx => hden ctx⟩

theorem bv64_has_evalStep {Γ : Env} (hStep : Γ.Has "crp_bv64_eval_step" bv64EvalStepSpec) :
    Γ.Has "crp_bv64_eval_step" bv64RpnKit.evalStepSpec := by
  intro xs m Q X ⟨hdr, st, R, hm, hwf, hideal, hQ⟩
  refine hStep xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    R, hm, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun ⟨⟩ (ctx : Context (BitVec 64)) =>
      (bv64RpnKit_stkList_eq ctx hdr' _ _).trans
        (((hrpn h0).2 ctx).trans
          (congrArg (rpnStepK ctx xs.2.2.1.toNat)
            (bv64RpnKit_stkList_eq ctx hdr st _)).symm)⟩⟩

theorem bv64_has_evalRpn {Γ : Env} (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    Γ.Has "crp_bv64_eval_rpn" bv64RpnKit.evalRpnSpec := by
  intro xs m Q X ⟨hdr, st, cs, R, hm, hlen, hcs, hwf, hideal, hQ⟩
  refine hEval xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
    cs, R, hm, hlen, hcs, hwf, (bv64RpnKit_ideal_iff hdr st).mp hideal,
    fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
      hQ r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', hrpn⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mpr hideal', hext', fun h0 =>
    ⟨(hrpn h0).1, fun ⟨⟩ (ctx : Context (BitVec 64)) =>
      (bv64RpnKit_stkList_eq ctx hdr' _ _).trans
        (((hrpn h0).2 ctx).trans
          (congrArg (rpnLoopK ctx xs.2.2.2.1.toNat (wordStream cs))
            (bv64RpnKit_stkList_eq ctx hdr st _)).symm)⟩⟩

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
