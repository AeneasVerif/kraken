/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Proofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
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
      | none => exact Iff.intro (fun ⟨_, hf, _⟩ => nomatch hf) (fun ⟨_, hf, _⟩ => nomatch hf)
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
private theorem closed_renameCalls (ren : Sym → Sym) (Γ : Env) {rs : List Ty}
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
  dsimp only [Func.wp] at hwp ⊢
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

private theorem hdr_core_ne {k u : Nat}
    (hk : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 7 ∧ k < 256)
    (hu : u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 7 ∨ 256 ≤ u) : k ≠ u := by
  rcases hu with rfl | rfl | rfl | rfl | rfl | hge
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2.1
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hk.2.2.2.2.2 hge)

private theorem hdr_core_ge256 {u : Nat} (h : 256 ≤ u) :
    u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 7 ∨ 256 ≤ u :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private theorem le_add_of_le {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

private theorem not_lt_bv0 {v : BitVec 64} {s : Nat} (hv : v = 0#64) (hs : s < v.toNat) :
    False := by
  rw [hv] at hs; exact Nat.not_lt_zero s hs

private theorem lt_two_cases {s : Nat} (h : s < 2) : s = 0 ∨ s = 1 :=
  match s with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl
  | _ + 2 => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _))

private theorem lt_bv2_cases {v : BitVec 64} {s : Nat} (hv : v = 2#64) (hs : s < v.toNat) :
    s = 0 ∨ s = 1 := by
  rw [hv] at hs; exact lt_two_cases hs

private theorem div8_lt58 {a b : Nat} (ha : a = b / 8) (hb : b < 2 ^ 60) : a < 2 ^ 58 :=
  ha ▸ Nat.div_lt_of_lt_mul (Nat.lt_trans hb (by decide))

private theorem mul8_le64_of_lt58 {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))

private theorem bv64_and1_mod2 (e : BitVec 64) : (e &&& 1#64).toNat = e.toNat % 2 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod e.toNat 1

private theorem odd_of_and1_ne (e : BitVec 64) (h : e &&& 1#64 ≠ 0#64) : e.toNat % 2 = 1 :=
  (lt_two_cases (Nat.mod_lt e.toNat (by decide))).resolve_left
    fun hz => h (BitVec.eq_of_toNat_eq ((bv64_and1_mod2 e).trans hz))

private theorem even_of_and1_eq (e : BitVec 64) (h : e &&& 1#64 = 0#64) : e.toNat % 2 = 0 :=
  (bv64_and1_mod2 e).symm.trans (by rw [h]; rfl)

private theorem drop_fit_le {a b n : Nat} (h : a + b ≤ n) : b ≤ n - a :=
  Nat.le_sub_of_add_le' h

private theorem drop_lt59 {a n : Nat} (h : n < 2 ^ 58) : n - a < 2 ^ 59 :=
  Nat.lt_of_le_of_lt (Nat.sub_le n a) (Nat.lt_trans h (by decide))

private theorem succ_lt64_of_lt58 {k n : Nat} (hk : k < n) (hn : n < 2 ^ 58) : k + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hk (Nat.lt_trans hn (by decide))

private theorem prob_rem_fit {pwords pos l : BitVec 64} {n : Nat}
    (hn : n = pwords.toNat) (hpos : pos.toNat < n)
    (hle : l.toNat ≤ (pwords - pos - 1#64).toNat) :
    pos.toNat + 1 + l.toNat ≤ n := by
  have h1 : (pwords - pos).toNat = n - pos.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hn ▸ Nat.le_of_lt hpos)), hn]
  have h2 : (pwords - pos - 1#64).toNat = n - pos.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; exact Nat.sub_pos_of_lt hpos)), h1]
    rfl
  rw [h2, Nat.sub_sub] at hle
  have hadd := Nat.add_le_add_left hle (pos.toNat + 1)
  rwa [Nat.add_sub_of_le (Nat.succ_le_of_lt hpos)] at hadd

private theorem prob_pos_add_toNat {pos l : BitVec 64} {n : Nat}
    (h58 : n < 2 ^ 58) (hfit : pos.toNat + 1 + l.toNat ≤ n) :
    (pos + 1#64 + l).toNat = pos.toNat + 1 + l.toNat := by
  have h64 : pos.toNat + 1 + l.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hfit (Nat.lt_trans h58 (by decide))
  have hp1 : (pos + 1#64).toNat = pos.toNat + 1 :=
    bv64_add1_toNat pos (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h64)
  rw [bv64_add_toNat (pos + 1#64) l (hp1.symm ▸ h64), hp1]

private theorem sep8_pack {A B C D E F G H : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H)) m := by fperm h

private theorem sep8_unpack {A B C D E F G H : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H) m := by fperm h

private theorem wp_hdr_load {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) {k : Val i64 → Expr Val Cont rs}
    (hL : hdr.length = 2048) (hi : i < 2048) (hm : (array64 work hdr ⋆ R) m)
    (hk : wp Γ Q X (k (hdr.getD i 0#64)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm i, .imm 8, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var work, .var p.1, ())) fun a =>
        .load i64 (.var a.1) k) m := by
  have hi' := hdr2048_lt hL hi
  exact wp_mul_add (wp_load_array64 (i := i) (addr_mul8_imm work i) hi' hm
    (by rw [bv64_getElem_getD0 hdr hi' rfl]; exact hk))

private theorem wp_hdr_store_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work v : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) {k : Expr Val Cont rs}
    (hL : hdr.length = 2048) (hi : i < 2048) (hm : (array64 work hdr ⋆ R) m)
    (hk : ∀ m', (hdr.set i v).length = 2048 → (array64 work (hdr.set i v) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm i, .imm 8, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var work, .var p.1, ())) fun a =>
        .store (t := i64) (.var v) (.var a.1) k) m :=
  wp_mul_add (wp_store_array64 (i := i) (addr_mul8_imm work i) (hdr2048_lt hL hi) hm
    fun m' hm' => hk m' (len_set hL) hm')

private theorem wp_hdr_store_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    (i : Nat) (val : BitVec 64) {k : Expr Val Cont rs}
    (hL : hdr.length = 2048) (hi : i < 2048) (hm : (array64 work hdr ⋆ R) m)
    (hk : ∀ m', (hdr.set i val).length = 2048 → (array64 work (hdr.set i val) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm i, .imm 8, ())) fun p =>
      .let_ (Op.mk (.add i64) (.var work, .var p.1, ())) fun a =>
        .store (t := i64) (.imm val) (.var a.1) k) m :=
  wp_mul_add (wp_store_array64 (i := i) (addr_mul8_imm work i) (hdr2048_lt hL hi) hm
    fun m' hm' => hk m' (len_set hL) hm')

private theorem wp_hdr_copy {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {work : BitVec 64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    (dst src : Nat) {k : Expr Val Cont rs}
    (hL : hdr.length = 2048) (hd : dst < 2048) (hs : src < 2048) (hm : (array64 work hdr ⋆ R) m)
    (hk : ∀ m', (hdr.set dst (hdr.getD src 0#64)).length = 2048 →
      (array64 work (hdr.set dst (hdr.getD src 0#64)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm dst, .imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var work, .var p1.1, ())) fun a1 =>
        .let_ (Op.mk (.mul i64) (.imm src, .imm 8, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (.var work, .var p2.1, ())) fun a2 =>
            .load i64 (.var a2.1) fun v => .store (t := i64) (.var v) (.var a1.1) k) m := by
  have hs' := hdr2048_lt hL hs; have hd' := hdr2048_lt hL hd
  exact wp_mul_add (wp_mul_add (wp_load_array64 (i := src) (addr_mul8_imm work src) hs' hm
    (wp_store_array64 (i := dst) (addr_mul8_imm work dst) hd' hm fun m' hm' =>
      hk m' (len_set hL) (by rw [bv64_getElem_getD0 hdr hs' rfl] at hm'; exact hm'))))

namespace CrpRpnKit

/-! ## 3. Shared Pure Workspace & State-Transition Lemmas -/

private theorem kit_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by fperm h

private theorem kit_sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by fperm h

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

private theorem kit_sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by fperm h

private theorem kit_sep_take_drop_inv2 {W P1 P2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ P2 ⋆ (P1 ⋆ R)) m) : (W ⋆ (P1 ⋆ P2) ⋆ R) m := by fperm h

private theorem kit_sep_take_drop_l {W P1 P2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P1 ⋆ P2) ⋆ R) m) : (W ⋆ P2 ⋆ (P1 ⋆ R)) m := by fperm h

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
  have hg2 : hdr'.getD 2 0#64 = 0#64 := bv64_getD_set_self _ _ _ (hdr2048_lt hhL (by decide))
  have hgOth : ∀ u, u ≠ 2 → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    bv64_getD_set_ne _ _ _ _ (Ne.symm hu)
  have hg0 := hgOth 0 (by decide)
  have hg1 := hgOth 1 (by decide)
  have hg3 := hgOth 3 (by decide)
  have hg4 := hgOth 4 (by decide)
  have hg7 := hgOth 7 (by decide)
  have hge256 : ∀ u, 256 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    hgOth u (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hu))
  have hst := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf hg0 hg1 hg7
      ⟨by rw [hg2]; decide, by rw [hg3]; exact hst.2.1, by rw [hg4]; exact hst.2.2.1,
       fun s hs => (not_lt_bv0 hg2 hs).elim,
       fun h hh => by
         rw [hg3] at hh
         rw [hge256 (256 + h) (Nat.le_add_right 256 h),
           hge256 (512 + h) (le_add_of_le (by decide)), hg1]
         exact hst.2.2.2.2.1 h hh,
       fun t ht => by
         rw [hg4] at ht
         rw [hge256 (768 + t) (le_add_of_le (by decide)),
           hge256 (1280 + t) (le_add_of_le (by decide)), hg1]
         exact hst.2.2.2.2.2 t ht⟩
  have hhyp : ∀ h < (hdr.getD 3 0#64).toNat, ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
      K.hypDen i ctx hdr' st h = K.hypDen i ctx hdr st h := fun h _ _ _ => by
    unfold hypDen
    rw [hge256 (256 + h) (Nat.le_add_right 256 h), hge256 (512 + h) (le_add_of_le (by decide))]
  have hideal' : K.IdealSound hdr' st := fun i ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0 := fun h hh => by
      rw [← hhyp h hh i ctx]; exact hhyps h (hg3.symm ▸ hh)
    refine ⟨fun s hs => (not_lt_bv0 hg2 hs).elim, fun t ht => ?_⟩
    rw [hg4] at ht; unfold stepDen
    rw [hge256 (768 + t) (le_add_of_le (by decide)), hge256 (1280 + t) (le_add_of_le (by decide))]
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
  have hs7 := hdr_set7_sub2_slots (hdr1 := hdr) (v1 := b1) (v2 := len1) (v3 := id1) (v4 := b0)
    (v5 := len0) (v6 := id0) hhL
  have hg0 := hs7.1.1; have hg3 := hs7.1.2.1; have hg4 := hs7.1.2.2.1
  have hgHyp := hs7.1.2.2.2.1; have hgStp := hs7.1.2.2.2.2
  have hg1 := hs7.2.1; have hg2 := hs7.2.2.1; have hg7 := hs7.2.2.2.1
  have hg64 := hs7.2.2.2.2.1; have hg128 := hs7.2.2.2.2.2.1; have hg192 := hs7.2.2.2.2.2.2.1
  have hg65 := hs7.2.2.2.2.2.2.2.1; have hg129 := hs7.2.2.2.2.2.2.2.2.1
  have hg193 := hs7.2.2.2.2.2.2.2.2.2
  have hst := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf hg0 hg1 hg7
      ⟨by rw [hg2]; decide, by rw [hg3]; exact hst.2.1, by rw [hg4]; exact hst.2.2.1,
       fun s hs => by
         rw [hg1]
         rcases lt_bv2_cases hg2 hs with rfl | rfl
         · rw [hg64, hg128, hg192]; exact ⟨hb0, hi0⟩
         · rw [hg65, hg129, hg193]; exact ⟨hb1, hi1⟩,
       fun h hh => by
         rw [hg3] at hh; rw [(hgHyp h).1, (hgHyp h).2, hg1]; exact hst.2.2.2.2.1 h hh,
       fun t ht => by
         rw [hg4] at ht; rw [(hgStp t).1, (hgStp t).2, hg1]; exact hst.2.2.2.2.2 t ht⟩
  have hideal' : K.IdealSound hdr' st := fun i ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0 := fun h hh => by
      have h1 := hhyps h (hg3.symm ▸ hh)
      unfold hypDen at h1 ⊢; rwa [(hgHyp h).1, (hgHyp h).2] at h1
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rcases lt_bv2_cases hg2 hs with rfl | rfl
      · unfold stkDen; rw [hg192] at hid; rw [hg64, hg128]; exact hs0 i ctx h0 hid
      · unfold stkDen; rw [hg193] at hid; rw [hg65, hg129]; exact hs1 i ctx h0 hid
    · rw [hg4] at ht; unfold stepDen
      rw [(hgStp t).1, (hgStp t).2]; exact (hideal i ctx h0).2 t ht
  exact ⟨hwf', hideal', hg2, hg3,
    fun _ _ => by unfold stkDen; rw [hg64, hg128],
    fun _ _ => by unfold stkDen; rw [hg65, hg129]⟩

private theorem extends_set2 (K : CrpRpnKit) {h0 h1 : List (BitVec 64)} {s0 s1 : K.St}
    (e1 : K.Extends h0 s0 h1 s1) (v : BitVec 64) :
    K.Extends h0 s0 (h1.set 2 v) s1 :=
  K.extends_hdr_eq e1 fun _ hu => bv64_getD_set_ne _ _ _ _ (hdr_core_ne (by decide) hu)

private theorem extends_sub2 (K : CrpRpnKit) {h0 h1 : List (BitVec 64)} {s0 s1 : K.St}
    {b0 len0 b1 len1 id0 id1 : BitVec 64} (e1 : K.Extends h0 s0 h1 s1) :
    K.Extends h0 s0
      (((((((h1.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
        192 id0).set 2 2#64) s1 :=
  K.extends_hdr_eq e1 fun _ hu =>
    (bv64_getD_set_ne _ _ _ _ (hdr_core_ne (by decide) hu)).trans <|
    (bv64_getD_set_ne _ _ _ _ (hdr_core_ne (by decide) hu)).trans <|
    (bv64_getD_set_ne _ _ _ _ (hdr_core_ne (by decide) hu)).trans <|
    (bv64_getD_set_ne _ _ _ _ (hdr_core_ne (by decide) hu)).trans <|
    (bv64_getD_set_ne _ _ _ _ (hdr_core_ne (by decide) hu)).trans <|
    (bv64_getD_set_ne _ _ _ _ (hdr_core_ne (by decide) hu)).trans <|
    bv64_getD_set_ne _ _ _ _ (hdr_core_ne (by decide) hu)

private theorem pow_update_pair (K : CrpRpnKit) {unit : Nat}
    {hdr hdr' : List (BitVec 64)} {st : K.St} {i1 i2 : Nat}
    (hhL : hdr.length = 2048) (hwf : K.StateWf unit hdr st) (hideal : K.IdealSound hdr st)
    (hi1 : i1 = 10 ∨ i1 = 12) (hi2 : i2 = i1 + 1)
    (hhdr' : hdr' = (hdr.set i1 (hdr.getD 5 0#64)).set i2 (hdr.getD 6 0#64)) :
    K.StateWf unit hdr' st ∧ K.IdealSound hdr' st ∧ K.Extends hdr st hdr' st ∧
    hdr'.getD i1 0#64 = hdr.getD 5 0#64 ∧ hdr'.getD i2 0#64 = hdr.getD 6 0#64 ∧
    (∀ u, u ≠ i1 → u ≠ i2 → hdr'.getD u 0#64 = hdr.getD u 0#64) := by
  subst hi2
  have hi1Lo : 10 ≤ i1 := by rcases hi1 with rfl | rfl <;> decide
  have hi1Hi : i1 ≤ 12 := by rcases hi1 with rfl | rfl <;> decide
  have hgOth : ∀ u, u ≠ i1 → u ≠ i1 + 1 → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u h1 h2 => by
    rw [hhdr', bv64_getD_set_ne _ _ _ _ (Ne.symm h2), bv64_getD_set_ne _ _ _ _ (Ne.symm h1)]
  have hlt10 : ∀ u < 10, hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    hgOth u (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu hi1Lo))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu (Nat.le_trans hi1Lo (Nat.le_succ _))))
  have hge14 : ∀ u, 14 ≤ u → hdr'.getD u 0#64 = hdr.getD u 0#64 := fun u hu =>
    hgOth u (Nat.ne_of_gt (Nat.lt_of_le_of_lt hi1Hi (Nat.lt_of_lt_of_le (by decide) hu)))
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.succ_le_succ hi1Hi) hu))
  have hg1 := hlt10 1 (by decide)
  have hg2 := hlt10 2 (by decide)
  have hg3 := hlt10 3 (by decide)
  have hg4 := hlt10 4 (by decide)
  have hst := K.stateWf_stacks hwf
  have hwf' : K.StateWf unit hdr' st :=
    K.stateWf_of_hdr_core hwf (hlt10 0 (by decide)) hg1 (hlt10 7 (by decide))
      ⟨by rw [hg2]; exact hst.1, by rw [hg3]; exact hst.2.1, by rw [hg4]; exact hst.2.2.1,
       fun s hs => by
         rw [hg2] at hs
         rw [hge14 _ (le_add_of_le (by decide)), hge14 _ (le_add_of_le (by decide)),
           hge14 _ (le_add_of_le (by decide)), hg1]
         exact hst.2.2.2.1 s hs,
       fun h hh => by
         rw [hg3] at hh
         rw [hge14 _ (le_add_of_le (by decide)), hge14 _ (le_add_of_le (by decide)), hg1]
         exact hst.2.2.2.2.1 h hh,
       fun t ht => by
         rw [hg4] at ht
         rw [hge14 _ (le_add_of_le (by decide)), hge14 _ (le_add_of_le (by decide)), hg1]
         exact hst.2.2.2.2.2 t ht⟩
  have hideal' : K.IdealSound hdr' st := fun i ctx hhyps => by
    have h0 : ∀ h < (hdr.getD 3 0#64).toNat, K.hypDen i ctx hdr st h = 0 := fun h hh => by
      have h1 := hhyps h (hg3.symm ▸ hh)
      unfold hypDen at h1 ⊢
      rwa [hge14 _ (le_add_of_le (by decide)), hge14 _ (le_add_of_le (by decide))] at h1
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs; rw [hge14 _ (le_add_of_le (by decide))] at hid; unfold stkDen
      rw [hge14 _ (le_add_of_le (by decide)), hge14 _ (le_add_of_le (by decide))]
      exact (hideal i ctx h0).1 s hs hid
    · rw [hg4] at ht; unfold stepDen
      rw [hge14 _ (le_add_of_le (by decide)), hge14 _ (le_add_of_le (by decide))]
      exact (hideal i ctx h0).2 t ht
  refine ⟨hwf', hideal', K.extends_hdr_eq (K.extends_refl hdr st) fun u hu => ?_, ?_, ?_, hgOth⟩
  · rcases hu with rfl | rfl | rfl | rfl | rfl | hge
    · exact hlt10 0 (by decide)
    · exact hg1
    · exact hg3
    · exact hg4
    · exact hlt10 7 (by decide)
    · exact hge14 u (Nat.le_trans (by decide) hge)
  · rw [hhdr', bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.lt_succ_self i1)),
      bv64_getD_set_self _ _ _ (hhL ▸ Nat.lt_of_le_of_lt hi1Hi (by decide))]
  · rw [hhdr', bv64_getD_set_self _ _ _
      (len_set hhL ▸ Nat.lt_of_le_of_lt (Nat.succ_le_succ hi1Hi) (by decide))]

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
  have hhiN : (BitVec.ofNat 64 hi).toNat = hi := toNat_ofNat_lt64 (Nat.lt_trans hhiLt (by decide))
  have hhi1 : (BitVec.ofNat 64 hi + 1#64).toNat = hi + 1 := by
    rw [bv64_add_toNat _ 1#64 (hhiN.symm ▸ Nat.lt_trans (Nat.succ_lt_succ hhiLt) (by decide)), hhiN]
    rfl
  have hs4 := hdr_set4_loadHyp_slots (hi := hi) (v1 := hdr1.getD 64 0#64)
    (v2 := hdr1.getD 128 0#64) (v3 := BitVec.ofNat 64 hi + 1#64) hh1L hhiLt
  rw [← hhdr'] at hs4
  have hg0 := hs4.1; have hg1 := hs4.2.1; have hg2 := hs4.2.2.1; have hg3 := hs4.2.2.2.1
  have hg4 := hs4.2.2.2.2.1; have hg7 := hs4.2.2.2.2.2.1
  have hgHB := hs4.2.2.2.2.2.2.1; have hgHL := hs4.2.2.2.2.2.2.2.1
  have hgHyp := hs4.2.2.2.2.2.2.2.2.1
  have hst1 := K.stateWf_stacks hwf1
  have hg40 : hdr'.getD 4 0#64 = 0#64 := hg4.trans hns1
  have hwf' : K.StateWf unit hdr' st1 :=
    K.stateWf_of_hdr_core hwf1 hg0 hg1 hg7
      ⟨by rw [hg2]; decide, by rw [hg3, hhi1]; exact Nat.succ_le_of_lt hhiLt,
       by rw [hg40]; decide,
       fun s hs => (not_lt_bv0 hg2 hs).elim,
       fun h hh => by
         rw [hg3, hhi1] at hh; rw [hg1]
         by_cases hlt : h < hi
         · have hpair := hgHyp h hlt; rw [hpair.1, hpair.2]
           exact hst1.2.2.2.2.1 h (by rw [hnh1, hnh0]; exact hlt)
         · have hhe : h = hi := eq_of_lt_succ_not_lt hh hlt
           subst hhe; rw [hgHB, hgHL]
           exact (hst1.2.2.2.1 0 (by rw [hsp1]; decide)).1,
       fun t ht => (not_lt_bv0 hg40 ht).elim⟩
  have hideal' : K.IdealSound hdr' st1 := fun _ _ _ =>
    ⟨fun s hs => (not_lt_bv0 hg2 hs).elim,
     fun t ht => (not_lt_bv0 hg40 ht).elim⟩
  refine ⟨hwf', hideal', hg2, hg3, hg40, fun h hh i ctx => ?_,
    fun i ctx => by unfold hypDen stkDen; rw [hgHB, hgHL]⟩
  unfold hypDen
  have hpair := hgHyp h hh; rw [hpair.1, hpair.2]
  exact K.extends_hypDen hwf hm0 hm1 hext1 hwf1 (hnh0.symm ▸ hh) i ctx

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
  have hbL : base.length = 2048 := len_set (len_set (len_set hh1L))
  have hnoop : ∀ k < 2048, k ≠ 65 → k ≠ 129 → k ≠ 193 → base.set k (hdr1.getD k 0#64) = base :=
    fun k hk h1 h2 h3 => by
      have hg : base.getD k 0#64 = hdr1.getD k 0#64 :=
        (bv64_getD_set_ne _ _ _ _ (Ne.symm h3)).trans <|
        (bv64_getD_set_ne _ _ _ _ (Ne.symm h2)).trans <|
        bv64_getD_set_ne _ _ _ _ (Ne.symm h1)
      rw [← hg, hdr_set_noop base k (hbL ▸ hk)]
  change base.set 2 2#64 = (((base.set 64 _).set 128 _).set 192 _).set 2 2#64
  rw [hnoop 64 (by decide) (by decide) (by decide) (by decide),
    hnoop 128 (by decide) (by decide) (by decide) (by decide),
    hnoop 192 (by decide) (by decide) (by decide) (by decide)]

private theorem crp_rpnLoopK_step_drop {α : Type} [Ring α] (ctx : Context α)
    (cs : List (BitVec 64)) (pc len : Nat) (hlt : pc < len) (hlen : len ≤ cs.length)
    (stk : List α) :
    rpnLoopK ctx (len - pc) (wordStream (cs.drop pc)) stk =
      rpnLoopK ctx (len - (pc + 1)) (wordStream (cs.drop (pc + 1)))
        (rpnStepK ctx (cs[pc]'(Nat.lt_of_lt_of_le hlt hlen)).toNat stk) := by
  have hsub : len - pc = (len - (pc + 1)) + 1 :=
    (Nat.sub_sub len pc 1 ▸ Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)).symm
  rw [hsub]
  change rpnLoopK ctx (len - (pc + 1)) (next64 (wordStream (cs.drop pc)))
      (rpnStepK ctx (low64 (wordStream (cs.drop pc))) stk) = _
  rw [List.drop_eq_getElem_cons (Nat.lt_of_lt_of_le hlt hlen),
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
    rw [K.extends_hypDen hwfR hm0 hm1 hext1 hwf1 (hnhR.symm ▸ hh) i ctx, hhypR h hh i ctx]
    exact hhyps0 h hh
  have hcert0 : K.stkDen i ctx hdr1 st1 0 = 0 :=
    (hideal1 i ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1
  have hdf := hsubFDen i ctx
  rw [hspS, ite_eq_left (by decide)] at hdf
  change K.stkDen i ctx hdr2 st2 0 = K.stkDen i ctx pk4 st1 0 - K.stkDen i ctx pk4 st1 1 at hdf
  have hz2 : K.stkDen i ctx hdr2 st2 0 = 0 := by
    unfold stkDen; rw [hlen0]; exact K.sliceDen_zero i ctx st2 _
  rw [hz2, hstkS0 i ctx, hstkS1 i ctx] at hdf
  have hc0' : K.sliceDen i ctx st1 (hdr1.getD 64 0#64).toNat (hdr1.getD 128 0#64).toNat = 0 :=
    hcert0
  rw [hc0'] at hdf
  have hg0 : K.sliceDen i ctx st1 (hdr0.getD 64 0#64).toNat (hdr0.getD 128 0#64).toNat = 0 :=
    (crp_eq_of_sub_eq_zero hdf.symm).symm
  have hb0 : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤ (pkR.getD 1 0#64).toNat := by
    rw [hpkR', bv64_getD_set_ne _ _ _ _ (by decide)]
    exact ((K.stateWf_stacks hwf0).2.2.2.1 0 (by rw [hsp0]; decide)).1
  rwa [K.extends_sliceDen hwfR hm0 hm1 hext1 hwf1 hb0 i ctx] at hg0

end CrpRpnKit

/-! ## 4. Shared Opaque Head-Stepping WP Helpers -/

public section

private theorem kit_wp_step_and1_i64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val &&& 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (a, .imm 1, ())) k) m := by
  rw [wp_let_and_eq]; dsimp only [lift2, i64, Arg.val]; exact hk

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

theorem kit_call_step_ret {Γ : Env} {as : List Ty} {f : Sym} {S : Spec as [i64]}
    (hHas : Γ.Has f S) (vs : Tup Val as) {args : Tup (Arg Val) as} {hint : InlineHint}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hS : S vs m Q X) (hv : vals args = vs := by rfl) :
    wp Γ Q X (.call f args (fun (r : Tup Val [i64]) => .ret (.var r.1, ())) hint) m :=
  ⟨_, X, hHas _ _ _ _ (hv.symm ▸ hS), fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem kit_addr_add_c_mul8 (p : BitVec 64) (c : Nat) (x : BitVec 64)
    (hc : c ≤ 1536) (hx : x.toNat < 1024) :
    p + (BitVec.ofNat 64 c + x) * 8#64 = p + BitVec.ofNat 64 (8 * (c + x.toNat)) := by
  have hadd : (BitVec.ofNat 64 c + x).toNat = c + x.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_le_of_lt hc hx) (by decide))]
  exact Common.addr_mul8 p _ _ hadd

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

private theorem stkDen0_of_rpn (K : CrpRpnKit) {i : K.Idx} {ctx : Context (K.RingOf i)}
    {hdr0 hdr1 : List (BitVec 64)} {st0 st1 : K.St} {n r : Nat}
    (hsp0 : hdr0.getD 2 0#64 = 0#64) (hsp1 : hdr1.getD 2 0#64 = 1#64)
    (hs : K.stkList i ctx hdr1 st1 (hdr1.getD 2 0#64).toNat =
      rpnLoopK ctx n r (K.stkList i ctx hdr0 st0 (hdr0.getD 2 0#64).toNat)) :
    K.stkDen i ctx hdr1 st1 0 = denoteExprK ctx n r := by
  rw [hsp1, hsp0] at hs; unfold denoteExprK
  change [K.stkDen i ctx hdr1 st1 0] = rpnLoopK ctx n r [] at hs; rw [← hs]

/-- Shared WP proof for `crp_{bv64,int}_pow_step`. -/
public theorem pow_step_wp (K : CrpRpnKit) (Γ : Env)
    (hMul : Γ.Has "crp_bv64_mul_slices" K.mulSlicesSpec) :
    ∀ xs m Q X, K.powStepSpec xs m Q X → Func.wp Γ crp_bv64_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X hSpec
  refine hSpec.elim fun hdr hSpec => hSpec.elim fun st hSpec => hSpec.elim fun R hSpec => ?_
  have hm := hSpec.1; have hwf := hSpec.2.1; have hideal := hSpec.2.2.1
  have hePos := hSpec.2.2.2.1; have hrBnd := hSpec.2.2.2.2.1; have hcBnd := hSpec.2.2.2.2.2.1
  have hQ' : KitPowStepQ K work unit e hdr st R Q := hSpec.2.2.2.2.2.2; clear hSpec
  have hSH := K.splitHdr hm
  refine hSH.2.2.elim fun Rhdr hRh => ?_
  dsimp only [Func.wp, crp_bv64_pow_step_body, op1, op2]
  refine wp_join_group (ts := []) (KitPowJoin1 K work unit e hdr st R)
    (fun _ () mJ hJ => ?_) (fun J1 hJ1 => ?_)
  · refine hJ.elim fun hdrJ hJ => hJ.elim fun stJ hJ => ?_
    have hwmJ := hJ.1; have hwfJ := hJ.2.1; have hidealJ := hJ.2.2.1
    have hextJ := hJ.2.2.2.1; have hspJ := hJ.2.2.2.2.1; have hnsJ := hJ.2.2.2.2.2.1
    have hstkJ := hJ.2.2.2.2.2.2.1; have hrBndJ := hJ.2.2.2.2.2.2.2.1
    have hcBndJ := hJ.2.2.2.2.2.2.2.2.1; have hdenJ := hJ.2.2.2.2.2.2.2.2.2; clear hJ
    have hSJ := K.splitHdr hwmJ
    refine hSJ.2.2.elim fun RhJ hRhJ => ?_
    clear hm hRh hSH
    refine wp_join_group (ts := []) (KitPowJoin2 K work unit e hdr st R)
      (fun _ () mF hF => hF.elim fun hdrF hF => hF.elim fun stF hF =>
        hQ' 1#64 hdrF stF mF hF.1 fun _ => hF.2) (fun J2 hJ2 => ?_)
    refine wp_jnz_ugt (fun _ => ?_) fun hcLe1 => ?_
    · refine wp_hdr_load 12 hSJ.1 (by decide) hRhJ.1
        (wp_hdr_load 13 hSJ.1 (by decide) hRhJ.1 ?_)
      refine call_step_vs hMul
        (work, unit, hdrJ.getD 12 0#64, hdrJ.getD 13 0#64,
          hdrJ.getD 12 0#64, hdrJ.getD 13 0#64, ())
        ⟨hdrJ, stJ, R, hwmJ, hwfJ, hidealJ, hcBndJ, hcBndJ,
         fun r2 hdr3 st3 mem3 hm3 hmul2 => ?_⟩
      refine wp_jnz_eq (fun _ => hQ' 0#64 hdr3 st3 mem3 hm3 (fun h => (h rfl).elim))
        fun hr2Ne => ?_
      have hm2 := hmul2 hr2Ne
      have hS3 := K.splitHdr hm3
      refine hS3.2.2.elim fun Rh3 hRh3 => ?_
      clear hm3 hwmJ hmul2 hr2Ne
      refine wp_hdr_copy 12 5 hS3.1 (by decide) (by decide) hRh3.1 fun m3' hpk3L hm3' => ?_
      refine wp_hdr_copy 13 6 hpk3L (by decide) (by decide) hm3' fun m4 hpk4L hm4 => ?_
      rw [bv64_getD_set_ne _ _ _ _ (by decide)] at hpk4L hm4
      have hwm4 := hRh3.2 _ m4 hpk4L hm4
      have hp4 := K.pow_update_pair hS3.1 hm2.1 hm2.2.1 (Or.inr rfl) rfl rfl
      have hgOth4 := hp4.2.2.2.2.2
      have h10_13_3 := hm2.2.2.2.2.2.2.1
      have htt3 := (K.extends_ttop_nh hm2.2.2.1).1
      refine hJ2 () m4 ⟨_, st3, hwm4, hp4.1, hp4.2.1,
        K.extends_trans (K.extends_trans hextJ hm2.2.2.1) hp4.2.2.1,
        by rw [hgOth4 2 (by decide) (by decide), hm2.2.2.2.1, hspJ],
        by rw [hgOth4 4 (by decide) (by decide), hm2.2.2.2.2.1, hnsJ],
        fun s hs => by
          have hsJ : s < (hdrJ.getD 2 0#64).toNat := hspJ.symm ▸ hs
          have h3 := hm2.2.2.2.2.2.1 s hsJ; have hj := hstkJ s hs
          exact ⟨by rw [hgOth4 (64 + s) (add_ne_of_lt (by decide)) (add_ne_of_lt (by decide)),
              h3.1, hj.1],
            by rw [hgOth4 (128 + s) (add_ne_of_lt (by decide)) (add_ne_of_lt (by decide)),
              h3.2.1, hj.2.1],
            by rw [hgOth4 (192 + s) (add_ne_of_lt (by decide)) (add_ne_of_lt (by decide)),
              h3.2.2, hj.2.2]⟩,
        by rw [hgOth4 10 (by decide) (by decide), hgOth4 11 (by decide) (by decide),
            hgOth4 1 (by decide) (by decide), h10_13_3 10 (by decide) (by decide),
            h10_13_3 11 (by decide) (by decide)]; exact Nat.le_trans hrBndJ htt3,
        by rw [hp4.2.2.2.1, hp4.2.2.2.2.1, hgOth4 1 (by decide) (by decide)]
           exact hm2.2.2.2.2.2.2.2.1,
        fun i ctx => ?_⟩
      rw [hgOth4 10 (by decide) (by decide), hgOth4 11 (by decide) (by decide),
        h10_13_3 10 (by decide) (by decide), h10_13_3 11 (by decide) (by decide),
        K.extends_sliceDen hwfJ hSJ.2.1 hS3.2.1 hm2.2.2.1 hm2.1 hrBndJ i ctx,
        (hdenJ i ctx).1, hp4.2.2.2.1, hp4.2.2.2.2.1, hm2.2.2.2.2.2.2.2.2 i ctx, (hdenJ i ctx).2]
      exact pow_sq_mul_step
        (K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat)
        (K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat)
        e.toNat
    · have he1 : e.toNat = 1 := Nat.le_antisymm hcLe1 hePos
      refine hJ2 () mJ ⟨hdrJ, stJ, hwmJ, hwfJ, hidealJ, hextJ, hspJ, hnsJ,
        hstkJ, hrBndJ, hcBndJ, fun i ctx => ?_⟩
      have h1 := (hdenJ i ctx).1
      rw [he1, ite_eq_left rfl] at h1
      rw [he1]; change _ * _ ^ 0 = _ * _ ^ 1
      rw [Semiring.pow_zero, Semiring.mul_one, Semiring.pow_one]; exact h1
  · refine kit_wp_step_and1_i64 (wp_jnz_ne (fun hcOdd => ?_) fun hcEven => ?_)
    · have hodd := odd_of_and1_ne e hcOdd
      refine wp_hdr_load 10 hSH.1 (by decide) hRh.1 (wp_hdr_load 11 hSH.1 (by decide) hRh.1
        (wp_hdr_load 12 hSH.1 (by decide) hRh.1 (wp_hdr_load 13 hSH.1 (by decide) hRh.1 ?_)))
      refine call_step_vs hMul
        (work, unit, hdr.getD 10 0#64, hdr.getD 11 0#64, hdr.getD 12 0#64, hdr.getD 13 0#64, ())
        ⟨hdr, st, R, hm, hwf, hideal, hrBnd, hcBnd, fun r1 hdr1 st1 mem1 hm1 hmul1 => ?_⟩
      refine wp_jnz_eq (fun _ => hQ' 0#64 hdr1 st1 mem1 hm1 (fun h => (h rfl).elim))
        fun hr1Ne => ?_
      have hm1p := hmul1 hr1Ne
      have hS1 := K.splitHdr hm1
      refine hS1.2.2.elim fun Rh1 hRh1 => ?_
      clear hm1 hm hRh hmul1 hr1Ne
      refine wp_hdr_copy 10 5 hS1.1 (by decide) (by decide) hRh1.1 fun m1' hpk1L hm1' => ?_
      refine wp_hdr_copy 11 6 hpk1L (by decide) (by decide) hm1' fun m2 hpk2L hm2 => ?_
      rw [bv64_getD_set_ne _ _ _ _ (by decide)] at hpk2L hm2
      have hwm2 := hRh1.2 _ m2 hpk2L hm2
      have hp2 := K.pow_update_pair hS1.1 hm1p.1 hm1p.2.1 (Or.inl rfl) rfl rfl
      have hgOth2 := hp2.2.2.2.2.2
      have h10_13_1 := hm1p.2.2.2.2.2.2.1
      have htt1 := (K.extends_ttop_nh hm1p.2.2.1).1
      refine hJ1 () m2 ⟨_, st1, hwm2, hp2.1, hp2.2.1, K.extends_trans hm1p.2.2.1 hp2.2.2.1,
        by rw [hgOth2 2 (by decide) (by decide), hm1p.2.2.2.1],
        by rw [hgOth2 4 (by decide) (by decide), hm1p.2.2.2.2.1],
        fun s hs => by
          have h1 := hm1p.2.2.2.2.2.1 s hs
          exact ⟨by rw [hgOth2 (64 + s) (add_ne_of_lt (by decide))
              (add_ne_of_lt (by decide)), h1.1],
            by rw [hgOth2 (128 + s) (add_ne_of_lt (by decide))
              (add_ne_of_lt (by decide)), h1.2.1],
            by rw [hgOth2 (192 + s) (add_ne_of_lt (by decide))
              (add_ne_of_lt (by decide)), h1.2.2]⟩,
        by rw [hp2.2.2.2.1, hp2.2.2.2.2.1, hgOth2 1 (by decide) (by decide)]
           exact hm1p.2.2.2.2.2.2.2.1,
        by rw [hgOth2 12 (by decide) (by decide), hgOth2 13 (by decide) (by decide),
            hgOth2 1 (by decide) (by decide), h10_13_1 12 (by decide) (by decide),
            h10_13_1 13 (by decide) (by decide)]; exact Nat.le_trans hcBnd htt1,
        fun i ctx => ⟨?_, ?_⟩⟩
      · rw [ite_eq_left hodd, hp2.2.2.2.1, hp2.2.2.2.2.1, hm1p.2.2.2.2.2.2.2.2 i ctx]
      · rw [hgOth2 12 (by decide) (by decide), hgOth2 13 (by decide) (by decide),
          h10_13_1 12 (by decide) (by decide), h10_13_1 13 (by decide) (by decide),
          K.extends_sliceDen hwf hSH.2.1 hS1.2.1 hm1p.2.2.1 hm1p.1 hcBnd i ctx]
    · have heven := even_of_and1_eq e hcEven
      exact hJ1 () mem ⟨hdr, st, hRh.2 hdr mem hSH.1 hRh.1, hwf, hideal,
        K.extends_refl hdr st, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, hrBnd, hcBnd,
        fun _ _ => ⟨by rw [ite_eq_right (by rw [heven]; decide)], rfl⟩⟩

private def KitEvalRpnInv (K : CrpRpnKit) (work unit code len allow_cert : BitVec 64)
    (hdr : List (BitVec 64)) (st : K.St) (cs : List (BitVec 64)) (R : Mem 64 → Prop) :
    Tup Val [i64] → Mem 64 → Prop :=
  fun s ml =>
    ∃ (hdr1 : List (BitVec 64)) (st1 : K.St),
      (K.WorkMem work unit.toNat hdr1 st1 ⋆ array64 code cs ⋆ R) ml ∧
      s.1.toNat ≤ len.toNat ∧
      K.StateWf unit.toNat hdr1 st1 ∧ K.IdealSound hdr1 st1 ∧
      K.Extends hdr st hdr1 st1 ∧
      (allow_cert = 0#64 →
        hdr1.getD 4 0#64 = hdr.getD 4 0#64 ∧
        ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
          rpnLoopK ctx (len.toNat - s.1.toNat) (wordStream (cs.drop s.1.toNat))
            (K.stkList i ctx hdr1 st1 (hdr1.getD 2 0#64).toNat) =
          rpnLoopK ctx len.toNat (wordStream cs)
            (K.stkList i ctx hdr st (hdr.getD 2 0#64).toNat))

/-- Shared WP proof for `crp_{bv64,int}_eval_rpn`. -/
public theorem eval_rpn_wp (K : CrpRpnKit) (Γ : Env)
    (hStep : Γ.Has "crp_bv64_eval_step" K.evalStepSpec) :
    ∀ xs m Q X, K.evalRpnSpec xs m Q X → Func.wp Γ crp_bv64_eval_rpn_body xs m Q X := by
  rintro ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q X hSpec
  refine hSpec.elim fun hdr hSpec => hSpec.elim fun st hSpec =>
    hSpec.elim fun cs hSpec => hSpec.elim fun R hSpec => ?_
  have hm := hSpec.1; have hlenLe := hSpec.2.1; have hcsLt := hSpec.2.2.1
  have hwf := hSpec.2.2.2.1; have hideal := hSpec.2.2.2.2.1; have hQ := hSpec.2.2.2.2.2
  clear hSpec
  dsimp only [Func.wp, crp_bv64_eval_rpn_body, op1, op2]
  refine wp_loop_inv (ts := [i64])
    (KitEvalRpnInv K work unit code len allow_cert hdr st cs R)
    (fun s _ => len.toNat - s.1.toNat)
    (fun J hJ => hJ (0#64, ()) mem ⟨hdr, st, hm, Nat.zero_le _, hwf, hideal,
      K.extends_refl hdr st, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩)
    (fun J s ml hinv ih => ?_)
  refine hinv.elim fun hdr1 hinv => hinv.elim fun st1 hinv => ?_
  have hml := hinv.1; have hpcle := hinv.2.1; have hwf1 := hinv.2.2.1
  have hideal1 := hinv.2.2.2.1; have hext1 := hinv.2.2.2.2.1; have hrpn1 := hinv.2.2.2.2.2
  clear hinv hm hwf hideal
  refine wp_jnz_ult (fun hpclt => ?_) fun hge => ?_
  · have hpcCs : s.1.toNat < cs.length := Nat.lt_of_lt_of_le hpclt hlenLe
    refine wp_mul_add (wp_load_array64 (addr_mul8_var code s.1) hpcCs (kit_sep_swap12 hml) ?_)
    refine call_step_vs hStep (work, unit, cs[s.1.toNat]'hpcCs, allow_cert, ())
      ⟨hdr1, st1, array64 code cs ⋆ R, kit_sep_assoc_r hml, hwf1, hideal1,
       fun r hdr2 st2 mem2 hm2 hstepP => ?_⟩
    refine wp_jnz_eq
      (fun _ => hQ 0#64 hdr2 st2 mem2 (kit_sep_assoc_l hm2) (fun h => (h rfl).elim))
      fun hrNe => ?_
    have hs2 := hstepP hrNe
    have hpc1 : (s.1 + 1#64).toNat = s.1.toNat + 1 :=
      bv64_add1_toNat s.1 (Nat.lt_of_le_of_lt hpcCs (Nat.lt_trans hcsLt (by decide)))
    refine wp_step_add_i64 (ih (s.1 + 1#64, ()) mem2 (bv64_dec_measure hpclt)
      ⟨hdr2, st2, kit_sep_assoc_l hm2, hpc1 ▸ hpclt, hs2.1, hs2.2.1,
       K.extends_trans hext1 hs2.2.2.1,
       fun h0 => ⟨(hs2.2.2.2 h0).1.trans (hrpn1 h0).1, fun i ctx => ?_⟩⟩)
    rw [hpc1, (hs2.2.2.2 h0).2 i ctx,
      ← crp_rpnLoopK_step_drop ctx cs s.1.toNat len.toNat hpclt hlenLe, (hrpn1 h0).2 i ctx]
  · have hpceq : s.1.toNat = len.toNat := Nat.le_antisymm hpcle hge
    refine hQ 1#64 hdr1 st1 ml hml fun _ =>
      ⟨hwf1, hideal1, hext1, fun h0 => ⟨(hrpn1 h0).1, fun i ctx => ?_⟩⟩
    have h := (hrpn1 h0).2 i ctx
    rwa [hpceq, Nat.sub_self] at h

private def KitLoadHypsInv (K : CrpRpnKit) (prob work unit m : BitVec 64)
    (ps : List (BitVec 64)) (R : Mem 64 → Prop) : Tup Val [i64, i64] → Mem 64 → Prop :=
  fun s ml =>
    ∃ (hdr1 : List (BitVec 64)) (st1 : K.St),
      (K.WorkMem work unit.toNat hdr1 st1 ⋆ array64 prob ps ⋆ R) ml ∧
      2 ≤ s.1.toNat ∧ s.1.toNat ≤ ps.length ∧ s.2.1.toNat ≤ m.toNat ∧
      K.StateWf unit.toNat hdr1 st1 ∧ K.IdealSound hdr1 st1 ∧
      hdr1.getD 2 0#64 = 0#64 ∧ hdr1.getD 3 0#64 = s.2.1 ∧ hdr1.getD 4 0#64 = 0#64 ∧
      skipExprsK s.2.1.toNat (probBody (wordStream ps)) = wordStream (ps.drop s.1.toNat) ∧
      (∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
        denoteHypsStreamK ctx s.2.1.toNat (probBody (wordStream ps)) →
        ∀ h < s.2.1.toNat, K.hypDen i ctx hdr1 st1 h = 0)

/-- Shared WP proof for `crp_{bv64,int}_load_hyps`. -/
public theorem load_hyps_wp (K : CrpRpnKit) (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" K.evalRpnSpec) :
    ∀ xs m Q X, K.loadHypsSpec xs m Q X → Func.wp Γ crp_bv64_load_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q X hSpec
  refine hSpec.elim fun hdr hSpec => hSpec.elim fun st hSpec =>
    hSpec.elim fun ps hSpec => hSpec.elim fun R hSpec => ?_
  have hm := hSpec.1; have hpsL := hSpec.2.1; have hps58 := hSpec.2.2.1
  have hps2 := hSpec.2.2.2.1; have hm256 := hSpec.2.2.2.2.1; have hsp0 := hSpec.2.2.2.2.2.1
  have hnh0 := hSpec.2.2.2.2.2.2.1; have hns0 := hSpec.2.2.2.2.2.2.2.1
  have hwf := hSpec.2.2.2.2.2.2.2.2.1; have hideal := hSpec.2.2.2.2.2.2.2.2.2.1
  have hQ := hSpec.2.2.2.2.2.2.2.2.2.2; clear hSpec
  dsimp only [Func.wp, crp_bv64_load_hyps_body, op1, op2]
  refine wp_loop_inv (ts := [i64, i64])
    (KitLoadHypsInv K prob work unit m ps R)
    (fun s _ => m.toNat - s.2.1.toNat)
    (fun J hJ => hJ (2#64, 0#64, ()) mem ⟨hdr, st, hm, Nat.le_refl _, hps2, Nat.zero_le _,
      hwf, hideal, hsp0, hnh0, hns0, probBody_wordStream ps,
      fun _ _ _ _ hh => (Nat.not_lt_zero _ hh).elim⟩)
    (fun J s ml hinv ih => ?_)
  refine hinv.elim fun hdr1 hinv => hinv.elim fun st1 hinv => ?_
  have hml := hinv.1; have hpos2 := hinv.2.1; have hposLe := hinv.2.2.1
  have hhile := hinv.2.2.2.1; have hwf1 := hinv.2.2.2.2.1; have hideal1 := hinv.2.2.2.2.2.1
  have hsp1 := hinv.2.2.2.2.2.2.1; have hnh1 := hinv.2.2.2.2.2.2.2.1
  have hns1 := hinv.2.2.2.2.2.2.2.2.1; have hskip1 := hinv.2.2.2.2.2.2.2.2.2.1
  have hhyps1 := hinv.2.2.2.2.2.2.2.2.2.2; clear hinv hm hwf hideal
  refine wp_jnz_ult (fun hhilt => ?_) fun hhiGe => ?_
  · have hfail1 : Q (0#64, ()) ml := hQ 0#64 hdr1 st1 ml hml (fun h => (h rfl).elim)
    refine wp_jnz_uge (fun _ => hfail1) fun hposLt' => ?_
    have hposLt : s.1.toNat < ps.length := hpsL ▸ hposLt'
    refine wp_mul_add (wp_load_array64 (addr_mul8_var prob s.1) hposLt (kit_sep_swap12 hml) ?_)
    refine wp_step_sub_i64 (wp_step_sub_i64
      (wp_jnz_ugt (fun _ => hfail1) fun hliRem => ?_))
    have hliFit := prob_rem_fit hpsL hposLt hliRem
    have hsplit := array64_split_at prob ps (s.1.toNat + 1) hposLt
    have hptrEq := kit_ptr_step_succ8 prob s.1 (succ_lt64_of_lt58 hposLt hps58)
    have hwmE : (K.WorkMem work unit.toNat hdr1 st1 ⋆
        array64 (prob + s.1 * 8#64 + 1#64 * 8#64) (ps.drop (s.1.toNat + 1)) ⋆
        (array64 prob (ps.take (s.1.toNat + 1)) ⋆ R)) ml := by
      rw [hptrEq]; have hml0 := hml; rw [hsplit] at hml0; exact kit_sep_take_drop_l hml0
    have hmwf1 := (K.splitHdr (kit_sep_assoc_r hml)).2.1
    clear hml hfail1
    refine wp_mul_add (wp_mul_add (call_step_vs hEval
      (work, unit, prob + s.1 * 8#64 + 1#64 * 8#64, ps[s.1.toNat]'hposLt, 0#64, ())
      ⟨hdr1, st1, ps.drop (s.1.toNat + 1), array64 prob (ps.take (s.1.toNat + 1)) ⋆ R,
       hwmE, by rw [List.length_drop]; exact drop_fit_le hliFit,
       by rw [List.length_drop]; exact drop_lt59 hps58,
       hwf1, hideal1, fun r hdr2 st2 mem2 hm2 hevalP => ?_⟩))
    have hml2 : (K.WorkMem work unit.toNat hdr2 st2 ⋆ array64 prob ps ⋆ R) mem2 := by
      rw [hsplit]; rw [hptrEq] at hm2; exact kit_sep_take_drop_inv2 hm2
    clear hm2 hwmE hideal1
    refine wp_jnz_eq (fun _ => hQ 0#64 hdr2 st2 mem2 hml2 (fun h => (h rfl).elim))
      fun hrNe => ?_
    have he2 := hevalP hrNe
    have hS2 := K.splitHdr (kit_sep_assoc_r hml2)
    refine hS2.2.2.elim fun Rh2 hRh2 => ?_
    refine wp_hdr_load 2 hS2.1 (by decide) hRh2.1
      (wp_jnz_ne (fun _ => hQ 0#64 hdr2 st2 mem2 hml2 (fun h => (h rfl).elim))
        fun hsp2 => ?_)
    dsimp only [Arg.val] at hsp2; clear hml2 hevalP hrNe
    have hnh2 : hdr2.getD 3 0#64 = hdr1.getD 3 0#64 := (K.extends_ttop_nh he2.2.2.1).2.1
    have hns2 : hdr2.getD 4 0#64 = 0#64 := (he2.2.2.2 rfl).1.trans hns1
    have hhiLt256 : s.2.1.toNat < 256 := Nat.lt_of_lt_of_le hhilt hm256
    have hhiLt1024 : s.2.1.toNat < 1024 := Nat.lt_trans hhiLt256 (by decide)
    have h2_64 := hdr2048_lt hS2.1 (by decide : 64 < 2048)
    have h2_hb : 256 + s.2.1.toNat < hdr2.length :=
      hS2.1 ▸ Nat.lt_trans (Nat.add_lt_add_left hhiLt256 256) (by decide)
    refine wp_add_mul_add (wp_mul_add
      (wp_load_array64 (i := 64) (addr_mul8_imm work 64) h2_64 hRh2.1 ?_))
    refine wp_store_array64 (kit_addr_add_c_mul8 work 256 s.2.1 (by decide) hhiLt1024) h2_hb
      hRh2.1 fun m2a hm2a => ?_
    dsimp only [Arg.val] at hm2a
    rw [bv64_getElem_getD0 hdr2 h2_64 rfl] at hm2a
    have hpk1L : (hdr2.set (256 + s.2.1.toNat) (hdr2.getD 64 0#64)).length = 2048 := len_set hS2.1
    have hpk1_128 := hdr2048_lt hpk1L (by decide : 128 < 2048)
    have hpk1_hl : 512 + s.2.1.toNat < (hdr2.set (256 + s.2.1.toNat) (hdr2.getD 64 0#64)).length :=
      hpk1L ▸ Nat.lt_trans (Nat.add_lt_add_left hhiLt256 512) (by decide)
    refine wp_add_mul_add (wp_mul_add
      (wp_load_array64 (i := 128) (addr_mul8_imm work 128) hpk1_128 hm2a ?_))
    refine wp_store_array64 (kit_addr_add_c_mul8 work 512 s.2.1 (by decide) hhiLt1024) hpk1_hl
      hm2a fun m2b hm2b => ?_
    dsimp only [Arg.val] at hm2b
    rw [bv64_getElem_getD0 _ hpk1_128 rfl,
      bv64_getD_set_ne _ _ _ _ (add_ne_of_lt (by decide))] at hm2b
    refine wp_hdr_store_imm 2 0#64 (len_set hpk1L) (by decide) hm2b fun m2c hL2c hm2c => ?_
    refine wp_mul_add (wp_step_add_i64 (wp_store_array64 (i := 3) (addr_mul8_imm work 3)
      (hdr2048_lt hL2c (by decide)) hm2c fun m3 hm3 => ?_))
    dsimp only [Arg.val] at hm3
    have hhiEq : s.2.1 = BitVec.ofNat 64 s.2.1.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hwm3 : (K.WorkMem work unit.toNat
        ((((hdr2.set (256 + s.2.1.toNat) (hdr2.getD 64 0#64)).set (512 + s.2.1.toNat)
          (hdr2.getD 128 0#64)).set 2 0#64).set 3 (s.2.1 + 1#64)) st2 ⋆ array64 prob ps ⋆ R) m3 :=
      kit_sep_assoc_l (hRh2.2 _ m3 (len_set hL2c) hm3)
    have hpost := K.load_hyp_post hS2.1 hmwf1 hS2.2.1 hwf1 he2.1 he2.2.2.1 hhiLt256
      (by rw [hnh1]) hnh2 hns2 hsp2 (by rw [← hhiEq])
    have hposNew := prob_pos_add_toNat (l := ps[s.1.toNat]'hposLt) hps58 hliFit
    have hhiNew : (s.2.1 + 1#64).toNat = s.2.1.toNat + 1 :=
      bv64_add1_toNat s.2.1 (Nat.lt_trans (Nat.succ_lt_succ hhiLt256) (by decide))
    refine wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64
      (ih (s.1 + 1#64 + ps[s.1.toNat]'hposLt, s.2.1 + 1#64, ()) m3 (bv64_dec_measure hhilt)
        ⟨_, st2, hwm3,
         hposNew ▸ Nat.le_trans hpos2
           (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)),
         hposNew ▸ hliFit, hhiNew ▸ hhilt, hpost.1, hpost.2.1,
         hpost.2.2.1, by rw [hpost.2.2.2.1, ← hhiEq],
         hpost.2.2.2.2.1, ?_, fun i ctx hhyps h hh => ?_⟩)))
    · rw [hhiNew, crp_skipExprsK_succ_end, hskip1,
        skipOneExprK_wordStream ps s.1.toNat hposLt, hposNew]
    · rw [hhiNew] at hhyps hh; rw [crp_denoteHypsStreamK_split] at hhyps
      by_cases hlt : h < s.2.1.toNat
      · rw [hpost.2.2.2.2.2.1 h hlt i ctx]; exact hhyps1 i ctx hhyps.1 h hlt
      · have hhe : h = s.2.1.toNat := eq_of_lt_succ_not_lt hh hlt
        subst hhe; rw [hpost.2.2.2.2.2.2 i ctx,
          K.stkDen0_of_rpn hsp1 hsp2 ((he2.2.2.2 rfl).2 i ctx),
          ← denoteHeadExprK_wordStream ctx ps s.1.toNat hposLt, ← hskip1]
        exact hhyps.2
  · have hhieq : s.2.1.toNat = m.toNat := Nat.le_antisymm hhile hhiGe
    have hhiEqBV : s.2.1 = m := BitVec.eq_of_toNat_eq hhieq
    exact hQ s.1 hdr1 st1 ml hml fun _ =>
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
  have hd := hsubDen i ctx
  rw [hspS, ite_eq_left (by decide)] at hd
  change K.stkDen i ctx hdr3 st3 0 = K.stkDen i ctx pk7 st2 0 - K.stkDen i ctx pk7 st2 1 at hd
  rw [hd, hstkS0 i ctx, hstkS1 i ctx]
  have hlhsEq : K.sliceDen i ctx st2 (hdr1.getD 64 0#64).toNat
      (hdr1.getD 128 0#64).toNat =
      denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) := by
    rw [K.extends_sliceDen hwfR hmwf1 hmwf2 hext2 hwf2
      (by rw [hpkR', bv64_getD_set_ne _ _ _ _ (by decide)]; exact hb0_1) i ctx,
      denoteHeadExprK_wordStream ctx ps pos.toNat hpos0Lt, ← hl0Eq]
    exact K.stkDen0_of_rpn hsp0 hsp1 ((hstk1 rfl).2 i ctx)
  have hrhsEq : K.sliceDen i ctx st2 (hdr2.getD 64 0#64).toNat
      (hdr2.getD 128 0#64).toNat =
      denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))) := by
    rw [skipOneExprK_wordStream ps pos.toNat hpos0Lt, ← hl0Eq,
      denoteHeadExprK_wordStream ctx ps (pos.toNat + 1 + l0.toNat) hpos1Lt, ← hl1Eq]
    exact K.stkDen0_of_rpn hspR hsp2 ((hstk2 rfl).2 i ctx)
  rw [hlhsEq, hrhsEq]

/-- Shared WP proof for `crp_{bv64,int}_eval_diff`. -/
public theorem eval_diff_wp (K : CrpRpnKit) (Γ : Env)
    (hEval : Γ.Has "crp_bv64_eval_rpn" K.evalRpnSpec)
    (hAdd : Γ.Has "crp_bv64_op_addsub" K.opAddSubSpec) :
    ∀ xs m Q X, K.evalDiffSpec xs m Q X → Func.wp Γ crp_bv64_eval_diff_body xs m Q X := by
  rintro ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q X hSpec
  refine hSpec.elim fun hdr0 hSpec => hSpec.elim fun st0 hSpec =>
    hSpec.elim fun ps hSpec => hSpec.elim fun R hSpec => ?_
  have hm := hSpec.1; have hpsL := hSpec.2.1; have hps58 := hSpec.2.2.1
  have hsp0 := hSpec.2.2.2.1; have hwf0 := hSpec.2.2.2.2.1
  have hideal0 := hSpec.2.2.2.2.2.1; have hQ := hSpec.2.2.2.2.2.2; clear hSpec
  dsimp only [Func.wp, crp_bv64_eval_diff_body, op1, op2]
  have hfail0 : Q (0#64, ()) mem := hQ 0#64 _ _ mem hm (fun h => (h rfl).elim)
  refine wp_jnz_uge (fun _ => hfail0) fun hcPos0 => ?_
  have hpos0Lt : pos.toNat < ps.length := hpsL ▸ hcPos0
  refine wp_mul_add (wp_load_array64 (addr_mul8_var prob pos) hpos0Lt (kit_sep_swap12 hm) ?_)
  refine wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfail0) fun hcL0 => ?_))
  clear hfail0
  have hl0Fit := prob_rem_fit hpsL hpos0Lt hcL0
  have hspA := array64_split_at prob ps (pos.toNat + 1) hpos0Lt
  have hptrA := kit_ptr_step_succ8 prob pos (succ_lt64_of_lt58 hpos0Lt hps58)
  have hwmE0 : (K.WorkMem work unit.toNat hdr0 st0 ⋆
      array64 (prob + pos * 8#64 + 1#64 * 8#64) (ps.drop (pos.toNat + 1)) ⋆
      (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) mem := by
    rw [hptrA]; rw [hspA] at hm; exact kit_sep_take_drop_l hm
  clear hm
  refine wp_mul_add (wp_mul_add (call_step_vs hEval
    (work, unit, prob + pos * 8#64 + 1#64 * 8#64, ps[pos.toNat]'hpos0Lt, 0#64, ())
    ⟨hdr0, st0, ps.drop (pos.toNat + 1), array64 prob (ps.take (pos.toNat + 1)) ⋆ R,
     hwmE0, by rw [List.length_drop]; exact drop_fit_le hl0Fit,
     by rw [List.length_drop]; exact drop_lt59 hps58,
     hwf0, hideal0, fun r0 hdr1 st1 m1 hm1 heval0 => ?_⟩))
  have hwm1 : (K.WorkMem work unit.toNat hdr1 st1 ⋆ array64 prob ps ⋆ R) m1 := by
    rw [hspA]; rw [hptrA] at hm1; exact kit_sep_take_drop_inv2 hm1
  clear hm1 hwmE0 hwf0 hideal0
  refine wp_jnz_eq (fun _ => hQ 0#64 _ _ m1 hwm1 (fun h => (h rfl).elim)) fun hr0Ne => ?_
  have he1 := heval0 hr0Ne
  have hS1 := K.splitHdr (kit_sep_assoc_r hwm1)
  refine hS1.2.2.elim fun Rh1 hRh1 => ?_
  refine wp_hdr_load 2 hS1.1 (by decide) hRh1.1
    (wp_jnz_ne (fun _ => hQ 0#64 _ _ m1 hwm1 (fun h => (h rfl).elim)) fun hsp1 => ?_)
  dsimp only [Arg.val] at hsp1; clear hwm1 heval0 hr0Ne
  refine wp_hdr_load 64 hS1.1 (by decide) hRh1.1 (wp_hdr_load 128 hS1.1 (by decide) hRh1.1
    (wp_hdr_store_imm 2 0#64 hS1.1 (by decide) hRh1.1 fun mR hLR hmR => ?_))
  have hwmR := kit_sep_assoc_l (hRh1.2 (hdr1.set 2 0#64) mR hLR hmR)
  have hfailR : Q (0#64, ()) mR := hQ 0#64 _ _ mR hwmR (fun h => (h rfl).elim)
  refine wp_step_add_i64 (wp_step_add_i64 (wp_jnz_uge (fun _ => hfailR) fun hcPos1 => ?_))
  have hpos1Eq := prob_pos_add_toNat (l := ps[pos.toNat]'hpos0Lt) hps58 hl0Fit
  have hpos1Lt' : (pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat < ps.length := hpsL ▸ hcPos1
  have hpos1Lt : pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat < ps.length := hpos1Eq ▸ hpos1Lt'
  refine wp_mul_add (wp_load_array64
    (addr_mul8_var prob (pos + 1#64 + ps[pos.toNat]'hpos0Lt)) hpos1Lt' (kit_sep_swap12 hwmR) ?_)
  refine wp_step_sub_i64 (wp_step_sub_i64 (wp_jnz_ugt (fun _ => hfailR) fun hcL1 => ?_))
  clear hfailR hRh1
  have hl1Eq : ps[(pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt' =
      ps[pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt := by congr 1
  have hl1Fit : pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1 +
      (ps[(pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt').toNat ≤ ps.length :=
    hpos1Eq ▸ prob_rem_fit hpsL hpos1Lt' hcL1
  have hR0 := K.reset_sp0 hS1.1 he1.1 he1.2.1
  have hspB := array64_split_at prob ps (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1) hpos1Lt
  have hptrB : prob + (pos + 1#64 + ps[pos.toNat]'hpos0Lt) * 8#64 + 1#64 * 8#64 =
      prob + BitVec.ofNat 64 (8 * (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1)) := by
    rw [kit_ptr_step_succ8 prob _ (succ_lt64_of_lt58 hpos1Lt' hps58), hpos1Eq]
  have hwmE1 : (K.WorkMem work unit.toNat (hdr1.set 2 0#64) st1 ⋆
      array64 (prob + (pos + 1#64 + ps[pos.toNat]'hpos0Lt) * 8#64 + 1#64 * 8#64)
        (ps.drop (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1)) ⋆
      (array64 prob (ps.take (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1)) ⋆ R)) mR := by
    rw [hptrB]; rw [hspB] at hwmR; exact kit_sep_take_drop_l hwmR
  clear hwmR
  refine wp_mul_add (wp_mul_add (call_step_vs hEval
    (work, unit, prob + (pos + 1#64 + ps[pos.toNat]'hpos0Lt) * 8#64 + 1#64 * 8#64,
     ps[(pos + 1#64 + ps[pos.toNat]'hpos0Lt).toNat]'hpos1Lt', 0#64, ())
    ⟨hdr1.set 2 0#64, st1, ps.drop (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1),
     array64 prob (ps.take (pos.toNat + 1 + (ps[pos.toNat]'hpos0Lt).toNat + 1)) ⋆ R,
     hwmE1, by rw [List.length_drop]; exact drop_fit_le hl1Fit,
     by rw [List.length_drop]; exact drop_lt59 hps58,
     hR0.1, hR0.2.1, fun r1 hdr2 st2 m2 hm2 heval1 => ?_⟩))
  have hwm2 : (K.WorkMem work unit.toNat hdr2 st2 ⋆ array64 prob ps ⋆ R) m2 := by
    rw [hspB]; rw [hptrB] at hm2; exact kit_sep_take_drop_inv2 hm2
  clear hm2 hwmE1
  refine wp_jnz_eq (fun _ => hQ 0#64 _ _ m2 hwm2 (fun h => (h rfl).elim)) fun hr1Ne => ?_
  have he2 := heval1 hr1Ne
  have hS2 := K.splitHdr (kit_sep_assoc_r hwm2)
  refine hS2.2.2.elim fun Rh2 hRh2 => ?_
  refine wp_hdr_load 2 hS2.1 (by decide) hRh2.1
    (wp_jnz_ne (fun _ => hQ 0#64 _ _ m2 hwm2 (fun h => (h rfl).elim)) fun hsp2 => ?_)
  dsimp only [Arg.val] at hsp2; clear hwm2 heval1 hr1Ne
  refine wp_hdr_copy 65 64 hS2.1 (by decide) (by decide) hRh2.1 fun m2a hL2a hm2a => ?_
  refine wp_hdr_copy 129 128 hL2a (by decide) (by decide) hm2a fun m2b hL2b hm2b => ?_
  rw [bv64_getD_set_ne _ _ _ _ (by decide)] at hL2b hm2b
  refine wp_hdr_store_imm 193 0#64 hL2b (by decide) hm2b fun m2c hL2c hm2c => ?_
  refine wp_hdr_store_var 64 hL2c (by decide) hm2c fun m2d hL2d hm2d => ?_
  refine wp_hdr_store_var 128 hL2d (by decide) hm2d fun m2e hL2e hm2e => ?_
  refine wp_hdr_store_imm 192 0#64 hL2e (by decide) hm2e fun m2f hL2f hm2f => ?_
  refine wp_hdr_store_imm 2 2#64 hL2f (by decide) hm2f fun m3 hL3 hm3 => ?_
  have hwmS := hRh2.2 _ m3 hL3 hm3
  have hb0_1 : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
      (hdr1.getD 1 0#64).toNat :=
    ((K.stateWf_stacks he1.1).2.2.2.1 0 (by rw [hsp1]; decide)).1
  have htt2 := (K.extends_ttop_nh he2.2.2.1).1
  rw [bv64_getD_set_ne _ _ _ _ (by decide)] at htt2
  have hb0Bnd := Nat.le_trans hb0_1 htt2
  have hb1Bnd : (hdr2.getD 64 0#64).toNat + (hdr2.getD 128 0#64).toNat ≤
      (hdr2.getD 1 0#64).toNat :=
    ((K.stateWf_stacks he2.1).2.2.2.1 0 (by rw [hsp2]; decide)).1
  have hSub := K.setup_sub2 hS2.1 he2.1 he2.2.1 hb0Bnd hb1Bnd (Or.inl rfl) (Or.inl rfl)
    (fun _ _ _ h => absurd h (by decide)) (fun _ _ _ h => absurd h (by decide))
  have hext02 : K.Extends hdr0 st0 hdr2 st2 :=
    K.extends_trans (K.extends_set2 he1.2.2.1 0#64) he2.2.2.1
  have hext0S := K.extends_sub2 (b0 := hdr1.getD 64 0#64) (len0 := hdr1.getD 128 0#64)
    (b1 := hdr2.getD 64 0#64) (len1 := hdr2.getD 128 0#64) (id0 := 0#64) (id1 := 0#64) hext02
  clear hm3 hRh2
  refine kit_call_step_ret hAdd (work, unit, 1#64, ())
    ⟨_, st2, array64 prob ps ⋆ R, hwmS, hSub.1, hSub.2.1,
     fun rS hdr3 st3 m4 hm4 hsubP => ?_⟩
  refine hQ rS hdr3 st3 m4 (kit_sep_assoc_l hm4) fun hrS => ?_
  have hp3 := hsubP hrS
  exact eval_diff_post K hS1.2.1 hS2.2.1 hR0.1 he2.1 hp3.2.1 hp3.2.2.1 he2.2.2.1 hext0S
    hp3.2.2.2.1 rfl hsp0 hR0.2.2.1 hsp1 hsp2 hSub.2.2.1 hp3.2.2.2.2.1 hb0_1 hpos0Lt hpos1Lt
    rfl hl1Eq hSub.2.2.2.2.1 hSub.2.2.2.2.2 he1.2.2.2 he2.2.2.2 hp3.2.2.2.2.2.2.2

/-- Shared WP proof for `crp_{bv64,int}_check_cert_eq`. -/
public theorem check_cert_eq_wp (K : CrpRpnKit) (Γ : Env)
    (hRpn : Γ.Has "crp_bv64_eval_rpn" K.evalRpnSpec)
    (hAddSub : Γ.Has "crp_bv64_op_addsub" K.opAddSubSpec) :
    ∀ xs m Q X, K.checkCertEqSpec xs m Q X → Func.wp Γ crp_bv64_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X hSpec
  refine hSpec.elim fun hdr0 hSpec => hSpec.elim fun st0 hSpec =>
    hSpec.elim fun cs hSpec => hSpec.elim fun R hSpec => ?_
  have hm := hSpec.1; have hcsL := hSpec.2.1; have hcs58 := hSpec.2.2.1
  have hsp0 := hSpec.2.2.2.1; have hwf0 := hSpec.2.2.2.2.1
  have hideal0 := hSpec.2.2.2.2.2.1; have hQ := hSpec.2.2.2.2.2.2; clear hSpec
  have hS0 := K.splitHdr (kit_sep_assoc_r hm)
  refine hS0.2.2.elim fun R0 hR0s => ?_
  clear hm
  dsimp only [Func.wp, crp_bv64_check_cert_eq_body, op1, op2]
  refine wp_hdr_load 64 hS0.1 (by decide) hR0s.1 (wp_hdr_load 128 hS0.1 (by decide) hR0s.1
    (wp_hdr_store_imm 2 0#64 hS0.1 (by decide) hR0s.1 fun m1 hL1 hm1 => ?_))
  have hwmR := kit_sep_assoc_l (hR0s.2 (hdr0.set 2 0#64) m1 hL1 hm1)
  have hR0 := K.reset_sp0 hS0.1 hwf0 hideal0
  clear hm1 hR0s
  refine call_step_vs hRpn (work, unit, cert, cwords, 1#64, ())
    ⟨hdr0.set 2 0#64, st0, cs, R, hwmR, Nat.le_of_eq hcsL.symm,
     Nat.lt_trans hcs58 (by decide), hR0.1, hR0.2.1,
     fun rC hdr1 st1 m2 hm2 hevalC => ?_⟩
  clear hwmR
  refine wp_jnz_eq (fun _ => hQ 0#64 _ _ m2 hm2 (fun h => absurd h (by decide))) fun hrCNe => ?_
  have heC := hevalC hrCNe
  have hS1 := K.splitHdr (kit_sep_assoc_r hm2)
  refine hS1.2.2.elim fun R1 hR1 => ?_
  refine wp_hdr_load 2 hS1.1 (by decide) hR1.1
    (wp_jnz_ne (fun _ => hQ 0#64 _ _ m2 hm2 (fun h => absurd h (by decide))) fun hsp1 => ?_)
  refine wp_hdr_load 192 hS1.1 (by decide) hR1.1
    (wp_jnz_ne (fun _ => hQ 0#64 _ _ m2 hm2 (fun h => absurd h (by decide))) fun hid1 => ?_)
  dsimp only [Arg.val] at hsp1 hid1; clear hm2 hevalC hrCNe
  refine wp_hdr_store_var 65 hS1.1 (by decide) hR1.1 fun m2a hL2a hm2a => ?_
  refine wp_hdr_store_var 129 hL2a (by decide) hm2a fun m2b hL2b hm2b => ?_
  refine wp_hdr_store_imm 193 0#64 hL2b (by decide) hm2b fun m2c hL2c hm2c => ?_
  refine wp_hdr_store_imm 2 2#64 hL2c (by decide) hm2c fun m3 hL3 hm3 => ?_
  have hwmS := hR1.2 _ m3 hL3 hm3
  rw [crp_pk4_full hS1.1] at hwmS
  have hgbBnd : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤
      (hdr1.getD 1 0#64).toNat := by
    have h1 := ((K.stateWf_stacks hwf0).2.2.2.1 0 (by rw [hsp0]; decide)).1
    have h2 := (K.extends_ttop_nh heC.2.2.1).1
    rw [bv64_getD_set_ne _ _ _ _ (by decide)] at h2; exact Nat.le_trans h1 h2
  have hcbBnd : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
      (hdr1.getD 1 0#64).toNat :=
    ((K.stateWf_stacks heC.1).2.2.2.1 0 (by rw [hsp1]; decide)).1
  have hSub := K.setup_sub2 hS1.1 heC.1 heC.2.1 hcbBnd hgbBnd (Or.inr hid1) (Or.inl rfl)
    (fun i ctx hhyps1 _ => (heC.2.1 i ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1)
    (fun _ _ _ h => absurd h (by decide))
  clear hm3 hR1
  refine call_step_vs hAddSub (work, unit, 1#64, ())
    ⟨_, st1, array64 cert cs ⋆ R, hwmS, hSub.1, hSub.2.1,
     fun rF hdr2 st2 m4 hm4 hsubF => ?_⟩
  clear hwmS
  have hm4L := kit_sep_assoc_l hm4
  refine wp_jnz_eq (fun _ => hQ 0#64 _ _ m4 hm4L (fun h => absurd h (by decide))) fun hrFNe => ?_
  have hf := hsubF hrFNe
  have hS2 := K.splitHdr hm4
  refine hS2.2.2.elim fun R2 hR2 => ?_
  clear hsubF hrFNe hm4
  refine wp_hdr_load 128 hS2.1 (by decide) hR2.1
    (wp_jnz_eq (fun hlen0 => ?_) fun _ => hQ 0#64 _ _ m4 hm4L (fun h => absurd h (by decide)))
  dsimp only [Arg.val] at hlen0
  exact hQ 1#64 _ _ m4 hm4L fun _ =>
    K.cert_eq_finish hS0.2.1 hS1.2.1 hwf0 hR0.1 heC.1 heC.2.1 heC.2.2.1 rfl hsp0 hR0.2.2.2.1
      hR0.2.2.2.2.2 hsp1 hid1 hSub.2.2.1 hlen0 hSub.2.2.2.2.1 hSub.2.2.2.2.2
      hf.2.2.2.2.2.2.2

end CrpRpnKit

/-- Shared WP proof for `crp_{bv64,int}_check` over any validity predicate `Valid`. -/
public theorem crp_check_kit_wp (Valid : List (BitVec 64) → Prop) (Γ : Env)
    (hWords : Γ.Has "crp_bv64_check_words" (crpCheckWordsSpec Valid)) :
    ∀ xs m Q X, crpCheckSpec Valid xs m Q X → Func.wp Γ crp_bv64_check_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X hSpec
  refine hSpec.elim fun pb hSpec => hSpec.elim fun cb hSpec =>
    hSpec.elim fun wb hSpec => hSpec.elim fun R hSpec => ?_
  have hm := hSpec.1; have hpl := hSpec.2.1; have hcl := hSpec.2.2.1; have hwl := hSpec.2.2.2.1
  have hpb60 := hSpec.2.2.2.2.1; have hcb60 := hSpec.2.2.2.2.2.1
  have hwb60 := hSpec.2.2.2.2.2.2.1; have hQ := hSpec.2.2.2.2.2.2.2; clear hSpec
  dsimp only [Func.wp, crp_bv64_check_body, op1, op2]
  have hfail : Q (0#64, ()) mem := hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
  refine wp_step_and_i64 (wp_jnz_ne (fun _ => hfail) fun hcP => ?_)
  refine wp_step_and_i64 (wp_jnz_ne (fun _ => hfail) fun hcC => ?_)
  refine wp_step_and_i64 (wp_jnz_ne (fun _ => hfail) fun hcW => ?_)
  clear hfail
  have hu := Common.bytes3_align8_unpack hm hpl hcl hwl hpb60 hcb60 hwb60 hcP hcC hcW
  refine hu.elim fun ps hu => hu.elim fun cs hu => hu.elim fun ws hu => ?_
  have hps58 := div8_lt58 hu.2.2.2.1 hpb60
  have hcs58 := div8_lt58 hu.2.2.2.2.1 hcb60
  have hws58 := div8_lt58 hu.2.2.2.2.2.1 hwb60
  refine kit_wp_step_lshr3_i64 (kit_wp_step_lshr3_i64 (kit_wp_step_lshr3_i64
    (kit_call_step_ret hWords (prob, plen >>> 3, cert, clen >>> 3, work, wlen >>> 3, ())
      ⟨ps, cs, ws, R, hu.2.2.2.2.2.2.2.2.2, hu.1, hu.2.1, hu.2.2.1, hps58, hcs58, hws58,
       fun r ws' m' hws'L hm' hvalid => ?_⟩)))
  have hwb'L : (bytes64 ws').length = wb.length := by
    rw [← hu.2.2.2.2.2.2.2.2.1, bytes64_length, bytes64_length, hws'L]
  have hmB : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work (bytes64 ws') ⋆ R) m' := by
    rw [array64_eq_bytes prob ps (mul8_le64_of_lt58 hps58),
      array64_eq_bytes cert cs (mul8_le64_of_lt58 hcs58),
      array64_eq_bytes work ws' (mul8_le64_of_lt58 (hws'L.symm ▸ hws58)),
      hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.1] at hm'
    exact hm'
  exact hQ r (bytes64 ws') m' hwb'L hmB fun hr => ⟨ps, hu.2.2.2.2.2.2.1, hvalid hr⟩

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
      sep8_pack h.2.2.2.2.2.2.2.2.2.2⟩,
   fun ⟨h1, hm, hs⟩ => ⟨h1, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
      hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2,
      sep8_unpack hs⟩⟩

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
     rw [hg (256 + h) (hdr_core_ge256 (Nat.le_add_right 256 h)),
       hg (512 + h) (hdr_core_ge256 (le_add_of_le (by decide)))]
     exact e1.2.2.2.2.2.2.2.1 h hh,
   fun t ht => by
     rw [hg (768 + t) (hdr_core_ge256 (le_add_of_le (by decide))),
       hg (1280 + t) (hdr_core_ge256 (le_add_of_le (by decide)))]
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
    Γ.Has "crp_bv64_mul_slices" bv64RpnKit.mulSlicesSpec :=
  fun xs m Q X h =>
    h.elim fun hdr h => h.elim fun st h => h.elim fun R h =>
      hMul xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
        R, h.1, h.2.1, (bv64RpnKit_ideal_iff hdr st).mp h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
          h.2.2.2.2.2 r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr =>
            let p := hpost hr
            ⟨p.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
              p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1,
              fun _ ctx => p.2.2.2.2.2.2.2.2 ctx⟩⟩

theorem bv64_has_opAddSub {Γ : Env} (hAdd : Γ.Has "crp_bv64_op_addsub" bv64OpAddSubSpec) :
    Γ.Has "crp_bv64_op_addsub" bv64RpnKit.opAddSubSpec :=
  fun xs m Q X h =>
    h.elim fun hdr h => h.elim fun st h => h.elim fun R h =>
      hAdd xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
        R, h.1, h.2.1, (bv64RpnKit_ideal_iff hdr st).mp h.2.2.1,
        fun r hdr' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
          h.2.2.2 r hdr' ⟨st.pool, tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr =>
            let p := hpost hr
            ⟨p.1, p.2.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
              p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, fun _ ctx => p.2.2.2.2.2.2.2 ctx⟩⟩

theorem bv64_has_evalStep {Γ : Env} (hStep : Γ.Has "crp_bv64_eval_step" bv64EvalStepSpec) :
    Γ.Has "crp_bv64_eval_step" bv64RpnKit.evalStepSpec :=
  fun xs m Q X h =>
    h.elim fun hdr h => h.elim fun st h => h.elim fun R h =>
      hStep xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
        R, h.1, h.2.1, (bv64RpnKit_ideal_iff hdr st).mp h.2.2.1,
        fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
          h.2.2.2 r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr =>
            let p := hpost hr
            ⟨p.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.1, p.2.2.1, fun h0 =>
              ⟨(p.2.2.2 h0).1, fun _ (ctx : Context (BitVec 64)) =>
                (bv64RpnKit_stkList_eq ctx hdr' _ _).trans
                  (((p.2.2.2 h0).2 ctx).trans
                    (congrArg (rpnStepK ctx xs.2.2.1.toNat)
                      (bv64RpnKit_stkList_eq ctx hdr st _)).symm)⟩⟩⟩

theorem bv64_has_evalRpn {Γ : Env} (hEval : Γ.Has "crp_bv64_eval_rpn" bv64EvalRpnSpec) :
    Γ.Has "crp_bv64_eval_rpn" bv64RpnKit.evalRpnSpec :=
  fun xs m Q X h =>
    h.elim fun hdr h => h.elim fun st h => h.elim fun cs h => h.elim fun R h =>
      hEval xs m Q X ⟨hdr, st.pool, st.tmon, st.tcoef, st.tmpMon, st.tmpCoef, st.ix, st.ix2,
        cs, R, h.1, h.2.1, h.2.2.1, h.2.2.2.1, (bv64RpnKit_ideal_iff hdr st).mp h.2.2.2.2.1,
        fun r hdr' pool' tm' tc' tmpM' tmpC' ix' ix2' m' hm' hpost =>
          h.2.2.2.2.2 r hdr' ⟨pool', tm', tc', tmpM', tmpC', ix', ix2'⟩ m' hm' fun hr =>
            let p := hpost hr
            ⟨p.1, (bv64RpnKit_ideal_iff _ _).mpr p.2.1, p.2.2.1, fun h0 =>
              ⟨(p.2.2.2 h0).1, fun _ (ctx : Context (BitVec 64)) =>
                (bv64RpnKit_stkList_eq ctx hdr' _ _).trans
                  (((p.2.2.2 h0).2 ctx).trans
                    (congrArg (rpnLoopK ctx xs.2.2.2.1.toNat (wordStream cs))
                      (bv64RpnKit_stkList_eq ctx hdr st _)).symm)⟩⟩⟩

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
