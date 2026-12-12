/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Proofs
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `GrindCheckers.CommRing.RpnProofKit`: Parametric RPN Polynomial & Ideal-Checker WP Kit

Consolidates duplicated pure state-transition lemmas and FrameCalc WP proofs across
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
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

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
      simp only [exprRenameCalls, wp, hk, hb]
  | .jnz c t e, m => by
      have ht := wp_renameCalls ren Γ Q X t m
      have he := wp_renameCalls ren Γ Q X e m
      simp only [exprRenameCalls, wp, ht, he]
  | .jump _ _, _ => Iff.rfl
  | .ret _, _ => Iff.rfl
  | .exit _ _, _ => Iff.rfl
  | .hlt, _ => Iff.rfl
  | .group bodies k, m => by
      have hbs : ∀ Js, Closed Γ Q X (blocksRenameCalls ren (bodies Js)) Js ↔
          Closed (fun f => Γ (ren f)) Q X (bodies Js) Js :=
        fun Js => closed_renameCalls ren Γ Q X (bodies Js) Js
      have hk : ∀ Js, wp Γ Q X (exprRenameCalls ren (k Js)) m ↔
          wp (fun f => Γ (ren f)) Q X (k Js) m :=
        fun Js => wp_renameCalls ren Γ Q X (k Js) m
      simp only [exprRenameCalls, wp, hbs, hk]

/-- `Closed` equivalence under `blocksRenameCalls`. -/
theorem closed_renameCalls (ren : Sym → Sym) (Γ : Env) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → (Js : Tup Cont sig) →
    Closed Γ Q X (blocksRenameCalls ren bs) Js ↔ Closed (fun f => Γ (ren f)) Q X bs Js
  | [], .nil, () => Iff.rfl
  | _ :: _, .cons b bs, Js => by
      have hb : ∀ xs m, wp Γ Q X (exprRenameCalls ren (b xs)) m ↔
          wp (fun f => Γ (ren f)) Q X (b xs) m :=
        fun xs m => wp_renameCalls ren Γ Q X (b xs) m
      have hbs := closed_renameCalls ren Γ Q X bs Js.2
      simp only [blocksRenameCalls, Closed, hb, hbs]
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
  refine ⟨hhL, hmwf, K.WorkTail work unit st ⋆ R, ?_, fun hdr' m' hh' hm' => ?_⟩
  · have h := sep_iff.mpr ⟨m1, m2, hd, hu, hsep, hR⟩
    simpa only [sep_assoc] using h
  · have h : ((array64 work hdr' ⋆ K.WorkTail work unit st) ⋆ R) m' := by
      simpa only [sep_assoc] using hm'
    rcases sep_iff.mp h with ⟨m1', m2', hd', hu', h1', hR'⟩
    exact sep_iff.mpr ⟨m1', m2', hd', hu',
      (K.workMem_iff work unit hdr' st m1').mpr ⟨hh', hmwf, h1'⟩, hR'⟩

private theorem kit_list_len_set {α : Type} {l : List α} {i n : Nat} {v : α}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem kit_hdr_lt {h : List (BitVec 64)} (hl : h.length = 2048) {i : Nat}
    (hi : i < 2048) : i < h.length :=
  hl ▸ hi

private theorem kit_ne_add_lo {a b s : Nat} (h : a < b) : b + s ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right b s))

private theorem kit_sep_2_1 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ (C ⋆ D)) m) : (A ⋆ C ⋆ (B ⋆ D)) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_2_1_inv {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ D)) m) : ((A ⋆ B) ⋆ (C ⋆ D)) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_swap12_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ (B ⋆ C)) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_swap12_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_take_drop {W P1 P2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ P2 ⋆ (W ⋆ R)) m) : (W ⋆ P2 ⋆ (P1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_take_drop_inv {W P1 P2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P2 ⋆ (P1 ⋆ R))) m) : (W ⋆ (P1 ⋆ P2) ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_take_drop_l {W P1 P2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ (P1 ⋆ P2) ⋆ R) m) : (W ⋆ P2 ⋆ (P1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  sep_cast h (by ac_rfl)

private theorem kit_sep_assoc_l4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (A ⋆ B ⋆ C ⋆ D) m :=
  sep_cast h (by ac_rfl)

public theorem splitHdr2 (K : CrpRpnKit) {work prob : BitVec 64} {unit : Nat}
    {hdr ps : List (BitVec 64)} {st : K.St} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (K.WorkMem work unit hdr st ⋆ array64 prob ps ⋆ R) m) :
    hdr.length = 2048 ∧ K.MemWf unit st ∧
    ∃ Rh : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 prob ps ⋆ Rh) m ∧
      ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ array64 prob ps ⋆ Rh) m' →
        (K.WorkMem work unit hdr' st ⋆ array64 prob ps ⋆ R) m' := by
  have hmA : (K.WorkMem work unit hdr st ⋆ (array64 prob ps ⋆ R)) m := by
    rwa [sep_assoc] at hm
  rcases sep_iff.mp hmA with ⟨m1, m2, hd, hu, hwm, hPR⟩
  obtain ⟨hhL, hmwf, hsep⟩ := (K.workMem_iff work unit hdr st m1).mp hwm
  refine ⟨hhL, hmwf, K.WorkTail work unit st ⋆ R, ?_, fun hdr' m' hh' hm' => ?_⟩
  · have h0 : ((array64 work hdr ⋆ K.WorkTail work unit st) ⋆ (array64 prob ps ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m2, hd, hu, hsep, hPR⟩
    exact kit_sep_2_1 h0
  · have h1 : ((array64 work hdr' ⋆ K.WorkTail work unit st) ⋆ (array64 prob ps ⋆ R)) m' :=
      kit_sep_2_1_inv hm'
    rcases sep_iff.mp h1 with ⟨m1', m2', hd', hu', h1', hPR'⟩
    have h2 : (K.WorkMem work unit hdr' st ⋆ (array64 prob ps ⋆ R)) m' :=
      sep_iff.mpr ⟨m1', m2', hd', hu',
        (K.workMem_iff work unit hdr' st m1').mpr ⟨hh', hmwf, h1'⟩, hPR'⟩
    rwa [← sep_assoc] at h2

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

public theorem reset_sp0 (K : CrpRpnKit) {unit : Nat} {hdr : List (BitVec 64)} {st : K.St}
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

public theorem setup_sub2 (K : CrpRpnKit) {unit : Nat} {hdr : List (BitVec 64)} {st : K.St}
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

public theorem extends_set2 (K : CrpRpnKit) {h0 h1 : List (BitVec 64)} {s0 s1 : K.St}
    (e1 : K.Extends h0 s0 h1 s1) (v : BitVec 64) :
    K.Extends h0 s0 (h1.set 2 v) s1 :=
  K.extends_hdr_eq e1 fun _ hu => bv64_getD_set_ne _ _ _ _ (by omega)

public theorem extends_sub2 (K : CrpRpnKit) {h0 h1 : List (BitVec 64)} {s0 s1 : K.St}
    {b0 len0 b1 len1 id0 id1 : BitVec 64} (e1 : K.Extends h0 s0 h1 s1) :
    K.Extends h0 s0
      (((((((h1.set 65 b1).set 129 len1).set 193 id1).set 64 b0).set 128 len0).set
        192 id0).set 2 2#64) s1 :=
  K.extends_hdr_eq e1 fun u hu => by
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega)]

public theorem pow_update_pair (K : CrpRpnKit) {unit : Nat}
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

public theorem load_hyp_post (K : CrpRpnKit) {unit : Nat}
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

public theorem crp_eq_of_sub_eq_zero {α : Type} [CommRing α] {a b : α} (h : a - b = 0) : a = b := by
  rw [← AddCommGroup.sub_add_cancel (a := a) (b := b), h, AddCommMonoid.zero_add]

public theorem crp_pk4_full {hdr1 hdr0 : List (BitVec 64)} (hh1L : hdr1.length = 2048) :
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

public theorem crp_rpnLoopK_step_drop {α : Type} [Ring α] (ctx : Context α)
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

public theorem crp_denoteHypsStreamK_split {α : Type} [Ring α] (ctx : Context α) :
    ∀ (k : Nat) (r : Nat), denoteHypsStreamK ctx (k + 1) r ↔
      denoteHypsStreamK ctx k r ∧ denoteHeadExprK ctx (skipExprsK k r) = 0
  | 0, r => by
    change (denoteHeadExprK ctx r = 0 ∧ True) ↔ (True ∧ denoteHeadExprK ctx r = 0); exact and_comm
  | k + 1, r => by
    change (denoteHeadExprK ctx r = 0 ∧ denoteHypsStreamK ctx (k + 1) (skipOneExprK r)) ↔
      (denoteHeadExprK ctx r = 0 ∧ denoteHypsStreamK ctx k (skipOneExprK r)) ∧
      denoteHeadExprK ctx (skipExprsK k (skipOneExprK r)) = 0
    rw [crp_denoteHypsStreamK_split ctx k (skipOneExprK r), and_assoc]

public theorem crp_skipExprsK_succ_end :
    ∀ (k : Nat) (r : Nat), skipExprsK (k + 1) r = skipOneExprK (skipExprsK k r)
  | 0, _ => rfl
  | k + 1, r => crp_skipExprsK_succ_end k (skipOneExprK r)

namespace CrpRpnKit

public theorem cert_eq_finish (K : CrpRpnKit) {unit : Nat}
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

/-! ## 4. Shared WP Proofs on `CrpRpnKit` -/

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
  clear hm
  have hQ' : KitPowStepQ K work unit e hdr st R Q := hQ
  clear hQ
  unfold Func.wp crp_bv64_pow_step_body
  sym =>
    ftactic =>
      refine wp_join_group (ts := []) (KitPowJoin1 K work unit e hdr st R)
        (fun _ () mJ hJ => ?_) (fun J1 hJ1 => ?_)
      · rcases hJ with ⟨hdrJ, stJ, hwmJ, hwfJ, hidealJ, hextJ, hspJ, hnsJ, hstkJ, hrBndJ, hcBndJ,
          hdenJ⟩
        obtain ⟨hhJL, hmwfJ, RhJ, hsepHJ, hreJ⟩ := K.splitHdr hwmJ
        clear hsepH hhL hwmJ
        sym =>
          ftactic =>
            refine wp_join_group (ts := []) (KitPowJoin2 K work unit e hdr st R)
              (fun _ () mF hF => ?_) (fun J2 hJ2 => ?_)
            · rcases hF with ⟨hdrF, stF, hwmF, hpost⟩
              sym =>
                fsteps
                tactic => exact hQ' 1#64 hdrF stF mF hwmF fun _ => hpost
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have hwmJ := hreJ hdrJ mJ hhJL hsepHJ
                    have hidealJ' : K.IdealSound hdrJ stJ := hidealJ
                    have hcBndJ' : (hdrJ[96 / 8]'(by omega)).toNat +
                        (hdrJ[104 / 8]'(by omega)).toNat ≤ (hdrJ.getD 1 0#64).toNat := by
                      rw [bv64_getElem_getD0 hdrJ (by omega) rfl,
                        bv64_getElem_getD0 hdrJ (by omega) rfl]; exact hcBndJ
                    clear hsepHJ
                  fcall hMul using hwmJ
                  rename_i r2 hdr3 st3 mem3 hmul2
                  fsteps_nogrp
                  · tactic => exact hQ' 0#64 hdr3 st3 mem3 hm (fun h => absurd rfl h)
                  · ftactic =>
                      obtain ⟨hwf3, hideal3, hext3, hsp3, hns3, hstk3, h10_13_3, h56_3, hden3⟩ :=
                        hmul2 hc
                      obtain ⟨hh3L, hmwf3, Rh3, hsep3, hre3⟩ := K.splitHdr hm
                      have hden3' : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
                          K.sliceDen i ctx st3 (hdr3.getD 5 0#64).toNat (hdr3.getD 6 0#64).toNat =
                            K.sliceDen i ctx stJ (hdrJ.getD 12 0#64).toNat
                              (hdrJ.getD 13 0#64).toNat *
                            K.sliceDen i ctx stJ (hdrJ.getD 12 0#64).toNat
                              (hdrJ.getD 13 0#64).toNat := fun i ctx => by
                        rw [hden3 i ctx, bv64_getElem_getD0 hdrJ (by omega) rfl,
                          bv64_getElem_getD0 hdrJ (by omega) rfl]
                      clear hm hwmJ hmul2 hden3
                    fsteps_nogrp
                    tactic =>
                      rename_i _ pk3 hpk3 _ _ m4 pk4 hpk4 _ hm4
                      have hpk3' : pk3 = hdr3.set 12 (hdr3.getD 5 0#64) := by
                        rw [hpk3, bv64_getElem_getD0 hdr3 (by omega) rfl]
                      have hg6_pk3 : pk3[6]'(by rw [hpk3']; simp [hh3L]) = hdr3.getD 6 0#64 := by
                        rw [bv64_getElem_getD0 pk3 (by rw [hpk3']; simp [hh3L]) rfl, hpk3',
                          bv64_getD_set_ne _ _ _ _ (by omega)]
                      have hpk4' : pk4 = (hdr3.set 12 (hdr3.getD 5 0#64)).set 13
                          (hdr3.getD 6 0#64) := by rw [hpk4, hg6_pk3, hpk3']
                      have hwm4 := hre3 pk4 m4 (by rw [hpk4']; simp [hh3L]) hm4
                      obtain ⟨hwf4, hideal4, hext4, hg12, hg13, hgOth4⟩ :=
                        K.pow_update_pair hh3L hwf3 hideal3 (Or.inr rfl) rfl hpk4'
                      have htt3 := (K.extends_ttop_nh hext3).1
                      refine ⟨pk4, st3, hwm4, hwf4, hideal4,
                        K.extends_trans (K.extends_trans hextJ hext3) hext4,
                        by rw [hgOth4 2 (by omega) (by omega), hsp3, hspJ],
                        by rw [hgOth4 4 (by omega) (by omega), hns3, hnsJ],
                        fun s hs => by
                          have hsJ : s < (hdrJ.getD 2 0#64).toNat := by rw [hspJ]; exact hs
                          exact ⟨by rw [hgOth4 (64 + s) (by omega) (by omega), (hstk3 s hsJ).1,
                              (hstkJ s hs).1],
                            by rw [hgOth4 (128 + s) (by omega) (by omega), (hstk3 s hsJ).2.1,
                              (hstkJ s hs).2.1],
                            by rw [hgOth4 (192 + s) (by omega) (by omega), (hstk3 s hsJ).2.2,
                              (hstkJ s hs).2.2]⟩,
                        by rw [hgOth4 10 (by omega) (by omega), hgOth4 11 (by omega) (by omega),
                            hgOth4 1 (by omega) (by omega), h10_13_3 10 (by omega) (by omega),
                            h10_13_3 11 (by omega) (by omega)]; omega,
                        by rw [hg12, hg13, hgOth4 1 (by omega) (by omega)]; exact h56_3,
                        fun i ctx => ?_⟩
                      rw [hgOth4 10 (by omega) (by omega), hgOth4 11 (by omega) (by omega),
                        h10_13_3 10 (by omega) (by omega), h10_13_3 11 (by omega) (by omega),
                        K.extends_sliceDen hwfJ hmwfJ hmwf3 hext3 hwf3 hrBndJ i ctx,
                        (hdenJ i ctx).1, hg12, hg13, hden3' i ctx, (hdenJ i ctx).2]
                      exact pow_sq_mul_step
                        (K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat)
                        (K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat)
                        e.toNat
                · tactic =>
                    have he1 : e.toNat = 1 := by
                      change ¬(1#64 : BitVec 64).toNat < e.toNat at hc; simp at hc; omega
                    refine ⟨hdrJ, stJ, hreJ hdrJ mJ hhJL hsepHJ, hwfJ, hidealJ, hextJ, hspJ, hnsJ,
                      hstkJ, hrBndJ, hcBndJ, fun i ctx => ?_⟩
                    have h1 := (hdenJ i ctx).1
                    rw [he1] at h1 ⊢
                    simp only [Nat.reduceMod, ↓reduceIte] at h1
                    simp only [Nat.reduceDiv, Semiring.pow_zero, Semiring.mul_one,
                      Semiring.pow_one]
                    exact h1
      · sym =>
          fsteps_nogrp
          · ftactic =>
              have hodd : e.toNat % 2 = 1 := by
                have handMod : (e &&& 1#64).toNat = e.toNat % 2 := by
                  rw [BitVec.toNat_and]; change e.toNat &&& (2 ^ 1 - 1) = e.toNat % 2
                  exact Nat.and_two_pow_sub_one_eq_mod e.toNat 1
                have : (e &&& 1#64).toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
                omega
              have hwm := hreH hdr mem hhL hsepH
              have hrBnd' : (hdr[80 / 8]'(by omega)).toNat + (hdr[88 / 8]'(by omega)).toNat ≤
                  (hdr.getD 1 0#64).toNat := by
                rw [bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl]
                exact hrBnd
              have hcBnd' : (hdr[96 / 8]'(by omega)).toNat + (hdr[104 / 8]'(by omega)).toNat ≤
                  (hdr.getD 1 0#64).toNat := by
                rw [bv64_getElem_getD0 hdr (by omega) rfl, bv64_getElem_getD0 hdr (by omega) rfl]
                exact hcBnd
              clear hsepH
            fcall hMul using hwm
            rename_i r1 hdr1 st1 mem1 hmul1
            fsteps_nogrp
            · tactic => exact hQ' 0#64 hdr1 st1 mem1 hm (fun h => absurd rfl h)
            · ftactic =>
                obtain ⟨hwf1, hideal1, hext1, hsp1, hns1, hstk1, h10_13_1, h56_1, hden1⟩ :=
                  hmul1 hc
                obtain ⟨hh1L, hmwf1, Rh1, hsep1, hre1⟩ := K.splitHdr hm
                have hden1' : ∀ (i : K.Idx) (ctx : Context (K.RingOf i)),
                    K.sliceDen i ctx st1 (hdr1.getD 5 0#64).toNat (hdr1.getD 6 0#64).toNat =
                      K.sliceDen i ctx st (hdr.getD 10 0#64).toNat (hdr.getD 11 0#64).toNat *
                        K.sliceDen i ctx st (hdr.getD 12 0#64).toNat (hdr.getD 13 0#64).toNat :=
                  fun i ctx => by
                    rw [hden1 i ctx, bv64_getElem_getD0 hdr (kit_hdr_lt hhL (by decide)) rfl,
                      bv64_getElem_getD0 hdr (kit_hdr_lt hhL (by decide)) rfl,
                      bv64_getElem_getD0 hdr (kit_hdr_lt hhL (by decide)) rfl,
                      bv64_getElem_getD0 hdr (kit_hdr_lt hhL (by decide)) rfl]
                clear hm hwm hmul1 hden1
              fsteps
              tactic =>
                rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
                have hpk1' : pk1 = hdr1.set 10 (hdr1.getD 5 0#64) := by
                  rw [hpk1, bv64_getElem_getD0 hdr1 (kit_hdr_lt hh1L (by decide)) rfl]
                have hpk1L : pk1.length = 2048 := hpk1' ▸ kit_list_len_set hh1L
                have hg6_pk1 : pk1[6]'(kit_hdr_lt hpk1L (by decide)) = hdr1.getD 6 0#64 := by
                  rw [bv64_getElem_getD0 pk1 (kit_hdr_lt hpk1L (by decide)) rfl, hpk1',
                    bv64_getD_set_ne _ _ _ _ (by decide)]
                have hpk2' : pk2 = (hdr1.set 10 (hdr1.getD 5 0#64)).set 11 (hdr1.getD 6 0#64) := by
                  rw [hpk2, hg6_pk1, hpk1']
                have hwm2 := hre1 pk2 m2 (hpk2' ▸ kit_list_len_set (kit_list_len_set hh1L)) hm2
                obtain ⟨hwf2, hideal2, hext2, hg10, hg11, hgOth2⟩ :=
                  K.pow_update_pair hh1L hwf1 hideal1 (Or.inl rfl) rfl hpk2'
                have htt1 := (K.extends_ttop_nh hext1).1
                refine ⟨pk2, st1, hwm2, hwf2, hideal2, K.extends_trans hext1 hext2,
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
          · tactic =>
              have heven : e.toNat % 2 = 0 := by
                have handMod : (e &&& 1#64).toNat = e.toNat % 2 := by
                  rw [BitVec.toNat_and]; change e.toNat &&& (2 ^ 1 - 1) = e.toNat % 2
                  exact Nat.and_two_pow_sub_one_eq_mod e.toNat 1
                have : (e &&& 1#64).toNat = 0 := by
                  rw [show (e &&& 1#64) = (e &&& 1) from rfl, hc]; rfl
                omega
              refine ⟨hdr, st, hreH hdr mem hhL hsepH, hwf, hideal, K.extends_refl hdr st,
                rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, hrBnd, hcBnd, fun _ _ => ?_⟩
              simp [heven]

/-- Shared WP proof for `crp_{bv64,int}_eval_rpn`. -/
public theorem eval_rpn_wp (K : CrpRpnKit) (Γ : Env)
    (hStep : Γ.Has "crp_bv64_eval_step" K.evalStepSpec) :
    ∀ xs m Q X, K.evalRpnSpec xs m Q X → Func.wp Γ crp_bv64_eval_rpn_body xs m Q X := by
  rintro ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q X
    ⟨hdr, st, cs, R, hm, hlenLe, hcsLt, hwf, hideal, hQ⟩
  unfold Func.wp crp_bv64_eval_rpn_body; dsimp only
  sym =>
    fsteps_nogrp
    tactic =>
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
        (fun J hJ => ?_) (fun J ((pc : BitVec 64), ()) ml hinv ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact ⟨hdr, st, hm, Nat.zero_le _, hwf, hideal, K.extends_refl hdr st,
              fun _ => ⟨rfl, fun _ _ => by simp⟩⟩
      · rcases hinv with ⟨hdr1, st1, hml, hpcle, hwf1, hideal1, hext1, hrpn1⟩
        clear hm hwf hideal
        sym =>
          fstep; fstep
          · ftactic =>
              have hpclt : pc.toNat < len.toNat := hc
              have hml' : (array64 code cs ⋆ (K.WorkMem work unit.toNat hdr1 st1 ⋆ R)) ml :=
                kit_sep_swap12 hml
              clear hml
            fsteps_nogrp
            ftactic =>
              have hwm1 : (K.WorkMem work unit.toNat hdr1 st1 ⋆ (array64 code cs ⋆ R)) ml :=
                kit_sep_swap12_r hml'
              clear hml'
            fcall hStep using hwm1
            rename_i r hdr2 st2 mem2 hstepP
            fsteps_nogrp
            · tactic => exact hQ 0#64 hdr2 st2 mem2 (kit_sep_assoc_l hm) (fun h => absurd rfl h)
            · tactic => exact bv64_dec_measure hpclt
            · tactic =>
                obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := hstepP hc
                have hpc1 : (pc + 1).toNat = pc.toNat + 1 := bv64_add1_toNat pc (by omega)
                refine ⟨hdr2, st2, kit_sep_assoc_l hm, by omega, hwf2, hideal2,
                  K.extends_trans hext1 hext2, fun h0 =>
                    ⟨(hstk2 h0).1.trans (hrpn1 h0).1, fun i ctx => ?_⟩⟩
                rw [hpc1, (hstk2 h0).2 i ctx,
                  ← crp_rpnLoopK_step_drop ctx cs pc.toNat len.toNat hpclt hlenLe,
                  (hrpn1 h0).2 i ctx]
          · fsteps
            tactic =>
              have hpceq : pc.toNat = len.toNat := by omega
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
  unfold Func.wp crp_bv64_load_hyps_body; dsimp only
  sym =>
    fsteps_nogrp
    tactic =>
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
        (fun J hJ => ?_) (fun J ((pos : BitVec 64), (hi : BitVec 64), ()) ml hinv ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact ⟨hdr, st, hm, Nat.le_refl _, hps2, Nat.zero_le _, hwf, hideal, hsp0, hnh0, hns0,
              probBody_wordStream ps, fun _ _ _ _ hh => by simp at hh⟩
      · rcases hinv with ⟨hdr1, st1, hml, hpos2, hposLe, hhile, hwf1, hideal1, hsp1, hnh1, hns1,
          hskip1, hhyps1⟩
        clear hm hwf hideal
        sym =>
          fstep; fstep
          · ftactic =>
              have hhilt : hi.toNat < m.toNat := hc
              have hml' : (array64 prob ps ⋆ (K.WorkMem work unit.toNat hdr1 st1 ⋆ R)) ml :=
                kit_sep_swap12 hml
              clear hml
            fsteps_nogrp
            · tactic => exact hQ 0#64 hdr1 st1 ml (kit_sep_swap12_l hml') (fun h => absurd rfl h)
            · tactic => exact hQ 0#64 hdr1 st1 ml (kit_sep_swap12_l hml') (fun h => absurd rfl h)
            · ftactic =>
                rename_i _ hcPos
                have hposLt : pos.toNat < ps.length := by
                  change ¬pwords.toNat ≤ pos.toNat at hcPos; omega
                generalize hliV : ps[pos.toNat]'hposLt = li at ⊢
                have hliEq : li = ps[pos.toNat]'hposLt := hliV.symm
                have hliFit : pos.toNat + 1 + li.toNat ≤ ps.length := by
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  simp only [hliV, h1] at hc; omega
                have hsplit := array64_split prob ps (pos.toNat + 1) (by omega) (by omega)
                have hptrEq : prob + (pos + 1#64) * 8#64 =
                    prob + BitVec.ofNat 64 (8 * (pos.toNat + 1)) := by
                  rw [← bv64_ptr_add_mul8, bv64_add_ofNat_toNat pos 1 (by omega)]
                have hwmE : (K.WorkMem work unit.toNat hdr1 st1 ⋆
                    array64 (prob + (pos + 1#64) * 8#64) (ps.drop (pos.toNat + 1)) ⋆
                    (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) ml := by
                  rw [hptrEq]; have hml2 := hml'; rw [hsplit] at hml2
                  exact kit_sep_take_drop hml2
                have hliLe : li.toNat ≤ (ps.drop (pos.toNat + 1)).length := by simp; omega
                have hdropLt : (ps.drop (pos.toNat + 1)).length < 2 ^ 59 := by simp; omega
                obtain ⟨_, hmwf1, _, _, _⟩ := K.splitHdr (kit_sep_swap12_r hml')
                clear hml'
              fcall hEval using hwmE
              rename_i r hdr2 st2 mem2 hevalP
              ftactic =>
                have hml2 : (K.WorkMem work unit.toNat hdr2 st2 ⋆ array64 prob ps ⋆ R) mem2 := by
                  rw [hsplit]; rw [hptrEq] at hm; exact kit_sep_take_drop_inv hm
                clear hm hwmE hideal1
              fsteps
              · tactic => exact hQ 0#64 hdr2 st2 mem2 hml2 (fun h => absurd rfl h)
              · ftactic =>
                  obtain ⟨hwf2, _, hext2, hstk2⟩ := hevalP hc
                  obtain ⟨hh2L, hmwf2, Rh2, hsepH2, hreH2⟩ :=
                    K.splitHdr (by rw [sep_assoc] at hml2; exact hml2)
                  clear hml2 hevalP hc
                fsteps_nogrp
                · tactic =>
                    have hwm2 := hreH2 hdr2 mem2 hh2L hsepH2; rw [← sep_assoc] at hwm2
                    exact hQ 0#64 hdr2 st2 mem2 hwm2 (fun h => absurd rfl h)
                · tactic => exact bv64_dec_measure hhilt
                · tactic =>
                    rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ m3 pk4 hpk4 _ hm3
                    have hsp2 : hdr2.getD 2 0#64 = 1#64 := by
                      rw [← bv64_getElem_getD0 hdr2 (kit_hdr_lt hh2L (by decide)) rfl]; exact hc
                    have hnh2 : hdr2.getD 3 0#64 = hdr1.getD 3 0#64 :=
                      (K.extends_ttop_nh hext2).2.1
                    have hns2 : hdr2.getD 4 0#64 = 0#64 := (hstk2 rfl).1.trans hns1
                    have hpk1' : pk1 = hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64) := by
                      rw [hpk1, Nat.add_comm _ 256,
                        bv64_getElem_getD0 hdr2 (kit_hdr_lt hh2L (by decide)) rfl]
                    have hpk1L : pk1.length = 2048 := hpk1' ▸ kit_list_len_set hh2L
                    have hpk2' : pk2 = pk1.set (512 + hi.toNat) (hdr2.getD 128 0#64) := by
                      rw [hpk2, Nat.add_comm _ 512,
                        bv64_getElem_getD0 pk1 (kit_hdr_lt hpk1L (by decide)) rfl,
                        hpk1', bv64_getD_set_ne _ _ _ _ (kit_ne_add_lo (by decide))]
                    have hpk4' : pk4 = (((hdr2.set (256 + hi.toNat) (hdr2.getD 64 0#64)).set
                        (512 + hi.toNat) (hdr2.getD 128 0#64)).set 2 0#64).set
                        3 (BitVec.ofNat 64 hi.toNat + 1#64) := by
                      rw [hpk4, hpk3, hpk2', hpk1', BitVec.ofNat_toNat]; rfl
                    have hpk4L : pk4.length = 2048 := hpk4' ▸
                      kit_list_len_set (kit_list_len_set (kit_list_len_set (kit_list_len_set hh2L)))
                    have hwm3 := hreH2 pk4 m3 hpk4L hm3
                    rw [← sep_assoc] at hwm3
                    have hpost := K.load_hyp_post hh2L hmwf1 hmwf2 hwf1 hwf2 hext2
                      (Nat.lt_of_lt_of_le hhilt hm256) (by rw [hnh1]) hnh2 hns2 hsp2 hpk4'
                    have hposNew : (pos + 1 + li).toNat = pos.toNat + 1 + li.toNat := by
                      rw [bv64_add_toNat _ li (by rw [bv64_add1_toNat pos (by omega)]; omega),
                        bv64_add1_toNat pos (by omega)]
                    have hhiNew : (hi + 1).toNat = hi.toNat + 1 := bv64_add1_toNat hi (by omega)
                    refine ⟨pk4, st2, hwm3,
                      hposNew ▸ Nat.le_trans hpos2
                        (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)),
                      hposNew ▸ hliFit, hhiNew ▸ hhilt, hpost.1, hpost.2.1,
                      hpost.2.2.1, by rw [hpost.2.2.2.1, BitVec.ofNat_toNat]; rfl,
                      hpost.2.2.2.2.1, ?_, fun i ctx hhyps h hh => ?_⟩
                    · rw [hhiNew, crp_skipExprsK_succ_end, hskip1,
                        skipOneExprK_wordStream ps pos.toNat hposLt, ← hliEq, hposNew]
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
                            denoteExprK ctx li.toNat (wordStream (ps.drop (pos.toNat + 1))) := by
                          unfold denoteExprK; rw [← hs]
                        rw [hhead, hliEq, ← denoteHeadExprK_wordStream ctx ps pos.toNat hposLt,
                          ← hskip1]
                        exact hhyps.2
          · fsteps
            tactic =>
              have hhieq : hi.toNat = m.toNat := Nat.le_antisymm hhile (Nat.not_lt.mp hc)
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
        if (1 : BitVec 64) ≠ 0#64 then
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
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64),
    (pos : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr0, st0, ps, R, hm, hpsL, hps58, hsp0, hwf0, hideal0, hQ⟩
  unfold Func.wp crp_bv64_eval_diff_body; dsimp only
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 _ _ mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 _ _ mem hm (fun h => absurd rfl h)
    · ftactic =>
        rename_i hcPos0; have hcL0 := hc
        have hpos0Lt : pos.toNat < ps.length := by omega
        generalize hl0V : ps[pos.toNat]'hpos0Lt = l0 at ⊢
        have hl0Eq : l0 = ps[pos.toNat]'hpos0Lt := hl0V.symm
        have hl0Fit : pos.toNat + 1 + l0.toNat ≤ ps.length := by
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          simp only [h1, hl0V] at hcL0; omega
        have hspA := array64_split prob ps (pos.toNat + 1) (by omega) (by omega)
        have hptrA : prob + (pos + 1#64) * 8#64 =
            prob + BitVec.ofNat 64 (8 * (pos.toNat + 1)) := by
          rw [← bv64_ptr_add_mul8, bv64_add_ofNat_toNat pos 1 (by omega)]
        have hwmE0 : (K.WorkMem work unit.toNat hdr0 st0 ⋆
            array64 (prob + (pos + 1#64) * 8#64) (ps.drop (pos.toNat + 1)) ⋆
            (array64 prob (ps.take (pos.toNat + 1)) ⋆ R)) mem := by
          rw [hptrA]; have h := hm; rw [hspA] at h; exact kit_sep_take_drop_l h
        clear hm
      fcall hEval using hwmE0
      rename_i r0 hdr1 st1 m1 heval0
      ftactic =>
        have hwm1 : (K.WorkMem work unit.toNat hdr1 st1 ⋆ array64 prob ps ⋆ R) m1 := by
          rw [hspA]; rw [hptrA] at hm; exact kit_sep_take_drop_inv hm
        clear hm hwmE0 hwf0 hideal0
      fsteps_nogrp
      · tactic => exact hQ 0#64 _ _ m1 hwm1 (fun h => absurd rfl h)
      · ftactic =>
          obtain ⟨hwf1, hideal1, hext1, hstk1⟩ := heval0 hc
          obtain ⟨hh1L, hmwf1, Rh1, hsepH1, hreH1⟩ := K.splitHdr2 hwm1
          clear hwm1 heval0 hc
        fsteps_nogrp
        · tactic =>
            exact hQ 0#64 _ _ m1 (hreH1 hdr1 m1 hh1L hsepH1) (fun h => absurd rfl h)
        · tactic =>
            rename_i mR pkR hpkR _ hmR
            have hwm := hreH1 pkR mR (by rw [hpkR]; exact kit_list_len_set hh1L)
              (kit_sep_assoc_l hmR)
            exact hQ 0#64 _ _ mR hwm (fun h => absurd rfl h)
        · tactic =>
            rename_i mR pkR hpkR _ hmR _
            have hwm := hreH1 pkR mR (by rw [hpkR]; exact kit_list_len_set hh1L)
              (kit_sep_assoc_l hmR)
            exact hQ 0#64 _ _ mR hwm (fun h => absurd rfl h)
        · ftactic =>
            rename_i hcSp1 mR pkR hpkR _ hmR hcPos1
            have hcL1 := hc
            have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
              rw [← bv64_getElem_getD0 hdr1 (kit_hdr_lt hh1L (by decide)) rfl]; exact hcSp1
            have hpkR' : pkR = hdr1.set 2 0#64 := hpkR
            have hwmR := hreH1 pkR mR (by rw [hpkR']; exact kit_list_len_set hh1L)
              (kit_sep_assoc_l hmR)
            obtain ⟨hwfR, hidealR, hspR, _, _, _⟩ := K.reset_sp0 hh1L hwf1 hideal1
            rw [← hpkR'] at hwfR hidealR hspR
            have hpos1Eq : (pos + 1#64 + l0).toNat = pos.toNat + 1 + l0.toNat := by
              rw [bv64_add_toNat _ l0 (by rw [bv64_add_ofNat_toNat pos 1 (by omega)]; omega),
                bv64_add_ofNat_toNat pos 1 (by omega)]
            have hpos1Lt : pos.toNat + 1 + l0.toNat < ps.length := by
              have h1 : (1 : BitVec 64).toNat = 1 := rfl; simp only [h1] at hcPos1; omega
            generalize hl1V : ps[pos.toNat + l0.toNat + 1]'(by omega) = l1 at ⊢
            have hl1Eq : l1 = ps[pos.toNat + 1 + l0.toNat]'hpos1Lt :=
              hl1V.symm.trans (by congr 1; omega)
            have hl1Fit : pos.toNat + 1 + l0.toNat + 1 + l1.toNat ≤ ps.length := by
              have h1 : (1 : BitVec 64).toNat = 1 := rfl
              simp only [h1, hl1V] at hcL1; omega
            have hspB := array64_split prob ps (pos.toNat + 1 + l0.toNat + 1) (by omega) (by omega)
            have hptrB : prob + (pos + 1#64 + l0 + 1#64) * 8#64 =
                prob + BitVec.ofNat 64 (8 * (pos.toNat + 1 + l0.toNat + 1)) := by
              rw [← bv64_ptr_add_mul8, bv64_add_ofNat_toNat _ 1 (by rw [hpos1Eq]; omega), hpos1Eq]
            have hwmE1 : (K.WorkMem work unit.toNat pkR st1 ⋆
                array64 (prob + (pos + 1#64 + l0 + 1#64) * 8#64)
                  (ps.drop (pos.toNat + 1 + l0.toNat + 1)) ⋆
                (array64 prob (ps.take (pos.toNat + 1 + l0.toNat + 1)) ⋆ R)) mR := by
              rw [hptrB]; rw [hspB] at hwmR; exact kit_sep_take_drop_l hwmR
            clear hwmR hsepH1 hreH1 hideal1
          fcall hEval using hwmE1
          rename_i r1 hdr2 st2 m2 heval1
          ftactic =>
            have hwm2 : (K.WorkMem work unit.toNat hdr2 st2 ⋆ array64 prob ps ⋆ R) m2 := by
              rw [hspB]; rw [hptrB] at hm; exact kit_sep_take_drop_inv hm
            clear hm hwmE1 hidealR
          fsteps_nogrp
          · tactic => exact hQ 0#64 _ _ m2 hwm2 (fun h => absurd rfl h)
          · ftactic =>
              obtain ⟨hwf2, hideal2, hext2, hstk2⟩ := heval1 hc
              obtain ⟨hh2L, hmwf2, Rh2, hsepH2, hreH2⟩ :=
                K.splitHdr (by rw [sep_assoc] at hwm2; exact hwm2)
              clear hwm2 heval1 hc
            fsteps_nogrp
            · tactic =>
                have hwm := hreH2 hdr2 m2 hh2L hsepH2; rw [← sep_assoc] at hwm
                exact hQ 0#64 _ _ m2 hwm (fun h => absurd rfl h)
            · ftactic =>
                rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _ _ pk5 hpk5 _ _
                  _ pk6 hpk6 _ _ m3 pk7 hpk7 _ hm3
                have hsp2 : hdr2.getD 2 0#64 = 1#64 := by
                  rw [← bv64_getElem_getD0 hdr2 (kit_hdr_lt hh2L (by decide)) rfl]; exact hc
                have hpk1' : pk1 = hdr2.set 65 (hdr2.getD 64 0#64) := by
                  rw [hpk1, bv64_getElem_getD0 hdr2 (kit_hdr_lt hh2L (by decide)) rfl]
                have hpk1L : pk1.length = 2048 := hpk1' ▸ kit_list_len_set hh2L
                have hg128_pk1 : pk1[128]'(kit_hdr_lt hpk1L (by decide)) = hdr2.getD 128 0#64 := by
                  rw [bv64_getElem_getD0 pk1 (kit_hdr_lt hpk1L (by decide)) rfl, hpk1',
                    bv64_getD_set_ne _ _ _ _ (by decide)]
                have hpk7' : pk7 = ((((((hdr2.set 65 (hdr2.getD 64 0#64)).set 129
                    (hdr2.getD 128 0#64)).set 193 0#64).set 64 (hdr1.getD 64 0#64)).set
                    128 (hdr1.getD 128 0#64)).set 192 0#64).set 2 2#64 := by
                  rw [hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hg128_pk1, hpk1',
                    bv64_getElem_getD0 hdr1 (kit_hdr_lt hh1L (by decide)) rfl,
                    bv64_getElem_getD0 hdr1 (kit_hdr_lt hh1L (by decide)) rfl]
                have hpk7L : pk7.length = 2048 := hpk7' ▸ kit_list_len_set (kit_list_len_set
                  (kit_list_len_set (kit_list_len_set (kit_list_len_set
                    (kit_list_len_set (kit_list_len_set hh2L))))))
                have hwmS := hreH2 pk7 m3 hpk7L hm3
                have hb0_1 : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
                    (hdr1.getD 1 0#64).toNat := by
                  simpa only [Nat.add_zero] using
                    ((K.stateWf_stacks hwf1).2.2.2.1 0 (by rw [hsp1]; decide)).1
                have htt2 := (K.extends_ttop_nh hext2).1
                have hb0Bnd : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
                    (hdr2.getD 1 0#64).toNat := by
                  rw [hpkR', bv64_getD_set_ne _ _ _ _ (by decide)] at htt2
                  exact Nat.le_trans hb0_1 htt2
                have hb1Bnd : (hdr2.getD 64 0#64).toNat + (hdr2.getD 128 0#64).toNat ≤
                    (hdr2.getD 1 0#64).toNat := by
                  simpa only [Nat.add_zero] using
                    ((K.stateWf_stacks hwf2).2.2.2.1 0 (by rw [hsp2]; decide)).1
                obtain ⟨hwfS, hidealS, hspS, _, hstkS0, hstkS1⟩ :=
                  K.setup_sub2 hh2L hwf2 hideal2 hb0Bnd hb1Bnd (Or.inl rfl) (Or.inl rfl)
                    (fun _ _ _ h => absurd h (by decide)) (fun _ _ _ h => absurd h (by decide))
                rw [← hpk7'] at hwfS hidealS hspS hstkS0 hstkS1
                have hext02 : K.Extends hdr0 st0 hdr2 st2 :=
                  K.extends_trans (by rw [hpkR']; exact K.extends_set2 hext1 0#64) hext2
                have hext0S : K.Extends hdr0 st0 pk7 st2 := by
                  rw [hpk7']; exact K.extends_sub2 hext02
                clear hsepH2 hm3 hreH2 hideal2
              fcall hAdd using hwmS
              rename_i rS hdr3 st3 m4 hsubP
              ftactic => clear hwmS hwfS hidealS
              fsteps
              tactic =>
                refine hQ rS hdr3 st3 m4 (by rw [← sep_assoc] at hm; exact hm) fun hrS => ?_
                obtain ⟨_, hwf3, hideal3, hext3, hsp3, _, _, hsubDen⟩ := hsubP hrS
                exact eval_diff_post K hmwf1 hmwf2 hwfR hwf2 hwf3 hideal3 hext2 hext0S hext3
                  hpkR' hsp0 hspR hsp1 hsp2 hspS hsp3 hb0_1 hpos0Lt hpos1Lt hl0Eq hl1Eq hstkS0
                  hstkS1 hstk1 hstk2 hsubDen

/-- Shared WP proof for `crp_{bv64,int}_check_cert_eq`. -/
public theorem check_cert_eq_wp (K : CrpRpnKit) (Γ : Env)
    (hRpn : Γ.Has "crp_bv64_eval_rpn" K.evalRpnSpec)
    (hAddSub : Γ.Has "crp_bv64_op_addsub" K.opAddSubSpec) :
    ∀ xs m Q X, K.checkCertEqSpec xs m Q X → Func.wp Γ crp_bv64_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr0, st0, cs, R, hm, hcsL, hcs58, hsp0, hwf0, hideal0, hQ⟩
  obtain ⟨hh0L, hmwf0, R0, hsep0, hre0⟩ := K.splitHdr (by rw [sep_assoc] at hm; exact hm)
  clear hm
  unfold Func.wp crp_bv64_check_cert_eq_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pkR hpkR _ hm1
      have hpkR' : pkR = hdr0.set 2 0#64 := hpkR
      have hwmR : (K.WorkMem work unit.toNat pkR st0 ⋆ array64 cert cs ⋆ R) m1 := by
        have h := hre0 pkR m1 (hpkR' ▸ kit_list_len_set hh0L) hm1; rwa [← sep_assoc] at h
      obtain ⟨hwfR, hidealR, _, hnhR, _, hhypR⟩ := K.reset_sp0 hh0L hwf0 hideal0
      rw [← hpkR'] at hwfR hidealR hnhR hhypR
      have hcsLe : cwords.toNat ≤ cs.length := Nat.le_of_eq hcsL.symm
      have hcs59 : cs.length < 2 ^ 59 := Nat.lt_trans hcs58 (by decide)
      clear hsep0 hm1 hre0
    fcall hRpn using hwmR
    rename_i rC hdr1 st1 m2 hevalC
    ftactic => clear hwmR hidealR hcsLe hcs59
    fsteps_nogrp
    · tactic =>
        exact hQ 0#64 _ _ m2 (by rw [← sep_assoc] at hm; exact hm) (fun h => absurd h (by decide))
    · ftactic =>
        obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hc
        obtain ⟨hh1L, hmwf1, R1, hsep1, hre1⟩ := K.splitHdr hm
        clear hm hevalC hc
      fsteps_nogrp
      · tactic =>
          have hwm := hre1 hdr1 m2 hh1L hsep1; rw [← sep_assoc] at hwm
          exact hQ 0#64 _ _ m2 hwm (fun h => absurd h (by decide))
      · tactic =>
          have hwm := hre1 hdr1 m2 hh1L hsep1; rw [← sep_assoc] at hwm
          exact hQ 0#64 _ _ m2 hwm (fun h => absurd h (by decide))
      · ftactic =>
          rename_i hcSp1 _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ m3 pk4 hpk4 _ hm3
          have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (kit_hdr_lt hh1L (by decide)) rfl]; exact hcSp1
          have hid1 : hdr1.getD 192 0#64 = 1#64 := by
            rw [← bv64_getElem_getD0 hdr1 (kit_hdr_lt hh1L (by decide)) rfl]; exact hc
          have hpk4' : pk4 = (((hdr1.set 65 (hdr0.getD 64 0#64)).set
              129 (hdr0.getD 128 0#64)).set 193 0#64).set 2 2#64 := by
            rw [hpk4, hpk3, hpk2, hpk1, bv64_getElem_getD0 hdr0 (kit_hdr_lt hh0L (by decide)) rfl,
              bv64_getElem_getD0 hdr0 (kit_hdr_lt hh0L (by decide)) rfl]
          have hpk4Full := hpk4'.trans (crp_pk4_full hh1L)
          have hpk4L : pk4.length = 2048 := hpk4' ▸
            kit_list_len_set (kit_list_len_set (kit_list_len_set (kit_list_len_set hh1L)))
          have hwmS : (K.WorkMem work unit.toNat pk4 st1 ⋆ (array64 cert cs ⋆ R)) m3 :=
            hre1 pk4 m3 hpk4L hm3
          have hgbBnd : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤
              (hdr1.getD 1 0#64).toNat := by
            have h1 : (hdr0.getD 64 0#64).toNat + (hdr0.getD 128 0#64).toNat ≤
                (hdr0.getD 1 0#64).toNat := by
              simpa only [Nat.add_zero] using
                ((K.stateWf_stacks hwf0).2.2.2.1 0 (by rw [hsp0]; decide)).1
            have h2 := (K.extends_ttop_nh hext1).1
            rw [hpkR', bv64_getD_set_ne _ _ _ _ (by decide)] at h2; exact Nat.le_trans h1 h2
          have hcbBnd : (hdr1.getD 64 0#64).toNat + (hdr1.getD 128 0#64).toNat ≤
              (hdr1.getD 1 0#64).toNat := by
            simpa only [Nat.add_zero] using
              ((K.stateWf_stacks hwf1).2.2.2.1 0 (by rw [hsp1]; decide)).1
          obtain ⟨hwfS, hidealS, hspS, _, hstkS0, hstkS1⟩ :=
            K.setup_sub2 hh1L hwf1 hideal1 hcbBnd hgbBnd (Or.inr hid1) (Or.inl rfl)
              (fun i ctx hhyps1 _ => (hideal1 i ctx hhyps1).1 0 (by rw [hsp1]; decide) hid1)
              (fun _ _ _ h => absurd h (by decide))
          rw [← hpk4Full] at hwfS hidealS hspS hstkS0 hstkS1
          clear hsep1 hm3 hre1
        fcall hAddSub using hwmS
        rename_i rF hdr2 st2 m4 hsubF
        ftactic => clear hwmS hwfS hidealS
        fsteps_nogrp
        · tactic =>
            exact hQ 0#64 _ _ m4 (by rw [← sep_assoc] at hm; exact hm)
              (fun h => absurd h (by decide))
        · ftactic =>
            obtain ⟨_, _, _, _, _, _, _, hsubFDen⟩ := hsubF hc
            obtain ⟨hh2L, _, R2, hsep2, hre2⟩ := K.splitHdr hm
            clear hm hsubF hc
          fsteps
          · tactic =>
              have hlen0 : hdr2.getD 128 0#64 = 0#64 := by
                rw [← bv64_getElem_getD0 hdr2 (kit_hdr_lt hh2L (by decide)) rfl]; exact hc
              have hwm2 := hre2 hdr2 m4 hh2L hsep2; rw [← sep_assoc] at hwm2
              exact hQ 1#64 _ _ m4 hwm2 fun _ =>
                K.cert_eq_finish hmwf0 hmwf1 hwf0 hwfR hwf1 hideal1 hext1 hpkR' hsp0 hnhR hhypR
                  hsp1 hid1 hspS hlen0 hstkS0 hstkS1 hsubFDen
          · tactic =>
              have hwm2 := hre2 hdr2 m4 hh2L hsep2; rw [← sep_assoc] at hwm2
              exact hQ 0#64 _ _ m4 hwm2 (fun h => absurd h (by decide))

end CrpRpnKit

/-- Shared WP proof for `crp_{bv64,int}_check` over any validity predicate `Valid`. -/
public theorem crp_check_kit_wp (Valid : List (BitVec 64) → Prop) (Γ : Env)
    (hWords : Γ.Has "crp_bv64_check_words" (crpCheckWordsSpec Valid)) :
    ∀ xs m Q X, crpCheckSpec Valid xs m Q X → Func.wp Γ crp_bv64_check_body xs m Q X := by
  rintro ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩
  unfold Func.wp crp_bv64_check_body; dsimp only
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
    · ftactic =>
        rename_i hcP hcC
        obtain ⟨ps, cs, ws, hpsEq, hcsEq, hwsEq, hpsL, hcsL, hwsL, hpsB, hcsB, hwsB, hmArr⟩ :=
          Common.bytes3_align8_unpack hm hpl hcl hwl hpb60 hcb60 hwb60 hcP hcC hc
      fcall hWords using hmArr
      rename_i r ws' m' hws'L hvalid
      fsteps
      tactic =>
        have hwb'L : (bytes64 ws').length = wb.length := by
          rw [← hwsB, bytes64_length, bytes64_length, hws'L]
        have hmB : (bytes prob pb ⋆ bytes cert cb ⋆ bytes work (bytes64 ws') ⋆ R) m' := by
          rw [array64_eq_bytes prob ps (by omega), array64_eq_bytes cert cs (by omega),
            array64_eq_bytes work ws' (by omega), hpsB, hcsB] at hm
          exact CrpRpnKit.kit_sep_assoc_l4 hm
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
  workMem_iff := fun _ _ _ _ _ => by
    simp only [Bv64WorkMem, Bv64RpnMemWf, Bv64RpnWorkTail, sep_assoc, and_assoc]
  stateWf_stacks := fun hwf =>
    ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
     hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2⟩
  stateWf_of_hdr_core := fun hwf h0 h1 _ hst =>
    ⟨by rw [h0]; exact hwf.1, by rw [h0]; exact hwf.2.1, hwf.2.2.1,
     by rw [h1]; exact hwf.2.2.2.1, hst.1, hst.2.1, hst.2.2.1,
     fun k hk => by rw [h0]; rw [h1] at hk; exact hwf.2.2.2.2.2.2.2.1 k hk,
     hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  extends_refl := fun hdr st => bv64Extends_refl hdr st.pool st.tmon st.tcoef
  extends_trans := fun e1 e2 => bv64Extends_trans e1 e2
  extends_hdr_eq := fun e1 hg =>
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
  extends_step_grow := fun h0 h1 h3 _ h4 hhyp hstep =>
    ⟨by rw [h0]; exact Nat.le_refl _, by rw [h1]; exact Nat.le_refl _,
     rfl, rfl, rfl, h3, h4, hhyp, hstep⟩
  extends_ttop_nh := fun e1 => ⟨e1.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.1⟩
  sliceDen_zero := fun _ _ _ _ => by simp [polySlice_zero, polyDenA]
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
