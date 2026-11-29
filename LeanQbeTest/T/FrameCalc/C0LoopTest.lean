module

import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: loops (Bedrock2/LiveVerif `memset`, `memcpy`)

The first programs with symbolic offsets: stores and loads at `a + i` for a loop index `i`.

* `fsteps` stops at the loop (`Expr.group` with a back-edge).
* `ftactic => refine wp_loop_inv Inv μ (fun J hJ => ?_) (fun J xs m hi ih => ?_)` supplies the
  invariant. `ftactic` keeps the goals a tactic leaves, each with the parent's E-graph.
* `all_goals fsteps` steps the entry and the body. Invariant hypotheses are split (`∃`, `∧`), and a
  jump to the loop head applies `hJ` / `ih`. What is left are the verification conditions: the
  invariant at entry and on the back-edge, the measure decrease, and the postcondition.
* `framecalc` closes the heap ones (witness from the named buffer), `bv_omega` the measure.

Spec: memory safety plus frame (the buffers keep their lengths), as for ARP.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCC0LoopTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! loopmod "
void memset(u8 *a, u64 b, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    a[i] = (u8)b;
    i = i + 1ULL;
  }
}

void memcpy(u8 *dst, u8 *src, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
}
"

fc_budget 5800 in
theorem memset_safe (Γ : Env) (X : XPost) (a b n : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = n.toNat)
    (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ memset_body (a, b, n, ()) m
      (fun _ m' => ∃ bs' : List UInt8, bs'.length = bs.length ∧ (bytes a bs' ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (i, ()) m' => ∃ bs' : List UInt8, bs'.length = bs.length ∧ (bytes a bs' ⋆ R) m' ∧
        i.toNat ≤ n.toNat)
      (fun (i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)

#eval Lean.collectAxioms ``memset_safe

fc_budget 8100 in
/-- Two buffers: loads from `src`, stores to `dst`, at the same symbolic offset. -/
theorem memcpy_safe (Γ : Env) (X : XPost) (dst src n : BitVec 64) (d s : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hd : d.length = n.toNat) (hs : s.length = n.toNat)
    (hm : (bytes dst d ⋆ bytes src s ⋆ R) m) :
    Func.wp Γ memcpy_body (dst, src, n, ()) m
      (fun _ m' => ∃ d' : List UInt8, d'.length = d.length ∧ (bytes dst d' ⋆ bytes src s ⋆ R) m')
      X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (i, ()) m' => ∃ d' : List UInt8, d'.length = d.length ∧
        (bytes dst d' ⋆ bytes src s ⋆ R) m' ∧ i.toNat ≤ n.toNat)
      (fun (i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)

#eval Lean.collectAxioms ``memcpy_safe

/-! ## Stuck memory step: supply the guard with `ftactic => have …`, then `fsteps` -/

c0_decl! stuckmod "
u8 read_at(u8 *a, u64 idx) {
  return a[idx];
}

u8 load_last(u8 *a, u64 n) {
  if (n != 0ULL) {
    return *(a + (n - 1ULL));
  }
  return 0;
}

u8 load_second(u8 *a, u8 *b) {
  return *b;
}

u8 load_two_store_one(u8 *a, u8 *b) {
  u8 x = *a;
  u8 y = *(a + 1ULL);
  *b = (u8)(x + y);
  return *b;
}

u64 ret_zero() {
  return 0ULL;
}

u64 join_store(u64 *a, u64 flag) {
  u64 v = 0ULL;
  if (flag != 0ULL) {
    v = 1ULL;
  } else {
    v = 2ULL;
  }
  *a = v;
  return v;
}
"

/-- proc FC.Bytes.bytesSlice on bytes a bs: blocked by idx.toNat + 1 ≤ bs.length (guard) -/
#guard_msgs (substring := true) in
example (Γ : Env) (X : XPost) (a idx : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : id (idx.toNat + 1) ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ read_at_body (a, idx, ()) m (fun _ m' => (bytes a bs ⋆ R) m') X := by
  sym =>
  fsteps
  fstep

fc_budget 2500 in
theorem read_at_after_fact (Γ : Env) (X : XPost) (a idx : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : id (idx.toNat + 1) ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ read_at_body (a, idx, ()) m (fun _ m' => (bytes a bs ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic => have hb : idx.toNat + 1 ≤ bs.length := hlen
  fsteps
  framecalc

#eval Lean.collectAxioms ``read_at_after_fact

fc_budget 3600 in
/-- Branch on `n ≠ 0` teaches the E-graph `n.toNat ≠ 0`, so `a + (n - 1)` frames without a
manual `toNat` fact. -/
theorem load_last_safe (Γ : Env) (X : XPost) (a n : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = n.toNat) (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ load_last_body (a, n, ()) m (fun _ m' => (bytes a bs ⋆ R) m') X := by
  sym =>
  fsteps
  all_goals framecalc

#eval Lean.collectAxioms ``load_last_safe

fc_budget 1100 in
/-- `fstep using ‹type›` selects an ambiguous hypothesis by type without naming it. -/
theorem load_second_using_type (Γ : Env) (X : XPost) (a b : BitVec 64) (va vb : UInt8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (_h1 : (bytes a [va] ⋆ R) m) (_h2 : (bytes b [vb] ⋆ R) m) :
    Func.wp Γ load_second_body (a, b, ()) m (fun _ m' => (bytes b [vb] ⋆ R) m') X := by
  sym =>
  fstep
  fstep using ‹(bytes b [vb] ⋆ R) m›
  fsteps
  framecalc

#eval Lean.collectAxioms ``load_second_using_type

fc_budget 4600 in
/-- Containment `m =*> _` is destructured once on entry, not re-opened on each load. -/
theorem load_two_store_one_safe (Γ : Env) (X : XPost) (a b : BitVec 64) (va : List UInt8)
    (vb : UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : va.length = 2) (ha : m =*> bytes a va) (hb : (bytes b [vb] ⋆ R) m) :
    Func.wp Γ load_two_store_one_body (a, b, ()) m
      (fun _ m' => ∃ bs' : List UInt8, bs'.length = 1 ∧ (bytes b bs' ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

#eval Lean.collectAxioms ``load_two_store_one_safe

fc_budget 800 in
/-- `applyJoinHyp?` does not apply a postcondition hypothesis that leaves unassigned non-proof
arguments (`s'`). -/
theorem ret_zero_post_underdet (Γ : Env) (X : XPost) (Q : Post [i64]) (s : BitVec 64)
    (m : Mem 64)
    (hQ : ∀ (r : BitVec 64) (s' : BitVec 64) (m' : Mem 64), s' ≠ 0#64 → m' = m → Q (r, ()) m')
    (hs : s ≠ 0#64) :
    Func.wp Γ ret_zero_body () m Q X := by
  sym =>
  fsteps
  tactic => exact hQ 0#64 s m hs rfl

#eval Lean.collectAxioms ``ret_zero_post_underdet

fc_budget 3500 in
/-- `fsteps_nogrp` stops before `Expr.group` so a user can supply `wp_join_group`, and `fframe`
frames on the ambient `sym =>` E-graph without re-internalising the context. -/
theorem fsteps_nogrp_and_fframe (Γ : Env) (X : XPost) (a flag v0 : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell64 a v0 ⋆ R) m) :
    Func.wp Γ join_store_body (a, flag, ()) m
      (fun r m' => (r.1 = 1#64 ∨ r.1 = 2#64) ∧ (cell64 a r.1 ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  ftactic =>
    refine wp_join_group (ts := [i64])
      (fun (v, ()) m1 => (v = 1#64 ∨ v = 2#64) ∧ (cell64 a v0 ⋆ R) m1)
      (fun J (v, ()) m1 ⟨hv, hm1⟩ => ?_) (fun J hJ => ?_)
  · fsteps
    ftactic => refine ⟨hv, ?_⟩
    fframe
  · fsteps
    · ftactic => refine ⟨Or.inl rfl, ?_⟩
      fframe
    · ftactic => refine ⟨Or.inr rfl, ?_⟩
      fframe

#eval Lean.collectAxioms ``fsteps_nogrp_and_fframe

end FCC0LoopTest
