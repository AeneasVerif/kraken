module

import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
import LeanQbe.T.Logic.Bytes
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# framecalc v2: Bedrock2 `MemOps` (pointer-bumping loops)

Frame specs (memory safety + frame, no functional content) for the pointer-bumping byte loops of
`LeanQbeTest/T/FrameCalc/Bedrock2/MemOps.lean`: `memconst4`, `memswap`, `memequal`, and an
incomplete `memmove`.

* The loop invariant keeps the buffers at their **fixed base** (`bytes x xs'`) and ties the moving
  pointer to it (`x' = x + (n - n')`, or `q = p + i`). framecalc then carves the byte at the moving
  pointer with offset `(x' - x).toNat`, decided by the solvers.
* `memconst4_suffix`, `memswap_suffix`: the Bedrock2-style invariant over the written prefix and the
  suffix at the current pointer (`bytes p pre ⋆ bytes q suf`). framecalc merges adjacent pieces
  (`bytesMerge`); empty *source* leftovers whose length is only provably zero (`bytes q w` with
  `w.length = 4 - 4`) use the global `emp` rule `bytes_len0`.
* `memequal` has two overlapping read-only views (`bytes x xs ⋆ Rx`, `bytes y ys ⋆ Ry` of the same
  memory). Each load frames from the matching view without manual `using` or `toNat` facts.
* `memmove` (two overlapping views, writes through one, reads through the other): the forward loop
  is done except the source view after the store, which framecalc cannot transport (the store is
  not in the view's footprint, it is in its opaque frame). Deferred and commented out below.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2MemOpsTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! b2memops "
u64 memequal(u8 *x, u8 *y, u64 n) {
  u64 r = 0ULL;
  while (n != 0ULL) {
    r = r | ((u64)*x ^ (u64)*y);
    x = x + 1ULL;
    y = y + 1ULL;
    n = n - 1ULL;
  }
  return (u64)(r == 0ULL);
}

void memswap(u8 *x, u8 *y, u64 n) {
  while (n != 0ULL) {
    u8 vx = *x;
    u8 vy = *y;
    *x = vy;
    *y = vx;
    x = x + 1ULL;
    y = y + 1ULL;
    n = n - 1ULL;
  }
}

void memmove(u64 dst, u64 src, u64 n) {
  u64 x = src - dst;
  if (x != 0ULL) {
    if (x < x + n) {
      while (n != 0ULL) {
        *(u8 *)dst = *(u8 *)src;
        src = src + 1ULL;
        dst = dst + 1ULL;
        n = n - 1ULL;
      }
    } else {
      dst = dst + (n - 1ULL);
      src = src + (n - 1ULL);
      while (n != 0ULL) {
        *(u8 *)dst = *(u8 *)src;
        src = src - 1ULL;
        dst = dst - 1ULL;
        n = n - 1ULL;
      }
    }
  }
}

void memconst4(u8 *p) {
  u64 i = 0ULL;
  while (i < 4ULL) {
    *p = (u8)(1144201745ULL >> (i << 3ULL));
    p = p + 1ULL;
    i = i + 1ULL;
  }
}
"

fc_budget 8900 in
/-- One buffer, pointer bumping with an index counter (`q = p + i`). -/
theorem memconst4_safe (Γ : Env) (X : XPost) (p : BitVec 64) (ds : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : ds.length = 4)
    (hm : (bytes p ds ⋆ R) m) :
    Func.wp Γ memconst4_body (p, ()) m
      (fun _ m' => ∃ ds' : List UInt8, ds'.length = ds.length ∧ (bytes p ds' ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (q, i, ()) m' => ∃ ds' : List UInt8, ds'.length = ds.length ∧ (bytes p ds' ⋆ R) m' ∧
        q = p + i ∧ i.toNat ≤ 4)
      (fun (_, i, ()) _ => 4 - i.toNat) (fun J hJ => ?_) (fun J (q, i, ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)

fc_budget 27000 in
/-- Two disjoint read-write buffers, both pointers bumped. -/
theorem memswap_safe (Γ : Env) (X : XPost) (x y n : BitVec 64) (xs ys : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hx : xs.length = n.toNat) (hy : ys.length = n.toNat)
    (hm : (bytes x xs ⋆ bytes y ys ⋆ R) m) :
    Func.wp Γ memswap_body (x, y, n, ()) m
      (fun _ m' => ∃ xs' ys' : List UInt8, xs'.length = xs.length ∧ ys'.length = ys.length ∧
        (bytes x xs' ⋆ bytes y ys' ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (x', y', n', ()) m' => ∃ xs' ys' : List UInt8, xs'.length = xs.length ∧
        ys'.length = ys.length ∧ (bytes x xs' ⋆ bytes y ys' ⋆ R) m' ∧
        x' = x + (n - n') ∧ y' = y + (n - n') ∧ n'.toNat ≤ n.toNat)
      (fun (_, _, n', ()) _ => n'.toNat) (fun J hJ => ?_) (fun J (x', y', n', ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)

fc_budget 24000 in
/-- Two read-only buffers given as two overlapping views of the same memory (they may alias). -/
theorem memequal_safe (Γ : Env) (X : XPost) (x y n : BitVec 64) (xs ys : List UInt8)
    (Rx Ry : Mem 64 → Prop) (m : Mem 64) (hx : xs.length = n.toNat) (hy : ys.length = n.toNat)
    (hmx : (bytes x xs ⋆ Rx) m) (hmy : (bytes y ys ⋆ Ry) m) :
    Func.wp Γ memequal_body (x, y, n, ()) m
      (fun _ m' => (bytes x xs ⋆ Rx) m' ∧ (bytes y ys ⋆ Ry) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (x', y', n', _, ()) m' => (bytes x xs ⋆ Rx) m' ∧ (bytes y ys ⋆ Ry) m' ∧
        x' = x + (n - n') ∧ y' = y + (n - n') ∧ n'.toNat ≤ n.toNat)
      (fun (_, _, n', _, ()) _ => n'.toNat) (fun J hJ => ?_)
      (fun J (x', y', n', r, ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)

fc_budget 23400 in
/-- `memconst4` with Bedrock2's invariant: the written prefix and the suffix at the current pointer
as two buffers. framecalc merges `bytes p pre ⋆ bytes q [b]` on the back-edge and `bytes p pre ⋆
bytes q []` at the exit. -/
theorem memconst4_suffix (Γ : Env) (X : XPost) (p : BitVec 64) (ds : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : ds.length = 4)
    (hm : (bytes p ds ⋆ R) m) :
    Func.wp Γ memconst4_body (p, ()) m
      (fun _ m' => ∃ ds' : List UInt8, ds'.length = ds.length ∧ (bytes p ds' ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (q, i, ()) m' => ∃ pre suf : List UInt8,
        pre.length = i.toNat ∧ suf.length = 4 - i.toNat ∧
        (bytes p pre ⋆ bytes q suf ⋆ R) m' ∧ q = p + i ∧ i.toNat ≤ 4)
      (fun (_, i, ()) _ => 4 - i.toNat) (fun J hJ => ?_) (fun J (q, i, ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)
  all_goals tactic => bv_omega

-- new theorem (2026-11-28): 78.6M heartbeats, about 6x the fixed-base memswap_safe (151 solver
-- queries, 94 failing: merge-piece lengths, cross-buffer addresses) — perf follow-up
fc_budget 65000 in
/-- `memswap` with prefix/suffix buffers at the current pointers. -/
theorem memswap_suffix (Γ : Env) (X : XPost) (x y n : BitVec 64) (xs ys : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (hx : xs.length = n.toNat) (hy : ys.length = n.toNat)
    (hm : (bytes x xs ⋆ bytes y ys ⋆ R) m) :
    Func.wp Γ memswap_body (x, y, n, ()) m
      (fun _ m' => ∃ xs' ys' : List UInt8, xs'.length = xs.length ∧ ys'.length = ys.length ∧
        (bytes x xs' ⋆ bytes y ys' ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_loop_inv
      (fun (x', y', n', ()) m' => ∃ px sx py sy : List UInt8,
        px.length = n.toNat - n'.toNat ∧ sx.length = n'.toNat ∧
        py.length = n.toNat - n'.toNat ∧ sy.length = n'.toNat ∧
        (bytes x px ⋆ bytes x' sx ⋆ bytes y py ⋆ bytes y' sy ⋆ R) m' ∧
        x' = x + (n - n') ∧ y' = y + (n - n') ∧ n'.toNat ≤ n.toNat)
      (fun (_, _, n', ()) _ => n'.toNat) (fun J hJ => ?_) (fun J (x', y', n', ()) m' hi ih => ?_)
  all_goals fsteps
  all_goals first (framecalc) (tactic => bv_omega)
  all_goals tactic => bv_omega

#eval Lean.collectAxioms ``memconst4_safe
#eval Lean.collectAxioms ``memswap_safe
#eval Lean.collectAxioms ``memequal_safe
#eval Lean.collectAxioms ``memconst4_suffix
#eval Lean.collectAxioms ``memswap_suffix

/-! ## DEFERRED: `memmove` (overlapping read/write views)

Overlap allowed: two `⋆` views of the same memory, `bytes src s ⋆ Rs` and `bytes dst d ⋆ R`. The
forward invariant carries a view of the source suffix in the current memory,
`∃ s' Rs', (bytes src' s' ⋆ Rs') m'`. The load from `src'` is framed by it, the store to `dst'` by
the destination view. After the store only the destination view is transported (`stepStore` keeps
the hypotheses that frame the store; `dst'` lies in the source view's opaque frame `Rs'`), so the
source view for the next iteration is lost (`srcview` below). Closing it needs a store rule for a
view whose footprint is disjoint from the store (`Mem.storeBytes_sep_outside`, proved in scratch).
The backward loop has the same blocker, so the theorem sketch is commented out until that store
rule lands. -/

/-
fc_budget 39000 in
theorem memmove_safe (Γ : Env) (X : XPost) (dst src n : BitVec 64) (d s : List UInt8)
    (R Rs : Mem 64 → Prop) (m : Mem 64) (hs : s.length = n.toNat) (hd : d.length = n.toNat)
    (hn : n.toNat ≤ 2 ^ 63) (hms : (bytes src s ⋆ Rs) m) (hmd : (bytes dst d ⋆ R) m) :
    Func.wp Γ memmove_body (dst, src, n, ()) m
      (fun _ m' => ∃ d' : List UInt8, d'.length = d.length ∧ (bytes dst d' ⋆ R) m') X := by
  sym =>
  fsteps
  -- forward copy
  next =>
    ftactic =>
      refine wp_loop_inv
        (fun (dst', src', n', ()) m' => ∃ d' : List UInt8, d'.length = d.length ∧
          (bytes dst d' ⋆ R) m' ∧
          (∃ (s' : List UInt8) (Rs' : Mem 64 → Prop),
            s'.length = n'.toNat ∧ (bytes src' s' ⋆ Rs') m') ∧
          dst' = dst + (n - n') ∧ src' = src + (n - n') ∧ n'.toNat ≤ n.toNat)
        (fun (_, _, n', ()) _ => n'.toNat) (fun J hJ => ?_)
        (fun J (dst', src', n', ()) m' hi ih => ?_)
    next =>
      fsteps
      framecalc
    next =>
      fsteps
      -- measure
      next => first (framecalc) (tactic => bv_omega)
      -- back-edge invariant: everything but the source view is framecalc / bv_omega
      next =>
        ftactic => apply Exists.intro; refine ⟨?_, ?dst, ?srcview, ?_, ?_, ?_⟩
        -- GAP: the source suffix at `src' + 1` in the memory after the store at `dst'`
        case srcview => tactic => sorry
        case dst => framecalc
        all_goals first (framecalc) (tactic => bv_omega)
      -- loop exit (`n' = 0`)
      next => framecalc
  -- backward copy: same blocker as the forward back-edge
  next => tactic => sorry
  -- `src = dst`: no-op
  next => framecalc

#eval Lean.collectAxioms ``memmove_safe
-/

end FCB2MemOpsTest
