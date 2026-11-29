module

import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.MemLemmas

/-!
# framecalc: Bedrock2 `stackalloc` examples (C0 ports), memory safety + frame

Port: `LeanQbeTest/T/FrameCalc/Bedrock2/StackAlloc.lean` (`stackalloc.v`, `swap.v`,
`indirect_add.v`). Each `stackalloc N as x` is a caller-provided scratch parameter with
precondition `region x N` (see the port's doc).

Spec style (frame only): scratch regions come back as `region x N`; cells come back with
existential contents; return values are unconstrained, except `stackdisj`'s `a ≠ b`, which is
the whole point of that example.

Bridges and remaining workarounds:

* Typed `cell (t := i64)` predicates use the shared `C0Bridges` (`cell_i64_eq` alias to `cell64`
  and `cell64_of_bytes` decoder).
* `indirect_add`'s three overlapping views of one heap: several different hypotheses frame each
  access, so `fstep using h` picks the exact one (ambiguity by design).
* `indirect_add_three_s`: `region v 8` is opened by hand before `c0_hcall` (callee witnesses in
  `indirectAddSpec` are caller metavariables created before the opening, rule 4), and the
  conjunction of views under `⋆` is projected by hand (`sep_view`).
* `stackdisj`: `a ≠ b` from `region a 4 ⋆ region b 4` is a hand lemma (framecalc derives no
  pure facts from separation); `MemLemmas.sep_iff` is used for it.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace FCB2StackAllocTest

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0

c0_decl! b2stackalloc "
void stacktrivial(u8 *t) {
}

(u64, u64) stacknondet(u8 *t) {
  u64 a = (u64)*(u32 *)t >> 8ULL;
  *t = (u8)42ULL;
  u64 b = (u64)*(u32 *)t >> 8ULL;
  return (a, b);
}

(u64, u64) stackdisj(u64 a, u64 b) {
  return (a, b);
}

void swap(u64 *a, u64 *b) {
  u64 t = *b;
  *b = *a;
  *a = t;
}

(u64, u64) stackswap(u64 a, u64 b, u64 *x, u64 *y) {
  *x = a;
  *y = b;
  swap(y, x);
  a = *x;
  b = *y;
  return (b, a);
}

void indirect_add(u64 *a, u64 *b, u64 *c) {
  *a = *b + *c;
}

void indirect_add_three_s(u64 *out, u64 *a, u64 *b, u64 *c, u64 *v) {
  indirect_add(v, a, b);
  indirect_add(out, v, c);
}
"

/-! ## Helper lemmas (not framecalc rules) -/

fc_budget 250 in
theorem mem_of_region {a : BitVec 64} {n : Nat} {m : Mem 64} (h : region a n m) (hn : 0 < n) :
    a ∈ m := by
  obtain ⟨bs, hl, rfl⟩ := h
  rw [mem_At_iff]
  exact ⟨0, by omega, by simp⟩

fc_budget 280 in
theorem ne_of_sep {p q : Mem 64 → Prop} {m : Mem 64} {a b : BitVec 64} (h : (p ⋆ q) m)
    (hp : ∀ m1, p m1 → a ∈ m1) (hq : ∀ m2, q m2 → b ∈ m2) : a ≠ b := by
  obtain ⟨m1, m2, _, hi, h1, h2⟩ := sep_iff.mp h
  rintro rfl
  have := eq_empty_iff_forall_not_mem.mp hi a
  rw [inter_eq, mem_inter_iff] at this
  exact this ⟨hp _ h1, hq _ h2⟩

-- GAP: framecalc derives no pure inequalities from separation (`region_sep_ne` is manual).
fc_budget 200 in
/-- Two non-empty separated regions start at different addresses. -/
theorem region_sep_ne {a b : BitVec 64} {n k : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a n ⋆ region b k ⋆ R) m) (hn : 0 < n) (hk : 0 < k) : a ≠ b := by
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp h
  exact ne_of_sep h12 (fun _ h => mem_of_region h hn) (fun _ h => mem_of_region h hk)

-- GAP: framecalc does not project conjuncts under `⋆` (`sep_view` is manual).
fc_budget 200 in
/-- A view of the frame: weaken the right operand of `⋆`. -/
theorem sep_view {P Q R : Mem 64 → Prop} {m : Mem 64} (hf : ∀ m', P m' → Q m') (h : (R ⋆ P) m) :
    (R ⋆ Q) m := by
  obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨a, b, hu, hd, ha, hf b hb⟩

/-! ## `stacktrivial`, `stacknondet`, `stackdisj` -/

fc_budget 430 in
theorem stacktrivial_safe (Γ : Env) (X : XPost) (t : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (region t 4 ⋆ R) m) :
    Func.wp Γ stacktrivial_body (t, ()) m (fun _ m' => (region t 4 ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 1600 in
/-- Two `u32` loads around a byte store into the 4-byte scratch region. -/
theorem stacknondet_safe (Γ : Env) (X : XPost) (t : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (region t 4 ⋆ R) m) :
    Func.wp Γ stacknondet_body (t, ()) m
      (fun _ m' => (region t 4 ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 470 in
theorem stackdisj_safe (Γ : Env) (X : XPost) (a b : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64) (hm : (region a 4 ⋆ region b 4 ⋆ R) m) :
    Func.wp Γ stackdisj_body (a, b, ()) m
      (fun r m' => r.1 ≠ r.2.1 ∧ (region a 4 ⋆ region b 4 ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic => refine ⟨region_sep_ne hm (by decide) (by decide), ?_⟩
  framecalc

/-! ## `swap` and `stackswap` -/

/-- `swap`'s frame spec (Bedrock2 `swap.v`, contents existential). -/
def swapSpec : Spec [i64, i64] [] := fun (pa, pb, ()) m Q _ =>
  ∃ (a b : BitVec 64) (R : Mem 64 → Prop), (cell (t := i64) pa a ⋆ cell (t := i64) pb b ⋆ R) m ∧
    ∀ (m' : Mem 64) (a' b' : BitVec 64),
      (cell (t := i64) pa a' ⋆ cell (t := i64) pb b' ⋆ R) m' → Q () m'

fc_budget 1800 in
theorem swap_ok (Γ : Env) :
    ∀ args m Q X, swapSpec args m Q X → Func.wp Γ swap_body args m Q X := by
  intro ⟨pa, pb, ()⟩ m Q X ⟨a, b, R, hm, hQ⟩
  sym =>
  fsteps
  ftactic => apply hQ
  framecalc

fc_budget 2200 in
theorem stackswap_safe (Γ : Env) (X : XPost) (a b x y : BitVec 64) (R : Mem 64 → Prop)
    (m : Mem 64)
    (hSwap : ∀ args m Q X, swapSpec args m Q X → Γ "swap" [i64, i64] [] args m Q X)
    (hm : (region x 8 ⋆ region y 8 ⋆ R) m) :
    Func.wp Γ stackswap_body (a, b, x, y, ()) m
      (fun _ m' => (region x 8 ⋆ region y 8 ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    c0_hcall hSwap; dsimp only [swapSpec]
    apply Exists.intro; apply Exists.intro; apply Exists.intro; constructor
  framecalc
  ftactic => intro m' a' b' hm'
  fsteps
  framecalc

/-! ## `indirect_add` and `indirect_add_three_s` -/

/-- `indirect_add`'s frame spec: three possibly aliasing views of the same heap. -/
def indirectAddSpec : Spec [i64, i64, i64] [] := fun (a, b, c, ()) m Q _ =>
  ∃ (va vb vc : BitVec 64) (Ra Rb Rc : Mem 64 → Prop),
    (cell (t := i64) a va ⋆ Ra) m ∧ (cell (t := i64) b vb ⋆ Rb) m ∧ (cell (t := i64) c vc ⋆ Rc) m ∧
    ∀ (m' : Mem 64) (v' : BitVec 64), (cell (t := i64) a v' ⋆ Ra) m' → Q () m'

fc_budget 1600 in
theorem indirect_add_ok (Γ : Env) :
    ∀ args m Q X, indirectAddSpec args m Q X → Func.wp Γ indirect_add_body args m Q X := by
  intro ⟨a, b, c, ()⟩ m Q X ⟨va, vb, vc, Ra, Rb, Rc, ha, hb, hc, hQ⟩
  sym =>
  fstep
  fstep using hb
  fstep using hc
  fstep
  fstep using ha
  fsteps
  ftactic => apply hQ
  framecalc

fc_budget 2800 in
theorem indirect_add_three_s_safe (Γ : Env) (X : XPost) (out a b c v vout va vb vc : BitVec 64)
    (R Ra Rb Rc : Mem 64 → Prop) (m : Mem 64)
    (hAdd : ∀ args m Q X, indirectAddSpec args m Q X →
      Γ "indirect_add" [i64, i64, i64] [] args m Q X)
    (hm : (region v 8 ⋆ (fun m₀ => (cell (t := i64) out vout ⋆ R) m₀ ∧
      (cell (t := i64) a va ⋆ Ra) m₀ ∧ (cell (t := i64) b vb ⋆ Rb) m₀ ∧
      (cell (t := i64) c vc ⋆ Rc) m₀)) m) :
    Func.wp Γ indirect_add_three_s_body (out, a, b, c, v, ()) m
      (fun _ m' => ∃ w : BitVec 64, (region v 8 ⋆ cell (t := i64) out w ⋆ R) m') X := by
  -- GAP: caller metavariables in `indirectAddSpec` require opening `region v 8` first (rule 4).
  obtain ⟨bs, hbs, hm1⟩ := sep_ex_l (region_open v 8) hm
  have hA := sep_view (fun _ h => h.2.1) hm1
  have hB := sep_view (fun _ h => h.2.2.1) hm1
  sym =>
  fsteps
  ftactic =>
    c0_hcall hAdd; dsimp only [indirectAddSpec]
    repeat' apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_⟩
  tactic => framecalc using hm1
  tactic => framecalc using hA
  tactic => framecalc using hB
  ftactic =>
    intro m1 v1 hv1
    have hO := sep_view (fun _ h => h.1) hv1
    have hC := sep_view (fun _ h => h.2.2.2) hv1
    c0_hcall hAdd; dsimp only [indirectAddSpec]
    repeat' apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_⟩
  tactic => framecalc using hO
  tactic => framecalc using hv1
  tactic => framecalc using hC
  ftactic => intro m2 w hw
  fsteps
  framecalc

#eval Lean.collectAxioms ``stacktrivial_safe
#eval Lean.collectAxioms ``stacknondet_safe
#eval Lean.collectAxioms ``stackdisj_safe
#eval Lean.collectAxioms ``swap_ok
#eval Lean.collectAxioms ``stackswap_safe
#eval Lean.collectAxioms ``indirect_add_ok
#eval Lean.collectAxioms ``indirect_add_three_s_safe

end FCB2StackAllocTest
