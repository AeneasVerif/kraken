/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.FrameCalcExt.MonoPool
public import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
import Kraken.Mem
import Init.Omega
meta import Lean
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# OOM `{0, 1}` Fallible Calls, `fmono`, `HeadMem`, & Contiguous `MemRange` Merges (`OomFrame`)

Generic, arch-free, zero-TCB (`<= std3`, `0` domain imports) FrameCalc automation for:
1. **`wp_call_oom_01` & `fcall_oom`:** Handles the `{0, 1}` fallible-call pattern
   `rc := call f(...); if (rc == 0ULL) { cleanup } else { cont }`, automatically splitting
   `rc = 0#64 ∨ rc = 1#64`, discharging dead `jnz` branches, upgrading monotone heap predicates
   via `fmono`, and leaving just the cleanup (`rc = 0#64`, optionally discharged by `on_fail`)
   and continuation (`rc = 1#64`) goals.
2. **`fmono`:** Upgraded 1-line monotone-state closer & heap upgrader that walks arbitrary
   `⋆`-chains in local hypotheses, upgrades every `MonoHeap`-registered atom along transitive
   `MonoState.Extends` BFS paths, and closes `MonoState.Extends` / `pool_mono` side-goals.
3. **`HeadMem` & `sep_head_ne`:** Generic head-address membership typeclass (`∀ m, P m → p ∈ m`)
   with 1-line non-aliasing (`(P ⋆ Q) m → p ≠ q`) across standard heap predicates.
4. **`MemRange` / `DomMem`, `range_merge_2`..`range_merge_6`, `range_merge_list`, & `fdom_merge`:**
   Contiguous 64-bit byte-range & exact-domain merge combinators and `O(n)` `⋆`-tree `DomMem`
   collapser.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Pure Definitions & Typeclasses (`HeadMem`, `MemRange`, `DomMem`) -/

@[expose] public section

/-- Typeclass witnessing that any heap satisfying `P` maps the address `p : BitVec 64`.
Enables 1-line non-aliasing proofs via `sep_head_ne` / `sep_head_ne_frame`. -/
class HeadMem (P : Mem 64 → Prop) (p : BitVec 64) : Prop where
  mem_head : ∀ m : Mem 64, P m → p ∈ m

/-- Half-open 64-bit byte range `[a, a + n)` (wrapping arithmetic, `n ≤ 2^64`).
Definitionally identical to `Flint.Spec.inRange`. -/
def MemRange (a : BitVec 64) (n : Nat) (k : BitVec 64) : Prop :=
  (k - a).toNat < n

/-- Arbitrary mapped memory whose exact domain is the address set `D`.
Definitionally identical to `Flint.Spec.MemDom`. -/
def DomMem (D : BitVec 64 → Prop) (m : Mem 64) : Prop :=
  ∀ k : BitVec 64, k ∈ m ↔ D k

/-- Total byte length of a list of `(ptr, len)` chunks. -/
def rangeTotalLen : List (BitVec 64 × Nat) → Nat
  | [] => 0
  | (_, d) :: rest => d + rangeTotalLen rest

/-- Pointwise disjunction of `MemRange p d k` across a list of `(ptr, len)` chunks. -/
def rangeUnion : List (BitVec 64 × Nat) → BitVec 64 → Prop
  | [], _ => False
  | (p, d) :: rest, k => MemRange p d k ∨ rangeUnion rest k

/-- Contiguity invariant: each non-empty chunk `(p, d)` starts at `base + off`, advancing `off`
by `d`. -/
def RangesContig (base : BitVec 64) (off : Nat) : List (BitVec 64 × Nat) → Prop
  | [] => True
  | (p, d) :: rest =>
    (0 < d → p = base + BitVec.ofNat 64 off) ∧ RangesContig base (off + d) rest

/-- Separating conjunction of `DomMem (MemRange p d)` over a list of `(ptr, len)` chunks. -/
def DomMemList : List (BitVec 64 × Nat) → Mem 64 → Prop
  | [] => emp
  | (p, d) :: rest => DomMem (MemRange p d) ⋆ DomMemList rest

end

/-! ## 2. Pure Separation Monotonicity & `{0, 1}` OOM Call Combinators (`<= std3`) -/

public section

theorem sep_mono_left {P P' Q : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ m', P m' → P' m') (h : (P ⋆ Q) m) : (P' ⋆ Q) m :=
  sep_mono hp h

theorem sep_mono_right {P Q Q' : Mem 64 → Prop} {m : Mem 64}
    (hq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P ⋆ Q') m := by
  rw [sep_comm] at h ⊢
  exact sep_mono hq h

theorem sep_mono_both {P P' Q Q' : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ m', P m' → P' m') (hq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P' ⋆ Q') m :=
  sep_mono_right hq (sep_mono hp h)

/-- Pure CPS combinator for `{0, 1}` fallible C0 calls:
`rc = fn(...); if (rc == 0ULL) { cleanup } else { cont }`. -/
theorem wp_call_oom_01 {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {cleanup cont : Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 ∧ wp Γ Q X cleanup m') ∨
      (r.1 = 1#64 ∧ wp Γ Q X cont m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) cleanup cont) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  wp_unfold
  rcases hr with ⟨rfl, hfail⟩ | ⟨rfl, hok⟩
  · exact ⟨fun _ => hfail, fun h => absurd rfl h⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => hok⟩

/-- Dependent variant of `wp_call_oom_01` where `cleanup` and `cont` may mention `rc`. -/
theorem wp_call_oom_01_dep {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {cleanup cont : Val i64 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 ∧ wp Γ Q X (cleanup 0#64) m') ∨
      (r.1 = 1#64 ∧ wp Γ Q X (cont 1#64) m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (cleanup p.1) (cont p.1)) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  wp_unfold
  rcases hr with ⟨rfl, hfail⟩ | ⟨rfl, hok⟩
  · exact ⟨fun _ => hfail, fun h => absurd rfl h⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => hok⟩

/-- Pure CPS combinator for `{0, 1}` fallible C0 calls testing `rc != 0ULL`:
`rc = fn(...); if (rc != 0ULL) { cont } else { cleanup }`. -/
theorem wp_call_oom_01_ne {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {cont cleanup : Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 ∧ wp Γ Q X cleanup m') ∨
      (r.1 = 1#64 ∧ wp Γ Q X cont m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) cont cleanup) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  wp_unfold
  rcases hr with ⟨rfl, hfail⟩ | ⟨rfl, hok⟩
  · exact ⟨fun h => absurd rfl h, fun _ => hfail⟩
  · exact ⟨fun _ => hok, fun h => absurd h (by decide)⟩

/-- Specialized `{0, 1}` fallible C0 call returning immediately on OOM:
`rc = fn(...); if (rc == 0ULL) return failArgs; cont`. -/
theorem wp_call_oom_01_ret {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {failArgs : Tup (Arg Val) rs} {cont : Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 ∧ Q (vals failArgs) m') ∨
      (r.1 = 1#64 ∧ wp Γ Q X cont m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) cont) m := by
  refine wp_call_oom_01 hHas ?_
  exact S_mono_oom hPre
where
  S_mono_oom : S (vals args) m
      (fun (r : Tup Val [i64]) m' =>
        (r.1 = 0#64 ∧ Q (vals failArgs) m') ∨ (r.1 = 1#64 ∧ wp Γ Q X cont m')) X →
      S (vals args) m
      (fun (r : Tup Val [i64]) m' =>
        (r.1 = 0#64 ∧ wp Γ Q X (.ret failArgs) m') ∨ (r.1 = 1#64 ∧ wp Γ Q X cont m')) X := by
    intro h
    have heq : (fun (r : Tup Val [i64]) m' =>
        (r.1 = 0#64 ∧ wp Γ Q X (.ret failArgs) m') ∨ (r.1 = 1#64 ∧ wp Γ Q X cont m')) =
      (fun (r : Tup Val [i64]) m' =>
        (r.1 = 0#64 ∧ Q (vals failArgs) m') ∨ (r.1 = 1#64 ∧ wp Γ Q X cont m')) := by
      funext r m'; simp only [wp_ret]
    rwa [heq]

theorem oom_branch_ok {P0 P1 : Prop} (h : P1) :
    ((1#64 : BitVec 64) = 0#64 ∧ P0) ∨ ((1#64 : BitVec 64) = 1#64 ∧ P1) :=
  Or.inr ⟨rfl, h⟩

theorem oom_branch_fail {P0 P1 : Prop} (h : P0) :
    ((0#64 : BitVec 64) = 0#64 ∧ P0) ∨ ((0#64 : BitVec 64) = 1#64 ∧ P1) :=
  Or.inl ⟨rfl, h⟩

/-! ## 3. `HeadMem` Instances & 1-Line Non-Aliasing (`sep_head_ne`) -/

/-- Two separated predicates with head addresses `p` and `q` cannot alias (`p ≠ q`). -/
theorem sep_head_ne {P Q : Mem 64 → Prop} {p q : BitVec 64}
    [HeadMem P p] [HeadMem Q q] {m : Mem 64} (h : (P ⋆ Q) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp h
  have hp1 : p ∈ m1 := HeadMem.mem_head m1 h1
  have hp2 : p ∈ m2 := HeadMem.mem_head m2 h2
  have hmem := eq_empty_iff_forall_not_mem.mp hd p
  exact hmem (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

/-- Framed 1-line non-aliasing: `(P ⋆ Q ⋆ R) m → p ≠ q`. -/
theorem sep_head_ne_frame {P Q R : Mem 64 → Prop} {p q : BitVec 64}
    [HeadMem P p] [HeadMem Q q] {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) : p ≠ q := by
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp h
  exact sep_head_ne h12

/-- Commuted non-aliasing: `(P ⋆ Q) m → q ≠ p`. -/
theorem sep_head_ne_comm {P Q : Mem 64 → Prop} {p q : BitVec 64}
    [HeadMem P p] [HeadMem Q q] {m : Mem 64} (h : (P ⋆ Q) m) : q ≠ p :=
  Ne.symm (sep_head_ne h)

theorem headMem_bytes {p : BitVec 64} {bs : List UInt8} (hpos : 0 < bs.length) :
    HeadMem (bytes p bs) p where
  mem_head m hm := by
    have hm' : m = bs.At p := hm.symm
    rw [hm', mem_At_iff]
    exact ⟨0, hpos, by simp⟩

theorem headMem_cell {t : Ty} {p : BitVec 64} {v : Val t} (hpos : 0 < t.bytes) :
    HeadMem (cell p v) p where
  mem_head m hm := by
    have hm' : m = (Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt).At p :=
      hm.symm
    rw [hm', mem_At_iff]
    exact ⟨0, by rw [Int.toBytes_length]; exact hpos, by simp⟩

theorem headMem_region {p : BitVec 64} {n : Nat} (hpos : 0 < n) :
    HeadMem (region p n) p where
  mem_head m hm := by
    obtain ⟨bs, hlen, rfl⟩ := hm
    rw [mem_At_iff]
    exact ⟨0, hlen ▸ hpos, by simp⟩

instance (p : BitVec 64) (v : BitVec 64) : HeadMem (cell64 p v) p where
  mem_head m hm := by
    have hm' : m = (Int.toBytes 8 v.toInt).At p := hm.symm
    rw [hm', mem_At_iff]
    exact ⟨0, by simp [Int.toBytes_length], by simp⟩

instance (p : BitVec 64) (v : Val i8) : HeadMem (cell (t := i8) p v) p :=
  headMem_cell (by decide)

instance (p : BitVec 64) (v : Val i16) : HeadMem (cell (t := i16) p v) p :=
  headMem_cell (by decide)

instance (p : BitVec 64) (v : Val i32) : HeadMem (cell (t := i32) p v) p :=
  headMem_cell (by decide)

instance (p : BitVec 64) (v : Val i64) : HeadMem (cell (t := i64) p v) p :=
  headMem_cell (by decide)

instance (p : BitVec 64) (b : UInt8) (bs : List UInt8) : HeadMem (bytes p (b :: bs)) p :=
  headMem_bytes (Nat.succ_pos bs.length)

instance (p : BitVec 64) (n : Nat) : HeadMem (region p (n + 1)) p :=
  headMem_region (Nat.succ_pos n)

instance (p : BitVec 64) (x : BitVec 64) (xs : List (BitVec 64)) :
    HeadMem (array64 p (x :: xs)) p where
  mem_head m hm := by
    obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp hm
    rw [union_eq, mem_union_iff]
    exact Or.inl (HeadMem.mem_head m1 h1)

instance (p : BitVec 64) : HeadMem (Pair64Slot p) p where
  mem_head m hm := by
    obtain ⟨w0, w1, hsep⟩ := hm
    obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp hsep
    rw [union_eq, mem_union_iff]
    exact Or.inl (HeadMem.mem_head m1 h1)

instance {α : Type _} (Inv : BitVec 64 → BitVec 64 → α → Prop) (p : BitVec 64) (v : α) :
    HeadMem (Pair64At Inv p v) p where
  mem_head m hm := by
    obtain ⟨w0, w1, _, hsep⟩ := hm
    obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp hsep
    rw [union_eq, mem_union_iff]
    exact Or.inl (HeadMem.mem_head m1 h1)

instance (p : BitVec 64) (n : Nat) : HeadMem (DomMem (MemRange p (n + 1))) p where
  mem_head m hm := (hm p).mpr (by unfold MemRange; simp)

instance (P Q : Mem 64 → Prop) (p : BitVec 64) [HeadMem P p] : HeadMem (P ⋆ Q) p where
  mem_head m hm := by
    obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp hm
    rw [union_eq, mem_union_iff]
    exact Or.inl (HeadMem.mem_head m1 h1)

instance (priority := low) (P Q : Mem 64 → Prop) (q : BitVec 64) [HeadMem Q q] :
    HeadMem (P ⋆ Q) q where
  mem_head m hm := by
    obtain ⟨m1, m2, rfl, _, _, h2⟩ := sep_iff.mp hm
    rw [union_eq, mem_union_iff]
    exact Or.inr (HeadMem.mem_head m2 h2)

/-! ## 4. Generic `MemRange` / `DomMem` Contiguous Merge Lemmas (`<= std3`) -/

theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem memRange_zero (a k : BitVec 64) : MemRange a 0 k ↔ False := by
  simp [MemRange]

theorem memRange_congr_pos {p q : BitVec 64} {n : Nat} (hp : 0 < n → p = q) (k : BitVec 64) :
    MemRange p n k ↔ MemRange q n k := by
  by_cases hn : n = 0
  · subst hn; simp [memRange_zero]
  · rw [hp (Nat.pos_of_ne_zero hn)]

theorem memRange_add_iff {a k : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    MemRange a (n1 + n2) k ↔ MemRange a n1 k ∨ MemRange (a + BitVec.ofNat 64 n1) n2 k := by
  unfold MemRange
  by_cases hn2 : n2 = 0
  · subst hn2; simp
  have hn1lt : n1 < 2 ^ 64 := by omega
  have hsub : k - (a + BitVec.ofNat 64 n1) = (k - a) - BitVec.ofNat 64 n1 := by
    rw [BitVec.sub_sub]
  rw [hsub]
  have hlt1 : (BitVec.ofNat 64 n1).toNat = n1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1lt]
  by_cases hx : (k - a).toNat < n1
  · constructor
    · intro _; exact Or.inl hx
    · intro _; omega
  · have hle : BitVec.ofNat 64 n1 ≤ k - a := by
      rw [BitVec.le_def, hlt1]; omega
    have hdiff : ((k - a) - BitVec.ofNat 64 n1).toNat = (k - a).toNat - n1 := by
      rw [BitVec.toNat_sub_of_le hle, hlt1]
    rw [hdiff]
    constructor
    · intro h; exact Or.inr (by omega)
    · rintro (h | h) <;> omega

theorem memRange_add_disjoint {a k : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    ¬ (MemRange a n1 k ∧ MemRange (a + BitVec.ofNat 64 n1) n2 k) := by
  unfold MemRange
  rintro ⟨h1, h2⟩
  have hn2 : 0 < n2 := by omega
  have hn1lt : n1 < 2 ^ 64 := by omega
  have hsub : k - (a + BitVec.ofNat 64 n1) = (k - a) - BitVec.ofNat 64 n1 := by
    rw [BitVec.sub_sub]
  rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1lt] at h2
  have hmod : (2 ^ 64 - n1 + (k - a).toNat) % 2 ^ 64 = 2 ^ 64 - n1 + (k - a).toNat := by
    apply Nat.mod_eq_of_lt; omega
  rw [hmod] at h2
  omega

theorem domMem_empty : DomMem (fun _ => False) = emp := by
  funext m; apply propext
  simp only [DomMem, emp_iff, eq_empty_iff_forall_not_mem, iff_false]

theorem domMem_congr {D1 D2 : BitVec 64 → Prop} (h : ∀ k, D1 k ↔ D2 k) :
    DomMem D1 = DomMem D2 := by
  funext m; apply propext
  exact ⟨fun hm k => (hm k).trans (h k), fun hm k => (hm k).trans (h k).symm⟩

theorem domMem_sep_merge {D1 D2 : BitVec 64 → Prop} {m : Mem 64}
    (h : (DomMem D1 ⋆ DomMem D2) m) : DomMem (fun k => D1 k ∨ D2 k) m := by
  obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp h
  intro k
  rw [union_eq, mem_union_iff, h1 k, h2 k]

theorem domMem_merge {D1 D2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (DomMem D1 ⋆ DomMem D2 ⋆ R) m) : (DomMem (fun k => D1 k ∨ D2 k) ⋆ R) m :=
  sep_mono (fun _ hm => domMem_sep_merge hm) h

/-- List-indexed contiguous byte-range merge: collapses an arbitrary list of contiguous
`(ptr, len)` chunks into a single `MemRange (base + off) (rangeTotalLen chunks)`. -/
theorem range_merge_list {base : BitVec 64} :
    ∀ {off : Nat} {chunks : List (BitVec 64 × Nat)},
      RangesContig base off chunks →
      rangeTotalLen chunks ≤ 2 ^ 64 →
      ∀ k : BitVec 64,
        rangeUnion chunks k ↔ MemRange (base + BitVec.ofNat 64 off) (rangeTotalLen chunks) k
  | _, [], _, _, k => by simp [rangeUnion, rangeTotalLen, memRange_zero]
  | off, (p, d) :: rest, ⟨hp, hrest⟩, hfit, k => by
    simp only [rangeUnion, rangeTotalLen] at hfit ⊢
    rw [memRange_add_iff hfit, bv64_add_ofNat_add, memRange_congr_pos hp k,
      range_merge_list hrest (by omega) k]

theorem range_merge_2 {base p1 p2 : BitVec 64} {off d1 d2 : Nat}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hfit : d1 + d2 ≤ 2 ^ 64) (k : BitVec 64) :
    (MemRange p1 d1 k ∨ MemRange p2 d2 k) ↔
      MemRange (base + BitVec.ofNat 64 off) (d1 + d2) k := by
  have h := range_merge_list (base := base) (off := off) (chunks := [(p1, d1), (p2, d2)])
    ⟨hp1, hp2, trivial⟩ (by simpa [rangeTotalLen] using hfit) k
  simpa [rangeUnion, rangeTotalLen] using h

theorem range_merge_3 {base p1 p2 p3 : BitVec 64} {off d1 d2 d3 : Nat}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hfit : d1 + d2 + d3 ≤ 2 ^ 64) (k : BitVec 64) :
    ((MemRange p1 d1 k ∨ MemRange p2 d2 k) ∨ MemRange p3 d3 k) ↔
      MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3) k := by
  have h := range_merge_list (base := base) (off := off)
    (chunks := [(p1, d1), (p2, d2), (p3, d3)])
    ⟨hp1, hp2, hp3, trivial⟩ (by simp [rangeTotalLen]; omega) k
  simp only [rangeUnion, rangeTotalLen, or_false, Nat.add_zero] at h
  rw [show d1 + d2 + d3 = d1 + (d2 + d3) by omega, ← h, or_assoc]

theorem range_merge_4 {base p1 p2 p3 p4 : BitVec 64} {off d1 d2 d3 d4 : Nat}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hfit : d1 + d2 + d3 + d4 ≤ 2 ^ 64) (k : BitVec 64) :
    (((MemRange p1 d1 k ∨ MemRange p2 d2 k) ∨ MemRange p3 d3 k) ∨ MemRange p4 d4 k) ↔
      MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4) k := by
  have h := range_merge_list (base := base) (off := off)
    (chunks := [(p1, d1), (p2, d2), (p3, d3), (p4, d4)])
    ⟨hp1, hp2, hp3, hp4, trivial⟩ (by simp [rangeTotalLen]; omega) k
  simp only [rangeUnion, rangeTotalLen, or_false, Nat.add_zero] at h
  rw [show d1 + d2 + d3 + d4 = d1 + (d2 + (d3 + d4)) by omega, ← h]
  simp only [or_assoc]

theorem range_merge_5 {base p1 p2 p3 p4 p5 : BitVec 64} {off d1 d2 d3 d4 d5 : Nat}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hp5 : 0 < d5 → p5 = base + BitVec.ofNat 64 (off + d1 + d2 + d3 + d4))
    (hfit : d1 + d2 + d3 + d4 + d5 ≤ 2 ^ 64) (k : BitVec 64) :
    ((((MemRange p1 d1 k ∨ MemRange p2 d2 k) ∨ MemRange p3 d3 k) ∨ MemRange p4 d4 k) ∨
      MemRange p5 d5 k) ↔
      MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4 + d5) k := by
  have h := range_merge_list (base := base) (off := off)
    (chunks := [(p1, d1), (p2, d2), (p3, d3), (p4, d4), (p5, d5)])
    ⟨hp1, hp2, hp3, hp4, hp5, trivial⟩ (by simp [rangeTotalLen]; omega) k
  simp only [rangeUnion, rangeTotalLen, or_false, Nat.add_zero] at h
  rw [show d1 + d2 + d3 + d4 + d5 = d1 + (d2 + (d3 + (d4 + d5))) by omega, ← h]
  simp only [or_assoc]

theorem range_merge_6 {base p1 p2 p3 p4 p5 p6 : BitVec 64} {off d1 d2 d3 d4 d5 d6 : Nat}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hp5 : 0 < d5 → p5 = base + BitVec.ofNat 64 (off + d1 + d2 + d3 + d4))
    (hp6 : 0 < d6 → p6 = base + BitVec.ofNat 64 (off + d1 + d2 + d3 + d4 + d5))
    (hfit : d1 + d2 + d3 + d4 + d5 + d6 ≤ 2 ^ 64) (k : BitVec 64) :
    (((((MemRange p1 d1 k ∨ MemRange p2 d2 k) ∨ MemRange p3 d3 k) ∨ MemRange p4 d4 k) ∨
      MemRange p5 d5 k) ∨ MemRange p6 d6 k) ↔
      MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4 + d5 + d6) k := by
  have h := range_merge_list (base := base) (off := off)
    (chunks := [(p1, d1), (p2, d2), (p3, d3), (p4, d4), (p5, d5), (p6, d6)])
    ⟨hp1, hp2, hp3, hp4, hp5, hp6, trivial⟩ (by simp [rangeTotalLen]; omega) k
  simp only [rangeUnion, rangeTotalLen, or_false, Nat.add_zero] at h
  rw [show d1 + d2 + d3 + d4 + d5 + d6 = d1 + (d2 + (d3 + (d4 + (d5 + d6)))) by omega, ← h]
  simp only [or_assoc]

theorem domMemList_to_domMem :
    ∀ {chunks : List (BitVec 64 × Nat)} {m : Mem 64},
      DomMemList chunks m → DomMem (rangeUnion chunks) m
  | [], m, hm => by
      change DomMem (fun _ => False) m
      rwa [domMem_empty]
  | (p, d) :: rest, m, hm =>
    domMem_sep_merge (sep_mono_right (fun _ h => domMemList_to_domMem h) hm)

/-- List-indexed spatial `DomMem` merge across contiguous chunks. -/
theorem domMem_merge_list {base : BitVec 64} {off : Nat} {chunks : List (BitVec 64 × Nat)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcontig : RangesContig base off chunks)
    (hfit : rangeTotalLen chunks ≤ 2 ^ 64)
    (hm : (DomMemList chunks ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (rangeTotalLen chunks)) ⋆ R) m := by
  have h1 : (DomMem (rangeUnion chunks) ⋆ R) m :=
    sep_mono (fun _ h => domMemList_to_domMem h) hm
  rwa [domMem_congr (range_merge_list hcontig hfit)] at h1

theorem domMem_merge_2 {base p1 p2 : BitVec 64} {off d1 d2 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hfit : d1 + d2 ≤ 2 ^ 64)
    (hm : (DomMem (MemRange p1 d1) ⋆ DomMem (MemRange p2 d2) ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (d1 + d2)) ⋆ R) m := by
  have h1 := domMem_merge hm
  rwa [domMem_congr (range_merge_2 hp1 hp2 hfit)] at h1

theorem domMem_merge_3 {base p1 p2 p3 : BitVec 64} {off d1 d2 d3 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hfit : d1 + d2 + d3 ≤ 2 ^ 64)
    (hm : (DomMem (MemRange p1 d1) ⋆ DomMem (MemRange p2 d2) ⋆
           DomMem (MemRange p3 d3) ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3)) ⋆ R) m := by
  have h1 : (DomMem (fun k => (MemRange p1 d1 k ∨ MemRange p2 d2 k) ∨ MemRange p3 d3 k) ⋆ R) m :=
    domMem_merge (sep_mono (fun _ h => domMem_merge h) hm)
  rwa [domMem_congr (range_merge_3 hp1 hp2 hp3 hfit)] at h1

theorem domMem_merge_4 {base p1 p2 p3 p4 : BitVec 64} {off d1 d2 d3 d4 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hfit : d1 + d2 + d3 + d4 ≤ 2 ^ 64)
    (hm : (DomMem (MemRange p1 d1) ⋆ DomMem (MemRange p2 d2) ⋆
           DomMem (MemRange p3 d3) ⋆ DomMem (MemRange p4 d4) ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4)) ⋆ R) m := by
  have h1 := sep_mono (fun _ h => domMem_merge_3 hp1 hp2 hp3 (by omega) h) hm
  exact domMem_merge_2 (fun _ => rfl) (fun h => by rw [hp4 h]; congr 2; omega) hfit h1

theorem domMem_merge_5 {base p1 p2 p3 p4 p5 : BitVec 64} {off d1 d2 d3 d4 d5 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hp5 : 0 < d5 → p5 = base + BitVec.ofNat 64 (off + d1 + d2 + d3 + d4))
    (hfit : d1 + d2 + d3 + d4 + d5 ≤ 2 ^ 64)
    (hm : (DomMem (MemRange p1 d1) ⋆ DomMem (MemRange p2 d2) ⋆
           DomMem (MemRange p3 d3) ⋆ DomMem (MemRange p4 d4) ⋆
           DomMem (MemRange p5 d5) ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4 + d5)) ⋆ R) m := by
  have h1 := sep_mono (fun _ h => domMem_merge_4 hp1 hp2 hp3 hp4 (by omega) h) hm
  exact domMem_merge_2 (fun _ => rfl) (fun h => by rw [hp5 h]; congr 2; omega) hfit h1

theorem domMem_merge_6 {base p1 p2 p3 p4 p5 p6 : BitVec 64} {off d1 d2 d3 d4 d5 d6 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hp1 : 0 < d1 → p1 = base + BitVec.ofNat 64 off)
    (hp2 : 0 < d2 → p2 = base + BitVec.ofNat 64 (off + d1))
    (hp3 : 0 < d3 → p3 = base + BitVec.ofNat 64 (off + d1 + d2))
    (hp4 : 0 < d4 → p4 = base + BitVec.ofNat 64 (off + d1 + d2 + d3))
    (hp5 : 0 < d5 → p5 = base + BitVec.ofNat 64 (off + d1 + d2 + d3 + d4))
    (hp6 : 0 < d6 → p6 = base + BitVec.ofNat 64 (off + d1 + d2 + d3 + d4 + d5))
    (hfit : d1 + d2 + d3 + d4 + d5 + d6 ≤ 2 ^ 64)
    (hm : (DomMem (MemRange p1 d1) ⋆ DomMem (MemRange p2 d2) ⋆
           DomMem (MemRange p3 d3) ⋆ DomMem (MemRange p4 d4) ⋆
           DomMem (MemRange p5 d5) ⋆ DomMem (MemRange p6 d6) ⋆ R) m) :
    (DomMem (MemRange (base + BitVec.ofNat 64 off) (d1 + d2 + d3 + d4 + d5 + d6)) ⋆ R) m := by
  have h1 := sep_mono (fun _ h => domMem_merge_5 hp1 hp2 hp3 hp4 hp5 (by omega) h) hm
  exact domMem_merge_2 (fun _ => rfl) (fun h => by rw [hp6 h]; congr 2; omega) hfit h1

/-! ### Internal `⋆`-tree `DomMem` Collector Lemmas -/

theorem domMem_pull_l0 {P1 : Mem 64 → Prop} (P2 : Mem 64 → Prop) {D1 : BitVec 64 → Prop}
    (h1 : ∀ m, P1 m → DomMem D1 m) : ∀ m, (P1 ⋆ P2) m → (DomMem D1 ⋆ P2) m :=
  fun _ hm => sep_mono h1 hm

theorem domMem_pull_l1 {P1 R1 : Mem 64 → Prop} (P2 : Mem 64 → Prop) {D1 : BitVec 64 → Prop}
    (h1 : ∀ m, P1 m → (DomMem D1 ⋆ R1) m) :
    ∀ m, (P1 ⋆ P2) m → (DomMem D1 ⋆ (R1 ⋆ P2)) m := by
  intro m hm
  have h' : (DomMem D1 ⋆ R1 ⋆ P2) m := sep_mono h1 hm
  rwa [sep_assoc] at h'

theorem domMem_pull_r0 (P1 : Mem 64 → Prop) {P2 : Mem 64 → Prop} {D2 : BitVec 64 → Prop}
    (h2 : ∀ m, P2 m → DomMem D2 m) : ∀ m, (P1 ⋆ P2) m → (DomMem D2 ⋆ P1) m := by
  intro m hm
  rw [sep_comm] at hm
  exact sep_mono h2 hm

theorem domMem_pull_r1 (P1 : Mem 64 → Prop) {P2 R2 : Mem 64 → Prop} {D2 : BitVec 64 → Prop}
    (h2 : ∀ m, P2 m → (DomMem D2 ⋆ R2) m) :
    ∀ m, (P1 ⋆ P2) m → (DomMem D2 ⋆ (P1 ⋆ R2)) m := by
  intro m hm
  have h' : (P1 ⋆ (DomMem D2 ⋆ R2)) m := sep_mono_right h2 hm
  rw [← sep_assoc, sep_comm P1 (DomMem D2), sep_assoc] at h'
  exact h'

theorem domMem_merge_00 {P1 P2 : Mem 64 → Prop} {D1 D2 : BitVec 64 → Prop}
    (h1 : ∀ m, P1 m → DomMem D1 m) (h2 : ∀ m, P2 m → DomMem D2 m) :
    ∀ m, (P1 ⋆ P2) m → DomMem (fun k => D1 k ∨ D2 k) m :=
  fun _ hm => domMem_sep_merge (sep_mono_both h1 h2 hm)

theorem domMem_merge_10 {P1 P2 R1 : Mem 64 → Prop} {D1 D2 : BitVec 64 → Prop}
    (h1 : ∀ m, P1 m → (DomMem D1 ⋆ R1) m) (h2 : ∀ m, P2 m → DomMem D2 m) :
    ∀ m, (P1 ⋆ P2) m → (DomMem (fun k => D1 k ∨ D2 k) ⋆ R1) m := by
  intro m hm
  have h' : (DomMem D1 ⋆ R1 ⋆ DomMem D2) m := sep_mono_both h1 h2 hm
  rw [sep_assoc, sep_comm R1 (DomMem D2), ← sep_assoc] at h'
  exact sep_mono (fun _ hx => domMem_sep_merge hx) h'

theorem domMem_merge_01 {P1 P2 R2 : Mem 64 → Prop} {D1 D2 : BitVec 64 → Prop}
    (h1 : ∀ m, P1 m → DomMem D1 m) (h2 : ∀ m, P2 m → (DomMem D2 ⋆ R2) m) :
    ∀ m, (P1 ⋆ P2) m → (DomMem (fun k => D1 k ∨ D2 k) ⋆ R2) m := by
  intro m hm
  have h' : (DomMem D1 ⋆ (DomMem D2 ⋆ R2)) m := sep_mono_both h1 h2 hm
  rw [← sep_assoc] at h'
  exact domMem_merge h'

theorem domMem_merge_11 {P1 P2 R1 R2 : Mem 64 → Prop} {D1 D2 : BitVec 64 → Prop}
    (h1 : ∀ m, P1 m → (DomMem D1 ⋆ R1) m) (h2 : ∀ m, P2 m → (DomMem D2 ⋆ R2) m) :
    ∀ m, (P1 ⋆ P2) m → (DomMem (fun k => D1 k ∨ D2 k) ⋆ (R1 ⋆ R2)) m := by
  intro m hm
  have h' : ((DomMem D1 ⋆ R1) ⋆ (DomMem D2 ⋆ R2)) m := sep_mono_both h1 h2 hm
  rw [sep_assoc (DomMem D1) R1 (DomMem D2 ⋆ R2), ← sep_assoc R1 (DomMem D2) R2,
    sep_comm R1 (DomMem D2), sep_assoc (DomMem D2) R1 R2, ← sep_assoc] at h'
  exact sep_mono (fun _ hx => domMem_sep_merge hx) h'

syntax (name := tacFmono) "fmono" (" to " colGt term)? (" at " colGt ident)? : tactic

syntax (name := tacFcallOom) "fcall_oom" ppSpace colGt term
  (" => " (colGt ident)+)? (" using " colGt term)? (" on_fail " tacticSeq)? : tactic

syntax (name := tacFdomMerge) "fdom_merge" (" at " colGt ident)? : tactic

end

/-! ## 5. Meta Automation: `fmono`, `fcall_oom`, & `fdom_merge` -/

meta section

open Lean Meta Elab Tactic

/-- Check whether `e` is a separating conjunction `P ⋆ Q`, returning `(P, Q)`. -/
private def matchSep? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOf ``Std.ExtHashMap.sep then
    let args := e.getAppArgs
    if args.size ≥ 2 then
      some (args[args.size - 2]!, args[args.size - 1]!)
    else none
  else
    none

private def mem64Type : Lean.Expr :=
  mkApp (mkConst ``Mem) (mkNatLit 64)

private def mkSep64 (P Q : Lean.Expr) : MetaM Lean.Expr :=
  mkAppM ``Std.ExtHashMap.sep #[P, Q]

/-- Collect all `(src, dst, proof)` edges in `lctx` for `@MonoState.Extends S inst`. -/
private def collectMonoStateEdges (S inst : Lean.Expr) :
    MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let sTy ← inferType S
  let u ← match ← whnf sTy with
    | .sort (.succ u) => pure u
    | _ => return #[]
  let lctx ← getLCtx
  let mut edges : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let dTy ← instantiateMVars d.type
    if dTy.hasExprMVar then continue
    let dW := dTy.cleanupAnnotations.headBeta
    let args := dW.getAppArgs
    if args.size < 2 then continue
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    if a.hasExprMVar || b.hasExprMVar then continue
    let aTy ← try inferType a catch _ => continue
    let bTy ← try inferType b catch _ => continue
    if !(← withNewMCtxDepth (isDefEq aTy S)) || !(← withNewMCtxDepth (isDefEq bTy S)) then
      continue
    let expected := mkApp4 (mkConst ``MonoState.Extends [u]) S inst a b
    if ← withNewMCtxDepth (isDefEq dW expected) then
      edges := edges.push (a, b, d.toExpr)
  return edges

/-- Generic BFS over `lctx` edges for any `[MonoState S]`, returning a kernel proof of
`@MonoState.Extends S inst src dst`. -/
def findGenericMonoExtendsPath? (S inst src dst : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let src ← instantiateMVars src
  let dst ← instantiateMVars dst
  if src.hasExprMVar || dst.hasExprMVar then return none
  if ← withNewMCtxDepth (isDefEq src dst) then
    try return some (← mkAppM ``mono_extends_refl #[src]) catch _ => return none
  let edges ← collectMonoStateEdges S inst
  if edges.isEmpty then return none
  for (a, b, pf) in edges do
    if (← withNewMCtxDepth (isDefEq a src)) && (← withNewMCtxDepth (isDefEq b dst)) then
      return some pf
  let mut visited : Array Lean.Expr := #[src]
  let mut queue : Array (Lean.Expr × Option Lean.Expr) := #[(src, none)]
  let mut qIdx : Nat := 0
  let maxNodes : Nat := 64
  while qIdx < queue.size && visited.size < maxNodes do
    let (cur, curPf?) := queue[qIdx]!
    qIdx := qIdx + 1
    for (a, b, ePf) in edges do
      if ← withNewMCtxDepth (isDefEq a cur) then
        let nextPf ← match curPf? with
          | none => pure ePf
          | some p => mkAppM ``mono_extends_trans #[p, ePf]
        if ← withNewMCtxDepth (isDefEq b dst) then
          return some nextPf
        let mut seen := false
        for v in visited do
          if ← withNewMCtxDepth (isDefEq v b) then
            seen := true; break
        if !seen then
          visited := visited.push b
          queue := queue.push (b, some nextPf)
  return none

/-- Try to close a pure monotone goal using generic `MonoState.Extends` BFS. -/
def solveFmonoPureGoal? (ty0 : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let ty ← instantiateMVars ty0
  let tyW := ty.cleanupAnnotations.headBeta
  let args := tyW.getAppArgs
  if args.size < 2 then return none
  let a := args[args.size - 2]!
  let b := args[args.size - 1]!
  if a.hasExprMVar || b.hasExprMVar then return none
  let S ← inferType a
  let bTy ← inferType b
  if !(← withNewMCtxDepth (isDefEq S bTy)) then return none
  let sTy ← inferType S
  let u ← match ← whnf sTy with
    | .sort (.succ u) => pure u
    | _ => return none
  let .some inst ← trySynthInstance (mkApp (mkConst ``MonoState [u]) S) | return none
  let expected := mkApp4 (mkConst ``MonoState.Extends [u]) S inst a b
  if !(← withNewMCtxDepth (isDefEq tyW expected)) then return none
  if let some pf ← findGenericMonoExtendsPath? S inst a b then
    if ← isDefEq (← inferType pf) ty then
      return some pf
  return none

/-- Discover all `(S, inst, edges)` for types `S` that have at least one `MonoState.Extends` edge
in `lctx`. -/
private def discoverActiveMonoStates :
    MetaM (Array (Lean.Expr × Level × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr))) := do
  let lctx ← getLCtx
  let mut seenTypes : Array Lean.Expr := #[]
  let mut result : Array (Lean.Expr × Level × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr))
    := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let dTy ← instantiateMVars d.type
    if dTy.hasExprMVar then continue
    if !(← try isProp dTy catch _ => pure false) then continue
    let dW := dTy.cleanupAnnotations.headBeta
    let args := dW.getAppArgs
    if args.size < 2 then continue
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    if a.hasExprMVar || b.hasExprMVar then continue
    let S ← try inferType a catch _ => continue
    let bTy ← try inferType b catch _ => continue
    if !(← withNewMCtxDepth (isDefEq S bTy)) then continue
    if ← withNewMCtxDepth (isDefEq a b) then continue
    let mut already := false
    for st in seenTypes do
      if ← withNewMCtxDepth (isDefEq st S) then already := true; break
    if already then continue
    let sTy ← try inferType S catch _ => continue
    let u ← match ← whnf sTy with
      | .sort (.succ u) => pure u
      | _ => continue
    let .some inst ← trySynthInstance (mkApp (mkConst ``MonoState [u]) S) | continue
    let expected := mkApp4 (mkConst ``MonoState.Extends [u]) S inst a b
    if !(← withNewMCtxDepth (isDefEq dW expected)) then continue
    seenTypes := seenTypes.push S
    let edges ← collectMonoStateEdges S inst
    if !edges.isEmpty then
      result := result.push (S, u, inst, edges)
  return result

/-- Compute the furthest non-trivial reachable state from `src` along `edges` (preferring the
latest reachable node). -/
private def findMaxReachable? (edges : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (src : Lean.Expr) (target? : Option Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if let some tgt := target? then
    if ← withNewMCtxDepth (isDefEq src tgt) then return none
    -- Direct BFS to `tgt`
    let mut visited : Array Lean.Expr := #[src]
    let mut queue : Array (Lean.Expr × Option Lean.Expr) := #[(src, none)]
    let mut qIdx : Nat := 0
    while qIdx < queue.size && visited.size < 64 do
      let (cur, curPf?) := queue[qIdx]!
      qIdx := qIdx + 1
      for (a, b, ePf) in edges do
        if ← withNewMCtxDepth (isDefEq a cur) then
          let nextPf ← match curPf? with
            | none => pure ePf
            | some p => mkAppM ``mono_extends_trans #[p, ePf]
          if ← withNewMCtxDepth (isDefEq b tgt) then
            return some (tgt, nextPf)
          let mut seen := false
          for v in visited do
            if ← withNewMCtxDepth (isDefEq v b) then seen := true; break
          if !seen then
            visited := visited.push b
            queue := queue.push (b, some nextPf)
    return none
  else
    -- BFS collecting all reachable nodes; pick the furthest (last discovered) non-trivial node
    let mut visited : Array Lean.Expr := #[src]
    let mut queue : Array (Lean.Expr × Option Lean.Expr) := #[(src, none)]
    let mut qIdx : Nat := 0
    let mut best? : Option (Lean.Expr × Lean.Expr) := none
    while qIdx < queue.size && visited.size < 64 do
      let (cur, curPf?) := queue[qIdx]!
      qIdx := qIdx + 1
      for (a, b, ePf) in edges do
        if ← withNewMCtxDepth (isDefEq a cur) then
          let nextPf ← match curPf? with
            | none => pure ePf
            | some p => mkAppM ``mono_extends_trans #[p, ePf]
          let mut seen := false
          for v in visited do
            if ← withNewMCtxDepth (isDefEq v b) then seen := true; break
          if !seen then
            visited := visited.push b
            queue := queue.push (b, some nextPf)
            best? := some (b, nextPf)
    return best?

/-- Try to upgrade a single spatial atom `A : Mem 64 → Prop` across all active `MonoState`
extension graphs via `MonoHeap`. Returns `(A', pf : ∀ m, A m → A' m)` if upgraded. -/
private def upgradeMonoAtom?
    (states : Array (Lean.Expr × Level × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr)))
    (target? : Option Lean.Expr) (atom : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let mut cur := atom
  let mut pf? : Option Lean.Expr := none
  for (S, u, inst, edges) in states do
    -- Collect distinct source states from `edges`
    let mut srcs : Array Lean.Expr := #[]
    for (a, _, _) in edges do
      let mut seen := false
      for s in srcs do
        if ← withNewMCtxDepth (isDefEq s a) then seen := true; break
      if !seen then srcs := srcs.push a
    for s in srcs do
      -- Check if `s` occurs inside `cur` via `kabstract`
      let body ← Meta.kabstract cur s
      if !body.hasLooseBVars then continue
      let some (s', extPf) ← findMaxReachable? edges s target? | continue
      let H := Lean.Expr.lam `s S body .default
      let monoHeapTy := mkApp3 (mkConst ``MonoHeap [u]) S inst H
      let .some hInst ← trySynthInstance monoHeapTy | continue
      let nextAtom := body.instantiate1 s'
      let stepPf ← withLocalDeclD `m mem64Type fun m =>
        withLocalDeclD `ha (mkApp cur m) fun ha => do
          let app := mkAppN (mkConst ``MonoHeap.mono [u])
            #[S, inst, H, hInst, s, s', m, extPf, ha]
          mkLambdaFVars #[m, ha] app
      pf? ← match pf? with
        | none => pure (some stepPf)
        | some prev =>
          withLocalDeclD `m mem64Type fun m =>
            withLocalDeclD `ha (mkApp atom m) fun ha => do
              let mid := mkApp2 prev m ha
              let fin := mkApp2 stepPf m mid
              pure (some (← mkLambdaFVars #[m, ha] fin))
      cur := nextAtom
  return pf?.map (fun pf => (cur, pf))

/-- Recursively walk a `⋆`-tree `P : Mem 64 → Prop` and upgrade all `MonoHeap` atoms in-place.
Returns `some (P', pf : ∀ m, P m → P' m)` if at least one atom upgraded. -/
private partial def upgradeMonoSepTree?
    (states : Array (Lean.Expr × Level × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr)))
    (target? : Option Lean.Expr) (P : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if let some (P1, P2) := matchSep? P then
    let r1? ← upgradeMonoSepTree? states target? P1
    let r2? ← upgradeMonoSepTree? states target? P2
    match r1?, r2? with
    | none, none => return none
    | some (P1', pf1), none =>
      let P' ← mkSep64 P1' P2
      let pf ← withLocalDeclD `m mem64Type fun m =>
        withLocalDeclD `h (mkApp P m) fun h => do
          let app ← mkAppM ``sep_mono_left #[pf1, h]
          mkLambdaFVars #[m, h] app
      return some (P', pf)
    | none, some (P2', pf2) =>
      let P' ← mkSep64 P1 P2'
      let pf ← withLocalDeclD `m mem64Type fun m =>
        withLocalDeclD `h (mkApp P m) fun h => do
          let app ← mkAppM ``sep_mono_right #[pf2, h]
          mkLambdaFVars #[m, h] app
      return some (P', pf)
    | some (P1', pf1), some (P2', pf2) =>
      let P' ← mkSep64 P1' P2'
      let pf ← withLocalDeclD `m mem64Type fun m =>
        withLocalDeclD `h (mkApp P m) fun h => do
          let app ← mkAppM ``sep_mono_both #[pf1, pf2, h]
          mkLambdaFVars #[m, h] app
      return some (P', pf)
  else
    upgradeMonoAtom? states target? P

/-- Upgrade all (or one specified) spatial heap hypotheses in `g` along active `MonoState.Extends`
edges in `lctx`. Returns `(g', numUpgraded)`. -/
def upgradeAllMonoHyps (g : MVarId) (target? : Option Lean.Expr := none)
    (onlyHyp? : Option FVarId := none) : MetaM (MVarId × Nat) := do
  let states ← g.withContext discoverActiveMonoStates
  if states.isEmpty then return (g, 0)
  let hyps : Array FVarId ← g.withContext do
    match onlyHyp? with
    | some fv => pure #[fv]
    | none =>
      let mut arr : Array FVarId := #[]
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if ty.hasExprMVar then continue
        if let .app _ m := ty.cleanupAnnotations then
          let mTy ← try inferType m catch _ => continue
          if ← withNewMCtxDepth (isDefEq mTy mem64Type) then
            arr := arr.push d.fvarId
      pure arr
  let mut curG := g
  let mut count : Nat := 0
  for fv in hyps do
    let upgraded? ← curG.withContext do
      let d ← fv.getDecl
      let ty ← instantiateMVars d.type
      let .app P m := ty.cleanupAnnotations | return none
      let some (P', impPf) ← upgradeMonoSepTree? states target? P | return none
      let newTy := mkApp P' m
      let newVal := mkApp2 impPf m (.fvar fv)
      return some (d.userName, newTy, newVal)
    if let some (userName, newTy, newVal) := upgraded? then
      let gAss ← curG.assert userName newTy newVal
      let (_, gInt) ← gAss.intro1P
      curG ← try gInt.clear fv catch _ => pure gInt
      count := count + 1
  return (curG, count)

/-- `fmono`: upgraded 1-line `pool_mono` + `pool_mono_heap`.
- If the goal is a pure monotone predicate or `MonoState.Extends`, closes it via BFS.
- Otherwise upgrades all `MonoHeap`-registered hypotheses across `⋆`-chains in the local context
  (or the specific hypothesis `at h`, optionally `to s'`). -/
@[tactic tacFmono] public def evalTacFmono : Tactic := fun stx => do
  let `(tactic| fmono $[to $tgtStx]? $[at $hStx]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  -- If no `to` / `at` modifiers, first try closing a pure monotone goal directly
  if tgtStx.isNone && hStx.isNone then
    let ty ← g.withContext do instantiateMVars (← g.getType)
    if let some pf ← g.withContext (solveFmonoPureGoal? ty) then
      g.assign pf
      replaceMainGoal []
      return
    let s ← saveState
    try
      evalTactic (← `(tactic| pool_mono))
      if (← getUnsolvedGoals).isEmpty then return
      s.restore
    catch _ => s.restore
  let tgt? ← g.withContext do tgtStx.mapM (Term.elabTerm · none)
  let onlyHyp? ← g.withContext do
    match hStx with
    | none => pure none
    | some hId =>
      match (← getLCtx).findFromUserName? hId.getId with
      | some d => pure (some d.fvarId)
      | none => throwError "fmono: unknown hypothesis `{hId.getId}`"
  let (g', count) ← upgradeAllMonoHyps g tgt? onlyHyp?
  if count == 0 && hStx.isSome then
    throwError "fmono: no upgradeable `MonoHeap` atoms found in target hypothesis"
  replaceMainGoal [g']

/-! ### `fcall_oom` Tactic Implementation -/

private def isBv64Lit (e : Lean.Expr) (n : Nat) : MetaM Bool := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then
    if let some v ← Meta.getNatValue? (e.getArg! 1) then return v == n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty ← whnfR (e.getArg! 0)
    if ty.isAppOfArity ``BitVec 1 then
      if let some v ← Meta.getNatValue? (e.getArg! 1) then return v == n
  return false

/-- Match `rc = 0#64` or `0#64 = rc` (or `1#64`), returning `(isZero, rcExpr)`. -/
private def matchRcEq01? (e : Lean.Expr) : MetaM (Option (Bool × Lean.Expr)) := do
  let some (_, lhs, rhs) := e.cleanupAnnotations.eq? | return none
  if ← isBv64Lit rhs 0 then return some (true, lhs)
  if ← isBv64Lit lhs 0 then return some (true, rhs)
  if ← isBv64Lit rhs 1 then return some (false, lhs)
  if ← isBv64Lit lhs 1 then return some (false, rhs)
  return none

/-- Match `rc = 0#64 ∨ rc = 1#64` or `rc = 1#64 ∨ rc = 0#64`. -/
private def isRc01Disj (e : Lean.Expr) : MetaM Bool := do
  let e := e.cleanupAnnotations
  if !e.isAppOfArity ``Or 2 then return false
  let some (b1, r1) ← matchRcEq01? (e.getArg! 0) | return false
  let some (b2, r2) ← matchRcEq01? (e.getArg! 1) | return false
  if b1 == b2 then return false
  withNewMCtxDepth (isDefEq r1 r2)

/-- Step only head `Expr.let_` nodes and split `Expr.jnz` via `FC.Head.head_wp_jnz`, discharging
the dead branch (whose condition is contradictory for the known `rc ∈ {0, 1}`) and returning the
single surviving branch goal. -/
private def stepOomJnzDeadBranch (g0 : MVarId) : TacticM MVarId := do
  let mut g := g0
  let mut ty ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let mut fuel : Nat := 32
  while fuel > 0 && ty.isAppOfArity ``LeanQbe.T.wp 6 do
    fuel := fuel - 1
    let wpArgs := ty.getAppArgs
    let e ← g.withContext (FC.Head.whnfHeadExpr wpArgs[4]!)
    if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
      let s ← saveState
      match ← g.withContext (FC.Head.stepLetHead g wpArgs (e.getArg! 4) (e.getArg! 5)) with
      | some [gNext] =>
        g := gNext
        ty ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData.headBeta
      | _ => s.restore; break
    else
      break
  let (gT, gF) ←
    if ty.isAppOfArity ``LeanQbe.T.wp 6 then
      let wpArgs := ty.getAppArgs
      let e ← g.withContext (FC.Head.whnfHeadExpr wpArgs[4]!)
      if e.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
        let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
        let X := wpArgs[3]!; let m := wpArgs[5]!
        let c := e.getArg! 3; let e1 := e.getArg! 4; let e2 := e.getArg! 5
        let vc := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.Ty.bool) c
        g.withContext <| FC.Head.assignHead2 g ``FC.Head.head_wp_jnz
          #[Γ, rs, Q, X, m, c, vc, e1, e2, FC.Head.mkRefl0 (Lean.mkConst ``Bool) vc]
      else
        setGoals [g]
        try evalTactic (← `(tactic| wp_unfold)) catch _ => pure ()
        let g' ← getMainGoal
        match ← g'.apply (mkConst ``And.intro) with
        | [a, b] => pure (a, b)
        | _ => throwError "fcall_oom: expected `Expr.jnz` after OOM call"
    else
      match ← g.apply (mkConst ``And.intro) with
      | [a, b] => pure (a, b)
      | _ => throwError "fcall_oom: expected `Expr.jnz` or `(_ → _) ∧ (_ → _)` after OOM call"
  -- Try closing `gT` as dead branch; if closed, return `gF` (after introing its trivial hyp)
  let tryCloseDead (gd : MVarId) : TacticM Bool := do
    let s ← saveState
    try
      setGoals [gd]
      evalTactic (← `(tactic| (intro h; first
        | exact Bool.noConfusion h
        | exact absurd rfl h
        | exact absurd h (by decide)
        | (simp at h))))
      if (← getUnsolvedGoals).isEmpty then return true
      s.restore; return false
    catch _ =>
      s.restore; return false
  if ← tryCloseDead gT then
    let (hFv, gLive) ← gF.intro1P
    let gLive ← try gLive.clear hFv catch _ => pure gLive
    return gLive
  if ← tryCloseDead gF then
    let (hFv, gLive) ← gT.intro1P
    let gLive ← try gLive.clear hFv catch _ => pure gLive
    return gLive
  throwError "fcall_oom: neither `jnz` branch was dead after substituting `rc ∈ \{0, 1}`"

/-- Specialize newly introduced guarded postconditions `0#64 = 0#64 → P` / `1#64 = 1#64 → P`
(including conjunctions `(1#64 = 1#64 → P1) ∧ (1#64 = 0#64 → P0)`) in the branch `g`. -/
private def specializeOomPostHyps (g0 : MVarId) (preFVars : FVarIdSet) : MetaM MVarId := do
  let mut g := g0
  let candFVs : Array FVarId ← g.withContext do
    let mut arr : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || preFVars.contains d.fvarId then continue
      arr := arr.push d.fvarId
    pure arr
  for fv in candFVs do
    let act? ← g.withContext do
      let some d := (← getLCtx).find? fv | return none
      let ty ← instantiateMVars d.type
      let tyW := ty.cleanupAnnotations
      -- Case 1: `(a = b → P1) ∧ (c = d → P2)`
      if tyW.isAppOfArity ``And 2 then
        let t1 := (tyW.getArg! 0).cleanupAnnotations
        let t2 := (tyW.getArg! 1).cleanupAnnotations
        if let .forallE _ dom1 _ _ := t1 then
          if let some (_, l, r) := dom1.cleanupAnnotations.eq? then
            if ← withNewMCtxDepth (isDefEq l r) then
              let lhsPf := mkApp3 (mkConst ``And.left) (tyW.getArg! 0) (tyW.getArg! 1) (.fvar fv)
              let pf := mkApp lhsPf (← mkEqRefl l)
              let pfTy ← inferType pf
              return some (d.userName, pfTy, pf)
        if let .forallE _ dom2 _ _ := t2 then
          if let some (_, l, r) := dom2.cleanupAnnotations.eq? then
            if ← withNewMCtxDepth (isDefEq l r) then
              let rhsPf := mkApp3 (mkConst ``And.right) (tyW.getArg! 0) (tyW.getArg! 1) (.fvar fv)
              let pf := mkApp rhsPf (← mkEqRefl l)
              let pfTy ← inferType pf
              return some (d.userName, pfTy, pf)
      -- Case 2: direct `a = a → P`
      if let .forallE _ dom _ _ := tyW then
        if let some (_, l, r) := dom.cleanupAnnotations.eq? then
          if ← withNewMCtxDepth (isDefEq l r) then
            let pf := mkApp (.fvar fv) (← mkEqRefl l)
            let pfTy ← inferType pf
            return some (d.userName, pfTy, pf)
      return none
    if let some (nm, pfTy, pf) := act? then
      let gAss ← g.assert nm pfTy pf
      let (newFv, gInt) ← gAss.intro1P
      g ← try gInt.clear fv catch _ => pure gInt
      -- Unpack top-level `P₁ ∧ P₂` so spatial predicates are exposed for `fmono`/`framecalc`
      let tyW ← g.withContext do instantiateMVars (← newFv.getDecl).type
      if tyW.isAppOfArity ``And 2 then
        let gs ← g.cases newFv
        if let some sg := gs[0]? then
          g := sg.mvarId
  return g

/-- `fcall_oom`: step a `{0, 1}` fallible call `fcall! hSpec`, split `rc = 0#64 ∨ rc = 1#64`,
discharge the dead `jnz` branches in both cases, specialize the `{0, 1}` postconditions, upgrade
all `MonoHeap` hypotheses via `fmono`, optionally discharge the `rc = 0#64` cleanup goal via
`on_fail`, and leave the cleanup (if not closed) and `rc = 1#64` continuation goals. -/
@[tactic tacFcallOom] public def evalTacFcallOom : Tactic := fun stx => do
  let `(tactic| fcall_oom $specStx $[=> $ids*]? $[using $uStx]? $[on_fail $failTac]?) := stx
    | throwUnsupportedSyntax
  let g0 ← getMainGoal
  let preFVars : FVarIdSet :=
    (← g0.getDecl).lctx.foldl (fun s d => s.insert d.fvarId) {}
  let decl ← g0.getDecl
  let specE ← g0.withContext (FC.elabUsing specStx)
  let usingE? ← g0.withContext do uStx.mapM (FC.elabUsing ·)
  let residual ← FC.runIsolated g0 fun eg => do
    let gs ← FC.C0Stepper.runFcallGoal { eg with mvarId := g0 } (some specE) usingE?
      (pendingDecls? := some (decl.lctx, decl.localInstances, {})) (v2 := true)
    return gs.map (·.mvarId)
  let some gCont := residual.head?
    | throwError "fcall_oom: `fcall!` produced no continuation goal"
  let extraSideGoals := residual.tail
  -- Optional renaming of newly introduced BitVec return values / states
  let mut gCur := gCont
  if let some nameIds := ids then
    let mut newValFVs : Array FVarId := #[]
    let dCont ← gCur.getDecl
    for d in dCont.lctx do
      if d.isImplementationDetail || preFVars.contains d.fvarId then continue
      let isP ← gCur.withContext (isProp d.type)
      if !isP then
        let tyW ← gCur.withContext (whnfR d.type)
        if tyW.isAppOfArity ``BitVec 1 then
          newValFVs := newValFVs.push d.fvarId
    for i in [:min nameIds.size newValFVs.size] do
      gCur ← gCur.rename newValFVs[i]! nameIds[i]!.getId
  -- Find the newly introduced `rc = 0#64 ∨ rc = 1#64` hypothesis
  let h01Fv? : Option FVarId ← gCur.withContext do
    for d in (← getLCtx).decls.toArray.reverse do
      let some d := d | continue
      if d.isImplementationDetail || preFVars.contains d.fvarId then continue
      let ty ← instantiateMVars d.type
      if ← isRc01Disj ty then
        return some d.fvarId
    return none
  let some h01Fv := h01Fv?
    | throwError "fcall_oom: could not find a newly introduced `rc = 0#64 ∨ rc = 1#64` hypothesis"
  let subgoals ← gCur.cases h01Fv
  if subgoals.size != 2 then
    throwError "fcall_oom: splitting `rc = 0#64 ∨ rc = 1#64` did not produce 2 goals"
  -- Process each branch: substitute `rc`, kill dead `jnz` branch, specialize post hyps, run `fmono`
  let mut gZero? : Option MVarId := none
  let mut gOne? : Option MVarId := none
  for sg in subgoals do
    let mut gB := sg.mvarId
    let eqFv := sg.fields[0]!.fvarId!
    let isZero ← gB.withContext do
      let eqTy ← instantiateMVars (← eqFv.getDecl).type
      match ← matchRcEq01? eqTy with
      | some (z, _) => pure z
      | none => throwError "fcall_oom: unexpected branch hypothesis `{eqTy}`"
    -- Substitute `rc = 0#64` / `rc = 1#64`
    gB ← try
        pure (← substCore gB eqFv (symm := false) (tryToSkip := false)).2
      catch _ =>
        setGoals [gB]
        let eqName ← gB.withContext do pure (← eqFv.getDecl).userName
        let eqId := mkIdent eqName
        try evalTactic (← `(tactic| subst $eqId)) catch _ => pure ()
        getMainGoal
    -- Step `if (rc == 0ULL)` and discharge the dead branch
    gB ← stepOomJnzDeadBranch gB
    -- Specialize `{0, 1}` postcondition implications
    gB ← specializeOomPostHyps gB preFVars
    -- Automatically upgrade all `MonoHeap` hypotheses along new `MonoState.Extends`
    let (gB', _) ← upgradeAllMonoHyps gB
    if isZero then gZero? := some gB' else gOne? := some gB'
  let some gZero := gZero? | throwError "fcall_oom: missing `rc = 0#64` branch"
  let some gOne := gOne? | throwError "fcall_oom: missing `rc = 1#64` branch"
  -- Run optional `on_fail` tactic on the `rc = 0#64` cleanup branch
  let mut failGoals : List MVarId := [gZero]
  if let some ftac := failTac then
    setGoals [gZero]
    evalTactic ftac
    failGoals := ← getUnsolvedGoals
  setGoals (failGoals ++ [gOne] ++ extraSideGoals)

/-! ### `fdom_merge` Tactic Implementation (`O(n)` `⋆`-Tree Collector) -/

private def matchDomMem? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``DomMem 1 then
    return some (e.getArg! 0)
  -- Also recognize any alias defeq to `DomMem D` (such as `Flint.Spec.MemDom D`)
  let args := e.getAppArgs
  if args.size == 1 then
    let D := args[0]!
    let dTy ← try inferType D catch _ => return none
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let predTy := Lean.Expr.forallE `_ bv64 (mkSort .zero) .default
    if ← withNewMCtxDepth (isDefEq dTy predTy) then
      if ← withNewMCtxDepth (isDefEq e (mkApp (mkConst ``DomMem) D)) then
        return some D
  return none

/-- Recursively extract and merge all `DomMem _` atoms from a `⋆`-tree `P`.
Returns `none` if `P` has no `DomMem` atoms, or `some (D, rem?, pf)` where
`pf : ∀ m, P m → DomMem D m` (if `rem? = none`) or `∀ m, P m → (DomMem D ⋆ R) m`. -/
private partial def extractDomMemTree? (P : Lean.Expr) :
    MetaM (Option (Lean.Expr × Option Lean.Expr × Lean.Expr)) := do
  if let some D ← matchDomMem? P then
    let pf ← withLocalDeclD `m mem64Type fun m =>
      withLocalDeclD `h (mkApp P m) fun h =>
        mkLambdaFVars #[m, h] h
    return some (D, none, pf)
  if let some (P1, P2) := matchSep? P then
    let r1? ← extractDomMemTree? P1
    let r2? ← extractDomMemTree? P2
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let mkOrD (D1 D2 : Lean.Expr) : Lean.Expr :=
      Lean.Expr.lam `k bv64 (mkApp2 (mkConst ``Or) (mkApp D1 (.bvar 0)) (mkApp D2 (.bvar 0)))
        .default
    match r1?, r2? with
    | none, none => return none
    | some (D1, none, pf1), none =>
      let pf ← mkAppM ``domMem_pull_l0 #[P2, pf1]
      return some (D1, some P2, pf)
    | some (D1, some R1, pf1), none =>
      let pf ← mkAppM ``domMem_pull_l1 #[P2, pf1]
      return some (D1, some (← mkSep64 R1 P2), pf)
    | none, some (D2, none, pf2) =>
      let pf ← mkAppM ``domMem_pull_r0 #[P1, pf2]
      return some (D2, some P1, pf)
    | none, some (D2, some R2, pf2) =>
      let pf ← mkAppM ``domMem_pull_r1 #[P1, pf2]
      return some (D2, some (← mkSep64 P1 R2), pf)
    | some (D1, none, pf1), some (D2, none, pf2) =>
      let pf ← mkAppM ``domMem_merge_00 #[pf1, pf2]
      return some (mkOrD D1 D2, none, pf)
    | some (D1, some R1, pf1), some (D2, none, pf2) =>
      let pf ← mkAppM ``domMem_merge_10 #[pf1, pf2]
      return some (mkOrD D1 D2, some R1, pf)
    | some (D1, none, pf1), some (D2, some R2, pf2) =>
      let pf ← mkAppM ``domMem_merge_01 #[pf1, pf2]
      return some (mkOrD D1 D2, some R2, pf)
    | some (D1, some R1, pf1), some (D2, some R2, pf2) =>
      let pf ← mkAppM ``domMem_merge_11 #[pf1, pf2]
      return some (mkOrD D1 D2, some (← mkSep64 R1 R2), pf)
  return none

/-- `fdom_merge`: collapse all `DomMem _` (or defeq `MemDom _`) atoms across an arbitrary
`⋆`-chain in hypothesis `h` (or all spatial hypotheses if `at h` is omitted) into a single
head `DomMem (fun k => D1 k ∨ D2 k ∨ ...)` in `O(tree size)`. -/
@[tactic tacFdomMerge] public def evalTacFdomMerge : Tactic := fun stx => do
  let `(tactic| fdom_merge $[at $hStx]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let hyps : Array FVarId ← g.withContext do
    match hStx with
    | some hId =>
      match (← getLCtx).findFromUserName? hId.getId with
      | some d => pure #[d.fvarId]
      | none => throwError "fdom_merge: unknown hypothesis `{hId.getId}`"
    | none =>
      let mut arr : Array FVarId := #[]
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if ty.hasExprMVar then continue
        if let .app _ m := ty.cleanupAnnotations then
          let mTy ← try inferType m catch _ => continue
          if ← withNewMCtxDepth (isDefEq mTy mem64Type) then
            arr := arr.push d.fvarId
      pure arr
  let mut curG := g
  let mut merged : Nat := 0
  for fv in hyps do
    let res? ← curG.withContext do
      let d ← fv.getDecl
      let ty ← instantiateMVars d.type
      let .app P m := ty.cleanupAnnotations | return none
      let some (D, rem?, pf) ← extractDomMemTree? P | return none
      let domAtom := mkApp (mkConst ``DomMem) D
      let P' ← match rem? with
        | none => pure domAtom
        | some R => mkSep64 domAtom R
      let newTy := mkApp P' m
      let newVal := mkApp2 pf m (.fvar fv)
      return some (d.userName, newTy, newVal)
    if let some (userName, newTy, newVal) := res? then
      let gAss ← curG.assert userName newTy newVal
      let (_, gInt) ← gAss.intro1P
      curG ← try gInt.clear fv catch _ => pure gInt
      merged := merged + 1
  if merged == 0 then
    throwError "fdom_merge: no `DomMem` atoms found to merge"
  replaceMainGoal [curG]

end

end LeanQbe.T.FC.Ext
