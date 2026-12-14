module

import LeanQbe.T.Frontend.C0
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# End-to-end test of the C0 proof-scaling toolkit (`c0_layout_lemmas!`, `c0_hsteps`, `Env.ofTable`)

A small "solver state" module: an 8-field `Solver` struct, a `u64` trail array, an array scan
(`sv_find`, calling `sv_get` in its loop condition) and a backtrack-style loop (`sv_backtrack`)
that pops the trail, clears popped slots, and counts steps. The three functions are linked through
one `Env.ofTable` specification table, proved `ModuleOk` with `Env.ofTable_moduleOk`, and shown to
ignore exit continuations with `Env.ofTable_noExit`.

* `c0_decl_and_layout!` generates `structure Solver`, `Solver.At`, the `@[c0_load]` /
  `@[c0_store]` field lemmas, and the lowered C0 module from one single C0 source string;
  `c0_hsteps` finds them through the `Solver.At` footprint.
* The six fields the code never touches (`cap`, `level`, `flags`, `aux0`, `aux1`, and `found` in
  `sv_backtrack`) are never mentioned: stores produce record updates `{ s with f := v }`, and the
  `sv_backtrack` contract and invariant frame them with `AgreesExcept btMask s s'`.
* Later sections exercise recursive embedded-struct flattening, combined single-source
  `c0_layout_lemmas!`, and `.sdiv`/`.srem`/`.addc`/`.subb`/`.umulw`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.C0StepTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.FC
open scoped LeanQbe.T.FC

c0_decl_and_layout! sv "
typedef struct {
  u64 len; u64 cap; u64 level; u64 found; u64 steps; u64 flags; u64 aux0; u64 aux1;
} Solver;
u64 sv_get(u64 arr, u64 i) { return ((u64 *)arr)[i]; }
u64 sv_find(u64 sp, u64 arr, u64 key) {
  Solver *s = (Solver *)sp;
  u64 i = 0ULL;
  while (i < s->len) {
    if (sv_get(arr, i) == key) {
      s->found = i;
      return 1ULL;
    }
    i = i + 1ULL;
  }
  s->found = s->len;
  return 0ULL;
}
void sv_backtrack(u64 sp, u64 arr, u64 target) {
  Solver *s = (Solver *)sp;
  while (target < s->len) {
    s->len = s->len - 1ULL;
    ((u64 *)arr)[s->len] = 0ULL;
    s->steps = s->steps + 1ULL;
  }
}
"

/-! ## Generated layout -/

example : Solver.sizeof = 64 := rfl
example (s : Solver) (v : BitVec 64) : ({ s with found := v } : Solver).cap = s.cap := rfl

/-- `AgreesExcept` frames every field outside the mask by `rfl`. -/
example (s s' : Solver) (h : AgreesExcept (fun t => { t with len := 0, steps := 0 }) s s') :
    s'.cap = s.cap ∧ s'.aux1 = s.aux1 :=
  ⟨h.get Solver.cap, h.get Solver.aux1⟩

/-! ## Contracts -/

def svGetSpec : Spec [i64, i64] [i64] := fun (arr, i, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (R : Mem 64 → Prop) (hi : i.toNat < xs.length),
    (array (t := i64) arr xs ⋆ R) m ∧ Q (xs[i.toNat], ()) m

def svFindSpec : Spec [i64, i64, i64] [i64] := fun (sp, arr, key, ()) m Q _ =>
  ∃ (s : Solver) (xs : List (BitVec 64)) (R : Mem 64 → Prop), s.len.toNat ≤ xs.length ∧
    (Solver.At sp s ⋆ array (t := i64) arr xs ⋆ R) m ∧
    ∀ r k m', (Solver.At sp { s with found := k } ⋆ array (t := i64) arr xs ⋆ R) m' →
      (r = 1 → k.toNat < s.len.toNat ∧ xs[k.toNat]? = some key) →
      (r = 0 → ∀ j < s.len.toNat, xs[j]? ≠ some key) → Q (r, ()) m'

/-- The fields `sv_backtrack` may change. -/
abbrev btMask (t : Solver) : Solver := { t with len := 0, steps := 0 }

def svBacktrackSpec : Spec [i64, i64, i64] [] := fun (sp, arr, tgt, ()) m Q _ =>
  ∃ (s : Solver) (xs : List (BitVec 64)) (R : Mem 64 → Prop), s.len.toNat ≤ xs.length ∧
    (Solver.At sp s ⋆ array (t := i64) arr xs ⋆ R) m ∧
    ∀ s' ys m', AgreesExcept btMask s s' → s'.len.toNat = min s.len.toNat tgt.toNat →
      ys.length = xs.length → (∀ j < s'.len.toNat, ys[j]? = xs[j]?) →
      (Solver.At sp s' ⋆ array (t := i64) arr ys ⋆ R) m' → Q () m'

/-! ## `Func.wp` proofs -/

theorem sv_get_wp (Γ : Env) : ∀ a m Q X, svGetSpec a m Q X → Func.wp Γ sv_get_body a m Q X := by
  rintro ⟨arr, i, ⟨⟩⟩ m Q X ⟨xs, R, hi, hm, hQ⟩
  unfold Func.wp sv_get_body
  try fsteps_straight
  refine FC.Head.head_wp_load rfl (c0_load_array hm hi rfl (by decide)) ?_
  c0_hsteps
  exact hQ

theorem sv_find_wp (Γ : Env)
    (hGet : ∀ a m Q X, svGetSpec a m Q X → Γ "sv_get" [i64, i64] [i64] a m Q X) :
    ∀ a m Q X, svFindSpec a m Q X → Func.wp Γ sv_find_body a m Q X := by
  rintro ⟨sp, arr, key, ⟨⟩⟩ m Q X ⟨s, xs, R, hlen, hm, hQ⟩
  unfold Func.wp sv_find_body
  c0_hsteps_nogrp
  refine wp_loop_inv (fun v m => v.1.toNat ≤ s.len.toNat ∧ (∀ j < v.1.toNat, xs[j]? ≠ some key) ∧
      (Solver.At sp s ⋆ array (t := i64) arr xs ⋆ R) m) (fun v _ => s.len.toNat - v.1.toNat)
    (fun J hJ => by c0_hsteps; exact hJ _ _ ⟨by simp, by simp, hm⟩)
    (fun J v m ⟨hle, hne, hm⟩ hJ => ?_)
  dsimp only [OfNat.ofNat] at hm
  simp only [Solver.At, BitVec.ofNat_eq_ofNat] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        c0_hcall hGet
        refine ⟨xs, _, by omega, by framecalc, ?_⟩
        dsimp only
        sym =>
          fsteps
          · ftactic =>
              apply hQ 1#64 v.1
              · dsimp only [OfNat.ofNat]
                simp only [Solver.At, BitVec.ofNat_eq_ofNat]
                framecalc
              · exact fun _ => ⟨by omega, List.getElem?_eq_some_iff.2 ⟨_, by assumption⟩⟩
              · simp
          · ftactic =>
              dsimp only [OfNat.ofNat]; wnf_omega
          · ftactic =>
              refine ⟨by dsimp only [OfNat.ofNat]; wnf_omega, fun j hj => ?_, ?_⟩
              · dsimp only [OfNat.ofNat] at hj
                rcases Nat.lt_or_ge j v.1.toNat with h | h
                · exact hne j h
                obtain rfl : j = v.1.toNat := by wnf_omega
                simpa [List.getElem?_eq_getElem (show v.1.toNat < xs.length by omega)]
                  using (by assumption : ¬ xs[v.1.toNat] = key)
              · dsimp only [OfNat.ofNat]
                simp only [Solver.At, BitVec.ofNat_eq_ofNat]
                framecalc
    · ftactic =>
        apply hQ 0#64 s.len
        · dsimp only [OfNat.ofNat]
          simp only [Solver.At, BitVec.ofNat_eq_ofNat]
          framecalc
        · simp
        · exact fun _ j hj => hne j (by wnf_omega)

theorem sv_backtrack_wp (Γ : Env) :
    ∀ a m Q X, svBacktrackSpec a m Q X → Func.wp Γ sv_backtrack_body a m Q X := by
  rintro ⟨sp, arr, tgt, ⟨⟩⟩ m Q X ⟨s, xs, R, hlen, hm, hQ⟩
  unfold Func.wp sv_backtrack_body
  c0_hsteps_nogrp
  refine wp_loop_group (fun n _ m => ∃ s' ys, n = s'.len.toNat ∧ AgreesExcept btMask s s' ∧
      s'.len.toNat ≤ s.len.toNat ∧ (s'.len.toNat < s.len.toNat → tgt.toNat ≤ s'.len.toNat) ∧
      ys.length = xs.length ∧ (∀ j < s'.len.toNat, ys[j]? = xs[j]?) ∧
      (Solver.At sp s' ⋆ array (t := i64) arr ys ⋆ R) m)
    (fun J n _ m hJ ⟨s', ys, hn, hag, hle, hlt, hyl, hys, hm⟩ => ?_)
    (fun J hJ => by
      c0_hsteps
      exact hJ _ () m ⟨s, xs, rfl, .refl _ _, Nat.le_refl _, by omega, rfl, fun _ _ => rfl, hm⟩)
  dsimp only [Blocks.get, Member.here]
  try fsteps_straight
  refine FC.Head.head_wp_load rfl
    (Solver.load_len (m := m) (by dsimp only [Arg.val_var, OfNat.ofNat]; framecalc)) ?_
  c0_hsplit
  · have hlt_tgt : tgt.toNat < s'.len.toNat := by simpa [BitVec.ult] using hc
    try fsteps_straight
    refine FC.Head.head_wp_load rfl
      (Solver.load_len (m := m) (by dsimp only [Arg.val_var, OfNat.ofNat]; framecalc)) ?_
    try fsteps_straight
    refine FC.Head.head_wp_store rfl rfl
      (Solver.store_len (m := m) _ (by dsimp only [Arg.val_var, OfNat.ofNat]; framecalc)) ?_
    intro m1 hm1
    dsimp only [Arg.val_var, OfNat.ofNat] at hm1
    try fsteps_straight
    refine FC.Head.head_wp_load rfl
      (Solver.load_len (m := m1) (by dsimp only [Arg.val_var, OfNat.ofNat]; framecalc)) ?_
    try fsteps_straight
    have hi_arr : (s'.len - 1#64).toNat < ys.length := by wnf_omega
    refine FC.Head.head_wp_store rfl rfl
      (c0_store_array (m := m1) 0#64 (by dsimp only [Arg.val_var, OfNat.ofNat]; framecalc)
        hi_arr rfl (by decide)) ?_
    intro m2 hm2
    dsimp only [Arg.val_var, OfNat.ofNat] at hm2
    try fsteps_straight
    refine FC.Head.head_wp_load rfl
      (Solver.load_steps (m := m2) (by dsimp only [Arg.val_var, OfNat.ofNat]; framecalc)) ?_
    try fsteps_straight
    refine FC.Head.head_wp_store rfl rfl
      (Solver.store_steps (m := m2) _ (by dsimp only [Arg.val_var, OfNat.ofNat]; framecalc)) ?_
    intro m3 hm3
    dsimp only [Arg.val_var, OfNat.ofNat] at hm3
    c0_hsteps
    let s'' : Solver := { s' with len := s'.len - 1#64, steps := s'.steps + 1#64 }
    refine hJ (s'.len - 1#64).toNat () m3 (by subst hn; wnf_omega)
      ⟨s'', ys.set (s'.len - 1#64).toNat 0#64, rfl, hag.update _,
       by dsimp only [s'']; wnf_omega, fun _ => by dsimp only [s'']; wnf_omega,
       by simp [hyl], fun j hj => ?_, by dsimp only [s'']; framecalc⟩
    dsimp only [s''] at hj
    rw [List.getElem?_set_ne (by wnf_omega)]
    exact hys j (by wnf_omega)
  · c0_hsteps
    have hge_tgt : ¬ tgt.toNat < s'.len.toNat := by simpa [BitVec.ult] using hc
    exact hQ s' ys m hag (by omega) hyl hys hm

/-! ## Linking: one specification table for the whole module -/

def svTable : List SpecEntry :=
  [⟨"sv_get", [i64, i64], [i64], svGetSpec, true⟩,
    ⟨"sv_find", [i64, i64, i64], [i64], svFindSpec, true⟩,
    ⟨"sv_backtrack", [i64, i64, i64], [], svBacktrackSpec, true⟩]

abbrev svEnv : Env := Env.ofTable svTable

theorem svEnv_get : ∀ a m Q X, svGetSpec a m Q X → svEnv "sv_get" [i64, i64] [i64] a m Q X :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"sv_get", [i64, i64], [i64], svGetSpec, true⟩)
    (by simp [svTable]) (by decide) h

theorem sv_module_checkAcyclic : sv_module.checkAcyclic = true := by t_kernel_rfl

theorem sv_get_wf : Func.Wf sv_get_body := by t_wf_reify
theorem sv_find_wf : Func.Wf sv_find_body := by t_wf_reify
theorem sv_backtrack_wf : Func.Wf sv_backtrack_body := by t_wf_reify

/-- Headline: the whole module meets its specification table. -/
theorem svEnv_moduleOk : ModuleOk svEnv sv_module :=
  Env.ofTable_moduleOk sv_module_checkAcyclic ⟨sv_get_wf, sv_find_wf, sv_backtrack_wf, trivial⟩
    ⟨.of (sv_get_wp _), .of (sv_find_wp _ svEnv_get), .of (sv_backtrack_wp _), trivial⟩

/-- Every row is `noExit`, as `Compiled.fnSpec_noExit_id` requires. -/
theorem svEnv_noExit : ∀ f as bs xs m Q X X', svEnv f as bs xs m Q X → svEnv f as bs xs m Q X' :=
  Env.ofTable_noExit (by simp [svTable])

#assert_std3 sv_find_wp
#assert_std3 sv_backtrack_wp
#assert_std3 svEnv_moduleOk
#assert_std3 svEnv_noExit

/-! ## Embedded-struct flattening & single-source `c0_layout_lemmas!` -/

c0_decl_and_layout! nested "
typedef struct {
  u64 mv;
  u64 nc;
  u64 cur;
  u64 val;
} KissatDimacs;

struct TagBox {
  u32 id;
  u32 flags;
};

typedef union {
  u64 raw;
  u32 half;
} SkipUnion;

typedef struct {
  KissatDimacs d;
  u8 kind;
  struct TagBox tb;
  struct { u32 lo; u32 hi; } pair;
  SkipUnion u;
  u64 tail;
} NestedHdr;

typedef struct {
  u32 hdr;
  struct TagBox inner;
} MidBox;

typedef struct {
  u8 tag;
  MidBox m;
} DeepBox;

typedef struct {
  u64 only;
} SingleBox;

u64 nested_step(NestedHdr *h, u32 delta) {
  h->d.cur = h->d.cur + 1ULL;
  h->tb.flags = h->tb.flags + delta;
  h->pair.hi = h->pair.lo + delta;
  return h->d.mv + h->d.nc + (u64)h->tb.id + h->tail;
}

u32 deep_read_bump(DeepBox *b) {
  u32 x = b->m.inner.id;
  b->m.inner.flags = x + 1u;
  return x;
}

u64 single_swap(SingleBox *b, u64 v) {
  u64 old = b->only;
  b->only = v;
  return old;
}
"

/-! Verify exact SysV LP64 sizes and flattened offsets/types. -/

example : KissatDimacs.sizeof = 32 := rfl
example : TagBox.sizeof = 8 := rfl
example : NestedHdr.sizeof = 72 := rfl
example : DeepBox.sizeof = 16 := rfl
example : SingleBox.sizeof = 8 := rfl

example (p : BitVec 64) (h : NestedHdr) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (NestedHdr.At p h ⋆ R) m) :
    loadVal m i64 p = some h.d_mv ∧ loadVal m i64 (p + 8) = some h.d_nc ∧
    loadVal m i64 (p + 16) = some h.d_cur ∧ loadVal m i64 (p + 24) = some h.d_val ∧
    loadVal m i8 (p + 32) = some h.kind ∧ loadVal m i32 (p + 36) = some h.tb_id ∧
    loadVal m i32 (p + 40) = some h.tb_flags ∧ loadVal m i32 (p + 44) = some h.pair_lo ∧
    loadVal m i32 (p + 48) = some h.pair_hi ∧ loadVal m i64 (p + 64) = some h.tail :=
  ⟨NestedHdr.load_d_mv hm, NestedHdr.load_d_nc hm, NestedHdr.load_d_cur hm,
    NestedHdr.load_d_val hm, NestedHdr.load_kind hm, NestedHdr.load_tb_id hm,
    NestedHdr.load_tb_flags hm, NestedHdr.load_pair_lo hm, NestedHdr.load_pair_hi hm,
    NestedHdr.load_tail hm⟩

section SharedWpTests
variable (Γ : Env) {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}

theorem nested_step_wp (p : BitVec 64) (delta : BitVec 32) (h : NestedHdr) (Q : Post [i64])
    (hm : (NestedHdr.At p h ⋆ R) m)
    (hQ : ∀ m', (NestedHdr.At p
      { h with d_cur := h.d_cur + 1, tb_flags := h.tb_flags + delta,
               pair_hi := h.pair_lo + delta } ⋆ R) m' →
      Q (h.d_mv + h.d_nc + h.tb_id.setWidth 64 + h.tail, ()) m') :
    Func.wp Γ nested_step_body (p, delta, ()) m Q X := by
  unfold Func.wp nested_step_body
  dsimp only [OfNat.ofNat] at hm
  simp only [NestedHdr.At, BitVec.ofNat_eq_ofNat] at hm
  sym =>
    fsteps
    ftactic =>
      dsimp only [OfNat.ofNat]
      simp only [NestedHdr.At, BitVec.ofNat_eq_ofNat]
      framecalc

theorem deep_read_bump_wp (p : BitVec 64) (b : DeepBox) (Q : Post [i32])
    (hm : (DeepBox.At p b ⋆ R) m)
    (hQ : ∀ m', (DeepBox.At p { b with m_inner_flags := b.m_inner_id + 1 } ⋆ R) m' →
      Q (b.m_inner_id, ()) m') :
    Func.wp Γ deep_read_bump_body (p, ()) m Q X := by
  unfold Func.wp deep_read_bump_body
  dsimp only [OfNat.ofNat] at hm
  simp only [DeepBox.At, BitVec.ofNat_eq_ofNat] at hm
  sym =>
    fsteps
    ftactic =>
      dsimp only [OfNat.ofNat]
      simp only [DeepBox.At, BitVec.ofNat_eq_ofNat]
      framecalc

theorem single_swap_wp (p v : BitVec 64) (b : SingleBox) (Q : Post [i64])
    (hm : (SingleBox.At p b ⋆ R) m)
    (hQ : ∀ m', (SingleBox.At p { only := v } ⋆ R) m' → Q (b.only, ()) m') :
    Func.wp Γ single_swap_body (p, v, ()) m Q X := by
  unfold Func.wp single_swap_body
  simp only [SingleBox.At] at hm
  sym =>
    fsteps
    ftactic =>
      simp only [SingleBox.At]
      framecalc

/-! Combined C0 string (structs + functions) works directly with `c0_layout_lemmas!` too. -/

namespace CombinedSolo
c0_layout_lemmas! "
typedef struct { u32 x; u32 y; } Pt;
u32 pt_sum(Pt *p) { return p->x + p->y; }
"
example : Pt.sizeof = 8 := rfl
end CombinedSolo

/-! ## `.sdiv`, `.srem`, pointer subtraction, `.addc`, `.subb`, `.umulw` -/

c0_decl! arith "
i64 sdiv_srem_pos(i64 a, i64 b) {
  if (b <= 0LL) { return 0LL; }
  return (a / b) + (a % b);
}
i64 ptr_diff_u32(u32 *p, u32 *q) {
  return p - q;
}
i64 sdiv_unguarded(i64 a, i64 b) {
  return a / b;
}
u64 udiv_const(u64 x) {
  return (x * 20ULL) / 19ULL;
}
u64 arith_ext(u64 a, u64 b, bool cin) {
  u64 s = 0ULL; bool co = false;
  C0_TIE2(s, co, c0_addc64(a, b, cin));
  u64 d = 0ULL; bool bo = false;
  C0_TIE2(d, bo, c0_subb64(s, b, co));
  u64 lo = 0ULL; u64 hi = 0ULL;
  C0_TIE2(lo, hi, c0_umul128(d, a));
  return lo ^ hi ^ (u64)bo;
}
"

theorem sdiv_srem_pos_wp (a b : BitVec 64) (Q : Post [i64])
    (h0 : b.sle 0#64 = true → Q (0#64, ()) m)
    (hpos : b.sle 0#64 = false → Q (a.sdiv b + a.srem b, ()) m) :
    Func.wp Γ sdiv_srem_pos_body (a, b, ()) m Q X := by
  c0_hsteps!; · exact h0 hc
  · exact hpos hc

theorem ptr_diff_u32_wp (p q : BitVec 64) (Q : Post [i64])
    (hQ : Q ((p - q).sdiv 4#64, ()) m) :
    Func.wp Γ ptr_diff_u32_body (p, q, ()) m Q X := by c0_hsteps!; exact hQ

theorem sdiv_unguarded_wp (a b : BitVec 64) (Q : Post [i64])
    (hd : sdivDefined a b = true) (hQ : Q (a.sdiv b, ()) m) :
    Func.wp Γ sdiv_unguarded_body (a, b, ()) m Q X := by c0_hsteps!; exact hQ

theorem sdiv_unguarded_split_test (a b : BitVec 64) (Q : Post [i64])
    (hb : b ≠ 0) (hno : ¬ (a = BitVec.intMin 64 ∧ b = -1)) (hQ : Q (a.sdiv b, ()) m) :
    Func.wp Γ sdiv_unguarded_body (a, b, ()) m Q X := by c0_hsteps!; exact hQ

/-- When `sdivDefined` is not auto-provable, `c0_hsteps!` leaves the side condition as a subgoal
while continuing to symbolically execute the body. -/
example (a b : BitVec 64) (Q : Post [i64])
    (hQ : Q (a.sdiv b, ()) m) (hdef : True → sdivDefined a b = true) :
    Func.wp Γ sdiv_unguarded_body (a, b, ()) m Q X := by
  c0_hsteps!; · exact hdef trivial
  · exact hQ

theorem udiv_const_wp (x : BitVec 64) (Q : Post [i64])
    (hQ : Q ((x * 20#64) / 19#64, ()) m) :
    Func.wp Γ udiv_const_body (x, ()) m Q X := by c0_hsteps!; exact hQ

theorem arith_ext_wp (a b : BitVec 64) (cin : Bool) (Q : Post [i64])
    (hQ :
      let s := a + b + BitVec.ofNat 64 cin.toNat
      let co := decide (2 ^ 64 ≤ a.toNat + b.toNat + cin.toNat)
      let d := s - b - BitVec.ofNat 64 co.toNat
      let bo := decide (s.toNat < b.toNat + co.toNat)
      let lo := d * a
      let hi := BitVec.ofNat 64 (d.toNat * a.toNat / 2 ^ 64)
      Q (lo ^^^ hi ^^^ BitVec.ofNat 64 bo.toNat, ()) m) :
    Func.wp Γ arith_ext_body (a, b, cin, ()) m Q X := by c0_hsteps!; exact hQ

end SharedWpTests

#assert_std3 nested_step_wp
#assert_std3 deep_read_bump_wp
#assert_std3 single_swap_wp
#assert_std3 sdiv_srem_pos_wp
#assert_std3 ptr_diff_u32_wp
#assert_std3 arith_ext_wp

end LeanQbeTest.T.C0StepTest
end
