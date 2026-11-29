module

import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbeTest.T.FrameCalc.Budget

/-!
# Kissat-Scale `c0_record_bytes!` Stress Tests (144-field `FullHdr`, 1152B)

Evaluates `c0_header_record_bytes! [FullHdr] "kissat_internal.h"` (auto-emitting structural
`KissatDimacs` for `FullHdr.d : KissatDimacs`) under:
* **Stress Test A**: 4 / 8 / 12 / 16 sequential stores + read-after-write + unmodified reads
  across offsets `0..1144` of `FullHdr` (scaling curve measurement), plus an algebraic
  postcondition (`v + s.d.mv` vs `s.d.mv + v`) closed directly by `framecalc`.
* **Stress Test B**: 144-field `FullHdr` coexisting with 6 typed C0 `array` atoms (`values`,
  `mark`, `arena`, `trail`, `level`, `reason`) with zero bespoke carving bridge.
* **Stress Test C**: `bytes h (FullHdr.toBytes s) ⋆ region (h + 1152) slack ⊢`
  `region h (1152 + slack)` (including `slack = 0`), `FullHdr.of_region_frame` + C0 init, and
  `FullHdr.toBytes_inj`.
* **Stress Test D**: Whole-substruct `&h->d` callee test: C0 helper taking `KissatDimacs *d`
  called from `FullHdr *h` caller, framed via `FullHdr.slice_d` / `FullHdr.set_d_toBytes` and
  repacked back to `bytes h (FullHdr.toBytes { s with d := d' })`.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

namespace FCRecordKissatScaleTest

/-! ## 0. Generate `KissatDimacs` (32B) and structural `FullHdr` (144 fields, 1152B) -/

fc_budget 48000 in
c0_header_record_bytes! [FullHdr] "kissat_internal.h"

example : KissatDimacs.sizeof = 32 := rfl
example : FullHdr.sizeof = 1152 := rfl
example (s : FullHdr) : KissatDimacs := s.d

/-! ## 1. Stress Test A: 4 / 8 / 12 / 16 sequential stores + loads on 144-field `FullHdr` -/

c0_decl! kissat_scale_mod "
#include \"kissat_internal.h\"

u64 kissat_upd_4(u64 h_addr, u64 v) {
  FullHdr *h = (FullHdr *)h_addr;
  h->d.mv = h->d.mv + v;
  h->d.val = h->d.val + 1ULL;
  h->arena_len = h->arena_len + 2ULL;
  h->wlen = h->wlen + 3ULL;
  return h->d.mv + h->wlen + h->d.nc + h->fuel;
}

u64 kissat_upd_8(u64 h_addr, u64 v) {
  FullHdr *h = (FullHdr *)h_addr;
  h->d.mv = h->d.mv + v;
  h->d.val = h->d.val + 1ULL;
  h->arena_len = h->arena_len + 2ULL;
  h->wlen = h->wlen + 3ULL;
  h->trail_end = h->trail_end + 4ULL;
  h->propagated = h->propagated + 5ULL;
  h->cur_level = h->cur_level + 6ULL;
  h->conflicts = h->conflicts + 7ULL;
  return h->d.mv + h->conflicts + h->d.nc + h->fuel;
}

u64 kissat_upd_12(u64 h_addr, u64 v) {
  FullHdr *h = (FullHdr *)h_addr;
  h->d.mv = h->d.mv + v;
  h->d.val = h->d.val + 1ULL;
  h->arena_len = h->arena_len + 2ULL;
  h->wlen = h->wlen + 3ULL;
  h->trail_end = h->trail_end + 4ULL;
  h->propagated = h->propagated + 5ULL;
  h->cur_level = h->cur_level + 6ULL;
  h->conflicts = h->conflicts + 7ULL;
  h->learned_lits = h->learned_lits + 8ULL;
  h->restarts = h->restarts + 9ULL;
  h->oom = h->oom + 10ULL;
  h->unassigned = h->unassigned + 11ULL;
  return h->d.mv + h->unassigned + h->d.nc + h->fuel;
}

u64 kissat_upd_16(u64 h_addr, u64 v) {
  FullHdr *h = (FullHdr *)h_addr;
  h->d.mv = h->d.mv + v;
  h->d.val = h->d.val + 1ULL;
  h->arena_len = h->arena_len + 2ULL;
  h->wlen = h->wlen + 3ULL;
  h->trail_end = h->trail_end + 4ULL;
  h->propagated = h->propagated + 5ULL;
  h->cur_level = h->cur_level + 6ULL;
  h->conflicts = h->conflicts + 7ULL;
  h->learned_lits = h->learned_lits + 8ULL;
  h->restarts = h->restarts + 9ULL;
  h->oom = h->oom + 10ULL;
  h->unassigned = h->unassigned + 11ULL;
  h->probings = h->probings + 12ULL;
  h->eliminations = h->eliminations + 13ULL;
  h->ant_sz = h->ant_sz + 14ULL;
  h->res_sz = h->res_sz + 15ULL;
  return h->d.mv + h->res_sz + h->d.nc + h->fuel + h->rng_state;
}
"

fc_budget 4600 in
theorem kissat_upd_4_safe (Γ : Env) (X : XPost) (h v : BitVec 64) (s : FullHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    Func.wp Γ kissat_upd_4_body (h, v, ()) m
      (fun res m' =>
        res.1 = (s.d.mv + v) + (s.wlen + 3#64) + s.d.nc + s.fuel ∧
        (bytes h (FullHdr.toBytes { s with
          d := { s.d with mv := s.d.mv + v, val := s.d.val + 1#64 },
          arena_len := s.arena_len + 2#64,
          wlen := s.wlen + 3#64 }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 7500 in
/-- Algebraic postcondition test: `v + s.d.mv` (commuted vs C0 `h->d.mv + v`) closed directly
by `framecalc` on 144-field `FullHdr`. -/
theorem kissat_upd_4_alg_safe (Γ : Env) (X : XPost) (h v : BitVec 64) (s : FullHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    Func.wp Γ kissat_upd_4_body (h, v, ()) m
      (fun res m' =>
        res.1 = (v + s.d.mv) + (s.wlen + 3#64) + s.d.nc + s.fuel ∧
        (bytes h (FullHdr.toBytes { s with
          d := { s.d with mv := v + s.d.mv, val := s.d.val + 1#64 },
          arena_len := s.arena_len + 2#64,
          wlen := s.wlen + 3#64 }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 9200 in
theorem kissat_upd_8_safe (Γ : Env) (X : XPost) (h v : BitVec 64) (s : FullHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    Func.wp Γ kissat_upd_8_body (h, v, ()) m
      (fun res m' =>
        res.1 = (s.d.mv + v) + (s.conflicts + 7#64) + s.d.nc + s.fuel ∧
        (bytes h (FullHdr.toBytes { s with
          d := { s.d with mv := s.d.mv + v, val := s.d.val + 1#64 },
          arena_len := s.arena_len + 2#64,
          wlen := s.wlen + 3#64,
          trail_end := s.trail_end + 4#64,
          propagated := s.propagated + 5#64,
          cur_level := s.cur_level + 6#64,
          conflicts := s.conflicts + 7#64 }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 15000 in
theorem kissat_upd_12_safe (Γ : Env) (X : XPost) (h v : BitVec 64) (s : FullHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    Func.wp Γ kissat_upd_12_body (h, v, ()) m
      (fun res m' =>
        res.1 = (s.d.mv + v) + (s.unassigned + 11#64) + s.d.nc + s.fuel ∧
        (bytes h (FullHdr.toBytes { s with
          d := { s.d with mv := s.d.mv + v, val := s.d.val + 1#64 },
          arena_len := s.arena_len + 2#64,
          wlen := s.wlen + 3#64,
          trail_end := s.trail_end + 4#64,
          propagated := s.propagated + 5#64,
          cur_level := s.cur_level + 6#64,
          conflicts := s.conflicts + 7#64,
          learned_lits := s.learned_lits + 8#64,
          restarts := s.restarts + 9#64,
          oom := s.oom + 10#64,
          unassigned := s.unassigned + 11#64 }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

fc_budget 23500 in
theorem kissat_upd_16_safe (Γ : Env) (X : XPost) (h v : BitVec 64) (s : FullHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    Func.wp Γ kissat_upd_16_body (h, v, ()) m
      (fun res m' =>
        res.1 = (s.d.mv + v) + (s.res_sz + 15#64) + s.d.nc + s.fuel + s.rng_state ∧
        (bytes h (FullHdr.toBytes { s with
          d := { s.d with mv := s.d.mv + v, val := s.d.val + 1#64 },
          arena_len := s.arena_len + 2#64,
          wlen := s.wlen + 3#64,
          trail_end := s.trail_end + 4#64,
          propagated := s.propagated + 5#64,
          cur_level := s.cur_level + 6#64,
          conflicts := s.conflicts + 7#64,
          learned_lits := s.learned_lits + 8#64,
          restarts := s.restarts + 9#64,
          oom := s.oom + 10#64,
          unassigned := s.unassigned + 11#64,
          probings := s.probings + 12#64,
          eliminations := s.eliminations + 13#64,
          ant_sz := s.ant_sz + 14#64,
          res_sz := s.res_sz + 15#64 }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

/-! ## 2. Stress Test B: `FullHdr` coexisting with 6 typed C0 `array` atoms -/

c0_decl! kissat_multi_array_mod "
#include \"kissat_internal.h\"

u32 kissat_export_min_step(u64 h_addr, u64 aidx, u64 tidx, u64 midx) {
  FullHdr *h = (FullHdr *)h_addr;
  u32 *arena = (u32 *)h->arena;
  u32 *trail = (u32 *)h->trail;
  u8 *mark = (u8 *)h->mark;
  u32 lit = arena[aidx];
  trail[tidx] = lit;
  mark[midx] = (u8)1;
  h->trail_end = tidx + 1ULL;
  h->oom = 0ULL;
  h->conflicts = h->conflicts + 1ULL;
  return lit;
}
"

fc_budget 9200 in
theorem kissat_export_min_step_safe (Γ : Env) (X : XPost)
    (h aidx tidx midx : BitVec 64) (s : FullHdr)
    (vals mrk : List (BitVec 8)) (arena trl lvl rsn : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (ha : aidx.toNat < arena.length) (ha_ov : arena.length ≤ 2 ^ 62)
    (ht : tidx.toNat < trl.length) (ht_ov : trl.length ≤ 2 ^ 62)
    (hm_idx : midx.toNat < mrk.length)
    (hm : (bytes h (FullHdr.toBytes s) ⋆
           array (t := i8) s.values vals ⋆
           array (t := i8) s.mark mrk ⋆
           array (t := i32) s.arena arena ⋆
           array (t := i32) s.trail trl ⋆
           array (t := i32) s.level lvl ⋆
           array (t := i32) s.reason rsn ⋆ R) m) :
    Func.wp Γ kissat_export_min_step_body (h, aidx, tidx, midx, ()) m
      (fun res m' =>
        res.1 = arena[aidx.toNat] ∧
        ∃ (mrk' : List (BitVec 8)) (trl' : List (BitVec 32)),
          (bytes h (FullHdr.toBytes { s with
            trail_end := tidx + 1#64,
            oom := 0#64,
            conflicts := s.conflicts + 1#64 }) ⋆
           array (t := i8) s.values vals ⋆
           array (t := i8) s.mark mrk' ⋆
           array (t := i32) s.arena arena ⋆
           array (t := i32) s.trail trl' ⋆
           array (t := i32) s.level lvl ⋆
           array (t := i32) s.reason rsn ⋆ R) m' ∧
          mrk' = mrk.set midx.toNat 1#8 ∧
          trl' = trl.set tidx.toNat arena[aidx.toNat]) X := by
  have ha4 : (aidx * 4#64).toNat / 4 = aidx.toNat := by bv_omega
  have ht4 : (tidx * 4#64).toNat / 4 = tidx.toNat := by bv_omega
  sym =>
  fsteps
  ftactic => refine ⟨?_, ?_⟩
  · tactic => simp only [ha4]
  · ftactic =>
      apply Exists.intro _
      apply Exists.intro _
      refine ⟨?_, ?_, ?_⟩
    · framecalc
    · tactic => subst_vars; simp only [Nat.div_one]
    · tactic => subst_vars; simp only [ha4, ht4]

/-! ## 3. Stress Test C: `FullHdr` → `region` (with slack ≥ 0), `of_region_frame` + init, `inj` -/

fc_budget 750 in
theorem fullhdr_plus_slack_to_region (h : BitVec 64) (s : FullHdr) (slack : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hbound : 1152 + slack ≤ 2 ^ 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ region (h + 1152#64) slack ⋆ R) m) :
    (region h (1152 + slack) ⋆ R) m := by
  framecalc

fc_budget 200 in
theorem fullhdr_plus_zero_slack_to_region (h : BitVec 64) (s : FullHdr)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ region (h + 1152#64) 0 ⋆ R) m) :
    (region h (1152 + 0) ⋆ R) m := by
  framecalc

c0_decl! kissat_init_mod "
#include \"kissat_internal.h\"

void kissat_init_hdr(u64 h_addr, u64 mv, u64 nc, u64 cap) {
  FullHdr *h = (FullHdr *)h_addr;
  h->d.mv = mv;
  h->d.nc = nc;
  h->arena_cap = cap;
  h->oom = 0ULL;
  h->res_sz = 0ULL;
}
"

fc_budget 1500 in
theorem kissat_init_hdr_of_region (Γ : Env) (X : XPost) (h mv nc cap : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (region h 1152 ⋆ R) m) :
    Func.wp Γ kissat_init_hdr_body (h, mv, nc, cap, ()) m
      (fun _ m' =>
        ∃ s : FullHdr,
          s.d.mv = mv ∧ s.d.nc = nc ∧ s.arena_cap = cap ∧ s.oom = 0#64 ∧ s.res_sz = 0#64 ∧
          (bytes h (FullHdr.toBytes s) ⋆ R) m') X := by
  obtain ⟨s, hs⟩ := FullHdr.of_region_frame hm
  clear hm
  sym =>
  fsteps
  framecalc

theorem kissat_dimacs_inj {d₁ d₂ : KissatDimacs}
    (h : KissatDimacs.toBytes d₁ = KissatDimacs.toBytes d₂) : d₁ = d₂ :=
  KissatDimacs.toBytes_inj h

theorem fullhdr_inj {s₁ s₂ : FullHdr}
    (h : FullHdr.toBytes s₁ = FullHdr.toBytes s₂) : s₁ = s₂ :=
  FullHdr.toBytes_inj h

/-! ## 4. Stress Test D: Whole-substruct `&h->d` callee framing & repack -/

c0_decl! kissat_substruct_call_mod "
#include \"kissat_internal.h\"

void dimacs_bump(u64 d_addr, u64 dv) {
  KissatDimacs *d = (KissatDimacs *)d_addr;
  d->mv = d->mv + dv;
  d->val = d->val + 1ULL;
}

u64 kissat_call_dimacs_bump(u64 h_addr, u64 dv) {
  FullHdr *h = (FullHdr *)h_addr;
  dimacs_bump(h_addr, dv);
  return h->d.mv + h->d.val + h->fuel;
}
"

fc_budget 1100 in
theorem dimacs_bump_safe (Γ : Env) (X : XPost) (d_addr dv : BitVec 64) (d : KissatDimacs)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes d_addr (KissatDimacs.toBytes d) ⋆ R) m) :
    Func.wp Γ dimacs_bump_body (d_addr, dv, ()) m
      (fun _ m' =>
        (bytes d_addr (KissatDimacs.toBytes
          { d with mv := d.mv + dv, val := d.val + 1#64 }) ⋆ R) m') X := by
  sym =>
  fsteps
  framecalc

def dimacsBumpSpec : Spec [i64, i64] [] := fun xs m Q _ =>
  ∃ (d : KissatDimacs) (R : Mem 64 → Prop),
    (bytes xs.1 (KissatDimacs.toBytes d) ⋆ R) m ∧
    ∀ m',
      (bytes xs.1 (KissatDimacs.toBytes
        { d with mv := d.mv + xs.2.1, val := d.val + 1#64 }) ⋆ R) m' →
      Q () m'

fc_budget 3800 in
theorem kissat_call_dimacs_bump_safe (Γ : Env) (X : XPost) (h dv : BitVec 64) (s : FullHdr)
    (hΓ : ∀ xs m Q X, dimacsBumpSpec xs m Q X → Γ "dimacs_bump" [i64, i64] [] xs m Q X)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bytes h (FullHdr.toBytes s) ⋆ R) m) :
    Func.wp Γ kissat_call_dimacs_bump_body (h, dv, ()) m
      (fun res m' =>
        let d' : KissatDimacs := { s.d with mv := s.d.mv + dv, val := s.d.val + 1#64 }
        res.1 = d'.mv + d'.val + s.fuel ∧
        (bytes h (FullHdr.toBytes { s with d := d' }) ⋆ R) m') X := by
  sym =>
  fsteps
  ftactic =>
    refine wp_call_of_spec _ _ (hΓ _ _ _ _ ?_)
    dsimp only [dimacsBumpSpec, vals, Arg.val]
    refine ⟨s.d, bytes (h + 32#64) (List.drop 32 (FullHdr.toBytes s)) ⋆ R, ?_, ?_⟩
  · framecalc
  · ftactic =>
      intro m' hm'
      have hrepack : (bytes h (FullHdr.toBytes
          { s with d := { s.d with mv := s.d.mv + dv, val := s.d.val + 1#64 } }) ⋆ R) m' := by
        rw [← sep_assoc] at hm'
        have hlen : 32 ≤ (FullHdr.toBytes s).length := by rw [FullHdr.toBytes_length]; decide
        have hfit : (FullHdr.toBytes s).length ≤ 2 ^ 64 := by rw [FullHdr.toBytes_length]; decide
        have hpref := bytes_prefix_replace h (FullHdr.toBytes s)
          (KissatDimacs.toBytes { s.d with mv := s.d.mv + dv, val := s.d.val + 1#64 })
          32 hlen (KissatDimacs.toBytes_length _) hfit
        rw [FullHdr.set_d_toBytes] at hpref
        rw [← hpref] at hm'
        exact hm'
      clear hm'
    fsteps
    framecalc

/-! ## 5. Axiom audit (standard axioms only, zero `sorryAx`) -/

#eval Lean.collectAxioms ``kissat_upd_4_safe
#eval Lean.collectAxioms ``kissat_upd_4_alg_safe
#eval Lean.collectAxioms ``kissat_upd_8_safe
#eval Lean.collectAxioms ``kissat_upd_12_safe
#eval Lean.collectAxioms ``kissat_upd_16_safe
#eval Lean.collectAxioms ``kissat_export_min_step_safe
#eval Lean.collectAxioms ``fullhdr_plus_slack_to_region
#eval Lean.collectAxioms ``fullhdr_plus_zero_slack_to_region
#eval Lean.collectAxioms ``kissat_init_hdr_of_region
#eval Lean.collectAxioms ``kissat_dimacs_inj
#eval Lean.collectAxioms ``fullhdr_inj
#eval Lean.collectAxioms ``dimacs_bump_safe
#eval Lean.collectAxioms ``kissat_call_dimacs_bump_safe

end FCRecordKissatScaleTest
