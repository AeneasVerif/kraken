/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Spec.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Parse
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Src.Transitive
public import LeanQbe.T.Examples.Kissat.Spec.Transitive
public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_clause
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause_impl
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause_raw
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_new_binary_clause
import LeanQbe.T.Examples.Kissat.Proofs.Clause.kissat_assign_unit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_minimize_mark
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_sort_deduced_clause
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_minimize_literal
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_lower_literal
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_block
import LeanQbe.T.Examples.Kissat.Proofs.Minimize.kissat_shrink_and_minimize_impl
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_activate_literal
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_clause
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_tumble_finish
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_dimacs_body_impl
import LeanQbe.T.Examples.Kissat.Proofs.Parse.kissat_parse_dimacs_body
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_reduce_literal
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_less
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_sort_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.kissat_transitive_reduction

/-!
# Coalesced Kissat `SegCert` Aggregator Batch 1 (`Proofs.SegCertBatch1`)

Coalesces `FullLeaf`-only `SegCert` subsystem hubs preserving exact
`LeanQbe.T.Examples.Kissat.Proofs.<Sub>` namespaces and `deps`/`specs_sigs`/`cert`
declarations verbatim (`0` `Proof.*` imports, `0` `public section`,
`framecalc.check = true`).

Subsystems: `Clause`, `Float64`, `Minimize`, `Parse`, `Transitive`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Clause
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Limits

/-- Small-footprint upstream specification table covering all external callees of `Src.Clause`. -/
@[expose] public def deps : List SpecEntry :=
  Arena.specs ++
  [ ⟨"kissat_has_binary", [i64, i32, i32], [.bool], hasBinSpec, true⟩
  , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
  , ⟨"kissat_pop_watch", [i64, i32, i32], [], popWatchSpec, true⟩
  , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩
  , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩
  , ⟨"kissat_mark_added_literal", [i64, i32], [], markAddedLiteralSpec, true⟩ ]

public theorem specs_sigs :
    Clause.specs.map SpecEntry.sig = fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Clause.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Clause.specs.all SpecEntry.noExit = true := rfl

/-- Canonical upward-only segment certificate for `Kissat.Src.Clause`. -/
public theorem cert : SegCert deps fns Clause.specs := by
  intro Γ hDeps hRows
  have hAlloc : Γ.Has "kissat_allocate_clause" Arena.allocClauseSpec :=
    SpecTable.has_at hDeps.left 1 rfl (by xfree)
  have hExt := hDeps.right
  have hHasBin : Γ.Has "kissat_has_binary" hasBinSpec :=
    SpecTable.has_at hExt 0 rfl (by xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hExt 1 rfl (by xfree)
  have hPop : Γ.Has "kissat_pop_watch" popWatchSpec :=
    SpecTable.has_at hExt 2 rfl (by xfree)
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    SpecTable.has_at hExt 3 rfl (by xfree)
  have hAss : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    SpecTable.has_at hExt 4 rfl (by xfree)
  have hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec :=
    SpecTable.has_at hExt 5 rfl (by xfree)
  have hImpl : Γ.Has "kissat_new_binary_clause_impl" addBinSpec :=
    SpecTable.has_at hRows 1 rfl (by xfree)
  unfold fns Clause.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_new_clause_wp Γ hAlloc hPush hPop hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_impl_wp Γ hHasBin hPush hAss hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_raw_wp Γ hPush hMark)
  · exact SpecEntry.Impl.of (kissat_new_binary_clause_wp Γ hImpl)
  · exact SpecEntry.Impl.of (kissat_assign_unit_wp Γ hBt hAss)

@[expose] public def subsysCert : SubsystemCert :=
  ⟨fns, Clause.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Clause

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

/-! ## 1. Shared Pure Arithmetic, Join Helpers & FrameCalc V2.9 Recipes -/

/-- Pure join combinator where memory `m` is unchanged and all join arguments are unconstrained. -/
private theorem wp_pure_group {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont ts) xs, wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m)
    (hentry : ∀ (J : Cont ts), (∀ xs, J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_group (fun _ m1 => m1 = m) (fun J xs _ hm => hm ▸ hbody J xs)
    (fun J hJ => hentry J (fun xs => hJ xs m rfl))

local fc_grind_recipe! f64_step := "
  fsteps_nogrp
  all_goals try fcall
  all_goals try ftactic =>
    refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_) <;> try rw [Blocks.get_here]"

local fc_grind_recipe! f64_step4 := "
  frecipe f64_step
  all_goals try frecipe f64_step
  all_goals try frecipe f64_step
  all_goals try frecipe f64_step"

local fc_grind_recipe! f64_step8 := "
  frecipe f64_step4
  all_goals try frecipe f64_step4"

local fc_recipe! f64_close4 := "sym => frecipe f64_step4"

/-- Binary-search MSB loop invariant at remaining bit width `k`. -/
private def MsbInv (k : Nat) (x0 x r : BitVec 64) : Prop :=
  x0 ≠ 0#64 →
    r.toNat + k ≤ 64 ∧ x ≠ 0#64 ∧ x.toNat < 2 ^ k ∧
    2 ^ r.toNat * x.toNat ≤ x0.toNat ∧ x0.toNat < 2 ^ r.toNat * (x.toNat + 1)

private theorem msb_inv_init (x0 : BitVec 64) : MsbInv 64 x0 x0 0#64 := fun hx0 =>
  ⟨by decide, hx0, x0.isLt, by simp, by simp⟩

private theorem msb_step_ge {h : Nat} {x0 x r : BitVec 64} (hh : 0 < h) (h2 : 2 * h ≤ 64)
    (hinv : MsbInv (2 * h) x0 x r) (hge : (1#64 <<< h).toNat ≤ x.toNat) :
    MsbInv h x0 (x >>> h) (r + BitVec.ofNat 64 h) := by
  intro hx0
  obtain ⟨hr, _, hxlt, hlo, hhi⟩ := hinv hx0
  have hpos2 : 0 < 2 ^ h := Nat.pow_pos (by omega)
  have h1s : (1#64 <<< h).toNat = 2 ^ h := by
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : h < 64)
    grind [Nat.one_shiftLeft]
  have hdiv_pos : 1 ≤ x.toNat / 2 ^ h := (Nat.le_div_iff_mul_le hpos2).mpr (by grind)
  have hdiv_lt : x.toNat / 2 ^ h < 2 ^ h :=
    (Nat.div_lt_iff_lt_mul hpos2).mpr
      (by rw [← Nat.pow_add, show h + h = 2 * h by omega]; exact hxlt)
  have hlt_mul : x.toNat + 1 ≤ 2 ^ h * (x.toNat / 2 ^ h + 1) := by
    have h1 := Nat.div_add_mod x.toNat (2 ^ h); have h2 := Nat.mod_lt x.toNat hpos2
    rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨by grind, by grind, by grind, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ r.toNat) (Nat.mul_div_le x.toNat (2 ^ h))
    rw [show (r + BitVec.ofNat 64 h).toNat = r.toNat + h by grind, Nat.pow_add, Nat.mul_assoc]
    grind
  · have := Nat.mul_le_mul_left (2 ^ r.toNat) hlt_mul
    rw [show (r + BitVec.ofNat 64 h).toNat = r.toNat + h by grind, Nat.pow_add, Nat.mul_assoc]
    grind

private theorem msb_step_lt {h : Nat} {x0 x r : BitVec 64}
    (hinv : MsbInv (2 * h) x0 x r) (hlt : ¬ (1#64 <<< h).toNat ≤ x.toNat) :
    MsbInv h x0 x r := by
  intro hx0
  obtain ⟨hr, hx, hxlt, hlo, hhi⟩ := hinv hx0
  have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : h < 64)
  grind [MsbInv, Nat.one_shiftLeft]

private theorem msb_inv_finish {x0 x r : BitVec 64} (hinv : MsbInv 2 x0 x r) :
    MsbBound x0 (if 2#64 ≤ x then r + 1#64 else r) := by
  intro hx0
  by_cases hge : 2#64 ≤ x
  · obtain ⟨hr, hne, hx1, hlo, hhi⟩ :=
      msb_step_ge (h := 1) (by omega) (by omega) hinv (by grind) hx0
    have hxval : (x >>> 1).toNat = 1 := by grind
    simp only [hge, ↓reduceIte, hxval, Nat.mul_one, show (1 : Nat) + 1 = 2 from rfl] at hr hlo hhi ⊢
    exact ⟨by grind, hlo, by rwa [Nat.pow_succ]⟩
  · obtain ⟨hr, hne, hx1, hlo, hhi⟩ := msb_step_lt (h := 1) hinv (by grind) hx0
    have hxval : x.toNat = 1 := by grind
    simp only [hge, ↓reduceIte, hxval, Nat.mul_one, show (1 : Nat) + 1 = 2 from rfl] at hr hlo hhi ⊢
    exact ⟨by grind, hlo, by rwa [Nat.pow_succ]⟩

private theorem inv_d_round_ne_zero {x msb : BitVec 64}
    (hmsb_lt : msb.toNat < 64) (hlo : 2 ^ msb.toNat ≤ x.toNat) (hgt : 52 < msb.toNat) :
    let sh := msb - 52#64
    let m0 := x >>> sh
    m0 ≠ 0#64 ∧ (m0 + 1#64 ≠ 0#64) ∧ ((m0 + 1#64) >>> 1 ≠ 0#64) := by
  have hsh : (msb - 52#64).toNat = msb.toNat - 52 := by grind
  have hm0 : (x >>> (msb - 52#64)).toNat = x.toNat / 2 ^ (msb.toNat - 52) := by
    change (x >>> (msb - 52#64).toNat).toNat = _; rw [hsh]; grind
  have hpow : 2 ^ msb.toNat = 2 ^ 52 * 2 ^ (msb.toNat - 52) := by
    rw [← Nat.pow_add, show 52 + (msb.toNat - 52) = msb.toNat by omega]
  have hm_ge : 2 ^ 52 ≤ (x >>> (msb - 52#64)).toNat := by
    have := (Nat.le_div_iff_mul_le (Nat.pow_pos (a := 2) (n := msb.toNat - 52) (by omega))).mpr
      (by rw [← hpow]; exact hlo)
    grind
  have h2_le : 2 ≤ 2 ^ (msb.toNat - 52) :=
    Nat.le_trans (by decide) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ msb.toNat - 52))
  have h64_le : 2 ^ 64 ≤ 2 ^ 63 * 2 ^ (msb.toNat - 52) := by
    have := Nat.mul_le_mul_left (2 ^ 63) h2_le
    rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]; exact this
  have hm_lt : (x >>> (msb - 52#64)).toNat < 2 ^ 63 := by
    have := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (a := 2) (n := msb.toNat - 52) (by omega))).mpr
      (Nat.lt_of_lt_of_le x.isLt h64_le)
    grind
  have h52 : (2 ^ 52 : Nat) = 2 ^ 51 * 2 := by decide
  have h63 : (2 ^ 63 + 1 : Nat) < 2 ^ 64 := by decide
  refine ⟨by grind, by grind, by grind⟩

/-- Normalizing a nonzero subnormal 52-bit mantissa `b` by `52 - msb(b)` yields a nonzero value. -/
private theorem div_subnorm_shl_ne_zero {b msb : BitVec 64}
    (hb0 : b ≠ 0#64) (heb : b >>> 52 = 0#64)
    (hmsb : MsbBound (b &&& ((1#64 <<< 52) - 1#64)) msb) :
    ((b &&& ((1#64 <<< 52) - 1#64)) <<< ((52#64 - msb).toNat % 64)) ≠ 0#64 := by
  have hb_lt : b.toNat < 2 ^ 52 := by
    have hdiv : b.toNat / 2 ^ 52 = 0 := by
      have h1 : b.toNat >>> 52 = 0 := by
        simpa [BitVec.toNat_ushiftRight] using congrArg BitVec.toNat heb
      rwa [Nat.shiftRight_eq_div_pow] at h1
    exact (Nat.div_eq_zero_iff.mp hdiv).resolve_left (by decide)
  have hmask : b &&& ((1#64 <<< 52) - 1#64) = b := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((1#64 <<< 52) - 1#64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb_lt]
  rw [hmask] at hmsb ⊢
  obtain ⟨hmsb_lt, hlo, hhi⟩ := hmsb hb0
  have hmsb_lt52 : msb.toNat < 52 := by
    refine Nat.lt_of_not_ge fun hge => ?_
    have hpow : 2 ^ 52 ≤ 2 ^ msb.toNat := Nat.pow_le_pow_right (by omega) hge
    omega
  have hsh : (52#64 - msb).toNat % 64 = 52 - msb.toNat := by grind
  have hlt64 : b.toNat * 2 ^ (52 - msb.toNat) < 2 ^ 64 := by
    have h1 : b.toNat * 2 ^ (52 - msb.toNat) < 2 ^ (msb.toNat + 1) * 2 ^ (52 - msb.toNat) :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by omega))
    rw [← Nat.pow_add, show msb.toNat + 1 + (52 - msb.toNat) = 53 by omega] at h1
    exact Nat.lt_trans h1 (by decide)
  have hge52 : 2 ^ 52 ≤ b.toNat * 2 ^ (52 - msb.toNat) := by
    have h1 := Nat.mul_le_mul_right (2 ^ (52 - msb.toNat)) hlo
    rwa [← Nat.pow_add, show msb.toNat + (52 - msb.toNat) = 52 by omega] at h1
  intro h0
  have hto := congrArg BitVec.toNat h0
  rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64,
    BitVec.toNat_zero] at hto
  have : 0 < 2 ^ 52 := by decide
  omega

private theorem msb_step_join {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[i64, i64]] → Blocks Val Cont rs [[i64, i64]]}
    {entry : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (h : Nat) (x0 : BitVec 64)
    (hbody : ∀ (J : Cont [i64, i64]) x r, MsbInv h x0 x r →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (x, r, ())) m)
    (hentry : ∀ (J : Cont [i64, i64]),
      (∀ x r, MsbInv h x0 x r → J (x, r, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]]) bodies entry) m :=
  wp_join_group (fun (x, r, ()) m1 => m1 = m ∧ MsbInv h x0 x r)
    (fun J (x, r, ()) _ ⟨hm, hinv⟩ => hm ▸ hbody J x r hinv)
    (fun J hJ => hentry J (fun x r hinv => hJ (x, r, ()) m ⟨rfl, hinv⟩))

private theorem wp_let_udiv64_gen {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b.val ≠ 0#64) (hk : ∀ d : BitVec 64, wp Γ Q X (k (d, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.udiv 64) (a, b, ())) k) m :=
  wp_udiv a b k hb fun d _ => hk d

private theorem wp_let_op_gen {Γ : Env} {sig ts rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {c : OpCode sig ts} {args : Tup (Arg Val) sig}
    {k : Tup Val ts → Expr Val Cont rs}
    (hok : c.wp (vals args) (fun _ => True))
    (hk : ∀ v, wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk c args) k) m := by
  rw [wp_let_op]
  exact OpCode.wp_mono c (vals args) (fun v _ => hk v) hok

/-! ## 2. Per-Function WP Soundness Proofs -/

private theorem f64u_msb64_wp (Γ : Env) :
    ∀ a m Q X, f64uMsb64Spec a m Q X → Func.wp Γ f64u_msb64_body a m Q X := by
  rintro ⟨x0, ⟨⟩⟩ m Q _ hQ
  unfold Func.wp f64u_msb64_body
  have h0 : MsbInv 64 x0 x0 0#64 := msb_inv_init x0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine msb_step_join 32 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
      · rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            refine msb_step_join 16 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
            · rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine msb_step_join 8 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
                  · rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine msb_step_join 4 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
                        · rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine msb_step_join 2 x0 (fun _ x r hinv => ?_) (fun _ _ => ?_)
                              · rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps
                                  · ftactic =>
                                      have hf := msb_inv_finish hinv
                                      simp [show 2#64 ≤ x from by assumption] at hf
                                      exact hf
                                  · ftactic =>
                                      have hf := msb_inv_finish hinv
                                      simp [show ¬ (2#64 ≤ x) from by assumption] at hf
                                      exact hf
                              · sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact msb_step_ge (h := 2)
                                        (by omega) (by omega) hinv (by assumption)
                                  · ftactic => exact msb_step_lt (h := 2) hinv (by assumption)
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact msb_step_ge (h := 4)
                                  (by omega) (by omega) hinv (by assumption)
                            · ftactic => exact msb_step_lt (h := 4) hinv (by assumption)
                  · sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact msb_step_ge (h := 8)
                            (by omega) (by omega) hinv (by assumption)
                      · ftactic => exact msb_step_lt (h := 8) hinv (by assumption)
            · sym =>
                fsteps_nogrp
                · ftactic => exact msb_step_ge (h := 16) (by omega) (by omega) hinv (by assumption)
                · ftactic => exact msb_step_lt (h := 16) hinv (by assumption)
      · sym =>
          fsteps_nogrp
          · ftactic => exact msb_step_ge (h := 32) (by omega) (by omega) h0 (by assumption)
          · ftactic => exact msb_step_lt (h := 32) h0 (by assumption)

private theorem f64u_round_pack_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec) :
    ∀ a m Q X, f64uRoundPackSpec a m Q X → Func.wp Γ f64u_round_pack_body a m Q X := by
  rintro ⟨exp, sig55, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_round_pack_body
  sym => frecipe f64_step8

private theorem f64u_add_slow_wp (Γ : Env)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec) :
    ∀ a m Q X, f64uAddSlowSpec a m Q X → Func.wp Γ f64u_add_slow_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_add_slow_body
  sym => frecipe f64_step8

private theorem f64u_add_wp (Γ : Env)
    (hAddSlow : Γ.Has "f64u_add_slow" f64uAddSlowSpec) :
    ∀ a m Q X, f64uAddSpec a m Q X → Func.wp Γ f64u_add_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_add_body
  sym => frecipe f64_step8

private theorem f64u_sub_wp (Γ : Env)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec) :
    ∀ a m Q X, f64uSubSpec a m Q X → Func.wp Γ f64u_sub_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_sub_body
  sym => frecipe f64_step8

private theorem f64u_mul_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec) :
    ∀ a m Q X, f64uMulSpec a m Q X → Func.wp Γ f64u_mul_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_mul_body
  sym =>
    frecipe f64_step8
    all_goals try frecipe f64_step8
    all_goals try frecipe f64_step4

private theorem f64u_div_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec) :
    ∀ a m Q X, f64uDivSpec a m Q X → Func.wp Γ f64u_div_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_div_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hb0 : b ≠ 0#64 := by assumption
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
      · rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (fun (mb', _, _, ()) m1 => m1 = m ∧ mb' ≠ 0#64) ?_ ?_
            · rintro _ ⟨mb', ean', ebn', ⟨⟩⟩ m1 ⟨rfl, hmb0⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
                  · rw [Blocks.get_here]
                    repeat
                      first
                      | (refine wp_let_udiv64_gen hmb0 fun _ => ?_)
                      | (refine wp_let_op_gen (by trivial) fun _ => ?_)
                    sym => frecipe f64_step8
                  · sym => frecipe f64_step8
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine ⟨rfl, fun h => ?_⟩
                    have h52 := congrArg (fun v : BitVec 64 => v.getLsbD 52) h
                    simp at h52
                · ftactic =>
                    have heb : b >>> 52 = 0#64 := by assumption
                    refine wp_call_of_spec _ _ ?_
                    dsimp only [LeanQbe.T.vals, Arg.val]
                    apply hMsb
                    refine fun msb hmsb => ?_
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨rfl, div_subnorm_shl_ne_zero hb0 heb hmsb⟩
      · sym => frecipe f64_step8

private theorem f64u_inv_u64_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec) :
    ∀ a m Q X, f64uInvU64Spec a m Q X → Func.wp Γ f64u_inv_u64_body a m Q X := by
  rintro ⟨k, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_inv_u64_body
  sym =>
    fsteps_nogrp
    fcall! hMsb
    ftactic =>
      have hk0 : k ≠ 0#64 := by assumption
      rename_i msb hmsb
      have hmsb_b := hmsb hk0
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun (_, d, _, ()) m1 => m1 = m ∧ d ≠ 0#64) ?_ ?_
          · rintro _ ⟨msb1, d, d_msb, ⟨⟩⟩ m1 ⟨rfl, hd0⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic => frecipe f64_close4
              · ftactic => frecipe f64_close4
              · ftactic =>
                  refine wp_loop_inv (ts := [i64, i64, i64])
                    (fun _ m2 => m2 = m1)
                    (fun (s2, _, _, ()) _ => s2.toNat) ?_ ?_
                  · intro _ hLoop
                    sym =>
                      fsteps_nogrp
                      ftactic => rfl
                  · rintro _ ⟨s2, q, rem, ⟨⟩⟩ m2 rfl hLoop
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hs2_pos : 0 < s2.toNat := by assumption
                          refine wp_join_group (fun (st, ()) m3 =>
                            m3 = m2 ∧ 1 ≤ st.toNat ∧ st.toNat ≤ s2.toNat) ?_ ?_
                          · rintro _ ⟨st, ⟨⟩⟩ m3 ⟨rfl, hst1, hst2⟩
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic => bv_omega
                              · ftactic => rfl
                          · intro _ _
                            sym =>
                              fsteps_nogrp
                              · ftactic => refine ⟨rfl, by decide, by bv_omega⟩
                              · ftactic => refine ⟨rfl, by bv_omega, by bv_omega⟩
                      · ftactic => frecipe f64_close4
          · intro _ hOuter
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgt52 : 52 < msb.toNat := by assumption
                  obtain ⟨hm0, hm1, hm2⟩ := inv_d_round_ne_zero hmsb_b.1 hmsb_b.2.1 hgt52
                  have hsh : (msb - 52).toNat % 64 = (msb - 52#64).toNat := by
                    have := hmsb_b.1; grind (instances := 0)
                  refine wp_join_group (fun (msb', m', ()) m1 => m1 = m ∧ m' ≠ 0#64) ?_ ?_
                  · rintro _ ⟨msb', m', ⟨⟩⟩ m1 ⟨rfl, hm'0⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨rfl, hm'0⟩
                  · intro _ hInner
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join0 (fun m1 => m1 = m) (fun _ m1 hm1eq => ?_) (fun _ hJ => ?_)
                        · rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group
                                (fun (_, m'', ()) m2 => m2 = m1 ∧ m'' ≠ 0#64) ?_ ?_
                              · rintro _ ⟨msb'', m'', ⟨⟩⟩ m2 ⟨rfl, hm''0⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨hm1eq, hm''0⟩
                              · intro _ _
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hsh]; exact ⟨rfl, hm2⟩
                                  · ftactic => rw [hsh]; exact ⟨rfl, hm1⟩
                        · sym =>
                            fsteps_nogrp
                            · ftactic => rfl
                            · ftactic => rfl
                            · ftactic => rw [hsh]; exact ⟨rfl, hm0⟩
                            · ftactic => rw [hsh]; exact ⟨rfl, hm0⟩
              · ftactic => exact ⟨rfl, hk0⟩

private theorem f64u_from_u64_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec) :
    ∀ a m Q X, f64uFromU64Spec a m Q X → Func.wp Γ f64u_from_u64_body a m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_from_u64_body
  sym =>
    frecipe f64_step4
    all_goals try frecipe f64_step

private theorem f64u_to_u64_wp (Γ : Env) :
    ∀ a m Q X, f64uToU64Spec a m Q X → Func.wp Γ f64u_to_u64_body a m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_to_u64_body
  sym => fsteps_nogrp

private theorem u64_mul128_wp (Γ : Env) :
    ∀ a m Q X, u64Mul128Spec a m Q X → Func.wp Γ u64_mul128_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp u64_mul128_body
  sym => fsteps_nogrp

private theorem f64s_add_wp (Γ : Env)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hSub : Γ.Has "f64u_sub" f64uSubSpec) :
    ∀ a m Q X, f64sAddSpec a m Q X → Func.wp Γ f64s_add_body a m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64s_add_body
  sym => frecipe f64_step4

private theorem f64u_log10_u64_wp (Γ : Env)
    (hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec)
    (hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec)
    (hMul128 : Γ.Has "u64_mul128" u64Mul128Spec) :
    ∀ a m Q X, f64uLog10U64Spec a m Q X → Func.wp Γ f64u_log10_u64_body a m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  unfold Func.wp f64u_log10_u64_body
  sym =>
    fsteps_nogrp
    fcall! hMsb
    fsteps_nogrp
    ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
      · rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i64, i64])
              (fun (_, _, i, ()) m1 => m1 = m ∧ i.toNat ≤ 64)
              (fun (_, _, i, ()) _ => 64 - i.toNat) ?_ ?_
            · intro _ hLoop
              sym =>
                fsteps_nogrp
                ftactic => exact ⟨rfl, by decide⟩
            · rintro _ ⟨m0, frac, i, ⟨⟩⟩ m1 ⟨rfl, hile⟩ hLoop
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · fcall! hMul128
                  frecipe f64_step
                  all_goals try frecipe f64_step
                  all_goals try frecipe f64_step
                  all_goals (try ftactic => first | exact ⟨rfl, by bv_omega⟩ | bv_omega)
                · fcall! hMul128
                  frecipe f64_step4
                  all_goals try frecipe f64_step
                  all_goals try frecipe f64_step
      · sym => fsteps_nogrp

private theorem kissat_nlogpown_wp (Γ : Env)
    (hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec) :
    ∀ a m Q X, kissatNlogpownSpec a m Q X → Func.wp Γ kissat_nlogpown_body a m Q X := by
  rintro ⟨count, exponent, ⟨⟩⟩ m Q X hQ
  unfold Func.wp kissat_nlogpown_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_)
      · rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          fcall! hLog
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i64])
              (fun (_, i, ()) m1 => m1 = m ∧ i.toNat ≤ exponent.toNat)
              (fun (_, i, ()) _ => exponent.toNat - i.toNat) ?_ ?_
            · intro _ hLoop
              sym =>
                fsteps_nogrp
                ftactic => exact ⟨rfl, Nat.zero_le _⟩
            · rintro _ ⟨factor, i, ⟨⟩⟩ m1 ⟨rfl, hile⟩ hLoop
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · fcall! hMul
                  fsteps_nogrp
                  · ftactic => bv_omega
                  · ftactic => exact ⟨rfl, by bv_omega⟩
                · fcall! hFrom
                  fsteps_nogrp
                  fcall! hMul
                  fsteps_nogrp
      · sym => fsteps_nogrp

private theorem kissat_get_watermark4_wp (Γ : Env) :
    ∀ a m Q X, getWatermark4Spec a m Q X → Func.wp Γ kissat_get_watermark4_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨ext, R, hgeom, hm, hQ⟩
  have hlen : ext.length = 288 := hgeom.len
  unfold Func.wp kissat_get_watermark4_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        unfold wm4Read
        have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
        simp [h0, show ext[0] ≠ m6Magic from by assumption]
    · ftactic => exact hm
    · ftactic =>
        unfold wm4Read wm4Word
        have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
        have h25 : ext[25]? = some ext[25] := List.getElem?_eq_getElem (by omega)
        simp [h0, h25, show ext[0] = m6Magic from by assumption]
    · ftactic => exact hm

private theorem kissat_set_watermark4_wp (Γ : Env) :
    ∀ a m Q X, setWatermark4Spec a m Q X → Func.wp Γ kissat_set_watermark4_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨ext, R, hgeom, hm, hQ⟩
  have hlen : ext.length = 288 := hgeom.len
  unfold Func.wp kissat_set_watermark4_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine hQ ext m ?_ (by framecalc)
        unfold wm4Write
        have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
        simp [h0, show ext[0] ≠ m6Magic from by assumption]
    · ftactic =>
        refine hQ _ _ ?_ (by framecalc)
        unfold wm4Write wm4Word
        have h0 : ext[0]? = some ext[0] := List.getElem?_eq_getElem (by omega)
        have h25 : ext[25]? = some ext[25] := List.getElem?_eq_getElem (by omega)
        simp [h0, h25, show ext[0] = m6Magic from by assumption]
        congr 1

/-! ## 3. Canonical Table Properties & Segment Certificate -/

public theorem specs_nodup : (Spec.Float64.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Float64.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs : Spec.Float64.specs.map SpecEntry.sig = Src.Float64.fns.map Fn.sig :=
  rfl

public theorem cert : SegCert ([] : List SpecEntry) Src.Float64.fns Spec.Float64.specs := by
  intro Γ _ hOwn
  have hMsb : Γ.Has "f64u_msb64" f64uMsb64Spec := SpecTable.has_at hOwn 0 rfl (by xfree)
  have hPack : Γ.Has "f64u_round_pack" f64uRoundPackSpec := SpecTable.has_at hOwn 1 rfl (by xfree)
  have hAddSlow : Γ.Has "f64u_add_slow" f64uAddSlowSpec := SpecTable.has_at hOwn 2 rfl (by xfree)
  have hAdd : Γ.Has "f64u_add" f64uAddSpec := SpecTable.has_at hOwn 3 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" f64uSubSpec := SpecTable.has_at hOwn 4 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec := SpecTable.has_at hOwn 5 rfl (by xfree)
  have hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec := SpecTable.has_at hOwn 8 rfl (by xfree)
  have hMul128 : Γ.Has "u64_mul128" u64Mul128Spec := SpecTable.has_at hOwn 10 rfl (by xfree)
  have hLog : Γ.Has "f64u_log10_u64" f64uLog10U64Spec := SpecTable.has_at hOwn 12 rfl (by xfree)
  simp only [TableImpl, Src.Float64.fns, Src.Float64.float64_fns, Spec.Float64.specs]
  exact
    ⟨ ⟨⟨rfl, rfl, rfl⟩, f64u_msb64_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_round_pack_wp Γ hMsb⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_add_slow_wp Γ hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_add_wp Γ hAddSlow⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_sub_wp Γ hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_mul_wp Γ hMsb hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_div_wp Γ hMsb hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_inv_u64_wp Γ hMsb hPack⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_from_u64_wp Γ hMsb⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_to_u64_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, u64_mul128_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64s_add_wp Γ hAdd hSub⟩
    , ⟨⟨rfl, rfl, rfl⟩, f64u_log10_u64_wp Γ hMsb hPack hMul128⟩
    , ⟨⟨rfl, rfl, rfl⟩, kissat_nlogpown_wp Γ hLog hMul hFrom⟩
    , ⟨⟨rfl, rfl, rfl⟩, kissat_get_watermark4_wp Γ⟩
    , ⟨⟨rfl, rfl, rfl⟩, kissat_set_watermark4_wp Γ⟩
    , trivial ⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Float64.fns, Spec.Float64.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Float64

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Minimize
open LeanQbe.T.Examples.Kissat.Spec.Minimize

/-- Empty dependency table (`Src.Minimize` calls zero external functions). -/
@[expose] public def deps : List SpecEntry := []

public theorem specs_sigs :
    Spec.Minimize.specs.map SpecEntry.sig = Src.Minimize.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Minimize.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Minimize.specs.all SpecEntry.noExit = true := rfl

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.Minimize` (`6` functions, `0` deps). -/
public theorem cert : SegCert deps Src.Minimize.fns Spec.Minimize.specs := by
  intro Γ _ hOwn
  have hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hSort : Γ.Has "kissat_sort_deduced_clause" kissatSortDeducedClauseSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hSL : Γ.Has "kissat_shrink_lower_literal" kissatShrinkLowerLiteralSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hSB : Γ.Has "kissat_shrink_block" kissatShrinkBlockSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  simp only [Src.Minimize.fns, Spec.Minimize.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_minimize_mark_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sort_deduced_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_minimize_literal_wp Γ hMm⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_shrink_lower_literal_wp Γ hMm hDfs⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_shrink_block_wp Γ hMm hSL⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_shrink_and_minimize_impl_wp Γ hSort hMm hSB hDfs⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Minimize.fns, Spec.Minimize.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Minimize

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Parse
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Parse

/-- Small-footprint upstream specification table covering all external callees of `Src.Parse`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Dimacs.specs ++ Spec.Float64.specs ++ Spec.Heap.specs ++
    [ ⟨"kissat_mark_added_literal", [i64, i32], [], markAddedLiteralSpec, true⟩
    , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩
    , ⟨"kissat_new_clause", [i64, i32, i32, .bool], [i64], newClauseSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], searchPropagateParseSpec, true⟩
    , ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Parse.specs.map SpecEntry.sig = Src.Parse.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Parse.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Parse.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Parse.fns Spec.Parse.specs := by
  intro Γ hDeps hOwn
  have hDm : Γ.Sat Spec.Dimacs.specs := by sat_proj hDeps
  have hF64 : Γ.Sat Spec.Float64.specs := by sat_proj hDeps
  have hHp : Γ.Sat Spec.Heap.specs := by sat_proj hDeps
  have hExt := hDeps.right
  have hInv : Γ.Has "f64u_inv_u64" Spec.Float64.f64uInvU64Spec :=
    SpecTable.has_at hF64 7 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec :=
    SpecTable.has_at hF64 4 rfl (by xfree)
  have hPush := SpecTable.has_at hHp 2 rfl (fun _ _ _ _ _ h => h)
  have hNextLit : Γ.Has "kissat_next_lit" Spec.Dimacs.kissatNextLitSpec :=
    SpecTable.has_at hDm 6 rfl (fun _ _ _ _ _ h => h)
  have hSkip : Γ.Has "kissat_skip_clause" Spec.Dimacs.kissatSkipClauseSpec :=
    SpecTable.has_at hDm 8 rfl (by xfree)
  have hWs := SpecTable.has_at hDm 2 rfl (fun _ _ _ _ _ h => h)
  have hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec :=
    SpecTable.has_at hExt 0 rfl (by xfree)
  have hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    SpecTable.has_at hExt 1 rfl (by xfree)
  have hNew : Γ.Has "kissat_new_clause" newClauseSpec :=
    SpecTable.has_at hExt 2 rfl (by xfree)
  have hProp : Γ.Has "kissat_search_propagate" searchPropagateParseSpec :=
    SpecTable.has_at hExt 3 rfl (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    SpecTable.has_at hExt 4 rfl (by xfree)
  have hAct : Γ.Has "kissat_activate_literal" activateLiteralSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hClause : Γ.Has "kissat_parse_clause" parseClauseSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hTumble : Γ.Has "kissat_tumble_finish" tumbleFinishSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hBodyImpl : Γ.Has "kissat_parse_dimacs_body_impl" parseDimacsBodyImplSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  simp only [Src.Parse.fns, Spec.Parse.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_activate_literal_wp Γ hInv hSub hPush hMark⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_parse_clause_wp Γ hNextLit hAct hAssign hNew⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_tumble_finish_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_parse_dimacs_body_impl_wp hSkip hWs hClause hTumble hProp hDefrag⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_parse_dimacs_body_wp hBodyImpl⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Parse.fns, Spec.Parse.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Parse

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Transitive
open LeanQbe.T.Examples.Kissat.Spec.Transitive

/-- Small-footprint upstream specification table covering all `8` external callees of
`Src.Transitive`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_add_ticks", [i64, i64], [], Spec.Tiers.addTicksSpec, true⟩
  , ⟨"kissat_remove_binary_watch", [i64, i32, i32], [],
      removeBinWatchCtxSpec EmpCtx, true⟩
  , ⟨"kissat_assign_unit", [i64, i32], [.bool], assignUnitCtxSpec EmpCtx, true⟩
  , ⟨"kissat_backtrack", [i64, i64], [], backtrackCtxSpec EmpCtx, true⟩
  , ⟨"kissat_prioritize_binaries", [i64], [.bool], prioritizeBinariesCapCtxSpec EmpCtx, true⟩
  , ⟨"kissat_search_propagate", [i64], [i64], searchPropagateCtxSpec EmpCtx, true⟩
  , ⟨"kissat_defrag_vectors", [i64], [], defragVectorsCtxSpec EmpCtx, true⟩
  , ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Transitive.specs.map SpecEntry.sig = Src.Transitive.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Transitive.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Transitive.specs.all SpecEntry.noExit = true := rfl

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.Transitive` (`4` functions, `8` deps). -/
public theorem cert : SegCert deps Src.Transitive.fns Spec.Transitive.specs := by
  intro Γ hDeps hOwn
  have hTicks : Γ.Has "kissat_add_ticks" Spec.Tiers.addTicksSpec :=
    SpecTable.has_at hDeps 0 rfl (by unfold Spec.Tiers.addTicksSpec; xfree)
  have hDel : Γ.Has "kissat_remove_binary_watch" (removeBinWatchCtxSpec EmpCtx) :=
    SpecTable.has_at hDeps 1 rfl (by unfold removeBinWatchCtxSpec; xfree)
  have hAu : Γ.Has "kissat_assign_unit" (assignUnitCtxSpec EmpCtx) :=
    SpecTable.has_at hDeps 2 rfl (by unfold assignUnitCtxSpec; xfree)
  have hBt : Γ.Has "kissat_backtrack" (backtrackCtxSpec EmpCtx) :=
    SpecTable.has_at hDeps 3 rfl (by unfold backtrackCtxSpec; xfree)
  have hPri : Γ.Has "kissat_prioritize_binaries" (prioritizeBinariesCapCtxSpec EmpCtx) :=
    SpecTable.has_at hDeps 4 rfl (by unfold prioritizeBinariesCapCtxSpec; xfree)
  have hProp : Γ.Has "kissat_search_propagate" (searchPropagateCtxSpec EmpCtx) :=
    SpecTable.has_at hDeps 5 rfl (by unfold searchPropagateCtxSpec; xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" (defragVectorsCtxSpec EmpCtx) :=
    SpecTable.has_at hDeps 6 rfl (by unfold defragVectorsCtxSpec; xfree)
  have hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    SpecTable.has_at hDeps 7 rfl (fun _ _ _ _ _ h => h)
  have hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hSort : Γ.Has "kissat_transitive_sort_candidates" transitiveSortCandidatesSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hLit : Γ.Has "kissat_transitive_reduce_literal" transitiveReduceLiteralSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  simp only [Src.Transitive.fns, Spec.Transitive.specs]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_transitive_reduce_literal_wp Γ hTicks hDel hAu⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_transitive_less_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_transitive_sort_candidates_wp Γ hLess⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_transitive_reduction_wp Γ hBt hPri hSort hLit hProp hDefrag hFlush⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Transitive.fns, Spec.Transitive.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
