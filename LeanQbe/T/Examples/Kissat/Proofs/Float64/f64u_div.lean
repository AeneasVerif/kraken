/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_msb64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_round_pack
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Float64.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `f64u_div` (`Proofs.Float64.f64u_div`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Float64

local macro "f64_step" : grind =>
  `(grind| (
    fsteps_nogrp
    all_goals try fcall
    all_goals try ftactic =>
      refine wp_pure_group (fun _ _ => ?_) (fun _ _ => ?_) <;> try rw [Blocks.get_here]))

local macro "f64_step4" : grind =>
  `(grind| (f64_step; all_goals try f64_step; all_goals try f64_step; all_goals try f64_step))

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

public theorem f64u_div_wp (Γ : Env)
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
                    sym =>
                      f64_step4
                      all_goals try f64_step4
                  · sym =>
                      f64_step4
                      all_goals try f64_step4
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
      · sym =>
          f64_step4
          all_goals try f64_step4

end LeanQbe.T.Examples.Kissat.Proofs.Float64
