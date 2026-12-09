/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_umod
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv_umod
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `bv_blast_umod` (`Proofs.OpsDivCpop.bv_blast_umod`)

Proves `bv_blast_umod_wp` (`bvBlastUmodSpec.Le (Func.wp Γ bv_blast_umod_body)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop

/-- WP soundness proof for `bv_blast_umod` against `bvBlastUmodSpec`. -/
public theorem bv_blast_umod_wp (Γ : Env)
    (hudiv : Γ.Has "bv_blast_udiv_umod" bvBlastUdivUmodSpec) :
    bvBlastUmodSpec.Le (Func.wp Γ bv_blast_umod_body) := by
  rintro ⟨h, n_off, d_off, w, ⟨⟩⟩ m Q X hpre
  unfold Func.wp bv_blast_umod_body
  refine wp_call_of_spec _ _ (hudiv _ _ _ _ ?_)
  have hQeq : (fun (r : Tup Val [i32]) (m' : Mem 64) =>
      wp Γ Q X (.ret (.var r.fst, ())) m') = Q := by
    funext ⟨_, ⟨⟩⟩ _; rfl
  rw [hQeq]
  exact hpre

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
