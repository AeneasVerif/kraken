/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_get_lsb_d
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0HeadStepGuard
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_blast_get_lsb_d` (`Proofs.OpsCore.bv_blast_get_lsb_d`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

@[local c0_load] private theorem oc0_load_lits_add {R : Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {off k : BitVec 32} {xs : List (BitVec 32)}
    (h : (array (t := i32) a xs ⋆ R) m)
    (hwrap : off.toNat + k.toNat < 2 ^ 32) (hi : off.toNat + k.toNat < xs.length) :
    loadVal m i32 (a + BitVec.setWidth 64 (off + k) * 4) =
      some (xs[off.toNat + k.toNat]'hi) :=
  ops_load_array32_u32_add_mul4 h hwrap hi

/-- WP soundness proof for `bv_blast_get_lsb_d` against `bvBlastGetLsbDSpec`. -/
public theorem bv_blast_get_lsb_d_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec) :
    ∀ xs m Q X, bvBlastGetLsbDSpec xs m Q X →
      Func.wp Γ bv_blast_get_lsb_d_body xs m Q X := by
  rintro ⟨h, a_off, aw, idx, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hm, hlen, hQ⟩
  refine wp_join_group
    (fun _ ml => ml = m ∧ ¬ (hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off aw = true))
    (fun _ ⟨⟩ ml ⟨hml, hfail⟩ => by
      subst hml
      dsimp only [Blocks.get_here]
      c0_hstraight
      let hdr' : BVHdrState := { hdr with oom := 1#32 }
      have hfr : hdr.AigFrame hdr' := Modifies.set_oom _ hdr 1#32
      exact hQ 0#32 hdr' _ hfr rfl (fun _ => by simp [hdr'])
        (fun h0 hs => False.elim (hfail ⟨h0, hs⟩))
        (fun h0 => False.elim (by simp [hdr'] at h0)) (fun _ => rfl) (ops_sep_emp3 hm))
    (fun J hJ => by
      c0_hstraight
      c0_hsplit
      · exact hJ () m ⟨rfl, fun ⟨h0, _⟩ => hc h0⟩
      · have h0 : hdr.oom = 0#32 := by bv_omega
        clear hc
        c0_hcall hSliceOk
        · refine ⟨hdr, array (t := i32) hdr.lits_ptr litsPool ⋆ R, ops_sep_assoc_r hm, ?_⟩
          dsimp only [Arg.val]
          c0_hsplit
          · obtain ⟨hs_cap, hs_ptr, hs_sum⟩ := sliceBoundsOk_sum hc
            clear hc
            c0_hstraight
            c0_hsplit
            · have hidx : idx < aw := hc
              clear hc
              have hwrap : a_off.toNat + idx.toNat < 2 ^ 32 := by
                have := hdr.lits_len.isLt; bv_omega
              have hlt_len : a_off.toNat + idx.toNat < litsPool.length := by bv_omega
              have hm_arr : (array (t := i32) hdr.lits_ptr litsPool ⋆ (bvHdrMem h hdr ⋆ R)) m :=
                ops_sep_swap12_r hm
              c0_hstraight
              have hfr : hdr.AigFrame hdr := Modifies.refl _ hdr
              have hget : litsPool[a_off.toNat + idx.toNat]'hlt_len =
                  litsPool.getD (a_off.toNat + idx.toNat) 0#32 :=
                list_getD_eq_getElem litsPool 0#32 hlt_len
              refine hQ _ hdr m hfr rfl (fun hne => absurd h0 hne) (fun _ _ => h0) ?_
                (fun hne => absurd h0 hne) hm
              intro _
              refine ⟨h0, sliceBoundsOk_of_parts hs_cap hs_ptr hs_sum, ?_⟩
              simp [hidx, hget]
            · have hge : ¬ idx < aw := hc
              clear hc
              c0_hstraight
              have hfr : hdr.AigFrame hdr := Modifies.refl _ hdr
              refine hQ 0#32 hdr m hfr rfl (fun hne => absurd h0 hne) (fun _ _ => h0) ?_
                (fun hne => absurd h0 hne) hm
              intro _
              refine ⟨h0, sliceBoundsOk_of_parts hs_cap hs_ptr hs_sum, ?_⟩
              simp [hge]
          · exact hJ () m ⟨rfl, fun ⟨_, hs⟩ => by simp [hs] at hc⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
