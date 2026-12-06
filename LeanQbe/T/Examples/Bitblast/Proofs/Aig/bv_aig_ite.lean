/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Aig.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_aig_ite` (`Proofs.Aig.bv_aig_ite`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig
open LeanQbe.T.Examples.Bitblast.Ref

private theorem aigBin_eval_ite (c t f : Bool) :
    (!(!(c && t) && !(!c && f))) = cond c t f := by
  cases c <;> cases t <;> cases f <;> rfl

/-- WP soundness proof for `bv_aig_ite` against `bvAigIteSpec`. -/
public theorem bv_aig_ite_wp (Γ : Env)
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec) :
    ∀ xs m Q X, bvAigIteSpec xs m Q X → Func.wp Γ bv_aig_ite_body xs m Q X := by
  rintro ⟨h, c, t, f, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  rw [Func.wp]
  delta bv_aig_ite_body
  sym =>
    fsteps
    · ftactic =>
        have hc1 : c = 1#32 := by bv_omega
        subst hc1
        exact hQ t hdr g aw ht m (Modifies.refl _ hdr) (Aig.extends_rfl g) (by omega)
          hinv (fun h => h) (fun h0 _ _ => h0)
          (fun h0 => ⟨(hbd h0).2.1, fun ρ => by simp⟩) hm
    · ftactic =>
        have hc0 : c = 0#32 := by bv_omega
        subst hc0
        exact hQ f hdr g aw ht m (Modifies.refl _ hdr) (Aig.extends_rfl g) (by omega)
          hinv (fun h => h) (fun h0 _ _ => h0)
          (fun h0 => ⟨(hbd h0).2.2, fun ρ => by simp⟩) hm
    · ftactic =>
        have htf : t = f := by bv_omega
        subst htf
        refine hQ t hdr g aw ht m (Modifies.refl _ hdr) (Aig.extends_rfl g) (by omega)
          hinv (fun h => h) (fun h0 _ _ => h0) (fun h0 => ⟨(hbd h0).2.1, fun ρ => ?_⟩) hm
        cases g.evalLit ρ (UInt32.ofBitVec c) <;> rfl
    · ftactic =>
        refine bv_mk_and_step hMkAnd c t hinv (fun h0 => ⟨(hbd h0).1, (hbd h0).2.1⟩) hm
          (fun r1 hdr1 g1 aw1 ht1 m1 hfr1 hext1 hsz1 hinv1 hoom1_1 hoom0_1 heval1 hm1 => ?_)
        sym =>
          fsteps
          ftactic =>
            refine bv_mk_and_step hMkAnd (c ^^^ 1#32) f hinv1 (fun h1 => by
              have h0 : hdr.oom = 0#32 := Classical.byContradiction fun hne => hoom1_1 hne h1
              have ⟨hc_bd, _, hf_bd⟩ := hbd h0
              have hle : hdr.aig_len.toNat ≤ hdr1.aig_len.toNat := by
                rw [hinv.aig_len_eq, hinv1.aig_len_eq]; have := hext1.1; have := hext1.2.1; omega
              rw [bv32_xor1_shr1_toNat]
              exact ⟨Nat.lt_of_lt_of_le hc_bd hle, Nat.lt_of_lt_of_le hf_bd hle⟩) hm1
              (fun r2 hdr2 g2 aw2 ht2 m2 hfr2 hext2 hsz2 hinv2 hoom1_2 hoom0_2 heval2 hm2 => ?_)
            sym =>
              fsteps
              ftactic =>
                refine bv_mk_and_step hMkAnd (r1 ^^^ 1#32) (r2 ^^^ 1#32) hinv2 (fun h2 => by
                  have h1 : hdr1.oom = 0#32 := Classical.byContradiction fun hne => hoom1_2 hne h2
                  have hle : hdr1.aig_len.toNat ≤ hdr2.aig_len.toNat := by
                    rw [hinv1.aig_len_eq, hinv2.aig_len_eq]
                    have := hext2.1; have := hext2.2.1; omega
                  rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
                  exact ⟨Nat.lt_of_lt_of_le (heval1 h1).1 hle, (heval2 h2).1⟩) hm2
                  (fun r3 hdr3 g3 aw3 ht3 m3 hfr3 hext3 hsz3 hinv3 hoom1_3 hoom0_3 heval3 hm3 =>
                    ?_)
                sym =>
                  fsteps
                  ftactic =>
                    refine hQ (r3 ^^^ 1#32) hdr3 g3 aw3 ht3 m3 ((hfr1.trans hfr2).trans hfr3)
                      (Aig.extends_trans (Aig.extends_trans hext1 hext2) hext3)
                      (by omega) hinv3 (fun hne => hoom1_3 (hoom1_2 (hoom1_1 hne))) ?_
                      (fun h3 => ?_) hm3
                    · intro h0 hcap hmax
                      have h1 := hoom0_1 h0 (by omega) (by omega)
                      have h2 := hoom0_2 h1 (by rw [hfr1.aig_cap, ← hext1.1]; omega) (by omega)
                      exact hoom0_3 h2
                        (by rw [hfr2.aig_cap, hfr1.aig_cap, ← hext2.1, ← hext1.1]; omega) (by omega)
                    · have h2 : hdr2.oom = 0#32 :=
                        Classical.byContradiction fun hne => hoom1_3 hne h3
                      have h1 : hdr1.oom = 0#32 :=
                        Classical.byContradiction fun hne => hoom1_2 hne h2
                      have h0 : hdr.oom = 0#32 :=
                        Classical.byContradiction fun hne => hoom1_1 hne h1
                      have ⟨hc_bd, _, hf_bd⟩ := hbd h0
                      have hc' : ((UInt32.ofBitVec c) >>> 1).toNat < g.A + 1 + g.nodes.size := by
                        rw [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]; exact hc_bd
                      have hf' : ((UInt32.ofBitVec f) >>> 1).toNat < g.A + 1 + g.nodes.size := by
                        rw [u32_ofBv_shr1_toNat, ← hinv.aig_len_eq]; exact hf_bd
                      have hr1' :
                          ((UInt32.ofBitVec r1) >>> 1).toNat < g1.A + 1 + g1.nodes.size := by
                        rw [u32_ofBv_shr1_toNat, ← hinv1.aig_len_eq]; exact (heval1 h1).1
                      rw [bv32_xor1_shr1_toNat]
                      refine ⟨(heval3 h3).1, fun ρ => ?_⟩
                      rw [evalLit_ofBv_xor1, (heval3 h3).2 ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1,
                        Aig.evalLit_extend_node hext2 hr1', (heval1 h1).2 ρ, (heval2 h2).2 ρ,
                        evalLit_ofBv_xor1, Aig.evalLit_extend_node hext1 hc',
                        Aig.evalLit_extend_node hext1 hf', aigBin_eval_ite]

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
