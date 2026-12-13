/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_full_adder_carry
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.OpsCore.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_full_adder_carry` (`Proofs.OpsCore.bv_full_adder_carry`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

open scoped LeanQbe.T.C0Grind

private theorem fac_oom_exit {h : BitVec 64} {a b cin : BitVec 32}
    {hdr hdr1 : BVHdrState} {g g1 : Ref.Aig} {aig1 : List (BitVec 64)} {ht1 : List (BitVec 32)}
    {m1 : Mem 64} {R : Mem 64 → Prop} {Q : (BitVec 32 × PUnit) → Mem 64 → Prop} {k : Nat}
    (hk6 : k ≤ 6) (hfr : hdr.AigFrame hdr1) (hgg : g ≤ g1)
    (hsz : g1.nodes.size ≤ g.nodes.size + k) (hinv1 : AigInv hdr1 g1 aig1 ht1)
    (hne : hdr1.oom ≠ 0#32)
    (hok : hdr.oom = 0#32 → g.A + 1 + g.nodes.size + k ≤ hdr.aig_cap.toNat →
      g.nodes.size + k ≤ bvMaxGates → hdr1.oom = 0#32)
    (hm1 : (bvHdrMem h hdr1 ⋆ array64 hdr1.aig_ptr aig1 ⋆
      array (t := i32) hdr1.ht_ptr ht1 ⋆ R) m1)
    (hQ : ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Ref.Aig) (aig' : List (BitVec 64))
      (ht' : List (BitVec 32)) (m' : Mem 64),
      hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 6 →
      AigInv hdr' g' aig' ht' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
      (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 6 ≤ hdr.aig_cap.toNat →
        g.nodes.size + 6 ≤ bvMaxGates → hdr'.oom = 0#32) →
      (hdr'.oom = 0#32 → hdr.oom = 0#32 ∧ (ret >>> 1).toNat < hdr'.aig_len.toNat ∧
        ∀ ρ : Nat → Bool, g'.evalLit ρ (UInt32.ofBitVec ret) =
          (g.evalLit ρ (UInt32.ofBitVec a)).atLeastTwo
            (g.evalLit ρ (UInt32.ofBitVec b)) (g.evalLit ρ (UInt32.ofBitVec cin))) →
      (hdr'.oom ≠ 0#32 → ret = 0#32) →
      (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aig' ⋆
        array (t := i32) hdr'.ht_ptr ht' ⋆ R) m' → Q (ret, ⟨⟩) m') :
    Q (0#32, ⟨⟩) m1 :=
  hQ 0#32 hdr1 g1 aig1 ht1 m1 hfr hgg (by c0_grind) hinv1 (fun _ => hne)
    (fun h0 hcap hgmax => hok h0 (by c0_grind) (by c0_grind))
    (fun h0' => absurd h0' hne) (fun _ => rfl) hm1

/-- WP soundness proof for `bv_full_adder_carry` against `bvFullAdderCarrySpec`. -/
public theorem bv_full_adder_carry_wp (Γ : Env)
    (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    (hAigOr : Γ.Has "bv_aig_or" bvAigOrSpec)
    (hAigXor : Γ.Has "bv_aig_xor" bvAigXorSpec) :
    ∀ xs m Q X, bvFullAdderCarrySpec xs m Q X →
      Func.wp Γ bv_full_adder_carry_body xs m Q X := by
  rintro ⟨h, a, b, cin, ⟨⟩⟩ m Q X ⟨hdr, g, aigW, htS, R, hinv0, hbnd, hm, hQ⟩
  sym =>
    fsteps
    · tactic =>
        exact hQ 0#32 hdr g aigW htS m (Modifies.refl _ hdr) (aig_le_refl g)
          (Nat.le_add_right _ _) hinv0 (fun hne => hne) (fun h0 _ _ => absurd h0 hc)
          (fun h0 => absurd h0 hc) (fun _ => rfl) hm
    · ftactic =>
        have h0 : hdr.oom = 0#32 := hc; clear hc
        obtain ⟨ha0, hb0, hc0⟩ := hbnd h0
        refine wp_call_of_spec _ _ (hAigXor _ _ _ _ ?_)
        dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
        refine ⟨hdr, g, aigW, htS, R, hinv0, fun _ => ⟨ha0, hb0⟩, hm, ?_⟩
        intro p1 hdr1 g1 aig1 ht1 m1 hfr1 hgg1 hsz1 hinv1 _ hok1 hpost1 hm1; dsimp only
      fsteps
      · tactic => exact fac_oom_exit (k := 3) (by decide) hfr1 hgg1 hsz1 hinv1 hc hok1 hm1 hQ
      · ftactic =>
          have h01 : hdr1.oom = 0#32 := hc; clear hc
          obtain ⟨hp1_lt, hp1_ev⟩ := hpost1 h01
          have hlen1 := aigInv_aigLen_mono hinv0 hinv1 hgg1
          refine wp_call_of_spec _ _ (hMkAnd _ _ _ _ ?_)
          dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
          refine ⟨hdr1, g1, aig1, ht1, R, hinv1,
            fun _ => ⟨hp1_lt, Nat.lt_of_lt_of_le hc0 hlen1⟩, hm1, ?_⟩
          intro c2 hdr2 g2 aig2 ht2 m2 hfr2 hgg2 hsz2 hinv2 _ hok2 hpost2 hm2; dsimp only
        fsteps
        · tactic =>
            refine fac_oom_exit (k := 4) (by decide) (hfr1.trans hfr2)
              (Ref.Aig.extends_trans hgg1 hgg2) (by c0_grind) hinv2 hc
              (fun _ hcap hmaxg => ?_) hm2 hQ
            apply hok2 h01
            · rw [← hgg1.1, hfr1.aig_cap]; c0_grind
            · c0_grind
        · ftactic =>
            have h02 : hdr2.oom = 0#32 := hc; clear hc
            obtain ⟨hc2_lt, hc2_ev⟩ := hpost2 h02
            have hlen2 := aigInv_aigLen_mono hinv1 hinv2 hgg2
            refine wp_call_of_spec _ _ (hMkAnd _ _ _ _ ?_)
            dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
            refine ⟨hdr2, g2, aig2, ht2, R, hinv2,
              fun _ => ⟨Nat.lt_of_lt_of_le ha0 (Nat.le_trans hlen1 hlen2),
                Nat.lt_of_lt_of_le hb0 (Nat.le_trans hlen1 hlen2)⟩, hm2, ?_⟩
            intro c1 hdr3 g3 aig3 ht3 m3 hfr3 hgg3 hsz3 hinv3 _ hok3 hpost3 hm3; dsimp only
          fsteps
          · tactic =>
              have hgg12 := Ref.Aig.extends_trans hgg1 hgg2
              refine fac_oom_exit (k := 5) (by decide) ((hfr1.trans hfr2).trans hfr3)
                (Ref.Aig.extends_trans hgg12 hgg3) (by c0_grind) hinv3 hc
                (fun _ hcap hmaxg => ?_) hm3 hQ
              apply hok3 h02
              · rw [← hgg12.1, (hfr1.trans hfr2).aig_cap]; c0_grind
              · c0_grind
          · ftactic =>
              have h03 : hdr3.oom = 0#32 := hc; clear hc
              obtain ⟨hc1_lt, hc1_ev⟩ := hpost3 h03
              have hlen3 := aigInv_aigLen_mono hinv2 hinv3 hgg3
              refine wp_call_of_spec _ _ (hAigOr _ _ _ _ ?_)
              dsimp only [vals_cons, vals_nil, Arg.val_var, Arg.val_imm]
              refine ⟨hdr3, g3, aig3, ht3, R, hinv3,
                fun _ => ⟨Nat.lt_of_lt_of_le hc2_lt hlen3, hc1_lt⟩, hm3, ?_⟩
              intro res hdr4 g4 aig4 ht4 m4 hfr4 hgg4 hsz4 hinv4 _ hok4 hpost4 hm4; dsimp only
            fsteps
            · tactic =>
                have hgg123 := Ref.Aig.extends_trans (Ref.Aig.extends_trans hgg1 hgg2) hgg3
                refine fac_oom_exit (k := 6) (by decide)
                  (((hfr1.trans hfr2).trans hfr3).trans hfr4)
                  (Ref.Aig.extends_trans hgg123 hgg4) (by c0_grind) hinv4 hc
                  (fun _ hcap hmaxg => ?_) hm4 hQ
                apply hok4 h03
                · rw [← hgg123.1, ((hfr1.trans hfr2).trans hfr3).aig_cap]; c0_grind
                · c0_grind
            · tactic =>
                have h04 : hdr4.oom = 0#32 := hc; clear hc
                obtain ⟨hres_lt, hres_ev⟩ := hpost4 h04
                have hgg12 := Ref.Aig.extends_trans hgg1 hgg2
                have hgg13 := Ref.Aig.extends_trans hgg12 hgg3
                have hfr04 := ((hfr1.trans hfr2).trans hfr3).trans hfr4
                have hgg04 := Ref.Aig.extends_trans hgg13 hgg4
                refine hQ res hdr4 g4 aig4 ht4 m4 hfr04 hgg04 (by c0_grind) hinv4
                  (fun hne => absurd h0 hne) (fun _ _ _ => h04) ?_
                  (fun hne => absurd h04 hne) hm4
                refine fun _ => ⟨h0, hres_lt, fun ρ => ?_⟩
                have hc2_eq : g3.evalLit ρ (UInt32.ofBitVec c2) =
                    (((g.evalLit ρ (UInt32.ofBitVec a)) ^^
                      (g.evalLit ρ (UInt32.ofBitVec b))) &&
                    g.evalLit ρ (UInt32.ofBitVec cin)) := by
                  rw [evalLit_extend_of_lt hinv2 hgg3 hc2_lt ρ, hc2_ev ρ, hp1_ev ρ,
                    evalLit_extend_of_lt hinv0 hgg1 hc0 ρ]
                have hc1_eq : g3.evalLit ρ (UInt32.ofBitVec c1) =
                    ((g.evalLit ρ (UInt32.ofBitVec a)) &&
                    (g.evalLit ρ (UInt32.ofBitVec b))) := by
                  rw [hc1_ev ρ,
                    evalLit_extend_of_lt hinv0 hgg12 ha0 ρ,
                    evalLit_extend_of_lt hinv0 hgg12 hb0 ρ]
                rw [hres_ev ρ, hc2_eq, hc1_eq]
                dsimp only
                rw [bool_atLeastTwo_eq_adder]

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
