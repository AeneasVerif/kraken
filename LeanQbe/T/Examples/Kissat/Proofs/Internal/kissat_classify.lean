/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `kissat_classify` (`Proofs.Internal.kissat_classify`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal

private def ClassifyGetCall (Γ : Env)
    (Pre : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop)
    (Mid : BitVec 64 → FullHdr → FullHdr → BitVec 64 →
      List (BitVec 64) → List (BitVec 64) → (Mem 64 → Prop) → (Mem 64 → Prop) → Prop) : Prop :=
  ∀ hp hd ext R m Q' X,
    Pre hp hd ext R → (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m →
    (∀ w0 hd1 ext1 R1 m1, Mid hp hd hd1 w0 ext ext1 R R1 →
      (Eq (hd1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ R1) m1 → Q' (w0, ()) m1) →
    Γ "kissat_get_watermark4" [i64] [i64] (hp, ()) m Q' X

private def ClassifySetCall (Γ : Env)
    (Mid : BitVec 64 → FullHdr → FullHdr → BitVec 64 →
      List (BitVec 64) → List (BitVec 64) → (Mem 64 → Prop) → (Mem 64 → Prop) → Prop)
    (Done : BitVec 64 → FullHdr → FullHdr →
      List (BitVec 64) → List (BitVec 64) → (Mem 64 → Prop) → (Mem 64 → Prop) → Prop) : Prop :=
  ∀ hp hd0 hd1 w0 ext0 ext1 R0 R1 val m1 Q' X,
    Mid hp hd0 hd1 w0 ext0 ext1 R0 R1 →
    val = (if (100000#64).ult (hd0.num_binary + hd0.num_irred) &&
        ((hd0.num_binary + hd0.num_irred) * 990#64).ule (hd0.num_binary * 1000#64)
      then w0 ||| 2#64 else w0 &&& ~~~2#64) →
    (Eq (hd1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆ R1) m1 →
    (∀ hd2 ext2 R2 m2, Done hp hd0 hd2 ext0 ext2 R0 R2 →
      (Eq (hd2.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆ R2) m2 → Q' () m2) →
    Γ "kissat_set_watermark4" [i64, i64] [] (hp, val, ()) m1 Q' X

/-- Generic WP soundness proof for `kissat_classify` parameterized over `get/set_watermark4`. -/
private theorem kissat_classify_wp_gen (Γ : Env)
    {Pre : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop}
    {Mid : BitVec 64 → FullHdr → FullHdr → BitVec 64 →
      List (BitVec 64) → List (BitVec 64) → (Mem 64 → Prop) → (Mem 64 → Prop) → Prop}
    {Done : BitVec 64 → FullHdr → FullHdr →
      List (BitVec 64) → List (BitVec 64) → (Mem 64 → Prop) → (Mem 64 → Prop) → Prop}
    (hGet : ClassifyGetCall Γ Pre Mid)
    (hSet : ClassifySetCall Γ Mid Done)
    {hp : BitVec 64} {hd : FullHdr} {ext : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hPre : Pre hp hd ext R)
    (hm : (Eq (hd.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ R) m)
    (hDone : ∀ hd2 ext2 R2 m2, Done hp hd hd2 ext ext2 R R2 →
      (Eq (hd2.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆ R2) m2 → Q () m2) :
    Func.wp Γ kissat_classify_body (hp, ()) m Q X := by
  unfold Func.wp kissat_classify_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let bigbig : Bool :=
        (100000#64).ult (hd.num_binary + hd.num_irred) &&
          ((hd.num_binary + hd.num_irred) * 990#64).ule (hd.num_binary * 1000#64)
      refine wp_join_group (ts := [.bool]) (fun (b, ()) mb => b = bigbig ∧ mb = m) ?_ ?_
      · rintro _ ⟨b, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨_, X, hGet hp hd ext R m1 _ X hPre hm fun w0 hd1 ext1 R1 m1 hmid hm1 => ?_,
              fun _ _ h => h, fun _ _ _ _ h => h⟩
            clear hm
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64]) (fun (w, ()) mw =>
                  w = (if bigbig then w0 ||| 2#64 else w0 &&& ~~~2#64) ∧
                  mw = m1) ?_ ?_
                · rintro _ ⟨w, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨_, X, hSet hp hd hd1 w0 ext ext1 R R1 _ m2 _ X hmid rfl hm1
                        fun hd2 ext2 R2 m2 hdone hm2 => hDone hd2 ext2 R2 m2 hdone hm2,
                        fun _ _ h => h, fun _ _ _ _ h => h⟩
                · intro J1 hJ1
                  sym =>
                    fsteps
                    · ftactic =>
                        have hb : bigbig = true := by assumption
                        exact ⟨by simp [hb], rfl⟩
                    · ftactic =>
                        have hb : bigbig = false := by assumption
                        exact ⟨by simp [hb], rfl⟩
      · intro J hJ
        have hnb : loadVal m i64 (hp + 504#64) = some hd.num_binary := by
          have hm' : (bytes hp hd.toBytes ⋆ array64 (hp - 2304#64) ext ⋆ R) m := hm
          rw [FC.bytes_slice hp hd.toBytes 504 8 (by rw [FullHdr.toBytes_length]; decide)
            (by rw [FullHdr.toBytes_length]; decide), FullHdr.slice_num_binary] at hm'
          exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 64)
            (by rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l,
              Std.ExtHashMap.sep_comm_l, Std.ExtHashMap.sep_assoc] at hm'; exact hm')
            (by decide)
        fsteps_straight
        refine ⟨fun h1 => ?_, fun h1 => hJ _ _ ⟨by
          have h1' : (100000#64).ult (hd.num_binary + hd.num_irred) = false := h1
          dsimp only [bigbig]; rw [h1']; rfl, rfl⟩⟩
        have h1' : (100000#64).ult (hd.num_binary + hd.num_irred) = true := h1
        fsteps_straight; refine ⟨hd.num_binary, hnb, ?_⟩; fsteps_straight
        exact ⟨fun h2 => hJ _ _ ⟨by
            have h2' : ((hd.num_binary + hd.num_irred) * 990#64).ule
                (hd.num_binary * 1000#64) = true := h2
            dsimp only [bigbig]; rw [h1', h2']; rfl, rfl⟩,
          fun h2 => hJ _ _ ⟨by
            have h2' : ((hd.num_binary + hd.num_irred) * 990#64).ule
                (hd.num_binary * 1000#64) = false := h2
            dsimp only [bigbig]; rw [h1', h2']; rfl, rfl⟩⟩

/-- WP soundness proof for `kissat_classify`. -/
public theorem kissat_classify_wp (Γ : Env)
    (hGet : Γ.Has "kissat_get_watermark4" getWatermark4Spec)
    (hSet : Γ.Has "kissat_set_watermark4" setWatermark4Spec) :
    ∀ a m Q X, kissatClassifySpec a m Q X → Func.wp Γ kissat_classify_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨hd, ext, R, hgeom, hm, hQ⟩
  refine kissat_classify_wp_gen Γ (Pre := fun p' _ e _ => M6Geom p' e)
    (Mid := fun p' h0 h1 w0 e0 e1 R0 R1 =>
      h1 = h0 ∧ e1 = e0 ∧ R1 = R0 ∧ M6Geom p' e0 ∧ w0 = wm4Read e0)
    (Done := fun _ h0 h2 e0 e2 R0 R2 =>
      let bb := (100000#64).ult (h0.num_binary + h0.num_irred) &&
        ((h0.num_binary + h0.num_irred) * 990#64).ule (h0.num_binary * 1000#64)
      h2 = h0 ∧ R2 = R0 ∧
        e2 = wm4Write e0 (if bb then wm4Read e0 ||| 2#64 else wm4Read e0 &&& ~~~2#64))
    (by rintro p' hd' ext' R' m' Q' X' hgeom' hm' hk
        exact hGet (p', ()) m' Q' X' ⟨ext', Eq (hd'.At p') ⋆ R', hgeom', fperm% hm',
          fun r hr hm1 => hk r hd' ext' R' _ ⟨rfl, rfl, rfl, hgeom', hr⟩
            (fperm% hm1)⟩)
    (by rintro p' hd0 hd1 w0 ext0 ext1 R0 R1 val m1 Q' X' ⟨hhd, hext, hR, hgeom1, hw0⟩ hval hm1 hk
        subst hhd; subst hext; subst hR
        exact hSet (p', val, ()) m1 Q' X'
          ⟨ext1, Eq (hd1.At p') ⋆ R1, hgeom1, fperm% hm1, fun ext' m' hext' hm' =>
            hk hd1 ext' R1 m' ⟨rfl, rfl, hext'.trans (by rw [hval, hw0])⟩
              (fperm% hm')⟩)
    hgeom hm (fun _ ext' _ m' ⟨rfl, rfl, hext'⟩ hm' => hQ ext' m' hext' hm')

end LeanQbe.T.Examples.Kissat.Proofs.Internal
