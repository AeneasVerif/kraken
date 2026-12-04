module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `RegexC0.Proofs.Cat`: `rx_cat` satisfies `catSpec`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

public theorem rx_cat_wp (Γ : Env) (hNode : Γ.Has "rx_node" nodeSpec) :
    ∀ xs m Q X, catSpec xs m Q X → Func.wp Γ rx_cat_body xs m Q X := by
  rintro ⟨c, a, b, ⟨⟩⟩ mem Q X ⟨cx, ws, hts, R, hinv, ha, hb, hm, hQ⟩
  have h0 := den_zero hinv.arena
  have h1 := den_one hinv.arena
  have hn2 := hinv.arena.two_le
  unfold Func.wp rx_cat_body
  have hz : (0#64).toNat < nOf cx := by simp; omega
  sym =>
    fsteps
    · tactic =>
        subst hc
        exact hQ 0#64 cx ws hts mem hinv (Grows.refl _ _) hz (fun _ => by
          change (den ws 0).Equiv (RE.cat (den ws 0) (den ws b.toNat))
          rw [h0]; exact (cat_empty_left _).symm) hm
    · tactic =>
        subst hc
        exact hQ 0#64 cx ws hts mem hinv (Grows.refl _ _) hz (fun _ => by
          change (den ws 0).Equiv (RE.cat (den ws a.toNat) (den ws 0))
          rw [h0]; exact (cat_empty_right _).symm) hm
    · tactic =>
        subst hc
        exact hQ b cx ws hts mem hinv (Grows.refl _ _) hb (fun _ => by
          change (den ws b.toNat).Equiv (RE.cat (den ws 1) (den ws b.toNat))
          rw [h1]; exact (cat_eps_left _).symm) hm
    · tactic =>
        subst hc
        exact hQ a cx ws hts mem hinv (Grows.refl _ _) ha (fun _ => by
          change (den ws a.toNat).Equiv (RE.cat (den ws a.toNat) (den ws 1))
          rw [h1]; exact (cat_eps_right _).symm) hm
    · fcall hNode
      rename_i k cx' ws' hts' m' hinv' hgr hk hden hm'
      fsteps
      tactic =>
        exact hQ k cx' ws' hts' m' hinv' hgr hk (fun h => by
          rw [hden h]; exact RE.Equiv.refl _) hm'
