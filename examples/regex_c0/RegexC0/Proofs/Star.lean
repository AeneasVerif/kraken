module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `RegexC0.Proofs.Star`: `rx_star` satisfies `starSpec`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

private theorem idx_tag (a : Nat) (h : a < 2 ^ 40) :
    4 % 2 ^ 64 * a % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 4 * a := by
  omega


private theorem getElem_getD0 (l : List (BitVec 64)) {e i : Nat} (h : e < l.length)
    (he : e = i) : l[e] = l.getD i 0#64 := by
  subst he; simp [List.getD_eq_getElem?_getD, h]

public theorem rx_star_wp (Γ : Env) (hNode : Γ.Has "rx_node" nodeSpec) :
    ∀ xs m Q X, starSpec xs m Q X → Func.wp Γ rx_star_body xs m Q X := by
  rintro ⟨c, a, ⟨⟩⟩ mem Q X ⟨cx, ws, hts, R, hinv, ha, hm, hQ⟩
  have h0 := den_zero hinv.arena
  have h1 := den_one hinv.arena
  have hn2 := hinv.arena.two_le
  have hlen := hinv.arena.len
  have hle := hinv.arena.le_cap
  have hcap := hinv.arena.cap_lt
  have ha40 : a.toNat < 2 ^ 40 := by omega
  have hb0 : (4#64 * a * 8#64).toNat / 8 < ws.length := by bv_omega
  have hz : (1#64).toNat < nOf cx := by simp; omega
  unfold Func.wp rx_star_body
  sym =>
    fsteps
    · tactic =>
        subst hc
        exact hQ 1#64 cx ws hts mem hinv (Grows.refl _ _) hz (fun _ => by
          change (den ws 1).Equiv (RE.star (den ws 0))
          rw [h0, h1]; exact star_empty.symm) hm
    · tactic =>
        subst hc
        exact hQ 1#64 cx ws hts mem hinv (Grows.refl _ _) hz (fun _ => by
          change (den ws 1).Equiv (RE.star (den ws 1))
          rw [h1]; exact star_eps.symm) hm
    · tactic =>
        have hok := hinv.arena.nodes _ ha
        rw [getElem_getD0 ws (by omega) (idx_tag _ ha40)] at hc
        have htag : wd ws (4 * a.toNat) = 7 := by simp only [wd, hc]; rfl
        have hden := den_of_record ws _ hok
        rw [htag, nodeRE_star] at hden
        refine hQ a cx ws hts mem hinv (Grows.refl _ _) ha (fun _ => ?_) hm
        change (den ws a.toNat).Equiv (RE.star (den ws a.toNat))
        rw [hden]; exact (star_star _).symm
    · fcall hNode
      rename_i k cx' ws' hts' m' hinv' hgr hk hden hm'
      fsteps
      tactic =>
        exact hQ k cx' ws' hts' m' hinv' hgr hk (fun h => by
          rw [hden h]; exact RE.Equiv.refl _) hm'
