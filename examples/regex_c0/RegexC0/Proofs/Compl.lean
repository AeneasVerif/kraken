module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `RegexC0.Proofs.Compl`: `rx_compl` satisfies `complSpec`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

private theorem idx_tag (a : Nat) (h : a < 2 ^ 40) :
    4 % 2 ^ 64 * a % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 4 * a := by
  omega

private theorem idxB_one (a : BitVec 64) (h : a.toNat < 2 ^ 40) :
    ((4#64 * a + 1#64) * 8#64).toNat / 8 = 4 * a.toNat + 1 := by
  bv_omega

private theorem getElem_getD0 (l : List (BitVec 64)) {e i : Nat} (h : e < l.length)
    (he : e = i) : l[e] = l.getD i 0#64 := by
  subst he; simp [List.getD_eq_getElem?_getD, h]

public theorem rx_compl_wp (Γ : Env) (hNode : Γ.Has "rx_node" nodeSpec) :
    ∀ xs m Q X, complSpec xs m Q X → Func.wp Γ rx_compl_body xs m Q X := by
  rintro ⟨c, a, ⟨⟩⟩ mem Q X ⟨cx, ws, hts, R, hinv, ha, hm, hQ⟩
  have hlen := hinv.arena.len
  have hle := hinv.arena.le_cap
  have hcap := hinv.arena.cap_lt
  have ha40 : a.toNat < 2 ^ 40 := by omega
  have hb0 : (4#64 * a * 8#64).toNat / 8 < ws.length := by bv_omega
  have hb1 : ((4#64 * a + 1#64) * 8#64).toNat / 8 < ws.length := by bv_omega
  unfold Func.wp rx_compl_body
  sym =>
    fsteps
    · tactic =>
        have hok := hinv.arena.nodes _ ha
        rw [getElem_getD0 ws (by omega) (idx_tag _ ha40)] at hc
        have htag : wd ws (4 * a.toNat) = 6 := by simp only [wd, hc]; rfl
        have hch := hok.un (Or.inl htag)
        have hden := den_of_record ws _ hok
        rw [htag, nodeRE_compl] at hden
        rw [getElem_getD0 ws hb1 (idxB_one _ ha40)]
        refine hQ _ cx ws hts mem hinv (Grows.refl _ _) (by simp only [wd] at hch; omega)
          (fun _ => ?_) hm
        change (den ws (wd ws (4 * a.toNat + 1))).Equiv (RE.compl (den ws a.toNat))
        rw [hden]; exact (compl_compl _).symm
    · fcall hNode
      rename_i k cx' ws' hts' m' hinv' hgr hk hden hm'
      fsteps
      tactic =>
        exact hQ k cx' ws' hts' m' hinv' hgr hk (fun h => by
          rw [hden h]; exact RE.Equiv.refl _) hm'
