/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rat_exhaustive
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.C0Rules
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.PropState
import Kraken.SeparationTactics
import Kraken.Separation
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc

/-!
# WP Soundness Proof for `lb_rat_exhaustive` (`LratBytes.Proofs.Prog.lb_rat_exhaustive`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.ProofKit
open LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes

private theorem loadl_from_hdr {c : WorkCfg} {prf_ptr pcur cur : BitVec 64}
    {prfBytes : List UInt8} {ptrs : List (BitVec 64)} {PoolUsed R : Mem 64 → Prop}
    {m : Mem 64} (i : Nat) (hi : i < 10)
    (hm : (Eq (prfBytes.At prf_ptr) ⋆ word8Array c.hdr (c.hdrWords pcur cur) ⋆
      word8Array c.cb ptrs ⋆ PoolUsed ⋆ R) m) :
    loadVal m i64 (c.hdr + BitVec.ofNat 64 (8 * i)) =
      some ((c.hdrWords pcur cur)[i]'(by simpa [WorkCfg.hdrWords] using hi)) :=
  loadl_hdr i hi (by framecalc using hm) rfl

/-- Canonical WP proof for `lb_rat_exhaustive` against `lbRatExhaustiveSpec`. -/
public theorem lb_rat_exhaustive_wp (Γ : Env) :
    ∀ args m Q X, lbRatExhaustiveSpec args m Q X → Func.wp Γ lbRatExhaustive args m Q X := by
  rintro _ m Q X ⟨c, idx_rs, neg_pivot, prf_ptr, pcur, cur, prfBytes, ptrs, table,
    PoolUsed, R, rfl, hprf_fit, hidx_rs, _hnp0, htbl, hm, hQ⟩
  unfold lbRatExhaustive Func.wp
  obtain ⟨hplen, htlen, hrel⟩ := htbl
  have hcap64 : c.cap < 2 ^ 61 := by
    have := c.fit_active; unfold WorkCfg.activeBytes at this; omega
  have hc16 : loadVal m i64 (c.hdr + 16) = some (BitVec.ofNat 64 c.cap) := by
    simpa [WorkCfg.hdrWords] using loadl_from_hdr (c := c) 2 (by decide) hm
  have hc48 : loadVal m i64 (c.hdr + 48) = some c.cb := by
    simpa [WorkCfg.hdrWords] using loadl_from_hdr (c := c) 6 (by decide) hm
  wp_unfold; refine ⟨_, hc16, _, hc48, ?_⟩
  refine wp_join0 (fun m' => m' = m ∧
      ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) = false)
    (fun _ m' ⟨rfl, hf⟩ => by
      wp_unfold; exact hQ 0 (by simp only [hf, Bool.false_eq_true, ↓reduceIte])) ?_
  intro Jfail hJfail
  have hc_pos : 1 ≤ c.cap := by have := c.hnc_cap; omega
  refine wp_while_state (fun k => (BitVec.ofNat 64 k, ())) (fun k => c.cap - k)
    (fun k m' => 1 ≤ k ∧ k ≤ c.cap ∧ m' = m ∧
      ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
        ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) k)
    (fun J hJ => by wp_unfold; exact hJ 1 m ⟨Nat.le_refl _, hc_pos, rfl, rfl⟩)
    (fun J k m' ⟨hk1, hkcap, hm_eq, hexh⟩ ih => by
      subst m'
      dsimp only [Blocks.get_here] at *; wp_unfold
      have hult_iff :
          BitVec.ult (BitVec.ofNat 64 k) (BitVec.ofNat 64 c.cap) = true ↔ k < c.cap := by
        simp only [BitVec.ult, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
      refine ⟨fun hlt_bv => ?_, fun hnlt_bv => ?_⟩
      · have hklt : k < c.cap := hult_iff.mp hlt_bv
        have hk_toNat : (BitVec.ofNat 64 k).toNat = k := by
          simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hld_cb := load_word8Array (a := c.cb) (xs := ptrs) (m := m) (hplen ▸ hklt)
          (R := Eq (prfBytes.At prf_ptr) ⋆ word8Array c.hdr (c.hdrWords pcur cur) ⋆ PoolUsed ⋆ R)
          (by framecalc using hm)
        rw [hk_toNat]; refine ⟨_, hld_cb, ?_⟩
        rw [ratExhaustiveAux] at hexh; simp only [hklt, ↓reduceDIte] at hexh
        have hri := hrel k hklt
        cases htk : table[k]'(htlen ▸ hklt) <;> rw [htk] at hri
        · have hexh' : ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
              ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) (k + 1) := by
            have hget : table[k]? = some none := by
              rw [List.getElem?_eq_getElem (htlen ▸ hklt), htk]
            rw [hget] at hexh; exact hexh
          refine ⟨fun hcptr => absurd hri hcptr, fun _ => ?_⟩
          rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from
            BitVec.eq_of_toNat_eq (by simp)]
          exact ih (k + 1) m (by omega) ⟨by omega, hklt, rfl, hexh'⟩
        · rename_i alits
          have hget : table[k]? = some (some alits) := by
            rw [List.getElem?_eq_getElem (htlen ▸ hklt), htk]
          rw [hget] at hexh; dsimp only at hexh
          obtain ⟨hpt_nz, hal_val, R_k, hpu_eq⟩ := hri
          refine ⟨fun _ => ?_, fun h => absurd h hpt_nz⟩
          refine wp_join0 (fun m' => m' = m ∧
              ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
                ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) (k + 1))
            (fun _ m'' ⟨hm_eq'', hnext⟩ => by
              subst m''
              wp_unfold
              rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from
                BitVec.eq_of_toNat_eq (by simp)]
              exact ih (k + 1) m (by omega) ⟨by omega, hklt, rfl, hnext⟩) ?_
          intro Jnext hJnext
          refine wp_join0 (fun m' => m' = m ∧ clauseContainsPure neg_pivot alits = true)
            (fun _ m'' ⟨hm_eq'', hcc⟩ => by
              subst m''
              wp_unfold
              have hsh : BitVec.ofNat 64 k <<< 1 + 1 = BitVec.ofNat 64 (2 * k + 1) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                  Nat.shiftLeft_eq]
                simp only [Nat.reducePow]
                rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                  show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
                rw [Nat.mod_eq_of_lt (by omega : k * 2 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : k * 2 + 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 ^ 64)]
                omega
              rw [hsh]
              simp only [hcc, ↓reduceIte] at hexh
              refine wp_while_state (fun hidx => (prf_ptr + BitVec.ofNat 64 hidx, ()))
                (fun hidx => prfBytes.length - hidx)
                (fun hidx m' => hidx ≤ prfBytes.length ∧ m' = m ∧
                  hintHasNegPure (2 * k + 1) (prfBytes.drop idx_rs) =
                    hintHasNegPure (2 * k + 1) (prfBytes.drop hidx))
                (fun J hJ => by wp_unfold; exact hJ idx_rs m ⟨hidx_rs, rfl, rfl⟩)
                (fun J hidx m' ⟨hle, hm_e, hh⟩ ihh => by
                  subst m'
                  dsimp only [Blocks.get_here] at *
                  refine readLeb128_spec hprf_fit hle rfl rfl (by framecalc using hm)
                    (fun hnone => hJfail m ⟨rfl, by
                      have hhf : hintHasNegPure (2 * k + 1) (prfBytes.drop idx_rs) = false :=
                        hh.trans (by simp [hintHasNegPure, hintHasNegAux.eq_2, hnone])
                      rw [hhf] at hexh; exact hexh⟩)
                    (fun u bs' hleb hu28 _ hdrop hgt => by
                      wp_unfold
                      rcases Nat.eq_zero_or_pos u with rfl | hu0
                      · refine ⟨fun _ => hJfail m ⟨rfl, by
                            rw [hintHasNegPure_of_read_zero hleb] at hh; simpa [hh] using hexh⟩,
                          fun h => absurd rfl h⟩
                      · have hu_ne0 : BitVec.ofNat 64 u ≠ 0 := by
                          intro heq
                          have := congrArg BitVec.toNat heq
                          simp only [BitVec.toNat_ofNat] at this
                          rw [Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
                            show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at this; omega
                        refine ⟨fun h => absurd h hu_ne0, fun _ => ?_⟩
                        have hu_eq_iff :
                            BitVec.ofNat 64 u = BitVec.ofNat 64 (2 * k + 1) ↔ u = 2 * k + 1 := by
                          constructor
                          · intro heq
                            have := congrArg BitVec.toNat heq
                            simp only [BitVec.toNat_ofNat] at this
                            rw [Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
                              Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 ^ 64)] at this
                            exact this
                          · intro heq; subst heq; rfl
                        refine ⟨fun heqv => ?_, fun hnev => ?_⟩
                        · obtain rfl := hu_eq_iff.mp heqv
                          exact hJnext m ⟨rfl, by
                            rw [hintHasNegPure_head hleb (by omega)] at hh
                            simpa [hh] using hexh⟩
                        · have hne : u ≠ 2 * k + 1 := fun heq => hnev (hu_eq_iff.mpr heq)
                          have hh' := hh.trans (hintHasNegPure_step hleb (by omega) hne)
                          rw [hdrop] at hh'
                          exact ihh (prfBytes.length - bs'.length) m (by omega)
                            ⟨by omega, rfl, hh'⟩))) ?_
          intro Jfind hJfind
          have hm_al : (ZeroTermInts (ptrs[k]'(hplen ▸ hklt)) alits ⋆
              (Eq (prfBytes.At prf_ptr) ⋆ word8Array c.hdr (c.hdrWords pcur cur) ⋆
                word8Array c.cb ptrs ⋆ R_k ⋆ R)) m := by
            rw [hpu_eq] at hm; framecalc using hm
          have h32 : ∀ x ∈ alits, IsInt32 x := fun x hx => (hal_val x hx).1
          have hne0 : ∀ x ∈ alits, x ≠ 0 := fun x hx => (hal_val x hx).2.1
          refine wp_while_state (fun i => (ptrs[k]'(hplen ▸ hklt) + BitVec.ofNat 64 (4 * i), ()))
            (fun i => alits.length - i)
            (fun i m' => i ≤ alits.length ∧ m' = m ∧
              clauseContainsPure neg_pivot alits =
                clauseContainsPure neg_pivot (alits.drop i))
            (fun J hJ => by
              wp_unfold; simpa only [Nat.mul_zero, BitVec.add_zero] using
                hJ 0 m ⟨Nat.zero_le _, rfl, rfl⟩)
            (fun J i m' ⟨hi, hm_e, hcc⟩ ihl => by
              subst m'
              dsimp only [Blocks.get_here] at *; wp_unfold
              refine zeroTerm_jnz_step hi h32 hne0 hm_al (fun hlt => ?_) (fun heq => ?_)
              · have hlit := hal_val alits[i] (List.getElem_mem hlt)
                rw [sext32 _ hlit.1, List.drop_eq_getElem_cons hlt] at *
                rw [clauseContainsPure] at hcc
                refine ⟨fun heqv => hJfind m ⟨rfl, by simpa [heqv] using hcc⟩, fun hnev => ?_⟩
                simp only [beq_eq_false_iff_ne.mpr hnev, Bool.false_eq_true, ↓reduceIte] at hcc
                simpa only [ptr4] using ihl (i + 1) m (by omega) ⟨hlt, rfl, hcc⟩
              · subst heq; rw [List.drop_length, clauseContainsPure] at hcc
                exact hJnext m ⟨rfl, by simpa [hcc] using hexh⟩)
      · have hk_eq_cap : k = c.cap := by
          have : ¬ k < c.cap := fun hc => by rw [hult_iff.mpr hc] at hnlt_bv; cases hnlt_bv
          omega
        subst hk_eq_cap
        have hklt_false : ¬ c.cap < c.cap := Nat.lt_irrefl c.cap
        rw [ratExhaustiveAux] at hexh; dsimp only at hexh
        split at hexh
        · exact absurd ‹_› hklt_false
        · exact hQ 1 (by rw [hexh]; rfl))

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
