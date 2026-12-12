/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rat_exhaustive
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.PropState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
import Kraken.Separation
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# WP Soundness Proof for `lb_rat_exhaustive` (`LratBytes.Proofs.Prog.lb_rat_exhaustive`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.LratBytes

private theorem hintHasNegPure_of_read_none {target : Nat} {bs : List UInt8}
    (h : readLeb128Pure bs = none) : hintHasNegPure target bs = false := by
  unfold hintHasNegPure
  change (match readLeb128Pure bs with
    | none => false
    | some (0, _) => false
    | some (u, bs') => if u == target then true else hintHasNegAux bs.length target bs') = false
  rw [h]

private theorem ratExhaustiveAux_step {cap k : Nat} {negPivot : BitVec 64}
    {table : List (Option (List (BitVec 64)))} {bs : List UInt8} (hk : k < cap) :
    ratExhaustiveAux cap negPivot table bs k =
      match table[k]? with
      | some (some alits) =>
        if clauseContainsPure negPivot alits then
          if hintHasNegPure (2 * k + 1) bs then ratExhaustiveAux cap negPivot table bs (k + 1)
          else false
        else ratExhaustiveAux cap negPivot table bs (k + 1)
      | _ => ratExhaustiveAux cap negPivot table bs (k + 1) := by
  rw [ratExhaustiveAux]; simp only [hk, ↓reduceDIte]; rfl

private theorem ratExhaustiveAux_done {cap : Nat} {negPivot : BitVec 64}
    {table : List (Option (List (BitVec 64)))} {bs : List UInt8} :
    ratExhaustiveAux cap negPivot table bs cap = true := by
  rw [ratExhaustiveAux]; dsimp only
  split
  · exact absurd ‹_› (Nat.lt_irrefl cap)
  · rfl

/-- Canonical WP proof for `lb_rat_exhaustive` against `lbRatExhaustiveSpec`. -/
public theorem lb_rat_exhaustive_wp (Γ : Env) :
    ∀ args m Q X, lbRatExhaustiveSpec args m Q X → Func.wp Γ lbRatExhaustive args m Q X := by
  rintro _ m Q X ⟨c, idx_rs, neg_pivot, prf_ptr, pcur, cur, prfBytes, ptrs, table,
    PoolUsed, R, rfl, hprf_fit, hidx_rs, _hnp0, htbl, hm, hQ⟩
  unfold lbRatExhaustive Func.wp
  obtain ⟨hplen, htlen, hrel⟩ := htbl
  have hcap61 : c.cap < 2 ^ 61 := by
    have := c.fit_active; unfold WorkCfg.activeBytes at this; omega
  have hcap64 : c.cap < 2 ^ 64 := Nat.lt_trans hcap61 (by decide : 2 ^ 61 < 2 ^ 64)
  rw [word8Array_hdrWords_eq_At] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [← word8Array_hdrWords_eq_At] at hm
      dsimp only [WorkCfg.toWsState]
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
          have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkcap hcap64
          dsimp only [Blocks.get_here] at *; wp_unfold
          refine ult_branch hk64 hcap64 (fun hklt => ?_) (fun hnklt => ?_)
          · have hk_toNat : (BitVec.ofNat 64 k).toNat = k := by
              simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk64
            have hld_cb := load_word8Array (a := c.cb) (xs := ptrs) (m := m) (hplen ▸ hklt)
              (R := Eq (prfBytes.At prf_ptr) ⋆
                word8Array c.hdr (c.hdrWords pcur cur) ⋆ PoolUsed ⋆ R)
              (by framecalc using hm)
            rw [hk_toNat]; refine ⟨_, hld_cb, ?_⟩
            rw [ratExhaustiveAux_step hklt] at hexh
            have hri := hrel k hklt
            cases htk : table[k]'(htlen ▸ hklt) <;> rw [htk] at hri
            · have hexh' : ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
                  ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) (k + 1) := by
                rw [List.getElem?_eq_getElem (htlen ▸ hklt), htk] at hexh; exact hexh
              refine ⟨fun hcptr => absurd hri hcptr, fun _ => ?_⟩
              rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from bv_add_ofNat k 1]
              exact ih (k + 1) m (by omega) ⟨by omega, hklt, rfl, hexh'⟩
            · rename_i alits
              rw [List.getElem?_eq_getElem (htlen ▸ hklt), htk] at hexh; dsimp only at hexh
              obtain ⟨hpt_nz, hal_val, R_k, hpu_eq⟩ := hri
              refine ⟨fun _ => ?_, fun h => absurd h hpt_nz⟩
              refine wp_join0 (fun m' => m' = m ∧
                  ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
                    ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) (k + 1))
                (fun _ m'' ⟨hm_eq'', hnext⟩ => by
                  subst m''; wp_unfold
                  rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from bv_add_ofNat k 1]
                  exact ih (k + 1) m (by omega) ⟨by omega, hklt, rfl, hnext⟩) ?_
              intro Jnext hJnext
              refine wp_join0 (fun m' => m' = m ∧ clauseContainsPure neg_pivot alits = true)
                (fun _ m'' ⟨hm_eq'', hcc⟩ => by
                  subst m''; wp_unfold
                  have h2k1_64 : 2 * k + 1 < 2 ^ 64 :=
                    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left
                      (Nat.lt_trans hklt hcap61) (by decide)) 1) (by decide)
                  have hsh : BitVec.ofNat 64 k <<< 1 + 1 = BitVec.ofNat 64 (2 * k + 1) := by
                    apply BitVec.eq_of_toNat_eq; wnf_omega
                  rw [hsh]
                  simp only [hcc, ↓reduceIte] at hexh
                  refine wp_while_state (fun hidx => (prf_ptr + BitVec.ofNat 64 hidx, ()))
                    (fun hidx => prfBytes.length - hidx)
                    (fun hidx m' => hidx ≤ prfBytes.length ∧ m' = m ∧
                      hintHasNegPure (2 * k + 1) (prfBytes.drop idx_rs) =
                        hintHasNegPure (2 * k + 1) (prfBytes.drop hidx))
                    (fun J hJ => by wp_unfold; exact hJ idx_rs m ⟨hidx_rs, rfl, rfl⟩)
                    (fun J hidx m' ⟨hle, hm_e, hh⟩ ihh => by
                      subst m'; dsimp only [Blocks.get_here] at *
                      refine readLeb128_spec hprf_fit hle rfl rfl (by framecalc using hm)
                        (fun hnone => hJfail m ⟨rfl, by
                          rw [hh, hintHasNegPure_of_read_none hnone] at hexh; exact hexh⟩)
                        (fun u bs' hleb hu28 _ hdrop _ => by
                          wp_unfold
                          have hu64 : u < 2 ^ 64 := Nat.lt_trans hu28 (by decide : 2 ^ 28 < 2 ^ 64)
                          refine bv_eq_zero_branch hu64
                            (fun hu0 => by
                              subst hu0
                              exact hJfail m ⟨rfl, by
                                rw [hintHasNegPure_of_read_zero hleb] at hh; simpa [hh] using hexh⟩)
                            fun hu0 => ?_
                          have hu_eq_iff :
                              BitVec.ofNat 64 u = BitVec.ofNat 64 (2 * k + 1) ↔ u = 2 * k + 1 := by
                            constructor
                            · intro heq
                              have ht := congrArg BitVec.toNat heq
                              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu64,
                                Nat.mod_eq_of_lt h2k1_64] at ht
                              exact ht
                            · rintro rfl; rfl
                          refine ⟨fun heqv => ?_, fun hnev => ?_⟩
                          · obtain rfl := hu_eq_iff.mp heqv
                            exact hJnext m ⟨rfl, by
                              rw [hintHasNegPure_head hleb hu0] at hh; simpa [hh] using hexh⟩
                          · have hne : u ≠ 2 * k + 1 := fun heq => hnev (hu_eq_iff.mpr heq)
                            have hh' := hh.trans (hintHasNegPure_step hleb hu0 hne)
                            rw [hdrop] at hh'
                            exact ihh (prfBytes.length - bs'.length) m (by omega)
                              ⟨Nat.sub_le _ _, rfl, hh'⟩))) ?_
              intro Jfind hJfind
              have hm_al : (ZeroTermInts (ptrs[k]'(hplen ▸ hklt)) alits ⋆
                  (Eq (prfBytes.At prf_ptr) ⋆ word8Array c.hdr (c.hdrWords pcur cur) ⋆
                    word8Array c.cb ptrs ⋆ R_k ⋆ R)) m := by
                rw [hpu_eq] at hm; framecalc using hm
              have h32 : ∀ x ∈ alits, IsInt32 x := fun x hx => (hal_val x hx).1
              have hne0 : ∀ x ∈ alits, x ≠ 0 := fun x hx => (hal_val x hx).2.1
              refine wp_while_state
                (fun i => (ptrs[k]'(hplen ▸ hklt) + BitVec.ofNat 64 (4 * i), ()))
                (fun i => alits.length - i)
                (fun i m' => i ≤ alits.length ∧ m' = m ∧
                  clauseContainsPure neg_pivot alits =
                    clauseContainsPure neg_pivot (alits.drop i))
                (fun J hJ => by
                  wp_unfold; dsimp only [vals, Arg.val]
                  simpa only [Nat.mul_zero, BitVec.add_zero] using
                    hJ 0 m ⟨Nat.zero_le _, rfl, rfl⟩)
                (fun J i m' ⟨hi, hm_e, hcc⟩ ihl => by
                  subst m'; dsimp only [Blocks.get_here] at *; wp_unfold
                  refine zeroTerm_jnz_step hi h32 hne0 hm_al (fun hlt => ?_) (fun heq => ?_)
                  · have hlit := hal_val alits[i] (List.getElem_mem hlt)
                    rw [sext32 _ hlit.1, List.drop_eq_getElem_cons hlt] at *
                    rw [clauseContainsPure] at hcc
                    refine ⟨fun heqv => hJfind m ⟨rfl, by simpa [heqv] using hcc⟩, fun hnev => ?_⟩
                    simp only [beq_eq_false_iff_ne.mpr hnev, Bool.false_eq_true, ↓reduceIte] at hcc
                    dsimp only [vals, Arg.val]
                    simpa only [ptr4] using ihl (i + 1) m (by omega) ⟨hlt, rfl, hcc⟩
                  · subst heq; rw [List.drop_length, clauseContainsPure] at hcc
                    exact hJnext m ⟨rfl, by simpa [hcc] using hexh⟩)
          · obtain rfl : k = c.cap := by omega
            rw [ratExhaustiveAux_done] at hexh
            exact hQ 1 (by rw [hexh]; rfl))

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
