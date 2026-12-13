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

/-!
# WP Soundness Proof for `lb_rat_exhaustive` (`LratBytes.Proofs.Prog.lb_rat_exhaustive`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.LratBytes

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
    have := c.fit_active; unfold WorkCfg.activeBytes at this; wnf_omega
  have hcap64 : c.cap < 2 ^ 64 := Nat.lt_trans hcap61 (by decide : 2 ^ 61 < 2 ^ 64)
  have hm_hdr : (word8Array c.hdr (c.hdrWords pcur cur) ⋆
      (Eq (prfBytes.At prf_ptr) ⋆ word8Array c.cb ptrs ⋆ PoolUsed ⋆ R)) m := by fperm hm
  refine wp_ws_hdr_load 2 (BitVec.ofNat 64 c.cap) (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 6 c.cb (by decide) rfl rfl hm_hdr ?_
  clear hm_hdr
  refine wp_join0 (fun m' => m' = m ∧
      ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) = false)
    (fun _ m' ⟨rfl, hf⟩ => by
      dsimp only [Blocks.get_here]; rw [wp_ret]; dsimp only [vals, Arg.val]
      exact hQ 0 (by simp only [hf, Bool.false_eq_true, ↓reduceIte])) ?_
  intro Jfail hJfail
  have hc_pos : 1 ≤ c.cap := by have := c.hnc_cap; wnf_omega
  refine wp_while_state (fun k => (BitVec.ofNat 64 k, ())) (fun k => c.cap - k)
    (fun k m' => 1 ≤ k ∧ k ≤ c.cap ∧ m' = m ∧
      ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
        ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) k)
    (fun J hJ => by
      rw [wp_jump]; dsimp only [vals, Arg.val]; exact hJ 1 m ⟨Nat.le_refl _, hc_pos, rfl, rfl⟩)
    fun J k m' ⟨hk1, hkcap, hm_eq, hexh⟩ ih => by
      subst m'; dsimp only [Blocks.get_here]
      have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkcap hcap64
      refine wp_cultl_nat_jnz rfl rfl hk64 hcap64 (fun hklt => ?_) fun hnklt => ?_
      · have hshk : BitVec.ofNat 64 k <<< (BitVec.toNat (3 : BitVec 64) % 64) =
            BitVec.ofNat 64 (8 * k) := by
          change BitVec.ofNat 64 k <<< (3 : Nat) = _
          rw [bv_shl_ofNat hk64 (by decide), Nat.shiftLeft_eq, Nat.mul_comm]
        have hld_cb := load_word8Array (a := c.cb) (xs := ptrs) (m := m) (hplen ▸ hklt)
          (R := Eq (prfBytes.At prf_ptr) ⋆ word8Array c.hdr (c.hdrWords pcur cur) ⋆ PoolUsed ⋆ R)
          (by fperm hm)
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]; rw [hshk]
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
        rw [wp_load]; refine ⟨_, hld_cb, ?_⟩
        rw [ratExhaustiveAux_step hklt] at hexh
        have hri := hrel k hklt
        cases htk : table[k]'(htlen ▸ hklt) <;> rw [htk] at hri
        · have hexh' : ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
              ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) (k + 1) := by
            rw [List.getElem?_eq_getElem (htlen ▸ hklt), htk] at hexh; exact hexh
          refine wp_cnel_jnz (fun h => absurd hri h) fun _ => ?_
          rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
          rw [wp_jump]; dsimp only [vals, Arg.val]
          rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from bv_add_ofNat k 1]
          exact ih (k + 1) m (by wnf_omega) ⟨by wnf_omega, hklt, rfl, hexh'⟩
        · rename_i alits
          rw [List.getElem?_eq_getElem (htlen ▸ hklt), htk] at hexh; dsimp only at hexh
          obtain ⟨hpt_nz, hal_val, R_k, hpu_eq⟩ := hri
          refine wp_cnel_jnz (fun _ => ?_) (fun h => absurd h hpt_nz)
          refine wp_join0 (fun m' => m' = m ∧
              ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
                ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) (k + 1))
            (fun _ m'' ⟨hm_eq'', hnext⟩ => by
              subst m''; dsimp only [Blocks.get_here]
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [wp_jump]; dsimp only [vals, Arg.val]
              rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from bv_add_ofNat k 1]
              exact ih (k + 1) m (by wnf_omega) ⟨by wnf_omega, hklt, rfl, hnext⟩) ?_
          intro Jnext hJnext
          refine wp_join0 (fun m' => m' = m ∧ clauseContainsPure neg_pivot alits = true)
            (fun _ m'' ⟨hm_eq'', hcc⟩ => by
              subst m''; dsimp only [Blocks.get_here]
              have h2k1_64 : 2 * k + 1 < 2 ^ 64 := by wnf_omega
              have hsh : BitVec.ofNat 64 k <<< (BitVec.toNat (1 : BitVec 64) % 64) + 1 =
                  BitVec.ofNat 64 (2 * k + 1) := by
                change BitVec.ofNat 64 k <<< (1 : Nat) + 1 = _
                apply BitVec.eq_of_toNat_eq; wnf_omega
              simp only [hcc, ↓reduceIte] at hexh
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]; rw [hsh]
              refine wp_while_state (fun hidx => (prf_ptr + BitVec.ofNat 64 hidx, ()))
                (fun hidx => prfBytes.length - hidx)
                (fun hidx m' => hidx ≤ prfBytes.length ∧ m' = m ∧
                  hintHasNegPure (2 * k + 1) (prfBytes.drop idx_rs) =
                    hintHasNegPure (2 * k + 1) (prfBytes.drop hidx))
                (fun J hJ => by
                  rw [wp_jump]; dsimp only [vals, Arg.val]; exact hJ idx_rs m ⟨hidx_rs, rfl, rfl⟩)
                fun J hidx m' ⟨hle, hm_e, hh⟩ ihh => by
                  subst m'; dsimp only [Blocks.get_here]
                  refine readLeb128_spec hprf_fit hle rfl rfl (by fperm hm)
                    (fun hnone => hJfail m ⟨rfl, by
                      rw [hh, hintHasNegPure_of_read_none hnone] at hexh; exact hexh⟩)
                    fun u bs' hleb hu28 hlt_leb hdrop _ => ?_
                  rw [List.length_drop] at hlt_leb
                  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu28 (by decide : 2 ^ 28 < 2 ^ 64)
                  have hu_eq_iff : BitVec.ofNat 64 u = BitVec.ofNat 64 (2 * k + 1) ↔
                      u = 2 * k + 1 :=
                    ⟨fun heq => by
                      have ht := congrArg BitVec.toNat heq
                      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu64,
                        Nat.mod_eq_of_lt h2k1_64] using ht,
                     fun h => h ▸ rfl⟩
                  refine wp_ceql_jnz
                    (fun huz => by
                      have hu0 : u = 0 := (bv_eq_zero_iff hu64).mp huz
                      subst hu0; rw [wp_jump]
                      exact hJfail m ⟨rfl, by
                        rw [hintHasNegPure_of_read_zero hleb] at hh; simpa [hh] using hexh⟩)
                    fun hnuz => ?_
                  have hu0 : u ≠ 0 := fun h => hnuz ((bv_eq_zero_iff hu64).mpr h)
                  refine wp_ceql_jnz
                    (fun hhit => by
                      obtain rfl := hu_eq_iff.mp hhit; rw [wp_jump]
                      exact hJnext m ⟨rfl, by
                        rw [hintHasNegPure_head hleb hu0] at hh; simpa [hh] using hexh⟩)
                    (fun hmiss => by
                      have hne : u ≠ 2 * k + 1 := fun heq => hmiss (hu_eq_iff.mpr heq)
                      have hh' := hh.trans (hintHasNegPure_step hleb hu0 hne)
                      rw [hdrop] at hh'; rw [wp_jump]; dsimp only [vals, Arg.val]
                      exact ihh (prfBytes.length - bs'.length) m (by wnf_omega)
                        ⟨Nat.sub_le _ _, rfl, hh'⟩)) ?_
          intro Jfind hJfind
          have hm_al : (ZeroTermInts (ptrs[k]'(hplen ▸ hklt)) alits ⋆
              (Eq (prfBytes.At prf_ptr) ⋆ word8Array c.hdr (c.hdrWords pcur cur) ⋆
                word8Array c.cb ptrs ⋆ R_k ⋆ R)) m := by rw [hpu_eq] at hm; fperm hm
          have h32 : ∀ x ∈ alits, IsInt32 x := fun x hx => (hal_val x hx).1
          have hne0 : ∀ x ∈ alits, x ≠ 0 := fun x hx => (hal_val x hx).2.1
          refine wp_while_state
            (fun i => (ptrs[k]'(hplen ▸ hklt) + BitVec.ofNat 64 (4 * i), ()))
            (fun i => alits.length - i)
            (fun i m' => i ≤ alits.length ∧ m' = m ∧
              clauseContainsPure neg_pivot alits = clauseContainsPure neg_pivot (alits.drop i))
            (fun J hJ => by
              rw [wp_jump]; dsimp only [vals, Arg.val]
              simpa only [Nat.mul_zero, BitVec.add_zero] using hJ 0 m ⟨Nat.zero_le _, rfl, rfl⟩)
            fun J i m' ⟨hi, hm_e, hcc⟩ ihl => by
              subst m'; dsimp only [Blocks.get_here]
              refine wp_zeroTerm_jnz hi h32 hne0 hm_al (fun hlt => ?_) fun heq => ?_
              · have hlit := hal_val alits[i] (List.getElem_mem hlt)
                rw [List.drop_eq_getElem_cons hlt, clauseContainsPure] at hcc
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                rw [sext32 _ hlit.1]
                refine wp_ceql_jnz
                  (fun heq_np => by
                    dsimp only [Arg.val] at heq_np; rw [wp_jump]
                    exact hJfind m ⟨rfl, by simpa [heq_np] using hcc⟩)
                  (fun hne_np => by
                    dsimp only [Arg.val] at hne_np
                    simp only [beq_eq_false_iff_ne.mpr hne_np, Bool.false_eq_true,
                      ↓reduceIte] at hcc
                    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                    rw [ptr4, wp_jump]; dsimp only [vals, Arg.val]
                    exact ihl (i + 1) m (by wnf_omega) ⟨hlt, rfl, hcc⟩)
              · subst heq; rw [List.drop_length, clauseContainsPure] at hcc; rw [wp_jump]
                exact hJnext m ⟨rfl, by simpa [hcc] using hexh⟩
      · obtain rfl : k = c.cap := by wnf_omega
        rw [ratExhaustiveAux_done] at hexh; rw [wp_ret]; dsimp only [vals, Arg.val]
        exact hQ 1 (by rw [hexh]; rfl)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
