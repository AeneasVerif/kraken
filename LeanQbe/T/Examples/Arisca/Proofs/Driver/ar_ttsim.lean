/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver
public import LeanQbe.T.Examples.Arisca.Src.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver0Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_ttsim` (`Arisca.Proofs.Driver.ar_ttsim`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Src.Driver

/-! ## 1. Truth-Table Bitmask & Framing Helpers -/

private theorem litVal_cond_mask (g : Aig) (ρ : Nat → Bool) (lit : BitVec 32)
    (v all : BitVec 64) {t : Nat} (ht : t < 64) (hall : all.toNat.testBit t = true)
    (hv : v.toNat.testBit t = g.nodeVal ρ (lit >>> 1).toNat) :
    (if lit &&& 1 ≠ 0#32 then ~~~v &&& all else v).toNat.testBit t =
      g.litVal ρ lit.toNat := by
  rw [Aig.litVal, ← bv32_ushr1 lit, ← hv]
  by_cases h : lit &&& 1 ≠ 0#32
  · rw [ite_eq_left h, (bv32_and1_ne lit).mp h, bv64_not_and_testBit v all ht hall]; simp
  · have h0 : lit.toNat % 2 ≠ 1 := fun h1 => h ((bv32_and1_ne lit).mpr h1)
    rw [ite_eq_right h, show (lit.toNat % 2 == 1) = false from by simp [h0]]; simp

private def NodeMaskOk (g : Aig) (nleaf : Nat) (lnode : List (BitVec 32))
    (lmask : List (BitVec 64)) (all : BitVec 64) (nd : Nat) (v : BitVec 64) : Prop :=
  ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
    (∀ j < nleaf, (lmask.getD j 0#64).toNat.testBit t = g.nodeVal ρ (lnode.getD j 0#32).toNat) →
    v.toNat.testBit t = g.nodeVal ρ nd

private theorem nodeMaskOk_zero {g : Aig} {nleaf : Nat} {lnode : List (BitVec 32)}
    {lmask : List (BitVec 64)} {all : BitVec 64} :
    NodeMaskOk g nleaf lnode lmask all 0 0#64 := fun _ ρ _ _ _ => by rw [g.nodeVal_zero ρ]; simp

private theorem nodeMaskOk_lnode {g : Aig} {nleaf j : Nat} {lnode : List (BitVec 32)}
    {lmask : List (BitVec 64)} {all : BitVec 64} (hj : j < nleaf) :
    NodeMaskOk g nleaf lnode lmask all (lnode.getD j 0#32).toNat (lmask.getD j 0#64) :=
  fun _ _ _ _ hl => hl j hj

private theorem nodeMaskOk_memo {g : Aig} {nleaf nm k : Nat} {lnode mn : List (BitVec 32)}
    {lmask mv : List (BitVec 64)} {all : BitVec 64}
    (hm : TtMemoOk g nleaf lnode lmask all nm mn mv) (hk : k < nm) :
    NodeMaskOk g nleaf lnode lmask all (mn.getD k 0#32).toNat (mv.getD k 0#64) :=
  fun t ρ ht hall hl => hm t ρ ht hall hl k hk

private theorem nodeMaskOk_and {g : Aig} {aig : List (BitVec 64)} {olit : List (BitVec 32)}
    {nleaf : Nat} {lnode : List (BitVec 32)} {lmask : List (BitVec 64)} {all : BitVec 64}
    {nd : BitVec 32} {va vb : BitVec 64} (ha : AigRep g aig olit)
    (hgt : g.I < nd.toNat) (hle : nd.toNat ≤ g.M)
    (ha0 : NodeMaskOk g nleaf lnode lmask all
      ((aigLo32 (aig.getD nd.toNat 0#64)) >>> 1).toNat va)
    (hb0 : NodeMaskOk g nleaf lnode lmask all
      ((aigHi32 (aig.getD nd.toNat 0#64)) >>> 1).toNat vb) :
    NodeMaskOk g nleaf lnode lmask all nd.toNat
      ((if aigLo32 (aig.getD nd.toNat 0#64) &&& 1 ≠ 0#32 then ~~~va &&& all else va) &&&
       (if aigHi32 (aig.getD nd.toNat 0#64) &&& 1 ≠ 0#32 then ~~~vb &&& all else vb)) := by
  intro t ρ ht hall hleaf
  rw [bv64_and_testBit _ _ ht, ha.nodeVal_and ρ hgt hle,
    litVal_cond_mask g ρ _ va all ht hall (ha0 t ρ ht hall hleaf),
    litVal_cond_mask g ρ _ vb all ht hall (hb0 t ρ ht hall hleaf)]

private theorem ttMemoOk_set {g : Aig} {nleaf nm : Nat} {lnode mn : List (BitVec 32)}
    {lmask mv : List (BitVec 64)} {all : BitVec 64}
    (hm : TtMemoOk g nleaf lnode lmask all nm mn mv)
    {nd : BitVec 32} {v : BitVec 64} (hmn : nm < mn.length) (hmv : nm < mv.length)
    (hv : NodeMaskOk g nleaf lnode lmask all nd.toNat v) :
    TtMemoOk g nleaf lnode lmask all (nm + 1) (mn.set nm nd) (mv.set nm v) := by
  intro t ρ ht hall hleaf k hk
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
  · rw [d_getD_set_eq mv 0#64 v hmv, d_getD_set_eq mn 0#32 nd hmn]; exact hv t ρ ht hall hleaf
  · rw [getD_set_ne mv 0#64 v (Nat.ne_of_lt hlt), getD_set_ne mn 0#32 nd (Nat.ne_of_lt hlt)]
    exact hm t ρ ht hall hleaf k hlt

private abbrev TtsimFullMem (cx : Val i64) (s : ArCtxState) (aig : List (BitVec 64))
    (olit stkN stkP memoN : List (BitVec 32)) (memoV dense : List (BitVec 64))
    (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
    gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R

private abbrev TtsimQ (cx : Val i64) (lit nleaf : Val i32) (all : Val i64)
    (s : ArCtxState) (g : Aig) (aig : List (BitVec 64))
    (olit stkN0 stkP0 memoN0 : List (BitVec 32))
    (memoV0 dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (R : Mem 64 → Prop) (Q : Post [.bool, i64]) : Prop :=
  ∀ (ok : Bool) (v : BitVec 64) (stkN' stkP' memoN' : List (BitVec 32))
    (memoV' : List (BitVec 64)) (m' : Mem 64),
    stkN'.length = stkN0.length → stkP'.length = stkP0.length →
    memoN'.length = memoN0.length → memoV'.length = memoV0.length →
    (ok = true → ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
      (∀ j < nleaf.toNat,
        (s.g_lmask.getD j 0#64).toNat.testBit t = g.nodeVal ρ (s.g_lnode.getD j 0#32).toNat) →
      v.toNat.testBit t = g.litVal ρ lit.toNat) →
    TtsimFullMem cx s aig olit stkN' stkP' memoN' memoV' dense gsy gcl gch R m' →
    Q (ok, v, ⟨⟩) m'

private abbrev TtsimNmInv (g : Aig) (nleaf : Val i32) (s : ArCtxState) (all : Val i64)
    (nd : Nat) (ms : Mem 64) : Tup Val [i64, Ty.bool] → Mem 64 → Prop
  | (v, f, PUnit.unit), m =>
    m = ms ∧ (f = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all nd v)

private theorem nodeMaskOk_lnode_idx {g : Aig} {nleaf : Nat} {lnode : List (BitVec 32)}
    {lmask : List (BitVec 64)} {all : BitVec 64} {j : Nat} {nd : BitVec 32}
    (hj : j < nleaf) (hln : j < lnode.length) (hlm : j < lmask.length) (heq : lnode[j]'hln = nd) :
    NodeMaskOk g nleaf lnode lmask all nd.toNat (lmask[j]'hlm) := by
  rw [getElem_eq_getD 0#64 hlm rfl, ← heq, ← d_getD_eq_getElem lnode 0#32 hln]
  exact nodeMaskOk_lnode hj

private theorem nodeMaskOk_memo_idx {g : Aig} {nleaf nm : Nat} {lnode mn : List (BitVec 32)}
    {lmask mv : List (BitVec 64)} {all : BitVec 64} {j : Nat} {nd : BitVec 32}
    (hm : TtMemoOk g nleaf lnode lmask all nm mn mv) (hj : j < nm)
    (hmn : j < mn.length) (hmv : j < mv.length) (heq : mn[j]'hmn = nd) :
    NodeMaskOk g nleaf lnode lmask all nd.toNat (mv[j]'hmv) := by
  rw [getElem_eq_getD 0#64 hmv rfl, ← heq, ← d_getD_eq_getElem mn 0#32 hmn]
  exact nodeMaskOk_memo hm hj

private theorem ttsim_neg_branch_t {v all : BitVec 64} {x : BitVec 32} (hc : x &&& 1 ≠ 0#32) :
    (~~~v &&& all) = if x &&& 1 ≠ 0#32 then ~~~v &&& all else v := by rw [ite_eq_left hc]

private theorem ttsim_neg_branch_f {v all : BitVec 64} {x : BitVec 32} (hc : x &&& 1 = 0#32) :
    v = if x &&& 1 ≠ 0#32 then ~~~v &&& all else v := by rw [ite_eq_right (fun h => h hc)]

private theorem aigLo32_mask (e : BitVec 64) :
    (e &&& 0xFFFFFFFF#64).setWidth 32 = aigLo32 e := by
  rw [aigLo32, BitVec.setWidth_and,
    show (0xFFFFFFFF#64).setWidth 32 = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]

private theorem aigHi32_shr (e : BitVec 64) :
    (e >>> 32).setWidth 32 = aigHi32 e := rfl

/-! ## 2. Sub-AST Extraction via `c0_subexpr!` & Sub-Phase WP Proofs -/

private c0_subexpr! ttsimExit from ar_ttsim_body at
  [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
   letSkip 4, storeSkip 1, letSkip 3, storeSkip 1, body 0, letSkip 1, jnzF]

private c0_subexpr! ttsimAfterEntry from ar_ttsim_body at
  [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
   letSkip 4, storeSkip 1, letSkip 3, storeSkip 1,
   body 0, letSkip 1, jnzT, letSkip 4, loadSkip 1,
   body 0, letSkip 1, jnzF, body 0, body 0, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 3, loadSkip 1, letSkip 5]

private theorem ar_ttsim_exit {Γ : LeanQbe.T.Env}
    {cx : Val i64} {lit nleaf nm : Val i32} {all : Val i64} {s : ArCtxState} {g : Aig}
    {aig : List (BitVec 64)} {olit stkN0 stkP0 memoN0 stkN stkP memoN : List (BitVec 32)}
    {memoV0 memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [.bool, i64]} {X : XPost} {m : Mem 64}
    (hnl : nleaf.toNat ≤ 6) (hmn_len : 64 ≤ memoN0.length) (hmv_len : 64 ≤ memoV0.length)
    (hsn : stkN.length = stkN0.length) (hsp : stkP.length = stkP0.length)
    (hmn : memoN.length = memoN0.length) (hmv : memoV.length = memoV0.length)
    (hnm : nm.toNat ≤ 64)
    (hmemo : TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nm.toNat memoN memoV)
    (hm : TtsimFullMem cx s aig olit stkN stkP memoN memoV dense gsy gcl gch R m)
    (hQ : TtsimQ cx lit nleaf all s g aig olit
      stkN0 stkP0 memoN0 memoV0 dense gsy gcl gch R Q) :
    wp Γ Q X (ttsimExit cx lit nleaf all s.memo_n s.memo_v nm) m := by
  have hm_a : (arCtxMem cx s ⋆ (aigArraysMem s aig olit ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R)) m := by fperm hm
  have ⟨hlens, hm_g⟩ := arCtxMem_iff_gate.mp hm_a
  dsimp only [arCtxGateMem] at hm_g
  have hlnode_len := hlens.g_lnode; have hlmask_len := hlens.g_lmask
  have hm_s : Unit → _ := fun _ => hm; clear hm hm_a
  have hm_g_s : Unit → _ := fun _ => hm_g; clear hm_g
  sym => fsteps_nogrp; ftactic =>
    refine wp_loop_group (fun rem ⟨fV, vV, jV, ⟨⟩⟩ m1 =>
        jV.toNat ≤ nleaf.toNat ∧ rem = nleaf.toNat - jV.toNat ∧ m = m1 ∧
        (fV = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all (lit >>> 1).toNat vV)) ?_ ?_
    · rintro J1 rem ⟨fV, vV, jV, ⟨⟩⟩ m1 hrec1 ⟨hj_le, _, rfl, hf1⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj_lt : jV.toNat < nleaf.toNat := by c0_omega
            have hjp1 := bv32_add1_toNat (by omega : jV.toNat + 1 < 2 ^ 32)
            refine wp_join_group (fun ⟨f', v', ⟨⟩⟩ m2 => m = m2 ∧
                (f' = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all (lit >>> 1).toNat v'))
              (fun _ ⟨f', v', ⟨⟩⟩ m2 ⟨rfl, hf'⟩ => by
                sym => fsteps; ftactic =>
                  exact hrec1 (nleaf.toNat - (jV + 1).toNat) (f', v', jV + 1, ⟨⟩) m
                    (by omega) ⟨by omega, rfl, rfl, hf'⟩)
              (fun _Jj _hJj => by
                have hm_g := hm_g_s ()
                have hj_ln : jV.toNat < s.g_lnode.length := by omega
                have hj_lm : jV.toNat < s.g_lmask.length := by omega
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, hf1⟩
                  · ftactic =>
                      exact ⟨rfl, fun _ => nodeMaskOk_lnode_idx hj_lt hj_ln hj_lm
                        (by simpa using (by assumption : s.g_lnode[jV.toNat] = _))⟩
                  · ftactic => exact ⟨rfl, hf1⟩)
        · ftactic =>
            clear hm_g_s
            refine wp_join_group (fun ⟨f2, v2, ⟨⟩⟩ m2 => m = m2 ∧ (f2 = true →
                  NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all (lit >>> 1).toNat v2))
              (fun _ ⟨f2, v2, ⟨⟩⟩ m2 ⟨rfl, hf2⟩ => by
                sym => fsteps_nogrp; ftactic =>
                  refine wp_loop_group (fun rem2 ⟨fM, vM, jM, ⟨⟩⟩ m3 =>
                      jM.toNat ≤ nm.toNat ∧ rem2 = nm.toNat - jM.toNat ∧ m = m3 ∧ (fM = true →
                        NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all
                          (lit >>> 1).toNat vM)) ?_ ?_
                  · rintro J2 rem2 ⟨fM, vM, jM, ⟨⟩⟩ m3 hrec2 ⟨hjM_le, _, rfl, hfM⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hjM_lt : jM.toNat < nm.toNat := by c0_omega
                          have hjMp1 := bv32_add1_toNat (by omega : jM.toNat + 1 < 2 ^ 32)
                          refine wp_join_group (fun ⟨f', v', ⟨⟩⟩ m4 => m = m4 ∧ (f' = true →
                                NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all
                                  (lit >>> 1).toNat v'))
                            (fun _ ⟨f', v', ⟨⟩⟩ m4 ⟨rfl, hf'⟩ => by
                              sym => fsteps; ftactic =>
                                exact hrec2 (nm.toNat - (jM + 1).toNat) (f', v', jM + 1, ⟨⟩) m
                                  (by omega) ⟨by omega, rfl, rfl, hf'⟩)
                            (fun _Jj2 _hJj2 => by
                              have hm := hm_s ()
                              have hmn_j : jM.toNat < memoN.length := by omega
                              have hmv_j : jM.toNat < memoV.length := by omega
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, hfM⟩
                                · ftactic =>
                                    exact ⟨rfl, fun _ =>
                                      nodeMaskOk_memo_idx hmemo hjM_lt hmn_j hmv_j
                                        (by simpa using (by assumption : memoN[jM.toNat] = _))⟩
                                · ftactic => exact ⟨rfl, hfM⟩)
                      · ftactic =>
                          have hm := hm_s (); clear hm_s
                          have hfM_t : fM = true := by assumption
                          refine wp_join_group (fun ⟨vOut, ⟨⟩⟩ m4 => m = m4 ∧
                              ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
                                (∀ j < nleaf.toNat, (s.g_lmask.getD j 0#64).toNat.testBit t =
                                    g.nodeVal ρ (s.g_lnode.getD j 0#32).toNat) →
                                vOut.toNat.testBit t = g.litVal ρ lit.toNat)
                            (fun _ ⟨vOut, ⟨⟩⟩ m4 ⟨rfl, hvOut⟩ => by
                              have hm_s : Unit → _ := fun _ => hm; clear hm
                              sym => fsteps; ftactic =>
                                exact hQ true vOut stkN stkP memoN memoV m hsn hsp hmn hmv
                                  (fun _ => hvOut) (hm_s ()))
                            (fun _Jo _hJo => by
                              have hm_s : Unit → _ := fun _ => hm; clear hm
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    clear hm_s
                                    refine ⟨rfl, fun t ρ ht hall hleaf => ?_⟩
                                    have hl := litVal_cond_mask g ρ lit vM all ht hall
                                      (hfM hfM_t t ρ ht hall hleaf)
                                    have hne : lit &&& 1 ≠ 0#32 := by
                                      try dsimp only [Val] at *
                                      simpa [BitVec.ofNat_eq_ofNat] using
                                        (by assumption : ¬ (lit &&& _) = _)
                                    rw [ite_eq_left hne] at hl; exact hl
                                · ftactic =>
                                    clear hm_s
                                    refine ⟨rfl, fun t ρ ht hall hleaf => ?_⟩
                                    have hl := litVal_cond_mask g ρ lit vM all ht hall
                                      (hfM hfM_t t ρ ht hall hleaf)
                                    have heq0 : ¬ (lit &&& 1 ≠ 0#32) := fun hne => hne (by
                                      try dsimp only [Val] at *
                                      simpa [BitVec.ofNat_eq_ofNat] using
                                        (by assumption : (lit &&& _) = _))
                                    rw [ite_eq_right heq0] at hl; exact hl)
                      · ftactic =>
                          exact hQ false 0#64 stkN stkP memoN memoV m hsn hsp hmn hmv
                            (fun h => by cases h) (hm_s ())
                  · intro J2 hJ2; sym => fsteps; tactic =>
                      exact hJ2 nm.toNat (f2, v2, 0#32, ⟨⟩) m ⟨Nat.zero_le _, rfl, rfl, hf2⟩)
              (fun _J0 _hJ0 => by
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, hf1⟩
                  · ftactic =>
                      have hnd0 : (lit >>> (1 : Nat)) = 0#32 := by
                        try dsimp only [Val] at *
                        simpa [BitVec.ofNat_eq_ofNat] using
                          (by assumption : (lit >>> _) = _)
                      exact ⟨rfl, fun _ => by
                        change NodeMaskOk _ _ _ _ _ (lit >>> (1 : Nat)).toNat _
                        rw [hnd0]; exact nodeMaskOk_zero⟩
                  · ftactic => exact ⟨rfl, hf1⟩)
    · intro J1 hJ1; sym => fsteps; tactic =>
        exact hJ1 nleaf.toNat (false, 0#64, 0#32, ⟨⟩) m
          ⟨Nat.zero_le _, rfl, rfl, fun h => by cases h⟩

private theorem ar_ttsim_after_entry {Γ : LeanQbe.T.Env}
    {cx : Val i64} {lit nleaf spV nmV nexpV nd _j2 a0 b0 : Val i32}
    {all entry : Val i64}
    {Jw : Cont [i32, i32, i32]}
    {s : ArCtxState} {g : Aig}
    {aig : List (BitVec 64)} {olit stkN0 stkP0 memoN0 stkN stkP memoN : List (BitVec 32)}
    {memoV0 memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {R : Mem 64 → Prop} {Q : Post [.bool, i64]} {X : XPost} {ms : Mem 64}
    (ha : AigRep g aig olit)
    (hnl : nleaf.toNat ≤ 6)
    (hsn_len : 160 ≤ stkN0.length) (hsp_len : 160 ≤ stkP0.length)
    (hmn_len : 64 ≤ memoN0.length) (hmv_len : 64 ≤ memoV0.length)
    (hsn : stkN.length = stkN0.length) (hsp : stkP.length = stkP0.length)
    (hmn : memoN.length = memoN0.length) (hmv : memoV.length = memoV0.length)
    (hsp_pos : 0 < spV.toNat) (hsp_le : spV.toNat ≤ 160)
    (hnm_le : nmV.toNat ≤ 64) (hnexp_le : nexpV.toNat ≤ 64)
    (hnd_gt : g.I < nd.toNat) (hnd_le : nd.toNat ≤ g.M)
    (hentry : entry = aig.getD nd.toNat 0#64)
    (ha0_eq : a0 = aigLo32 entry) (hb0_eq : b0 = aigHi32 entry)
    (hmemo : TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nmV.toNat memoN memoV)
    (hm : TtsimFullMem cx s aig olit stkN stkP memoN memoV dense gsy gcl gch R ms)
    (hQ : TtsimQ cx lit nleaf all s g aig olit
      stkN0 stkP0 memoN0 memoV0 dense gsy gcl gch R Q)
    (hrec : ∀ (n' : Nat) (ys : Tup Val [i32, i32, i32]) (m2 : Mem 64),
      n' < 3 * (64 - nexpV.toNat) + spV.toNat →
      (match ys with
       | (sp2, nm2, nexp2, PUnit.unit) =>
         sp2.toNat ≤ 160 ∧ nm2.toNat ≤ 64 ∧ nexp2.toNat ≤ 64 ∧
         n' = 3 * (64 - nexp2.toNat) + sp2.toNat ∧
         ∃ stkN2 stkP2 memoN2 memoV2,
           stkN2.length = stkN0.length ∧ stkP2.length = stkP0.length ∧
           memoN2.length = memoN0.length ∧ memoV2.length = memoV0.length ∧
           TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nm2.toNat memoN2 memoV2 ∧
           TtsimFullMem cx s aig olit stkN2 stkP2 memoN2 memoV2 dense gsy gcl gch R m2) →
      Jw ys m2) :
    wp Γ Q X (ttsimAfterEntry cx nleaf all s.stk_n s.stk_p s.memo_n s.memo_v
      (Jw, ()) spV nmV nexpV nd _j2 a0 b0) ms := by
  have hspm1 := bv32_sub1_toNat hsp_pos
  have hsp_p : (spV - 1).toNat < stkP.length := by rw [hspm1]; omega
  refine wp_join_group (fun (xs28 : Tup Val [i32, i32, i32, i32]) m2 =>
      match xs28 with
      | (sp2, nm2, nexp2, _u2, PUnit.unit) =>
        sp2.toNat ≤ 160 ∧ nm2.toNat ≤ 64 ∧ nexp2.toNat ≤ 64 ∧
        3 * (64 - nexp2.toNat) + sp2.toNat < 3 * (64 - nexpV.toNat) + spV.toNat ∧
        ∃ stkN2 stkP2 memoN2 memoV2,
          stkN2.length = stkN0.length ∧ stkP2.length = stkP0.length ∧
          memoN2.length = memoN0.length ∧ memoV2.length = memoV0.length ∧
          TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nm2.toNat memoN2 memoV2 ∧
          TtsimFullMem cx s aig olit stkN2 stkP2 memoN2 memoV2 dense gsy gcl gch R m2) ?_ ?_
  · rintro _ ⟨sp2, nm2, nexp2, _u2, ⟨⟩⟩ m2 ⟨h1, h2, h3, hlt, rest⟩
    sym => fsteps; ftactic =>
      exact hrec (3 * (64 - nexp2.toNat) + sp2.toNat) (sp2, nm2, nexp2, ⟨⟩) m2 hlt
        ⟨h1, h2, h3, rfl, rest⟩
  · intro _G28 _hG28
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hQ false 0#64 stkN (stkP.set (spV - 1).toNat 1) memoN memoV _
            hsn (by simp [hsp]) hmn hmv (fun h => by cases h)
              (by rename_i hm_s; fold_pk at hm_s
                  unfold aigArraysMem gateScratchMem arrayPad
                  rw [List.length_set, show (spV - 1).toNat = spV.toNat - 1 by wnf_omega]
                  fperm [arrayPad] hm_s)
      · ftactic =>
          exact hQ false 0#64 stkN (stkP.set (spV - 1).toNat 1) memoN memoV _
            hsn (by simp [hsp]) hmn hmv (fun h => by cases h)
              (by rename_i hm_s _; fold_pk at hm_s
                  unfold aigArraysMem gateScratchMem arrayPad
                  rw [List.length_set, show (spV - 1).toNat = spV.toNat - 1 by wnf_omega]
                  fperm [arrayPad] hm_s)
      · ftactic =>
          have hnexp1 := bv32_add1_toNat (by omega : nexpV.toNat + 1 < 2 ^ 32)
          have hnexp_le64 : nexpV.toNat + 1 ≤ 64 := by c0_omega
          have hsp2_le : spV.toNat + 2 ≤ 160 := by c0_omega
          have hspp1 := bv32_add1_toNat (by omega : spV.toNat + 1 < 2 ^ 32)
          have hspp2 := bv32_add1_toNat (by omega : (spV + 1).toNat + 1 < 2 ^ 32)
          have hsn_sp1 : spV.toNat < stkN.length := by omega
          have hsp_sp1 : spV.toNat < (stkP.set (spV - 1).toNat 1).length := by
            rw [List.length_set]; omega
          have hsn_sp2 : (spV + 1).toNat < (stkN.set spV.toNat (a0 >>> 1)).length := by
            rw [List.length_set, hspp1]; omega
          have hsp_sp2 : (spV + 1).toNat <
              ((stkP.set (spV - 1).toNat 1).set spV.toNat 0).length := by
            rw [List.length_set, List.length_set, hspp1]; omega
          sym => fsteps; ftactic =>
            let stkN2 := (stkN.set spV.toNat (a0 >>> 1)).set (spV + 1).toNat (b0 >>> 1)
            let stkP2 := ((stkP.set (spV - 1).toNat 1).set spV.toNat 0).set (spV + 1).toNat 0
            refine ⟨by rw [hspp2, hspp1]; omega, hnm_le, by rw [hnexp1]; omega,
              by rw [hnexp1, hspp2, hspp1]; omega,
              stkN2, stkP2, memoN, memoV,
              by simp [stkN2, hsn], by simp [stkP2, hsp], hmn, hmv, hmemo, ?_⟩
            dsimp only [stkN2, stkP2]; rename_i hm_s; (iterate 5 fold_pk at hm_s)
            unfold aigArraysMem gateScratchMem arrayPad
            simp only [List.length_set, hspp1, show (spV - 1).toNat = spV.toNat - 1 by wnf_omega]
            fperm [arrayPad] hm_s
      · ftactic =>
          let an := a0 >>> 1; let bn := b0 >>> 1
          have hms_a : (arCtxMem cx s ⋆ (aigArraysMem s aig olit ⋆
              gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R)) ms := by fperm hm
          have ⟨hlens, hms_g⟩ := arCtxMem_iff_gate.mp hms_a
          dsimp only [arCtxGateMem] at hms_g
          have hlnode_len := hlens.g_lnode; have hlmask_len := hlens.g_lmask
          have hms_s : Unit → _ := fun _ => hm
          have hms_g_s : Unit → _ := fun _ => hms_g
          clear hm hms_a hms_g
          sym => fsteps_nogrp; ftactic =>
            refine wp_loop_group (fun reme (xs : Tup Val [i32, i64, i64, Ty.bool, Ty.bool]) me =>
                match xs with
                | (jE, va, vb, fa, fb, PUnit.unit) =>
                  jE.toNat ≤ nleaf.toNat ∧ reme = nleaf.toNat - jE.toNat ∧ ms = me ∧
                  (fa = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all an.toNat va) ∧
                  (fb = true → NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all bn.toNat vb)) ?_ ?_
            · rintro Je reme ⟨jE, va, vb, fa, fb, ⟨⟩⟩ me hrece ⟨hjE_le, _, rfl, hfa, hfb⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hjE_lt : jE.toNat < nleaf.toNat := by c0_omega
                    have hjEp1 := bv32_add1_toNat (by omega : jE.toNat + 1 < 2 ^ 32)
                    have hjE_ln : jE.toNat < s.g_lnode.length := by omega
                    have hjE_lm : jE.toNat < s.g_lmask.length := by omega
                    refine wp_join_group (TtsimNmInv g nleaf s all an.toNat ms) ?_ ?_
                    · rintro _ ⟨va', fa', ⟨⟩⟩ m1 ⟨hm1, hfa'⟩; subst m1
                      refine wp_join_group (TtsimNmInv g nleaf s all bn.toNat ms) ?_ ?_
                      · rintro _ ⟨vb', fb', ⟨⟩⟩ m2 ⟨hm2, hfb'⟩; subst m2
                        sym => fsteps; ftactic =>
                          exact hrece (nleaf.toNat - (jE + 1).toNat)
                            (jE + 1, va', vb', fa', fb', ⟨⟩) ms
                            (by omega) ⟨by omega, rfl, rfl, hfa', hfb'⟩
                      · intro _Jb _hJb
                        have hms_g := hms_g_s ()
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨rfl, hfb⟩
                          · ftactic =>
                              exact ⟨rfl, fun _ => nodeMaskOk_lnode_idx hjE_lt hjE_ln hjE_lm
                                (by simpa [bn] using (by assumption : s.g_lnode[jE.toNat] = _))⟩
                          · ftactic => exact ⟨rfl, hfb⟩
                    · intro _Ja _hJa
                      have hms_g := hms_g_s ()
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨rfl, hfa⟩
                        · ftactic =>
                            exact ⟨rfl, fun _ => nodeMaskOk_lnode_idx hjE_lt hjE_ln hjE_lm
                              (by simpa [an] using (by assumption : s.g_lnode[jE.toNat] = _))⟩
                        · ftactic => exact ⟨rfl, hfa⟩
                · ftactic =>
                    clear hms_g_s
                    refine wp_join_group (TtsimNmInv g nleaf s all an.toNat ms) ?_ ?_
                    · rintro _ ⟨va1, fa1, ⟨⟩⟩ m1 ⟨hm1, hfa1⟩; subst m1
                      refine wp_join_group (TtsimNmInv g nleaf s all bn.toNat ms) ?_ ?_
                      · rintro _ ⟨vb1, fb1, ⟨⟩⟩ m2 ⟨hm2, hfb1⟩; subst m2
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_loop_group
                            (fun remm (xs : Tup Val [i32, i64, i64, Ty.bool, Ty.bool]) mm =>
                              match xs with
                              | (jm, vaM, vbM, faM, fbM, PUnit.unit) =>
                                jm.toNat ≤ nmV.toNat ∧ remm = nmV.toNat - jm.toNat ∧ ms = mm ∧
                                (faM = true →
                                  NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all an.toNat vaM) ∧
                                (fbM = true →
                                  NodeMaskOk g nleaf.toNat s.g_lnode s.g_lmask all bn.toNat vbM))
                            ?_ ?_
                          · rintro Jm remm ⟨jm, vaM, vbM, faM, fbM, ⟨⟩⟩ mm hrecm
                              ⟨hjm_le, _, rfl, hfaM, hfbM⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hjm_lt : jm.toNat < nmV.toNat := by c0_omega
                                  have hjmp1 := bv32_add1_toNat (by omega : jm.toNat + 1 < 2 ^ 32)
                                  have hmn_j : jm.toNat < memoN.length := by omega
                                  have hmv_j : jm.toNat < memoV.length := by omega
                                  refine wp_join_group (TtsimNmInv g nleaf s all an.toNat ms) ?_ ?_
                                  · rintro _ ⟨va', fa', ⟨⟩⟩ m3 ⟨hm3, hfa'⟩; subst m3
                                    refine wp_join_group
                                      (TtsimNmInv g nleaf s all bn.toNat ms) ?_ ?_
                                    · rintro _ ⟨vb', fb', ⟨⟩⟩ m4 ⟨hm4, hfb'⟩; subst m4
                                      sym => fsteps; ftactic =>
                                        exact hrecm (nmV.toNat - (jm + 1).toNat)
                                          (jm + 1, va', vb', fa', fb', ⟨⟩) ms
                                          (by omega) ⟨by omega, rfl, rfl, hfa', hfb'⟩
                                    · intro _Jmb _hJmb
                                      have hms := hms_s ()
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact ⟨rfl, hfbM⟩
                                        · ftactic =>
                                            exact ⟨rfl, fun _ =>
                                              nodeMaskOk_memo_idx hmemo hjm_lt hmn_j hmv_j
                                                (by simpa [bn] using
                                                  (by assumption : memoN[jm.toNat] = _))⟩
                                        · ftactic => exact ⟨rfl, hfbM⟩
                                  · intro _Jma _hJma
                                    have hms := hms_s ()
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨rfl, hfaM⟩
                                      · ftactic =>
                                          exact ⟨rfl, fun _ =>
                                            nodeMaskOk_memo_idx hmemo hjm_lt hmn_j hmv_j
                                              (by simpa [an] using
                                                (by assumption : memoN[jm.toNat] = _))⟩
                                      · ftactic => exact ⟨rfl, hfaM⟩
                              · ftactic =>
                                  have hfaT : faM = true := by assumption
                                  have hfbT : fbM = true := by assumption
                                  refine wp_join_group (fun (xs : Tup Val [i64]) m3 =>
                                      match xs with
                                      | (vaF, PUnit.unit) => ms = m3 ∧
                                          vaF = if a0 &&& 1 ≠ 0#32 then ~~~vaM &&& all else vaM)
                                    ?_ ?_
                                  · rintro _ ⟨vaF, ⟨⟩⟩ m3 ⟨rfl, hvaF⟩
                                    refine wp_join_group (fun (xs : Tup Val [i64]) m4 =>
                                        match xs with
                                        | (vbF, PUnit.unit) => ms = m4 ∧
                                            vbF = if b0 &&& 1 ≠ 0#32 then ~~~vbM &&& all else vbM)
                                      ?_ ?_
                                    · rintro _ ⟨vbF, ⟨⟩⟩ m4 ⟨rfl, hvbF⟩
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact hQ false 0#64 stkN stkP memoN memoV ms
                                              hsn hsp hmn hmv (fun h => by cases h) (hms_s ())
                                        · ftactic =>
                                            have hms := hms_s (); clear hms_s
                                            have hnm_lt : nmV.toNat < 64 := by c0_omega
                                            have hnmp1 :=
                                              bv32_add1_toNat (by omega : nmV.toNat + 1 < 2 ^ 32)
                                            have hmn_nm : nmV.toNat < memoN.length := by omega
                                            have hmv_nm : nmV.toNat < memoV.length := by omega
                                            sym => fsteps; ftactic =>
                                              refine ⟨by rw [hspm1]; omega, by rw [hnmp1]; omega,
                                                hnexp_le, by rw [hspm1]; omega,
                                                stkN, stkP, memoN.set nmV.toNat nd,
                                                memoV.set nmV.toNat (vaF &&& vbF),
                                                hsn, hsp, by simp [hmn], by simp [hmv], ?_,
                                                by rename_i hm_s; (iterate 2 fold_pk at hm_s)
                                                   unfold aigArraysMem gateScratchMem
                                                     arrayPad
                                                   rw [List.length_set]; fperm [arrayPad] hm_s⟩
                                              rw [hnmp1]
                                              refine ttMemoOk_set hmemo hmn_nm hmv_nm ?_
                                              rw [hvaF, hvbF, ha0_eq, hb0_eq, hentry]
                                              exact nodeMaskOk_and ha hnd_gt hnd_le
                                                (by rw [← hentry, ← ha0_eq]; exact hfaM hfaT)
                                                (by rw [← hentry, ← hb0_eq]; exact hfbM hfbT)
                                    · intro _Jb2 _hJb2
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            exact ⟨rfl, ttsim_neg_branch_t (by
                                              try dsimp only [Val] at *
                                              simpa [BitVec.ofNat_eq_ofNat] using
                                                (by assumption : ¬ (b0 &&& _) = _))⟩
                                        · ftactic =>
                                            exact ⟨rfl, ttsim_neg_branch_f (by
                                              try dsimp only [Val] at *
                                              simpa [BitVec.ofNat_eq_ofNat] using
                                                (by assumption : (b0 &&& _) = _))⟩
                                  · intro _Ja2 _hJa2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨rfl, ttsim_neg_branch_t (by
                                            try dsimp only [Val] at *
                                            simpa [BitVec.ofNat_eq_ofNat] using
                                              (by assumption : ¬ (a0 &&& _) = _))⟩
                                      · ftactic =>
                                          exact ⟨rfl, ttsim_neg_branch_f (by
                                            try dsimp only [Val] at *
                                            simpa [BitVec.ofNat_eq_ofNat] using
                                              (by assumption : (a0 &&& _) = _))⟩
                              · ftactic =>
                                  exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
                                    (fun h => by cases h) (hms_s ())
                              · ftactic =>
                                  exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
                                    (fun h => by cases h) (hms_s ())
                          · intro Jm hJm; sym => fsteps; tactic =>
                              exact hJm nmV.toNat (0#32, va1, vb1, fa1, fb1, ⟨⟩) ms
                                ⟨Nat.zero_le _, rfl, rfl, hfa1, hfb1⟩
                      · intro _Jb0 _hJb0
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨rfl, hfb⟩
                          · ftactic =>
                              have hbn0 : bn = 0#32 := by dsimp only [bn]; c0_omega
                              exact ⟨rfl, fun _ => by rw [hbn0]; exact nodeMaskOk_zero⟩
                          · ftactic => exact ⟨rfl, hfb⟩
                    · intro _Ja0 _hJa0
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨rfl, hfa⟩
                        · ftactic =>
                            have han0 : an = 0#32 := by dsimp only [an]; c0_omega
                            exact ⟨rfl, fun _ => by rw [han0]; exact nodeMaskOk_zero⟩
                        · ftactic => exact ⟨rfl, hfa⟩
            · intro Je hJe; sym => fsteps; tactic =>
                exact hJe nleaf.toNat (0#32, 0#64, 0#64, false, false, ⟨⟩) ms
                  ⟨Nat.zero_le _, rfl, rfl, (fun h => by cases h), (fun h => by cases h)⟩

/-! ## 3. Main Theorem `ar_ttsim_wp` -/

/-- WP soundness proof for `ar_ttsim` against `arTtsimSpec`. -/
public theorem ar_ttsim_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arTtsimSpec xs m Q X → Func.wp Γ ar_ttsim_body xs m Q X := by
  rintro ⟨cx, lit, nleaf, all, ⟨⟩⟩ m Q X
    ⟨s, g, aig, olit, stkN0, stkP0, memoN0, memoV0, dense, gsy, gcl, gch, R,
     hI_eq, hM_eq, ha, hnl, hsn_len, hsp_len, hmn_len, hmv_len, hm, hQ⟩
  have h0_sn : 0 < stkN0.length := by omega
  have h0_sp : 0 < stkP0.length := by omega
  sym => fsteps_nogrp; ftactic =>
    refine wp_loop_group (fun rem ⟨spV, nmV, nexpV, ⟨⟩⟩ ms =>
        spV.toNat ≤ 160 ∧ nmV.toNat ≤ 64 ∧ nexpV.toNat ≤ 64 ∧
        rem = 3 * (64 - nexpV.toNat) + spV.toNat ∧
        ∃ stkN stkP memoN memoV, stkN.length = stkN0.length ∧ stkP.length = stkP0.length ∧
          memoN.length = memoN0.length ∧ memoV.length = memoV0.length ∧
          TtMemoOk g nleaf.toNat s.g_lnode s.g_lmask all nmV.toNat memoN memoV ∧
          TtsimFullMem cx s aig olit stkN stkP memoN memoV dense gsy gcl gch R ms) ?_ ?_
    · intro Jw rem ⟨spV, nmV, nexpV, ⟨⟩⟩ ms hrec
        ⟨hsp_le, hnm_le, hnexp_le, hrem_eq, stkN, stkP, memoN, memoV,
         hsn, hsp, hmn, hmv, hmemo, hm⟩
      have hms_s : Unit → _ := fun _ => hm; clear hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hm := hms_s (); clear hms_s
            have hsp_pos : 0 < spV.toNat := by c0_omega
            have hspm1 := bv32_sub1_toNat hsp_pos
            have hsn_sp : (spV - 1).toNat < stkN.length := by rw [hspm1]; omega
            have hsn_sp_nat : spV.toNat - 1 < stkN.length := by omega
            sym => fsteps_nogrp; ftactic =>
              let nd := stkN[spV.toNat - 1]'hsn_sp_nat
              have hms_a : (arCtxMem cx s ⋆ (aigArraysMem s aig olit ⋆
                  gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R)) ms := by fperm hm
              have ⟨hlens, hms_g⟩ := arCtxMem_iff_gate.mp hms_a
              dsimp only [arCtxGateMem] at hms_g
              have hlnode_len := hlens.g_lnode
              have hms_s : Unit → _ := fun _ => hm
              have hms_g_s : Unit → _ := fun _ => hms_g
              clear hm hms_a hms_g
              refine wp_loop_group (fun remk ⟨known, j, ⟨⟩⟩ mk =>
                  j.toNat ≤ nleaf.toNat ∧ remk = nleaf.toNat - j.toNat ∧ ms = mk) ?_ ?_
              · rintro Jk remk ⟨known, j, ⟨⟩⟩ mk hreck ⟨hj_le, _, rfl⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hj_lt : j.toNat < nleaf.toNat := by c0_omega
                      have hjp1 := bv32_add1_toNat (by omega : j.toNat + 1 < 2 ^ 32)
                      have hj6 : j.toNat < s.g_lnode.length := by omega
                      refine wp_join_group (fun ⟨_known', ⟨⟩⟩ mk' => ms = mk')
                        (fun _ ⟨known', ⟨⟩⟩ mk' hmk' => by
                          subst mk'; sym => fsteps; ftactic =>
                            exact hreck (nleaf.toNat - (j + 1).toNat) (known', j + 1, ⟨⟩) ms
                              (by omega) ⟨by omega, rfl, rfl⟩)
                        (fun _Jj _hJj => by
                          have hms_g := hms_g_s ()
                          sym =>
                            fsteps_nogrp
                            · ftactic => rfl
                            · ftactic => rfl)
                  · ftactic =>
                      clear hms_g_s
                      refine wp_join_group (fun (_ : Tup Val [Ty.bool]) mk' => ms = mk')
                        (fun _ ⟨known', ⟨⟩⟩ mk' hmk' => by
                          subst mk'
                          refine wp_join_group (fun (_ : Tup Val [Ty.bool, i32]) mk'' => ms = mk'')
                            (fun _ ⟨known'', _j2, ⟨⟩⟩ mk'' hmk'' => by
                              subst mk''
                              have hm := hms_s (); clear hms_s
                              have hms_orig : Unit → _ := fun _ => hm
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact hrec (3 * (64 - nexpV.toNat) + (spV - 1).toNat)
                                      (spV - 1, nmV, nexpV, ⟨⟩) ms (by omega)
                                      ⟨by omega, hnm_le, hnexp_le, rfl, stkN, stkP, memoN, memoV,
                                        hsn, hsp, hmn, hmv, hmemo, hms_orig ()⟩
                                · ftactic =>
                                    exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
                                      (fun h => by cases h) (hms_orig ())
                                · ftactic =>
                                    exact hQ false 0#64 stkN stkP memoN memoV ms hsn hsp hmn hmv
                                      (fun h => by cases h) (hms_orig ())
                                · ftactic =>
                                    have hnd_gt : g.I < nd.toNat := by
                                      rw [← hI_eq]; dsimp only [nd]; c0_omega
                                    have hnd_le : nd.toNat ≤ g.M := by
                                      rw [← hM_eq]; dsimp only [nd]; c0_omega
                                    have hidx_lt : nd.toNat < aig.length := by
                                      rw [ha.aig_len]; have := ha.m_eq; omega
                                    sym => fsteps_nogrp; ftactic =>
                                      let ent := aig[nd.toNat]'hidx_lt
                                      change wp (rs := [.bool, i64]) Γ Q X
                                        (ttsimAfterEntry cx nleaf all s.stk_n s.stk_p
                                          s.memo_n s.memo_v (Jw, ()) spV nmV nexpV nd
                                          _j2 ((ent &&& 0xFFFFFFFF#64).setWidth 32)
                                          ((ent >>> 32).setWidth 32)) ms
                                      exact ar_ttsim_after_entry ha hnl
                                        hsn_len hsp_len hmn_len hmv_len hsn hsp hmn hmv
                                        hsp_pos hsp_le hnm_le hnexp_le hnd_gt hnd_le
                                        (getElem_eq_getD 0#64 hidx_lt rfl)
                                        (aigLo32_mask ent) (aigHi32_shr ent) hmemo (hms_orig ()) hQ
                                        (fun n' ys m2 hlt hys =>
                                          hrec n' ys m2 (by rw [hrem_eq]; exact hlt) hys))
                            (fun _Jm _hJm => by
                              sym =>
                                fsteps_nogrp
                                · ftactic => rfl
                                · ftactic =>
                                    refine wp_loop_group (fun remm ⟨knm, jm, ⟨⟩⟩ mm =>
                                        jm.toNat ≤ nmV.toNat ∧ remm = nmV.toNat - jm.toNat ∧
                                        ms = mm) ?_ ?_
                                    · rintro Jm2 remm ⟨knm, jm, ⟨⟩⟩ mm hrecm2 ⟨hjm_le, _, rfl⟩
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hjm_lt : jm.toNat < nmV.toNat := by c0_omega
                                            have hjmp1 :=
                                              bv32_add1_toNat (by omega : jm.toNat + 1 < 2 ^ 32)
                                            have hmn_j : jm.toNat < memoN.length := by omega
                                            refine wp_join_group (fun ⟨_kn', ⟨⟩⟩ mm' => ms = mm')
                                              (fun _ ⟨kn', ⟨⟩⟩ mm' hmm' => by
                                                subst mm'; sym => fsteps; ftactic =>
                                                  exact hrecm2 (nmV.toNat - (jm + 1).toNat)
                                                    (kn', jm + 1, ⟨⟩) ms (by omega)
                                                    ⟨by omega, rfl, rfl⟩)
                                              (fun _Jj3 _hJj3 => by
                                                have hms := hms_s ()
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => rfl
                                                  · ftactic => rfl)
                                        · ftactic => rfl
                                    · intro Jm2 hJm2; sym => fsteps; tactic =>
                                        exact hJm2 nmV.toNat (known', 0#32, ⟨⟩) ms
                                          ⟨Nat.zero_le _, rfl, rfl⟩))
                        (fun _J0 _hJ0 => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => rfl
                            · ftactic => rfl
                            · ftactic => rfl)
              · intro Jk hJk; sym => fsteps; tactic =>
                  exact hJk nleaf.toNat (false, 0#32, ⟨⟩) ms ⟨Nat.zero_le _, rfl, rfl⟩
        · ftactic =>
            have hms := hms_s (); clear hms_s
            change wp Γ Q X (ttsimExit cx lit nleaf all s.memo_n s.memo_v nmV) ms
            exact ar_ttsim_exit hnl hmn_len hmv_len hsn hsp hmn hmv hnm_le hmemo hms hQ
    · intro Jw hJw; sym => fsteps; ftactic =>
        refine hJw (3 * 64 + 1) (1#32, 0#32, 0#32, ⟨⟩) _
          ⟨by decide, by decide, by decide, rfl,
           stkN0.set 0 (lit >>> 1), stkP0.set 0 0, memoN0, memoV0,
           by simp, by simp, rfl, rfl,
           fun _ _ _ _ _ _ hk => absurd hk (Nat.not_lt_zero _), ?_⟩
        rename_i hm_s; (iterate 2 fold_pk at hm_s)
        have hls : ArCtxLengthsOk s := by
          obtain ⟨_, _, _, _, hctx, _⟩ := sep_iff.mp (by fperm hm : (arCtxMem cx s ⋆ _) _)
          exact (arCtxMem_to_bytes_rule _ _ _ hctx).1
        unfold aigArraysMem gateScratchMem arrayPad
        rw [arCtxMem_eq_bytes hls]; simp only [List.length_set]
        simp only [toArCtx_set_stk_n] at hm_s; fperm [arrayPad] hm_s

end LeanQbe.T.Examples.Arisca.Proofs.Driver
