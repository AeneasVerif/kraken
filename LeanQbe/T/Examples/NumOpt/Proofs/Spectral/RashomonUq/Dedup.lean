/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.RashomonUq.Dedup`: FrameCalc V2 WP Proof for `ruq_check_dedup`

Verifies `ruq_check_dedup(pool_buf, cert_buf)` against `ruqCheckDedupSpec` (`<= std3`, `0` sorry,
`0` maxHeartbeats) via `c0_subexpr!`-sliced loops (`dedupLoop2Sub`, `dedupLoop3Sub`,
`dedupLoop4Sub`):
1. Loop 1: `comp_id[0..p-1] < n_comps`.
2. Loop 2: dedup `rss > 0` finite, `k ≤ k_cap`, strictly sorted `< n_comps` compound sets, and
   strict adjacent shortlex order (`ShortlexLt`).
3. Loop 3: every pool entry `a` has positive finite `rss`, valid support `< p`, exact bitmask
   compound-set match `csetOf = dCset (map_idx[a])`, and `dedup_rss[ma] ≤ pool_rss[a]`.
4. Loop 4: every dedup model `m` is witnessed by `rep_idx[m] < n_pool`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Dedup

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Src.Spectral.RashomonUq
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Helpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Offset, List-Index, & Bitmask Helpers -/

private structure DedupCtx (pws cws : List (BitVec 64)) where
  pBV : BitVec 64
  ncBV : BitVec 64
  npBV : BitVec 64
  kcBV : BitVec 64
  mBV : BitVec 64
  prssOff : BitVec 64
  pkOff : BitVec 64
  psuppOff : BitVec 64
  repOff : BitVec 64
  drssOff : BitVec 64
  dkOff : BitVec 64
  dcsetOff : BitVec 64
  hpEq : pBV = pws.getD 3 0#64
  hncEq : ncBV = pws.getD 4 0#64
  hnpEq : npBV = pws.getD 5 0#64
  hkcEq : kcBV = pws.getD 6 0#64
  hmEq : mBV = cws.getD 2 0#64
  hprss : prssOff.toNat = ruqPoolHdrWords + pBV.toNat
  hpk : pkOff.toNat = ruqPoolHdrWords + pBV.toNat + npBV.toNat
  hpsupp : psuppOff.toNat = ruqPoolHdrWords + pBV.toNat + npBV.toNat + npBV.toNat
  hrep : repOff.toNat = ruqCertHdrWords + npBV.toNat
  hdrss : drssOff.toNat = ruqCertHdrWords + npBV.toNat + mBV.toNat
  hdk : dkOff.toNat = ruqCertHdrWords + npBV.toNat + mBV.toNat + mBV.toNat
  hdcset : dcsetOff.toNat = ruqCertHdrWords + npBV.toNat + mBV.toNat + mBV.toNat + mBV.toNat
  hpLen : pws.length =
    ruqPoolHdrWords + pBV.toNat + npBV.toNat * (2 + kcBV.toNat)
  hcLen : cws.length =
    ruqCertHdrWords + npBV.toNat + mBV.toNat * (3 + kcBV.toNat)
  hp1 : 1 ≤ pBV.toNat
  hpM : pBV.toNat ≤ ruqMaxComps
  hnc1 : 1 ≤ ncBV.toNat
  hncM : ncBV.toNat ≤ ruqMaxComps
  hnp1 : 1 ≤ npBV.toNat
  hnpM : npBV.toNat ≤ ruqMaxPool
  hkcM : kcBV.toNat ≤ ruqMaxK
  hm1 : 1 ≤ mBV.toNat
  hmNP : mBV.toNat ≤ npBV.toNat

private theorem bv_add_toNat_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + (1 : BitVec 64)).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem list_getElem_eq_getD (l : List (BitVec 64)) {i : Nat} (hi : i < l.length) :
    l[i]'hi = l.getD i 0#64 := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_getElem_eq_getD_eq (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (heq : i = j) : l[i]'hi = l.getD j 0#64 := by
  subst heq; exact list_getElem_eq_getD l hi

private theorem map_range_getD (f : Nat → Nat) (k i : Nat) (hi : i < k) :
    ((List.range k).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem mem_map_range_iff (f : Nat → Nat) (k x : Nat) :
    x ∈ (List.range k).map f ↔ ∃ i < k, f i = x := by
  simp only [List.mem_map, List.mem_range]

private theorem mul_le_prod {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : a * b ≤ c * d :=
  Nat.le_trans (Nat.mul_le_mul_right b h1) (Nat.mul_le_mul_left c h2)

private theorem pool_supp_idx_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {a i : Nat} (ha : a < ctx.npBV.toNat) (hi : i < ctx.kcBV.toNat) :
    ctx.psuppOff.toNat + a * ctx.kcBV.toNat + i < pws.length := by
  have h1 : a * ctx.kcBV.toNat + i < ctx.npBV.toNat * ctx.kcBV.toNat := by
    have hmul : (a + 1) * ctx.kcBV.toNat ≤ ctx.npBV.toNat * ctx.kcBV.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hlen := ctx.hpLen; have hps := ctx.hpsupp
  rw [Nat.mul_add] at hlen; omega

private theorem cert_cset_idx_lt {pws cws : List (BitVec 64)} (ctx : DedupCtx pws cws)
    {m t : Nat} (hm : m < ctx.mBV.toNat) (ht : t < ctx.kcBV.toNat) :
    ctx.dcsetOff.toNat + m * ctx.kcBV.toNat + t < cws.length := by
  have h1 : m * ctx.kcBV.toNat + t < ctx.mBV.toNat * ctx.kcBV.toNat := by
    have hmul : (m + 1) * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hlen := ctx.hcLen; have hdc := ctx.hdcset
  rw [Nat.mul_add] at hlen; omega

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for `ruq_check_dedup` -/

private c0_subexpr! dedupLoop2Sub from ruq_check_dedup_body at
  [to_loop 1, to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! dedupLoop2M0Sub from dedupLoop2Sub at
  [to_group 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! dedupLoop3Sub from dedupLoop2Sub at
  [to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! dedupLoop4Sub from dedupLoop3Sub at
  [to_group 1, body 0, to_jnz 1, jnzF]

/-! ## 3. Phase 4: Representative Witness Loop (`dedupLoop4Sub`) -/

private theorem dedup_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {poolPtr certPtr : BitVec 64} {pws cws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : DedupCtx pws cws)
    (hm : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem)
    (hP1 : ∀ j : Fin ctx.pBV.toNat,
      (pws.getD (ruqPoolHdrWords + j.val) 0#64).toNat < ctx.ncBV.toNat)
    (hP2 : ∀ m < ctx.mBV.toNat,
      f64IsFinite (cws.getD (ctx.drssOff.toNat + m) 0#64) = true ∧
      (0 : Rat) < f64ValRat (cws.getD (ctx.drssOff.toNat + m) 0#64) ∧
      (cws.getD (ctx.dkOff.toNat + m) 0#64).toNat ≤ ctx.kcBV.toNat ∧
      let dcs := (List.range (cws.getD (ctx.dkOff.toNat + m) 0#64).toNat).map fun t =>
        (cws.getD (ctx.dcsetOff.toNat + m * ctx.kcBV.toNat + t) 0#64).toNat
      StrictlySorted dcs ∧ ∀ c ∈ dcs, c < ctx.ncBV.toNat)
    (hP2s : ∀ m : Nat, m + 1 < ctx.mBV.toNat →
      let dcs (k : Nat) := (List.range (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat).map fun t =>
        (cws.getD (ctx.dcsetOff.toNat + k * ctx.kcBV.toNat + t) 0#64).toNat
      ShortlexLt (dcs m) (dcs (m + 1)))
    (hP3 : ∀ a < ctx.npBV.toNat,
      f64IsFinite (pws.getD (ctx.prssOff.toNat + a) 0#64) = true ∧
      (0 : Rat) < f64ValRat (pws.getD (ctx.prssOff.toNat + a) 0#64) ∧
      (pws.getD (ctx.pkOff.toNat + a) 0#64).toNat ≤ ctx.kcBV.toNat ∧
      (∀ i < (pws.getD (ctx.pkOff.toNat + a) 0#64).toNat,
        (pws.getD (ctx.psuppOff.toNat + a * ctx.kcBV.toNat + i) 0#64).toNat < ctx.pBV.toNat) ∧
      let ma := (cws.getD (ruqCertHdrWords + a) 0#64).toNat
      ma < ctx.mBV.toNat ∧
      f64ValRat (cws.getD (ctx.drssOff.toNat + ma) 0#64) ≤
        f64ValRat (pws.getD (ctx.prssOff.toNat + a) 0#64) ∧
      csetOf ctx.ncBV.toNat (fun j : Fin ctx.pBV.toNat =>
          (pws.getD (ruqPoolHdrWords + j.val) 0#64).toNat)
        ((List.range (pws.getD (ctx.pkOff.toNat + a) 0#64).toNat).map fun i =>
          (pws.getD (ctx.psuppOff.toNat + a * ctx.kcBV.toNat + i) 0#64).toNat) =
        (List.range (cws.getD (ctx.dkOff.toNat + ma) 0#64).toNat).map fun t =>
          (cws.getD (ctx.dcsetOff.toNat + ma * ctx.kcBV.toNat + t) 0#64).toNat)
    (hPost : ∀ ok : Bool, (ok = true → DedupValid pws cws) → Q (ok, ()) mem) :
    wp Γ Q X (dedupLoop4Sub poolPtr certPtr ctx.npBV ctx.mBV ctx.prssOff ctx.repOff ctx.drssOff)
      mem := by
  have hFail : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
  have hplen := ctx.hpLen; have hclen := ctx.hcLen
  have hprss := ctx.hprss; have hrep := ctx.hrep; have hdrss := ctx.hdrss
  have hnpM := ctx.hnpM; have hmNP := ctx.hmNP; have hpM := ctx.hpM; have hkcM := ctx.hkcM
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hplenLo : ruqPoolHdrWords + ctx.pBV.toNat + 2 * ctx.npBV.toNat ≤ pws.length := by
    have := Nat.mul_le_mul_left ctx.npBV.toNat (show 2 ≤ 2 + ctx.kcBV.toNat by omega); omega
  have hclenLo : ruqCertHdrWords + ctx.npBV.toNat + 3 * ctx.mBV.toNat ≤ cws.length := by
    have := Nat.mul_le_mul_left ctx.mBV.toNat (show 3 ≤ 3 + ctx.kcBV.toNat by omega); omega
  unfold ruqPoolHdrWords ruqCertHdrWords ruqMaxComps ruqMaxPool ruqMaxK at *
  unfold dedupLoop4Sub
  refine wp_loop_inv_same (ts := [i64])
    (fun (m, ()) => m.toNat ≤ ctx.mBV.toNat ∧
      ∀ k < m.toNat,
        let rep := (cws.getD (ctx.repOff.toNat + k) 0#64).toNat
        rep < ctx.npBV.toNat ∧ (cws.getD (8 + rep) 0#64).toNat = k ∧
        cws.getD (ctx.drssOff.toNat + k) 0#64 = pws.getD (ctx.prssOff.toNat + rep) 0#64)
    (fun (m, ()) => ctx.mBV.toNat - m.toNat)
    (fun J hJ => ?_) (fun J (m, ()) hinv ih => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
  · rcases hinv with ⟨hmLe, hSoFar⟩
    by_cases hmDone : ctx.mBV.toNat ≤ m.toNat
    · have hmEqN : m.toNat = ctx.mBV.toNat := by omega
      sym =>
        fsteps
        tactic =>
          rw [hmEqN] at hSoFar
          refine hPost true fun _ => ?_
          unfold DedupValid
          rw [← ctx.hpEq, ← ctx.hncEq, ← ctx.hnpEq, ← ctx.hkcEq, ← ctx.hmEq]
          dsimp only
          rw [← ctx.hdcset, ← ctx.hdk, ← ctx.hdrss, ← ctx.hrep, ← ctx.hpsupp, ← ctx.hpk,
            ← ctx.hprss]
          exact ⟨hP1, hP2, hP2s, hP3, hSoFar⟩
    · have hmLt : m.toNat < ctx.mBV.toNat := by omega
      sym =>
        fsteps
        · tactic => exact hFail
        · tactic => exact hFail
        · tactic => exact hFail
        · tactic => rw [bv_add1_toNat (by omega)]; omega
        · tactic =>
            have hm1 := bv_add1_toNat (a := m) (by omega)
            refine ⟨by rw [hm1]; omega, fun k hk => ?_⟩
            rw [hm1] at hk
            by_cases hkm : k = m.toNat
            · subst hkm
              have hrepLt : m.toNat + ctx.repOff.toNat < cws.length := by omega
              let rep := cws[m.toNat + ctx.repOff.toNat]'hrepLt
              have hrepNatLt : rep.toNat < ctx.npBV.toNat := by dsimp only [rep]; omega
              have hmapLt : rep.toNat + 8 < cws.length := by omega
              have hdrLt : m.toNat + ctx.drssOff.toNat < cws.length := by omega
              have hprLt : ctx.prssOff.toNat + rep.toNat < pws.length := by omega
              have hrepD : rep = cws.getD (ctx.repOff.toNat + m.toNat) 0#64 :=
                list_getElem_eq_getD_eq cws hrepLt (by omega)
              have hmapEq : cws[rep.toNat + 8]'hmapLt = m := by assumption
              have hmapD : cws.getD (8 + rep.toNat) 0#64 = m := by
                rw [← list_getElem_eq_getD_eq cws hmapLt (by omega)]; exact hmapEq
              have hrssEq : cws[m.toNat + ctx.drssOff.toNat]'hdrLt =
                  pws[ctx.prssOff.toNat + rep.toNat]'hprLt := by assumption
              have hrssD : cws.getD (ctx.drssOff.toNat + m.toNat) 0#64 =
                  pws.getD (ctx.prssOff.toNat + rep.toNat) 0#64 := by
                rw [← list_getElem_eq_getD_eq cws hdrLt (by omega),
                  ← list_getElem_eq_getD pws hprLt]; exact hrssEq
              rw [← hrepD]
              exact ⟨hrepNatLt, by rw [hmapD], hrssD⟩
            · exact hSoFar k (by omega)

/-! ## 4. Phase 3: Pool Bitmask Set-Equality Loop (`dedupLoop3Sub`) -/

private theorem dedup_loop3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {poolPtr certPtr : BitVec 64} {pws cws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : DedupCtx pws cws)
    (hm : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem)
    (hP1 : ∀ j : Fin ctx.pBV.toNat,
      (pws.getD (ruqPoolHdrWords + j.val) 0#64).toNat < ctx.ncBV.toNat)
    (hP2 : ∀ m < ctx.mBV.toNat,
      f64IsFinite (cws.getD (ctx.drssOff.toNat + m) 0#64) = true ∧
      (0 : Rat) < f64ValRat (cws.getD (ctx.drssOff.toNat + m) 0#64) ∧
      (cws.getD (ctx.dkOff.toNat + m) 0#64).toNat ≤ ctx.kcBV.toNat ∧
      let dcs := (List.range (cws.getD (ctx.dkOff.toNat + m) 0#64).toNat).map fun t =>
        (cws.getD (ctx.dcsetOff.toNat + m * ctx.kcBV.toNat + t) 0#64).toNat
      StrictlySorted dcs ∧ ∀ c ∈ dcs, c < ctx.ncBV.toNat)
    (hP2s : ∀ m : Nat, m + 1 < ctx.mBV.toNat →
      let dcs (k : Nat) := (List.range (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat).map fun t =>
        (cws.getD (ctx.dcsetOff.toNat + k * ctx.kcBV.toNat + t) 0#64).toNat
      ShortlexLt (dcs m) (dcs (m + 1)))
    (hPost : ∀ ok : Bool, (ok = true → DedupValid pws cws) → Q (ok, ()) mem) :
    wp Γ Q X (dedupLoop3Sub poolPtr certPtr ctx.pBV ctx.npBV ctx.kcBV ctx.mBV ctx.prssOff
      ctx.pkOff ctx.psuppOff ctx.repOff ctx.drssOff ctx.dkOff ctx.dcsetOff) mem := by
  have hFail : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
  have hplen := ctx.hpLen; have hclen := ctx.hcLen
  have hprss := ctx.hprss; have hpk := ctx.hpk; have hpsupp := ctx.hpsupp
  have hrep := ctx.hrep; have hdrss := ctx.hdrss; have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hpM := ctx.hpM; have hnpM := ctx.hnpM; have hkcM := ctx.hkcM; have hmNP := ctx.hmNP
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hplenLo : ruqPoolHdrWords + ctx.pBV.toNat + 2 * ctx.npBV.toNat ≤ pws.length := by
    have := Nat.mul_le_mul_left ctx.npBV.toNat (show 2 ≤ 2 + ctx.kcBV.toNat by omega); omega
  have hclenLo : ruqCertHdrWords + ctx.npBV.toNat + 3 * ctx.mBV.toNat ≤ cws.length := by
    have := Nat.mul_le_mul_left ctx.mBV.toNat (show 3 ≤ 3 + ctx.kcBV.toNat by omega); omega
  unfold ruqPoolHdrWords ruqCertHdrWords ruqMaxComps ruqMaxPool ruqMaxK at *
  let compId : Fin ctx.pBV.toNat → Nat := fun j => (pws.getD (12 + j.val) 0#64).toNat
  unfold dedupLoop3Sub
  refine wp_loop_inv_same (ts := [i64])
    (fun (a, ()) => a.toNat ≤ ctx.npBV.toNat ∧
      ∀ b < a.toNat,
        f64IsFinite (pws.getD (ctx.prssOff.toNat + b) 0#64) = true ∧
        (0 : Rat) < f64ValRat (pws.getD (ctx.prssOff.toNat + b) 0#64) ∧
        (pws.getD (ctx.pkOff.toNat + b) 0#64).toNat ≤ ctx.kcBV.toNat ∧
        (∀ i < (pws.getD (ctx.pkOff.toNat + b) 0#64).toNat,
          (pws.getD (ctx.psuppOff.toNat + b * ctx.kcBV.toNat + i) 0#64).toNat < ctx.pBV.toNat) ∧
        let ma := (cws.getD (8 + b) 0#64).toNat
        ma < ctx.mBV.toNat ∧
        f64ValRat (cws.getD (ctx.drssOff.toNat + ma) 0#64) ≤
          f64ValRat (pws.getD (ctx.prssOff.toNat + b) 0#64) ∧
        csetOf ctx.ncBV.toNat compId
          ((List.range (pws.getD (ctx.pkOff.toNat + b) 0#64).toNat).map fun i =>
            (pws.getD (ctx.psuppOff.toNat + b * ctx.kcBV.toNat + i) 0#64).toNat) =
          (List.range (cws.getD (ctx.dkOff.toNat + ma) 0#64).toNat).map fun t =>
            (cws.getD (ctx.dcsetOff.toNat + ma * ctx.kcBV.toNat + t) 0#64).toNat)
    (fun (a, ()) => ctx.npBV.toNat - a.toNat)
    (fun J hJ => ?_) (fun J (a, ()) hinv ih => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
  · rcases hinv with ⟨haLe, hSoFar⟩
    by_cases haDone : ctx.npBV.toNat ≤ a.toNat
    · have haEq : a.toNat = ctx.npBV.toNat := by omega
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [haEq] at hSoFar
          exact dedup_loop4_wp ctx hm hP1 hP2 hP2s hSoFar hPost
    · have haLt : a.toNat < ctx.npBV.toNat := by omega
      have hprLt : a.toNat + ctx.prssOff.toNat < pws.length := by omega
      have hpkLt : a.toNat + ctx.pkOff.toNat < pws.length := by omega
      have hmapLt : a.toNat + 8 < cws.length := by omega
      sym =>
        fsteps_nogrp
        · tactic => exact hFail
        · tactic => exact hFail
        · ftactic =>
            let ra := pws[a.toNat + ctx.prssOff.toNat]'hprLt
            let ka := pws[a.toNat + ctx.pkOff.toNat]'hpkLt
            let ma := cws[a.toNat + 8]'hmapLt
            have hraF : f64IsFinite ra = true := (f64IsFinite_iff_expMask ra).mpr (by assumption)
            have hraPos : 0 < f64ValRat ra := (fcmpLeaf_gt_zero_iff hraF).mp (by assumption)
            have hkaLe : ka.toNat ≤ ctx.kcBV.toNat := by dsimp only [ka]; omega
            have hmaLt : ma.toNat < ctx.mBV.toNat := by dsimp only [ma]; omega
            have hdrLt : ctx.drssOff.toNat + ma.toNat < cws.length := by omega
            have hdkLt : ctx.dkOff.toNat + ma.toNat < cws.length := by omega
            let rma := cws[ctx.drssOff.toNat + ma.toNat]'hdrLt
            let kma := cws[ctx.dkOff.toNat + ma.toNat]'hdkLt
            have hrmaF : f64IsFinite rma = true := by
              have h := (hP2 ma.toNat hmaLt).1
              rwa [← list_getElem_eq_getD cws hdrLt] at h
            have hrmaLe : f64ValRat rma ≤ f64ValRat ra :=
              (fcmpLeaf_eq_rat_le hrmaF hraF).mp (by assumption)
            have hkmaLe : kma.toNat ≤ ctx.kcBV.toNat := by
              have h := (hP2 ma.toNat hmaLt).2.2.1
              rwa [← list_getElem_eq_getD cws hdkLt] at h
            let dcs := (List.range kma.toNat).map fun t =>
              (cws.getD (ctx.dcsetOff.toNat + ma.toNat * ctx.kcBV.toNat + t) 0#64).toNat
            refine wp_loop_inv_same (ts := [i64, i64])
              (fun (seen, i, ()) => i.toNat ≤ ka.toNat ∧
                (∀ r < i.toNat,
                  let f := (pws.getD (ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat + r)
                    0#64).toNat
                  ∃ hf : f < ctx.pBV.toNat, compId ⟨f, hf⟩ ∈ dcs) ∧
                (∀ t : Nat, seen.getLsbD t = true →
                  t < kma.toNat ∧
                  ∃ r < i.toNat,
                    let f := (pws.getD (ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat + r)
                      0#64).toNat
                    ∃ hf : f < ctx.pBV.toNat,
                      compId ⟨f, hf⟩ =
                        (cws.getD (ctx.dcsetOff.toNat + ma.toNat * ctx.kcBV.toNat + t) 0#64).toNat))
              (fun (_, i, ()) => ka.toNat - i.toNat)
              (fun Ji hJi => ?_) (fun Ji (seen, i, ()) hiInv ihI => ?_)
            · sym => fsteps; tactic =>
                exact ⟨Nat.zero_le _, fun _ h => by simp at h, fun t ht => by
                  change (0#64 : BitVec 64).getLsbD t = true at ht
                  rw [BitVec.getLsbD_zero] at ht; cases ht⟩
            · rcases hiInv with ⟨hiLe, hSubSoFar, hSeenSoFar⟩
              by_cases hiDone : ka.toNat ≤ i.toNat
              · have hiEq : i.toNat = ka.toNat := by omega
                sym =>
                  fsteps
                  · tactic => exact hFail
                  · tactic => rw [bv_add1_toNat (by omega)]; omega
                  · tactic =>
                      have ha1 := bv_add1_toNat (a := a) (by omega)
                      have hseenEq : seen = ((1#64 <<< kma) - 1#64) := by assumption
                      have hdcsProps := hP2 ma.toNat hmaLt
                      have hkmaD : (cws.getD (ctx.dkOff.toNat + ma.toNat) 0#64).toNat =
                          kma.toNat := by
                        dsimp only [kma]; rw [list_getElem_eq_getD cws hdkLt]
                      have hkaD : (pws.getD (ctx.pkOff.toNat + a.toNat) 0#64).toNat = ka.toNat := by
                        dsimp only [ka]
                        rw [list_getElem_eq_getD_eq pws hpkLt (j := ctx.pkOff.toNat + a.toNat)
                          (by omega)]
                      have hmaD : (cws.getD (8 + a.toNat) 0#64).toNat = ma.toNat := by
                        dsimp only [ma]
                        rw [list_getElem_eq_getD_eq cws hmapLt (j := 8 + a.toNat) (by omega)]
                      have hsort : StrictlySorted dcs := by
                        have h := hdcsProps.2.2.2.1; simpa only [hkmaD] using h
                      have hbnd : ∀ c ∈ dcs, c < ctx.ncBV.toNat := by
                        have h := hdcsProps.2.2.2.2; simpa only [hkmaD] using h
                      let pSuppA := (List.range ka.toNat).map fun r =>
                        (pws.getD (ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat + r) 0#64).toNat
                      have hcsetEq : dcs = csetOf ctx.ncBV.toNat compId pSuppA := by
                        refine eq_csetOf_of_strictlySorted_mem hsort hbnd ?_ ?_
                        · intro j hj; rw [mem_map_range_iff] at hj
                          obtain ⟨r, hrLt, rfl⟩ := hj; exact hSubSoFar r (by omega)
                        · intro c hc; rw [mem_map_range_iff] at hc
                          obtain ⟨t, htLt, rfl⟩ := hc
                          have hbit : seen.getLsbD t = true := by
                            rw [hseenEq]; exact bitmask_full_getLsbD (by omega) htLt
                          obtain ⟨_, r, hrLt, hf, hEq⟩ := hSeenSoFar t hbit
                          exact ⟨_, (mem_map_range_iff _ _ _).mpr ⟨r, by omega, rfl⟩, hf, hEq⟩
                      refine ⟨by rw [ha1]; omega, fun b hb => ?_⟩
                      rw [ha1] at hb
                      by_cases hba : b = a.toNat
                      · subst hba
                        have hraD : pws.getD (ctx.prssOff.toNat + a.toNat) 0#64 = ra := by
                          dsimp only [ra]
                          rw [list_getElem_eq_getD_eq pws hprLt (j := ctx.prssOff.toNat + a.toNat)
                            (by omega)]
                        have hrmaD : cws.getD (ctx.drssOff.toNat + ma.toNat) 0#64 = rma := by
                          dsimp only [rma]; rw [list_getElem_eq_getD cws hdrLt]
                        rw [hraD, hkaD, hmaD, hrmaD]
                        refine ⟨hraF, hraPos, hkaLe, fun r hr => (hSubSoFar r (by omega)).1,
                          hmaLt, hrmaLe, ?_⟩
                        simpa only [hkmaD] using hcsetEq.symm
                      · exact hSoFar b (by omega)
              · have hiLt : i.toNat < ka.toNat := by omega
                have hpsLt : ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat + i.toNat <
                    pws.length := pool_supp_idx_lt ctx haLt (by omega)
                have hpsMulBd : a.toNat * ctx.kcBV.toNat ≤ ctx.npBV.toNat * ctx.kcBV.toNat :=
                  Nat.mul_le_mul_right _ (Nat.le_of_lt haLt)
                sym =>
                  fsteps_nogrp
                  · tactic => exact hFail
                  · ftactic =>
                      have hpsLt2 : i.toNat + ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat <
                          pws.length := by omega
                      let feat :=
                        pws[i.toNat + ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat]'hpsLt2
                      have hfeatLt : feat.toNat < ctx.pBV.toNat := by dsimp only [feat]; omega
                      have hcidLt : feat.toNat + 12 < pws.length := by omega
                      let cid := pws[feat.toNat + 12]'hcidLt
                      have hfeatD : (pws.getD (ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat +
                          i.toNat) 0#64).toNat = feat.toNat := by
                        dsimp only [feat]
                        rw [list_getElem_eq_getD_eq pws hpsLt2
                          (j := ctx.psuppOff.toNat + a.toNat * ctx.kcBV.toNat + i.toNat) (by omega)]
                      have hcidD : compId ⟨feat.toNat, hfeatLt⟩ = cid.toNat := by
                        dsimp only [compId, cid]
                        rw [list_getElem_eq_getD_eq pws hcidLt (j := 12 + feat.toNat) (by omega)]
                      refine wp_join_let _ _ (fun (seen', _, found, ()) m' =>
                        m' = mem ∧ (found = true →
                          cid.toNat ∈ dcs ∧
                          ∀ t : Nat, seen'.getLsbD t = true →
                            t < kma.toNat ∧
                            ∃ r < i.toNat + 1,
                              let f := (pws.getD (ctx.psuppOff.toNat +
                                a.toNat * ctx.kcBV.toNat + r) 0#64).toNat
                              ∃ hf : f < ctx.pBV.toNat,
                                compId ⟨f, hf⟩ =
                                  (cws.getD (ctx.dcsetOff.toNat + ma.toNat * ctx.kcBV.toNat + t)
                                    0#64).toNat)) ?_ ?_
                      · intro JsBrk hJsBrk
                        refine wp_loop_inv_same (ts := [i64])
                          (fun (t, ()) => t.toNat ≤ kma.toNat)
                          (fun (t, ()) => kma.toNat - t.toNat)
                          (fun Jt hJt => ?_) (fun Jt (t, ()) htLe ihT => ?_)
                        · sym => fsteps; tactic => exact Nat.zero_le _
                        · by_cases htDone : kma.toNat ≤ t.toNat
                          · sym => fsteps; tactic =>
                              exact hJsBrk _ mem ⟨rfl, fun h => Bool.noConfusion h⟩
                          · have htLt : t.toNat < kma.toNat := by omega
                            have hdcLt : ctx.dcsetOff.toNat + ma.toNat * ctx.kcBV.toNat + t.toNat <
                                cws.length := cert_cset_idx_lt ctx hmaLt (by omega)
                            have hdcMulBd : ma.toNat * ctx.kcBV.toNat ≤
                                ctx.mBV.toNat * ctx.kcBV.toNat :=
                              Nat.mul_le_mul_right _ (Nat.le_of_lt hmaLt)
                            sym =>
                              fsteps
                              · tactic =>
                                  have hdcLt2 : t.toNat + ctx.dcsetOff.toNat +
                                      ctx.kcBV.toNat * ma.toNat < cws.length := by
                                    rw [Nat.mul_comm]; omega
                                  have heq : cws[t.toNat + ctx.dcsetOff.toNat +
                                      ctx.kcBV.toNat * ma.toNat]'hdcLt2 = cid := by assumption
                                  have heqD : (cws.getD (ctx.dcsetOff.toNat +
                                      ma.toNat * ctx.kcBV.toNat + t.toNat) 0#64).toNat =
                                      cid.toNat := by
                                    rw [← list_getElem_eq_getD_eq cws hdcLt2
                                      (j := ctx.dcsetOff.toNat + ma.toNat * ctx.kcBV.toNat +
                                        t.toNat) (by rw [Nat.mul_comm]; omega), heq]
                                  refine hJsBrk _ mem ⟨rfl, fun _ => ⟨?_, ?_⟩⟩
                                  · rw [mem_map_range_iff]; exact ⟨t.toNat, htLt, heqD⟩
                                  · intro u hu
                                    have hu' := bitmask_or_bit_getLsbD
                                      (seen := seen) (tBV := t) (by omega) (i := u)
                                    rw [Nat.mod_eq_of_lt (by omega : t.toNat < 64)] at hu
                                    change (seen ||| (1#64 <<< t)).getLsbD u = true at hu
                                    rw [hu', Bool.or_eq_true, decide_eq_true_eq] at hu
                                    rcases hu with hs | rfl
                                    · obtain ⟨huLt, r, hrLt, hf, hEq⟩ := hSeenSoFar u hs
                                      exact ⟨huLt, r, by omega, hf, hEq⟩
                                    · refine ⟨htLt, i.toNat, by omega, ?_, ?_⟩
                                      · rw [hfeatD]; exact hfeatLt
                                      · simp only [hfeatD]; rw [hcidD, heqD]
                              · tactic => rw [bv_add1_toNat (by omega)]; omega
                              · tactic => rw [bv_add1_toNat (by omega)]; omega
                      rintro ⟨seen', _, found, ⟨⟩⟩ m' ⟨hm', hBrk⟩; subst m'
                      sym =>
                        fsteps
                        · tactic => rw [bv_add1_toNat (by omega)]; omega
                        · tactic =>
                            have hi1 := bv_add1_toNat (a := i) (by omega)
                            obtain ⟨hcidMem, hSeenNew⟩ := hBrk (by assumption)
                            refine ⟨by rw [hi1]; omega, fun r hr => ?_, fun t ht => ?_⟩
                            · rw [hi1] at hr
                              by_cases hri : r = i.toNat
                              · subst hri; refine ⟨by rw [hfeatD]; exact hfeatLt, ?_⟩
                                simp only [hfeatD]; rwa [hcidD]
                              · exact hSubSoFar r (by omega)
                            · rw [hi1]; exact hSeenNew t ht
                        · tactic => exact hFail
        · tactic => exact hFail
        · tactic => exact hFail
        · tactic => exact hFail

/-! ## 5. Phase 2a & 2b: Shortlex Order Check (`dedupLoop2M0Sub`) & Dedup Loop (`dedupLoop2Sub`) -/

private theorem dedup_loop2_m0_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {poolPtr certPtr m km : BitVec 64} {pws cws : List (BitVec 64)}
    {R : Mem 64 → Prop} {mem : Mem 64} {J : Cont [i64]}
    (ctx : DedupCtx pws cws)
    (hm : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem)
    (hmLt : m.toNat < ctx.mBV.toNat) (hkmLe : km.toNat ≤ ctx.kcBV.toNat)
    (hkmD : (cws.getD (ctx.dkOff.toNat + m.toNat) 0#64).toNat = km.toNat)
    (_hkmEqCws : km = cws[m.toNat + ctx.dkOff.toNat]'(by
      have hcl := ctx.hcLen; have hdk := ctx.hdk
      have := Nat.mul_le_mul_left ctx.mBV.toNat (show 3 ≤ 3 + ctx.kcBV.toNat by omega)
      unfold ruqCertHdrWords at hcl hdk; omega))
    (hFail : Q (false, ()) mem)
    (hNext : (0 < m.toNat →
      let dcs (k : Nat) := (List.range (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat).map fun t =>
        (cws.getD (ctx.dcsetOff.toNat + k * ctx.kcBV.toNat + t) 0#64).toNat
      ShortlexLt (dcs (m.toNat - 1)) (dcs m.toNat)) →
      J (m + (1 : BitVec 64), ()) mem) :
    wp Γ Q X (dedupLoop2M0Sub certPtr ctx.kcBV ctx.dkOff ctx.dcsetOff (J, ()) m km) mem := by
  have hclen := ctx.hcLen; have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hnpM := ctx.hnpM; have hkcM := ctx.hkcM; have hmNP := ctx.hmNP
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hclenLo : ruqCertHdrWords + ctx.npBV.toNat + 3 * ctx.mBV.toNat ≤ cws.length := by
    have := Nat.mul_le_mul_left ctx.mBV.toNat (show 3 ≤ 3 + ctx.kcBV.toNat by omega); omega
  unfold ruqCertHdrWords ruqMaxPool ruqMaxK at *
  let dcs (k : Nat) : List Nat :=
    (List.range (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat).map fun t =>
      (cws.getD (ctx.dcsetOff.toNat + k * ctx.kcBV.toNat + t) 0#64).toNat
  unfold dedupLoop2M0Sub
  refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
    m' = mem ∧ (0 < m.toNat → ShortlexLt (dcs (m.toNat - 1)) (dcs m.toNat))) ?_ ?_
  · intro JsM hJsM
    by_cases hm0 : m.toNat = 0
    · sym => fsteps; tactic => exact hJsM () mem ⟨rfl, fun h => by omega⟩
    · have hmPos : 0 < m.toNat := by omega
      have hdkPLt : m.toNat + ctx.dkOff.toNat - 1 < cws.length := by omega
      have hmulPBd : (m.toNat - 1) * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      have hdcMulBd : m.toNat * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hmLt)
      have hmMulMax : ctx.mBV.toNat * ctx.kcBV.toNat ≤ 4096 * 63 := mul_le_prod (by omega) hkcM
      have hmDist : (m.toNat - 1) * ctx.kcBV.toNat =
          m.toNat * ctx.kcBV.toNat - ctx.kcBV.toNat := by rw [Nat.sub_mul, Nat.one_mul]
      have hkcGe : ctx.kcBV.toNat ≤ m.toNat * ctx.kcBV.toNat := by
        have := Nat.mul_le_mul_right ctx.kcBV.toNat hmPos; simpa using this
      sym =>
        fsteps_nogrp
        ftactic =>
            let kp := cws[m.toNat + ctx.dkOff.toNat - 1]'hdkPLt
            have hkpLe : kp.toNat ≤ km.toNat := by dsimp only [kp]; omega
            have hkpD : (cws.getD (ctx.dkOff.toNat + (m.toNat - 1)) 0#64).toNat = kp.toNat := by
              dsimp only [kp]
              rw [list_getElem_eq_getD_eq cws hdkPLt (j := ctx.dkOff.toNat + (m.toNat - 1))
                (by omega)]
            refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
              m' = mem ∧ ShortlexLt (dcs (m.toNat - 1)) (dcs m.toNat)) ?_ ?_
            · intro JsEq hJsEq
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hkpEq : kp = km := by assumption
                    have hkpEqN : kp.toNat = km.toNat := congrArg BitVec.toNat hkpEq
                    refine wp_join_let _ _ (fun (s, lt, ()) m' =>
                      m' = mem ∧ (lt = true →
                        s.toNat < km.toNat ∧
                        (∀ u < s.toNat,
                          (cws.getD (ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat + u)
                            0#64).toNat =
                          (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u)
                            0#64).toNat) ∧
                        (cws.getD (ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat + s.toNat)
                          0#64).toNat <
                        (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + s.toNat)
                          0#64).toNat)) ?_ ?_
                    · intro JsBrk hJsBrk
                      refine wp_loop_inv_same (ts := [i64])
                        (fun (s, ()) => s.toNat ≤ km.toNat ∧
                          ∀ u < s.toNat,
                            (cws.getD (ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat + u)
                              0#64).toNat =
                            (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u)
                              0#64).toNat)
                        (fun (s, ()) => km.toNat - s.toNat)
                        (fun Js hJs => ?_) (fun Js (s, ()) hsInv ihS => ?_)
                      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
                      · rcases hsInv with ⟨hsLe, hEqSoFar⟩
                        by_cases hsDone : km.toNat ≤ s.toNat
                        · sym => fsteps; tactic =>
                            exact hJsBrk _ mem ⟨rfl, fun h => Bool.noConfusion h⟩
                        · have hsLt : s.toNat < km.toNat := by omega
                          have hcpLt : ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat +
                              s.toNat < cws.length := cert_cset_idx_lt ctx (by omega) (by omega)
                          have hcmLt : ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + s.toNat <
                              cws.length := cert_cset_idx_lt ctx hmLt (by omega)
                          have hmSub1 : (m - (1 : BitVec 64)).toNat = m.toNat - 1 := by
                            rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
                            have := m.isLt; omega
                          have hmpMul : ((m - (1 : BitVec 64)) * ctx.kcBV).toNat =
                              (m.toNat - 1) * ctx.kcBV.toNat := by
                            rw [BitVec.toNat_mul, hmSub1, Nat.mod_eq_of_lt (by omega)]
                          have hcpIdx1 : (ctx.dcsetOff + (m - (1 : BitVec 64)) * ctx.kcBV).toNat =
                              ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat := by
                            rw [bv_add_toNat_small (by rw [hmpMul]; omega), hmpMul]
                          have hcpIdx :
                              (ctx.dcsetOff + (m - (1 : BitVec 64)) * ctx.kcBV + s).toNat =
                              ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat + s.toNat := by
                            rw [bv_add_toNat_small (by rw [hcpIdx1]; omega), hcpIdx1]
                          have hcpIdxLt :
                              (ctx.dcsetOff + (m - (1 : BitVec 64)) * ctx.kcBV + s).toNat <
                              cws.length := by rw [hcpIdx]; exact hcpLt
                          sym =>
                            fsteps
                            · tactic =>
                                refine hJsBrk _ mem ⟨rfl, fun hlt => ?_⟩
                                have hltN := of_decide_eq_true hlt
                                rw [list_getElem_eq_getD_eq cws _
                                    (j := ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat +
                                      s.toNat) (by omega),
                                  list_getElem_eq_getD_eq cws _
                                    (j := ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + s.toNat)
                                    (by omega)] at hltN
                                exact ⟨hsLt, hEqSoFar, hltN⟩
                            · tactic => rw [bv_add1_toNat (by omega)]; omega
                            · tactic =>
                                have hs1 := bv_add1_toNat (a := s) (by omega)
                                have hcmLt2 : s.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat < cws.length := by omega
                                have hcpLt3 : s.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat - ctx.kcBV.toNat < cws.length := by
                                  omega
                                have hEqS : cws[s.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat - ctx.kcBV.toNat]'hcpLt3 =
                                  cws[s.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat]'hcmLt2 := by assumption
                                refine ⟨by rw [hs1]; omega, fun u hu => ?_⟩
                                rw [hs1] at hu
                                by_cases hus : u = s.toNat
                                · subst hus
                                  rw [← list_getElem_eq_getD_eq cws hcpLt3
                                      (j := ctx.dcsetOff.toNat + (m.toNat - 1) * ctx.kcBV.toNat +
                                        s.toNat) (by omega),
                                    ← list_getElem_eq_getD_eq cws hcmLt2
                                      (j := ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + s.toNat)
                                      (by omega), hEqS]
                                · exact hEqSoFar u (by omega)
                    rintro ⟨s, lt, ⟨⟩⟩ m' ⟨hm', hBrk⟩; subst m'
                    sym =>
                      fsteps
                      · tactic =>
                          obtain ⟨hsLt, hEqPre, hLtS⟩ := hBrk (by assumption)
                          refine hJsEq () mem ⟨rfl, Or.inr ⟨?_, s.toNat, ?_, ?_, ?_⟩⟩
                          · dsimp only [dcs]
                            rw [List.length_map, List.length_map, List.length_range,
                              List.length_range, hkpD, hkmD, hkpEqN]
                          · dsimp only [dcs]
                            rw [List.length_map, List.length_range, hkpD, hkpEqN]; exact hsLt
                          · intro u hu; dsimp only [dcs]; rw [hkpD, hkmD]
                            rw [map_range_getD _ _ u (by omega), map_range_getD _ _ u (by omega)]
                            exact hEqPre u hu
                          · dsimp only [dcs]; rw [hkpD, hkmD]
                            rw [map_range_getD _ _ s.toNat (by omega),
                              map_range_getD _ _ s.toNat (by omega)]
                            exact hLtS
                · tactic =>
                    have hkpLt : kp.toNat < km.toNat := by
                      have hne : kp ≠ km := by assumption
                      by_cases he : kp.toNat = km.toNat
                      · exact absurd (BitVec.eq_of_toNat_eq he) hne
                      · omega
                    refine hJsEq () mem ⟨rfl, Or.inl ?_⟩
                    dsimp only [dcs]
                    rw [List.length_map, List.length_map, List.length_range, List.length_range,
                      hkpD, hkmD]
                    exact hkpLt
            rintro ⟨⟩ m' ⟨hm', hSL⟩; subst m'
            exact hJsM () mem ⟨rfl, fun _ => hSL⟩
  rintro ⟨⟩ m' ⟨hm', hSLM⟩; subst m'
  sym => fsteps; tactic => exact hSLM

private theorem dedup_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {poolPtr certPtr : BitVec 64} {pws cws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (ctx : DedupCtx pws cws)
    (hm : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem)
    (hP1 : ∀ j : Fin ctx.pBV.toNat,
      (pws.getD (ruqPoolHdrWords + j.val) 0#64).toNat < ctx.ncBV.toNat)
    (hPost : ∀ ok : Bool, (ok = true → DedupValid pws cws) → Q (ok, ()) mem) :
    wp Γ Q X (dedupLoop2Sub poolPtr certPtr ctx.pBV ctx.ncBV ctx.npBV ctx.kcBV ctx.mBV
      ctx.prssOff ctx.pkOff ctx.psuppOff ctx.repOff ctx.drssOff ctx.dkOff ctx.dcsetOff) mem := by
  have hFail : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
  have hplen := ctx.hpLen; have hclen := ctx.hcLen
  have hprss := ctx.hprss; have hpk := ctx.hpk; have hpsupp := ctx.hpsupp
  have hrep := ctx.hrep; have hdrss := ctx.hdrss; have hdk := ctx.hdk; have hdcset := ctx.hdcset
  have hpM := ctx.hpM; have hncM := ctx.hncM; have hnpM := ctx.hnpM
  have hkcM := ctx.hkcM; have hmNP := ctx.hmNP
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  have hclenLo : ruqCertHdrWords + ctx.npBV.toNat + 3 * ctx.mBV.toNat ≤ cws.length := by
    have := Nat.mul_le_mul_left ctx.mBV.toNat (show 3 ≤ 3 + ctx.kcBV.toNat by omega); omega
  unfold ruqPoolHdrWords ruqCertHdrWords ruqMaxComps ruqMaxPool ruqMaxK at *
  let dcs (k : Nat) : List Nat :=
    (List.range (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat).map fun t =>
      (cws.getD (ctx.dcsetOff.toNat + k * ctx.kcBV.toNat + t) 0#64).toNat
  unfold dedupLoop2Sub
  refine wp_loop_inv_same (ts := [i64])
    (fun (m, ()) => m.toNat ≤ ctx.mBV.toNat ∧
      (∀ k < m.toNat,
        f64IsFinite (cws.getD (ctx.drssOff.toNat + k) 0#64) = true ∧
        (0 : Rat) < f64ValRat (cws.getD (ctx.drssOff.toNat + k) 0#64) ∧
        (cws.getD (ctx.dkOff.toNat + k) 0#64).toNat ≤ ctx.kcBV.toNat ∧
        StrictlySorted (dcs k) ∧ ∀ c ∈ dcs k, c < ctx.ncBV.toNat) ∧
      (∀ k : Nat, k + 1 < m.toNat → ShortlexLt (dcs k) (dcs (k + 1))))
    (fun (m, ()) => ctx.mBV.toNat - m.toNat)
    (fun J hJ => ?_) (fun J (m, ()) hinv ih => ?_)
  · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h, fun _ h => by simp at h⟩
  · rcases hinv with ⟨hmLe, hSoFar, hSLSoFar⟩
    by_cases hmDone : ctx.mBV.toNat ≤ m.toNat
    · have hmEqN : m.toNat = ctx.mBV.toNat := by omega
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [hmEqN] at hSoFar hSLSoFar
          exact dedup_loop3_wp ctx hm hP1 hSoFar hSLSoFar hPost
    · have hmLt : m.toNat < ctx.mBV.toNat := by omega
      have hdrLt : m.toNat + ctx.drssOff.toNat < cws.length := by omega
      have hdkLt : m.toNat + ctx.dkOff.toNat < cws.length := by omega
      sym =>
        fsteps_nogrp
        · tactic => exact hFail
        · ftactic =>
            let rm := cws[m.toNat + ctx.drssOff.toNat]'hdrLt
            let km := cws[m.toNat + ctx.dkOff.toNat]'hdkLt
            have hrmF : f64IsFinite rm = true := (f64IsFinite_iff_expMask rm).mpr (by assumption)
            have hrmPos : 0 < f64ValRat rm := (fcmpLeaf_gt_zero_iff hrmF).mp (by assumption)
            have hkmLe : km.toNat ≤ ctx.kcBV.toNat := by dsimp only [km]; omega
            have hkmD : (cws.getD (ctx.dkOff.toNat + m.toNat) 0#64).toNat = km.toNat := by
              dsimp only [km]
              rw [list_getElem_eq_getD_eq cws hdkLt (j := ctx.dkOff.toNat + m.toNat) (by omega)]
            have hdcMulBd : m.toNat * ctx.kcBV.toNat ≤ ctx.mBV.toNat * ctx.kcBV.toNat :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt hmLt)
            refine wp_loop_inv_same (ts := [i64])
              (fun (t, ()) => t.toNat ≤ km.toNat ∧
                (∀ u < t.toNat,
                  (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u) 0#64).toNat <
                    ctx.ncBV.toNat) ∧
                (∀ u : Nat, u + 1 < t.toNat →
                  (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + u) 0#64).toNat <
                  (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + (u + 1)) 0#64).toNat))
              (fun (t, ()) => km.toNat - t.toNat)
              (fun Jt hJt => ?_) (fun Jt (t, ()) htInv ihT => ?_)
            · sym => fsteps; tactic =>
                exact ⟨Nat.zero_le _, fun _ h => by simp at h, fun _ h => by simp at h⟩
            · rcases htInv with ⟨htLe, hBndT, hAdjT⟩
              by_cases htDone : km.toNat ≤ t.toNat
              · have htEq : t.toNat = km.toNat := by omega
                have hsortM : StrictlySorted (dcs m.toNat) := by
                  apply strictlySorted_of_adj_lt; intro u hu
                  have hlenD : (dcs m.toNat).length = km.toNat := by
                    dsimp only [dcs]; rw [List.length_map, List.length_range, hkmD]
                  rw [hlenD] at hu
                  dsimp only [dcs]; rw [hkmD]
                  rw [map_range_getD _ _ u (by omega), map_range_getD _ _ (u + 1) (by omega)]
                  exact hAdjT u (by omega)
                have hbndM : ∀ c ∈ dcs m.toNat, c < ctx.ncBV.toNat := by
                  intro c hc; dsimp only [dcs] at hc; rw [hkmD, mem_map_range_iff] at hc
                  obtain ⟨u, hu, rfl⟩ := hc; exact hBndT u (by omega)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine dedup_loop2_m0_wp ctx hm hmLt hkmLe hkmD rfl hFail fun hSLM => ?_
                    have hm1 := bv_add1_toNat (a := m) (by omega)
                    refine ih (m + (1 : BitVec 64), ()) (by dsimp only; rw [hm1]; omega) ?_
                    have hrmD : cws.getD (ctx.drssOff.toNat + m.toNat) 0#64 = rm := by
                      dsimp only [rm]
                      rw [list_getElem_eq_getD_eq cws hdrLt (j := ctx.drssOff.toNat + m.toNat)
                        (by omega)]
                    dsimp only
                    refine ⟨by rw [hm1]; omega, fun k hk => ?_, fun k hk => ?_⟩
                    · rw [hm1] at hk
                      by_cases hkm : k = m.toNat
                      · subst hkm; rw [hrmD, hkmD]
                        exact ⟨hrmF, hrmPos, hkmLe, hsortM, hbndM⟩
                      · exact hSoFar k (by omega)
                    · rw [hm1] at hk
                      by_cases hkm : k + 1 = m.toNat
                      · rw [show k = m.toNat - 1 by omega, show m.toNat - 1 + 1 = m.toNat by omega]
                        exact hSLM (hkm ▸ Nat.succ_pos k)
                      · exact hSLSoFar k (by omega)
              · have htLt : t.toNat < km.toNat := by omega
                have hdcLt : ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t.toNat <
                    cws.length := cert_cset_idx_lt ctx hmLt (by omega)
                sym =>
                  fsteps_nogrp
                  · tactic => exact hFail
                  · ftactic =>
                      have hdcLt2 : t.toNat + ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat <
                          cws.length := by omega
                      have hcLt : (cws[t.toNat + ctx.dcsetOff.toNat +
                          m.toNat * ctx.kcBV.toNat]'hdcLt2).toNat < ctx.ncBV.toNat := by omega
                      refine wp_join_let _ _ (fun (_ : Tup Val []) m' =>
                        m' = mem ∧ (0 < t.toNat →
                          (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                            (t.toNat - 1)) 0#64).toNat <
                          (cws.getD (ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                            t.toNat) 0#64).toNat)) ?_ ?_
                      · intro JsPrev hJsPrev
                        by_cases ht0 : t.toNat = 0
                        · sym => fsteps; tactic => exact hJsPrev () mem ⟨rfl, fun h => by omega⟩
                        · have htPos : 0 < t.toNat := by omega
                          have hprLt : ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                              (t.toNat - 1) < cws.length :=
                            cert_cset_idx_lt ctx hmLt (by omega)
                          sym =>
                            fsteps
                            · tactic =>
                                have hprLt2 : t.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat - 1 < cws.length := by omega
                                have hlt : (cws[t.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat - 1]'hprLt2).toNat <
                                  (cws[t.toNat + ctx.dcsetOff.toNat +
                                    m.toNat * ctx.kcBV.toNat]'hdcLt2).toNat := by assumption
                                refine hJsPrev () mem ⟨rfl, fun _ => ?_⟩
                                rwa [← list_getElem_eq_getD_eq cws hprLt2
                                    (j := ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat +
                                      (t.toNat - 1)) (by omega),
                                  ← list_getElem_eq_getD_eq cws hdcLt2
                                    (j := ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t.toNat)
                                    (by omega)]
                            · tactic => exact hFail
                      rintro ⟨⟩ m' ⟨hm', hPrevLt⟩; subst m'
                      sym =>
                        fsteps
                        · tactic => rw [bv_add1_toNat (by omega)]; omega
                        · tactic =>
                            have ht1 := bv_add1_toNat (a := t) (by omega)
                            refine ⟨by rw [ht1]; omega, fun u hu => ?_, fun u hu => ?_⟩
                            · rw [ht1] at hu
                              by_cases hut : u = t.toNat
                              · subst hut
                                rwa [← list_getElem_eq_getD_eq cws hdcLt2
                                  (j := ctx.dcsetOff.toNat + m.toNat * ctx.kcBV.toNat + t.toNat)
                                  (by omega)]
                              · exact hBndT u (by omega)
                            · rw [ht1] at hu
                              by_cases hut : u + 1 = t.toNat
                              · rw [show u = t.toNat - 1 by omega,
                                  show t.toNat - 1 + 1 = t.toNat by omega]
                                exact hPrevLt (by omega)
                              · exact hAdjT u (by omega)
        · tactic => exact hFail
        · tactic => exact hFail

/-! ## 6. Top-Level WP Theorem (`ruq_check_dedup_wp`, `<= std3`) -/

/-- `ruq_check_dedup` satisfies `ruqCheckDedupSpec` (`<= std3`, `0` sorry, `0` maxHeartbeats). -/
public theorem ruq_check_dedup_wp (Γ : Env) :
    ∀ xs m Q X, ruqCheckDedupSpec xs m Q X → Func.wp Γ ruq_check_dedup_body xs m Q X := by
  rintro ⟨poolPtr, certPtr, ⟨⟩⟩ mem Q X ⟨pws, cws, R, hMem, hPoolHdr, hCertHdr, hPost⟩
  have hMemR : (array64 poolPtr pws ⋆ (array64 certPtr cws ⋆ R)) mem := sep_cast hMem (by fperm)
  clear hMem
  have hFail : Q (false, ()) mem := hPost false (fun h => Bool.noConfusion h)
  rcases hPoolHdr with ⟨hp12, _, _, _, _, hp1, hpM, hnc1, hncM, hnp1, hnpM, hkcM, _, _, _, _, _,
    _, _, _, _, hpsz⟩
  rcases hCertHdr with ⟨hc8, _, _, hm1, hmNP, _, _, _, _, _, _, hcsz⟩
  have hpLen : pws.length =
      ruqPoolHdrWords + (pws.getD 3 0#64).toNat +
        (pws.getD 5 0#64).toNat * (2 + (pws.getD 6 0#64).toNat) := by
    unfold ruqPoolBytesSize at hpsz; omega
  have hcLen : cws.length =
      ruqCertHdrWords + (pws.getD 5 0#64).toNat +
        (cws.getD 2 0#64).toNat * (3 + (pws.getD 6 0#64).toNat) := by
    unfold ruqCertBytesSize at hcsz; omega
  have hp12' : 12 ≤ pws.length := hp12
  have hc8' : 8 ≤ cws.length := hc8
  have hBig : 2 ^ 64 = 18446744073709551616 := by decide
  unfold Func.wp ruq_check_dedup_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let pBV := pws[3]'(by omega)
      let ncBV := pws[4]'(by omega)
      let npBV := pws[5]'(by omega)
      let kcBV := pws[6]'(by omega)
      let mBV := cws[2]'(by omega)
      have hpEq : pBV = pws.getD 3 0#64 := list_getElem_eq_getD pws _
      have hncEq : ncBV = pws.getD 4 0#64 := list_getElem_eq_getD pws _
      have hnpEq : npBV = pws.getD 5 0#64 := list_getElem_eq_getD pws _
      have hkcEq : kcBV = pws.getD 6 0#64 := list_getElem_eq_getD pws _
      have hmEq : mBV = cws.getD 2 0#64 := list_getElem_eq_getD cws _
      have hp1' : 1 ≤ pBV.toNat := by rw [hpEq]; exact hp1
      have hpM' : pBV.toNat ≤ ruqMaxComps := by rw [hpEq]; exact hpM
      have hnc1' : 1 ≤ ncBV.toNat := by rw [hncEq]; exact hnc1
      have hncM' : ncBV.toNat ≤ ruqMaxComps := by rw [hncEq]; exact hncM
      have hnp1' : 1 ≤ npBV.toNat := by rw [hnpEq]; exact hnp1
      have hnpM' : npBV.toNat ≤ ruqMaxPool := by rw [hnpEq]; exact hnpM
      have hkcM' : kcBV.toNat ≤ ruqMaxK := by rw [hkcEq]; exact hkcM
      have hm1' : 1 ≤ mBV.toNat := by rw [hmEq]; exact hm1
      have hmNP' : mBV.toNat ≤ npBV.toNat := by rw [hmEq, hnpEq]; exact hmNP
      have h12 : (12 : BitVec 64).toNat = 12 := rfl
      have h8 : (8 : BitVec 64).toNat = 8 := rfl
      have hprss : ((12 : BitVec 64) + pBV).toNat = ruqPoolHdrWords + pBV.toNat := by
        rw [bv_add_toNat_small (by unfold ruqMaxComps at hpM'; omega), h12]; rfl
      have hpk : ((12 : BitVec 64) + pBV + npBV).toNat =
          ruqPoolHdrWords + pBV.toNat + npBV.toNat := by
        rw [bv_add_toNat_small (by
          rw [hprss]; unfold ruqPoolHdrWords ruqMaxComps ruqMaxPool at *; omega), hprss]
      have hpsupp : ((12 : BitVec 64) + pBV + npBV + npBV).toNat =
          ruqPoolHdrWords + pBV.toNat + npBV.toNat + npBV.toNat := by
        rw [bv_add_toNat_small (by
          rw [hpk]; unfold ruqPoolHdrWords ruqMaxComps ruqMaxPool at *; omega), hpk]
      have hrep : ((8 : BitVec 64) + npBV).toNat = ruqCertHdrWords + npBV.toNat := by
        rw [bv_add_toNat_small (by unfold ruqMaxPool at hnpM'; omega), h8]; rfl
      have hdrss : ((8 : BitVec 64) + npBV + mBV).toNat =
          ruqCertHdrWords + npBV.toNat + mBV.toNat := by
        rw [bv_add_toNat_small (by rw [hrep]; unfold ruqCertHdrWords ruqMaxPool at *; omega), hrep]
      have hdk : ((8 : BitVec 64) + npBV + mBV + mBV).toNat =
          ruqCertHdrWords + npBV.toNat + mBV.toNat + mBV.toNat := by
        rw [bv_add_toNat_small (by
          rw [hdrss]; unfold ruqCertHdrWords ruqMaxPool at *; omega), hdrss]
      have hdcset : ((8 : BitVec 64) + npBV + mBV + mBV + mBV).toNat =
          ruqCertHdrWords + npBV.toNat + mBV.toNat + mBV.toNat + mBV.toNat := by
        rw [bv_add_toNat_small (by rw [hdk]; unfold ruqCertHdrWords ruqMaxPool at *; omega), hdk]
      let ctx : DedupCtx pws cws :=
        ⟨pBV, ncBV, npBV, kcBV, mBV,
          12 + pBV, 12 + pBV + npBV, 12 + pBV + npBV + npBV,
          8 + npBV, 8 + npBV + mBV, 8 + npBV + mBV + mBV, 8 + npBV + mBV + mBV + mBV,
          hpEq, hncEq, hnpEq, hkcEq, hmEq, hprss, hpk, hpsupp, hrep, hdrss, hdk, hdcset,
          by rw [hpEq, hnpEq, hkcEq]; exact hpLen, by rw [hnpEq, hmEq, hkcEq]; exact hcLen,
          hp1', hpM', hnc1', hncM', hnp1', hnpM', hkcM', hm1', hmNP'⟩
      have hpLenCid : 12 + pBV.toNat ≤ pws.length := by
        have h := ctx.hpLen; dsimp only [ctx] at h; unfold ruqPoolHdrWords at h; omega
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ pBV.toNat ∧
          ∀ k < j.toNat, (pws.getD (ruqPoolHdrWords + k) 0#64).toNat < ncBV.toNat)
        (fun (j, ()) => pBV.toNat - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) hinv1 ih1 => ?_)
      · sym => fsteps; tactic => exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩
      · rcases hinv1 with ⟨hjLe, hCidSoFar⟩
        by_cases hjDone : pBV.toNat ≤ j.toNat
        · have hjEq : j.toNat = pBV.toNat := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              have hP1 : ∀ k : Fin pBV.toNat,
                  (pws.getD (ruqPoolHdrWords + k.val) 0#64).toNat < ncBV.toNat :=
                fun k => hCidSoFar k.val (by omega)
              exact dedup_loop2_wp ctx hMemR hP1 hPost
        · have hjLt : j.toNat < pBV.toNat := by omega
          sym =>
            fsteps
            · tactic => exact hFail
            · tactic => rw [bv_add1_toNat (by unfold ruqMaxComps at hpM'; omega)]; omega
            · tactic =>
                have hj1 := bv_add1_toNat (a := j) (by unfold ruqMaxComps at hpM'; omega)
                refine ⟨by rw [hj1]; omega, fun k hk => ?_⟩
                rw [hj1] at hk
                by_cases hkj : k = j.toNat
                · subst hkj
                  have hcidLt : j.toNat + 12 < pws.length := by omega
                  have hlt : (pws[j.toNat + 12]'hcidLt).toNat < ncBV.toNat := by
                    dsimp only [ncBV]; omega
                  unfold ruqPoolHdrWords
                  rwa [← list_getElem_eq_getD_eq pws hcidLt (j := 12 + j.toNat) (by omega)]
                · exact hCidSoFar k (by omega)

#assert_std3 ruq_check_dedup_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.RashomonUq.Dedup
